(* Distributed under the terms of the MIT license. *)
(** Recover proof-valued lambdas and applications after runtime inference
    rejects a subterm. Recheck the term and its inferred type statically. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel
  TemplateDirectCheck TemplateDirectGradedStatic TemplateDirectGradedArguments.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.
From MetaRocq.PCUIC Require Import PCUICAnnotatedSpine PCUICFixArgumentRelevance PCUICAnnotatedTypingUnique
  PCUICSubstitution PCUICUsageReduction PCUICConversionBoundary PCUICTowerNormal PCUICComputationalNormalSound.
Import ComputationalSoundness.

Definition proof_form (raw : T.term) :=
  match raw with
  | T.tLambda _ _ _ => true
  | T.tApp head (_ :: _) => negb (direct_data_head head)
  | _ => false
  end.

Definition retry_proof declarations universes
    `{backend : template_split_driver declarations universes}
    (infer : T.term -> E.context -> partial (option T.term))
    Γ raw (runtime : partial (option T.term)) :=
  p_bind runtime (fun result =>
    match result with
    | Some A => p_ret (Some A)
    | None =>
      if proof_form raw then
        direct_bind (infer raw Γ) (fun A =>
        direct_bind (direct_sort declarations universes Γ (infer A Γ)) (fun s =>
        p_ret (if Sort.is_sprop s then Some A else None)))
      else p_ret None
    end).

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    {declarations : E.global_declarations}
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (translated : direct_environment_contract Σ declarations signatures)
    (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

(** An arity lift can disappear in translation, but its type cannot be a
    proof type. Every arity ends in a sort. *)
Lemma raised_arity_sort A s : forall Γ r,
  Σ ⨾ Γ ⊢ PCUICAst.arity_up A s : tSort r -> Sort.is_sprop r = false.
Proof.
  induction A; intros Γ r h; cbn [PCUICAst.arity_up] in h;
    try solve [exact (tower_sort_not_sprop wfΣ hNorm hInj _ _ _ s h eq_refl)].
  destruct (inversion_tProd h) as [dom body].
  pose proof (IHA2 _ _ body) as ns.
  pose proof (sort_of_type_compare wfΣ hNorm hInj h (type_Prod Σ Γ _ _ _ _ _ dom body)) as eq.
  rw (eq_sort_sprop eq). destruct sA, (arity_up_sort A2 s); try discriminate; reflexivity.
Qed.

Lemma proof_form_usage {Γ t X s} :
  Σ ⨾ Γ ⊢ t : X -> Σ ⨾ Γ ⊢ X : tSort s ->
  Sort.is_sprop s = true -> proof_form (trans t) = true ->
  usage Σ (context_grades Γ) MMany t = true.
Proof.
  intros ht st proof form.
  destruct t; cbn [trans] in form; try discriminate; try reflexivity.
  - destruct (inversion_tUp ht) as [ha [ws le]].
    pose proof (typed := type_Up Σ Γ _ _ _ ha ws le).
    pose proof (chain_sort_relevance wfΣ hNorm hInj
      (typing_unique wfΣ _ _ _ _ typed ht)
      (type_Sort Σ Γ _ (typing_wf_local ht) ws) st) as rel.
    pose proof (sprop_of_relevance _ _ rel) as eq. rw proof in eq.
    destruct s'; discriminate.
  - destruct (annotated_lambda_parts ht) as [dom [cod _]].
    pose proof (chain_sort_relevance wfΣ hNorm hInj
      (typing_unique wfΣ _ _ _ _ (annotated_lambda_principal_typing ht) ht)
      (type_Prod Σ Γ na t1 t2 sA sB dom cod) st) as rel.
    pose proof (sprop_of_relevance _ _ rel) as eq. rw proof in eq.
    destruct sA, sB; try discriminate; reflexivity.
  - destruct (annotated_app_inversion ht) as [dom [cod [hf ha]]].
    pose proof (type_App Σ Γ _ _ _ _ _ _ _ dom cod hf ha) as app.
    pose proof (substitution0 (wfΣ := wfΣ) cod ha) as sb.
    pose proof (chain_sort_relevance wfΣ hNorm hInj
      (typing_unique wfΣ Γ _ _ _ app ht) sb st) as rel.
    cbn [usage at_grade runtime_usage runtime_usage_in].
    now rw (sprop_of_relevance _ _ rel) proof.
  - destruct args; discriminate.
  - destruct prim as [k v]. destruct v; discriminate.
  - destruct (typing_principal ht) as [A [principal [ha _]]].
    inversion principal; subst.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) ha) as [r sr].
    pose proof (chain_sort_relevance wfΣ hNorm hInj
      (typing_unique wfΣ _ _ _ _ ha ht) sr st) as rel.
    pose proof (raised_arity_sort _ _ _ _ sr) as ns.
    now rw (sprop_of_relevance _ _ rel) proof in ns.
Qed.

(** The inferred result type and the term reconstructed by checking
    that type need not have identical annotations. Both comparisons
    below run on the same Template input. Determinism and the upstream
    conversion contract give the chain between the two witnesses. *)
Lemma same_surface_chain Γ X Y r s :
  Σ ⨾ Γ ⊢ X : tSort r -> Σ ⨾ Γ ⊢ Y : tSort s -> trans X = trans Y ->
  ∥ Chain Σ Γ X Y ∥.
Proof.
  intros sx sy eq.
  destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion
    Γ X X r r sx sx) as [a [run aa]].
  destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion
    Γ X Y r s sx sy) as [b [run' ab]].
  rw -eq in run'. pose proof (same := direct_hasdef_unique _ _ _ run run').
  apply ab. injection same as <-. apply aa. apply sq. constructor.
Qed.

Lemma retry_proof_correct Γ raw (infer : T.term -> E.context -> partial (option T.term)) runtime :
  (forall t, direct_inference_correct (Σ := Σ) Γ t (infer t (trans_local Γ))) ->
  direct_runtime_correct (Σ := Σ) Γ raw runtime ->
  direct_runtime_correct (Σ := Σ) Γ raw
    (retry_proof declarations universes infer (trans_local Γ) raw runtime).
Proof.
  intros static [[A|] [ran sound]].
  - exists (Some A). split; [eapply hasdef_bind; [exact ran|apply hasdef_ret]|exact sound].
  - unfold retry_proof. destruct (proof_form raw) eqn:form.
    2: { exists None. split; [eapply hasdef_bind; [exact ran|apply hasdef_ret]|exact I]. }
    destruct (static raw) as [[A|] [computed accepted]].
    2: { exists None. split; [eapply hasdef_bind; [exact ran|now apply direct_bind_none]|exact I]. }
    destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ (static A))
      as [[s|] [sorted typed]].
    2: { exists None. split; [|exact I]. eapply hasdef_bind; [exact ran|].
         eapply direct_bind_some; [exact computed|now apply direct_bind_none]. }
    exists (if Sort.is_sprop s then Some A else None). split.
    + eapply hasdef_bind; [exact ran|]. eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact sorted|apply hasdef_ret].
    + destruct (Sort.is_sprop s) eqn:proof; [|exact I].
      destruct accepted as [[t [X [[ht erased] tx]]]], typed as [[Y [sy ty]]].
      destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [r sx].
      destruct (same_surface_chain Γ X Y r s sx sy (eq_trans tx (eq_sym ty))) as [ch].
      pose proof (rel := chain_sort_relevance wfΣ hNorm hInj ch sx sy).
      apply sq. exists t, X. split; [split; [split; [exact ht|]|exact erased]|exact tx].
      apply (proof_form_usage ht sx); [now rw (sprop_of_relevance _ _ rel)|now rw erased].
Qed.
End Correctness.
