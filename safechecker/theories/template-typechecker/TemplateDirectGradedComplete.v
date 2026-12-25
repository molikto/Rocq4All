(* Distributed under the terms of the MIT license. *)
(** Runtime completeness under dependent binders. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICConversionBoundary
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping PCUICGlobalTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICProductChains.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckApplication TemplateDirectCheckCompleteness TemplateDirectGradedStatic.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique PCUICArityRaise
  PCUICComputationalNormalSound PCUICGlobalUsage.
From MetaRocq.SafeChecker Require Import TemplateDirectGradedProof TemplateDirectGraded
  TemplateDirectGradedAgreement TemplateDirectGradedLeaves.
Import ComputationalSoundness.

Section Runtime.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (settings : direct_complete_settings Σ).

Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation signatures := settings.(direct_complete_signatures).
Local Abbreviation backend := settings.(direct_complete_backend).
Local Abbreviation guard := settings.(direct_complete_guard).
Local Abbreviation sorts := settings.(direct_complete_sort).
Local Abbreviation instances := settings.(direct_complete_instance).
Local Abbreviation wfΣ := settings.(direct_complete_environment).
Local Abbreviation hInj := settings.(direct_complete_injectivity).
Local Abbreviation hNorm := settings.(direct_complete_normalization).
Local Abbreviation hComparison := settings.(direct_complete_comparison).
Local Abbreviation hHeads := (comparison_neutral_injectivity hComparison).
Local Abbreviation translated := settings.(direct_complete_translation).
Local Abbreviation conversion := settings.(direct_complete_conversion).
Definition infer_runtime :=
  @template_direct_runtime_guarded declarations (template_universes Σ)
    sorts instances signatures backend guard.

Local Abbreviation supported t := (in_fragment settings (trans t)).

Fixpoint runtime_fragment (t : term) : bool :=
  match t with
  | tRel _ | tConst _ _ | tSort _ => true
  | tProd _ _ _ _ _ => supported t
  | tUp _ _ A => runtime_fragment A
  | tLambda _ _ sb A _ b =>
    negb (Sort.is_sprop sb) && supported A && runtime_fragment b
  | tLetIn na _ b A t _ =>
    match direct_grade na with
    | MZero => supported b && supported A && runtime_fragment t
    | MMany => false
    end
  | _ => false
  end.

Definition ready Γ t :=
  direct_inference_accepts Σ Γ t (infer_runtime (trans t) (trans_local Γ)).

Lemma ready_reference {Γ t A} :
  graded_typing Σ Γ MMany t A -> reference (trans t) = true -> ready Γ t.
Proof.
  intros ht ref.
  destruct (reference_complete wfΣ settings.(direct_complete_translation)
    sorts instances settings.(direct_complete_instances) guard ref ht eq_refl)
    as [B run].
  destruct (template_direct_infer_terms_complete settings ht.1).2 as [X [Y [s [spec ex]]]].
  exists X, Y, s. split; [exact spec|].
  unfold infer_runtime. revert ref ex run. generalize (trans t).
  intros raw. destruct raw; try discriminate; intros _ ex run;
    cbn [template_direct_infer_terms template_direct_runtime_guarded template_direct_infer] in *.
  - destruct (nth_error _ _) as [d|]; [|pose proof (direct_hasdef_unique _ _ _ run (hasdef_ret _ _)); discriminate].
    destruct (direct_grade _); [pose proof (direct_hasdef_unique _ _ _ run (hasdef_ret _ _)); discriminate|exact ex].
  - destruct (direct_runtime_constant _ _); [exact ex|pose proof (direct_hasdef_unique _ _ _ run (hasdef_ret _ _)); discriminate].
Qed.

Lemma ready_lift {Γ s s' t A} :
  Σ ⨾ Γ ⊢ tUp s s' t : A -> ready Γ t -> ready Γ (tUp s s' t).
Proof.
  intros ht [X [Y [r [[[[tx hy] raised]] run]]]].
  destruct (inversion_tUp ht) as [st [ws le]].
  exists (tSort s'), Y, r. split; [|exact run]. apply sq.
  split; [exact (type_Up Σ Γ _ _ _ st ws le, hy)|].
  exact (raise_up wfΣ settings.(direct_complete_normalization)
    settings.(direct_complete_injectivity) (typing_wf_local st) (typing_wf_sort wfΣ st)
    ws le (chain_nil _ _ _) (raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ tx st))).
Qed.

Lemma ready_lambda {Γ na sa sb A B b T} :
  Σ ⨾ Γ ⊢ tLambda na sa sb A B b : T -> supported A = true ->
  ready (Γ ,, vass na sa A) b -> ready Γ (tLambda na sa sb A B b).
Proof.
  intros ht ok body. destruct (annotated_lambda_parts ht) as [dom [cod tb]].
  destruct dom as [_ [s [ha [[eq rel]]]]]. cbn in eq, rel. subst s.
  unfold ready, infer_runtime in *. cbn [trans template_direct_runtime_guarded].
  pose proof (accepted := direct_lambda_accepts wfΣ hInj hHeads hNorm hComparison
    translated conversion Γ na A b B sa sb _
    (fun _ => @template_direct_runtime_guarded declarations (template_universes Σ)
      sorts instances signatures backend guard (trans b) (trans_local (Γ ,, vass na sa A)))
    ha cod tb rel (fragment_static_complete settings ha ok) body).
  destruct accepted as [X [Y [r [spec run]]]].
  exists X, Y, r. split; [exact spec|].
  unfold retry_proof. eapply hasdef_bind; [exact run|apply hasdef_ret].
Qed.

Lemma static_argument {Γ t A} (ht : Σ ⨾ Γ ⊢ t : A) (ok : supported t = true) :
  direct_check_accepted Σ Γ t
    (@direct_check declarations (template_universes Σ) backend (trans_local Γ)
      (infer_static settings (trans t) (trans_local Γ))).
Proof.
  unfold infer_static. rw fragment_static; [exact ok|].
  exact (direct_ready_at_accepted settings _ _ _ (template_direct_terms_ready settings ht)).
Qed.

Lemma ready_zero_let {Γ na s b A t B T} :
  Σ ⨾ Γ ⊢ tLetIn na s b A t B : T -> direct_grade na = MZero ->
  supported b = true -> supported A = true ->
  ready (Γ ,, vdef na s b A) t -> ready Γ (tLetIn na s b A t B).
Proof.
  intros ht zero okb okA body.
  destruct (inversion_tLetIn ht) as [st [[hb [sa [ha [[eq rel]]]]] [cod typed]]].
  cbn in eq, rel. subst sa. unfold ready, infer_runtime in *.
  cbn [trans template_direct_runtime_guarded]. rw zero.
  exact (direct_let_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    Γ na b A t B s st _ _ (fun _ => @template_direct_runtime_guarded declarations
      (template_universes Σ) sorts instances signatures backend guard (trans t)
      (trans_local (Γ ,, vdef na s b A))) ha hb cod typed rel
      (fragment_static_complete settings ha okA) (static_argument hb okb) body).
Qed.

Theorem runtime_fragment_complete {Γ t A} (ht : graded_typing Σ Γ MMany t A)
    (ok : runtime_fragment t = true) : ready Γ t.
Proof.
  revert ok. induction t in Γ, A, ht |- *; intro ok; cbn [runtime_fragment] in ok; try discriminate;
    try solve [exact (ready_reference ht eq_refl)].
  - exact (template_direct_infer_terms_complete settings ht.1).2.
  - destruct (inversion_tUp ht.1) as [st _].
    exact (ready_lift ht.1 (IHt Γ _ (st, ht.2) ok)).
  - exact (fragment_static_complete settings ht.1 ok).
  - rw !Bool.andb_true_iff in ok. destruct ok as [[ns dom] body].
    destruct (annotated_lambda_parts ht.1) as [_ [_ hb]].
    destruct ht as [ty use]. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    apply Bool.negb_true_iff in ns. rw ns in use.
    exact (ready_lambda ty dom (IHt3 _ _ (hb, use) body)).
  - destruct (direct_grade na) eqn:grade; [|discriminate].
    rw !Bool.andb_true_iff in ok. destruct ok as [[b dom] body].
    destruct (inversion_tLetIn ht.1) as [st [_ [_ hb]]].
    destruct ht as [ty use]. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    apply Bool.andb_true_iff in use as [_ ub].
    exact (ready_zero_let ty grade b dom (IHt3 _ _ (hb, ub) body)).
Qed.
End Runtime.
