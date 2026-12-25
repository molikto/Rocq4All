(* Distributed under the terms of the MIT license. *)
(** Proof-valued terms cannot change their type by a proper arity raise.
    Two typed interpretations of the same raw proof therefore have
    convertible types, even if their annotations differ. *)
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
  TemplateDirectGradedAgreement TemplateDirectGradedLeaves TemplateCheckCompleteness TemplateRecovery.
From MetaRocq.SafeChecker Require Import PCUICRaiseLift.
From MetaRocq.PCUIC Require Import PCUICUsageReduction.
From MetaRocq.Export Require ImportUnified.
Import ImportUnified(hasdef_ret_inv, hasdef_bind_inv).
Section Proofs.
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
Local Abbreviation runtime :=
  (@template_direct_runtime_guarded declarations (template_universes Σ)
    sorts instances signatures backend guard).
Lemma proof_raise_chain {Γ X A r s}
    (sx : Σ ⨾ Γ ⊢ X : tSort r) (sa : Σ ⨾ Γ ⊢ A : tSort s)
    (proof : Sort.is_sprop r = true \/ Sort.is_sprop s = true)
    (raised : Raise Σ Γ X A) : Chain Σ Γ X A.
Proof.
  destruct (raise_lift_form wfΣ hNorm hInj hComparison raised _ _ sx sa)
    as [ch|(P & a & b & sp & ar & _ & _ & sorted & up & first & last)].
  - exact ch.
  - exfalso. destruct proof as [left|right].
    + pose proof (ns := arity_sort_nonpropositional wfΣ hNorm hInj _ _ _ _ ar sorted).
      rw (sprop_of_relevance _ _ (chain_sort_relevance wfΣ hNorm hInj first sx sorted)) in left.
      destruct sp; discriminate.
    + pose proof (ns := raised_arity_sort wfΣ hInj hNorm _ _ _ _ up).
      rw -(sprop_of_relevance _ _ (chain_sort_relevance wfΣ hNorm hInj last up sa)) ns in right.
      discriminate.
Qed.

Lemma proof_surface_chain {Γ t A u B s} (ht : Σ ⨾ Γ ⊢ t : A)
    (hu : Σ ⨾ Γ ⊢ u : B) (same : trans t = trans u)
    (sa : Σ ⨾ Γ ⊢ A : tSort s) (proof : Sort.is_sprop s = true) :
    ∥ Chain Σ Γ B A ∥.
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hu) as [r sb].
  destruct (template_direct_terms_ready settings ht).2 as [X [p [[[sx rx]] run]]].
  destruct (template_direct_terms_ready settings hu).2 as [Y [q [[[sy ry]] run']]].
  rw -same in run'. pose proof (eq := direct_hasdef_unique _ _ _ run run').
  injection eq as eq.
  destruct (same_surface_chain conversion Γ X Y p q sx sy eq) as [xy].
  pose proof (xa := proof_raise_chain sx sa (or_intror proof) rx).
  pose proof (ya := chain_trans (chain_sym xy) xa).
  assert (py : Sort.is_sprop q = true).
  { now rw (sprop_of_relevance _ _ (chain_sort_relevance wfΣ hNorm hInj ya sy sa)). }
  exact (sq (chain_trans (chain_sym (proof_raise_chain sy sb (or_introl py) ry)) ya)).
Qed.

Lemma proof_runtime_shape t Γ (form : proof_form (trans t) = true) :
    exists first, runtime (trans t) Γ =
      @retry_proof declarations (template_universes Σ) backend (infer_static settings)
        Γ (trans t) first.
Proof.
  pose proof (shape := erased_application_shape t).
  revert shape form. generalize (trans t). intro raw.
  destruct raw; cbn [proof_form]; try discriminate; try solve [intros; eexists; reflexivity].
  destruct args as [|a args]; [discriminate|]. intros [head _] ordinary.
  apply Bool.negb_true_iff in ordinary. cbn [template_direct_runtime_guarded].
  rw head ordinary. eexists. reflexivity.
Qed.

Theorem proof_runtime_complete {Γ t A s}
    (ht : Σ ⨾ Γ ⊢ t : A) (sa : Σ ⨾ Γ ⊢ A : tSort s)
    (proof : Sort.is_sprop s = true) (form : proof_form (trans t) = true) :
    direct_inference_accepts Σ Γ t (runtime (trans t) (trans_local Γ)).
Proof.
  destruct (template_direct_runtime_guarded_correct wfΣ (retro := settings.(direct_complete_retro))
    hInj hNorm hComparison translated conversion sorts instances
    settings.(direct_complete_sorts) settings.(direct_complete_instances)
    guard settings.(direct_complete_guard_sound) (trans t) Γ (typing_wf_local ht))
    as [[raw|] [run sound]].
  - destruct sound as [[u [B [[[hu use] same] eq]]]].
    destruct (proof_surface_chain ht hu (eq_sym same) sa proof) as [ch].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) hu) as [r sb].
    exists A, B, r. split; [apply sq; split; [exact (ht, sb)|now constructor]|now rw eq].
  - destruct (proof_runtime_shape t (trans_local Γ) form) as [first shape].
    rw shape /retry_proof in run.
    destruct (hasdef_bind_inv _ _ _ run) as [[X|] [attempt fallback]].
    { apply hasdef_ret_inv in fallback. discriminate. }
    rw form in fallback.
    destruct (template_direct_terms_ready settings ht).2 as [B [r [[[sb raised]] computed]]].
    pose proof (ch := proof_raise_chain sb sa (or_intror proof) raised).
    assert (pr : Sort.is_sprop r = true).
    { now rw (sprop_of_relevance _ _ (chain_sort_relevance wfΣ hNorm hInj ch sb sa)). }
    destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
      _ _ _ _ sb (graded_static_complete settings sb)) as [r' [sorted [le _]]].
    assert (pr' : Sort.is_sprop r' = true) by now rw (sprop_of_relevance _ _ (leq_relevance_eq le)).
    exfalso. assert (yes : @retry_proof declarations (template_universes Σ) backend
        (infer_static settings) (trans_local Γ) (trans t) first ↦ Some (trans B)).
    { unfold retry_proof. eapply hasdef_bind; [exact attempt|]. rw form.
      eapply direct_bind_some; [now rw (typed_static_agreement settings ht)|].
      eapply direct_bind_some; [exact sorted|]. rw pr'. apply hasdef_ret. }
    pose proof (direct_hasdef_unique _ _ _ run yes). discriminate.
Qed.
End Proofs.
