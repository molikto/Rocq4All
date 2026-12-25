(* Distributed under the terms of the MIT license. *)
(** Public runtime interface with the original direct guard certificate.
    A sound guard suffices for totality and soundness. The completeness
    statement uses the same guard assumptions as upstream. *)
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
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require Import PCUICSubstitution PCUICFixArgumentRelevance PCUICCtxInst PCUICInduction.
From MetaRocq.SafeChecker Require Import TemplateDirectGradedDataComplete TemplateDirectGradedProjection.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv.
Import ComputationalSoundness.

From MetaRocq.SafeChecker Require Import TemplateDirectGradedComplete.

Definition graded_guarded_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard raw Γ
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) :
    defined (template_direct_runtime_guarded declarations (template_environment_universes constraints retro (template_summary_of declarations))
      valid_sort (direct_instanceb levels constraints) guard raw Γ).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
  destruct (template_direct_runtime_guarded_correct wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) guard guarded raw Δ wfΔ) as [result [[domain _] _]].
  exact domain.
Qed.

Definition infer_template_direct_runtime_guarded {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard raw Γ
    (certificate : direct_guarded_certificate declarations levels constraints retro valid_sort guard Γ) : option Ast.term :=
  value (template_direct_runtime_guarded declarations (template_environment_universes constraints retro (template_summary_of declarations))
    valid_sort (direct_instanceb levels constraints) guard raw Γ)
    (graded_guarded_domain declarations levels constraints retro valid_sort guard raw Γ certificate).

Theorem infer_template_direct_runtime_guarded_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort guard raw Γ certificate A :
  infer_template_direct_runtime_guarded declarations levels constraints retro valid_sort guard raw Γ certificate = Some A ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) Δ t T,
      All_local_env (lift_typing1 (@typing cf gc Σ)) Δ * (trans_local Δ = Γ) * @graded_typing cf gc Σ Δ MMany t T *
      (trans t = raw) * (trans T = A) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  revert computed. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). intro computed.
  destruct (template_direct_runtime_guarded_correct wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) guard guarded raw Δ wfΔ) as [result [run sound]].
  pose proof (same := direct_hasdef_unique _ _ _ run computed). subst result.
  destruct sound as [[t [T [[typed et] eT]]]].
  apply sq. exists cf, Σ, Δ, t, T.
  split; [split; [split; [now split|exact typed]|exact et]|exact eT].
Qed.

Section PublicCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard).

Definition graded_settings : direct_complete_settings Σ := {|
  direct_complete_model := completed_direct_check_model wfΣ hInj hHeads hNorm hComparison declarations translated;
  direct_complete_sort := valid_sort;
  direct_complete_instance := direct_instanceb (global_ext_levels Σ) Σ;
  direct_complete_sorts := sorts;
  direct_complete_instances := direct_instanceb_spec _ _;
  direct_complete_guard := guard;
  direct_complete_guard_sound := sound_guard;
  direct_complete_guard_total := complete_guard
|}.

Theorem infer_template_direct_runtime_guarded_complete Γ t A
    (typed : graded_typing Σ Γ MMany t A)
    (supported : runtime_fragment graded_settings t = true)
    (certificate : direct_guarded_certificate declarations (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard (trans_local Γ)) :
  exists T s,
    infer_template_direct_runtime_guarded declarations (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
      (trans t) (trans_local Γ) certificate = Some (trans T) /\
    ∥ Σ ⨾ Γ ⊢ T : tSort s ∥ /\ ∥ Raise Σ Γ T A ∥.
Proof.
  destruct (runtime_fragment_complete graded_settings typed supported)
    as [X [T [s [spec computed]]]].
  exists T, s. split.
  2: { destruct spec as [[[tx sorted] raised]]. split; [exact (sq sorted)|].
       exact (sq (raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ tx typed.1))). }
  unfold infer_template_direct_runtime_guarded. match goal with |- value _ ?d = _ => generalize d end. rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). intro h.
  exact (proj1 (hasdef_equiv _ _ _) computed).
Qed.
End PublicCompleteness.
