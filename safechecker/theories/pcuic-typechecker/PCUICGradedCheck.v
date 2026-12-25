(* Distributed under the terms of the MIT license. *)
(** Check an expected type after static inference. The two types are
    sorted at the same universe. The comparator sees the original PCUIC
    annotations, including arguments erased by the runtime machine. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICAnnotatedTypingUnique PCUICCumulativitySpec PCUICUsage PCUICUsageTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete.
Set Default Goal Selector "!".

Section GradedCheck.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥)
  (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Local Lemma sort_typed {Γ A s} (hA : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
  ∥ Σ ⨾ Γ ⊢ tSort s : tSort (Sort.super s) ∥.
Proof.
  destruct wfΣ as [w], hA as [a].
  exact (sq (type_Sort Σ Γ s (typing_wf_local a) (typing_wf_sort w a))).
Qed.

Definition check_graded_type σ {Γ t A B s}
    (ht : ∥ Σ ⨾ Γ ⊢ t : A ∥)
    (hA : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) (hB : ∥ Σ ⨾ Γ ⊢ B : tSort s ∥) : bool :=
  usage Σ (context_grades Γ) σ t &&
  conversion_answer (isconv_term_view wfΣ hInj hHeads hNorm hComparison hA hB (sort_typed hA)).

(** Completeness uses uniqueness up to a chain. At a shared sort the
    chain gives exactly the conversion required by [type_Conv]. *)
Theorem check_graded_type_iff σ {Γ t A B s}
    (ht : ∥ Σ ⨾ Γ ⊢ t : A ∥)
    (hA : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) (hB : ∥ Σ ⨾ Γ ⊢ B : tSort s ∥) :
  (check_graded_type σ ht hA hB = true) <~> ∥ graded_typing Σ Γ σ t B ∥.
Proof.
  unfold check_graded_type.
  split.
  - intro both. apply andb_true_iff in both as [used yes]. apply isconv_term_view_iff in yes.
    destruct ht as [typed], hB as [b], yes as [conv].
    apply sq. split; [eapply type_Conv; eassumption|exact used].
  - intros [[target used]]. apply andb_true_iff. split; [exact used|].
    apply isconv_term_view_iff.
    destruct wfΣ as [w], hNorm as [norm], hInj as [inj], hComparison as [cmp].
    destruct ht as [typed], hA as [a], hB as [b].
    exact (sq (chain_conversion_at_sort w norm inj cmp
      (typing_unique w _ _ _ _ typed target) a b (normal_sort_eqb_refl _ _))).
Qed.
End GradedCheck.
