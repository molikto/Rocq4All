(* Distributed under the terms of the MIT license. *)
(** Connect checking of closed, statically typed inputs to the erased machine. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalUsage PCUICGlobalTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICRuntimeObservation
  PCUICRuntimeSoundness PCUICRecursiveSoundness PCUICResultSafety.
From MetaRocq.SafeChecker Require Import PCUICGradedCheck.
Set Default Goal Selector "!".

Section Programs.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {env : global_env}.
Local Abbreviation Σ := (env, Monomorphic_ctx).
Context (wfΣ : ∥ wf env ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥)
  (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  {t A B s} (ht : ∥ Σ ⨾ [] ⊢ t : A ∥)
  (hA : ∥ Σ ⨾ [] ⊢ A : tSort s ∥) (hB : ∥ Σ ⨾ [] ⊢ B : tSort s ∥).

Definition check_graded_program : bool :=
  check_globals env &&
  check_graded_type (Σ := Σ) wfΣ hInj hHeads hNorm hComparison MMany ht hA hB.

Theorem check_graded_program_iff :
  (check_graded_program = true) <~> ∥ graded_program env t B ∥.
Proof.
  unfold check_graded_program. split.
  - intro both. apply andb_true_iff in both as [globals yes]. apply check_graded_type_iff in yes.
    destruct wfΣ as [w], yes as [typed]. exact (sq ((w, globals), typed)).
  - intros [[[_ globals] typed]]. apply andb_true_iff. split; [exact globals|].
    apply check_graded_type_iff. exact (sq typed).
Qed.

Corollary check_graded_program_machine_soundness :
  check_graded_program = true -> observable (Σ := Σ) [] B ->
  forall fuel, ∥ machine_safe (Σ := Σ) t B (execute env fuel t) ∥.
Proof.
  intros yes obs fuel. apply check_graded_program_iff in yes.
  destruct yes as [program], hNorm as [norm], hInj as [inj].
  exact (sq (graded_program_machine_soundness norm inj program obs fuel)).
Qed.

Corollary check_graded_program_guarantee :
  check_graded_program = true -> ∥ program_guarantee Σ t B ∥.
Proof.
  intro yes. apply check_graded_program_iff in yes.
  destruct yes as [program], hNorm as [norm], hInj as [inj], hHeads as [heads].
  exact (sq (graded_program_guarantee norm inj heads program)).
Qed.
End Programs.
