(* Distributed under the terms of the MIT license. *)
(** Closed inputs with actual PCUIC typing derivations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses PCUICGlobalTypingTests.
From MetaRocq.PCUIC.Conversion Require Import PCUICArityRaise PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICGradedCheck PCUICGradedProgramCheck.
Set Default Goal Selector "!".

Section Tests.
#[local] Existing Instance sprop_checker_flags.
Context {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
Local Definition ann ρ := mkBindAnnMult nAnon Relevant ρ.
Local Definition U := tSort Sort.type0.
Local Definition s := Sort.super Sort.type0.
Local Definition ident ρ := tLambda (ann ρ) s s U U (tRel 0).
Local Definition arr na := tProd na s s U U.

Section Inputs.
Context (Σ : global_env_ext).
Local Lemma domain (name : name) ρ :
  lift_typing typing Σ [] (j_vass_s (mkBindAnnMult name Relevant ρ) U s).
Proof.
  split; [exact tt|]. exists s. split.
  - apply type_Sort; [constructor|apply wf_sort_type0].
  - constructor. split; reflexivity.
Qed.

Local Lemma sorted name ρ :
  Σ ⨾ [] ⊢ arr (mkBindAnnMult name Relevant ρ) : tSort (Sort.sort_of_product s s).
Proof.
  apply type_Prod; [apply domain|]. apply type_Sort; [|apply wf_sort_type0].
  apply All_local_env_c_of, localenv_cons_abs; [constructor|apply domain].
Qed.

Local Lemma typed ρ : Σ ⨾ [] ⊢ ident ρ : arr (ann ρ).
Proof.
  assert (hw : wf_local Σ [vass (ann ρ) s U]).
  { apply localenv_cons_abs; [constructor|apply domain]. }
  apply type_Lambda; [apply domain|apply type_Sort; [exact hw|apply wf_sort_type0]|].
  exact (type_Rel Σ _ 0 _ hw eq_refl).
Qed.

End Inputs.

Local Abbreviation Σ := (empty_global_env, Monomorphic_ctx).
Context (wfΣ : ∥ wf empty_global_env ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥)
  (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Local Definition test σ ρ name ρ' :=
  check_graded_type (Σ := Σ) wfΣ hInj hHeads hNorm hComparison σ
    (sq (typed Σ ρ)) (sq (sorted Σ nAnon ρ)) (sq (sorted Σ name ρ')).

Example static_zero_identity : test MZero MZero nAnon MZero = true.
Proof. reflexivity. Qed.

Example runtime_zero_identity : test MMany MZero nAnon MZero = false.
Proof. reflexivity. Qed.

(** Usage succeeds in both examples, so the comparison decides. *)
Example changed_grade : test MMany MMany nAnon MZero = false.
Proof. vm_compute. reflexivity. Qed.

Example renamed_binder : test MMany MMany (nNamed "x") MMany = true.
Proof. vm_compute. reflexivity. Qed.

Example no_grade_raise : Raise Σ [] (arr (ann MMany)) (arr (ann MZero)) -> False.
Proof.
  intros raised. destruct wfΣ as [w], hNorm as [norm], hInj as [inj].
  pose proof (raise_prod_annot (Σ := Σ) w norm inj (sorted Σ nAnon MMany) (sorted Σ nAnon MZero) raised) as same.
  discriminate same.
Qed.

Example runtime_program :
  check_graded_program wfΣ hInj hHeads hNorm hComparison
    (sq (typed Σ MMany)) (sq (sorted Σ nAnon MMany)) (sq (sorted Σ nAnon MMany)) = true.
Proof. reflexivity. Qed.
(** The same good term in a statically well-formed signature containing
    an unrestricted export of the zero-use identity. *)
Local Abbreviation bad := (GlobalProgramTests.env MMany MZero, Monomorphic_ctx).
Example invalid_export
    (inj : ∥ DeepTypeCtorInjStatement bad ∥)
    (heads : ∥ DeclarativeNeutralInjectivity bad ∥)
    (norm : ∥ TypingCertificates.DeepNormalizationIn bad ∥)
    (cmp : ∥ DeclarativeComparisonInjectivity bad ∥) :
  check_graded_program (sq (GlobalProgramTests.identity_wf MMany MZero)) inj heads norm cmp
    (sq (typed bad MMany)) (sq (sorted bad nAnon MMany)) (sq (sorted bad nAnon MMany)) = false.
Proof. reflexivity. Qed.
End Tests.
