(* Distributed under the terms of the MIT license. *)
(** Weak-head subject reduction at the grade demanded by the result.
    The static case uses the upstream computational soundness theorem,
    including its neutral injectivity hypothesis. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICUsage PCUICUsageTyping PCUICGlobalUsage PCUICGlobalTyping PCUICGradedEval
  PCUICDeepNormal PCUICNormalInjectivity PCUICComputationalNormalCertification
  PCUICRuntimeObservation PCUICResultClassification PCUICOpenPreservation
  PCUICRuntimeSoundness PCUICRecursiveSoundness PCUICRuntimeValues
  PCUICRuntimeErasure PCUICRuntimeSimulation.

Section Results.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hHeads : DeclarativeNeutralInjectivity Σ)
  (globals : check_globals Σ = true).

Definition result_grade Γ T ρ :=
  match ρ with
  | MZero => static_result (Σ := Σ) Γ T
  | MMany => observable (Σ := Σ) Γ T
  end.

Lemma result_grade_unique {Γ t T ρ ρ'} :
  Σ ⨾ Γ ⊢ t : T -> result_grade Γ T ρ -> result_grade Γ T ρ' -> ρ = ρ'.
Proof.
  intros ht a b. destruct ρ, ρ'; try reflexivity; exfalso;
    eapply (static_not_observable wfΣ hNorm hInj ht); eassumption.
Qed.

(** Choose the grade once, before the reduction. No syntactic restriction
    on the source or intermediate terms, and no trace filter. *)
Theorem result_preservation {Γ t u T σ ρ} :
  check_lets Σ Γ = true -> result_grade Γ T ρ ->
  graded_typing Σ Γ (mult_mul σ ρ) t T -> whred Σ Γ t u ->
  graded_typing Σ Γ (mult_mul σ ρ) u T × (Σ ⨾ Γ ⊢ t ≡ u : T).
Proof.
  intros local grade typed trace.
  destruct σ, ρ; try exact (open_preservation wfΣ hNorm hInj globals trace local grade typed).
  all: destruct (ComputationalCertification.computation_red_sound
    wfΣ hNorm hInj hHeads trace typed.1) as [tu conv];
    exact (graded_static Σ Γ u T tu, conv).
Qed.

(** The conclusion keeps the original PCUIC type and conversion even
    when the demanded grade is zero. *)
Theorem classify_preservation {Γ t T σ} :
  check_lets Σ Γ = true -> graded_typing Σ Γ σ t T ->
  ∑ ρ, result_grade Γ T ρ × graded_typing Σ Γ (mult_mul σ ρ) t T ×
    (forall u, whred Σ Γ t u ->
      graded_typing Σ Γ (mult_mul σ ρ) u T × (Σ ⨾ Γ ⊢ t ≡ u : T)).
Proof.
  intros local typed.
  destruct (classify_result wfΣ hNorm hInj typed.1) as [static|obs].
  - exists MZero. split; [exact static|].
    assert (source : graded_typing Σ Γ (mult_mul σ MZero) t T)
      by (destruct σ; exact (graded_static Σ Γ t T typed.1)).
    exact (source, fun u => result_preservation (σ := σ) (ρ := MZero) (u := u) local static source).
  - exists MMany. split; [exact obs|].
    assert (source : graded_typing Σ Γ (mult_mul σ MMany) t T) by (destruct σ; exact typed).
    exact (source, fun u => result_preservation (σ := σ) (ρ := MMany) (u := u) local obs source).
Qed.
End Results.

(** Every accepted program has a definite classification. A computation
    has both finite-fuel safety and convergence to a source value.
    A static result carries the evidence for erasing it. *)
Definition program_guarantee {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) t T :=
  ∑ ρ, result_grade (Σ := Σ) [] T ρ × graded_typing Σ [] ρ t T ×
    (forall u, whred Σ [] t u ->
      graded_typing Σ [] ρ u T × (Σ ⨾ [] ⊢ t ≡ u : T)) ×
    (ρ = MMany ->
      (forall fuel, machine_safe (Σ := Σ) t T (execute Σ fuel t)) ×
      (∑ u, ∑ h : whred Σ [] t u, runtime_value u × runtime_value (erase_runtime Σ u) ×
        (forall more, execute Σ (trace_length h + more) t = erase_runtime Σ u))).

Theorem graded_program_guarantee
    {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {env : global_env}
    (norm : Cert.DeepNormalizationIn (env, Monomorphic_ctx))
    (inj : DeepTypeCtorInjStatement (env, Monomorphic_ctx))
    (heads : DeclarativeNeutralInjectivity (env, Monomorphic_ctx))
    {t T} (program : graded_program env t T) :
  program_guarantee (env, Monomorphic_ctx) t T.
Proof.
  pose (Σ := (env, Monomorphic_ctx) : global_env_ext).
  destruct program as [[wfΣ globals] typed].
  destruct (classify_preservation (Σ := Σ) (Γ := []) wfΣ norm inj heads globals eq_refl typed)
    as [ρ [grade [source preserved]]].
  exists ρ. refine (grade, (source, (preserved, _))).
  intro eq. subst ρ. split.
  - exact (machine_soundness (Σ := Σ) wfΣ norm inj globals grade typed).
  - destruct (machine_exact_convergence (Σ := Σ) wfΣ norm inj globals grade typed)
      as [u [h [_ [_ result]]]].
    exists u, h. exact result.
Qed.
