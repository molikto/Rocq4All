(* Distributed under the terms of the MIT license. *)
(** Preservation along arbitrary upstream weak-head derivations in open
    contexts. No choice of a normalization certificate is required. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
  PCUICCumulativitySpec PCUICGlobalEnv PCUICAnnotatedSpine PCUICAnnotatedProjection
  PCUICDeepNormal PCUICNormalInjectivity PCUICDeepNormalDeterminism
  PCUICComputationalNormalSound PCUICUsage PCUICUsageTyping PCUICGlobalUsage
  PCUICGlobalTyping PCUICGradedReduction PCUICGradedProgress PCUICGradedEval
  PCUICRuntimeSpine PCUICRuntimeObservation.
Import ComputationalSoundness.

Section Traces.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (globals : check_globals Σ = true).

Definition open_path j : normal_derivation Σ j -> Prop :=
  match j as j' return normal_derivation Σ j' -> Prop with
  | nj_step Γ t u => fun h => forall T, observable (Σ := Σ) Γ T ->
      graded_typing Σ Γ MMany t T -> runtime_path h = true
  | nj_red Γ t u => fun h => check_lets Σ Γ = true ->
      forall T, observable (Σ := Σ) Γ T ->
      graded_typing Σ Γ MMany t T -> runtime_path h = true
  | _ => fun _ => True
  end.

Lemma open_paths j (h : normal_derivation Σ j) : open_path j h.
Proof.
  induction h; cbn [open_path runtime_path] in *;
    try solve [exact I | intros; reflexivity];
    try match goal with
    | |- forall T, observable _ T -> _ => intros Ty obs typed
    end.
  - now rewrite (observe_app wfΣ hNorm hInj obs typed.1).1.
  - now rewrite (observe_case wfΣ hNorm hInj obs typed).1.
  - exfalso. exact (no_irrelevant_case wfΣ hNorm hInj obs typed
      (ic_declared d) (ic_relevance d)).
  - exact (observe_guard wfΣ hNorm hInj obs typed e e1).1.
  - assert (nth : nth_error (pre ++ a :: suffix) narg = Some a).
    { rewrite <- e0, List.nth_error_app2 by reflexivity. now rewrite Nat.sub_diag. }
    destruct (observe_guard wfΣ hNorm hInj obs typed e nth)
      as [ret [ind [u [pars [oa ta]]]]].
    now rewrite ret, (IHh _ oa ta).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - destruct (observe_app wfΣ hNorm hInj obs typed.1) as [ns ofn].
    pose proof typed.2 as use. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rewrite ns in use. apply Bool.andb_true_iff in use as [uf _].
    now rewrite ns, (IHh _ ofn (annotated_app_head typed.1, uf)).
  - destruct (observe_case wfΣ hNorm hInj obs typed) as [ns [oc tc]].
    now rewrite ns, (IHh _ oc tc).
  - destruct (observe_projection wfΣ typed) as [oc tc]. exact (IHh _ oc tc).
  - intros local Ty obs typed.
    pose proof (IHh1 _ obs typed) as ok.
    pose proof (graded_whred1 wfΣ hNorm hInj globals h1 ok local typed).1 as tu.
    now rewrite ok, (IHh2 local _ obs tu).
  - exfalso. exact (observable_no_lift wfΣ hNorm hInj obs typed.1).
  - exfalso. exact (observable_no_lift wfΣ hNorm hInj obs typed.1).
  - exfalso. exact (observable_no_lift wfΣ hNorm hInj obs typed.1).
  - exfalso. exact (observable_no_lift wfΣ hNorm hInj obs typed.1).
  - pose proof (observe_app wfΣ hNorm hInj obs typed.1).1 as ns.
    pose proof typed.2 as use. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rewrite ns in use. discriminate.
  - discriminate (typed.2).
  - discriminate (typed.2).
  - discriminate (typed.2).
Qed.

Theorem open_step {Γ t u T} (step : whred1 Σ Γ t u) :
  observable (Σ := Σ) Γ T -> graded_typing Σ Γ MMany t T -> runtime_path step = true.
Proof. exact (open_paths _ step T). Qed.

Theorem open_preservation {Γ t u T} (trace : whred Σ Γ t u) :
  check_lets Σ Γ = true -> observable (Σ := Σ) Γ T ->
  graded_typing Σ Γ MMany t T ->
  graded_typing Σ Γ MMany u T × (Σ ⨾ Γ ⊢ t ≡ u : T).
Proof.
  intros local obs typed.
  exact (graded_whred wfΣ hNorm hInj globals trace
    (open_paths _ trace local T obs typed) local typed).
Qed.
End Traces.
