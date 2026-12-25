(* Distributed under the terms of the MIT license. *)
(** From local hole obligations to the same runtime guarantee as a
    closed program. No kernel typing premise on the expanded body. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSubslet
  PCUICUsage PCUICUsageTyping PCUICGlobalUsage PCUICGlobalTyping
  PCUICEvars PCUICEvarSubstitution PCUICDeepNormal PCUICNormalInjectivity
  PCUICGradedEval PCUICComputationalNormalCertification
  PCUICRuntimeObservation PCUICRuntimeErasure PCUICRuntimeSimulation
  PCUICRuntimeNoninterference PCUICOpenSoundness PCUICResultSafety.

Section Programs.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

Theorem resolved_program_guarantee {env : global_env}
    (valid : graded_wf env)
    (norm : Cert.DeepNormalizationIn (env, Monomorphic_ctx))
    (inj : DeepTypeCtorInjStatement (env, Monomorphic_ctx))
    (heads : DeclarativeNeutralInjectivity (env, Monomorphic_ctx))
    {E θ Δ xs ys t T}
    (ok : valid_solutions (env, Monomorphic_ctx) E θ)
    (holes : hole_spine (Σ := (env, Monomorphic_ctx)) (E := E) (θ := θ) [] MMany Δ xs ys)
    (clean : ground t = true)
    (typed : graded_typing (env, Monomorphic_ctx) Δ MMany t T)
    (use : open_usage env E [] MMany (subst0 xs t) = true) :
  (resolve_graded env E θ [] MMany (subst0 xs t) = Some (subst0 ys t)) ×
  program_guarantee (env, Monomorphic_ctx) (subst0 ys t) (subst0 ys T).
Proof.
  assert (local : wf_local (env, Monomorphic_ctx) []) by constructor.
  destruct (resolve_telescope (Σ := (env, Monomorphic_ctx)) valid.1 ok local holes clean typed use) as [eq ht].
  exact (eq, graded_program_guarantee norm inj heads (valid, ht)).
Qed.

(** Compare executions of what the resolver actually returns. Two
    stores may disagree even on the types after substitution. We need
    agreement only on the erased code of retained arguments. *)
Theorem resolved_noninterference {Σ : global_env_ext} (wfΣ : wf Σ)
    (norm : Cert.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ)
    (globals : check_globals Σ = true)
    {E θ φ Γ Δ xs ys zs t T p q u v}
    (local : wf_local Σ Γ) (lets : check_lets Σ Γ = true)
    (ok : valid_solutions Σ E θ) (ok' : valid_solutions Σ E φ)
    (left : hole_spine (Σ := Σ) (E := E) (θ := θ) Γ MMany Δ xs ys)
    (right : hole_spine (Σ := Σ) (E := E) (θ := φ) Γ MMany Δ xs zs)
    (agree : same_inputs Σ Δ ys zs)
    (clean : ground t = true) (typed : graded_typing Σ Δ MMany t T)
    (rp : resolve_graded Σ E θ (context_grades Γ) MMany (subst0 xs t) = Some p)
    (rq : resolve_graded Σ E φ (context_grades Γ) MMany (subst0 xs t) = Some q)
    (op : observable (Σ := Σ) Γ (subst0 ys T))
    (oq : observable (Σ := Σ) Γ (subst0 zs T))
    (h : whred Σ Γ p u) (h' : whred Σ Γ q v) :
  Cert.whnf Σ Γ u -> Cert.whnf Σ Γ v ->
  trace_length h = trace_length h' /\ erase_runtime Σ u = erase_runtime Σ v.
Proof.
  assert (use : open_usage Σ E (context_grades Γ) MMany (subst0 xs t) = true).
  { unfold resolve_graded in rp. destruct (open_usage _ _ _ _ _); congruence. }
  destruct (resolve_telescope wfΣ ok local left clean typed use) as [ep tp].
  destruct (resolve_telescope wfΣ ok' local right clean typed use) as [eq tq].
  rewrite ep in rp. rewrite eq in rq. injection rp as <-. injection rq as <-.
  assert (same : erase_runtime Σ (subst0 ys t) = erase_runtime Σ (subst0 zs t)).
  { apply (erase_same_inputs Σ Δ); [| |exact agree|exact typed.2].
    - exact (eq_sym (subslet_length (hole_spine_sound wfΣ ok _ _ _ _ _ left).2.1)).
    - exact (eq_sym (subslet_length (hole_spine_sound wfΣ ok' _ _ _ _ _ right).2.1)). }
  exact (open_noninterference wfΣ norm inj globals wfΣ norm inj globals eq_refl
    lets lets eq_refl op tp oq tq same h h').
Qed.
End Programs.
