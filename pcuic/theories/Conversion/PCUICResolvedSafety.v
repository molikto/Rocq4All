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
End Programs.
