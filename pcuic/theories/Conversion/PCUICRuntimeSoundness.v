(* Distributed under the terms of the MIT license. *)
(** Type safety, convergence and zero-use noninterference for erased code. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICDeepNormal PCUICNormalInjectivity PCUICUsage PCUICUsageTyping PCUICGlobalUsage
  PCUICGlobalTyping PCUICEvars PCUICGradedProgress PCUICGradedSafety PCUICGradedEval
  PCUICRuntimeErasure PCUICRuntimeGlobals PCUICRuntimeSimulation.

Definition execute Σ fuel t :=
  run_code (compile_globals Σ) fuel (erase_runtime Σ t).

Section Soundness.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (env : core_globals Σ = true)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (globals : check_globals Σ = true).

(** A target state represents a source reduct with the original type.
    If it stops, both states are values. Otherwise its next transition
    is witnessed by a type-preserving source step. *)
Definition safe_output t T v :=
  ∑ u, whred Σ [] t u × graded_typing Σ [] MMany u T ×
    (Σ ⨾ [] ⊢ t ≡ u : T) × (v = erase_runtime Σ u) ×
    (((code_step (compile_globals Σ) v = None) × (head_value v = true) × whnf Σ [] u) +
     (∑ w, (code_step (compile_globals Σ) v = Some (erase_runtime Σ w)) ×
            whred1 Σ [] u w × graded_typing Σ [] MMany w T))%type.

Theorem runtime_soundness fuel {t T} :
  core_term t = true -> graded_typing Σ [] MMany t T ->
  safe_output t T (execute Σ fuel t).
Proof.
  intros core typed.
  pose proof (run_head_trace wfΣ env hNorm hInj globals fuel core typed) as trace.
  destruct (core_whred wfΣ env hNorm hInj globals core typed trace) as [cu [tu conv]].
  unfold execute. rewrite (run_code_exact wfΣ hNorm hInj globals env fuel core typed).
  exists (run_head Σ fuel t). split; [exact trace|]. split; [exact tu|].
  split; [exact conv|]. split; [reflexivity|].
  destruct (core_progress wfΣ env hNorm hInj globals cu tu) as [[val nf]|[w [step [_ [tw _]]]]].
  - left. pose proof (erase_value Σ _ val) as v.
    exact (code_done _ _ v, (v, nf)).
  - right. exists w. exact (erase_whred1 wfΣ hNorm hInj globals cu tu step, (step, tw)).
Qed.

(** No assumption about a source trace or termination of the target. *)
Theorem runtime_convergence {t T s} :
  core_term t = true -> graded_typing Σ [] MMany t T ->
  Σ ⨾ [] ⊢ T : tSort s -> Sort.is_sprop s = false ->
  ∑ u n, whred Σ [] t u × whnf Σ [] u × graded_typing Σ [] MMany u T ×
    (Σ ⨾ [] ⊢ t ≡ u : T) × (head_value (erase_runtime Σ u) = true) ×
    (code_step (compile_globals Σ) (erase_runtime Σ u) = None) ×
    (forall more, execute Σ (n + more) t = erase_runtime Σ u).
Proof.
  intros core typed sorted ns.
  destruct (run_head_converges wfΣ env hNorm hInj globals core typed sorted ns)
    as [u [n [val [trace [tu stable]]]]].
  exists u, n. split; [exact trace|]. split; [now apply head_value_whnf|].
  split; [exact tu|]. split; [exact (core_whred wfΣ env hNorm hInj globals core typed trace).2.2|].
  pose proof (erase_value Σ _ val) as v. split; [exact v|]. split; [exact (code_done _ _ v)|].
  intro more. unfold execute. rewrite (run_code_exact wfΣ hNorm hInj globals env _ core typed).
  now rewrite stable.
Qed.

(** An inductive computation exposes the source constructor tag in the
    target. Masked arguments include only the observable field payloads. *)
Corollary runtime_inductive {t ind inst args s} :
  core_term t = true -> graded_typing Σ [] MMany t (tInd ind inst args) ->
  Σ ⨾ [] ⊢ tInd ind inst args : tSort s -> Sort.is_sprop s = false ->
  ∑ k v fields δ n,
    graded_typing Σ [] MMany (tConstruct ind k v fields) (tInd ind inst args) ×
    (runtime_constructor Σ ind k = Some δ) ×
    (forall more, execute Σ (n + more) t = tConstruct ind k [] (erased_args Σ δ fields)).
Proof.
  intros core typed sorted ns.
  destruct (run_inductive wfΣ env hNorm hInj globals core typed sorted ns)
    as [k [v [fields [n [tu stable]]]]].
  pose proof tu.2 as use. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
  destruct (runtime_constructor Σ ind k) as [δ|] eqn:ed; [|discriminate].
  exists k, v, fields, δ, n. split; [exact tu|]. split; [exact ed|].
  intro more. unfold execute. rewrite (run_code_exact wfΣ hNorm hInj globals env _ core typed).
  rewrite stable. cbn [erase_runtime]. now rewrite ed.
Qed.

(** The kernel checks the resolved syntax. The open check and solution
    store supply its usage derivation without rechecking usage. *)
Corollary resolved_runtime_soundness E θ open_term t T fuel :
  valid_solutions Σ E θ ->
  resolve_graded Σ E θ [] MMany open_term = Some t ->
  core_term t = true -> Σ ⨾ [] ⊢ t : T ->
  safe_output t T (execute Σ fuel t).
Proof.
  intros ok resolved core typed. apply runtime_soundness; [exact core|].
  exact (resolve_graded_typing wfΣ ok [] MMany open_term t T resolved typed).
Qed.

(** Dependency in the result type is allowed. Only ordinary typing is
    required of the two inputs to a zero slot. They may differ in both
    computation and runtime usage. *)
Theorem zero_noninterference {na s A b B x y} :
  runtime_grade na s = MZero ->
  graded_typing Σ [vass na s A] MMany b B ->
  Σ ⨾ [] ⊢ x : A -> Σ ⨾ [] ⊢ y : A ->
  core_term b = true -> core_term x = true -> core_term y = true ->
  forall fuel,
    erase_runtime Σ (run_head Σ fuel (b{0 := x})) =
    erase_runtime Σ (run_head Σ fuel (b{0 := y})).
Proof.
  intros zero body tx ty cb cx cy fuel.
  assert (px : graded_typing Σ [] MMany (b{0 := x}) (B{0 := x})).
  { eapply (graded_substitution0 wfΣ [] MMany na s x A b B); [exact body|].
    rewrite zero. exact (graded_static Σ [] x A tx). }
  assert (py : graded_typing Σ [] MMany (b{0 := y}) (B{0 := y})).
  { eapply (graded_substitution0 wfΣ [] MMany na s y A b B); [exact body|].
    rewrite zero. exact (graded_static Σ [] y A ty). }
  assert (closed_x : core_term (b{0 := x}) = true).
  { apply core_subst; [apply Bool.andb_true_iff; exact (conj cx eq_refl)|exact cb]. }
  assert (closed_y : core_term (b{0 := y}) = true).
  { apply core_subst; [apply Bool.andb_true_iff; exact (conj cy eq_refl)|exact cb]. }
  rewrite <- (run_code_exact wfΣ hNorm hInj globals env fuel closed_x px),
          <- (run_code_exact wfΣ hNorm hInj globals env fuel closed_y py).
  f_equal. apply (zero_irrelevance Σ b x y []). rewrite <- zero. exact body.2.
Qed.
End Soundness.

Corollary graded_program_soundness
    {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env} (env : core_globals Σ = true)
    (hNorm : Cert.DeepNormalizationIn (Σ, Monomorphic_ctx))
    (hInj : DeepTypeCtorInjStatement (Σ, Monomorphic_ctx))
    {t T} (core : core_term t = true) (program : graded_program Σ t T) :
  forall fuel, safe_output (Σ := (Σ, Monomorphic_ctx)) t T (execute Σ fuel t).
Proof.
  intro fuel. exact (runtime_soundness (Σ := (Σ, Monomorphic_ctx))
    program.1.1 env hNorm hInj program.1.2 fuel core program.2).
Qed.
