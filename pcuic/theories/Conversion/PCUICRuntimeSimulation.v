(* Distributed under the terms of the MIT license. *)
(** Lockstep simulation of open graded programs. The target
    machine sees only the erased term and compiled environment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICDeepNormal PCUICNormalInjectivity
  PCUICComputationalNormalSound PCUICUsage PCUICUsageTyping PCUICGlobalUsage
  PCUICGlobalTyping PCUICUsageReduction PCUICGradedReduction PCUICGradedProgress
  PCUICRuntimeFix PCUICRuntimeSpine PCUICRuntimeObservation PCUICOpenPreservation
  PCUICGradedSafety PCUICGradedEval PCUICRuntimeErasure PCUICRuntimeGlobals PCUICRuntimeCases.
Import ComputationalSoundness.

From MetaRocq.PCUIC Require Export PCUICRuntimeMachine.

Lemma erase_value Σ t : head_value t = true -> head_value (erase_runtime Σ t) = true.
Proof.
  destruct t; try discriminate; cbn [erase_runtime]; try reflexivity.
  - destruct (Sort.is_sprop sB); reflexivity.
  - destruct (runtime_constructor Σ ind n); reflexivity.
Qed.

Lemma code_done E t : head_value t = true -> code_step E t = None.
Proof. destruct t; try discriminate; reflexivity. Qed.

(** Unlike fuel-bounded execution, [advance] fails if the machine stops
    before the requested number of steps. *)
Fixpoint advance E L n t : option term :=
  match n with
  | 0 => Some t
  | S n => match local_step E L t with
           | Some u => advance E L n u
           | None => None
           end
  end.

Lemma advance_run E L n t u :
  advance E L n t = Some u ->
  forall more, run_local E L (n + more) t = run_local E L more u.
Proof.
  induction n in t |- *; cbn [advance Nat.add run_local].
  - intro e. now injection e as ->.
  - destruct (local_step E L t); [apply IHn|discriminate].
Qed.

Section Simulation.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (globals : check_globals Σ = true).

(** Either syntactic core membership or a computational result type
    rules out taking a step inside an erased proof. *)
Definition simulation_domain Γ t T :=
  ((core_term t = true) + observable (Σ := Σ) Γ T)%type.

Definition simulated j : Prop :=
  match j with
  | nj_step Γ t u => forall T, simulation_domain Γ t T ->
      graded_typing Σ Γ MMany t T ->
      local_step (compile_globals Σ) (compile_locals Σ Γ) (erase_runtime Σ t) = Some (erase_runtime Σ u)
  | _ => True
  end.

Lemma simulate_runtime j (h : normal_derivation Σ j) :
  runtime_path h = true -> simulated j.
Proof.
  induction h; cbn [runtime_path simulated] in *;
    try discriminate; try solve [intros; exact I]; intros path Ty domain [ht use].
  - apply Bool.negb_true_iff in path.
    destruct (beta_binders wfΣ hNorm hInj ht) as [_ [grade sort]].
    cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    cbn [erase_runtime]. rewrite <- sort, path in use |- *.
    apply Bool.andb_true_iff in use as [body _]. cbn [local_step].
    rewrite grade. f_equal. symmetry. exact (erase_one Σ _ _ _ (context_grades Γ) body).
  - apply Bool.andb_true_iff in use as [_ body]. cbn [erase_runtime local_step].
    f_equal. symmetry. exact (erase_one Σ _ _ _ (context_grades Γ) body).
  - eapply compiled_local; eassumption.
  - cbn [erase_runtime local_step]. rewrite erase_instance.
    eapply (compiled_constant wfΣ); eassumption.
  - apply Bool.negb_true_iff in path.
    match goal with hb : nth_error brs k = Some br |- _ =>
      destruct (erase_iota wfΣ globals hb path (ht, use)) as [pars [fields [hp [hf sim]]]] end.
    cbn [erase_runtime]. rewrite path, hp, hf. exact sim.
  - destruct domain as [core|obs].
    { cbn [core_term] in core. apply core_mkApps in core. discriminate. }
    destruct (observe_projection wfΣ hNorm hInj (ht, use)) as [oc tc].
    pose proof (observe_spine wfΣ hNorm hInj oc tc.1) as vis.
    destruct (visible_usage Σ (context_grades Γ) args _ vis tc.2) as [head _].
    cbn [erase_runtime]. rewrite !visible_erase by exact vis.
    apply machine_cofix with (n := narg). exact (erase_unfold_cofix Σ (context_grades Γ) _ _ _ _ e head).
  - destruct (erase_projection (Σ := Σ) (p := p) (u := u) (pars := pars) (s := s)
      (args := args) (v := u') (γ := context_grades Γ) use e) as [δ [hc eq]].
    cbn [erase_runtime]. rewrite hc. exact eq.
  - destruct domain as [core|obs]; [apply core_mkApps in core; discriminate|].
    pose proof (observe_spine wfΣ hNorm hInj obs ht) as vis.
    destruct (visible_usage Σ (context_grades Γ) args _ vis use) as [head _].
    rewrite !visible_erase by exact vis.
    eapply machine_unfold; [exact (erase_unfold_fix Σ (context_grades Γ) _ _ _ _ e head)|].
    exact (erase_guard Σ (context_grades Γ) args _ _ _ vis use e1 path e0).
  - destruct domain as [core|obs]; [apply core_mkApps in core; discriminate|].
    apply Bool.andb_true_iff in path as [ret sub].
    assert (nth : nth_error (pre ++ a :: suffix) narg = Some a).
    { rewrite <- e0, List.nth_error_app2 by reflexivity. now rewrite Nat.sub_diag. }
    destruct (observe_guard wfΣ hNorm hInj obs (ht, use) e nth)
      as [_ [ind [u [pars [oa ta]]]]].
    pose proof (IHh sub _ (inr oa) ta) as step.
    pose proof (observe_spine wfΣ hNorm hInj obs ht) as vis.
    destruct (visible_usage Σ (context_grades Γ) _ _ vis use) as [head _].
    assert (vis' : visible (pre ++ replace_arg a a' :: suffix) = true).
    { unfold visible in *. rewrite List.forallb_app in vis |- *. exact vis. }
    rewrite (visible_erase Σ _ _ vis), (visible_erase Σ _ _ vis').
    rewrite !List.map_app. cbn [map].
    pose proof (erase_unfold_fix Σ (context_grades Γ) _ _ _ _ e head) as unrolled.
    unfold retained_argument in ret. destruct a as [na sa sb A B arg].
    unfold erase_node, replace_arg. cbn [aa_arg aa_name aa_sdom] in ret, step |- *.
    destruct (runtime_grade na sa) eqn:grade; [discriminate|].
    eapply machine_guard; [exact unrolled|now rewrite List.length_map|exact step].
  - apply Bool.andb_true_iff in path as [ns sub]. apply Bool.negb_true_iff in ns.
    cbn [usage at_grade runtime_usage runtime_usage_in] in use. rewrite ns in use.
    apply Bool.andb_true_iff in use as [uf _].
    assert (df : simulation_domain Γ f (tProd na sA sB A B)).
    { destruct domain as [core|obs].
      - left. cbn [core_term] in core. rewrite !Bool.andb_true_iff in core. exact (proj2 (proj1 core)).
      - right. exact (observe_app wfΣ hNorm hInj obs ht).2. }
    cbn [erase_runtime]. rewrite ns. cbn [local_step].
    now rewrite (IHh sub _ df (annotated_app_head ht, uf)).
  - apply Bool.andb_true_iff in path as [ns sub]. apply Bool.negb_true_iff in ns.
    pose proof use as whole.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [_ [hc _]]]]]].
    cbn [usage at_grade runtime_usage runtime_usage_in] in use. rewrite ns in use.
    cbn [erase_runtime]. rewrite ns.
    destruct (runtime_case_parameters Σ (ci_ind ci)); [|discriminate].
    rewrite !Bool.andb_true_iff in use. destruct use as [[_ uc] _].
    assert (dc : simulation_domain Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))).
    { destruct domain as [core|obs].
      - left. cbn [core_term] in core. rewrite !Bool.andb_true_iff in core.
        exact (proj2 (proj1 (proj1 core))).
      - right. exact (observe_case wfΣ hNorm hInj obs (ht, whole)).2.1. }
    cbn [local_step]. now rewrite (IHh sub _ dc (hc, uc)).
  - destruct (observe_projection wfΣ hNorm hInj (ht, use)) as [oc tc].
    cbn [erase_runtime local_step]. now rewrite (IHh path _ (inr oc) tc).
Qed.

(** Any step in the upstream relation suffices. *)
Theorem erase_whred1 {t u T} :
  core_term t = true -> graded_typing Σ [] MMany t T -> whred1 Σ [] t u ->
  code_step (compile_globals Σ) (erase_runtime Σ t) = Some (erase_runtime Σ u).
Proof.
  intros core typed step.
  destruct (core_next wfΣ hNorm hInj core typed step) as [h ok].
  exact (simulate_runtime _ h ok T (inl core) typed).
Qed.

Theorem simulate_open_step {Γ t u T} :
  observable (Σ := Σ) Γ T -> graded_typing Σ Γ MMany t T -> whred1 Σ Γ t u ->
  local_step (compile_globals Σ) (compile_locals Σ Γ) (erase_runtime Σ t) =
    Some (erase_runtime Σ u).
Proof.
  intros obs typed step.
  exact (simulate_runtime _ step (open_step wfΣ hNorm hInj globals step obs typed)
    T (inr obs) typed).
Qed.

Theorem simulate_observed_step {t u T} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T -> whred1 Σ [] t u ->
  code_step (compile_globals Σ) (erase_runtime Σ t) = Some (erase_runtime Σ u).
Proof.
  intros obs typed step.
  exact (simulate_open_step obs typed step).
Qed.

(** Count just the transitions at the root of the trace. Reductions of
    the function or a guard happen in the same machine transition. *)
Fixpoint trace_length {j} (h : normal_derivation Σ j) : nat :=
  match h with
  | dn_red_step _ _ _ _ _ rest => S (trace_length rest)
  | _ => 0
  end.

Definition execute_open Γ fuel t :=
  run_local (compile_globals Σ) (compile_locals Σ Γ) fuel (erase_runtime Σ t).

Definition counts j : normal_derivation Σ j -> Prop :=
  match j as j' return normal_derivation Σ j' -> Prop with
  | nj_red Γ t u => fun h => check_lets Σ Γ = true ->
      forall T, observable (Σ := Σ) Γ T -> graded_typing Σ Γ MMany t T ->
      advance (compile_globals Σ) (compile_locals Σ Γ) (trace_length h) (erase_runtime Σ t) =
        Some (erase_runtime Σ u)
  | _ => fun _ => True
  end.

Lemma count_steps j (h : normal_derivation Σ j) : counts j h.
Proof.
  induction h; cbn [counts] in *; try exact I; [intros; reflexivity|].
  intros local Ty obs typed. cbn [trace_length advance].
  rewrite (simulate_open_step obs typed h1).
  pose proof (open_step wfΣ hNorm hInj globals h1 obs typed) as ok.
  exact (IHh2 local _ obs (graded_whred1 wfΣ hNorm hInj globals h1 ok local typed).1).
Qed.

Theorem simulate_open_trace {Γ t u T} (h : whred Σ Γ t u) :
  check_lets Σ Γ = true -> observable (Σ := Σ) Γ T -> graded_typing Σ Γ MMany t T ->
  forall more, execute_open Γ (trace_length h + more) t = execute_open Γ more u.
Proof.
  intros local obs typed.
  exact (advance_run _ _ _ _ _ (count_steps _ h local T obs typed)).
Qed.

Context (env : core_globals Σ = true).

(** Equality of options also rules out extra target steps. *)
Theorem code_step_exact {t T} :
  core_term t = true -> graded_typing Σ [] MMany t T ->
  code_step (compile_globals Σ) (erase_runtime Σ t) =
    option_map (erase_runtime Σ) (head_step Σ t).
Proof.
  intros core typed.
  destruct (head_step_spec wfΣ env hNorm hInj globals core typed)
    as [[val done]|[u [e [step _]]]].
  - rewrite done. apply code_done. now apply erase_value.
  - rewrite e. exact (erase_whred1 core typed step).
Qed.

Theorem reflect_code_step {t T v} :
  core_term t = true -> graded_typing Σ [] MMany t T ->
  code_step (compile_globals Σ) (erase_runtime Σ t) = Some v ->
  ∑ u, whred1 Σ [] t u × (core_term u = true) × graded_typing Σ [] MMany u T ×
       (v = erase_runtime Σ u).
Proof.
  intros core typed. rewrite (code_step_exact core typed).
  destruct (head_step_spec wfΣ env hNorm hInj globals core typed)
    as [[_ done]|[u [e [step [cu tu]]]]].
  - rewrite done. discriminate.
  - rewrite e. intro eq. inversion eq. exists u. exact (step, (cu, (tu, eq_refl))).
Qed.

Theorem code_stops {t T} :
  core_term t = true -> graded_typing Σ [] MMany t T ->
  (code_step (compile_globals Σ) (erase_runtime Σ t) = None <-> head_value t = true).
Proof.
  intros core typed. split; [|intro val; apply code_done; now apply erase_value].
  destruct (head_step_spec wfΣ env hNorm hInj globals core typed)
    as [[val _]|[u [_ [step _]]]]; [trivial|].
  rewrite (erase_whred1 core typed step). discriminate.
Qed.

(** No fuel offset or catch-up steps are needed. *)
Theorem run_code_exact fuel {t T} :
  core_term t = true -> graded_typing Σ [] MMany t T ->
  run_code (compile_globals Σ) fuel (erase_runtime Σ t) =
    erase_runtime Σ (run_head Σ fuel t).
Proof.
  induction fuel as [|n ih] in t |- *; intros core typed; [reflexivity|].
  rewrite run_code_S. cbn [run_head]. rewrite (code_step_exact core typed).
  destruct (head_step_spec wfΣ env hNorm hInj globals core typed)
    as [[_ done]|[u [e [_ [cu tu]]]]].
  - now rewrite done.
  - rewrite e. exact (ih _ cu tu).
Qed.

Definition simulates_trace j : Type :=
  match j with
  | nj_red Γ t u => Γ = [] -> core_term t = true -> forall T,
      graded_typing Σ [] MMany t T ->
      ∑ fuel, (run_head Σ fuel t = u) ×
        (run_code (compile_globals Σ) fuel (erase_runtime Σ t) = erase_runtime Σ u)
  | _ => unit
  end.

Theorem simulate_trace j (h : normal_derivation Σ j) : simulates_trace j.
Proof.
  induction h; cbn [simulates_trace] in *; try exact tt.
  - intros. exists 0. split; reflexivity.
  - intros -> core Ty typed.
    destruct (core_next wfΣ hNorm hInj core typed h1) as [step ok].
    pose proof (core_step wfΣ env _ step ok typed.2 core) as cu.
    pose proof (graded_whred1 wfΣ hNorm hInj globals step ok eq_refl typed).1 as tu.
    destruct (IHh2 eq_refl cu Ty tu) as [n [source target]].
    exists (S n). rewrite run_code_S. cbn [run_head].
    rewrite (computes_runtime wfΣ _ step ok eq_refl core), (erase_whred1 core typed step).
    exact (source, target).
Qed.

Corollary erase_whred {t u T} :
  core_term t = true -> graded_typing Σ [] MMany t T -> whred Σ [] t u ->
  ∑ fuel, (run_head Σ fuel t = u) ×
    (run_code (compile_globals Σ) fuel (erase_runtime Σ t) = erase_runtime Σ u).
Proof. intros core typed trace. exact (simulate_trace _ trace eq_refl core T typed). Qed.
End Simulation.
