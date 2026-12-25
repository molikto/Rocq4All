(* Distributed under the terms of the MIT license. *)
(** Bidirectional correspondence for open programs, counting even the
    steps that leave the erased syntax unchanged. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICDeepNormal PCUICNormalInjectivity PCUICComputationalNormalSound
  PCUICUsage PCUICUsageTyping PCUICGlobalUsage PCUICGlobalTyping PCUICGradedReduction PCUICGradedEval
  PCUICRuntimeErasure PCUICRuntimeGlobals PCUICRuntimeObservation PCUICRuntimeCertificate
  PCUICOpenPreservation PCUICRuntimeSimulation PCUICOpenNormal.
Import ComputationalSoundness.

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

Lemma advance_length E L n m t u v :
  advance E L n t = Some u -> local_step E L u = None ->
  advance E L m t = Some v -> local_step E L v = None ->
  n = m /\ u = v.
Proof.
  induction n in m, t |- *; destruct m; cbn [advance]; intros en nu em nv.
  - split; congruence.
  - injection en as ->. rewrite nu in em. discriminate.
  - injection em as ->. rewrite nv in en. discriminate.
  - destruct (local_step E L t) eqn:step; [|discriminate].
    destruct (IHn _ _ en nu em nv). split; congruence.
Qed.

Section Traces.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (globals : check_globals Σ = true).

Definition first_open j : Type :=
  match j with
  | nj_red Γ t u => Cert.whnf Σ Γ u -> Cert.whnf Σ Γ t + (∑ v, whred1 Σ Γ t v)
  | _ => unit
  end.

Lemma first_open_step j (h : normal_derivation Σ j) : first_open j.
Proof.
  induction h; cbn [first_open] in *; try exact tt.
  - intro nf. now left.
  - intro. right. now exists u.
Qed.

Theorem open_progress {Γ t T} :
  check_lets Σ Γ = true -> observable (Σ := Σ) Γ T -> graded_typing Σ Γ MMany t T ->
  (Cert.whnf Σ Γ t ×
    (local_step (compile_globals Σ) (compile_locals Σ Γ) (erase_runtime Σ t) = None)) +
  (∑ u, whred1 Σ Γ t u × graded_typing Σ Γ MMany u T × (Σ ⨾ Γ ⊢ t ≡ u : T) ×
    (local_step (compile_globals Σ) (compile_locals Σ Γ) (erase_runtime Σ t) =
      Some (erase_runtime Σ u))).
Proof.
  intros local obs typed.
  destruct (observed_reduction wfΣ hNorm hInj globals local obs typed)
    as [v [trace [_ [nf _]]]].
  destruct (first_open_step _ trace nf) as [done|[u step]].
  - left. exact (done, erase_open_normal wfΣ hNorm hInj done obs typed).
  - right. exists u. split; [exact step|].
    pose proof (open_step wfΣ hNorm hInj globals step obs typed) as ok.
    destruct (graded_whred1 wfΣ hNorm hInj globals step ok local typed) as [tu conv].
    exact (tu, (conv, simulate_open_step wfΣ hNorm hInj globals obs typed step)).
Qed.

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
  rewrite (simulate_open_step wfΣ hNorm hInj globals obs typed h1).
  pose proof (open_step wfΣ hNorm hInj globals h1 obs typed) as ok.
  exact (IHh2 local _ obs (graded_whred1 wfΣ hNorm hInj globals h1 ok local typed).1).
Qed.

Theorem reflect_open_steps n {Γ t T v} :
  check_lets Σ Γ = true -> observable (Σ := Σ) Γ T -> graded_typing Σ Γ MMany t T ->
  advance (compile_globals Σ) (compile_locals Σ Γ) n (erase_runtime Σ t) = Some v ->
  ∑ u, ∑ h : whred Σ Γ t u, (trace_length h = n) × graded_typing Σ Γ MMany u T ×
    (Σ ⨾ Γ ⊢ t ≡ u : T) × (v = erase_runtime Σ u).
Proof.
  intros local obs. induction n in t |- *; intros typed eq.
  - pose (trace := dn_red_refl Σ Γ t). exists t, trace. injection eq as <-.
    exact (eq_refl, (typed, ((open_preservation wfΣ hNorm hInj globals trace local obs typed).2, eq_refl))).
  - cbn [advance] in eq.
    destruct (open_progress local obs typed) as [[_ stop]|[u [h [tu [_ step]]]]].
    + rewrite stop in eq. discriminate.
    + rewrite step in eq. destruct (IHn _ tu eq) as [w [red [len [tw [_ ev]]]]].
      pose (trace := dn_red_step Σ Γ t u w h red).
      exists w, trace. split; [cbn [trace trace_length]; now rewrite len|].
      exact (tw, ((open_preservation wfΣ hNorm hInj globals trace local obs typed).2, ev)).
Qed.

Theorem reflect_open_stop {Γ t T} :
  check_lets Σ Γ = true -> observable (Σ := Σ) Γ T -> graded_typing Σ Γ MMany t T ->
  local_step (compile_globals Σ) (compile_locals Σ Γ) (erase_runtime Σ t) = None ->
  Cert.whnf Σ Γ t.
Proof.
  intros local obs typed done.
  destruct (open_progress local obs typed) as [[nf _]|[u [_ [_ [_ e]]]]].
  - exact nf.
  - rewrite done in e. discriminate.
Qed.

Theorem open_convergence {Γ t T} :
  check_lets Σ Γ = true -> observable (Σ := Σ) Γ T -> graded_typing Σ Γ MMany t T ->
  ∑ u, ∑ h : whred Σ Γ t u, Cert.whnf Σ Γ u × graded_typing Σ Γ MMany u T ×
    (Σ ⨾ Γ ⊢ t ≡ u : T) ×
    (forall more, execute_open (Σ := Σ) Γ (trace_length h + more) t = erase_runtime Σ u).
Proof.
  intros local obs typed.
  destruct (observed_reduction wfΣ hNorm hInj globals local obs typed)
    as [u [h [_ [nf [tu conv]]]]].
  exists u, h. refine (nf, (tu, (conv, _))). intro more.
  rewrite (simulate_open_trace wfΣ hNorm hInj globals h local obs typed).
  destruct more; [reflexivity|]. unfold execute_open. cbn [run_local].
  now rewrite (erase_open_normal wfΣ hNorm hInj nf obs tu).
Qed.
End Traces.

Section Compare.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ Σ' : global_env_ext} (wfΣ : wf Σ)
  (norm : Cert.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ)
  (globals : check_globals Σ = true)
  (wfΣ' : wf Σ') (norm' : Cert.DeepNormalizationIn Σ') (inj' : DeepTypeCtorInjStatement Σ')
  (globals' : check_globals Σ' = true)
  (env : compile_globals Σ = compile_globals Σ')
  {Γ Δ : context} (local : check_lets Σ Γ = true) (local' : check_lets Σ' Δ = true)
  (locals : compile_locals Σ Γ = compile_locals Σ' Δ)
  {t t' T T' : term}
  (obs : observable (Σ := Σ) Γ T) (typed : graded_typing Σ Γ MMany t T)
  (obs' : observable (Σ := Σ') Δ T') (typed' : graded_typing Σ' Δ MMany t' T')
  (code : erase_runtime Σ t = erase_runtime Σ' t').

(** Each source prefix has a matching prefix in the other source
    environment. Only compiled code needs to agree. *)
Theorem match_open_trace {u} (h : whred Σ Γ t u) :
  ∑ v, ∑ h' : whred Σ' Δ t' v, (trace_length h = trace_length h') ×
    graded_typing Σ' Δ MMany v T' × (Σ' ⨾ Δ ⊢ t' ≡ v : T') ×
    (erase_runtime Σ u = erase_runtime Σ' v) × (Cert.whnf Σ Γ u -> Cert.whnf Σ' Δ v).
Proof.
  pose proof (count_steps wfΣ norm inj globals _ h local T obs typed) as steps.
  rewrite env, locals, code in steps.
  destruct (reflect_open_steps wfΣ' norm' inj' globals' _ local' obs' typed' steps)
    as [v [h' [len [tv [conv eq]]]]].
  exists v, h'. refine (eq_sym len, (tv, (conv, (eq, _)))).
  intro nf. apply (reflect_open_stop wfΣ' norm' inj' globals' local' obs' tv).
  rewrite <- env, <- locals, <- eq.
  exact (erase_open_normal wfΣ norm inj nf obs
    (open_preservation wfΣ norm inj globals h local obs typed).1).
Qed.

(** An independently chosen pair of terminating executions agrees on
    both the number of weak-head transitions and the final code. *)
Theorem open_noninterference {u v} (h : whred Σ Γ t u) (h' : whred Σ' Δ t' v) :
  Cert.whnf Σ Γ u -> Cert.whnf Σ' Δ v ->
  trace_length h = trace_length h' /\ erase_runtime Σ u = erase_runtime Σ' v.
Proof.
  intros nu nv.
  pose proof (count_steps wfΣ norm inj globals _ h local T obs typed) as steps.
  pose proof (erase_open_normal wfΣ norm inj nu obs
    (open_preservation wfΣ norm inj globals h local obs typed).1) as stop.
  rewrite env, locals in steps, stop. rewrite code in steps.
  exact (advance_length _ _ _ _ _ _ _ steps stop
    (count_steps wfΣ' norm' inj' globals' _ h' local' T' obs' typed')
    (erase_open_normal wfΣ' norm' inj' nv obs'
      (open_preservation wfΣ' norm' inj' globals' h' local' obs' typed').1)).
Qed.
End Compare.
