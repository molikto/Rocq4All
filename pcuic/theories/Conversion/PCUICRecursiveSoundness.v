(* Distributed under the terms of the MIT license. *)
(** Soundness of the erased weak-head machine for closed PCUIC programs,
    including mutual recursion and corecursion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedTypingUnique PCUICChainCollapse PCUICComputationalNormalSound
  PCUICDeepNormal PCUICNormalInjectivity PCUICUsage PCUICUsageTyping PCUICGlobalUsage
  PCUICGlobalTyping PCUICEvars PCUICUsageReduction PCUICGradedReduction PCUICGradedEval
  PCUICRuntimeErasure PCUICRuntimeGlobals PCUICRuntimeFix PCUICRuntimeObservation
  PCUICRuntimeValues PCUICRecursiveSafety PCUICRuntimeSimulation PCUICRuntimeSoundness.
Import ComputationalSoundness.

Lemma runtime_value_stops E t : runtime_value t -> code_step E t = None.
Proof.
  intros [| |x [m [i [args [n [fn [-> [eq len]]]]]]]|]; try reflexivity.
  - exact (short_fix_done [] E m i args n fn eq len).
  - apply cofix_done.
Qed.

Section Soundness.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (globals : check_globals Σ = true).

Lemma erased_result {t T} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  runtime_value t -> runtime_value (erase_runtime Σ t).
Proof.
  intros obs [ht use] val. destruct val.
  - destruct obs as [s [st [ns _]]].
    destruct (annotated_lambda_parts ht) as [dom [cod _]].
    pose proof (chain_sort_relevance wfΣ hNorm hInj
      (typing_unique wfΣ _ _ _ _ (annotated_lambda_principal_typing ht) ht)
      (type_Prod Σ [] na A B sa sb dom cod) st) as rel.
    pose proof (sprop_of_relevance _ _ rel) as eq. rewrite ns in eq.
    assert (h : Sort.is_sprop sb = false) by (destruct sa, sb; try discriminate; reflexivity).
    cbn [erase_runtime]. rewrite h. constructor.
  - cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    cbn [erase_runtime]. destruct (runtime_constructor Σ ind k); [constructor|discriminate].
  - match goal with h : pending_fix _ |- _ =>
      destruct h as [m [i [args [n [fn [-> [eq len]]]]]]] end.
    pose proof (observe_spine wfΣ hNorm hInj obs ht) as vis.
    destruct (visible_usage Σ [] _ _ vis use) as [head _].
    rewrite visible_erase by exact vis. apply value_fix.
    exists (erase_block Σ m), i, (map (erase_node Σ) args), n, (erase_runtime Σ fn).
    split; [reflexivity|]. split; [exact (erase_unfold_fix Σ [] _ _ _ _ eq head)|].
    now rewrite List.length_map.
  - rewrite visible_erase by exact (observe_spine wfΣ hNorm hInj obs ht).
    apply value_cofix.
Qed.

(** A target state reached at any fuel budget is either a genuine value
    or can take another step with a typed source witness. *)
Definition machine_outcome t T v :=
  ((runtime_value t × runtime_value v) +
    (∑ u, whred1 Σ [] t u × graded_typing Σ [] MMany u T ×
      (code_step (compile_globals Σ) v = Some (erase_runtime Σ u))))%type.

Lemma machine_progress {t T} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  machine_outcome t T (erase_runtime Σ t).
Proof.
  intros obs typed.
  destruct (observed_progress wfΣ hNorm hInj globals obs typed) as [val|[u [step path]]].
  - left. exact (val, erased_result obs typed val).
  - right. exists u. split; [exact step|]. split.
    + exact (graded_whred1 wfΣ hNorm hInj globals step path eq_refl typed).1.
    + exact (simulate_observed_step wfΣ hNorm hInj globals obs typed step).
Qed.

Theorem machine_reflection {t T v} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  code_step (compile_globals Σ) (erase_runtime Σ t) = Some v ->
  ∑ u, whred1 Σ [] t u × graded_typing Σ [] MMany u T × (v = erase_runtime Σ u).
Proof.
  intros obs typed step.
  destruct (machine_progress obs typed) as [[_ val]|[u [h [tu e]]]].
  - rewrite (runtime_value_stops _ _ val) in step. discriminate.
  - rewrite step in e. injection e as eq. exists u. exact (h, (tu, eq)).
Qed.

Lemma machine_trace fuel {t T} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  ∑ u, whred Σ [] t u × (execute Σ fuel t = erase_runtime Σ u).
Proof.
  induction fuel as [|n ih] in t |- *; intros obs typed.
  - exists t. exact (dn_red_refl Σ [] t, eq_refl).
  - unfold execute. rewrite run_code_S.
    destruct (code_step (compile_globals Σ) (erase_runtime Σ t)) as [v|] eqn:step.
    + destruct (machine_reflection obs typed step) as [u [h [tu ->]]].
      destruct (ih u obs tu) as [w [red e]]. exists w. exact (dn_red_step Σ [] t u w h red, e).
    + exists t. exact (dn_red_refl Σ [] t, eq_refl).
Qed.

Definition machine_safe t T v :=
  ∑ u, whred Σ [] t u × graded_typing Σ [] MMany u T ×
    (Σ ⨾ [] ⊢ t ≡ u : T) × (v = erase_runtime Σ u) × machine_outcome u T v.

Theorem machine_soundness {t T} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  forall fuel, machine_safe t T (execute Σ fuel t).
Proof.
  intros obs typed fuel.
  destruct (machine_trace fuel obs typed) as [u [red e]].
  destruct (observed_preservation wfΣ hNorm hInj globals obs typed red) as [tu conv].
  rewrite e. exists u. exact (red, (tu, (conv, (eq_refl, machine_progress obs tu)))).
Qed.

(** In the other direction, every source trace can be followed by the
    machine. The continuation permits an arbitrary extra fuel budget. *)
Definition follow_source j : Type :=
  match j with
  | nj_red Γ t u => Γ = [] -> forall T, observable (Σ := Σ) [] T ->
      graded_typing Σ [] MMany t T ->
      ∑ n, forall more, execute Σ (n + more) t = execute Σ more u
  | _ => unit
  end.

Lemma machine_follows j (h : normal_derivation Σ j) : follow_source j.
Proof.
  induction h; cbn [follow_source] in *; try exact tt.
  - intros. exists 0. reflexivity.
  - intros -> Ty obs typed.
    destruct (observed_next wfΣ hNorm hInj globals obs typed h1) as [step ok].
    pose proof (graded_whred1 wfΣ hNorm hInj globals step ok eq_refl typed).1 as tu.
    destruct (IHh2 eq_refl Ty obs tu) as [n follow].
    exists (S n). intro more. unfold execute. cbn [Nat.add]. rewrite run_code_S.
    rewrite (simulate_observed_step wfΣ hNorm hInj globals obs typed h1).
    exact (follow more).
Qed.

Theorem machine_convergence {t T} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  ∑ u n, whred Σ [] t u × graded_typing Σ [] MMany u T ×
    (Σ ⨾ [] ⊢ t ≡ u : T) × runtime_value u × runtime_value (erase_runtime Σ u) ×
    (forall more, execute Σ (n + more) t = erase_runtime Σ u).
Proof.
  intros obs typed.
  destruct (observed_convergence wfΣ hNorm hInj globals obs typed)
    as [u [trace [val [tu conv]]]].
  destruct (machine_follows _ trace eq_refl T obs typed) as [n follow].
  pose proof (erased_result obs tu val) as v.
  exists u, n. repeat first [exact trace|exact tu|exact conv|exact val|exact v|split].
  intro more. rewrite follow. unfold execute. destruct more; [reflexivity|].
  rewrite run_code_S. now rewrite (runtime_value_stops _ _ v).
Qed.

(** The constructor tag and all retained parameters and fields match.
    No trace, syntax restriction or normalization witness for this
    particular program appears among the premises. *)
Theorem machine_canonicity {t ind u args md id} :
  declared_inductive Σ ind md id -> isCoFinite md.(ind_finite) = false ->
  constructor_mode id = MMany -> graded_typing Σ [] MMany t (tInd ind u args) ->
  ∑ n k v fields δ,
    whred Σ [] t (tConstruct ind k v fields) ×
    graded_typing Σ [] MMany (tConstruct ind k v fields) (tInd ind u args) ×
    (runtime_constructor Σ ind k = Some δ) ×
    (forall more, execute Σ (n + more) t = tConstruct ind k [] (erased_args Σ δ fields)).
Proof.
  intros hd finite mode typed. pose proof (observe_ind wfΣ hd mode typed.1) as obs.
  destruct (machine_convergence obs typed) as [r [n [trace [tr [_ [val [_ stable]]]]]]].
  destruct (finite_value_constructor wfΣ hNorm hInj hd finite obs tr val) as [k [v [fields ->]]].
  pose proof tr.2 as use. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
  destruct (runtime_constructor Σ ind k) as [δ|] eqn:ec; [|discriminate].
  exists n, k, v, fields, δ. split; [exact trace|]. split; [exact tr|]. split; [exact ec|].
  intro more. rewrite stable. cbn [erase_runtime]. now rewrite ec.
Qed.

Corollary resolved_machine_soundness E θ open_term t T :
  valid_solutions Σ E θ -> resolve_graded Σ E θ [] MMany open_term = Some t ->
  observable (Σ := Σ) [] T -> Σ ⨾ [] ⊢ t : T ->
  forall fuel, machine_safe t T (execute Σ fuel t).
Proof.
  intros ok resolved obs typed.
  exact (machine_soundness obs (resolve_graded_typing wfΣ ok [] MMany open_term t T resolved typed)).
Qed.
End Soundness.

Corollary graded_program_machine_soundness
    {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env}
    (hNorm : Cert.DeepNormalizationIn (Σ, Monomorphic_ctx))
    (hInj : DeepTypeCtorInjStatement (Σ, Monomorphic_ctx))
    {t T} (program : graded_program Σ t T)
    (obs : observable (Σ := (Σ, Monomorphic_ctx)) [] T) :
  forall fuel, machine_safe (Σ := (Σ, Monomorphic_ctx)) t T (execute Σ fuel t).
Proof. exact (machine_soundness (Σ := (Σ, Monomorphic_ctx)) program.1.1 hNorm hInj program.1.2 obs program.2). Qed.

(** Both substitutions produce the same machine states at every fuel
    budget. Each state is safe at both (possibly different) result types. *)
Theorem machine_zero_input
    {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (env : graded_wf Σ)
    (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {na s A b B x y} :
  runtime_grade na s = MZero ->
  graded_typing Σ [vass na s A] MMany b B ->
  Σ ⨾ [] ⊢ x : A -> Σ ⨾ [] ⊢ y : A ->
  observable (Σ := Σ) [] (B{0 := x}) -> observable (Σ := Σ) [] (B{0 := y}) ->
  forall fuel, let v := execute Σ fuel (b{0 := x}) in
    (v = execute Σ fuel (b{0 := y})) ×
    machine_safe (Σ := Σ) (b{0 := x}) (B{0 := x}) v ×
    machine_safe (Σ := Σ) (b{0 := y}) (B{0 := y}) v.
Proof.
  intros zero body tx ty ox oy fuel v.
  assert (same : v = execute Σ fuel (b{0 := y})).
  { unfold v, execute. f_equal. apply (zero_irrelevance Σ b x y []).
    rewrite <- zero. exact body.2. }
  split; [exact same|]. split.
  - apply (machine_soundness (Σ := Σ) env.1 hNorm hInj env.2 ox).
    eapply (graded_substitution0 (Σ := Σ) env.1 [] MMany na s x A b B); [exact body|].
    rewrite zero. exact (graded_static Σ [] x A tx).
  - rewrite same. apply (machine_soundness (Σ := Σ) env.1 hNorm hInj env.2 oy).
    eapply (graded_substitution0 (Σ := Σ) env.1 [] MMany na s y A b B); [exact body|].
    rewrite zero. exact (graded_static Σ [] y A ty).
Qed.
