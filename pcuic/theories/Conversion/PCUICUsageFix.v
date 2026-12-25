(* Distributed under the terms of the MIT license. *)
(** Mutual recursion, corecursion and substitution on PCUIC blocks. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICFixTyping
  PCUICTyping PCUICFixObligation PCUICCumulativitySpec PCUICUsage PCUICUsageTyping PCUICEvars
  PCUICComputationalNormalSound.
Import ComputationalSoundness.

Lemma grades_fix_context m :
  context_grades (fix_context m) = List.rev (rec_grades m).
Proof.
  unfold context_grades, fix_context, rec_grades, mapi. rewrite List.map_rev.
  f_equal. generalize 0 at 2. induction m as [|d m ih]; intro n; [reflexivity|].
  cbn. f_equal. apply ih.
Qed.

Lemma recursive_spine Σ γ f m :
  (forall i d, nth_error m i = Some d -> rec_grade d = MMany ->
    runtime_usage Σ (f i) γ = true) ->
  spine_usage Σ γ MMany (List.rev (rec_grades m)) (recursive_subst f #|m|) = true.
Proof.
  induction m using rev_ind; intro ok; [reflexivity|].
  unfold rec_grades. rewrite List.map_app, List.rev_app_distr, List.length_app.
  cbn [map List.rev List.app List.length]. rewrite Nat.add_1_r.
  apply Bool.andb_true_iff. split.
  - destruct (rec_grade x) eqn:g; [reflexivity|].
    eapply ok; [|exact g]. rewrite nth_error_app_ge by lia. now rewrite Nat.sub_diag.
  - apply IHm. intros i d hd. apply ok.
    rewrite nth_error_app_lt; [exact hd|eapply nth_error_Some_length; exact hd].
Qed.

Definition recursive_bodies Σ γ m :=
  forallb (fun d => at_grade (rec_grade d)
    (runtime_usage Σ d.(dbody) (List.rev (rec_grades m) ++ γ))) m.

Lemma unfold_block_usage Σ γ f m i d :
  nth_error m i = Some d ->
  available (rec_grades m) i = true ->
  recursive_bodies Σ γ m = true ->
  (forall j, available (rec_grades m) j = true -> runtime_usage Σ (f j) γ = true) ->
  runtime_usage Σ (subst0 (recursive_subst f #|m|) d.(dbody)) γ = true.
Proof.
  intros hd sel bodies entry.
  pose proof (recursive_spine Σ γ f m) as spine.
  assert (args : spine_usage Σ γ MMany (List.rev (rec_grades m)) (recursive_subst f #|m|) = true).
  { apply spine. intros j d' hj g. apply entry.
    unfold available, rec_grades. rewrite List.nth_error_map, hj. cbn. now rewrite g. }
  unfold recursive_bodies in bodies. rewrite List.forallb_forall in bodies.
  specialize (bodies d (List.nth_error_In _ _ hd)).
  unfold available, rec_grades in sel. rewrite List.nth_error_map, hd in sel. cbn in sel.
  destruct (rec_grade d); [discriminate|].
  exact (usage_parallel Σ _ _ _ _ args [] d.(dbody) bodies).
Qed.

Lemma fix_decreasing_retained Σ γ m i d :
  nth_error m i = Some d ->
  runtime_usage Σ (tFix m i) γ = true ->
  retained_slot d.(rarg) d.(dtype) = true.
Proof.
  intros hd ok. cbn [runtime_usage runtime_usage_in] in ok.
  rewrite !Bool.andb_true_iff in ok. destruct ok as [[guards sel] _].
  unfold rec_guards in guards. rewrite List.forallb_forall in guards.
  specialize (guards d (List.nth_error_In _ _ hd)).
  unfold available, rec_grades in sel. rewrite List.nth_error_map, hd in sel. cbn in sel.
  destruct (rec_grade d); [discriminate|exact guards].
Qed.

Lemma unfold_fix_usage Σ γ m i k fn :
  unfold_fix m i = Some (k, fn) ->
  runtime_usage Σ (tFix m i) γ = true -> runtime_usage Σ fn γ = true.
Proof.
  unfold unfold_fix. destruct (nth_error m i) as [d|] eqn:hd; [|discriminate].
  intros e ok. inversion e; subst. rewrite recursive_subst_fix.
  cbn [runtime_usage runtime_usage_in] in ok. rewrite !Bool.andb_true_iff in ok.
  destruct ok as [[guards sel] bodies].
  apply (unfold_block_usage _ _ _ _ _ _ hd sel bodies).
  intros j hj. cbn [runtime_usage runtime_usage_in]. rewrite !Bool.andb_true_iff.
  exact (conj (conj guards hj) bodies).
Qed.

Lemma unfold_cofix_usage Σ γ m i k fn :
  unfold_cofix m i = Some (k, fn) ->
  runtime_usage Σ (tCoFix m i) γ = true -> runtime_usage Σ fn γ = true.
Proof.
  unfold unfold_cofix. destruct (nth_error m i) as [d|] eqn:hd; [|discriminate].
  intros e ok. inversion e; subst. rewrite recursive_subst_cofix.
  apply Bool.andb_true_iff in ok as [sel bodies].
  apply (unfold_block_usage _ _ _ _ _ _ hd sel bodies).
  intros j hj. apply Bool.andb_true_iff. exact (conj hj bodies).
Qed.

Lemma runtime_mkApps_head Σ γ args f g :
  (runtime_usage Σ f γ = true -> runtime_usage Σ g γ = true) ->
  runtime_usage Σ (mkApps f args) γ = true -> runtime_usage Σ (mkApps g args) γ = true.
Proof.
  induction args as [|a args ih] in f, g |- *; intro keep; [exact keep|].
  apply ih. cbn [mkApp runtime_usage runtime_usage_in].
  destruct (Sort.is_sprop (aa_scod a)); [reflexivity|].
  rewrite !Bool.andb_true_iff. intros [hf ha]. split; [now apply keep|exact ha].
Qed.

(** The same rules as [type_Fix] and [type_CoFix] on the static side.
    In runtime mode only retained members need checked bodies. *)
Section Introduction.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

Lemma graded_fix Γ σ m i d :
  wf_local Σ Γ ->
  fix_guard Σ Γ m ->
  nth_error m i = Some d ->
  All_def_type_c (typing Σ) Γ m ->
  All_def_body_c (typing Σ) (fix_context m) Γ m ->
  wf_fixpoint Σ m ->
  All (fun ob => on_obligation (typing Σ) Γ ob) (guard_obligations Σ m) ->
  (σ = MMany -> rec_grade d = MMany /\ rec_guards m = true /\
    recursive_bodies Σ (context_grades Γ) m = true) ->
  graded_typing Σ Γ σ (tFix m i) d.(dtype).
Proof.
  intros hw guard hd types bodies wf obs run. split.
  - exact (type_Fix Σ Γ m i d hw guard hd types bodies wf obs).
  - destruct σ; [reflexivity|]. destruct (run eq_refl) as [g [guards ok]].
    apply Bool.andb_true_iff. split; [|exact ok].
    apply Bool.andb_true_iff. split; [exact guards|].
    unfold available, rec_grades. rewrite List.nth_error_map, hd. cbn. now rewrite g.
Qed.

Lemma graded_cofix Γ σ m i d :
  wf_local Σ Γ ->
  cofix_guard Σ Γ m ->
  nth_error m i = Some d ->
  All_def_type_c (typing Σ) Γ m ->
  All_def_body_c (typing Σ) (fix_context m) Γ m ->
  wf_cofixpoint Σ m ->
  (σ = MMany -> rec_grade d = MMany /\ recursive_bodies Σ (context_grades Γ) m = true) ->
  graded_typing Σ Γ σ (tCoFix m i) d.(dtype).
Proof.
  intros hw guard hd types bodies wf run. split.
  - exact (type_CoFix Σ Γ m i d hw guard hd types bodies wf).
  - destruct σ; [reflexivity|]. destruct (run eq_refl) as [g ok].
    apply Bool.andb_true_iff. split; [|exact ok].
    unfold available, rec_grades. rewrite List.nth_error_map, hd. cbn. now rewrite g.
Qed.
End Introduction.

Section Unfold.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** As with PCUIC's unfolding theorem, this preserves typing independently
    of whether the operational guard allows taking the step. *)
Theorem graded_unfold_fix {Γ σ m i args k fn T} :
  unfold_fix m i = Some (k, fn) ->
  graded_typing Σ Γ σ (mkApps (tFix m i) args) T ->
  graded_typing Σ Γ σ (mkApps fn args) T.
Proof.
  intros e [ht hu]. split.
  - exact (unfold_fix_apps_typing (wfΣ := wfΣ) ht e).
  - destruct σ; [reflexivity|].
    eapply runtime_mkApps_head; [apply (unfold_fix_usage _ _ _ _ _ _ e)|exact hu].
Qed.

Theorem graded_unfold_cofix {Γ σ m i args k fn T} :
  unfold_cofix m i = Some (k, fn) ->
  graded_typing Σ Γ σ (mkApps (tCoFix m i) args) T ->
  graded_typing Σ Γ σ (mkApps fn args) T.
Proof.
  intros e [ht hu]. split.
  - exact (unfold_cofix_apps_typing (wfΣ := wfΣ) ht e).
  - destruct σ; [reflexivity|].
    eapply runtime_mkApps_head; [apply (unfold_cofix_usage _ _ _ _ _ _ e)|exact hu].
Qed.

Theorem graded_cofix_proj {Γ σ p u pars s m i args k fn T} :
  unfold_cofix m i = Some (k, fn) ->
  graded_typing Σ Γ σ (tProj p u pars s (mkApps (tCoFix m i) args)) T ->
  graded_typing Σ Γ σ (tProj p u pars s (mkApps fn args)) T.
Proof.
  intros e [ht hu]. split.
  - exact (cofix_projection_reduct_typing wfΣ ht e).
  - destruct σ; [reflexivity|]. apply Bool.andb_true_iff in hu as [hp hc].
    apply Bool.andb_true_iff. split; [exact hp|].
    eapply runtime_mkApps_head; [apply (unfold_cofix_usage _ _ _ _ _ _ e)|exact hc].
Qed.
End Unfold.
