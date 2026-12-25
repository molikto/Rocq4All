(* Distributed under the terms of the MIT license. *)
(** Stability of completed elaborations under declaration and assignment.
    No assumption on the syntax of unvisited holes is required. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICInduction PCUICEvars PCUICUsage.

Record store_extends (E : evar_signature) (θ : evar_solutions)
    (F : evar_signature) (φ : evar_solutions) : Prop := {
  old_declarations : forall i d, nth_error E i = Some d -> nth_error F i = Some d;
  old_assignments : forall i t, θ i = Some t -> φ i = Some t
}.

Lemma declare_extends E θ d : store_extends E θ (fst (declare_evar E d)) θ.
Proof.
  constructor; [|trivial]. intros i x h. cbn. rewrite List.nth_error_app1; [exact h|].
  apply List.nth_error_Some. rewrite h. discriminate.
Qed.

Lemma prepare_extends Σ E θ i raw t :
  prepare_evar Σ E θ i raw = Some t -> store_extends E θ E (put_solution θ i t).
Proof.
  unfold prepare_evar. destruct (nth_error E i); [|discriminate].
  destruct (θ i) eqn:empty; [discriminate|]. intro. constructor; [trivial|].
  intros j u prior. rewrite put_other; [exact prior|]. intro eq. subst j. congruence.
Qed.

Section Stability.
Context {E θ F φ} (ext : store_extends E θ F φ).
Local Abbreviation before := (instantiate_evars E θ).
Local Abbreviation after := (instantiate_evars F φ).
Local Definition stable t := ground (before t) = true -> after t = before t.

Lemma stable_terms ts :
  All stable ts -> forallb ground (map before ts) = true -> map after ts = map before ts.
Proof.
  intro hs. induction hs as [|a l h _ ih]; [reflexivity|].
  cbn [map forallb]. intro ok. apply Bool.andb_true_iff in ok as [x y].
  now rewrite (h x), (ih y).
Qed.

Lemma stable_context (Γ : context) :
  onctx stable Γ -> test_context ground (map_context before Γ) = true ->
  map_context after Γ = map_context before Γ.
Proof.
  intro hs. induction hs as [|[na [b|] A s] l [hb ha] _ ih]; [reflexivity| |];
    cbn [map_context map test_context test_decl option_default map_decl decl_type decl_body];
    cbv beta iota zeta delta [map_decl test_decl option_default decl_type decl_body option_map];
    intro ok; rewrite !Bool.andb_true_iff in ok; destruct ok as [tail [x y]];
    cbn [option_default decl_type decl_body] in ha, hb.
  all: f_equal; [rewrite (ha y)|exact (ih tail)].
  - now rewrite (hb x).
  - reflexivity.
Qed.

Lemma stable_defs (m : mfixpoint) :
  tFixProp stable stable m ->
  forallb (test_def ground ground) (map (map_def before before) m) = true ->
  map (map_def after after) m = map (map_def before before) m.
Proof.
  intro hs. induction hs as [|d ds [ht hb] _ ih]; [reflexivity|].
  cbn [map forallb]. unfold test_def, map_def. cbn [dtype dbody].
  intro ok. rewrite !Bool.andb_true_iff in ok. destruct ok as [[x y] z].
  f_equal; [now rewrite (ht x), (hb y)|exact (ih z)].
Qed.

Lemma stable_branches bs :
  tCaseBrsProp stable bs ->
  forallb (test_branch ground ground) (map_branches before (map_context before) bs) = true ->
  map_branches after (map_context after) bs = map_branches before (map_context before) bs.
Proof.
  intro hs. induction hs as [|b bs [ctx body] _ ih]; [reflexivity|].
  unfold map_branches. cbn [map forallb]. unfold test_branch, map_branch. cbn [bcontext bbody].
  intro ok. rewrite !Bool.andb_true_iff in ok. destruct ok as [[x y] z].
  specialize (ih z). unfold map_branches in ih.
  f_equal; [now rewrite (stable_context _ ctx x), (body y)|exact ih].
Qed.

Lemma stable_fill i args v : fill_evar E θ i args = Some v -> fill_evar F φ i args = Some v.
Proof.
  unfold fill_evar. destruct (nth_error E i) as [d|] eqn:hd; [|discriminate].
  destruct (θ i) as [u|] eqn:hu; [|discriminate].
  now rewrite (old_declarations _ _ _ _ ext _ _ hd), (old_assignments _ _ _ _ ext _ _ hu).
Qed.

Theorem instantiate_stable t : stable t.
Proof.
  induction t using term_forall_list_ind; unfold stable in *;
    cbn [instantiate_evars ground]; intro ok; try reflexivity; try discriminate;
    try rewrite !Bool.andb_true_iff in ok;
    try solve [decompose [and] ok; f_equal; auto using stable_terms].
  - destruct (fill_evar E θ n (map before l)) as [v|] eqn:filled; [|discriminate].
    destruct (forallb ground (map before l)) eqn:ready; [|discriminate].
    rewrite (stable_terms _ X ready), (stable_fill _ _ _ filled), ready. reflexivity.
  - destruct ok as [[gp gc] gb].
    destruct p as [params indices s u ctx ret].
    unfold test_predicate, map_predicate in gp.
    cbn [pparams pindices pcontext preturn puinst] in gp.
    rewrite !Bool.andb_true_iff in gp. destruct gp as [[[[_ hp] hi] hx] hr].
    destruct X as [par [idx [sc sr]]].
    cbn [pparams pindices pcontext preturn] in par, idx, sc, sr.
    unfold map_predicate. cbn [pparams pindices pcontext preturn puinst].
    rewrite (stable_terms _ par hp), (stable_terms _ idx hi), (stable_context _ sc hx),
      (sr hr), (IHt gc), (stable_branches _ X0 gb). reflexivity.
  - f_equal. now apply stable_defs.
  - f_equal. now apply stable_defs.
  - destruct p as [k v]. destruct v; try reflexivity.
    cbn in X. destruct X as [ty [def values]].
    cbn in ok. rewrite !Bool.andb_true_iff in ok. destruct ok as [[xs d] type_ok].
    cbn. unfold map_array_model. now rewrite (stable_terms _ values xs), (ty type_ok), (def d).
Qed.

Theorem resolve_stable t u :
  resolve_evars E θ t = Some u -> resolve_evars F φ t = Some u.
Proof.
  unfold resolve_evars. destruct (ground (before t)) eqn:ok; [|discriminate].
  now rewrite (instantiate_stable t ok), ok.
Qed.
End Stability.


Section Permissions.
Context {Σ : global_env} {E θ F φ} (ext : store_extends E θ F φ).
Local Abbreviation old := (runtime_usage_in Σ (runtime_evar E)).
Local Abbreviation new := (runtime_usage_in Σ (runtime_evar F)).
Local Definition permitted t := forall γ, old t γ = true -> new t γ = true.

Lemma permissions_spine args γ :
  All permitted args -> forall δ,
  check_spine δ (map (fun a => old a γ) args) = true ->
  check_spine δ (map (fun a => new a γ) args) = true.
Proof.
  intro hs. induction hs as [|a l h _ ih]; intros [|ρ δ];
    cbn [check_spine map]; try discriminate; try reflexivity.
  rewrite !Bool.andb_true_iff. intros [x xs]. split; [|now apply ih].
  destruct ρ; [reflexivity|now apply h].
Qed.

Lemma permissions_defs (m : mfixpoint) γ :
  tFixProp permitted permitted m ->
  forallb (fun d => at_grade (rec_grade d) (old d.(dbody) γ)) m = true ->
  forallb (fun d => at_grade (rec_grade d) (new d.(dbody) γ)) m = true.
Proof.
  intro hs. induction hs as [|d ds [_ h] _ ih]; [reflexivity|].
  cbn [forallb]. rewrite !Bool.andb_true_iff. intros [x xs]. split; [|now apply ih].
  destruct (rec_grade d); [reflexivity|now apply h].
Qed.

Lemma permissions_term t : permitted t.
Proof.
  induction t using term_forall_list_ind; unfold permitted in *;
    intro γ; cbn [runtime_usage_in]; try trivial; try discriminate.
  - unfold runtime_evar. destruct (nth_error E n) as [d|] eqn:hd; [|discriminate].
    rewrite (old_declarations _ _ _ _ ext _ _ hd).
    destruct (ev_mode d); [discriminate|]. now apply permissions_spine.
  - destruct (Sort.is_sprop sB); [trivial|now apply IHt3].
  - rewrite !Bool.andb_true_iff. intros [x y]. split; [|now apply IHt3].
    destruct (runtime_grade n sB); [reflexivity|now apply IHt1].
  - destruct (Sort.is_sprop sB); [trivial|].
    rewrite !Bool.andb_true_iff. intros [x y]. split; [now apply IHt3|].
    destruct (runtime_grade n sA); [reflexivity|now apply IHt4].
  - destruct (runtime_constructor Σ i n); [now apply permissions_spine|discriminate].
  - destruct (Sort.is_sprop (psort p)); [trivial|].
    destruct (runtime_case_parameters Σ (ci_ind ind)); [|discriminate].
    rewrite !Bool.andb_true_iff. intros [[x y] z]. split.
    + split; [exact (permissions_spine _ γ X.1 _ x)|now apply IHt].
    + induction X0 as [|b bs [_ h] _ ih]; [reflexivity|]. cbn [forallb] in z |- *.
      apply Bool.andb_true_iff in z as [w ws]. apply Bool.andb_true_iff.
      split; [now apply h|now apply ih].
  - rewrite !Bool.andb_true_iff. intros [slot use]. split; [exact slot|now apply IHt].
  - rewrite Bool.andb_true_iff. intros [head bodies]. apply Bool.andb_true_iff.
    split; [exact head|now apply permissions_defs].
  - rewrite Bool.andb_true_iff. intros [head bodies]. apply Bool.andb_true_iff.
    split; [exact head|now apply permissions_defs].
  - now apply IHt.
Qed.

Theorem resolve_graded_stable γ σ t u :
  resolve_graded Σ E θ γ σ t = Some u -> resolve_graded Σ F φ γ σ t = Some u.
Proof.
  unfold resolve_graded. destruct (open_usage Σ E γ σ t) eqn:ok; [|discriminate].
  assert (use : open_usage Σ F γ σ t = true).
  { destruct σ; [reflexivity|exact (permissions_term t γ ok)]. }
  rewrite use. exact (resolve_stable ext t u).
Qed.
End Permissions.

Corollary resolve_after_assignment Σ E θ i raw v γ σ t u :
  prepare_evar Σ E θ i raw = Some v ->
  resolve_graded Σ E θ γ σ t = Some u ->
  resolve_graded Σ E (put_solution θ i v) γ σ t = Some u.
Proof.
  intro prepared. exact (resolve_graded_stable (prepare_extends Σ E θ i raw v prepared) γ σ t u).
Qed.

(** A prepared candidate remains ready as long as its key is free.
    The candidate may mention previously assigned holes. *)
Theorem prepare_stable Σ E θ F φ i raw v :
  store_extends E θ F φ -> φ i = None ->
  prepare_evar Σ E θ i raw = Some v -> prepare_evar Σ F φ i raw = Some v.
Proof.
  intros ext free. unfold prepare_evar. destruct (nth_error E i) as [d|] eqn:hd;
    [|discriminate]. destruct (θ i); [discriminate|].
  rewrite (old_declarations _ _ _ _ ext _ _ hd), free.
  destruct (open_usage Σ E (context_grades (ev_context d)) (ev_mode d) raw) eqn:used;
    [|discriminate].
  assert (ok : open_usage Σ F (context_grades (ev_context d)) (ev_mode d) raw = true).
  { destruct (ev_mode d); [reflexivity|exact (permissions_term ext raw _ used)]. }
  rewrite ok. cbn [andb]. destruct (candidate_ok Σ d (instantiate_evars E θ raw)) eqn:checked;
    [|discriminate].
  pose proof checked as grounded. unfold candidate_ok in grounded.
  rewrite !Bool.andb_true_iff in grounded. destruct grounded as [[grounded _] _].
  now rewrite (instantiate_stable ext raw grounded), checked.
Qed.

Lemma prepare_fresh Σ E θ i raw v :
  prepare_evar Σ E θ i raw = Some v -> θ i = None.
Proof.
  unfold prepare_evar. destruct (nth_error E i), (θ i); trivial; discriminate.
Qed.

Lemma prepare_other Σ E θ i j a b u v :
  i <> j -> prepare_evar Σ E θ i a = Some u -> prepare_evar Σ E θ j b = Some v ->
  prepare_evar Σ E (put_solution θ i u) j b = Some v.
Proof.
  intros ne pi pj. eapply prepare_stable; [exact (prepare_extends _ _ _ _ _ _ pi)| |exact pj].
  rewrite put_other by congruence. exact (prepare_fresh _ _ _ _ _ _ pj).
Qed.

(** Both candidates must be ready in the initial store. In particular a
    candidate still blocked on the other hole is outside this theorem.
    Pointwise agreement avoids function extensionality. *)
Theorem solve_commutes {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) E θ i j a b di dj u v :
  valid_solutions Σ E θ -> i <> j ->
  nth_error E i = Some di -> nth_error E j = Some dj ->
  prepare_evar Σ E θ i a = Some u -> prepare_evar Σ E θ j b = Some v ->
  Σ ⨾ di.(ev_context) ⊢ u : di.(ev_type) ->
  Σ ⨾ dj.(ev_context) ⊢ v : dj.(ev_type) ->
  let left := put_solution (put_solution θ i u) j v in
  let right := put_solution (put_solution θ j v) i u in
  valid_solutions Σ E left × valid_solutions Σ E right ×
  (forall k, left k = right k) ×
  (forall γ σ t, resolve_graded Σ E left γ σ t = resolve_graded Σ E right γ σ t).
Proof.
  intros ok ne hi hj pi pj tu tv left right.
  pose proof (solve_evar Σ E θ i a di u ok hi pi tu).π2.1 as vi.
  pose proof (solve_evar Σ E θ j b dj v ok hj pj tv).π2.1 as vj.
  pose proof (prepare_other _ _ _ _ _ _ _ _ _ ne pi pj) as pj'.
  pose proof (prepare_other _ _ _ _ _ _ _ _ _ (not_eq_sym ne) pj pi) as pi'.
  assert (point : forall k, left k = right k).
  { intro k. unfold left, right, put_solution.
    destruct (Nat.eqb_spec k j), (Nat.eqb_spec k i); congruence. }
  split; [exact (solve_evar Σ E _ j b dj v vi hj pj' tv).π2.1|].
  split; [exact (solve_evar Σ E _ i a di u vj hi pi' tu).π2.1|].
  split; [exact point|].
  assert (lr : store_extends E left E right).
  { constructor; [trivial|]. intros k w. now rewrite point. }
  assert (rl : store_extends E right E left).
  { constructor; [trivial|]. intros k w. now rewrite point. }
  intros γ σ t. destruct (resolve_graded Σ E left γ σ t) as [x|] eqn:l.
  - symmetry. exact (resolve_graded_stable lr γ σ t x l).
  - destruct (resolve_graded Σ E right γ σ t) as [y|] eqn:r; [|reflexivity].
    now rewrite (resolve_graded_stable rl γ σ t y r) in l.
Qed.
