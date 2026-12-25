(* Distributed under the terms of the MIT license. *)
(** Stability of completed elaborations under declaration and assignment.
    No assumption on the syntax of unvisited holes is required. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICEvars PCUICUsage.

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

(** Solving a fresh hole preserves existing runtime and static resolutions.
    The signatures, and hence the pre-expansion usage checks, are identical. *)
Corollary resolve_after_assignment Σ E θ i raw v γ σ t u :
  prepare_evar Σ E θ i raw = Some v ->
  resolve_graded Σ E θ γ σ t = Some u ->
  resolve_graded Σ E (put_solution θ i v) γ σ t = Some u.
Proof.
  intro prepared. unfold resolve_graded. destruct (open_usage Σ E γ σ t); [|discriminate].
  exact (resolve_stable (prepare_extends Σ E θ i raw v prepared) t u).
Qed.
