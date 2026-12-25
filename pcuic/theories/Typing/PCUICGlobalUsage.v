(* Distributed under the terms of the MIT license. *)
(** Usage of global definitions and the telescopes stored by PCUIC. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICUsage.

(** A telescope is stored newest first. A let is checked in exactly the
    parameters and earlier fields in scope at its declaration. *)
Fixpoint check_lets (Σ : global_env) (Δ : context) : bool :=
  match Δ with
  | [] => true
  | d :: ds =>
      check_lets Σ ds &&
      match d.(decl_body) with
      | None => true
      | Some b => closedn #|ds| b &&
          usage Σ (context_grades ds) (declaration_grade d) b
      end
  end.

Definition check_inductive_usage Σ (md : mutual_inductive_body)
    (idecl : one_inductive_body) :=
  check_lets Σ (md.(ind_params) ,,, idecl.(ind_indices)) &&
  forallb (fun cd => check_lets Σ (md.(ind_params) ,,, cd.(cstr_args)))
    idecl.(ind_ctors).

Definition check_declaration_usage (Σ : global_env) (d : global_decl) :=
  match d with
  | ConstantDecl cd =>
      match cd.(cst_body) with
      | Some b =>
          if runtime_definition cd then closed b && runtime_usage Σ b [] else true
      | None => true
      end
  | InductiveDecl md =>
      check_lets Σ md.(ind_params) &&
      forallb (check_inductive_usage Σ md) md.(ind_bodies)
  end.

(** This check complements global well-formedness. It uses the original
    declaration list and the same lookup function as the term checker. *)
Definition check_globals (Σ : global_env) :=
  forallb (fun entry => check_declaration_usage Σ (snd entry)) Σ.(declarations).

Lemma check_globals_decl Σ kn d :
  check_globals Σ = true -> In (kn, d) Σ.(declarations) ->
  check_declaration_usage Σ d = true.
Proof.
  unfold check_globals. rewrite List.forallb_forall.
  intros h hd. exact (h (kn, d) hd).
Qed.

Lemma check_globals_constructor Σ kn md i idecl k cd :
  check_globals Σ = true ->
  In (kn, InductiveDecl md) Σ.(declarations) ->
  nth_error md.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cd ->
  check_lets Σ (md.(ind_params) ,,, cd.(cstr_args)) = true.
Proof.
  intros ok hm hi hc. pose proof (check_globals_decl _ _ _ ok hm) as h.
  cbn [check_declaration_usage] in h.
  apply Bool.andb_true_iff in h as [_ h]. rewrite List.forallb_forall in h.
  specialize (h idecl (List.nth_error_In _ _ hi)).
  unfold check_inductive_usage in h.
  apply Bool.andb_true_iff in h as [_ h]. rewrite List.forallb_forall in h.
  exact (h cd (List.nth_error_In _ _ hc)).
Qed.

(** The checker ignores universe levels. It only uses the SProp flag,
    which is unchanged by substituting a universe instance. *)
Lemma grade_instance na (s : sort) u :
  runtime_grade na s@[u] = runtime_grade na s.
Proof. destruct s; reflexivity. Qed.

Lemma grades_instance Δ u : context_grades Δ@[u] = context_grades Δ.
Proof.
  induction Δ as [|[na b A s] Δ ih]; [reflexivity|].
  cbn. f_equal; [apply grade_instance|exact ih].
Qed.

Lemma argument_grades_instance σ Δ u :
  argument_grades σ Δ@[u] = argument_grades σ Δ.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih]; [reflexivity|exact ih|].
  cbn. f_equal; [now rewrite grade_instance|exact ih].
Qed.

Lemma rec_grade_instance u d :
  rec_grade (map_def_su (subst_instance_sort u) (subst_instance_constr u)
    (subst_instance_constr u) d) = rec_grade d.
Proof. apply grade_instance. Qed.

Lemma rec_grades_instance u m :
  rec_grades (map (map_def_su (subst_instance_sort u) (subst_instance_constr u)
    (subst_instance_constr u)) m) = rec_grades m.
Proof.
  unfold rec_grades. induction m; cbn [map]; [reflexivity|now rewrite rec_grade_instance, IHm].
Qed.

Lemma retained_slot_instance u i T :
  retained_slot i T@[u] = retained_slot i T.
Proof.
  induction i in T |- *; destruct T; cbn [subst_instance subst_instance_constr retained_slot];
    try reflexivity; [now rewrite grade_instance|apply IHi].
Qed.

Lemma rec_guards_instance u m :
  rec_guards (map (map_def_su (subst_instance_sort u) (subst_instance_constr u)
    (subst_instance_constr u)) m) = rec_guards m.
Proof.
  unfold rec_guards. induction m; cbn [map forallb]; [reflexivity|].
  rewrite rec_grade_instance, IHm. f_equal. f_equal. apply retained_slot_instance.
Qed.

Lemma runtime_usage_instance Σ u : forall t γ,
  runtime_usage Σ t@[u] γ = runtime_usage Σ t γ.
Proof.
  fix IH 1. destruct t; intro γ; cbn [runtime_usage runtime_usage_in
    no_evars subst_instance subst_instance_constr]; try reflexivity.
  - apply IH.
  - destruct sB; cbn [subst_instance subst_instance_sort Sort.is_sprop];
      try reflexivity; now rewrite grade_instance, IH.
  - now rewrite grade_instance, !IH.
  - destruct sB; cbn [subst_instance subst_instance_sort Sort.is_sprop];
      try reflexivity; now rewrite grade_instance, !IH.
  - destruct (runtime_constructor Σ ind n); [|reflexivity].
    f_equal. induction args as [|a args ih]; [reflexivity|].
    cbn [map]. f_equal; [apply IH|exact ih].
  - destruct p as [params idx s inst ctx ret].
    cbn [map_predicate psort pparams].
    assert (hs : Sort.is_sprop (subst_instance_sort u s) = Sort.is_sprop s)
      by (destruct s; reflexivity).
    rewrite hs. destruct (Sort.is_sprop s); [reflexivity|].
    destruct (runtime_case_parameters Σ (ci_ind indn)); [|reflexivity].
    rewrite IH. f_equal.
    + f_equal. f_equal. induction params as [|a params ih]; [reflexivity|].
      cbn [map]. f_equal; [apply IH|exact ih].
    + induction brs as [|[ctx' body] brs ih]; [reflexivity|].
      cbn [map forallb map_branch bbody bcontext id]. now rewrite IH, ih.
  - now rewrite IH.
  - rewrite rec_guards_instance, rec_grades_instance. f_equal.
    generalize (List.rev (rec_grades mfix) ++ γ). intro Δ.
    induction mfix as [|d m ih]; [reflexivity|].
    cbn [map forallb]. rewrite rec_grade_instance, ih.
    cbn [dbody map_def_su]. now rewrite IH.
  - rewrite rec_grades_instance. f_equal.
    generalize (List.rev (rec_grades mfix) ++ γ). intro Δ.
    induction mfix as [|d m ih]; [reflexivity|].
    cbn [map forallb]. rewrite rec_grade_instance, ih.
    cbn [dbody map_def_su]. now rewrite IH.
Qed.

Lemma usage_instance Σ γ σ t u : usage Σ γ σ t@[u] = usage Σ γ σ t.
Proof. destruct σ; [reflexivity|apply runtime_usage_instance]. Qed.
