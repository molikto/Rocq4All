(* Distributed under the terms of the MIT license. *)
(** Zero and unrestricted use on the original annotated PCUIC syntax.
    The list is in de Bruijn order. The typing layer obtains it from the
    very same declarations as [typing]. *)
From Stdlib Require Import Lia Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.

Definition mult_mul (σ ρ : mult) :=
  match σ with MZero => MZero | MMany => ρ end.

Definition runtime_grade (na : aname) (s : sort) :=
  if Sort.is_sprop s then MZero else na.(binder_mult).

Definition declaration_grade (d : context_decl) :=
  runtime_grade d.(decl_name) d.(decl_sort).

Definition context_grades (Γ : context) := map declaration_grade Γ.

Definition at_grade (σ : mult) (check : bool) :=
  match σ with MZero => true | MMany => check end.

Definition available (γ : list mult) (i : nat) :=
  match nth_error γ i with Some MMany => true | _ => false end.

(** During elaboration a runtime hole supplies a telescope of argument
    grades. Missing and static-only holes are rejected in runtime positions.
    The ordinary judgment uses the empty lookup. *)
Fixpoint check_spine (δ : list mult) (checks : list bool) :=
  match δ, checks with
  | [], [] => true
  | ρ :: δ, c :: checks => at_grade ρ c && check_spine δ checks
  | _, _ => false
  end.

Definition no_evars : nat -> option (list mult) := fun _ => None.

(** [ctx_inst] traverses the telescope in application order. A local
    definition supplies its own value and consumes no argument. *)
Fixpoint argument_grades (σ : mult) (tel : context) : list mult :=
  match tel with
  | [] => []
  | d :: ds =>
      match d.(decl_body) with
      | Some _ => argument_grades σ ds
      | None => mult_mul σ (runtime_grade d.(decl_name) d.(decl_sort))
                   :: argument_grades σ ds
      end
  end.

Definition constructor_mode (id : one_inductive_body) :=
  if Sort.is_sprop id.(ind_sort) then MZero else MMany.

Definition constructor_grades (md : mutual_inductive_body)
    (id : one_inductive_body) (cd : constructor_body) :=
  argument_grades (constructor_mode id) (List.rev (md.(ind_params) ,,, cd.(cstr_args))).

(** Runtime constants require a body. In particular an axiom cannot supply
    arbitrary runtime data. The global check validates the body itself. *)
Definition runtime_definition (d : constant_body) :=
  match d.(cst_mult), d.(cst_relevance), d.(cst_body) with
  | MMany, Relevant, Some _ => true
  | _, _, _ => false
  end.

(** Definitions are listed in source order. The last one is at de
    Bruijn index zero inside a mutual block. *)
Definition rec_grade (d : def sort term) := runtime_grade d.(dname) d.(dsort).
Definition rec_grades (m : mfixpoint) := map rec_grade m.

(** Structural recursion inspects its decreasing argument. Require that
    slot to be retained in the declared product telescope. A type that
    needs conversion to expose the product is conservatively rejected. *)
Fixpoint retained_slot (i : nat) (T : term) : bool :=
  match T with
  | tProd na s _ _ B =>
      match i with
      | 0 => match runtime_grade na s with MMany => true | MZero => false end
      | S j => retained_slot j B
      end
  | _ => false
  end.

Definition rec_guards (m : mfixpoint) :=
  forallb (fun d => at_grade (rec_grade d) (retained_slot d.(rarg) d.(dtype))) m.

Lemma rec_grades_map f g m :
  rec_grades (map (map_def f g) m) = rec_grades m.
Proof. unfold rec_grades. induction m; cbn; [reflexivity|now rewrite IHm]. Qed.

Lemma rec_guards_map f g m :
  (forall i T, retained_slot i T = true -> retained_slot i (f T) = true) ->
  rec_guards m = true -> rec_guards (map (map_def f g) m) = true.
Proof.
  intro keep. unfold rec_guards. induction m as [|d m ih]; [reflexivity|].
  cbn [map forallb]. rewrite !Bool.andb_true_iff. intros [hd hm]. split; [|now apply ih].
  change (at_grade (rec_grade d) (retained_slot d.(rarg) (f d.(dtype))) = true).
  destruct (rec_grade d); [reflexivity|now apply keep].
Qed.

Lemma retained_slot_lift n i T k :
  retained_slot i T = true -> retained_slot i (lift n k T) = true.
Proof.
  induction i in T, k |- *; destruct T; try discriminate; cbn [lift retained_slot]; auto.
Qed.

Lemma retained_slot_subst s i T k :
  retained_slot i T = true -> retained_slot i (subst s k T) = true.
Proof.
  induction i in T, k |- *; destruct T; try discriminate; cbn [subst retained_slot]; auto.
Qed.

Section GlobalUsage.
Variable Σ : global_env.

Definition runtime_constant kn :=
  match lookup_env Σ kn with
  | Some (ConstantDecl d) => runtime_definition d
  | _ => false
  end.

Definition runtime_constructor ind k :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl md) =>
      match nth_error md.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
          match nth_error idecl.(ind_ctors) k with
          | Some cd => Some (constructor_grades md idecl cd)
          | None => None
          end
      | None => None
      end
  | _ => None
  end.

(** Projections select a slot of the full constructor spine, including
    parameters. The index agrees with the computation rule [conv_proj]. *)
Definition runtime_projection (p : projection) :=
  match runtime_constructor p.(proj_ind) 0 with
  | Some grades => available grades (p.(proj_npars) + p.(proj_arg))
  | None => false
  end.

(** Iota instantiates let fields with the parameters on the predicate.
    These can differ syntactically from the constructor's parameters. *)
Definition runtime_case_parameters (ind : inductive) :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl md) =>
      match nth_error md.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
          match idecl.(ind_relevance), constructor_mode idecl with
          | Relevant, MMany => Some (argument_grades MMany (List.rev md.(ind_params)))
          | _, _ => None
          end
      | None => None
      end
  | _ => None
  end.

Section Runtime.
Variable lookup : nat -> option (list mult).

(** Type annotations and codes are static. A function into SProp or its
    application has no computational subterms. A let has no result sort on
    the node, so we conservatively keep the ambient mode for its body.
    Unknown declarations and unsupported computational forms fail closed. *)
Fixpoint runtime_usage_in (t : term) (γ : list mult) : bool :=
  match t with
  | tRel i => available γ i
  | tEvar i args =>
      match lookup i with
      | Some δ => check_spine δ (map (fun a => runtime_usage_in a γ) args)
      | None => false
      end
  (* Template erases universe lifts. They must preserve the usage of
     their payload even when the lift is reflexive. *)
  | tUp _ _ A => runtime_usage_in A γ
  | tSort _ | tProd _ _ _ _ _ | tInd _ _ _ => true
  | tConst kn _ => runtime_constant kn
  | tConstruct ind k _ args =>
      match runtime_constructor ind k with
      | Some δ => check_spine δ (map (fun a => runtime_usage_in a γ) args)
      | None => false
      end
  | tCase ci p c brs =>
      if Sort.is_sprop p.(psort) then true else
      match runtime_case_parameters ci.(ci_ind) with
      | Some δ =>
          check_spine δ (map (fun a => runtime_usage_in a γ) p.(pparams)) &&
          runtime_usage_in c γ &&
          forallb (fun br => runtime_usage_in br.(bbody) (context_grades br.(bcontext) ++ γ)) brs
      | None => false
      end
  | tFix m i =>
      rec_guards m && available (rec_grades m) i &&
      forallb (fun d => at_grade (rec_grade d)
        (runtime_usage_in d.(dbody) (List.rev (rec_grades m) ++ γ))) m
  | tCoFix m i =>
      available (rec_grades m) i &&
      forallb (fun d => at_grade (rec_grade d)
        (runtime_usage_in d.(dbody) (List.rev (rec_grades m) ++ γ))) m
  | tProj p _ _ _ c => runtime_projection p && runtime_usage_in c γ
  | tLambda na sA sB _ _ b =>
      if Sort.is_sprop sB then true
      else runtime_usage_in b (runtime_grade na sA :: γ)
  | tLetIn na s b _ t _ =>
      let ρ := runtime_grade na s in
      at_grade ρ (runtime_usage_in b γ) && runtime_usage_in t (ρ :: γ)
  | tApp na sA sB _ _ f a =>
      if Sort.is_sprop sB then true
      else runtime_usage_in f γ && at_grade (runtime_grade na sA) (runtime_usage_in a γ)
  | _ => false
  end.

End Runtime.

Definition runtime_usage := runtime_usage_in no_evars.

Definition usage (γ : list mult) (σ : mult) (t : term) :=
  at_grade σ (runtime_usage t γ).

Lemma available_lift i (pre γ δ : list mult) :
  available (pre ++ γ) i = true ->
  available (pre ++ δ ++ γ) (if Nat.leb #|pre| i then #|δ| + i else i) = true.
Proof.
  unfold available. destruct (Nat.leb_spec0 #|pre| i).
  - rewrite !List.nth_error_app2 by lia.
    replace (#|δ| + i - #|pre| - #|δ|) with (i - #|pre|) by lia. trivial.
  - rewrite !List.nth_error_app1 by lia. trivial.
Qed.

(** The structural proofs work before solving as well as afterwards.
    PCUIC lifting and substitution traverse the explicit argument list. *)
Section StructuralUsage.
Variable lookup : nat -> option (list mult).

Lemma runtime_usage_in_lift : forall t pre γ δ,
  runtime_usage_in lookup t (pre ++ γ) = true ->
  runtime_usage_in lookup (lift #|δ| #|pre| t) (pre ++ δ ++ γ) = true.
Proof.
  fix IH 1. destruct t; intros pre γ δ; cbn [runtime_usage_in lift];
    try discriminate; try reflexivity.
  - apply available_lift.
  - destruct (lookup n) as [grades|]; [|discriminate]. revert grades.
    induction l as [|a l ih]; intros [|r grades]; cbn [map check_spine];
      try discriminate; try reflexivity.
    rewrite !Bool.andb_true_iff. intros [ha hl]. split.
    + destruct r; [reflexivity|]. now apply IH.
    + now apply ih.
  - now apply IH.
  - destruct (Sort.is_sprop sB); [reflexivity|].
    apply (IH _ (runtime_grade na sA :: pre)).
  - rewrite !Bool.andb_true_iff. intros [hb ht]. split.
    + destruct (runtime_grade na sB); [reflexivity|]. now apply IH.
    + now apply (IH _ (runtime_grade na sB :: pre)).
  - destruct (Sort.is_sprop sB); [reflexivity|].
    rewrite !Bool.andb_true_iff. intros [hf ha]. split.
    + now apply IH.
    + destruct (runtime_grade na sA); [reflexivity|]. now apply IH.
  - trivial.
  - destruct (runtime_constructor ind n) as [grades|]; [|discriminate]. revert grades.
    induction args as [|a l ih]; intros [|r grades]; cbn [map check_spine];
      try discriminate; try reflexivity.
    rewrite !Bool.andb_true_iff. intros [ha hl]. split.
    + destruct r; [reflexivity|]. now apply IH.
    + now apply ih.
  - cbn [map_predicate_k psort pparams].
    destruct (Sort.is_sprop (psort p)); [reflexivity|].
    destruct (runtime_case_parameters (ci_ind indn)) as [grades|]; [|discriminate].
    rewrite !Bool.andb_true_iff. intros [[ha hc] hb]. split.
    + split; [|now apply (IH _ pre γ δ)].
      clear hc hb. revert grades ha. destruct p as [params idx s u ctx ret].
      cbn [pparams]. induction params as [|a l ih]; intros [|r grades]; cbn [map check_spine];
        try discriminate; try reflexivity.
      rewrite !Bool.andb_true_iff. intros [ha hl]. split.
      * destruct r; [reflexivity|]. now apply (IH _ pre γ δ).
      * now apply ih.
    + clear ha hc. induction brs as [|[ctx body] brs ih]; [reflexivity|].
      cbn [map forallb map_branch_k bbody bcontext id] in *.
      apply Bool.andb_true_iff in hb as [use tail]. apply Bool.andb_true_iff.
      split; [|now apply ih].
      pose proof (IH body (context_grades ctx ++ pre) γ δ) as step.
      rewrite List.length_app, <- !List.app_assoc in step.
      unfold context_grades in *. rewrite List.length_map in step. now apply step.
  - rewrite !Bool.andb_true_iff. intros [hp hc]. split; [exact hp|].
    now apply IH.
  - rewrite rec_grades_map, !Bool.andb_true_iff.
    intros [[guards sel] bodies]. split.
    + split; [|exact sel]. apply rec_guards_map; [intros; now apply retained_slot_lift|exact guards].
    + clear guards sel.
      set (Δ := List.rev (rec_grades mfix)) in *.
      assert (len : #|mfix| = #|Δ|) by
        (unfold Δ, rec_grades; now rewrite List.length_rev, List.length_map).
      rewrite len. clear len. clearbody Δ.
      induction mfix as [|d m ih]; [reflexivity|].
      cbn [map forallb] in bodies |- *. apply Bool.andb_true_iff in bodies as [hd hm].
      apply Bool.andb_true_iff. split; [|now apply ih].
      unfold rec_grade in *. cbn [map_def dname dsort dbody].
      destruct (runtime_grade (dname d) (dsort d)); [reflexivity|].
      pose proof (IH d.(dbody) (Δ ++ pre) γ δ) as step.
      rewrite List.length_app, <- !List.app_assoc in step. now apply step.
  - rewrite rec_grades_map, !Bool.andb_true_iff.
    intros [sel bodies]. split; [exact sel|]. clear sel.
      set (Δ := List.rev (rec_grades mfix)) in *.
      assert (len : #|mfix| = #|Δ|) by
        (unfold Δ, rec_grades; now rewrite List.length_rev, List.length_map).
      rewrite len. clear len. clearbody Δ.
      induction mfix as [|d m ih]; [reflexivity|].
      cbn [map forallb] in bodies |- *. apply Bool.andb_true_iff in bodies as [hd hm].
      apply Bool.andb_true_iff. split; [|now apply ih].
      unfold rec_grade in *. cbn [map_def dname dsort dbody].
      destruct (runtime_grade (dname d) (dsort d)); [reflexivity|].
      pose proof (IH d.(dbody) (Δ ++ pre) γ δ) as step.
      rewrite List.length_app, <- !List.app_assoc in step. now apply step.
Qed.

Lemma available_subst_in i pre γ ρ u :
  at_grade ρ (runtime_usage_in lookup u γ) = true ->
  available (pre ++ ρ :: γ) i = true ->
  runtime_usage_in lookup (subst [u] #|pre| (tRel i)) (pre ++ γ) = true.
Proof.
  intros hu. cbn [subst]. unfold available.
  destruct (Nat.leb_spec0 #|pre| i).
  - rewrite List.nth_error_app2 by lia.
    destruct (i - #|pre|) as [|j] eqn:e.
    + cbn. destruct ρ; [discriminate|].
      intros _. exact (runtime_usage_in_lift u [] γ pre hu).
    + cbn. replace (nth_error (@nil term) j) with (@None term) by (destruct j; reflexivity).
      cbn. unfold available. rewrite List.nth_error_app2 by lia.
      replace (i - 1 - #|pre|) with j by lia. trivial.
  - cbn. unfold available. rewrite !List.nth_error_app1 by lia. trivial.
Qed.

Lemma runtime_usage_in_subst : forall t pre γ ρ u,
  at_grade ρ (runtime_usage_in lookup u γ) = true ->
  runtime_usage_in lookup t (pre ++ ρ :: γ) = true ->
  runtime_usage_in lookup (subst [u] #|pre| t) (pre ++ γ) = true.
Proof.
  fix IH 1. destruct t; intros pre γ ρ arg hu; cbn [runtime_usage_in subst];
    try discriminate; try reflexivity.
  - exact (available_subst_in _ pre γ ρ arg hu).
  - destruct (lookup n) as [grades|]; [|discriminate]. revert grades.
    induction l as [|a l ih]; intros [|r grades]; cbn [map check_spine];
      try discriminate; try reflexivity.
    rewrite !Bool.andb_true_iff. intros [ha hl]. split.
    + destruct r; [reflexivity|]. now apply (IH _ pre γ ρ arg hu).
    + now apply ih.
  - now apply (IH _ pre γ ρ arg).
  - destruct (Sort.is_sprop sB); [reflexivity|].
    apply (IH _ (runtime_grade na sA :: pre) γ ρ arg hu).
  - rewrite !Bool.andb_true_iff. intros [hb ht]. split.
    + destruct (runtime_grade na sB); [reflexivity|]. now apply (IH _ pre γ ρ arg hu).
    + now apply (IH _ (runtime_grade na sB :: pre) γ ρ arg hu).
  - destruct (Sort.is_sprop sB); [reflexivity|].
    rewrite !Bool.andb_true_iff. intros [hf ha]. split.
    + now apply (IH _ pre γ ρ arg hu).
    + destruct (runtime_grade na sA); [reflexivity|]. now apply (IH _ pre γ ρ arg hu).
  - trivial.
  - destruct (runtime_constructor ind n) as [grades|]; [|discriminate]. revert grades.
    induction args as [|a l ih]; intros [|r grades]; cbn [map check_spine];
      try discriminate; try reflexivity.
    rewrite !Bool.andb_true_iff. intros [ha hl]. split.
    + destruct r; [reflexivity|]. now apply (IH _ pre γ ρ arg hu).
    + now apply ih.
  - cbn [map_predicate_k psort pparams].
    destruct (Sort.is_sprop (psort p)); [reflexivity|].
    destruct (runtime_case_parameters (ci_ind indn)) as [grades|]; [|discriminate].
    rewrite !Bool.andb_true_iff. intros [[ha hc] hb]. split.
    + split; [|now apply (IH _ pre γ ρ arg hu)].
      clear hc hb. revert grades ha. destruct p as [params idx s u ctx ret].
      cbn [pparams]. induction params as [|a l ih]; intros [|r grades]; cbn [map check_spine];
        try discriminate; try reflexivity.
      rewrite !Bool.andb_true_iff. intros [ha hl]. split.
      * destruct r; [reflexivity|]. now apply (IH _ pre γ ρ arg hu).
      * now apply ih.
    + clear ha hc. induction brs as [|[ctx body] brs ih]; [reflexivity|].
      cbn [map forallb map_branch_k bbody bcontext id] in *.
      apply Bool.andb_true_iff in hb as [use tail]. apply Bool.andb_true_iff.
      split; [|now apply ih].
      pose proof (IH body (context_grades ctx ++ pre) γ ρ arg hu) as step.
      rewrite List.length_app, <- !List.app_assoc in step.
      unfold context_grades in *. rewrite List.length_map in step. now apply step.
  - rewrite !Bool.andb_true_iff. intros [hp hc]. split; [exact hp|].
    now apply (IH _ pre γ ρ arg hu).
  - rewrite rec_grades_map, !Bool.andb_true_iff.
    intros [[guards sel] bodies]. split.
    + split; [|exact sel]. apply rec_guards_map; [intros; now apply retained_slot_subst|exact guards].
    + clear guards sel.
      set (Δ := List.rev (rec_grades mfix)) in *.
      assert (len : #|mfix| = #|Δ|) by
        (unfold Δ, rec_grades; now rewrite List.length_rev, List.length_map).
      rewrite len. clear len. clearbody Δ.
      induction mfix as [|d m ih]; [reflexivity|].
      cbn [map forallb] in bodies |- *. apply Bool.andb_true_iff in bodies as [hd hm].
      apply Bool.andb_true_iff. split; [|now apply ih].
      unfold rec_grade in *. cbn [map_def dname dsort dbody].
      destruct (runtime_grade (dname d) (dsort d)); [reflexivity|].
      pose proof (IH d.(dbody) (Δ ++ pre) γ ρ arg hu) as step.
      rewrite List.length_app, <- !List.app_assoc in step. now apply step.
  - rewrite rec_grades_map, !Bool.andb_true_iff.
    intros [sel bodies]. split; [exact sel|]. clear sel.
      set (Δ := List.rev (rec_grades mfix)) in *.
      assert (len : #|mfix| = #|Δ|) by
        (unfold Δ, rec_grades; now rewrite List.length_rev, List.length_map).
      rewrite len. clear len. clearbody Δ.
      induction mfix as [|d m ih]; [reflexivity|].
      cbn [map forallb] in bodies |- *. apply Bool.andb_true_iff in bodies as [hd hm].
      apply Bool.andb_true_iff. split; [|now apply ih].
      unfold rec_grade in *. cbn [map_def dname dsort dbody].
      destruct (runtime_grade (dname d) (dsort d)); [reflexivity|].
      pose proof (IH d.(dbody) (Δ ++ pre) γ ρ arg hu) as step.
      rewrite List.length_app, <- !List.app_assoc in step. now apply step.
Qed.

End StructuralUsage.

Definition runtime_usage_lift := runtime_usage_in_lift no_evars.
Definition available_subst := available_subst_in no_evars.
Definition runtime_usage_subst := runtime_usage_in_subst no_evars.

Lemma usage_lift σ t pre γ δ :
  usage (pre ++ γ) σ t = true ->
  usage (pre ++ δ ++ γ) σ (lift #|δ| #|pre| t) = true.
Proof. destruct σ; [reflexivity|apply runtime_usage_lift]. Qed.

Lemma usage_subst σ t pre γ ρ u :
  usage γ (mult_mul σ ρ) u = true ->
  usage (pre ++ ρ :: γ) σ t = true ->
  usage (pre ++ γ) σ (subst [u] #|pre| t) = true.
Proof. destruct σ; [reflexivity|apply runtime_usage_subst]. Qed.

End GlobalUsage.
