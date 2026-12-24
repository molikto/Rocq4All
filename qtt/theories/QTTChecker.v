(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Verified Executable Multiplicity Checker

    The QTT analogue of Rocq4All's [safechecker]: a computable, kernel-executable
    boolean multiplicity checker [qcheck_mult] covering all 13 constructors of
    [qterm], together with:
    1. Declarative multiplicity-discipline predicate [qmult_ok Σ Μ Γ σ t : Prop].
    2. Exact soundness & completeness (reflection):
       - [qcheck_mult_sound : qcheck_mult Σ Μ Γ σ t = true -> qmult_ok Σ Μ Γ σ t]
       - [qcheck_mult_iff : qcheck_mult Σ Μ Γ σ t = true <-> qmult_ok Σ Μ Γ σ t]
       - [qcheck_mult_reflect : reflect (qmult_ok Σ Μ Γ σ t) (qcheck_mult Σ Μ Γ σ t)]
    3. Completeness w.r.t. full QTT typing:
       - [qcheck_mult_complete : NoDup (List.map fst Σ.1.(declarations)) ->
                                 qtyping Σ Μ Γ σ t T -> qcheck_mult Σ Μ Γ σ t = true]
    4. Direct static non-interference from the executable checker (independent
       of any full typing derivation!):
       - [qcheck_mult_erase_no_zero_var]
       - [qcheck_mult_erase_subst_zero_invariant]
    5. Kernel-checked executable examples ([eq_refl]) for valid [@0] usage and
       all 5 Phase 1.5 anti-leakage rejection scenarios. *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICEquality PCUICCumulativitySpec PCUICTyping.
From MetaRocq.QTT Require Export QTTMult QTTSyntax QTTTyping QTTErasure.

Set Default Goal Selector "!".

(** ** Auxiliary Computable Helpers *)

Fixpoint mult_list_eqb (l1 l2 : list mult) : bool :=
  match l1, l2 with
  | [], [] => true
  | m1 :: t1, m2 :: t2 => mult_eqb m1 m2 && mult_list_eqb t1 t2
  | _, _ => false
  end.

Lemma mult_list_eqb_refl l : mult_list_eqb l l = true.
Proof.
  induction l as [| m l IH]; cbn; [reflexivity |].
  destruct m; cbn; exact IH.
Qed.

Lemma mult_list_eqb_eq l1 l2 :
  mult_list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  revert l2. induction l1 as [| m1 t1 IH]; intros [| m2 t2]; cbn;
    try (split; intro H; discriminate).
  - split; reflexivity.
  - rewrite Bool.andb_true_iff, IH.
    destruct (mult_eqb_spec m1 m2) as [<- | Hneq].
    + split; [intros [_ ->]; reflexivity | intros H; injection H as ->; split; reflexivity].
    + split; [intros [H _]; discriminate | intros H; injection H as -> _; contradiction].
Qed.

Lemma mult_list_eqb_spec l1 l2 : reflect (l1 = l2) (mult_list_eqb l1 l2).
Proof.
  destruct (mult_list_eqb l1 l2) eqn:Heq; constructor.
  - apply mult_list_eqb_eq. exact Heq.
  - intros H. subst l2. rewrite mult_list_eqb_refl in Heq. discriminate.
Qed.

(** Constructor field sorts in constructor-field order (matching [ctor_field_is_prop]). *)
Definition ctor_field_sorts (cdecl : constructor_body) : list sort :=
  List.map decl_sort
    (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end)
      (List.rev cdecl.(cstr_args))).

Lemma ctor_field_is_prop_eq cdecl :
  ctor_field_is_prop cdecl = List.map Sort.is_propositional (ctor_field_sorts cdecl).
Proof.
  unfold ctor_field_is_prop, ctor_field_sorts.
  rewrite map_map. reflexivity.
Qed.

(** Pairwise checking of constructor field arguments against field multiplicities
    and field sorts at ambient inductive mode [ind_mode]. *)
Fixpoint qcheck_ctor_fields
  (chk : mult -> qterm -> bool) (ind_mode : mult)
  (ms : list mult) (ss : list sort) (args : list qterm) : bool :=
  match args, ms, ss with
  | [], [], [] => true
  | a :: args', ρ :: ms', s :: ss' =>
      chk (eff_mode (mult_mul ind_mode ρ) s) a &&
      qcheck_ctor_fields chk ind_mode ms' ss' args'
  | _, _, _ => false
  end.

(** Pairwise checking of case branches against constructor field multiplicities. *)
Fixpoint qcheck_branches
  (chk : qcontext -> mult -> qterm -> bool)
  (Μ : qenv) (Γ : qcontext) (ind : inductive) (p : qpredicate qterm) (br_mode : mult) (i : nat)
  (brs : list (qbranch qterm)) : bool :=
  match brs with
  | [] => true
  | br :: brs' =>
      mult_list_eqb (qb_mults br) (qenv_ctor_mults Μ ind i) &&
      chk (qinst_case_branch_context p br ++ Γ) br_mode br.(qb_body) &&
      qcheck_branches chk Μ Γ ind p br_mode (S i) brs'
  end.

(** ** Executable Phase 1.5 QTT [{0, ω}] Multiplicity Checker *)

Fixpoint qcheck_mult
  (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext) (σ : mult) (t : qterm) {struct t} : bool :=
  match t with
  | qRel n =>
      match nth_error Γ n with
      | Some decl => mult_le (eff_mode σ decl.(qd_sort)) decl.(qd_mult)
      | None => false
      end
  | qSort _ => true
  | qUp _ _ A => qcheck_mult Σ Μ Γ MZero A
  | qProd na ρ sA sB A B =>
      qcheck_mult Σ Μ Γ MZero A &&
      qcheck_mult Σ Μ (qvass na ρ sA A :: Γ) MZero B
  | qLambda na ρ sA sB A B body =>
      qcheck_mult Σ Μ Γ MZero A &&
      qcheck_mult Σ Μ (qvass na ρ sA A :: Γ) MZero B &&
      qcheck_mult Σ Μ (qvass na ρ sA A :: Γ) (eff_mode σ sB) body
  | qLetIn na ρ sB sT b B body T =>
      qcheck_mult Σ Μ Γ MZero B &&
      qcheck_mult Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sT) ρ) sB) b &&
      qcheck_mult Σ Μ (qvdef na ρ sB b B :: Γ) MZero T &&
      qcheck_mult Σ Μ (qvdef na ρ sB b B :: Γ) (eff_mode σ sT) body
  | qApp na ρ sA sB A B f u =>
      qcheck_mult Σ Μ Γ MZero A &&
      qcheck_mult Σ Μ (qvass na ρ sA A :: Γ) MZero B &&
      qcheck_mult Σ Μ Γ (eff_mode σ sB) f &&
      qcheck_mult Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sB) ρ) sA) u
  | qConst c u =>
      mult_le (eff_mode σ (subst_instance_sort u (qenv_const_sort Μ c))) (qenv_const_mult Μ c)
  | qInd _ _ args =>
      (fix go l :=
         match l with
         | [] => true
         | a :: l' => qcheck_mult Σ Μ Γ MZero a && go l'
         end) args
  | qConstruct ind k u args =>
      match lookup_ind_info Σ.1 ind with
      | Some (mdecl, idecl) =>
          match nth_error idecl.(ind_ctors) k with
          | Some cdecl =>
              let npar := context_assumptions mdecl.(ind_params) in
              let ind_mode := eff_mode σ (subst_instance_sort u idecl.(ind_sort)) in
              let field_sorts := ctor_field_sorts cdecl in
              (fix go_args (l : list qterm) (n : nat) (ms : list mult) (ss : list sort) {struct l} : bool :=
                 match l with
                 | [] =>
                     match n, ms, ss with
                     | 0, [], [] => true
                     | _, _, _ => false
                     end
                 | a :: l' =>
                     match n with
                     | S n' =>
                         qcheck_mult Σ Μ Γ MZero a && go_args l' n' ms ss
                     | 0 =>
                         match ms, ss with
                         | ρ :: ms', s :: ss' =>
                             qcheck_mult Σ Μ Γ (eff_mode (mult_mul ind_mode ρ) s) a &&
                             go_args l' 0 ms' ss'
                         | _, _ => false
                         end
                     end
                 end) args npar (qenv_ctor_mults Μ ind k) field_sorts
          | None => false
          end
      | None => false
      end
  | qCase ci p c brs =>
      match lookup_ind_info Σ.1 ci.(ci_ind) with
      | Some (_, idecl) =>
          let ind_sort_u := subst_instance_sort p.(qpuinst) idecl.(ind_sort) in
          let br_mode := eff_mode σ p.(qpsort) in
          let sc_mode := eff_mode br_mode ind_sort_u in
          qcheck_mult Σ Μ Γ sc_mode c &&
          Nat.eqb #|brs| #|idecl.(ind_ctors)| &&
          (fix go_brs (i : nat) (bs : list (qbranch qterm)) {struct bs} : bool :=
             match bs with
             | [] => true
             | br :: bs' =>
                 mult_list_eqb (qb_mults br) (qenv_ctor_mults Μ ci.(ci_ind) i) &&
                 qcheck_mult Σ Μ (qinst_case_branch_context p br ++ Γ) br_mode br.(qb_body) &&
                 go_brs (S i) bs'
             end) 0 brs
      | None => false
      end
  | qProj p _ _ fm s c =>
      mult_eqb fm (qenv_proj_mult Μ p) &&
      mult_le (eff_mode σ s) fm &&
      qcheck_mult Σ Μ Γ (eff_mode σ s) c
  | qFix mfix idx =>
      match nth_error mfix idx with
      | Some decl =>
          let fctx := qfix_context mfix ++ Γ in
          let fix_mode := eff_mode σ decl.(qdef_sort) in
          (fix go_defs (ds : list (qdef qterm)) : bool :=
             match ds with
             | [] => true
             | d :: ds' =>
                 qcheck_mult Σ Μ Γ MZero d.(qdef_type) &&
                 qcheck_mult Σ Μ fctx (eff_mode fix_mode d.(qdef_sort)) d.(qdef_body) &&
                 go_defs ds'
             end) mfix
      | None => false
      end
  end.

(** ** Clean Unfolding Lemmas for Nested Constructors *)

Lemma qcheck_mult_qInd Σ Μ Γ σ ind u args :
  qcheck_mult Σ Μ Γ σ (qInd ind u args) =
  forallb (qcheck_mult Σ Μ Γ MZero) args.
Proof.
  induction args as [| a args' IH]; cbn; [reflexivity | f_equal; exact IH].
Qed.

Lemma qcheck_mult_qConstruct_split Σ Μ Γ npar ind_mode ms ss args :
  (fix go_args (l : list qterm) (n : nat) (ms0 : list mult) (ss0 : list sort) {struct l} : bool :=
     match l with
     | [] =>
         match n, ms0, ss0 with
         | 0, [], [] => true
         | _, _, _ => false
         end
     | a :: l' =>
         match n with
         | S n' =>
             qcheck_mult Σ Μ Γ MZero a && go_args l' n' ms0 ss0
         | 0 =>
             match ms0, ss0 with
             | ρ :: ms0', s :: ss0' =>
                 qcheck_mult Σ Μ Γ (eff_mode (mult_mul ind_mode ρ) s) a &&
                 go_args l' 0 ms0' ss0'
             | _, _ => false
             end
         end
     end) args npar ms ss =
  (npar <=? #|args|) &&
  forallb (qcheck_mult Σ Μ Γ MZero) (firstn npar args) &&
  qcheck_ctor_fields (qcheck_mult Σ Μ Γ) ind_mode ms ss (skipn npar args).
Proof.
  revert npar ms ss.
  induction args as [| a l IH]; intros npar ms ss.
  - destruct npar, ms, ss; reflexivity.
  - destruct npar as [| n'].
    + cbn [firstn skipn Nat.leb forallb andb].
      destruct ms as [| ρ ms'], ss as [| s ss']; cbn; try reflexivity.
      rewrite IH. cbn [firstn skipn Nat.leb forallb andb]. reflexivity.
    + cbn [firstn skipn Nat.leb forallb andb length].
      rewrite IH.
      destruct (n' <=? #|l|), (qcheck_mult Σ Μ Γ MZero a),
        (forallb (qcheck_mult Σ Μ Γ MZero) (firstn n' l)); reflexivity.
Qed.

Lemma qcheck_mult_qConstruct Σ Μ Γ σ ind k u args :
  qcheck_mult Σ Μ Γ σ (qConstruct ind k u args) =
  match lookup_ind_info Σ.1 ind with
  | Some (mdecl, idecl) =>
      match nth_error idecl.(ind_ctors) k with
      | Some cdecl =>
          let npar := context_assumptions mdecl.(ind_params) in
          let ind_mode := eff_mode σ (subst_instance_sort u idecl.(ind_sort)) in
          (npar <=? #|args|) &&
          forallb (qcheck_mult Σ Μ Γ MZero) (firstn npar args) &&
          qcheck_ctor_fields (qcheck_mult Σ Μ Γ) ind_mode
            (qenv_ctor_mults Μ ind k) (ctor_field_sorts cdecl) (skipn npar args)
      | None => false
      end
  | None => false
  end.
Proof.
  cbn.
  destruct (lookup_ind_info Σ.1 ind) as [[mdecl idecl]|]; [| reflexivity].
  destruct (nth_error idecl.(ind_ctors) k) as [cdecl|]; [| reflexivity].
  apply qcheck_mult_qConstruct_split.
Qed.

Lemma qcheck_mult_qCase Σ Μ Γ σ ci p c brs :
  qcheck_mult Σ Μ Γ σ (qCase ci p c brs) =
  match lookup_ind_info Σ.1 ci.(ci_ind) with
  | Some (_, idecl) =>
      let ind_sort_u := subst_instance_sort p.(qpuinst) idecl.(ind_sort) in
      let br_mode := eff_mode σ p.(qpsort) in
      let sc_mode := eff_mode br_mode ind_sort_u in
      qcheck_mult Σ Μ Γ sc_mode c &&
      Nat.eqb #|brs| #|idecl.(ind_ctors)| &&
      qcheck_branches (qcheck_mult Σ Μ) Μ Γ ci.(ci_ind) p br_mode 0 brs
  | None => false
  end.
Proof.
  cbn.
  destruct (lookup_ind_info Σ.1 ci.(ci_ind)) as [[mdecl idecl]|]; [| reflexivity].
  f_equal.
  generalize 0 as i.
  induction brs as [| br brs' IH]; intros i; cbn; [reflexivity |].
  f_equal. apply IH.
Qed.

Lemma qcheck_mult_qFix Σ Μ Γ σ mfix idx :
  qcheck_mult Σ Μ Γ σ (qFix mfix idx) =
  match nth_error mfix idx with
  | Some decl =>
      forallb (fun d => qcheck_mult Σ Μ Γ MZero d.(qdef_type)) mfix &&
      forallb (fun d => qcheck_mult Σ Μ (qfix_context mfix ++ Γ)
                          (eff_mode (eff_mode σ decl.(qdef_sort)) d.(qdef_sort)) d.(qdef_body)) mfix
  | None => false
  end.
Proof.
  cbn.
  destruct (nth_error mfix idx) as [decl|]; [| reflexivity].
  generalize (qfix_context mfix ++ Γ) as fctx.
  generalize (eff_mode σ decl.(qdef_sort)) as fm.
  intros fm fctx.
  induction mfix as [| d ds IH]; cbn; [reflexivity |].
  rewrite IH.
  destruct (qcheck_mult Σ Μ Γ MZero d.(qdef_type)),
           (qcheck_mult Σ Μ fctx (eff_mode fm d.(qdef_sort)) d.(qdef_body)),
           (forallb (fun d0 => qcheck_mult Σ Μ Γ MZero d0.(qdef_type)) ds);
    reflexivity.
Qed.

(** ** Declarative Multiplicity-Discipline Predicate ([qmult_ok]) *)

Inductive qmult_ctor_fields
  (P : mult -> qterm -> Prop) (ind_mode : mult)
  : list mult -> list sort -> list qterm -> Prop :=
| qmcf_nil : qmult_ctor_fields P ind_mode [] [] []
| qmcf_cons ρ ms s ss a args :
    P (eff_mode (mult_mul ind_mode ρ) s) a ->
    qmult_ctor_fields P ind_mode ms ss args ->
    qmult_ctor_fields P ind_mode (ρ :: ms) (s :: ss) (a :: args).

Inductive qmult_branches
  (P : qcontext -> mult -> qterm -> Prop)
  (Μ : qenv) (Γ : qcontext) (ind : inductive) (p : qpredicate qterm) (br_mode : mult)
  : nat -> list (qbranch qterm) -> Prop :=
| qmbr_nil i : qmult_branches P Μ Γ ind p br_mode i []
| qmbr_cons i br brs :
    qb_mults br = qenv_ctor_mults Μ ind i ->
    P (qinst_case_branch_context p br ++ Γ) br_mode br.(qb_body) ->
    qmult_branches P Μ Γ ind p br_mode (S i) brs ->
    qmult_branches P Μ Γ ind p br_mode i (br :: brs).

Local Unset Elimination Schemes.
Inductive qmult_ok (Σ : global_env_ext) (Μ : qenv) : qcontext -> mult -> qterm -> Prop :=
| qmok_Rel Γ σ n decl :
    nth_error Γ n = Some decl ->
    mult_le (eff_mode σ decl.(qd_sort)) decl.(qd_mult) = true ->
    qmult_ok Σ Μ Γ σ (qRel n)
| qmok_Sort Γ σ s :
    qmult_ok Σ Μ Γ σ (qSort s)
| qmok_Up Γ σ s s' A :
    qmult_ok Σ Μ Γ MZero A ->
    qmult_ok Σ Μ Γ σ (qUp s s' A)
| qmok_Prod Γ σ na ρ sA sB A B :
    qmult_ok Σ Μ Γ MZero A ->
    qmult_ok Σ Μ (qvass na ρ sA A :: Γ) MZero B ->
    qmult_ok Σ Μ Γ σ (qProd na ρ sA sB A B)
| qmok_Lambda Γ σ na ρ sA sB A B body :
    qmult_ok Σ Μ Γ MZero A ->
    qmult_ok Σ Μ (qvass na ρ sA A :: Γ) MZero B ->
    qmult_ok Σ Μ (qvass na ρ sA A :: Γ) (eff_mode σ sB) body ->
    qmult_ok Σ Μ Γ σ (qLambda na ρ sA sB A B body)
| qmok_LetIn Γ σ na ρ sB sT b B body T :
    qmult_ok Σ Μ Γ MZero B ->
    qmult_ok Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sT) ρ) sB) b ->
    qmult_ok Σ Μ (qvdef na ρ sB b B :: Γ) MZero T ->
    qmult_ok Σ Μ (qvdef na ρ sB b B :: Γ) (eff_mode σ sT) body ->
    qmult_ok Σ Μ Γ σ (qLetIn na ρ sB sT b B body T)
| qmok_App Γ σ na ρ sA sB A B f u :
    qmult_ok Σ Μ Γ MZero A ->
    qmult_ok Σ Μ (qvass na ρ sA A :: Γ) MZero B ->
    qmult_ok Σ Μ Γ (eff_mode σ sB) f ->
    qmult_ok Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sB) ρ) sA) u ->
    qmult_ok Σ Μ Γ σ (qApp na ρ sA sB A B f u)
| qmok_Const Γ σ c u :
    mult_le (eff_mode σ (subst_instance_sort u (qenv_const_sort Μ c))) (qenv_const_mult Μ c) = true ->
    qmult_ok Σ Μ Γ σ (qConst c u)
| qmok_Ind Γ σ ind u args :
    Forall (qmult_ok Σ Μ Γ MZero) args ->
    qmult_ok Σ Μ Γ σ (qInd ind u args)
| qmok_Construct Γ σ ind k u args mdecl idecl cdecl :
    lookup_ind_info Σ.1 ind = Some (mdecl, idecl) ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    let npar := context_assumptions mdecl.(ind_params) in
    let ind_mode := eff_mode σ (subst_instance_sort u idecl.(ind_sort)) in
    (npar <= #|args|)%nat ->
    Forall (qmult_ok Σ Μ Γ MZero) (firstn npar args) ->
    qmult_ctor_fields (qmult_ok Σ Μ Γ) ind_mode
      (qenv_ctor_mults Μ ind k) (ctor_field_sorts cdecl) (skipn npar args) ->
    qmult_ok Σ Μ Γ σ (qConstruct ind k u args)
| qmok_Case Γ σ ci p c brs mdecl idecl :
    lookup_ind_info Σ.1 ci.(ci_ind) = Some (mdecl, idecl) ->
    let ind_sort_u := subst_instance_sort p.(qpuinst) idecl.(ind_sort) in
    let br_mode := eff_mode σ p.(qpsort) in
    qmult_ok Σ Μ Γ (eff_mode br_mode ind_sort_u) c ->
    #|brs| = #|idecl.(ind_ctors)| ->
    qmult_branches (qmult_ok Σ Μ) Μ Γ ci.(ci_ind) p br_mode 0 brs ->
    qmult_ok Σ Μ Γ σ (qCase ci p c brs)
| qmok_Proj Γ σ p u pars fm s c :
    fm = qenv_proj_mult Μ p ->
    mult_le (eff_mode σ s) fm = true ->
    qmult_ok Σ Μ Γ (eff_mode σ s) c ->
    qmult_ok Σ Μ Γ σ (qProj p u pars fm s c)
| qmok_Fix Γ σ mfix idx decl :
    nth_error mfix idx = Some decl ->
    Forall (fun d => qmult_ok Σ Μ Γ MZero d.(qdef_type)) mfix ->
    Forall (fun d => qmult_ok Σ Μ (qfix_context mfix ++ Γ)
                       (eff_mode (eff_mode σ decl.(qdef_sort)) d.(qdef_sort)) d.(qdef_body)) mfix ->
    qmult_ok Σ Μ Γ σ (qFix mfix idx).

(** ** Exact Soundness & Completeness (Reflection) w.r.t. [qmult_ok] *)

Lemma qcheck_ctor_fields_iff
  (chk : mult -> qterm -> bool) (P : mult -> qterm -> Prop)
  (ind_mode : mult) (ms : list mult) (ss : list sort) (args : list qterm) :
  (forall a, In a args -> forall m, chk m a = true <-> P m a) ->
  qcheck_ctor_fields chk ind_mode ms ss args = true <->
  qmult_ctor_fields P ind_mode ms ss args.
Proof.
  revert ms ss.
  induction args as [| a args' IH]; intros ms ss Hiff.
  - destruct ms, ss; cbn; split; intro H; try constructor; try discriminate; try inversion H; reflexivity.
  - destruct ms as [| ρ ms'], ss as [| s ss']; cbn;
      try (split; intro H; [discriminate | inversion H]).
    rewrite Bool.andb_true_iff, Hiff by (left; reflexivity).
    rewrite IH by (intros x Hx; apply Hiff; right; exact Hx).
    split.
    + intros [Ha Hrest]. constructor; assumption.
    + intros H. inversion H; subst. split; assumption.
Qed.

Lemma qcheck_branches_iff
  (chk : qcontext -> mult -> qterm -> bool) (P : qcontext -> mult -> qterm -> Prop)
  Μ Γ ind p br_mode i brs :
  (forall br, In br brs -> forall Γ' σ', chk Γ' σ' br.(qb_body) = true <-> P Γ' σ' br.(qb_body)) ->
  qcheck_branches chk Μ Γ ind p br_mode i brs = true <->
  qmult_branches P Μ Γ ind p br_mode i brs.
Proof.
  revert i.
  induction brs as [| br brs' IH]; intros i Hiff; cbn.
  - split; intro H; [constructor | reflexivity].
  - rewrite !Bool.andb_true_iff, mult_list_eqb_eq.
    rewrite Hiff by (left; reflexivity).
    rewrite IH by (intros b Hb; apply Hiff; right; exact Hb).
    split.
    + intros [[Hm Hb] Hrest]. constructor; assumption.
    + intros H. inversion H; subst. repeat split; assumption.
Qed.

Lemma firstn_In {A : Type} n (l : list A) x : In x (firstn n l) -> In x l.
Proof.
  revert l. induction n as [| n IH]; intros [| y ys] Hin; cbn in *; try destruct Hin.
  - left. exact H.
  - right. exact (IH ys H).
Qed.

Theorem qcheck_mult_iff Σ Μ Γ σ t :
  qcheck_mult Σ Μ Γ σ t = true <-> qmult_ok Σ Μ Γ σ t.
Proof.
  revert Γ σ.
  induction t using qterm_rect_all; intros Γ σ.
  - (* qRel *)
    cbn. destruct (nth_error Γ n) as [decl|] eqn:Hnth.
    + split; intro H.
      * eapply qmok_Rel; eassumption.
      * inversion H as [? ? ? ? Hnth' Hle | | | | | | | | | | | |]; subst.
        rewrite Hnth in Hnth'. injection Hnth' as <-. exact Hle.
    + split; intro H; [discriminate |].
      inversion H as [? ? ? ? Hnth' _ | | | | | | | | | | | |]; subst.
      rewrite Hnth in Hnth'. discriminate.
  - (* qSort *)
    cbn. split; intro H; [constructor | reflexivity].
  - (* qUp *)
    cbn. rewrite IHt.
    split; intro H; [constructor; exact H | inversion H; subst; assumption].
  - (* qProd *)
    cbn. rewrite Bool.andb_true_iff, IHt1, IHt2.
    split; [intros [HA HB]; constructor; assumption | intro H; inversion H; subst; split; assumption].
  - (* qLambda *)
    cbn. rewrite !Bool.andb_true_iff, IHt1, IHt2, IHt3.
    split; [intros [[HA HB] Ht]; constructor; assumption | intro H; inversion H; subst; repeat split; assumption].
  - (* qLetIn *)
    cbn. rewrite !Bool.andb_true_iff, IHt1, IHt2, IHt3, IHt4.
    split.
    + intros [[[HB Hb] HT] Ht]. constructor; assumption.
    + intro H. inversion H; subst. repeat split; assumption.
  - (* qApp *)
    cbn. rewrite !Bool.andb_true_iff, IHt1, IHt2, IHt3, IHt4.
    split.
    + intros [[[HA HB] Hf] Hu]. constructor; assumption.
    + intro H. inversion H; subst. repeat split; assumption.
  - (* qConst *)
    cbn. split; [intro H; constructor; exact H | intro H; inversion H; subst; assumption].
  - (* qInd *)
    rewrite qcheck_mult_qInd.
    assert (Hiff : forall a, In a args -> qcheck_mult Σ Μ Γ MZero a = true <-> qmult_ok Σ Μ Γ MZero a).
    { clear -X. induction X; intros a Ha; [destruct Ha |].
      destruct Ha as [<- | Ha]; [apply p | apply IHX; exact Ha]. }
    rewrite forallb_forall.
    split.
    + intros H. constructor. apply Forall_forall. intros x Hx. apply Hiff; [exact Hx | apply H; exact Hx].
    + intros H. inversion H as [| | | | | | | | ? ? ? ? ? Hfa | | | |]; subst.
      rewrite Forall_forall in Hfa. intros x Hx. apply Hiff; [exact Hx | apply Hfa; exact Hx].
  - (* qConstruct *)
    rewrite qcheck_mult_qConstruct.
    assert (Hiff : forall a, In a args -> forall m, qcheck_mult Σ Μ Γ m a = true <-> qmult_ok Σ Μ Γ m a).
    { clear -X. induction X; intros a Ha; [destruct Ha |].
      destruct Ha as [<- | Ha]; [intro m; apply p | apply IHX; exact Ha]. }
    destruct (lookup_ind_info Σ.1 ind) as [[mdecl idecl]|] eqn:Hlu.
    + destruct (nth_error idecl.(ind_ctors) k) as [cdecl|] eqn:Hct.
      * rewrite !Bool.andb_true_iff, Nat.leb_le, forallb_forall.
        rewrite qcheck_ctor_fields_iff with (P := qmult_ok Σ Μ Γ).
        -- split.
           ++ intros [[Hlen Hpars] Hfields].
              eapply qmok_Construct; try eassumption.
              apply Forall_forall. intros x Hx.
              apply Hiff; [eapply firstn_In; eassumption | apply Hpars; exact Hx].
           ++ intros H.
              inversion H as [| | | | | | | | | ? ? ? ? ? ? ? ? ? Hlu' Hct' ? ? Hlen Hpars Hfields | | |]; subst.
              rewrite Hlu in Hlu'. injection Hlu' as <- <-.
              rewrite Hct in Hct'. injection Hct' as <-.
              repeat split; try assumption.
              intros x Hx. apply Hiff; [eapply firstn_In; eassumption |].
              rewrite Forall_forall in Hpars. apply Hpars. exact Hx.
        -- intros a Ha. apply Hiff. eapply skipn_In; eassumption.
      * split; intro H; [discriminate |].
        inversion H as [| | | | | | | | | ? ? ? ? ? ? ? ? ? Hlu' Hct' ? ? _ _ _ | | |]; subst.
        rewrite Hlu in Hlu'. injection Hlu' as <- <-.
        rewrite Hct in Hct'. discriminate.
    + split; intro H; [discriminate |].
      inversion H as [| | | | | | | | | ? ? ? ? ? ? ? ? ? Hlu' _ ? ? _ _ _ | | |]; subst.
      rewrite Hlu in Hlu'. discriminate.
  - (* qCase *)
    rewrite qcheck_mult_qCase.
    assert (Hiff : forall br, In br brs -> forall Γ' σ',
      qcheck_mult Σ Μ Γ' σ' br.(qb_body) = true <-> qmult_ok Σ Μ Γ' σ' br.(qb_body)).
    { clear -X2. induction X2; intros b Hb; [destruct Hb |].
      destruct Hb as [<- | Hb]; [intros Γ' σ'; apply (snd p) | apply IHX2; exact Hb]. }
    destruct (lookup_ind_info Σ.1 ci.(ci_ind)) as [[mdecl idecl]|] eqn:Hlu.
    + rewrite !Bool.andb_true_iff, IHt0, Nat.eqb_eq.
      rewrite qcheck_branches_iff with (P := qmult_ok Σ Μ) by exact Hiff.
      split.
      * intros [[Hc Hlen] Hbrs]. eapply qmok_Case; eassumption.
      * intros H.
        inversion H as [| | | | | | | | | | ? ? ? ? ? ? ? ? Hlu' ? ? Hc Hlen Hbrs | |]; subst.
        rewrite Hlu in Hlu'. injection Hlu' as <- <-.
        repeat split; assumption.
    + split; intro H; [discriminate |].
      inversion H as [| | | | | | | | | | ? ? ? ? ? ? ? ? Hlu' ? ? _ _ _ | |]; subst.
      rewrite Hlu in Hlu'. discriminate.
  - (* qProj *)
    cbn. rewrite !Bool.andb_true_iff, IHt.
    destruct (mult_eqb_spec fm (qenv_proj_mult Μ p)) as [Heq | Hneq].
    + split.
      * intros [[_ Hle] Hc]. constructor; assumption.
      * intros H. inversion H; subst. repeat split; assumption.
    + split.
      * intros [[Habs _] _]. discriminate.
      * intros H. inversion H; subst. contradiction.
  - (* qFix *)
    rewrite qcheck_mult_qFix.
    assert (Hiff_ty : forall d, In d mfix ->
      qcheck_mult Σ Μ Γ MZero d.(qdef_type) = true <-> qmult_ok Σ Μ Γ MZero d.(qdef_type)).
    { clear -X. induction X; intros d Hd; [destruct Hd |].
      destruct Hd as [<- | Hd]; [apply p | apply IHX; exact Hd]. }
    assert (Hiff_bd : forall m d, In d mfix ->
      qcheck_mult Σ Μ (qfix_context mfix ++ Γ) m d.(qdef_body) = true <->
      qmult_ok Σ Μ (qfix_context mfix ++ Γ) m d.(qdef_body)).
    { clear -X. generalize (qfix_context mfix ++ Γ) as fctx. intros fctx m.
      induction X; intros d Hd; [destruct Hd |].
      destruct Hd as [<- | Hd]; [apply p | apply IHX; exact Hd]. }
    destruct (nth_error mfix idx) as [decl|] eqn:Hnth.
    + rewrite Bool.andb_true_iff, !forallb_forall.
      split.
      * intros [Hty Hbd]. eapply qmok_Fix; [exact Hnth | |]; apply Forall_forall; intros d Hd.
        -- apply Hiff_ty; [exact Hd | apply Hty; exact Hd].
        -- apply Hiff_bd; [exact Hd | apply Hbd; exact Hd].
      * intros H. inversion H as [| | | | | | | | | | | | ? ? ? ? decl' Hnth' Hty Hbd]; subst.
        rewrite Hnth in Hnth'. injection Hnth' as <-.
        rewrite !Forall_forall in Hty, Hbd.
        split; intros d Hd.
        -- apply Hiff_ty; [exact Hd | apply Hty; exact Hd].
        -- apply Hiff_bd; [exact Hd | apply Hbd; exact Hd].
    + split; intro H; [discriminate |].
      inversion H as [| | | | | | | | | | | | ? ? ? ? decl' Hnth' _ _]; subst.
      rewrite Hnth in Hnth'. discriminate.
Qed.

Theorem qcheck_mult_sound Σ Μ Γ σ t :
  qcheck_mult Σ Μ Γ σ t = true -> qmult_ok Σ Μ Γ σ t.
Proof.
  apply qcheck_mult_iff.
Qed.

Theorem qcheck_mult_reflect Σ Μ Γ σ t :
  reflect (qmult_ok Σ Μ Γ σ t) (qcheck_mult Σ Μ Γ σ t).
Proof.
  destruct (qcheck_mult Σ Μ Γ σ t) eqn:Heq; constructor.
  - apply qcheck_mult_sound. exact Heq.
  - intros Hok. apply qcheck_mult_iff in Hok. rewrite Hok in Heq. discriminate.
Qed.

(** ** Completeness of [qcheck_mult] w.r.t. Full QTT Typing ([qtyping]) *)

Section Completeness.
  Context `{cf : checker_flags} {gc : GuardChecker}.

  Lemma eff_mode_sort_eq σ s1 s2 :
    Sort.is_propositional s1 = Sort.is_propositional s2 ->
    eff_mode σ s1 = eff_mode σ s2.
  Proof.
    unfold eff_mode. intro H. rewrite H. reflexivity.
  Qed.

  Lemma qctx_all_assumptions_zero_rev Δ :
    qctx_all_assumptions_zero Δ = true ->
    qctx_all_assumptions_zero (List.rev Δ) = true.
  Proof.
    unfold qctx_all_assumptions_zero.
    rewrite !forallb_forall.
    intros H x Hx. apply H. apply in_rev. exact Hx.
  Qed.

  Lemma qctx_all_assumptions_zero_subst_instance u Δ :
    qctx_all_assumptions_zero Δ = true ->
    qctx_all_assumptions_zero (qsubst_instance_ctx u Δ) = true.
  Proof.
    unfold qctx_all_assumptions_zero, qsubst_instance_ctx.
    induction Δ as [| [na ρ s [b|] ty] Δ' IH]; cbn; intro H; [reflexivity | exact (IH H) |].
    apply Bool.andb_true_iff in H as [Hρ Hrest].
    apply Bool.andb_true_iff; split; [exact Hρ | exact (IH Hrest)].
  Qed.

  Lemma qctx_all_assumptions_zero_mapi_rec_qsubst_decl s (f : nat -> nat) Δ k :
    qctx_all_assumptions_zero Δ = true ->
    qctx_all_assumptions_zero (mapi_rec (fun k' decl => qsubst_decl s (f k') decl) Δ k) = true.
  Proof.
    unfold qctx_all_assumptions_zero.
    revert k. induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros k H; cbn in *; [reflexivity | exact (IH _ H) |].
    apply Bool.andb_true_iff in H as [Hρ Hrest].
    apply Bool.andb_true_iff; split; [exact Hρ | exact (IH _ Hrest)].
  Qed.

  Lemma qctx_assumption_mults_qlift_ctx n k Δ :
    qctx_assumption_mults (qlift_ctx n k Δ) = qctx_assumption_mults Δ.
  Proof.
    unfold qctx_assumption_mults. f_equal.
    induction Δ as [| [na ρ s [b|] ty] Δ' IH]; cbn; [reflexivity | exact IH | f_equal; exact IH].
  Qed.

  Lemma qctx_assumption_mults_qsubst_ctx s k Δ :
    qctx_assumption_mults (qsubst_ctx s k Δ) = qctx_assumption_mults Δ.
  Proof.
    unfold qctx_assumption_mults. f_equal.
    induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; cbn; [reflexivity | exact IH | f_equal; exact IH].
  Qed.

  Lemma qctx_assumption_mults_expand_lets_ctx Γ Δ :
    qctx_assumption_mults (qexpand_lets_ctx Γ Δ) = qctx_assumption_mults Δ.
  Proof.
    unfold qexpand_lets_ctx, qexpand_lets_k_ctx.
    rewrite qctx_assumption_mults_qsubst_ctx, qctx_assumption_mults_qlift_ctx.
    reflexivity.
  Qed.

  Lemma qctx_inst_split_ctor_chk
    {Σ Μ Γ σ params_n args} {Δp Δf : qcontext} :
    qcontext_assumptions Δp = params_n ->
    qctx_all_assumptions_zero Δp = true ->
    qctx_inst (fun m _ a _ => qcheck_mult Σ Μ Γ m a = true) Γ σ args (Δp ++ Δf) ->
    (params_n <= #|args|)%nat /\
    forallb (qcheck_mult Σ Μ Γ MZero) (firstn params_n args) = true /\
    exists Δf' : qcontext,
      (List.map qd_mult
         (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf') =
       List.map qd_mult
         (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf)) /\
      (List.map (fun d => Sort.is_propositional d.(qd_sort))
         (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf') =
       List.map (fun d => Sort.is_propositional d.(qd_sort))
         (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf)) /\
      inhabited (qctx_inst (fun m _ a _ => qcheck_mult Σ Μ Γ m a = true) Γ σ (skipn params_n args) Δf').
  Proof.
    remember #|Δp| as len eqn:Hlen_dp.
    revert Δp params_n args Δf Hlen_dp.
    induction len as [| len IH]; intros [| [na ρ s [b|] ty] Δp'] params_n args Δf Hlen_dp Hlen Hz Hinst;
      cbn in *; try discriminate.
    - subst params_n. cbn in *.
      split; [lia |].
      split; [reflexivity |].
      exists Δf. split; [reflexivity | split; [reflexivity | exact (inhabits Hinst)]].
    - injection Hlen_dp as Hlen_dp.
      inversion Hinst as [| | ? ? ? ? ? ? ? Hrest]; subst.
      unfold qsubst_telescope in Hrest. rewrite mapi_app in Hrest.
      destruct (IH (mapi (fun k' decl => qsubst_decl [b] (k' + 0) decl) Δp')
                  (qcontext_assumptions Δp') args
                  (mapi (fun n x => qsubst_decl [b] (#|Δp'| + n + 0) x) Δf))
        as [Hle [Hpars [Δf' [Hmults [Hprops Hout]]]]];
        [rewrite mapi_length; reflexivity
        | unfold mapi; apply qcontext_assumptions_mapi_rec_qsubst_decl
        | unfold mapi; apply qctx_all_assumptions_zero_mapi_rec_qsubst_decl; exact Hz
        | exact Hrest
        |].
      split; [exact Hle | split; [exact Hpars |]].
      exists Δf'. split; [| split; [| exact Hout]].
      + rewrite Hmults. unfold mapi. apply qctx_mults_mapi_rec_qsubst_decl.
      + rewrite Hprops. unfold mapi. apply qctx_is_prop_mapi_rec_qsubst_decl.
    - injection Hlen_dp as Hlen_dp.
      destruct params_n as [| pn]; [discriminate |].
      injection Hlen as Hlen. cbn in Hinst.
      apply Bool.andb_true_iff in Hz as [Hρ Hz'].
      destruct ρ; [| discriminate].
      inversion Hinst as [| ? ? ? ? i inst ? Hi Hrest |]; subst.
      unfold qsubst_telescope in Hrest. rewrite mapi_app in Hrest.
      destruct (IH (mapi (fun k' decl => qsubst_decl [i] (k' + 0) decl) Δp')
                  (qcontext_assumptions Δp') inst
                  (mapi (fun n x => qsubst_decl [i] (#|Δp'| + n + 0) x) Δf))
        as [Hle [Hpars [Δf' [Hmults [Hprops Hout]]]]];
        [rewrite mapi_length; reflexivity
        | unfold mapi; apply qcontext_assumptions_mapi_rec_qsubst_decl
        | unfold mapi; apply qctx_all_assumptions_zero_mapi_rec_qsubst_decl; exact Hz'
        | exact Hrest
        |].
      split; [cbn; lia |].
      split.
      + cbn. apply Bool.andb_true_iff; split; [| exact Hpars].
        rewrite mult_mul_zero_r, eff_mode_zero in Hi. exact Hi.
      + exists Δf'. split; [| split; [| exact Hout]].
        * rewrite Hmults. unfold mapi. apply qctx_mults_mapi_rec_qsubst_decl.
        * rewrite Hprops. unfold mapi. apply qctx_is_prop_mapi_rec_qsubst_decl.
  Qed.

  Lemma qctx_inst_to_qcheck_ctor_fields Σ Μ Γ ind_mode ms ss args Δf :
    qctx_inst (fun m _ a _ => qcheck_mult Σ Μ Γ m a = true) Γ ind_mode args Δf ->
    List.map qd_mult
      (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf) = ms ->
    List.map (fun d => Sort.is_propositional d.(qd_sort))
      (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf) =
    List.map Sort.is_propositional ss ->
    qcheck_ctor_fields (qcheck_mult Σ Μ Γ) ind_mode ms ss args = true.
  Proof.
    intros Hinst. revert ms ss.
    induction Hinst as [| na ρ s t i inst Δ Hi Hrest IH | na ρ s b t inst Δ Hrest IH];
      intros ms ss Hmults Hprops; cbn in *.
    - subst ms. destruct ss; [reflexivity | discriminate].
    - subst ms. destruct ss as [| s' ss']; [discriminate |].
      cbn in Hprops. injection Hprops as Hs Hprops'.
      apply Bool.andb_true_iff; split.
      + rewrite (eff_mode_sort_eq (mult_mul ind_mode ρ) s' s (eq_sym Hs)). exact Hi.
      + apply IH.
        * unfold qsubst_telescope, mapi.
          apply (qctx_mults_mapi_rec_qsubst_decl [i] (fun k' => k' + 0) Δ 0).
        * unfold qsubst_telescope, mapi.
          rewrite (qctx_is_prop_mapi_rec_qsubst_decl [i] (fun k' => k' + 0) Δ 0).
          exact Hprops'.
    - apply IH.
      + unfold qsubst_telescope, mapi.
        rewrite (qctx_mults_mapi_rec_qsubst_decl [b] (fun k' => k' + 0) Δ 0). exact Hmults.
      + unfold qsubst_telescope, mapi.
        rewrite (qctx_is_prop_mapi_rec_qsubst_decl [b] (fun k' => k' + 0) Δ 0). exact Hprops.
  Qed.

  Theorem qcheck_mult_complete {Σ Μ Γ σ t T} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qtyping Σ Μ Γ σ t T ->
    qcheck_mult Σ Μ Γ σ t = true.
  Proof.
    intros Hnd. revert Γ σ t T.
    fix IH 5.
    intros Γ0 σ0 t0 T0 H.
    destruct H as [
      Γ σ n decl Hwf Hnth Hml
    | Γ σ s Hwf Hs
    | Γ σ na ρ A B s1 s2 HA Hrel HB
    | Γ σ na ρ A t B s1 s2 HA Hrel HB Ht
    | Γ σ na ρ b B t A s sA HB Hrel Hb HA Ht
    | Γ σ t na ρ A B sA sB u HA Hrel HB Ht Hu
    | Γ σ cst u decl qT Hwf Hdecl Hinst Hqt Hft Hml
    | Γ σ ind u args mdecl idecl qmdecl qidecl Hwf Hdi Hinst Hargs
    | Γ σ ind i u args mdecl idecl cdecl qmdecl qidecl qcdecl Hwf Hdc Hinst ind_sort_u Hargs
    | Γ σ ci p c brs indices ps mdecl idecl qmdecl qidecl qpredctx qptm ind_sort_u
        Hdi Hpret Hc Hside [Hwfbrs Hbrs] Hcty
    | Γ σ p c u mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args fm s
        Hdp Hinst Hfm Hml Hc Hlen Hpars Hsty Heqs
    | Γ σ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
    | Γ σ t A B s Ht HB Hconv
    | Γ σ A s s' HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    ].
    - (* qtype_Rel *)
      cbn. rewrite Hnth. exact Hml.
    - (* qtype_Sort *)
      reflexivity.
    - (* qtype_Prod *)
      cbn. apply Bool.andb_true_iff; split; [exact (IH _ _ _ _ HA) | exact (IH _ _ _ _ HB)].
    - (* qtype_Lambda *)
      cbn. repeat (apply Bool.andb_true_iff; split);
        [exact (IH _ _ _ _ HA) | exact (IH _ _ _ _ HB) | exact (IH _ _ _ _ Ht)].
    - (* qtype_LetIn *)
      cbn. repeat (apply Bool.andb_true_iff; split);
        [exact (IH _ _ _ _ HB) | exact (IH _ _ _ _ Hb) | exact (IH _ _ _ _ HA) | exact (IH _ _ _ _ Ht)].
    - (* qtype_App *)
      cbn. repeat (apply Bool.andb_true_iff; split);
        [exact (IH _ _ _ _ HA) | exact (IH _ _ _ _ HB) | exact (IH _ _ _ _ Ht) | exact (IH _ _ _ _ Hu)].
    - (* qtype_Const *)
      cbn. exact Hml.
    - (* qtype_Ind *)
      rewrite qcheck_mult_qInd.
      clear -IH Hargs.
      induction Hargs as [| na ρ s t i inst Δ Hi Hrest IHr | na ρ s b t inst Δ Hrest IHr];
        cbn; [reflexivity | | exact IHr].
      rewrite mult_mul_zero_l, eff_mode_zero in Hi.
      apply Bool.andb_true_iff; split; [exact (IH _ _ _ _ Hi) | exact IHr].
    - (* qtype_Construct *)
      rewrite qcheck_mult_qConstruct.
      pose proof Hdc.(qdc_ind).(qdi_pcuic) as Hdecl_ind.
      pose proof Hdc.(qdc_cdecl) as Hnth_ctor.
      cbn in Hdecl_ind, Hnth_ctor.
      rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdecl_ind), Hnth_ctor.
      unfold qcstr_telescope in Hargs.
      rewrite List.rev_app_distr in Hargs.
      assert (Hpar_len : qcontext_assumptions (List.rev (qsubst_instance_ctx u qmdecl.(qind_params))) =
                         context_assumptions mdecl.(ind_params)).
      { rewrite <- forget_qcontext_assumptions, forget_ctx_rev, forget_qsubst_instance_ctx,
                Hdc.(qdc_ind).(qdi_params_forget), context_assumptions_rev, context_assumptions_subst_instance.
        reflexivity. }
      assert (Hpar_zero : qctx_all_assumptions_zero (List.rev (qsubst_instance_ctx u qmdecl.(qind_params))) = true).
      { apply qctx_all_assumptions_zero_rev, qctx_all_assumptions_zero_subst_instance.
        exact Hdc.(qdc_ind).(qdi_params_zero). }
      assert (Hargs_chk :
        qctx_inst (fun m _ a _ => qcheck_mult Σ Μ Γ m a = true)
          Γ (eff_mode σ ind_sort_u) args
          (List.rev (qsubst_instance_ctx u qmdecl.(qind_params)) ++ List.rev (qsubst_instance_ctx u qcdecl.(qcstr_args)))).
      { clear -IH Hargs.
        induction Hargs; constructor; [exact (IH _ _ _ _ p) | exact IHHargs | exact IHHargs]. }
      destruct (@qctx_inst_split_ctor_chk Σ Μ Γ (eff_mode σ ind_sort_u)
                  (context_assumptions mdecl.(ind_params)) args
                  (List.rev (qsubst_instance_ctx u qmdecl.(qind_params)))
                  (List.rev (qsubst_instance_ctx u qcdecl.(qcstr_args)))
                  Hpar_len Hpar_zero Hargs_chk)
        as [Hle [Hpars [Δf' [Hmults [Hprops [Hfields]]]]]].
      apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split |].
      + apply Nat.leb_le. exact Hle.
      + exact Hpars.
      + eapply qctx_inst_to_qcheck_ctor_fields; [exact Hfields | |].
        * rewrite Hmults, qctx_mults_rev_subst_instance.
          symmetry. exact (qdeclared_constructor_mults Hdc).
        * rewrite Hprops, qctx_is_prop_rev_subst_instance, Hdc.(qdc_args_forget).
          fold (ctor_field_is_prop cdecl).
          apply ctor_field_is_prop_eq.
    - (* qtype_Case *)
      rewrite qcheck_mult_qCase.
      rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdi.(qdi_pcuic)).
      destruct Hside as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hps_eq]]]]]]]]]]].
      subst ps.
      apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split |].
      + exact (IH _ _ _ _ Hc).
      + apply Nat.eqb_eq.
        pose proof (All2_length Hdi.(qdi_ctors_forget)) as Hclen.
        rewrite <- Hclen. symmetry. eapply All2i_length; exact Hbrs.
      + pose proof Hdi.(qdi_mind) as Hmind.
        pose proof Hdi.(qdi_body) as Hbody_ind.
        assert (Hbrs_chk :
          forall k qcds brs0,
            (forall j qcd, nth_error qcds j = Some qcd ->
               nth_error qidecl.(qind_ctors) (k + j) = Some qcd) ->
            All2i (fun i qcd (br : qbranch qterm) =>
              qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcd) ×
              let qbrctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm i qcd in
              wf_local Σ (forget_ctx (qbrctxty.1 ++ Γ)) ×
              (qcheck_mult Σ Μ (qbrctxty.1 ++ Γ) (eff_mode σ p.(qpsort)) br.(qb_body) = true) ×
              qtyping Σ Μ (qbrctxty.1 ++ Γ) MZero qbrctxty.2 (qSort p.(qpsort)))
              k qcds brs0 ->
            qcheck_branches (qcheck_mult Σ Μ) Μ Γ ci.(ci_ind) p (eff_mode σ p.(qpsort)) k brs0 = true).
        { clear -Hmind Hbody_ind.
          intros k qcds brs0 Hshift Hall.
          induction Hall as [| i qcd br qcds' brs' [Heq [_ [Hbd _]]] Hrest IHrest];
            cbn; [reflexivity |].
          apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split |].
          - apply mult_list_eqb_eq.
            unfold qb_mults.
            change (List.rev (List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) br.(qb_ctx))))
              with (qctx_assumption_mults br.(qb_ctx)).
            rewrite (qeq_context_upto_names_mults Heq).
            unfold qcstr_branch_context.
            rewrite qctx_assumption_mults_expand_lets_ctx.
            unfold qenv_ctor_mults. rewrite Hmind, Hbody_ind.
            pose proof (Hshift 0 qcd eq_refl) as Hnth_qcd.
            rewrite Nat.add_0_r in Hnth_qcd. rewrite Hnth_qcd. reflexivity.
          - unfold qcase_branch_type, qcase_branch_type_gen in Hbd; cbn [fst] in Hbd.
            change (qcase_branch_context_gen ci.(ci_ind) qmdecl p.(qpparams) p.(qpuinst) (qforget_types br.(qb_ctx)) qcd)
              with (qcase_branch_context ci.(ci_ind) qmdecl p (qforget_types br.(qb_ctx)) qcd) in Hbd.
            rewrite (qcase_branch_context_eq _ _ _ _ _ Heq) in Hbd.
            exact Hbd.
          - apply IHrest. intros j qcd' Hj.
            replace (S i + j) with (i + S j) by lia.
            apply Hshift. cbn. exact Hj. }
        apply (Hbrs_chk 0 qidecl.(qind_ctors) brs).
        * intros j qcd Hj. exact Hj.
        * clear -IH Hbrs.
          induction Hbrs as [| i qcd br qcds' brs' [Heq [Hwf_b [Hbd Hty_b]]] Hrest IHrest];
            constructor; [| exact IHrest].
          split; [exact Heq | split; [exact Hwf_b | split; [exact (IH _ _ _ _ Hbd) | exact Hty_b]]].
    - (* qtype_Proj *)
      cbn. apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split |].
      + rewrite (qdeclared_projection_mult Hdp), Hfm.
        destruct qpdecl.(qproj_mult); reflexivity.
      + exact Hml.
      + exact (IH _ _ _ _ Hc).
    - (* qtype_Fix *)
      rewrite qcheck_mult_qFix, Hnth.
      apply Bool.andb_true_iff; split.
      + clear -IH Htypes.
        induction Htypes as [| d ds [Hty _] Hrest IHr]; cbn; [reflexivity |].
        apply Bool.andb_true_iff; split; [exact (IH _ _ _ _ Hty) | exact IHr].
      + clear -IH Hbodies.
        revert Hbodies. generalize (qfix_context mfix ++ Γ) as fctx. intros fctx Hbodies.
        induction Hbodies as [| d ds [Hbd _] Hrest IHr]; cbn; [reflexivity |].
        apply Bool.andb_true_iff; split; [exact (IH _ _ _ _ Hbd) | exact IHr].
    - (* qtype_Conv *) exact (IH _ _ _ _ Ht).
    - (* qtype_Up *) cbn. exact (IH _ _ _ _ HA).
    - (* qtype_Raise *) exact (IH _ _ _ _ Ht).
    - (* qtype_Lower *) exact (IH _ _ _ _ Ht).
  Qed.

  Corollary qtyping_qmult_ok {Σ Μ Γ σ t T} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qtyping Σ Μ Γ σ t T ->
    qmult_ok Σ Μ Γ σ t.
  Proof.
    intros Hnd Hty. apply qcheck_mult_sound. eapply qcheck_mult_complete; eassumption.
  Qed.

End Completeness.

(** ** Direct Static Non-Interference from the Executable Checker

    ANY term accepted by [qcheck_mult Σ Μ Γ MMany t = true] — completely
    independent of a full typing derivation! — has ZERO free [@0] variables
    (of non-propositional sort) after [qerase Σ Μ t]. *)

Theorem qcheck_mult_erase_no_zero_var Σ Μ (t : qterm) :
  forall Γ k decl,
    qcheck_mult Σ Μ Γ MMany t = true ->
    nth_error Γ k = Some decl ->
    decl.(qd_mult) = MZero ->
    Sort.is_propositional decl.(qd_sort) = false ->
    enoccur k (qerase Σ Μ t) = true.
Proof.
  induction t using qterm_rect_all; intros Γ k0 decl0 Hchk Hnth0 Hm0 Hsort0;
    try reflexivity.
  - (* qRel *)
    cbn in *.
    destruct (Nat.eqb n k0) eqn:Heq; [| reflexivity].
    apply Nat.eqb_eq in Heq. subst n.
    rewrite Hnth0, Hm0 in Hchk.
    exfalso. eapply eff_mode_le_zero_absurd; eassumption.
  - (* qLambda *)
    cbn in *.
    destruct (Sort.is_propositional sB) eqn:HsB; [reflexivity |].
    apply Bool.andb_true_iff in Hchk as [_ Hbd].
    rewrite (eff_mode_type MMany sB HsB) in Hbd.
    eapply IHt3; [exact Hbd | cbn; exact Hnth0 | exact Hm0 | exact Hsort0].
  - (* qLetIn *)
    cbn in *.
    destruct (Sort.is_propositional sT) eqn:HsT; [reflexivity |].
    apply Bool.andb_true_iff in Hchk as [H1 Ht].
    apply Bool.andb_true_iff in H1 as [H2 _].
    apply Bool.andb_true_iff in H2 as [_ Hb].
    rewrite (eff_mode_type MMany sT HsT) in Hb, Ht.
    apply Bool.andb_true_iff; split.
    + destruct (mult_eqb (eff_mode ρ sB) MZero) eqn:He; [reflexivity |].
      rewrite mult_mul_many_l in Hb.
      destruct (eff_mode ρ sB) eqn:Heff; [discriminate |].
      eapply IHt1; eassumption.
    + eapply IHt3; [exact Ht | cbn; exact Hnth0 | exact Hm0 | exact Hsort0].
  - (* qApp *)
    cbn in *.
    destruct (Sort.is_propositional sB) eqn:HsB; [reflexivity |].
    apply Bool.andb_true_iff in Hchk as [H1 Hu].
    apply Bool.andb_true_iff in H1 as [_ Hf].
    rewrite (eff_mode_type MMany sB HsB) in Hf, Hu.
    apply Bool.andb_true_iff; split.
    + eapply IHt3; eassumption.
    + destruct (mult_eqb (eff_mode ρ sA) MZero) eqn:He; [reflexivity |].
      rewrite mult_mul_many_l in Hu.
      destruct (eff_mode ρ sA) eqn:Heff; [discriminate |].
      eapply IHt4; eassumption.
  - (* qConst *)
    cbn. destruct (mult_eqb _ MZero); reflexivity.
  - (* qConstruct *)
    rewrite qcheck_mult_qConstruct in Hchk.
    cbn [qerase].
    destruct (lookup_ind_info Σ.1 ind) as [[mdecl idecl]|]; [| discriminate].
    destruct (nth_error idecl.(ind_ctors) k) as [cdecl|]; [| discriminate].
    destruct (Sort.is_propositional idecl.(ind_sort)) eqn:His; [reflexivity |].
    rewrite mask_ctor_fields_skip_map. cbn.
    apply Bool.andb_true_iff in Hchk as [_ Hfields].
    rewrite eff_mode_subst_instance, (eff_mode_type MMany _ His) in Hfields.
    rewrite ctor_field_is_prop_eq.
    assert (Hskip : All (fun a => forall Γ' k' d',
      qcheck_mult Σ Μ Γ' MMany a = true ->
      nth_error Γ' k' = Some d' ->
      d'.(qd_mult) = MZero ->
      Sort.is_propositional d'.(qd_sort) = false ->
      enoccur k' (qerase Σ Μ a) = true)
      (skipn (context_assumptions mdecl.(ind_params)) args)) by (apply All_skipn; exact X).
    clear X.
    revert Hfields.
    generalize (qenv_ctor_mults Μ ind k) as ms.
    generalize (ctor_field_sorts cdecl) as ss.
    intros ss ms Hfields. revert ms ss Hfields.
    induction Hskip; intros ms ss Hfields.
    + reflexivity.
    + destruct ms as [| ρ ms'], ss as [| s ss']; cbn in *; try discriminate.
      apply Bool.andb_true_iff in Hfields as [Ha Hrest].
      apply Bool.andb_true_iff; split; [| apply IHHskip; exact Hrest].
      destruct (mult_eqb ρ MZero || Sort.is_propositional s) eqn:He; [reflexivity |].
      apply Bool.orb_false_iff in He as [Hρ Hs].
      destruct ρ; [discriminate |].
      rewrite (eff_mode_type MMany s Hs) in Ha.
      eapply p; eassumption.
  - (* qCase *)
    rewrite qcheck_mult_qCase in Hchk.
    cbn [qerase].
    destruct (Sort.is_propositional p.(qpsort)) eqn:Hps; [reflexivity |].
    destruct (lookup_ind_info Σ.1 ci.(ci_ind)) as [[mdecl idecl]|]; [| discriminate].
    apply Bool.andb_true_iff in Hchk as [H1 Hbrs].
    apply Bool.andb_true_iff in H1 as [Hc _].
    rewrite (eff_mode_type MMany p.(qpsort) Hps) in Hc, Hbrs.
    assert (Hbrs_no :
      forallb (fun b : nat * eterm => enoccur (fst b + k0) (snd b))
        (List.map (fun b : qbranch qterm => (#|b.(qb_ctx)|, qerase Σ Μ b.(qb_body))) brs) = true).
    { clear -X2 Hbrs Hnth0 Hm0 Hsort0.
      revert Hbrs. generalize 0 as i.
      induction X2; intros i Hbrs; cbn in *; [reflexivity |].
      apply Bool.andb_true_iff in Hbrs as [H1 Hrest].
      apply Bool.andb_true_iff in H1 as [_ Hbd].
      apply Bool.andb_true_iff; split; [| eapply IHX2; exact Hrest].
      eapply (snd p0); [exact Hbd | | exact Hm0 | exact Hsort0].
      rewrite <- (qinst_case_context_length p.(qpparams) p.(qpuinst) x.(qb_ctx)).
      rewrite nth_error_app_ge_len. exact Hnth0. }
    destruct (Sort.is_propositional idecl.(ind_sort)) eqn:His.
    + destruct brs as [| br [| br2 brs']].
      * reflexivity.
      * cbn in Hbrs_no. rewrite Bool.andb_true_r in Hbrs_no.
        destruct br.(qb_ctx) as [| d ds] eqn:Hctx; cbn in *; [exact Hbrs_no |].
        rewrite Hctx, Bool.andb_true_r. exact Hbrs_no.
      * cbn in *. exact Hbrs_no.
    + cbn. apply Bool.andb_true_iff; split; [| exact Hbrs_no].
      rewrite eff_mode_subst_instance, (eff_mode_type MMany _ His) in Hc.
      eapply IHt0; eassumption.
  - (* qProj *)
    cbn in *.
    destruct (mult_eqb (eff_mode fm s) MZero) eqn:He; [reflexivity |].
    cbn. apply Bool.andb_true_iff in Hchk as [_ Hc].
    assert (Hs : Sort.is_propositional s = false).
    { destruct (Sort.is_propositional s) eqn:Hp; [rewrite (eff_mode_prop _ _ Hp) in He; discriminate | reflexivity]. }
    rewrite (eff_mode_type MMany s Hs) in Hc.
    eapply IHt; eassumption.
  - (* qFix *)
    rewrite qcheck_mult_qFix in Hchk.
    cbn [qerase].
    destruct (nth_error mfix idx) as [decl|]; [| discriminate].
    destruct (Sort.is_propositional decl.(qdef_sort)) eqn:Hdecl; [reflexivity |].
    apply Bool.andb_true_iff in Hchk as [_ Hbd].
    rewrite (eff_mode_type MMany decl.(qdef_sort) Hdecl) in Hbd.
    cbn [enoccur]. rewrite length_map.
    assert (Hnth_fix : nth_error (qfix_context mfix ++ Γ) (#|mfix| + k0) = Some decl0).
    { rewrite <- (qfix_context_length mfix), nth_error_app_ge_len. exact Hnth0. }
    clear -X Hbd Hnth_fix Hm0 Hsort0.
    revert Hbd Hnth_fix. generalize (#|mfix| + k0) as kk. generalize (qfix_context mfix) as fctx.
    intros fctx kk Hbd Hnth_fix.
    induction X; cbn in *; [reflexivity |].
    apply Bool.andb_true_iff in Hbd as [Hd Hrest].
    apply Bool.andb_true_iff; split; [| apply IHX; exact Hrest].
    destruct (Sort.is_propositional x.(qdef_sort)) eqn:Hds; [reflexivity |].
    rewrite (eff_mode_type MMany _ Hds) in Hd.
    eapply (snd p); eassumption.
Qed.

Corollary qcheck_mult_erase_subst_zero_invariant Σ Μ Γ t k decl :
  qcheck_mult Σ Μ Γ MMany t = true ->
  nth_error Γ k = Some decl ->
  decl.(qd_mult) = MZero ->
  Sort.is_propositional decl.(qd_sort) = false ->
  forall u1 u2,
    qerase Σ Μ (qsubst1 u1 k t) = qerase Σ Μ (qsubst1 u2 k t).
Proof.
  intros Hchk Hnth Hm Hsort u1 u2.
  unfold qsubst1. rewrite !qerase_qsubst. cbn.
  change (esubst1 (qerase Σ Μ u1) k (qerase Σ Μ t) =
          esubst1 (qerase Σ Μ u2) k (qerase Σ Μ t)).
  apply enoccur_esubst_irrel.
  eapply qcheck_mult_erase_no_zero_var; eassumption.
Qed.

(** ** Kernel-Checked Executable Tests ([eq_refl]) *)

Module QTTCheckerTests.
  Local Open Scope bs_scope.

  Definition test_mp : modpath := MPfile ["QTTTest"].
  Definition nat_kn : kername := (test_mp, "Nat").
  Definition nat_ind : inductive := {| inductive_mind := nat_kn; inductive_ind := 0 |}.
  Definition ghost_ax_kn : kername := (test_mp, "ghost_ax").
  Definition pair_kn : kername := (test_mp, "GhostPair").
  Definition pair_ind : inductive := {| inductive_mind := pair_kn; inductive_ind := 0 |}.
  Definition ghost_proj : projection :=
    {| proj_ind := pair_ind; proj_npars := 0; proj_arg := 0 |}.

  Definition sT : sort := Sort.type0.
  Definition an_rel (s : string) : aname :=
    {| binder_name := nNamed s; binder_relevance := Relevant |}.

  Definition qNat : qterm := qInd nat_ind [] [].
  Definition tNat : term := tInd nat_ind [] [].

  Definition nat_O_cdecl : constructor_body :=
    {| cstr_name := "O";
       cstr_args := [];
       cstr_indices := [];
       cstr_type := tNat;
       cstr_arity := 0 |}.

  Definition nat_S_cdecl : constructor_body :=
    {| cstr_name := "S";
       cstr_args := [vass (an_rel "n") sT tNat];
       cstr_indices := [];
       cstr_type := tProd (an_rel "n") sT sT tNat tNat;
       cstr_arity := 1 |}.

  Definition nat_idecl : one_inductive_body :=
    {| ind_name := "Nat";
       ind_indices := [];
       ind_sort := sT;
       ind_type := tSort sT;
       ind_type_sort := Sort.super sT;
       ind_kelim := Some IntoAny;
       ind_ctors := [nat_O_cdecl; nat_S_cdecl];
       ind_projs := [];
       ind_relevance := Relevant |}.

  Definition nat_mdecl : mutual_inductive_body :=
    {| ind_finite := Finite;
       ind_npars := 0;
       ind_npars_rec := 0;
       ind_params := [];
       ind_bodies := [nat_idecl];
       ind_universes := Monomorphic_ctx;
       ind_variance := None |}.

  Definition nat_qmdecl : qmutual_inductive_body :=
    {| qind_params := [];
       qind_bodies :=
         [ {| qind_indices := [];
              qind_ctors :=
                [ {| qcstr_args := []; qcstr_indices := [] |};
                  {| qcstr_args := [qvass (an_rel "n") MMany sT qNat]; qcstr_indices := [] |} ];
              qind_projs := [] |} ] |}.

  Definition pair_qmdecl : qmutual_inductive_body :=
    {| qind_params := [];
       qind_bodies :=
         [ {| qind_indices := [];
              qind_ctors :=
                [ {| qcstr_args := [qvass (an_rel "x") MMany sT qNat;
                                    qvass (an_rel "g") MZero sT qNat];
                     qcstr_indices := [] |} ];
              qind_projs :=
                [ {| qproj_mult := MZero; qproj_type := qNat |};
                  {| qproj_mult := MMany; qproj_type := qNat |} ] |} ] |}.

  Definition test_Σ : global_env_ext :=
    ({| universes := ContextSet.empty;
        declarations := [(nat_kn, InductiveDecl nat_mdecl)];
        retroknowledge := Retroknowledge.empty |},
     Monomorphic_ctx).

  Definition test_Μ : qenv :=
    {| qenv_const_mult := fun c => if eqb c ghost_ax_kn then MZero else MMany;
       qenv_const_sort := fun _ => sT;
       qenv_const_type := fun _ => Some qNat;
       qenv_const_body := fun _ => None;
       qenv_mind := fun kn =>
         if eqb kn nat_kn then Some nat_qmdecl
         else if eqb kn pair_kn then Some pair_qmdecl
         else None |}.

  (** 1. Valid [@0] ghost-argument function: [fun (@0 n : Nat) (x : Nat) => x]. *)
  Definition ex_valid_ghost_fn : qterm :=
    qLambda (an_rel "n") MZero sT sT qNat
      (qProd (an_rel "x") MMany sT sT qNat qNat)
      (qLambda (an_rel "x") MMany sT sT qNat qNat (qRel 0)).

  Example check_valid_ghost_fn :
    qcheck_mult test_Σ test_Μ [] MMany ex_valid_ghost_fn = true := eq_refl.

  (** 2. Valid [@0] variable used inside a [Prop] proof:
         under [n :@0 Nat, p :@ω (Nat -> Prop)], [p n] checked inside a [Prop] codomain. *)
  Definition ex_valid_zero_in_prop : qterm :=
    qLambda (an_rel "n") MZero sT sProp qNat (qSort sProp)
      (qApp (an_rel "m") MMany sT sProp qNat (qSort sProp)
        (qLambda (an_rel "m") MMany sT sProp qNat (qSort sProp) (qSort sProp))
        (qRel 0)).

  Example check_valid_zero_in_prop :
    qcheck_mult test_Σ test_Μ [] MMany ex_valid_zero_in_prop = true := eq_refl.

  (** 3. Leak 1: [@0] variable returned at [@ω] — REJECTED. *)
  Definition ex_leak1_var : qterm :=
    qLambda (an_rel "n") MZero sT sT qNat qNat (qRel 0).

  Example check_leak1_var :
    qcheck_mult test_Σ test_Μ [] MMany ex_leak1_var = false := eq_refl.

  (** 4. Leak 2: [@0] axiom returned at [@ω] — REJECTED. *)
  Definition ex_leak2_const : qterm :=
    qConst ghost_ax_kn [].

  Example check_leak2_const :
    qcheck_mult test_Σ test_Μ [] MMany ex_leak2_const = false := eq_refl.

  (** 5. Leak 3: [@0] field projected at [@ω] — REJECTED. *)
  Definition ex_leak3_proj : qterm :=
    qProj ghost_proj [] [] MZero sT (qRel 0).

  Example check_leak3_proj :
    qcheck_mult test_Σ test_Μ [qvass (an_rel "p") MMany sT qNat] MMany ex_leak3_proj = false := eq_refl.

  (** 6. Leak 4: [@0] variable passed to [@ω] parameter — REJECTED. *)
  Definition ex_leak4_arg : qterm :=
    qApp (an_rel "x") MMany sT sT qNat qNat
      (qLambda (an_rel "x") MMany sT sT qNat qNat (qRel 0))
      (qRel 0).

  Example check_leak4_arg :
    qcheck_mult test_Σ test_Μ [qvass (an_rel "n") MZero sT qNat] MMany ex_leak4_arg = false := eq_refl.

  (** 7. Leak 5: [@0] [Type] scrutinee matched into [Type] — REJECTED. *)
  Definition nat_ci : case_info :=
    {| ci_ind := nat_ind; ci_npar := 0; ci_relevance := Relevant |}.

  Definition nat_pred : qpredicate qterm :=
    {| qpparams := [];
       qpindices := [];
       qpsort := sT;
       qpuinst := [];
       qpcontext := [qvass (an_rel "n") MZero sT qNat];
       qpreturn := qNat |}.

  Definition ex_leak5_case : qterm :=
    qCase nat_ci nat_pred (qRel 0)
      [ {| qb_ctx := []; qb_body := qConstruct nat_ind 0 [] [] |};
        {| qb_ctx := [qvass (an_rel "k") MMany sT qNat]; qb_body := qRel 0 |} ].

  Example check_leak5_case :
    qcheck_mult test_Σ test_Μ [qvass (an_rel "n") MZero sT qNat] MMany ex_leak5_case = false := eq_refl.

  (** 8. Pre-[forget] projection agreement ([qdi_on_projs] / [qon_projection]):
         confirming [pair_qmdecl] satisfies [qon_projection] for both fields. *)
  Definition pair_cdecl : constructor_body :=
    {| cstr_name := "mkGhostPair";
       cstr_args := [vass (an_rel "x") sT tNat; vass (an_rel "g") sT tNat];
       cstr_indices := [];
       cstr_type := tProd (an_rel "g") sT sT tNat (tProd (an_rel "x") sT sT tNat (tInd pair_ind [] []));
       cstr_arity := 2 |}.

  Definition pair_idecl : one_inductive_body :=
    {| ind_name := "GhostPair";
       ind_indices := [];
       ind_sort := sT;
       ind_type := tSort sT;
       ind_type_sort := Sort.super sT;
       ind_kelim := Some IntoAny;
       ind_ctors := [pair_cdecl];
       ind_projs :=
         [ {| proj_name := "g"; proj_relevance := Relevant; proj_type := tNat; proj_sort := sT |};
           {| proj_name := "x"; proj_relevance := Relevant; proj_type := tNat; proj_sort := sT |} ];
       ind_relevance := Relevant |}.

  Definition pair_mdecl : mutual_inductive_body :=
    {| ind_finite := BiFinite;
       ind_npars := 0;
       ind_npars_rec := 0;
       ind_params := [];
       ind_bodies := [pair_idecl];
       ind_universes := Monomorphic_ctx;
       ind_variance := None |}.

  Definition pair_qidecl : qone_inductive_body :=
    {| qind_indices := [];
       qind_ctors :=
         [ {| qcstr_args := [qvass (an_rel "x") MMany sT qNat;
                             qvass (an_rel "g") MZero sT qNat];
              qcstr_indices := [] |} ];
       qind_projs :=
         [ {| qproj_mult := MZero; qproj_type := qNat |};
           {| qproj_mult := MMany; qproj_type := qNat |} ] |}.

  Lemma pair_qdi_on_projs :
    match pair_qidecl.(qind_projs), pair_qidecl.(qind_ctors) with
    | [], _ => True
    | _, [qcdecl] =>
        (#|pair_qidecl.(qind_projs)| = qcontext_assumptions qcdecl.(qcstr_args)) /\
        (forall k qp, nth_error pair_qidecl.(qind_projs) k = Some qp ->
           qon_projection pair_mdecl pair_idecl pair_qmdecl pair_qidecl qcdecl pair_ind k qp)
    | _, _ => False
    end.
  Proof.
    split; [reflexivity |].
    intros [| [| [| k]]] qp Hnth; cbn in Hnth; try discriminate;
      injection Hnth as <-; constructor; reflexivity.
  Qed.

  (** 9. Audit 1 §5.4 rejection test: a forged [qmutual_inductive_body] whose
         constructor field has type [Nat -> Nat] ([@ω] domain) while its projection
         has type [(@0 _ : Nat) -> Nat] ([@0] domain) — identical under [forget] —
         is REJECTED by [qon_projection]! *)
  Definition forged_kn : kername := (test_mp, "ForgedWrap").
  Definition forged_ind : inductive := {| inductive_mind := forged_kn; inductive_ind := 0 |}.

  Definition forged_cdecl : constructor_body :=
    {| cstr_name := "mkWrap";
       cstr_args := [vass (an_rel "f") sT (tProd (an_rel "x") sT sT tNat tNat)];
       cstr_indices := [];
       cstr_type := tProd (an_rel "f") sT sT (tProd (an_rel "x") sT sT tNat tNat) (tInd forged_ind [] []);
       cstr_arity := 1 |}.

  Definition forged_idecl : one_inductive_body :=
    {| ind_name := "ForgedWrap";
       ind_indices := [];
       ind_sort := sT;
       ind_type := tSort sT;
       ind_type_sort := Sort.super sT;
       ind_kelim := Some IntoAny;
       ind_ctors := [forged_cdecl];
       ind_projs :=
         [ {| proj_name := "unwrap"; proj_relevance := Relevant;
              proj_type := tProd (an_rel "x") sT sT tNat tNat; proj_sort := sT |} ];
       ind_relevance := Relevant |}.

  Definition forged_mdecl : mutual_inductive_body :=
    {| ind_finite := BiFinite;
       ind_npars := 0;
       ind_npars_rec := 0;
       ind_params := [];
       ind_bodies := [forged_idecl];
       ind_universes := Monomorphic_ctx;
       ind_variance := None |}.

  Definition forged_qcdecl : qconstructor_body :=
    {| qcstr_args := [qvass (an_rel "f") MMany sT (qProd (an_rel "x") MMany sT sT qNat qNat)];
       qcstr_indices := [] |}.

  Definition forged_qp : qprojection_body :=
    {| qproj_mult := MMany;
       qproj_type := qProd (an_rel "x") MZero sT sT qNat qNat |}.

  Definition forged_qidecl : qone_inductive_body :=
    {| qind_indices := [];
       qind_ctors := [forged_qcdecl];
       qind_projs := [forged_qp] |}.

  Definition forged_qmdecl : qmutual_inductive_body :=
    {| qind_params := [];
       qind_bodies := [forged_qidecl] |}.

  Lemma forged_proj_qenv_rejected :
    ~ qon_projection forged_mdecl forged_idecl forged_qmdecl forged_qidecl forged_qcdecl forged_ind 0 forged_qp.
  Proof.
    intros H. pose proof H.(qon_proj_type) as Hty. cbn in Hty. discriminate.
  Qed.

End QTTCheckerTests.
