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

(** Construct a QTT branch local context from a PCUIC branch context [ctx]
    and assumption multiplicities [ms] (in de Bruijn / reversed field order).
    Let-bindings in [ctx] receive [MMany] (they do not consume an entry of [ms]). *)
Fixpoint qctx_of_pcuic (ms : list mult) (ctx : context) : qcontext :=
  match ctx with
  | [] => []
  | d :: ctx' =>
      match d.(decl_body) with
      | None =>
          let ρ := match ms with m :: _ => m | [] => MZero end in
          let ms' := match ms with _ :: tl => tl | [] => [] end in
          qvass d.(decl_name) ρ d.(decl_sort) (qSort d.(decl_sort)) :: qctx_of_pcuic ms' ctx'
      | Some _ =>
          qvdef d.(decl_name) MMany d.(decl_sort) (qSort d.(decl_sort)) (qSort d.(decl_sort))
            :: qctx_of_pcuic ms ctx'
      end
  end.

Lemma qctx_of_pcuic_length ms ctx :
  #|qctx_of_pcuic ms ctx| = #|ctx|.
Proof.
  revert ms. induction ctx as [| d ctx' IH]; intros ms; cbn; [reflexivity |].
  destruct d.(decl_body); cbn; f_equal; apply IH.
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
  (Μ : qenv) (Γ : qcontext) (ind : inductive) (br_mode : mult) (i : nat)
  (brs : list (qbranch qterm)) : bool :=
  match brs with
  | [] => true
  | br :: brs' =>
      mult_list_eqb br.(qb_mults) (qenv_ctor_mults Μ ind i) &&
      chk (qctx_of_pcuic (List.rev br.(qb_mults)) br.(qb_ctx) ++ Γ) br_mode br.(qb_body) &&
      qcheck_branches chk Μ Γ ind br_mode (S i) brs'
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
  | qLetIn na ρ sB b B body T =>
      qcheck_mult Σ Μ Γ MZero B &&
      qcheck_mult Σ Μ Γ (eff_mode (mult_mul σ ρ) sB) b &&
      qcheck_mult Σ Μ (qvdef na ρ sB b B :: Γ) MZero T &&
      qcheck_mult Σ Μ (qvdef na ρ sB b B :: Γ) σ body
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
          let ind_sort_u := subst_instance_sort p.(puinst) idecl.(ind_sort) in
          let br_mode := eff_mode σ p.(psort) in
          let sc_mode := eff_mode br_mode ind_sort_u in
          qcheck_mult Σ Μ Γ sc_mode c &&
          Nat.eqb #|brs| #|idecl.(ind_ctors)| &&
          (fix go_brs (i : nat) (bs : list (qbranch qterm)) : bool :=
             match bs with
             | [] => true
             | br :: bs' =>
                 mult_list_eqb br.(qb_mults) (qenv_ctor_mults Μ ci.(ci_ind) i) &&
                 qcheck_mult Σ Μ (qctx_of_pcuic (List.rev br.(qb_mults)) br.(qb_ctx) ++ Γ)
                   br_mode br.(qb_body) &&
                 go_brs (S i) bs'
             end) 0 brs
      | None => false
      end
  | qProj p _ _ fm s c =>
      mult_eqb fm (qenv_proj_mult Μ p) &&
      mult_le (eff_mode σ s) fm &&
      qcheck_mult Σ Μ Γ (eff_mode σ s) c
  | qFix mfix _ =>
      let fctx := qfix_context mfix ++ Γ in
      (fix go_defs (ds : list (qdef qterm)) : bool :=
         match ds with
         | [] => true
         | d :: ds' =>
             qcheck_mult Σ Μ Γ MZero d.(qdef_type) &&
             qcheck_mult Σ Μ fctx (eff_mode σ d.(qdef_sort)) d.(qdef_body) &&
             go_defs ds'
         end) mfix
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
      let ind_sort_u := subst_instance_sort p.(puinst) idecl.(ind_sort) in
      let br_mode := eff_mode σ p.(psort) in
      let sc_mode := eff_mode br_mode ind_sort_u in
      qcheck_mult Σ Μ Γ sc_mode c &&
      Nat.eqb #|brs| #|idecl.(ind_ctors)| &&
      qcheck_branches (qcheck_mult Σ Μ) Μ Γ ci.(ci_ind) br_mode 0 brs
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
  forallb (fun d => qcheck_mult Σ Μ Γ MZero d.(qdef_type)) mfix &&
  forallb (fun d => qcheck_mult Σ Μ (qfix_context mfix ++ Γ) (eff_mode σ d.(qdef_sort)) d.(qdef_body)) mfix.
Proof.
  cbn.
  generalize (qfix_context mfix ++ Γ) as fctx. intros fctx.
  induction mfix as [| d ds IH]; cbn; [reflexivity |].
  rewrite IH.
  destruct (qcheck_mult Σ Μ Γ MZero d.(qdef_type)),
           (qcheck_mult Σ Μ fctx (eff_mode σ d.(qdef_sort)) d.(qdef_body)),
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
  (Μ : qenv) (Γ : qcontext) (ind : inductive) (br_mode : mult)
  : nat -> list (qbranch qterm) -> Prop :=
| qmbr_nil i : qmult_branches P Μ Γ ind br_mode i []
| qmbr_cons i br brs :
    br.(qb_mults) = qenv_ctor_mults Μ ind i ->
    P (qctx_of_pcuic (List.rev br.(qb_mults)) br.(qb_ctx) ++ Γ) br_mode br.(qb_body) ->
    qmult_branches P Μ Γ ind br_mode (S i) brs ->
    qmult_branches P Μ Γ ind br_mode i (br :: brs).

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
| qmok_LetIn Γ σ na ρ sB b B body T :
    qmult_ok Σ Μ Γ MZero B ->
    qmult_ok Σ Μ Γ (eff_mode (mult_mul σ ρ) sB) b ->
    qmult_ok Σ Μ (qvdef na ρ sB b B :: Γ) MZero T ->
    qmult_ok Σ Μ (qvdef na ρ sB b B :: Γ) σ body ->
    qmult_ok Σ Μ Γ σ (qLetIn na ρ sB b B body T)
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
    let ind_sort_u := subst_instance_sort p.(puinst) idecl.(ind_sort) in
    let br_mode := eff_mode σ p.(psort) in
    qmult_ok Σ Μ Γ (eff_mode br_mode ind_sort_u) c ->
    #|brs| = #|idecl.(ind_ctors)| ->
    qmult_branches (qmult_ok Σ Μ) Μ Γ ci.(ci_ind) br_mode 0 brs ->
    qmult_ok Σ Μ Γ σ (qCase ci p c brs)
| qmok_Proj Γ σ p u pars fm s c :
    fm = qenv_proj_mult Μ p ->
    mult_le (eff_mode σ s) fm = true ->
    qmult_ok Σ Μ Γ (eff_mode σ s) c ->
    qmult_ok Σ Μ Γ σ (qProj p u pars fm s c)
| qmok_Fix Γ σ mfix idx :
    Forall (fun d => qmult_ok Σ Μ Γ MZero d.(qdef_type)) mfix ->
    Forall (fun d => qmult_ok Σ Μ (qfix_context mfix ++ Γ) (eff_mode σ d.(qdef_sort)) d.(qdef_body)) mfix ->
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
  Μ Γ ind br_mode i brs :
  (forall br, In br brs -> forall Γ' σ', chk Γ' σ' br.(qb_body) = true <-> P Γ' σ' br.(qb_body)) ->
  qcheck_branches chk Μ Γ ind br_mode i brs = true <->
  qmult_branches P Μ Γ ind br_mode i brs.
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
    { clear -X. induction X; intros b Hb; [destruct Hb |].
      destruct Hb as [<- | Hb]; [intros Γ' σ'; apply p | apply IHX; exact Hb]. }
    destruct (lookup_ind_info Σ.1 ci.(ci_ind)) as [[mdecl idecl]|] eqn:Hlu.
    + rewrite !Bool.andb_true_iff, IHt, Nat.eqb_eq.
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
    assert (Hiff_bd : forall d, In d mfix ->
      qcheck_mult Σ Μ (qfix_context mfix ++ Γ) (eff_mode σ d.(qdef_sort)) d.(qdef_body) = true <->
      qmult_ok Σ Μ (qfix_context mfix ++ Γ) (eff_mode σ d.(qdef_sort)) d.(qdef_body)).
    { clear -X. generalize (qfix_context mfix ++ Γ) as fctx. intros fctx.
      induction X; intros d Hd; [destruct Hd |].
      destruct Hd as [<- | Hd]; [apply p | apply IHX; exact Hd]. }
    rewrite Bool.andb_true_iff, !forallb_forall.
    split.
    + intros [Hty Hbd]. constructor; apply Forall_forall; intros d Hd.
      * apply Hiff_ty; [exact Hd | apply Hty; exact Hd].
      * apply Hiff_bd; [exact Hd | apply Hbd; exact Hd].
    + intros H. inversion H as [| | | | | | | | | | | | ? ? ? ? Hty Hbd]; subst.
      rewrite !Forall_forall in Hty, Hbd.
      split; intros d Hd.
      * apply Hiff_ty; [exact Hd | apply Hty; exact Hd].
      * apply Hiff_bd; [exact Hd | apply Hbd; exact Hd].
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

(** ** Context Monotonicity for [qcheck_mult] *)

Definition qctx_mult_sub (Γ1 Γ2 : qcontext) : Type :=
  All2 (fun d1 d2 =>
    Sort.is_propositional d1.(qd_sort) = Sort.is_propositional d2.(qd_sort) /\
    mult_le d1.(qd_mult) d2.(qd_mult) = true) Γ1 Γ2.

Lemma qctx_mult_sub_refl Γ : qctx_mult_sub Γ Γ.
Proof.
  induction Γ as [| d Γ' IH]; constructor; [split; [reflexivity | apply mult_le_refl] | exact IH].
Qed.

Lemma qctx_mult_sub_app Γ1 Γ2 Δ1 Δ2 :
  qctx_mult_sub Γ1 Γ2 -> qctx_mult_sub Δ1 Δ2 -> qctx_mult_sub (Γ1 ++ Δ1) (Γ2 ++ Δ2).
Proof.
  intros H1 H2. apply All2_app; assumption.
Qed.

Lemma qctx_mult_sub_nth_error Γ1 Γ2 n d1 :
  qctx_mult_sub Γ1 Γ2 ->
  nth_error Γ1 n = Some d1 ->
  exists d2,
    nth_error Γ2 n = Some d2 /\
    Sort.is_propositional d1.(qd_sort) = Sort.is_propositional d2.(qd_sort) /\
    mult_le d1.(qd_mult) d2.(qd_mult) = true.
Proof.
  intros Hsub. revert n d1.
  induction Hsub as [| x y l1 l2 [Hs Hm] Hrest IH]; intros [| n] d1 Hnth; cbn in *; try discriminate.
  - injection Hnth as <-. exists y. repeat split; assumption.
  - exact (IH n d1 Hnth).
Qed.

Lemma eff_mode_sort_eq σ s1 s2 :
  Sort.is_propositional s1 = Sort.is_propositional s2 ->
  eff_mode σ s1 = eff_mode σ s2.
Proof.
  unfold eff_mode. intro H. rewrite H. reflexivity.
Qed.

Lemma qcheck_mult_ctx_mono Σ Μ (t : qterm) :
  forall Γ1 Γ2 σ,
    qctx_mult_sub Γ1 Γ2 ->
    qcheck_mult Σ Μ Γ1 σ t = true ->
    qcheck_mult Σ Μ Γ2 σ t = true.
Proof.
  induction t using qterm_rect_all; intros Γ1 Γ2 σ Hsub Hchk.
  - (* qRel *)
    cbn in *.
    destruct (nth_error Γ1 n) as [d1|] eqn:Hnth1; [| discriminate].
    destruct (qctx_mult_sub_nth_error _ _ _ _ Hsub Hnth1) as [d2 [Hnth2 [Hs Hm]]].
    rewrite Hnth2.
    rewrite <- (eff_mode_sort_eq σ d1.(qd_sort) d2.(qd_sort) Hs).
    eapply mult_le_trans; eassumption.
  - (* qSort *) reflexivity.
  - (* qUp *) cbn in *. eapply IHt; eassumption.
  - (* qProd *)
    cbn in *. apply Bool.andb_true_iff in Hchk as [HA HB].
    apply Bool.andb_true_iff; split.
    + eapply IHt1; eassumption.
    + eapply IHt2; [constructor; [split; [reflexivity | apply mult_le_refl] | exact Hsub] | exact HB].
  - (* qLambda *)
    cbn in *.
    apply Bool.andb_true_iff in Hchk as [HAB Ht].
    apply Bool.andb_true_iff in HAB as [HA HB].
    apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split |].
    + eapply IHt1; eassumption.
    + eapply IHt2; [constructor; [split; [reflexivity | apply mult_le_refl] | exact Hsub] | exact HB].
    + eapply IHt3; [constructor; [split; [reflexivity | apply mult_le_refl] | exact Hsub] | exact Ht].
  - (* qLetIn *)
    cbn in *.
    apply Bool.andb_true_iff in Hchk as [H1 Ht].
    apply Bool.andb_true_iff in H1 as [H2 HT].
    apply Bool.andb_true_iff in H2 as [HB Hb].
    repeat (apply Bool.andb_true_iff; split).
    + eapply IHt2; eassumption.
    + eapply IHt1; eassumption.
    + eapply IHt4; [constructor; [split; [reflexivity | apply mult_le_refl] | exact Hsub] | exact HT].
    + eapply IHt3; [constructor; [split; [reflexivity | apply mult_le_refl] | exact Hsub] | exact Ht].
  - (* qApp *)
    cbn in *.
    apply Bool.andb_true_iff in Hchk as [H1 Hu].
    apply Bool.andb_true_iff in H1 as [H2 Hf].
    apply Bool.andb_true_iff in H2 as [HA HB].
    repeat (apply Bool.andb_true_iff; split).
    + eapply IHt1; eassumption.
    + eapply IHt2; [constructor; [split; [reflexivity | apply mult_le_refl] | exact Hsub] | exact HB].
    + eapply IHt3; eassumption.
    + eapply IHt4; eassumption.
  - (* qConst *) exact Hchk.
  - (* qInd *)
    rewrite !qcheck_mult_qInd in *.
    rewrite !forallb_forall in *.
    intros a Ha.
    assert (IH_a : forall Γ1' Γ2' σ', qctx_mult_sub Γ1' Γ2' ->
      qcheck_mult Σ Μ Γ1' σ' a = true -> qcheck_mult Σ Μ Γ2' σ' a = true).
    { clear -X Ha. induction X; [destruct Ha |].
      destruct Ha as [<- | Ha]; [exact p | apply IHX; exact Ha]. }
    eapply IH_a; [exact Hsub | apply Hchk; exact Ha].
  - (* qConstruct *)
    rewrite !qcheck_mult_qConstruct in *.
    destruct (lookup_ind_info Σ.1 ind) as [[mdecl idecl]|]; [| discriminate].
    destruct (nth_error idecl.(ind_ctors) k) as [cdecl|]; [| discriminate].
    apply Bool.andb_true_iff in Hchk as [H1 Hfields].
    apply Bool.andb_true_iff in H1 as [Hlen Hpars].
    apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split; [exact Hlen |] |].
    + rewrite !forallb_forall in *. intros a Ha.
      assert (Hin : In a args) by (eapply firstn_In; eassumption).
      assert (IH_a : forall Γ1' Γ2' σ', qctx_mult_sub Γ1' Γ2' ->
        qcheck_mult Σ Μ Γ1' σ' a = true -> qcheck_mult Σ Μ Γ2' σ' a = true).
      { clear -X Hin. induction X; [destruct Hin |].
        destruct Hin as [<- | Hin]; [exact p | apply IHX; exact Hin]. }
      eapply IH_a; [exact Hsub | apply Hpars; exact Ha].
    + revert Hfields.
      generalize (qenv_ctor_mults Μ ind k) as ms.
      generalize (ctor_field_sorts cdecl) as ss.
      generalize (eff_mode σ (subst_instance_sort ui idecl.(ind_sort))) as im.
      assert (Hskip : All (fun a => forall Γ1' Γ2' σ', qctx_mult_sub Γ1' Γ2' ->
        qcheck_mult Σ Μ Γ1' σ' a = true -> qcheck_mult Σ Μ Γ2' σ' a = true)
        (skipn (context_assumptions mdecl.(ind_params)) args)) by (apply All_skipn; exact X).
      clear X Hpars Hlen.
      intros im ss ms Hfields. revert ms ss Hfields.
      induction Hskip; intros ms ss Hfields.
      * destruct ms, ss; exact Hfields.
      * destruct ms as [| ρ ms'], ss as [| s ss']; cbn in *; try discriminate.
        apply Bool.andb_true_iff in Hfields as [Ha Hrest].
        apply Bool.andb_true_iff; split; [eapply p; eassumption | apply IHHskip; exact Hrest].
  - (* qCase *)
    rewrite !qcheck_mult_qCase in *.
    destruct (lookup_ind_info Σ.1 ci.(ci_ind)) as [[mdecl idecl]|]; [| discriminate].
    apply Bool.andb_true_iff in Hchk as [H1 Hbrs].
    apply Bool.andb_true_iff in H1 as [Hc Hlen].
    apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split; [eapply IHt; eassumption | exact Hlen] |].
    clear Hlen Hc.
    revert Hbrs.
    generalize (eff_mode σ p.(psort)) as bm.
    generalize 0 as i.
    intros i bm Hbrs. revert i Hbrs.
    induction X; intros i Hbrs; cbn in *; [reflexivity |].
    apply Bool.andb_true_iff in Hbrs as [H1 Hrest].
    apply Bool.andb_true_iff in H1 as [Hm Hbd].
    apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split; [exact Hm |] | apply IHX; exact Hrest].
    eapply p0; [apply qctx_mult_sub_app; [apply qctx_mult_sub_refl | exact Hsub] | exact Hbd].
  - (* qProj *)
    cbn in *.
    apply Bool.andb_true_iff in Hchk as [H1 Hc].
    apply Bool.andb_true_iff; split; [exact H1 | eapply IHt; eassumption].
  - (* qFix *)
    rewrite !qcheck_mult_qFix in *.
    apply Bool.andb_true_iff in Hchk as [Hty Hbd].
    apply Bool.andb_true_iff; split; rewrite !forallb_forall in *; intros d Hd.
    + assert (IH_ty : forall Γ1' Γ2' σ', qctx_mult_sub Γ1' Γ2' ->
        qcheck_mult Σ Μ Γ1' σ' d.(qdef_type) = true -> qcheck_mult Σ Μ Γ2' σ' d.(qdef_type) = true).
      { clear -X Hd. induction X; [destruct Hd |].
        destruct Hd as [<- | Hd]; [apply p | apply IHX; exact Hd]. }
      eapply IH_ty; [exact Hsub | apply Hty; exact Hd].
    + assert (IH_bd : forall Γ1' Γ2' σ', qctx_mult_sub Γ1' Γ2' ->
        qcheck_mult Σ Μ Γ1' σ' d.(qdef_body) = true -> qcheck_mult Σ Μ Γ2' σ' d.(qdef_body) = true).
      { clear -X Hd. induction X; [destruct Hd |].
        destruct Hd as [<- | Hd]; [apply p | apply IHX; exact Hd]. }
      eapply IH_bd;
        [apply qctx_mult_sub_app; [apply qctx_mult_sub_refl | exact Hsub] | apply Hbd; exact Hd].
Qed.

(** ** Completeness of [qcheck_mult] w.r.t. Full QTT Typing ([qtyping]) *)

Section Completeness.
  Context `{cf : checker_flags} {gc : GuardChecker}.

  (** Context shape relation preserving assumption-vs-let status and sort propositionality. *)
  Definition ctx_shape_rel (c1 c2 : context) : Type :=
    All2 (fun d1 d2 =>
      (match d1.(decl_body) with None => true | Some _ => false end =
       match d2.(decl_body) with None => true | Some _ => false end) /\
      Sort.is_propositional d1.(decl_sort) = Sort.is_propositional d2.(decl_sort)) c1 c2.

  Lemma ctx_shape_rel_sym c1 c2 : ctx_shape_rel c1 c2 -> ctx_shape_rel c2 c1.
  Proof.
    induction 1 as [| d1 d2 l1 l2 [Hb Hs] Hrest IH]; constructor; [split; symmetry; assumption | exact IH].
  Qed.

  Lemma ctx_shape_rel_trans c1 c2 c3 :
    ctx_shape_rel c1 c2 -> ctx_shape_rel c2 c3 -> ctx_shape_rel c1 c3.
  Proof.
    intros H12. revert c3.
    induction H12 as [| d1 d2 l1 l2 [Hb1 Hs1] Hrest IH]; intros c3 H23;
      inversion H23 as [| ? d3 ? l3 [Hb2 Hs2] Hrest']; subst.
    - constructor.
    - constructor; [split; etransitivity; eassumption | apply IH; exact Hrest'].
  Qed.

  Lemma eq_context_upto_names_shape c1 c2 :
    eq_context_upto_names c1 c2 -> ctx_shape_rel c1 c2.
  Proof.
    induction 1 as [| d1 d2 l1 l2 Hd Hrest IH]; constructor; [| exact IH].
    destruct Hd; cbn; split; reflexivity.
  Qed.

  Lemma subst_instance_shape u c :
    ctx_shape_rel (subst_instance u c) c.
  Proof.
    induction c as [| [na [b|] ty s] c' IH]; cbn; constructor; [| exact IH | | exact IH].
    - unfold map_decl_su; cbn. split; [reflexivity | apply is_prop_subst_instance_sort].
    - unfold map_decl_su; cbn. split; [reflexivity | apply is_prop_subst_instance_sort].
  Qed.

  Lemma subst_context_shape s k c :
    ctx_shape_rel (subst_context s k c) c.
  Proof.
    induction c as [| d c' IH].
    - unfold subst_context, fold_context_k; constructor.
    - rewrite subst_context_snoc. unfold snoc.
      constructor; [| exact IH].
      destruct d as [na [b|] ty s0]; unfold subst_decl, map_decl; cbn; split; reflexivity.
  Qed.

  Lemma map2_set_binder_name_shape ns c :
    #|ns| = #|c| ->
    ctx_shape_rel (map2 set_binder_name ns c) c.
  Proof.
    revert ns. induction c as [| d c' IH]; intros [| na ns'] Hlen; cbn in *; try discriminate.
    - constructor.
    - injection Hlen as Hlen. constructor; [| apply IH; exact Hlen].
      unfold set_binder_name; cbn. split; reflexivity.
  Qed.

  Lemma qbr_ctx_sub_qctx_of_pcuic qbr_ctx bctx ms :
    ctx_shape_rel (forget_ctx qbr_ctx) bctx ->
    List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) qbr_ctx) = ms ->
    qctx_mult_sub qbr_ctx (qctx_of_pcuic ms bctx).
  Proof.
    intros Hsh. revert ms.
    induction qbr_ctx as [| qd qbr' IH] in bctx, Hsh |- *; intros ms Hms;
      inversion Hsh as [| ? y ? bctx' [Hb Hs] Hrest]; subst; cbn in *.
    - constructor.
    - destruct qd as [qna qm qs [qb|] qt], y as [cna [cb|] ct cs]; cbn in *; try discriminate.
      + constructor; [split; [exact Hs | apply mult_le_many_r] | apply IH; [exact Hrest | reflexivity]].
      + constructor; [split; [exact Hs | apply mult_le_refl] | apply IH; [exact Hrest | reflexivity]].
  Qed.

  Lemma qctx_inst_split_ctor_chk
    {P : mult -> qcontext -> qterm -> term -> Type}
    {Σ Μ Γ σ params_n ms args} {Δp Δf : context} :
    context_assumptions Δp = params_n ->
    qctx_inst P Γ σ (repeat MZero params_n ++ ms) args (Δp ++ Δf) ->
    (forall m a T, P m Γ a T -> qcheck_mult Σ Μ Γ m a = true) ->
    (params_n <= #|args|)%nat /\
    forallb (qcheck_mult Σ Μ Γ MZero) (firstn params_n args) = true /\
    exists Δf' : context,
      (List.map (fun d => Sort.is_propositional d.(decl_sort))
         (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Δf') =
       List.map (fun d => Sort.is_propositional d.(decl_sort))
         (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Δf)) /\
      inhabited (qctx_inst (fun m _ a _ => qcheck_mult Σ Μ Γ m a = true) Γ σ ms (skipn params_n args) Δf').
  Proof.
    remember #|Δp| as len eqn:Hlen_dp.
    revert Δp params_n args Δf Hlen_dp.
    induction len as [| len IH]; intros [| [na [b|] ty s] Δp'] params_n args Δf Hlen_dp Hlen Hinst Hchk;
      cbn in *; try discriminate.
    - subst params_n. cbn in *.
      repeat split; [lia |].
      exists Δf. split; [reflexivity |].
      constructor. clear -Hinst Hchk.
      induction Hinst; constructor; [eapply Hchk; exact p | exact IHHinst | exact IHHinst].
    - injection Hlen_dp as Hlen_dp.
      inversion Hinst as [| | ? ? ? ? ? ? ? Hrest]; subst.
      unfold subst_telescope in Hrest. rewrite mapi_app in Hrest.
      destruct (IH (mapi (fun k' decl => map_decl (subst [b] (k' + 0)) decl) Δp')
                  (context_assumptions Δp') args
                  (mapi (fun n x => map_decl (subst [b] (#|Δp'| + n + 0)) x) Δf))
        as [Hle [Hpars [Δf' [Hprops Hout]]]];
        [rewrite mapi_length; reflexivity
        | unfold mapi; apply context_assumptions_mapi_rec_map_decl
        | exact Hrest
        | exact Hchk
        |].
      repeat split; [exact Hle | exact Hpars |].
      exists Δf'. split; [| exact Hout].
      rewrite Hprops. unfold mapi. apply is_prop_filter_mapi_rec_map_decl.
    - injection Hlen_dp as Hlen_dp.
      destruct params_n as [| pn]; [discriminate |].
      injection Hlen as Hlen. cbn in Hinst.
      inversion Hinst as [| ? ? ? ? ? i inst ? Hi Hrest |]; subst.
      unfold subst_telescope in Hrest. rewrite mapi_app in Hrest.
      destruct (IH (mapi (fun k' decl => map_decl (subst [forget i] (k' + 0)) decl) Δp')
                  (context_assumptions Δp') inst
                  (mapi (fun n x => map_decl (subst [forget i] (#|Δp'| + n + 0)) x) Δf))
        as [Hle [Hpars [Δf' [Hprops Hout]]]];
        [rewrite mapi_length; reflexivity
        | unfold mapi; apply context_assumptions_mapi_rec_map_decl
        | exact Hrest
        | exact Hchk
        |].
      repeat split.
      + cbn. lia.
      + cbn. apply Bool.andb_true_iff; split; [| exact Hpars].
        rewrite mult_mul_zero_r, eff_mode_zero in Hi.
        eapply Hchk; exact Hi.
      + exists Δf'. split; [| exact Hout].
        rewrite Hprops. unfold mapi. apply is_prop_filter_mapi_rec_map_decl.
  Qed.

  Lemma qctx_inst_to_qcheck_ctor_fields Σ Μ Γ ind_mode ms ss args Δf :
    qctx_inst (fun m _ a _ => qcheck_mult Σ Μ Γ m a = true) Γ ind_mode ms args Δf ->
    List.map (fun d => Sort.is_propositional d.(decl_sort))
      (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Δf) =
    List.map Sort.is_propositional ss ->
    qcheck_ctor_fields (qcheck_mult Σ Μ Γ) ind_mode ms ss args = true.
  Proof.
    intros Hinst. revert ss.
    induction Hinst as [| na s t ρ ms i inst Δ Hi Hrest IH | na s b t ms inst Δ Hrest IH];
      intros ss Hprops; cbn in *.
    - destruct ss; [reflexivity | discriminate].
    - destruct ss as [| s' ss']; [discriminate |].
      cbn in Hprops. injection Hprops as Hs Hprops'.
      apply Bool.andb_true_iff; split.
      + rewrite (eff_mode_sort_eq (mult_mul ind_mode ρ) s' s (eq_sym Hs)). exact Hi.
      + apply IH. unfold subst_telescope, mapi.
        rewrite is_prop_filter_mapi_rec_map_decl. exact Hprops'.
    - apply IH. unfold subst_telescope, mapi.
      rewrite is_prop_filter_mapi_rec_map_decl. exact Hprops.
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
    | Γ σ ind u args mdecl idecl Hwf Hdecl Hinst Hargs
    | Γ σ ind i u args mdecl idecl cdecl qret Hwf Hdecl Hinst ind_sort_u Hargs Hret
    | Γ σ ci p c brs indices ps mdecl idecl qsc_ty qret predctx ptm ind_sort_u
        Hdecl Hpret Hc Hsc_eq Hside Hwfbrs Hbrs Hcty Hret
    | Γ σ p c u mdecl idecl cdecl pdecl args fm s qsc_ty qfty
        Hdecl Hinst Hfm Hml Hc Hsc_eq Hlen Hpars Hsty Heqs Hfty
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
      induction Hargs as [| na s t ρ ms i inst Δ [qT' [Hi _]] Hrest IHr | na s b t ms inst Δ Hrest IHr];
        cbn; [reflexivity | | exact IHr].
      rewrite mult_mul_zero_l, eff_mode_zero in Hi.
      apply Bool.andb_true_iff; split; [exact (IH _ _ _ _ Hi) | exact IHr].
    - (* qtype_Construct *)
      rewrite qcheck_mult_qConstruct.
      destruct Hdecl as [Hdecl_ind Hnth_ctor]. cbn in Hdecl_ind, Hnth_ctor.
      rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdecl_ind), Hnth_ctor.
      unfold cstr_telescope, app_context in Hargs.
      rewrite List.rev_app_distr in Hargs.
      assert (Hpar_len : context_assumptions (List.rev (subst_instance u mdecl.(ind_params))) =
                         context_assumptions mdecl.(ind_params)).
      { rewrite context_assumptions_rev, context_assumptions_subst_instance. reflexivity. }
      assert (Hargs_chk :
        qctx_inst (fun m _ a _ => qcheck_mult Σ Μ Γ m a = true)
          Γ (eff_mode σ ind_sort_u)
          (repeat MZero (context_assumptions mdecl.(ind_params)) ++ qenv_ctor_mults Μ ind i)
          args
          (List.rev (subst_instance u mdecl.(ind_params)) ++ List.rev (subst_instance u cdecl.(cstr_args)))).
      { clear -IH Hargs.
        induction Hargs; constructor; [| exact IHHargs | exact IHHargs].
        destruct p as [qT' [Hx _]]. exact (IH _ _ _ _ Hx). }
      destruct (@qctx_inst_split_ctor_chk _ Σ Μ Γ (eff_mode σ ind_sort_u)
                  (context_assumptions mdecl.(ind_params))
                  (qenv_ctor_mults Μ ind i) args
                  (List.rev (subst_instance u mdecl.(ind_params)))
                  (List.rev (subst_instance u cdecl.(cstr_args)))
                  Hpar_len Hargs_chk (fun _ _ _ Hx => Hx))
        as [Hle [Hpars [Δf' [Hprops [Hfields]]]]].
      apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split |].
      + apply Nat.leb_le. exact Hle.
      + exact Hpars.
      + eapply qctx_inst_to_qcheck_ctor_fields; [exact Hfields |].
        rewrite Hprops, ctor_field_is_prop_subst_instance.
        fold (ctor_field_is_prop cdecl).
        apply ctor_field_is_prop_eq.
    - (* qtype_Case *)
      rewrite qcheck_mult_qCase.
      rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdecl).
      destruct Hside as [_ _ _ _ _ _ _ _ _ _ _ Hps_eq].
      subst ps.
      apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split |].
      + exact (IH _ _ _ _ Hc).
      + apply Nat.eqb_eq. symmetry. eapply All2i_length; exact Hbrs.
      + clear -IH Hbrs.
        induction Hbrs as [| i cd br cds brs' X Hrest IHrest]; cbn; [reflexivity |].
        destruct X as [Hbm [Heq [_ [[qbr_ctx [[Hfctx Hfm] [qbr_ty [Hbody _]]]] _]]]].
        apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split | exact IHrest].
        * apply mult_list_eqb_eq. exact Hbm.
        * pose proof (IH _ _ _ _ Hbody) as Hbd_chk.
          eapply qcheck_mult_ctx_mono; [| exact Hbd_chk].
          apply qctx_mult_sub_app; [| apply qctx_mult_sub_refl].
          eapply qbr_ctx_sub_qctx_of_pcuic; [| rewrite Hbm; exact Hfm].
          rewrite Hfctx.
          unfold case_branch_type, case_branch_type_gen, case_branch_context_gen,
            pre_case_branch_context_gen, inst_case_context, forget_types; cbn.
          eapply ctx_shape_rel_trans.
          -- apply map2_set_binder_name_shape.
             rewrite length_map, subst_context_length, subst_instance_length.
             exact (eq_context_upto_names_length Heq).
          -- eapply ctx_shape_rel_trans; [apply subst_context_shape |].
             eapply ctx_shape_rel_trans; [apply subst_instance_shape |].
             apply ctx_shape_rel_sym, eq_context_upto_names_shape. exact Heq.
    - (* qtype_Proj *)
      cbn. apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split |].
      + subst fm. destruct (qenv_proj_mult Μ p); reflexivity.
      + exact Hml.
      + exact (IH _ _ _ _ Hc).
    - (* qtype_Fix *)
      rewrite qcheck_mult_qFix.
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
    apply Bool.andb_true_iff in Hchk as [H1 Ht].
    apply Bool.andb_true_iff in H1 as [H2 _].
    apply Bool.andb_true_iff in H2 as [_ Hb].
    apply Bool.andb_true_iff; split.
    + destruct (mult_eqb (eff_mode ρ sB) MZero) eqn:He; [reflexivity |].
      destruct ρ; [rewrite eff_mode_zero in He; discriminate |].
      destruct (eff_mode MMany sB) eqn:Heff; [discriminate |].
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
    destruct (Sort.is_propositional p.(psort)) eqn:Hps; [reflexivity |].
    destruct (lookup_ind_info Σ.1 ci.(ci_ind)) as [[mdecl idecl]|]; [| discriminate].
    apply Bool.andb_true_iff in Hchk as [H1 Hbrs].
    apply Bool.andb_true_iff in H1 as [Hc _].
    rewrite (eff_mode_type MMany p.(psort) Hps) in Hc, Hbrs.
    assert (Hbrs_no :
      forallb (fun b : nat * eterm => enoccur (fst b + k0) (snd b))
        (List.map (fun b : qbranch qterm => (#|b.(qb_ctx)|, qerase Σ Μ b.(qb_body))) brs) = true).
    { clear -X Hbrs Hnth0 Hm0 Hsort0.
      revert Hbrs. generalize 0 as i.
      induction X; intros i Hbrs; cbn in *; [reflexivity |].
      apply Bool.andb_true_iff in Hbrs as [H1 Hrest].
      apply Bool.andb_true_iff in H1 as [_ Hbd].
      apply Bool.andb_true_iff; split; [| eapply IHX; exact Hrest].
      eapply p; [exact Hbd | | exact Hm0 | exact Hsort0].
      rewrite <- (qctx_of_pcuic_length (List.rev x.(qb_mults)) x.(qb_ctx)).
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
      eapply IHt; eassumption.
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
    apply Bool.andb_true_iff in Hchk as [_ Hbd].
    cbn [qerase enoccur]. rewrite length_map.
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
  Definition an_irr (s : string) : aname :=
    {| binder_name := nNamed s; binder_relevance := Irrelevant |}.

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
       qenv_ctor_mults := fun _ k => match k with 0 => [] | _ => [MMany] end;
       qenv_proj_mult := fun p => if eqb p ghost_proj then MZero else MMany |}.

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

  Definition nat_pred : predicate term :=
    {| pparams := [];
       pindices := [];
       psort := sT;
       puinst := [];
       pcontext := [vass (an_rel "n") sT tNat];
       preturn := tNat |}.

  Definition ex_leak5_case : qterm :=
    qCase nat_ci nat_pred (qRel 0)
      [ {| qb_mults := []; qb_ctx := []; qb_body := qConstruct nat_ind 0 [] [] |};
        {| qb_mults := [MMany]; qb_ctx := [vass (an_rel "k") sT tNat]; qb_body := qRel 0 |} ].

  Example check_leak5_case :
    qcheck_mult test_Σ test_Μ [qvass (an_rel "n") MZero sT qNat] MMany ex_leak5_case = false := eq_refl.

End QTTCheckerTests.
