(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Annotated Term Syntax & Forgetful Translation to PCUIC

    Defines [qterm], the Phase 1.5 multiplicity-annotated syntax extending
    Rocq4All's fully sort-annotated [PCUICAst.term] with [{0, ω}] annotations
    matching [mytt/src/core.rs] and [mytt/docs/PHASE_1_5_QTT_ERASURE.md]:
    - [qProd], [qLambda], [qApp], [qLetIn] carry domain/binding multiplicity [ρ : mult].
    - [qProj] carries field multiplicity [fm : mult].
    - [qbranch] carries branch field multiplicities [qb_mults : list mult].
    - [qenv] pairs with Rocq4All's [global_env_ext] to supply multiplicities for
      constants, constructor fields, and projections.

    The forgetful translation [forget : qterm -> PCUICAst.term] strips ONLY the
    [{0, ω}] annotations and commutes on the nose with lifting, substitution,
    and universe instantiation. *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICSigmaCalculus.
From MetaRocq.QTT Require Export QTTMult.

Set Default Goal Selector "!".

Record qbranch {T : Type} := mk_qbranch {
  qb_mults : list mult;
  qb_ctx : list context_decl;
  qb_body : T;
}.
Arguments qbranch : clear implicits.
Arguments mk_qbranch {_}.

Record qdef {T : Type} := mk_qdef {
  qdef_name : aname;
  qdef_type : T;
  qdef_body : T;
  qdef_rarg : nat;
  qdef_sort : sort;
}.
Arguments qdef : clear implicits.
Arguments mk_qdef {_}.

Inductive qterm : Type :=
| qRel (n : nat)
| qSort (s : sort)
| qUp (s s' : sort) (A : qterm)
| qProd (na : aname) (ρ : mult) (sA sB : sort) (A B : qterm)
| qLambda (na : aname) (ρ : mult) (sA sB : sort) (A B t : qterm)
| qLetIn (na : aname) (ρ : mult) (sB : sort) (b B t T : qterm)
| qApp (na : aname) (ρ : mult) (sA sB : sort) (A B u v : qterm)
| qConst (k : kername) (ui : Instance.t)
| qInd (ind : inductive) (ui : Instance.t) (args : list qterm)
| qConstruct (ind : inductive) (k : nat) (ui : Instance.t) (args : list qterm)
| qCase (ci : case_info) (p : predicate term) (c : qterm) (brs : list (qbranch qterm))
| qProj (p : projection) (ui : Instance.t) (pars : list term) (fm : mult) (s : sort) (c : qterm)
| qFix (mfix : list (qdef qterm)) (idx : nat).

(** Strong induction principle over nested [qterm]. *)
Section QTermRect.
  Variable P : qterm -> Type.
  Hypothesis HRel : forall n, P (qRel n).
  Hypothesis HSort : forall s, P (qSort s).
  Hypothesis HUp : forall s s' A, P A -> P (qUp s s' A).
  Hypothesis HProd : forall na ρ sA sB A B, P A -> P B -> P (qProd na ρ sA sB A B).
  Hypothesis HLambda : forall na ρ sA sB A B t, P A -> P B -> P t -> P (qLambda na ρ sA sB A B t).
  Hypothesis HLetIn : forall na ρ sB b B t T, P b -> P B -> P t -> P T -> P (qLetIn na ρ sB b B t T).
  Hypothesis HApp : forall na ρ sA sB A B u v, P A -> P B -> P u -> P v -> P (qApp na ρ sA sB A B u v).
  Hypothesis HConst : forall k ui, P (qConst k ui).
  Hypothesis HInd : forall ind ui args, All P args -> P (qInd ind ui args).
  Hypothesis HConstruct : forall ind k ui args, All P args -> P (qConstruct ind k ui args).
  Hypothesis HCase : forall ci p c brs,
    P c -> All (fun br => P br.(qb_body)) brs -> P (qCase ci p c brs).
  Hypothesis HProj : forall p ui pars fm s c, P c -> P (qProj p ui pars fm s c).
  Hypothesis HFix : forall mfix idx,
    All (fun d => P d.(qdef_type) * P d.(qdef_body))%type mfix -> P (qFix mfix idx).

  Fixpoint qterm_rect_all (t : qterm) : P t :=
    match t with
    | qRel n => HRel n
    | qSort s => HSort s
    | qUp s s' A => HUp s s' A (qterm_rect_all A)
    | qProd na ρ sA sB A B => HProd na ρ sA sB A B (qterm_rect_all A) (qterm_rect_all B)
    | qLambda na ρ sA sB A B t =>
        HLambda na ρ sA sB A B t (qterm_rect_all A) (qterm_rect_all B) (qterm_rect_all t)
    | qLetIn na ρ sB b B t T =>
        HLetIn na ρ sB b B t T (qterm_rect_all b) (qterm_rect_all B) (qterm_rect_all t) (qterm_rect_all T)
    | qApp na ρ sA sB A B u v =>
        HApp na ρ sA sB A B u v (qterm_rect_all A) (qterm_rect_all B) (qterm_rect_all u) (qterm_rect_all v)
    | qConst k ui => HConst k ui
    | qInd ind ui args =>
        HInd ind ui args
          ((fix go l : All P l := match l with
                        | [] => All_nil
                        | x :: xs => All_cons (qterm_rect_all x) (go xs)
                        end) args)
    | qConstruct ind k ui args =>
        HConstruct ind k ui args
          ((fix go l : All P l := match l with
                        | [] => All_nil
                        | x :: xs => All_cons (qterm_rect_all x) (go xs)
                        end) args)
    | qCase ci p c brs =>
        HCase ci p c brs (qterm_rect_all c)
          ((fix go l : All (fun br => P br.(qb_body)) l := match l with
                        | [] => All_nil
                        | br :: bs => All_cons (qterm_rect_all br.(qb_body)) (go bs)
                        end) brs)
    | qProj p ui pars fm s c => HProj p ui pars fm s c (qterm_rect_all c)
    | qFix mfix idx =>
        HFix mfix idx
          ((fix go l : All (fun d => P d.(qdef_type) * P d.(qdef_body))%type l := match l with
                        | [] => All_nil
                        | d :: ds => All_cons (qterm_rect_all d.(qdef_type), qterm_rect_all d.(qdef_body)) (go ds)
                        end) mfix)
    end.
End QTermRect.

(** ** Forgetful translation [forget : qterm -> PCUICAst.term] *)

Definition forget_branch (f : qterm -> term) (br : qbranch qterm) : branch term :=
  {| bcontext := br.(qb_ctx); bbody := f br.(qb_body) |}.

Definition forget_def (f : qterm -> term) (d : qdef qterm) : def sort term :=
  {| dname := d.(qdef_name);
     dtype := f d.(qdef_type);
     dbody := f d.(qdef_body);
     rarg := d.(qdef_rarg);
     dsort := d.(qdef_sort) |}.

Fixpoint forget (t : qterm) : term :=
  match t with
  | qRel n => tRel n
  | qSort s => tSort s
  | qUp s s' A => tUp s s' (forget A)
  | qProd na _ sA sB A B => tProd na sA sB (forget A) (forget B)
  | qLambda na _ sA sB A B t => tLambda na sA sB (forget A) (forget B) (forget t)
  | qLetIn na _ sB b B t T => tLetIn na sB (forget b) (forget B) (forget t) (forget T)
  | qApp na _ sA sB A B u v => tApp na sA sB (forget A) (forget B) (forget u) (forget v)
  | qConst k ui => tConst k ui
  | qInd ind ui args => tInd ind ui (List.map forget args)
  | qConstruct ind k ui args => tConstruct ind k ui (List.map forget args)
  | qCase ci p c brs => tCase ci p (forget c) (List.map (forget_branch forget) brs)
  | qProj p ui pars _ s c => tProj p ui pars s (forget c)
  | qFix mfix idx => tFix (List.map (forget_def forget) mfix) idx
  end.

(** ** QTT Local Contexts & Global Multiplicity Environments *)

Record qcontext_decl := mk_qdecl {
  qd_name : aname;
  qd_mult : mult;
  qd_sort : sort;
  qd_body : option qterm;
  qd_type : qterm;
}.

Definition qvass (na : aname) (ρ : mult) (s : sort) (A : qterm) : qcontext_decl :=
  {| qd_name := na; qd_mult := ρ; qd_sort := s; qd_body := None; qd_type := A |}.

Definition qvdef (na : aname) (ρ : mult) (s : sort) (b A : qterm) : qcontext_decl :=
  {| qd_name := na; qd_mult := ρ; qd_sort := s; qd_body := Some b; qd_type := A |}.

Definition qcontext := list qcontext_decl.

Definition forget_decl (d : qcontext_decl) : context_decl :=
  {| decl_name := d.(qd_name);
     decl_body := option_map forget d.(qd_body);
     decl_type := forget d.(qd_type);
     decl_sort := d.(qd_sort) |}.

Definition forget_ctx (Γ : qcontext) : context :=
  List.map forget_decl Γ.

Lemma forget_ctx_nil : forget_ctx [] = [].
Proof. reflexivity. Qed.

Lemma forget_ctx_cons d Γ :
  forget_ctx (d :: Γ) = forget_decl d :: forget_ctx Γ.
Proof. reflexivity. Qed.

Lemma forget_ctx_app Γ Δ :
  forget_ctx (Γ ++ Δ) = forget_ctx Γ ++ forget_ctx Δ.
Proof. apply map_app. Qed.

Lemma forget_ctx_length Γ : #|forget_ctx Γ| = #|Γ|.
Proof. unfold forget_ctx. now rewrite length_map. Qed.

Lemma nth_error_forget_ctx Γ n :
  nth_error (forget_ctx Γ) n = option_map forget_decl (nth_error Γ n).
Proof. unfold forget_ctx. apply nth_error_map. Qed.

(** Global multiplicity metadata paired with Rocq4All's [global_env_ext]. *)
Record qenv := mk_qenv {
  qenv_const_mult : kername -> mult;
  qenv_const_sort : kername -> sort;
  qenv_const_type : kername -> option qterm;
  qenv_const_body : kername -> option qterm;
  qenv_ctor_mults : inductive -> nat -> list mult;
  qenv_proj_mult : projection -> mult;
}.

(** ** Lifting, Substitution, and Universe Instantiation on [qterm] *)

Definition qlift_branch (f : nat -> qterm -> qterm) (k : nat) (br : qbranch qterm) : qbranch qterm :=
  {| qb_mults := br.(qb_mults);
     qb_ctx := br.(qb_ctx);
     qb_body := f (#|br.(qb_ctx)| + k) br.(qb_body) |}.

Definition qlift_def (f : nat -> qterm -> qterm) (k k' : nat) (d : qdef qterm) : qdef qterm :=
  {| qdef_name := d.(qdef_name);
     qdef_type := f k d.(qdef_type);
     qdef_body := f k' d.(qdef_body);
     qdef_rarg := d.(qdef_rarg);
     qdef_sort := d.(qdef_sort) |}.

Fixpoint qlift (n k : nat) (t : qterm) : qterm :=
  match t with
  | qRel i => qRel (if Nat.leb k i then n + i else i)
  | qSort s => qSort s
  | qUp s s' A => qUp s s' (qlift n k A)
  | qProd na ρ sA sB A B => qProd na ρ sA sB (qlift n k A) (qlift n (S k) B)
  | qLambda na ρ sA sB A B t =>
      qLambda na ρ sA sB (qlift n k A) (qlift n (S k) B) (qlift n (S k) t)
  | qLetIn na ρ sB b B t T =>
      qLetIn na ρ sB (qlift n k b) (qlift n k B) (qlift n (S k) t) (qlift n (S k) T)
  | qApp na ρ sA sB A B u v =>
      qApp na ρ sA sB (qlift n k A) (qlift n (S k) B) (qlift n k u) (qlift n k v)
  | qConst c ui => qConst c ui
  | qInd ind ui args => qInd ind ui (List.map (qlift n k) args)
  | qConstruct ind c ui args => qConstruct ind c ui (List.map (qlift n k) args)
  | qCase ci p c brs =>
      let p' := map_predicate_k id (lift n) k p in
      qCase ci p' (qlift n k c) (List.map (qlift_branch (qlift n) k) brs)
  | qProj p ui pars fm s c =>
      qProj p ui (List.map (lift n k) pars) fm s (qlift n k c)
  | qFix mfix idx =>
      let k' := #|mfix| + k in
      qFix (List.map (qlift_def (qlift n) k k') mfix) idx
  end.

Definition qlift0 (n : nat) (t : qterm) : qterm := qlift n 0 t.

Fixpoint qsubst (s : list qterm) (k : nat) (u : qterm) : qterm :=
  match u with
  | qRel n =>
      if Nat.leb k n then
        match nth_error s (n - k) with
        | Some b => qlift0 k b
        | None => qRel (n - #|s|)
        end
      else qRel n
  | qSort s0 => qSort s0
  | qUp s0 s1 A => qUp s0 s1 (qsubst s k A)
  | qProd na ρ sA sB A B => qProd na ρ sA sB (qsubst s k A) (qsubst s (S k) B)
  | qLambda na ρ sA sB A B t =>
      qLambda na ρ sA sB (qsubst s k A) (qsubst s (S k) B) (qsubst s (S k) t)
  | qLetIn na ρ sB b B t T =>
      qLetIn na ρ sB (qsubst s k b) (qsubst s k B) (qsubst s (S k) t) (qsubst s (S k) T)
  | qApp na ρ sA sB A B f v =>
      qApp na ρ sA sB (qsubst s k A) (qsubst s (S k) B) (qsubst s k f) (qsubst s k v)
  | qConst c ui => qConst c ui
  | qInd ind ui args => qInd ind ui (List.map (qsubst s k) args)
  | qConstruct ind c ui args => qConstruct ind c ui (List.map (qsubst s k) args)
  | qCase ci p c brs =>
      let sf := List.map forget s in
      let p' := map_predicate_k id (subst sf) k p in
      qCase ci p' (qsubst s k c) (List.map (qlift_branch (qsubst s) k) brs)
  | qProj p ui pars fm s0 c =>
      let sf := List.map forget s in
      qProj p ui (List.map (subst sf k) pars) fm s0 (qsubst s k c)
  | qFix mfix idx =>
      let k' := #|mfix| + k in
      qFix (List.map (qlift_def (qsubst s) k k') mfix) idx
  end.

Definition qsubst0 (s : list qterm) (t : qterm) : qterm := qsubst s 0 t.
Definition qsubst1 (u : qterm) (k : nat) (t : qterm) : qterm := qsubst [u] k t.

Fixpoint qsubst_instance (u : Instance.t) (t : qterm) : qterm :=
  match t with
  | qRel n => qRel n
  | qSort s => qSort (subst_instance_sort u s)
  | qUp s s' A =>
      qUp (subst_instance_sort u s) (subst_instance_sort u s') (qsubst_instance u A)
  | qProd na ρ sA sB A B =>
      qProd na ρ (subst_instance_sort u sA) (subst_instance_sort u sB)
        (qsubst_instance u A) (qsubst_instance u B)
  | qLambda na ρ sA sB A B t =>
      qLambda na ρ (subst_instance_sort u sA) (subst_instance_sort u sB)
        (qsubst_instance u A) (qsubst_instance u B) (qsubst_instance u t)
  | qLetIn na ρ sB b B t T =>
      qLetIn na ρ (subst_instance_sort u sB)
        (qsubst_instance u b) (qsubst_instance u B)
        (qsubst_instance u t) (qsubst_instance u T)
  | qApp na ρ sA sB A B f v =>
      qApp na ρ (subst_instance_sort u sA) (subst_instance_sort u sB)
        (qsubst_instance u A) (qsubst_instance u B)
        (qsubst_instance u f) (qsubst_instance u v)
  | qConst c ui => qConst c (subst_instance_instance u ui)
  | qInd ind ui args =>
      qInd ind (subst_instance_instance u ui) (List.map (qsubst_instance u) args)
  | qConstruct ind c ui args =>
      qConstruct ind c (subst_instance_instance u ui) (List.map (qsubst_instance u) args)
  | qCase ci p c brs =>
      let p' := map_predicate (subst_instance_instance u) (subst_instance_sort u)
                  (subst_instance_constr u) (subst_instance_constr u)
                  id p in
      qCase ci p' (qsubst_instance u c)
        (List.map (fun br =>
          {| qb_mults := br.(qb_mults);
             qb_ctx := br.(qb_ctx);
             qb_body := qsubst_instance u br.(qb_body) |}) brs)
  | qProj p ui pars fm s c =>
      qProj p (subst_instance_instance u ui) (List.map (subst_instance_constr u) pars)
        fm (subst_instance_sort u s) (qsubst_instance u c)
  | qFix mfix idx =>
      qFix (List.map (fun d =>
        {| qdef_name := d.(qdef_name);
           qdef_type := qsubst_instance u d.(qdef_type);
           qdef_body := qsubst_instance u d.(qdef_body);
           qdef_rarg := d.(qdef_rarg);
           qdef_sort := subst_instance_sort u d.(qdef_sort) |}) mfix) idx
  end.

(** ** Exact Commutation of [forget] with Lifting, Substitution, and Universe Instantiation *)

Lemma forget_qlift (t : qterm) :
  forall n k, forget (qlift n k t) = lift n k (forget t).
Proof.
  induction t using qterm_rect_all; intros n0 k0; cbn;
    try reflexivity;
    try (f_equal; auto; fail).
  - (* qInd *)
    f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qConstruct *)
    f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qCase *)
    f_equal; [apply IHt |].
    rewrite !map_map. induction X; cbn; [reflexivity |].
    f_equal; [| apply IHX].
    unfold forget_branch, qlift_branch, map_branch_k; cbn. f_equal. apply p0.
  - (* qFix *)
    f_equal. rewrite !map_map, length_map.
    generalize (#|mfix| + k0) as kk. intros kk.
    induction X; cbn; [reflexivity |].
    f_equal; [| apply IHX].
    unfold forget_def, qlift_def, map_def; cbn.
    destruct p as [Hty Hbd]. f_equal; [apply Hty | apply Hbd].
Qed.

Lemma forget_qlift0 n t : forget (qlift0 n t) = lift0 n (forget t).
Proof. apply forget_qlift. Qed.

Lemma forget_qsubst (t : qterm) :
  forall s k, forget (qsubst s k t) = subst (List.map forget s) k (forget t).
Proof.
  induction t using qterm_rect_all; intros s0 k0; cbn;
    try reflexivity;
    try (f_equal; auto; fail).
  - (* qRel *)
    destruct (Nat.leb k0 n); [| reflexivity].
    rewrite nth_error_map, length_map.
    destruct (nth_error s0 (n - k0)); cbn; [apply forget_qlift | reflexivity].
  - (* qInd *)
    f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qConstruct *)
    f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qCase *)
    f_equal; [apply IHt |].
    rewrite !map_map. induction X; cbn; [reflexivity |].
    f_equal; [| apply IHX].
    unfold forget_branch, qlift_branch, map_branch_k; cbn. f_equal. apply p0.
  - (* qFix *)
    f_equal. rewrite !map_map, length_map.
    generalize (#|mfix| + k0) as kk. intros kk.
    induction X; cbn; [reflexivity |].
    f_equal; [| apply IHX].
    unfold forget_def, qlift_def, map_def; cbn.
    destruct p as [Hty Hbd]. f_equal; [apply Hty | apply Hbd].
Qed.

Lemma forget_qsubst0 s t :
  forget (qsubst0 s t) = subst0 (List.map forget s) (forget t).
Proof. apply forget_qsubst. Qed.

Lemma forget_qsubst1 u k t :
  forget (qsubst1 u k t) = subst [forget u] k (forget t).
Proof. apply forget_qsubst. Qed.

Lemma forget_qsubst_instance (t : qterm) :
  forall u, forget (qsubst_instance u t) = subst_instance_constr u (forget t).
Proof.
  induction t using qterm_rect_all; intros u0; cbn;
    try reflexivity;
    try (f_equal; auto; fail).
  - (* qInd *)
    f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qConstruct *)
    f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qCase *)
    f_equal; [apply IHt |].
    rewrite !map_map. induction X; cbn; [reflexivity |].
    f_equal; [| apply IHX].
    unfold forget_branch, map_branch; cbn. f_equal. apply p0.
  - (* qFix *)
    f_equal. rewrite !map_map.
    induction X; cbn; [reflexivity |].
    f_equal; [| apply IHX].
    unfold forget_def, map_def_su; cbn.
    destruct p as [Hty Hbd]. f_equal; [apply Hty | apply Hbd].
Qed.

(** ** Spines, Unfolding, Iota Reduction, and Context Operations *)

Record qapp_annot := mk_qapp_annot {
  qaa_name : aname;
  qaa_mult : mult;
  qaa_sdom : sort;
  qaa_scod : sort;
  qaa_dom : qterm;
  qaa_cod : qterm;
  qaa_arg : qterm;
}.

Definition forget_app_annot (a : qapp_annot) : app_annot_ term :=
  {| aa_name := a.(qaa_name);
     aa_sdom := a.(qaa_sdom);
     aa_scod := a.(qaa_scod);
     aa_dom := forget a.(qaa_dom);
     aa_cod := forget a.(qaa_cod);
     aa_arg := forget a.(qaa_arg) |}.

Fixpoint qmkApps (t : qterm) (l : list qapp_annot) : qterm :=
  match l with
  | [] => t
  | a :: l' =>
      qmkApps (qApp a.(qaa_name) a.(qaa_mult) a.(qaa_sdom) a.(qaa_scod)
                    a.(qaa_dom) a.(qaa_cod) t a.(qaa_arg)) l'
  end.

Lemma forget_qmkApps t l :
  forget (qmkApps t l) = mkApps (forget t) (List.map forget_app_annot l).
Proof.
  revert t. induction l as [| a l' IH]; intros t; cbn; [reflexivity |].
  rewrite IH. reflexivity.
Qed.

Definition qfix_subst (l : list (qdef qterm)) : list qterm :=
  let fix aux n :=
    match n with
    | 0 => []
    | S n => qFix l n :: aux n
    end
  in aux #|l|.

Lemma qfix_subst_length l : #|qfix_subst l| = #|l|.
Proof.
  unfold qfix_subst. generalize #|l| as n. induction n; cbn; auto.
Qed.

Lemma forget_qfix_subst l :
  List.map forget (qfix_subst l) = fix_subst (List.map (forget_def forget) l).
Proof.
  unfold qfix_subst, fix_subst.
  rewrite length_map.
  generalize #|l| as n. induction n; cbn; [reflexivity | f_equal; exact IHn].
Qed.

Definition qunfold_fix (mfix : list (qdef qterm)) (idx : nat) : option (nat * qterm) :=
  match nth_error mfix idx with
  | Some d => Some (d.(qdef_rarg), qsubst0 (qfix_subst mfix) d.(qdef_body))
  | None => None
  end.

Lemma forget_qunfold_fix mfix idx narg fn :
  qunfold_fix mfix idx = Some (narg, fn) ->
  unfold_fix (List.map (forget_def forget) mfix) idx = Some (narg, forget fn).
Proof.
  unfold qunfold_fix, unfold_fix.
  rewrite nth_error_map.
  destruct (nth_error mfix idx) as [d|]; [| discriminate].
  cbn. intros Heq. injection Heq as <- <-.
  f_equal. f_equal.
  rewrite forget_qsubst0, forget_qfix_subst. reflexivity.
Qed.

Definition is_qconstructor (n : nat) (args : list qterm) : bool :=
  match nth_error args n with
  | Some (qConstruct _ _ _ _) => true
  | _ => false
  end.

Lemma forget_is_qconstructor n args :
  is_qconstructor n args = true ->
  is_constructor n (List.map forget args) = true.
Proof.
  unfold is_qconstructor, is_constructor.
  rewrite nth_error_map.
  destruct (nth_error args n) as [a|]; [| discriminate].
  destruct a; cbn; intro H; try discriminate.
  reflexivity.
Qed.

Definition qiota_red (npar : nat) (args : list qterm) (br : qbranch qterm) : qterm :=
  qsubst0 (List.rev (skipn npar args)) br.(qb_body).

Definition context_no_lets (Δ : context) : bool :=
  forallb (fun d => match d.(decl_body) with None => true | Some _ => false end) Δ.

Lemma context_no_lets_assumption_context Δ :
  context_no_lets Δ = true -> assumption_context Δ.
Proof.
  induction Δ as [| [na [b|] ty s] Δ' IH]; cbn; intro H; try discriminate.
  - constructor.
  - constructor. exact (IH H).
Qed.

Lemma expand_lets_k_no_lets Δ k t :
  context_no_lets Δ = true ->
  expand_lets_k Δ k t = t.
Proof.
  intros Hnl.
  apply expand_lets_k_assumption_context.
  apply context_no_lets_assumption_context. exact Hnl.
Qed.

Lemma assumption_context_subst_context s k Δ :
  assumption_context Δ -> assumption_context (subst_context s k Δ).
Proof.
  induction 1.
  - unfold subst_context, fold_context_k; constructor.
  - rewrite subst_context_snoc; constructor; exact IHassumption_context.
Qed.

Lemma assumption_context_subst_instance u Δ :
  assumption_context Δ -> assumption_context (subst_instance u Δ).
Proof.
  induction 1; cbn; constructor; exact IHassumption_context.
Qed.

Lemma forget_qiota_red npar p args br :
  context_no_lets br.(qb_ctx) = true ->
  forget (qiota_red npar args br) =
  iota_red npar p (List.map forget args) (forget_branch forget br).
Proof.
  intros Hnl.
  unfold qiota_red, iota_red, expand_lets.
  rewrite forget_qsubst0, List.map_rev, skipn_map.
  rewrite expand_lets_k_assumption_context; [reflexivity |].
  unfold inst_case_branch_context, inst_case_context; cbn.
  apply assumption_context_subst_context, assumption_context_subst_instance,
        context_no_lets_assumption_context.
  exact Hnl.
Qed.

(** Context lifting, substitution, and universe instantiation on [qcontext]. *)

Definition qlift_decl (n k : nat) (d : qcontext_decl) : qcontext_decl :=
  {| qd_name := d.(qd_name);
     qd_mult := d.(qd_mult);
     qd_sort := d.(qd_sort);
     qd_body := option_map (qlift n k) d.(qd_body);
     qd_type := qlift n k d.(qd_type) |}.

Fixpoint qlift_ctx (n k : nat) (Γ : qcontext) : qcontext :=
  match Γ with
  | [] => []
  | d :: Γ' => qlift_decl n (#|Γ'| + k) d :: qlift_ctx n k Γ'
  end.

Lemma qlift_ctx_length n k Γ : #|qlift_ctx n k Γ| = #|Γ|.
Proof. induction Γ; cbn; auto. Qed.

Lemma forget_qlift_ctx n k Γ :
  forget_ctx (qlift_ctx n k Γ) = lift_context n k (forget_ctx Γ).
Proof.
  induction Γ as [| d Γ' IH].
  - unfold lift_context, fold_context_k; reflexivity.
  - cbn [qlift_ctx forget_ctx List.map].
    change (forget_decl d :: List.map forget_decl Γ') with (forget_ctx Γ' ,, forget_decl d).
    rewrite lift_context_snoc, <- IH.
    unfold snoc. f_equal.
    unfold forget_decl, qlift_decl, lift_decl, map_decl; cbn.
    rewrite forget_ctx_length.
    f_equal.
    + destruct d.(qd_body); cbn; [f_equal; apply forget_qlift | reflexivity].
    + apply forget_qlift.
Qed.

Definition qsubst_decl (s : list qterm) (k : nat) (d : qcontext_decl) : qcontext_decl :=
  {| qd_name := d.(qd_name);
     qd_mult := d.(qd_mult);
     qd_sort := d.(qd_sort);
     qd_body := option_map (qsubst s k) d.(qd_body);
     qd_type := qsubst s k d.(qd_type) |}.

Fixpoint qsubst_ctx (s : list qterm) (k : nat) (Γ : qcontext) : qcontext :=
  match Γ with
  | [] => []
  | d :: Γ' => qsubst_decl s (#|Γ'| + k) d :: qsubst_ctx s k Γ'
  end.

Lemma qsubst_ctx_length s k Γ : #|qsubst_ctx s k Γ| = #|Γ|.
Proof. induction Γ; cbn; auto. Qed.

Lemma forget_qsubst_ctx s k Γ :
  forget_ctx (qsubst_ctx s k Γ) = subst_context (List.map forget s) k (forget_ctx Γ).
Proof.
  induction Γ as [| d Γ' IH].
  - unfold subst_context, fold_context_k; reflexivity.
  - cbn [qsubst_ctx forget_ctx List.map].
    rewrite subst_context_snoc.
    unfold snoc. f_equal; [| exact IH].
    unfold forget_decl, qsubst_decl, subst_decl, map_decl; cbn.
    rewrite forget_ctx_length.
    f_equal.
    + destruct d.(qd_body); cbn; [f_equal; apply forget_qsubst | reflexivity].
    + apply forget_qsubst.
Qed.

Definition qsubst_instance_decl (u : Instance.t) (d : qcontext_decl) : qcontext_decl :=
  {| qd_name := d.(qd_name);
     qd_mult := d.(qd_mult);
     qd_sort := subst_instance_sort u d.(qd_sort);
     qd_body := option_map (qsubst_instance u) d.(qd_body);
     qd_type := qsubst_instance u d.(qd_type) |}.

Definition qsubst_instance_ctx (u : Instance.t) (Γ : qcontext) : qcontext :=
  List.map (qsubst_instance_decl u) Γ.

Lemma qsubst_instance_ctx_length u Γ : #|qsubst_instance_ctx u Γ| = #|Γ|.
Proof. unfold qsubst_instance_ctx. apply length_map. Qed.

Lemma forget_qsubst_instance_ctx u Γ :
  forget_ctx (qsubst_instance_ctx u Γ) = subst_instance u (forget_ctx Γ).
Proof.
  induction Γ as [| d Γ' IH]; cbn; [reflexivity |].
  f_equal; [| exact IH].
  unfold forget_decl, qsubst_instance_decl, map_decl_su; cbn.
  f_equal.
  - destruct d.(qd_body); cbn; [f_equal; apply forget_qsubst_instance | reflexivity].
  - apply forget_qsubst_instance.
Qed.
