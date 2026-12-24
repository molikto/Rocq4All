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
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICUnivSubst.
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
