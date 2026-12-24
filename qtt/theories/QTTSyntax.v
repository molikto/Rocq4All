(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Annotated Term Syntax & Forgetful Translation to PCUIC

    Defines [qterm], the Phase 1.5 multiplicity-annotated syntax extending
    Rocq4All's fully sort-annotated [PCUICAst.term] with [{0, ω}] annotations
    matching [mytt/src/core.rs] and [mytt/docs/PHASE_1_5_QTT_ERASURE.md]
    with ZERO erased-[PCUICAst.term] sub-nodes:
    - [qProd], [qLambda], [qApp], [qLetIn] carry domain/binding multiplicity [ρ : mult].
    - [qCase] carries a full [qpredicate qterm] ([qpparams], [qpindices], [qpcontext],
      [qpreturn] are all [qterm] / [qdecl qterm]) and [qbranch qterm] ([qb_ctx : list (qdecl qterm)],
      [qb_body : qterm]).
    - [qProj] carries [pars : list qterm] and field multiplicity [fm : mult].
    - [qenv] pairs with Rocq4All's [global_env_ext] to supply [qterm]-typed
      declarations for constants, inductive parameters/indices, constructor
      telescopes/indices, and record projections.

    The forgetful translation [forget : qterm -> PCUICAst.term] strips ONLY the
    [{0, ω}] annotations and commutes on the nose with lifting, substitution,
    universe instantiation, telescopes, motives, branch types, and [qiota_red]. *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICSigmaCalculus PCUICCumulativitySpec.
From MetaRocq.QTT Require Export QTTMult.

Set Default Goal Selector "!".

(** ** Parameterized QTT Declarations, Predicates, Branches, and Fixpoint Defs *)

Record qdecl {T : Type} := mk_qdecl {
  qd_name : aname;
  qd_mult : mult;
  qd_sort : sort;
  qd_body : option T;
  qd_type : T;
}.
Arguments qdecl : clear implicits.
Arguments mk_qdecl {_}.

Record qpredicate {T : Type} := mk_qpredicate {
  qpparams : list T;
  qpindices : list T;
  qpsort : sort;
  qpuinst : Instance.t;
  qpcontext : list (qdecl T);
  qpreturn : T;
}.
Arguments qpredicate : clear implicits.
Arguments mk_qpredicate {_}.

Record qbranch {T : Type} := mk_qbranch {
  qb_ctx : list (qdecl T);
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

#[warning="-register-all"] Inductive qterm : Type :=
| qRel (n : nat)
| qSort (s : sort)
| qUp (s s' : sort) (A : qterm)
| qProd (na : aname) (ρ : mult) (sA sB : sort) (A B : qterm)
| qLambda (na : aname) (ρ : mult) (sA sB : sort) (A B t : qterm)
| qLetIn (na : aname) (ρ : mult) (sB sT : sort) (b B t T : qterm)
| qApp (na : aname) (ρ : mult) (sA sB : sort) (A B u v : qterm)
| qConst (k : kername) (ui : Instance.t)
| qInd (ind : inductive) (ui : Instance.t) (args : list qterm)
| qConstruct (ind : inductive) (k : nat) (ui : Instance.t) (args : list qterm)
| qCase (ci : case_info) (p : qpredicate qterm) (c : qterm) (brs : list (qbranch qterm))
| qProj (p : projection) (ui : Instance.t) (pars : list qterm) (fm : mult) (s : sort) (c : qterm)
| qFix (mfix : list (qdef qterm)) (idx : nat).

Abbreviation qcontext_decl := (qdecl qterm).
Definition qcontext := list qcontext_decl.

Definition qvass (na : aname) (ρ : mult) (s : sort) (A : qterm) : qcontext_decl :=
  {| qd_name := na; qd_mult := ρ; qd_sort := s; qd_body := None; qd_type := A |}.

Definition qvdef (na : aname) (ρ : mult) (s : sort) (b A : qterm) : qcontext_decl :=
  {| qd_name := na; qd_mult := ρ; qd_sort := s; qd_body := Some b; qd_type := A |}.

Definition on_qdecl {T} (P : T -> Type) (d : qdecl T) : Type :=
  (match d.(qd_body) with Some b => P b | None => unit end * P d.(qd_type))%type.

(** Strong induction principle over nested [qterm]. *)
Section QTermRect.
  Variable P : qterm -> Type.
  Hypothesis HRel : forall n, P (qRel n).
  Hypothesis HSort : forall s, P (qSort s).
  Hypothesis HUp : forall s s' A, P A -> P (qUp s s' A).
  Hypothesis HProd : forall na ρ sA sB A B, P A -> P B -> P (qProd na ρ sA sB A B).
  Hypothesis HLambda : forall na ρ sA sB A B t, P A -> P B -> P t -> P (qLambda na ρ sA sB A B t).
  Hypothesis HLetIn : forall na ρ sB sT b B t T, P b -> P B -> P t -> P T -> P (qLetIn na ρ sB sT b B t T).
  Hypothesis HApp : forall na ρ sA sB A B u v, P A -> P B -> P u -> P v -> P (qApp na ρ sA sB A B u v).
  Hypothesis HConst : forall k ui, P (qConst k ui).
  Hypothesis HInd : forall ind ui args, All P args -> P (qInd ind ui args).
  Hypothesis HConstruct : forall ind k ui args, All P args -> P (qConstruct ind k ui args).
  Hypothesis HCase : forall ci p c brs,
    All P p.(qpparams) ->
    All P p.(qpindices) ->
    All (on_qdecl P) p.(qpcontext) ->
    P p.(qpreturn) ->
    P c ->
    All (fun br => All (on_qdecl P) br.(qb_ctx) * P br.(qb_body))%type brs ->
    P (qCase ci p c brs).
  Hypothesis HProj : forall p ui pars fm s c, All P pars -> P c -> P (qProj p ui pars fm s c).
  Hypothesis HFix : forall mfix idx,
    All (fun d => P d.(qdef_type) * P d.(qdef_body))%type mfix -> P (qFix mfix idx).

  Fixpoint qterm_rect_all (t : qterm) : P t :=
    let fix go_list (l : list qterm) : All P l :=
      match l with
      | [] => All_nil
      | x :: xs => All_cons (qterm_rect_all x) (go_list xs)
      end in
    let go_decl (d : qdecl qterm) : on_qdecl P d :=
      (match d.(qd_body) as ob return (match ob with Some b => P b | None => unit end) with
       | Some b => qterm_rect_all b
       | None => tt
       end, qterm_rect_all d.(qd_type)) in
    let fix go_ctx (Δ : list (qdecl qterm)) : All (on_qdecl P) Δ :=
      match Δ with
      | [] => All_nil
      | d :: ds => All_cons (go_decl d) (go_ctx ds)
      end in
    match t with
    | qRel n => HRel n
    | qSort s => HSort s
    | qUp s s' A => HUp s s' A (qterm_rect_all A)
    | qProd na ρ sA sB A B => HProd na ρ sA sB A B (qterm_rect_all A) (qterm_rect_all B)
    | qLambda na ρ sA sB A B t =>
        HLambda na ρ sA sB A B t (qterm_rect_all A) (qterm_rect_all B) (qterm_rect_all t)
    | qLetIn na ρ sB sT b B t T =>
        HLetIn na ρ sB sT b B t T (qterm_rect_all b) (qterm_rect_all B) (qterm_rect_all t) (qterm_rect_all T)
    | qApp na ρ sA sB A B u v =>
        HApp na ρ sA sB A B u v (qterm_rect_all A) (qterm_rect_all B) (qterm_rect_all u) (qterm_rect_all v)
    | qConst k ui => HConst k ui
    | qInd ind ui args => HInd ind ui args (go_list args)
    | qConstruct ind k ui args => HConstruct ind k ui args (go_list args)
    | qCase ci p c brs =>
        HCase ci p c brs
          (go_list p.(qpparams))
          (go_list p.(qpindices))
          (go_ctx p.(qpcontext))
          (qterm_rect_all p.(qpreturn))
          (qterm_rect_all c)
          ((fix go_brs (l : list (qbranch qterm))
              : All (fun br => All (on_qdecl P) br.(qb_ctx) * P br.(qb_body))%type l :=
              match l with
              | [] => All_nil
              | br :: bs => All_cons (go_ctx br.(qb_ctx), qterm_rect_all br.(qb_body)) (go_brs bs)
              end) brs)
    | qProj p ui pars fm s c => HProj p ui pars fm s c (go_list pars) (qterm_rect_all c)
    | qFix mfix idx =>
        HFix mfix idx
          ((fix go_defs (l : list (qdef qterm))
              : All (fun d => P d.(qdef_type) * P d.(qdef_body))%type l :=
              match l with
              | [] => All_nil
              | d :: ds => All_cons (qterm_rect_all d.(qdef_type), qterm_rect_all d.(qdef_body)) (go_defs ds)
              end) mfix)
    end.
End QTermRect.

(** ** Forgetful translation [forget : qterm -> PCUICAst.term] *)

Definition forget_decl_gen {T} (f : T -> term) (d : qdecl T) : context_decl :=
  {| decl_name := d.(qd_name);
     decl_body := option_map f d.(qd_body);
     decl_type := f d.(qd_type);
     decl_sort := d.(qd_sort) |}.

Definition forget_predicate_gen {T} (f : T -> term) (p : qpredicate T) : predicate term :=
  {| pparams := List.map f p.(qpparams);
     pindices := List.map f p.(qpindices);
     psort := p.(qpsort);
     puinst := p.(qpuinst);
     pcontext := List.map (forget_decl_gen f) p.(qpcontext);
     preturn := f p.(qpreturn) |}.

Definition forget_branch (f : qterm -> term) (br : qbranch qterm) : branch term :=
  {| bcontext := List.map (forget_decl_gen f) br.(qb_ctx);
     bbody := f br.(qb_body) |}.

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
  | qLetIn na _ sB _ b B t T => tLetIn na sB (forget b) (forget B) (forget t) (forget T)
  | qApp na _ sA sB A B u v => tApp na sA sB (forget A) (forget B) (forget u) (forget v)
  | qConst k ui => tConst k ui
  | qInd ind ui args => tInd ind ui (List.map forget args)
  | qConstruct ind k ui args => tConstruct ind k ui (List.map forget args)
  | qCase ci p c brs =>
      tCase ci
        {| pparams := List.map forget p.(qpparams);
           pindices := List.map forget p.(qpindices);
           psort := p.(qpsort);
           puinst := p.(qpuinst);
           pcontext := List.map (fun d =>
             {| decl_name := d.(qd_name);
                decl_body := match d.(qd_body) with Some b => Some (forget b) | None => None end;
                decl_type := forget d.(qd_type);
                decl_sort := d.(qd_sort) |}) p.(qpcontext);
           preturn := forget p.(qpreturn) |}
        (forget c)
        (List.map (fun br =>
          {| bcontext := List.map (fun d =>
               {| decl_name := d.(qd_name);
                  decl_body := match d.(qd_body) with Some b => Some (forget b) | None => None end;
                  decl_type := forget d.(qd_type);
                  decl_sort := d.(qd_sort) |}) br.(qb_ctx);
             bbody := forget br.(qb_body) |}) brs)
  | qProj p ui pars _ s c => tProj p ui (List.map forget pars) s (forget c)
  | qFix mfix idx => tFix (List.map (forget_def forget) mfix) idx
  end.

Definition forget_decl (d : qcontext_decl) : context_decl :=
  forget_decl_gen forget d.

Definition forget_ctx (Γ : qcontext) : context :=
  List.map forget_decl Γ.

Definition forget_predicate (p : qpredicate qterm) : predicate term :=
  forget_predicate_gen forget p.

Lemma forget_qCase_eq ci p c brs :
  forget (qCase ci p c brs) =
  tCase ci (forget_predicate p) (forget c) (List.map (forget_branch forget) brs).
Proof. reflexivity. Qed.

Lemma forget_ctx_nil : forget_ctx [] = [].
Proof. reflexivity. Qed.

Lemma forget_ctx_cons d Γ :
  forget_ctx (d :: Γ) = forget_decl d :: forget_ctx Γ.
Proof. reflexivity. Qed.

Lemma forget_ctx_app Γ Δ :
  forget_ctx (Γ ++ Δ) = forget_ctx Γ ++ forget_ctx Δ.
Proof. apply map_app. Qed.

Lemma forget_ctx_rev Γ :
  forget_ctx (List.rev Γ) = List.rev (forget_ctx Γ).
Proof. apply map_rev. Qed.

Lemma forget_ctx_length Γ : #|forget_ctx Γ| = #|Γ|.
Proof. unfold forget_ctx. now rewrite length_map. Qed.

Lemma nth_error_forget_ctx Γ n :
  nth_error (forget_ctx Γ) n = option_map forget_decl (nth_error Γ n).
Proof. unfold forget_ctx. apply nth_error_map. Qed.

(** Derived assumption multiplicities of a context / branch (constructor-arg order,
    outermost binder first, i.e. [List.rev] of local de Bruijn context order). *)
Definition qctx_assumption_mults (Δ : qcontext) : list mult :=
  List.rev (List.map qd_mult
    (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δ)).

Definition qb_mults {T} (br : qbranch T) : list mult :=
  List.rev (List.map qd_mult
    (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) br.(qb_ctx))).

(** ** QTT Global Declarations & Multiplicity Environments *)

Record qconstructor_body := mk_qconstructor_body {
  qcstr_args : qcontext;
  qcstr_indices : list qterm;
}.

Record qprojection_body := mk_qprojection_body {
  qproj_mult : mult;
  qproj_type : qterm;
}.

Record qone_inductive_body := mk_qone_inductive_body {
  qind_indices : qcontext;
  qind_ctors : list qconstructor_body;
  qind_projs : list qprojection_body;
}.

Record qmutual_inductive_body := mk_qmutual_inductive_body {
  qind_params : qcontext;
  qind_bodies : list qone_inductive_body;
}.

(** Global QTT environment paired with Rocq4All's [global_env_ext]. *)
Record qenv := mk_qenv {
  qenv_const_mult : kername -> mult;
  qenv_const_sort : kername -> sort;
  qenv_const_type : kername -> option qterm;
  qenv_const_body : kername -> option qterm;
  qenv_mind : kername -> option qmutual_inductive_body;
}.

Definition qenv_ctor_mults (Μ : qenv) (ind : inductive) (i : nat) : list mult :=
  match qenv_mind Μ ind.(inductive_mind) with
  | Some qmdecl =>
      match nth_error qmdecl.(qind_bodies) ind.(inductive_ind) with
      | Some qidecl =>
          match nth_error qidecl.(qind_ctors) i with
          | Some qcdecl => qctx_assumption_mults qcdecl.(qcstr_args)
          | None => []
          end
      | None => []
      end
  | None => []
  end.

Definition qenv_proj_mult (Μ : qenv) (p : projection) : mult :=
  match qenv_mind Μ p.(proj_ind).(inductive_mind) with
  | Some qmdecl =>
      match nth_error qmdecl.(qind_bodies) p.(proj_ind).(inductive_ind) with
      | Some qidecl =>
          match nth_error qidecl.(qind_projs) p.(proj_arg) with
          | Some qpdecl => qpdecl.(qproj_mult)
          | None => MMany
          end
      | None => MMany
      end
  | None => MMany
  end.

(** ** Lifting, Substitution, and Universe Instantiation on [qterm] *)

Definition qmap_predicate_k (uf : Instance.t -> Instance.t)
  (f : nat -> qterm -> qterm) (k : nat) (p : qpredicate qterm) : qpredicate qterm :=
  {| qpparams := List.map (f k) p.(qpparams);
     qpindices := List.map (f k) p.(qpindices);
     qpsort := p.(qpsort);
     qpuinst := uf p.(qpuinst);
     qpcontext := p.(qpcontext);
     qpreturn := f (#|p.(qpcontext)| + k) p.(qpreturn) |}.

Definition qlift_branch (f : nat -> qterm -> qterm) (k : nat) (br : qbranch qterm) : qbranch qterm :=
  {| qb_ctx := br.(qb_ctx);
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
  | qLetIn na ρ sB sT b B t T =>
      qLetIn na ρ sB sT (qlift n k b) (qlift n k B) (qlift n (S k) t) (qlift n (S k) T)
  | qApp na ρ sA sB A B u v =>
      qApp na ρ sA sB (qlift n k A) (qlift n (S k) B) (qlift n k u) (qlift n k v)
  | qConst c ui => qConst c ui
  | qInd ind ui args => qInd ind ui (List.map (qlift n k) args)
  | qConstruct ind c ui args => qConstruct ind c ui (List.map (qlift n k) args)
  | qCase ci p c brs =>
      let p' := qmap_predicate_k id (qlift n) k p in
      qCase ci p' (qlift n k c) (List.map (qlift_branch (qlift n) k) brs)
  | qProj p ui pars fm s c =>
      qProj p ui (List.map (qlift n k) pars) fm s (qlift n k c)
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
  | qLetIn na ρ sB sT b B t T =>
      qLetIn na ρ sB sT (qsubst s k b) (qsubst s k B) (qsubst s (S k) t) (qsubst s (S k) T)
  | qApp na ρ sA sB A B f v =>
      qApp na ρ sA sB (qsubst s k A) (qsubst s (S k) B) (qsubst s k f) (qsubst s k v)
  | qConst c ui => qConst c ui
  | qInd ind ui args => qInd ind ui (List.map (qsubst s k) args)
  | qConstruct ind c ui args => qConstruct ind c ui (List.map (qsubst s k) args)
  | qCase ci p c brs =>
      let p' := qmap_predicate_k id (qsubst s) k p in
      qCase ci p' (qsubst s k c) (List.map (qlift_branch (qsubst s) k) brs)
  | qProj p ui pars fm s0 c =>
      qProj p ui (List.map (qsubst s k) pars) fm s0 (qsubst s k c)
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
  | qLetIn na ρ sB sT b B t T =>
      qLetIn na ρ (subst_instance_sort u sB) (subst_instance_sort u sT)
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
      let p' :=
        {| qpparams := List.map (qsubst_instance u) p.(qpparams);
           qpindices := List.map (qsubst_instance u) p.(qpindices);
           qpsort := subst_instance_sort u p.(qpsort);
           qpuinst := subst_instance_instance u p.(qpuinst);
           qpcontext := p.(qpcontext);
           qpreturn := qsubst_instance u p.(qpreturn) |} in
      qCase ci p' (qsubst_instance u c)
        (List.map (fun br =>
          {| qb_ctx := br.(qb_ctx);
             qb_body := qsubst_instance u br.(qb_body) |}) brs)
  | qProj p ui pars fm s c =>
      qProj p (subst_instance_instance u ui) (List.map (qsubst_instance u) pars)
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
  induction t using qterm_rect_all; intros n0 k0;
    try (cbn; reflexivity);
    try (cbn; f_equal; auto; fail).
  - (* qInd *)
    cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qConstruct *)
    cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qCase *)
    cbn [qlift forget lift].
    unfold qmap_predicate_k, map_predicate_k; cbn [qpparams qpindices qpsort qpuinst qpcontext qpreturn pparams pindices psort puinst pcontext preturn id].
    f_equal.
    + rewrite length_map. f_equal.
      * rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite !map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * apply IHt.
    + apply IHt0.
    + rewrite !map_map. induction X2; cbn; [reflexivity |].
      f_equal; [| apply IHX2].
      unfold qlift_branch, map_branch_k; cbn.
      rewrite length_map. f_equal. apply p0.
  - (* qProj *)
    cbn. f_equal; [| apply IHt].
    rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qFix *)
    cbn. f_equal. rewrite !map_map, length_map.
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
  induction t using qterm_rect_all; intros s0 k0;
    try (cbn; reflexivity);
    try (cbn; f_equal; auto; fail).
  - (* qRel *)
    cbn. destruct (Nat.leb k0 n); [| reflexivity].
    rewrite nth_error_map, length_map.
    destruct (nth_error s0 (n - k0)); cbn; [apply forget_qlift | reflexivity].
  - (* qInd *)
    cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qConstruct *)
    cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qCase *)
    cbn [qsubst forget subst].
    unfold qmap_predicate_k, map_predicate_k; cbn [qpparams qpindices qpsort qpuinst qpcontext qpreturn pparams pindices psort puinst pcontext preturn id].
    f_equal.
    + rewrite length_map. f_equal.
      * rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite !map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * apply IHt.
    + apply IHt0.
    + rewrite !map_map. induction X2; cbn; [reflexivity |].
      f_equal; [| apply IHX2].
      unfold qlift_branch, map_branch_k; cbn.
      rewrite length_map. f_equal. apply p0.
  - (* qProj *)
    cbn. f_equal; [| apply IHt].
    rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qFix *)
    cbn. f_equal. rewrite !map_map, length_map.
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
  induction t using qterm_rect_all; intros u0;
    try (cbn; reflexivity);
    try (cbn; f_equal; auto; fail).
  - (* qInd *)
    cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qConstruct *)
    cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qCase *)
    cbn [qsubst_instance forget subst_instance_constr].
    unfold map_predicate; cbn [qpparams qpindices qpsort qpuinst qpcontext qpreturn pparams pindices psort puinst pcontext preturn id].
    f_equal.
    + f_equal.
      * rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite !map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * apply IHt.
    + apply IHt0.
    + rewrite !map_map. induction X2; cbn; [reflexivity |].
      f_equal; [| apply IHX2].
      unfold map_branch; cbn. f_equal. apply p0.
  - (* qProj *)
    cbn. f_equal; [| apply IHt].
    rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qFix *)
    cbn. f_equal. rewrite !map_map.
    induction X; cbn; [reflexivity |].
    f_equal; [| apply IHX].
    unfold forget_def, map_def_su; cbn.
    destruct p as [Hty Hbd]. f_equal; [apply Hty | apply Hbd].
Qed.

(** ** Context Lifting, Substitution, Universe Instantiation, and Telescopes *)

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
Proof. induction Γ; cbn; congruence. Qed.

Lemma forget_qlift_ctx n k Γ :
  forget_ctx (qlift_ctx n k Γ) = lift_context n k (forget_ctx Γ).
Proof.
  induction Γ as [| d Γ' IH].
  - unfold lift_context, fold_context_k; reflexivity.
  - cbn [qlift_ctx forget_ctx List.map].
    change (forget_decl d :: List.map forget_decl Γ') with (forget_ctx Γ' ,, forget_decl d).
    rewrite lift_context_snoc, <- IH.
    unfold snoc. f_equal.
    unfold forget_decl, forget_decl_gen, qlift_decl, lift_decl, map_decl; cbn.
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
Proof. induction Γ; cbn; congruence. Qed.

Lemma forget_qsubst_ctx s k Γ :
  forget_ctx (qsubst_ctx s k Γ) = subst_context (List.map forget s) k (forget_ctx Γ).
Proof.
  induction Γ as [| d Γ' IH].
  - unfold subst_context, fold_context_k; reflexivity.
  - cbn [qsubst_ctx forget_ctx List.map].
    rewrite subst_context_snoc.
    unfold snoc. f_equal; [| exact IH].
    unfold forget_decl, forget_decl_gen, qsubst_decl, subst_decl, map_decl; cbn.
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
  unfold forget_decl, forget_decl_gen, qsubst_instance_decl, map_decl_su; cbn.
  f_equal.
  - destruct d.(qd_body); cbn; [f_equal; apply forget_qsubst_instance | reflexivity].
  - apply forget_qsubst_instance.
Qed.

Definition qsubst_telescope (s : list qterm) (k : nat) (Γ : qcontext) : qcontext :=
  mapi (fun k' decl => qsubst_decl s (k' + k) decl) Γ.

Lemma qsubst_telescope_length s k Γ : #|qsubst_telescope s k Γ| = #|Γ|.
Proof. unfold qsubst_telescope. apply mapi_length. Qed.

Lemma forget_qsubst_telescope s k Γ :
  forget_ctx (qsubst_telescope s k Γ) =
  subst_telescope (List.map forget s) k (forget_ctx Γ).
Proof.
  unfold qsubst_telescope, subst_telescope, forget_ctx, mapi.
  generalize 0 as i.
  induction Γ as [| d Γ' IH]; intros i; cbn; [reflexivity |].
  f_equal; [| apply IH].
  unfold forget_decl, forget_decl_gen, qsubst_decl, map_decl; cbn.
  f_equal.
  - destruct d.(qd_body); cbn; [f_equal; apply forget_qsubst | reflexivity].
  - apply forget_qsubst.
Qed.

(** ** QTT Mirrors of PCUIC Context Smashing, Let Expansion, Spines, and Cases *)

Fixpoint qcontext_assumptions (Γ : qcontext) : nat :=
  match Γ with
  | [] => 0
  | d :: Γ' =>
      match d.(qd_body) with
      | Some _ => qcontext_assumptions Γ'
      | None => S (qcontext_assumptions Γ')
      end
  end.

Lemma forget_qcontext_assumptions Γ :
  context_assumptions (forget_ctx Γ) = qcontext_assumptions Γ.
Proof.
  unfold forget_ctx.
  induction Γ as [| [na ρ s [b|] ty] Γ' IH]; cbn; congruence.
Qed.

Fixpoint qsmash_context (Γ Γ' : qcontext) : qcontext :=
  match Γ' with
  | {| qd_body := Some b |} :: Γ'' => qsmash_context (qsubst_ctx [b] 0 Γ) Γ''
  | {| qd_body := None |} as d :: Γ'' => qsmash_context (Γ ++ [d]) Γ''
  | [] => Γ
  end.

Lemma forget_qsmash_context Γ Γ' :
  forget_ctx (qsmash_context Γ Γ') = smash_context (forget_ctx Γ) (forget_ctx Γ').
Proof.
  revert Γ.
  induction Γ' as [| [na ρ s [b|] ty] Γ'' IH]; intros Γ.
  - reflexivity.
  - cbn [qsmash_context]. rewrite forget_ctx_cons; cbn [smash_context forget_decl forget_decl_gen option_map decl_body].
    rewrite IH, forget_qsubst_ctx. reflexivity.
  - cbn [qsmash_context]. rewrite forget_ctx_cons; cbn [smash_context forget_decl forget_decl_gen option_map decl_body].
    rewrite IH, forget_ctx_app. reflexivity.
Qed.

Fixpoint qextended_subst (Γ : qcontext) (n : nat) : list qterm :=
  match Γ with
  | [] => []
  | d :: vs =>
      match d.(qd_body) with
      | Some b =>
          let s := qextended_subst vs n in
          let b' := qlift (qcontext_assumptions vs + n) #|s| b in
          let b'' := qsubst s 0 b' in
          b'' :: s
      | None => qRel n :: qextended_subst vs (S n)
      end
  end.

Lemma qextended_subst_length Γ n : #|qextended_subst Γ n| = #|Γ|.
Proof.
  revert n. induction Γ as [| [na ρ s [b|] ty] vs IH]; intros n; cbn; [reflexivity | f_equal; apply IH | f_equal; apply IH].
Qed.

Lemma forget_qextended_subst Γ n :
  List.map forget (qextended_subst Γ n) = extended_subst (forget_ctx Γ) n.
Proof.
  revert n.
  induction Γ as [| [na ρ s [b|] ty] vs IH]; intros n; cbn [qextended_subst forget_ctx List.map extended_subst forget_decl forget_decl_gen option_map qd_body decl_body]; [reflexivity | |].
  - f_equal; [| apply IH].
    rewrite forget_qsubst, forget_qlift, IH, forget_qcontext_assumptions,
            qextended_subst_length, extended_subst_length, forget_ctx_length.
    reflexivity.
  - f_equal. apply IH.
Qed.

Definition qexpand_lets_k (Γ : qcontext) (k : nat) (t : qterm) : qterm :=
  qsubst (qextended_subst Γ 0) k (qlift (qcontext_assumptions Γ) (k + #|Γ|) t).

Definition qexpand_lets (Γ : qcontext) (t : qterm) : qterm :=
  qexpand_lets_k Γ 0 t.

Definition qexpand_lets_k_ctx (Γ : qcontext) (k : nat) (Δ : qcontext) : qcontext :=
  qsubst_ctx (qextended_subst Γ 0) k (qlift_ctx (qcontext_assumptions Γ) (k + #|Γ|) Δ).

Definition qexpand_lets_ctx (Γ Δ : qcontext) : qcontext :=
  qexpand_lets_k_ctx Γ 0 Δ.

Lemma qexpand_lets_k_ctx_length Γ k Δ : #|qexpand_lets_k_ctx Γ k Δ| = #|Δ|.
Proof. unfold qexpand_lets_k_ctx. now rewrite qsubst_ctx_length, qlift_ctx_length. Qed.

Lemma qexpand_lets_ctx_length Γ Δ : #|qexpand_lets_ctx Γ Δ| = #|Δ|.
Proof. apply qexpand_lets_k_ctx_length. Qed.

Lemma forget_qexpand_lets_k Γ k t :
  forget (qexpand_lets_k Γ k t) = expand_lets_k (forget_ctx Γ) k (forget t).
Proof.
  unfold qexpand_lets_k, expand_lets_k.
  rewrite forget_qsubst, forget_qlift, forget_qextended_subst,
          forget_qcontext_assumptions, forget_ctx_length.
  reflexivity.
Qed.

Lemma forget_qexpand_lets Γ t :
  forget (qexpand_lets Γ t) = expand_lets (forget_ctx Γ) (forget t).
Proof. apply forget_qexpand_lets_k. Qed.

Lemma forget_qexpand_lets_k_ctx Γ k Δ :
  forget_ctx (qexpand_lets_k_ctx Γ k Δ) =
  expand_lets_k_ctx (forget_ctx Γ) k (forget_ctx Δ).
Proof.
  unfold qexpand_lets_k_ctx, expand_lets_k_ctx.
  rewrite forget_qsubst_ctx, forget_qlift_ctx, forget_qextended_subst,
          forget_qcontext_assumptions, forget_ctx_length.
  reflexivity.
Qed.

Lemma forget_qexpand_lets_ctx Γ Δ :
  forget_ctx (qexpand_lets_ctx Γ Δ) = expand_lets_ctx (forget_ctx Γ) (forget_ctx Δ).
Proof. apply forget_qexpand_lets_k_ctx. Qed.

Fixpoint qreln (l : list qterm) (p : nat) (Γ0 : qcontext) {struct Γ0} : list qterm :=
  match Γ0 with
  | [] => l
  | {| qd_body := Some _ |} :: hyps => qreln l (p + 1) hyps
  | {| qd_body := None |} :: hyps => qreln (qRel p :: l) (p + 1) hyps
  end.

Definition qto_extended_list_k (Γ : qcontext) (k : nat) : list qterm := qreln [] k Γ.
Definition qto_extended_list (Γ : qcontext) : list qterm := qto_extended_list_k Γ 0.

Lemma forget_qreln l p Γ0 :
  List.map forget (qreln l p Γ0) = reln (List.map forget l) p (forget_ctx Γ0).
Proof.
  revert l p.
  induction Γ0 as [| [na ρ s [b|] ty] hyps IH]; intros l p.
  - reflexivity.
  - cbn [qreln]. rewrite forget_ctx_cons; cbn [reln forget_decl forget_decl_gen option_map decl_body].
    apply IH.
  - cbn [qreln]. rewrite forget_ctx_cons; cbn [reln forget_decl forget_decl_gen option_map decl_body].
    rewrite IH. reflexivity.
Qed.

Lemma forget_qto_extended_list_k Γ k :
  List.map forget (qto_extended_list_k Γ k) = to_extended_list_k (forget_ctx Γ) k.
Proof. unfold qto_extended_list_k, to_extended_list_k. apply forget_qreln. Qed.

Lemma forget_qto_extended_list Γ :
  List.map forget (qto_extended_list Γ) = to_extended_list (forget_ctx Γ).
Proof. apply forget_qto_extended_list_k. Qed.

(** ** Spines, Annotated Lambda/Prod Builders, Unfolding, and Iota Reduction *)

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

Definition qmkLambda_or_LetIn (d : qcontext_decl) (T : qterm) (s : Sort.t) (t : qterm) : qterm :=
  match d.(qd_body) with
  | None => qLambda d.(qd_name) d.(qd_mult) d.(qd_sort) s d.(qd_type) T t
  | Some b => qLetIn d.(qd_name) d.(qd_mult) d.(qd_sort) s b d.(qd_type) t T
  end.

Definition qtype_of_lambda_or_LetIn (d : qcontext_decl) (Ts : qterm * Sort.t) : qterm * Sort.t :=
  match d.(qd_body) with
  | None => (qProd d.(qd_name) d.(qd_mult) d.(qd_sort) (snd Ts) d.(qd_type) (fst Ts),
             Sort.sort_of_product d.(qd_sort) (snd Ts))
  | Some b => (qsubst [b] 0 (fst Ts), snd Ts)
  end.

Definition qit_mkLambda_or_LetIn (l : qcontext) (T : qterm) (s : Sort.t) (t : qterm) : qterm :=
  fst (List.fold_left
         (fun acc d => (qmkLambda_or_LetIn d (fst (snd acc)) (snd (snd acc)) (fst acc),
                        qtype_of_lambda_or_LetIn d (snd acc)))
         l (t, (T, s))).

Lemma forget_qit_mkLambda_or_LetIn l T s t :
  forget (qit_mkLambda_or_LetIn l T s t) =
  it_mkLambda_or_LetIn (forget_ctx l) (forget T) s (forget t).
Proof.
  unfold qit_mkLambda_or_LetIn, it_mkLambda_or_LetIn.
  assert (H : forall acc,
    (forget (fst (List.fold_left
                   (fun a d => (qmkLambda_or_LetIn d (fst (snd a)) (snd (snd a)) (fst a),
                                qtype_of_lambda_or_LetIn d (snd a)))
                   l acc)),
     (forget (fst (snd (List.fold_left
                         (fun a d => (qmkLambda_or_LetIn d (fst (snd a)) (snd (snd a)) (fst a),
                                      qtype_of_lambda_or_LetIn d (snd a)))
                         l acc))),
      snd (snd (List.fold_left
                 (fun a d => (qmkLambda_or_LetIn d (fst (snd a)) (snd (snd a)) (fst a),
                              qtype_of_lambda_or_LetIn d (snd a)))
                 l acc)))) =
    List.fold_left
      (fun a d => (mkLambda_or_LetIn d (snd a).1 (snd a).2 (fst a),
                   type_of_lambda_or_LetIn d (snd a)))
      (forget_ctx l) (forget (fst acc), (forget (fst (snd acc)), snd (snd acc)))).
  { unfold forget_ctx.
    induction l as [| [na ρ ds [b|] ty] l' IH]; intros [tm [ty0 s0]]; cbn [List.map List.fold_left].
    - reflexivity.
    - etransitivity; [apply IH | cbn; rewrite forget_qsubst; reflexivity].
    - etransitivity; [apply IH | reflexivity]. }
  exact (f_equal fst (H (t, (T, s)))).
Qed.

Definition qmkProd_or_LetIn (d : qcontext_decl) (s : Sort.t) (t : qterm) : qterm :=
  match d.(qd_body) with
  | None => qProd d.(qd_name) d.(qd_mult) d.(qd_sort) s d.(qd_type) t
  | Some b => qLetIn d.(qd_name) d.(qd_mult) d.(qd_sort) (Sort.super s) b d.(qd_type) t (qSort s)
  end.

Definition qsort_of_prod_or_LetIn (d : qcontext_decl) (s : Sort.t) : Sort.t :=
  match d.(qd_body) with
  | None => Sort.sort_of_product d.(qd_sort) s
  | Some _ => s
  end.

Definition qit_sort_of_prod (l : qcontext) (s : Sort.t) : Sort.t :=
  List.fold_left (fun acc d => qsort_of_prod_or_LetIn d acc) l s.

Definition qit_mkProd_or_LetIn (l : qcontext) (s : Sort.t) (t : qterm) : qterm :=
  fst (List.fold_left
         (fun acc d => (qmkProd_or_LetIn d (snd acc) (fst acc),
                        qsort_of_prod_or_LetIn d (snd acc)))
         l (t, s)).

Lemma forget_qit_sort_of_prod l s :
  qit_sort_of_prod l s = it_sort_of_prod (forget_ctx l) s.
Proof.
  unfold qit_sort_of_prod, it_sort_of_prod, forget_ctx.
  revert s. induction l as [| [na ρ ds [b|] ty] l' IH]; intros s; cbn; auto.
Qed.

Lemma forget_qit_mkProd_or_LetIn l s t :
  forget (qit_mkProd_or_LetIn l s t) =
  it_mkProd_or_LetIn (forget_ctx l) s (forget t).
Proof.
  unfold qit_mkProd_or_LetIn, it_mkProd_or_LetIn.
  assert (H : forall acc,
    (forget (fst (List.fold_left
                   (fun a d => (qmkProd_or_LetIn d (snd a) (fst a),
                                qsort_of_prod_or_LetIn d (snd a)))
                   l acc)),
     snd (List.fold_left
           (fun a d => (qmkProd_or_LetIn d (snd a) (fst a),
                        qsort_of_prod_or_LetIn d (snd a)))
           l acc)) =
    List.fold_left
      (fun a d => (mkProd_or_LetIn d (snd a) (fst a),
                   sort_of_prod_or_LetIn d (snd a)))
      (forget_ctx l) (forget (fst acc), snd acc)).
  { unfold forget_ctx.
    induction l as [| [na ρ ds [b|] ty] l' IH]; intros [tm s0]; cbn [List.map List.fold_left].
    - reflexivity.
    - etransitivity; [apply IH | reflexivity].
    - etransitivity; [apply IH | reflexivity]. }
  exact (f_equal fst (H (t, s))).
Qed.

Fixpoint qapp_spine_tel (Δt : qcontext) (s : Sort.t) (T : qterm)
  (σ : list qterm) (args : list qterm) {struct Δt} : list qapp_annot :=
  match Δt with
  | [] => []
  | d :: Δt' =>
      match d.(qd_body) with
      | Some b => qapp_spine_tel Δt' s T (qsubst σ 0 b :: σ) args
      | None =>
          match args with
          | [] => []
          | a :: args' =>
              mk_qapp_annot d.(qd_name) d.(qd_mult) d.(qd_sort)
                (qit_sort_of_prod (List.rev Δt') s)
                (qsubst σ 0 d.(qd_type))
                (qsubst σ 1 (qit_mkProd_or_LetIn (List.rev Δt') s T))
                a
              :: qapp_spine_tel Δt' s T (a :: σ) args'
          end
      end
  end.

Definition qapp_spine (Δ : qcontext) (s : Sort.t) (T : qterm) (args : list qterm) : list qapp_annot :=
  qapp_spine_tel (List.rev Δ) s T [] args.

Lemma forget_qapp_spine_tel Δt s T σ args :
  List.map forget_app_annot (qapp_spine_tel Δt s T σ args) =
  app_spine_tel (forget_ctx Δt) s (forget T) (List.map forget σ) (List.map forget args).
Proof.
  revert σ args.
  induction Δt as [| [na ρ ds [b|] ty] Δt' IH]; intros σ args; [reflexivity | |].
  - cbn [qapp_spine_tel qd_body List.map].
    rewrite forget_ctx_cons; cbn [app_spine_tel forget_decl forget_decl_gen option_map decl_body].
    rewrite IH. f_equal. cbn. rewrite forget_qsubst. reflexivity.
  - destruct args as [| a args'];
      cbn [qapp_spine_tel qd_body qd_name qd_mult qd_sort qd_type List.map];
      rewrite forget_ctx_cons;
      cbn [app_spine_tel forget_decl forget_decl_gen option_map decl_body decl_name decl_sort decl_type];
      [reflexivity |].
    rewrite IH. f_equal.
    unfold forget_app_annot; cbn.
    rewrite forget_qit_sort_of_prod, !forget_qsubst, forget_qit_mkProd_or_LetIn,
            forget_ctx_rev.
    reflexivity.
Qed.

Lemma forget_qapp_spine Δ s T args :
  List.map forget_app_annot (qapp_spine Δ s T args) =
  app_spine (forget_ctx Δ) s (forget T) (List.map forget args).
Proof.
  unfold qapp_spine, app_spine.
  rewrite <- forget_ctx_rev.
  exact (forget_qapp_spine_tel (List.rev Δ) s T [] args).
Qed.

(** ** QTT Inductive, Constructor, Case, and Projection Type Helpers *)

Definition qind_telescope (qmdecl : qmutual_inductive_body) (qidecl : qone_inductive_body)
  (u : Instance.t) : qcontext :=
  qsubst_instance_ctx u (qidecl.(qind_indices) ++ qmdecl.(qind_params)).

Lemma forget_qind_telescope mdecl idecl qmdecl qidecl u :
  forget_ctx qmdecl.(qind_params) = mdecl.(ind_params) ->
  forget_ctx qidecl.(qind_indices) = idecl.(ind_indices) ->
  forget_ctx (qind_telescope qmdecl qidecl u) = ind_telescope mdecl idecl u.
Proof.
  intros Hpar Hind.
  unfold qind_telescope, ind_telescope, app_context.
  rewrite forget_qsubst_instance_ctx, forget_ctx_app, Hind, Hpar.
  reflexivity.
Qed.

Definition qcstr_telescope (ind : inductive) (qmdecl : qmutual_inductive_body)
  (qcdecl : qconstructor_body) (u : Instance.t) : qcontext :=
  qsubst_instance_ctx u qcdecl.(qcstr_args) ++ qsubst_instance_ctx u qmdecl.(qind_params).

Lemma forget_qcstr_telescope ind mdecl cdecl qmdecl qcdecl u :
  forget_ctx qmdecl.(qind_params) = mdecl.(ind_params) ->
  forget_ctx qcdecl.(qcstr_args) = cdecl.(cstr_args) ->
  forget_ctx (qcstr_telescope ind qmdecl qcdecl u) = cstr_telescope ind mdecl cdecl u.
Proof.
  intros Hpar Hargs.
  unfold qcstr_telescope, cstr_telescope, app_context.
  rewrite forget_ctx_app, !forget_qsubst_instance_ctx, Hargs, Hpar.
  reflexivity.
Qed.

Definition qcstr_node_indices (ind : inductive) (qmdecl : qmutual_inductive_body)
  (qcdecl : qconstructor_body) (u : Instance.t) (args : list qterm) : list qterm :=
  List.map (fun t => qsubst0 (List.rev args)
                       (qexpand_lets (qcstr_telescope ind qmdecl qcdecl u) t))
           (List.map (qsubst_instance u) qcdecl.(qcstr_indices)).

Definition qcstr_node_type (ind : inductive) (qmdecl : qmutual_inductive_body)
  (qcdecl : qconstructor_body) (u : Instance.t) (args : list qterm) : qterm :=
  qInd ind u
    (firstn (qcontext_assumptions qmdecl.(qind_params)) args
     ++ qcstr_node_indices ind qmdecl qcdecl u args).

Lemma forget_qcstr_node_indices ind mdecl cdecl qmdecl qcdecl u args :
  forget_ctx qmdecl.(qind_params) = mdecl.(ind_params) ->
  forget_ctx qcdecl.(qcstr_args) = cdecl.(cstr_args) ->
  List.map forget qcdecl.(qcstr_indices) = cdecl.(cstr_indices) ->
  List.map forget (qcstr_node_indices ind qmdecl qcdecl u args) =
  cstr_node_indices ind mdecl cdecl u (List.map forget args).
Proof.
  intros Hpar Hcargs Hcidx.
  unfold qcstr_node_indices, cstr_node_indices.
  rewrite <- Hcidx.
  change (subst_instance u (List.map forget qcdecl.(qcstr_indices)))
    with (List.map (subst_instance_constr u) (List.map forget qcdecl.(qcstr_indices))).
  rewrite !map_map.
  apply map_ext. intros x.
  rewrite forget_qsubst0, List.map_rev, forget_qexpand_lets,
          (forget_qcstr_telescope ind mdecl cdecl qmdecl qcdecl u Hpar Hcargs),
          forget_qsubst_instance.
  reflexivity.
Qed.

Lemma forget_qcstr_node_type ind mdecl cdecl qmdecl qcdecl u args :
  forget_ctx qmdecl.(qind_params) = mdecl.(ind_params) ->
  forget_ctx qcdecl.(qcstr_args) = cdecl.(cstr_args) ->
  List.map forget qcdecl.(qcstr_indices) = cdecl.(cstr_indices) ->
  forget (qcstr_node_type ind qmdecl qcdecl u args) =
  cstr_node_type ind mdecl cdecl u (List.map forget args).
Proof.
  intros Hpar Hcargs Hcidx.
  unfold qcstr_node_type, cstr_node_type. cbn.
  rewrite map_app, firstn_map, <- forget_qcontext_assumptions, Hpar,
          (forget_qcstr_node_indices ind mdecl cdecl qmdecl qcdecl u args Hpar Hcargs Hcidx).
  reflexivity.
Qed.

Definition qset_binder_name (na : aname) (d : qcontext_decl) : qcontext_decl :=
  {| qd_name := na;
     qd_mult := d.(qd_mult);
     qd_sort := d.(qd_sort);
     qd_body := d.(qd_body);
     qd_type := d.(qd_type) |}.

Definition qforget_types {T} (Γ : list (qdecl T)) : list aname :=
  List.map qd_name Γ.

Lemma forget_qforget_types Γ :
  forget_types (forget_ctx Γ) = qforget_types Γ.
Proof.
  unfold forget_ctx, forget_types, qforget_types.
  induction Γ as [| d Γ' IH]; cbn; [reflexivity | f_equal; exact IH].
Qed.

Lemma forget_types_map_forget_decl_gen Γ :
  forget_types (List.map (forget_decl_gen forget) Γ) = qforget_types Γ.
Proof. apply forget_qforget_types. Qed.

Lemma forget_map2_qset_binder_name nas Δ :
  forget_ctx (map2 qset_binder_name nas Δ) =
  map2 set_binder_name nas (forget_ctx Δ).
Proof.
  unfold forget_ctx.
  revert Δ.
  induction nas as [| na nas' IH]; intros [| d Δ']; cbn; [reflexivity | reflexivity | reflexivity |].
  f_equal. apply IH.
Qed.

Definition qind_predicate_context (ind : inductive) (mdecl : mutual_inductive_body)
  (idecl : one_inductive_body) (qmdecl : qmutual_inductive_body)
  (qidecl : qone_inductive_body) : qcontext :=
  let qictx := qexpand_lets_ctx qmdecl.(qind_params) qidecl.(qind_indices) in
  let qindty := qInd ind (abstract_instance mdecl.(ind_universes))
       (qto_extended_list (qictx ++ qsmash_context [] qmdecl.(qind_params))) in
  let qinddecl :=
    {| qd_name := {| binder_name := nNamed (ind_name idecl); binder_relevance := idecl.(ind_relevance) |};
       qd_mult := MZero;
       qd_body := None;
       qd_type := qindty;
       qd_sort := idecl.(ind_sort) |}
  in qinddecl :: qictx.

Lemma forget_qind_predicate_context ind mdecl idecl qmdecl qidecl :
  forget_ctx qmdecl.(qind_params) = mdecl.(ind_params) ->
  forget_ctx qidecl.(qind_indices) = idecl.(ind_indices) ->
  forget_ctx (qind_predicate_context ind mdecl idecl qmdecl qidecl) =
  ind_predicate_context ind mdecl idecl.
Proof.
  intros Hpar Hind.
  unfold qind_predicate_context, ind_predicate_context.
  rewrite forget_ctx_cons.
  f_equal.
  - unfold forget_decl, forget_decl_gen; cbn.
    f_equal.
    rewrite forget_qto_extended_list, forget_ctx_app, forget_qexpand_lets_ctx,
            forget_qsmash_context, Hpar, Hind.
    reflexivity.
  - rewrite forget_qexpand_lets_ctx, Hpar, Hind. reflexivity.
Qed.

Definition qinst_case_context (params : list qterm) (puinst : Instance.t) (pctx : qcontext) : qcontext :=
  qsubst_ctx (List.rev params) 0 (qsubst_instance_ctx puinst pctx).

Lemma forget_qinst_case_context params puinst pctx :
  forget_ctx (qinst_case_context params puinst pctx) =
  inst_case_context (List.map forget params) puinst (forget_ctx pctx).
Proof.
  unfold qinst_case_context, inst_case_context.
  rewrite forget_qsubst_ctx, List.map_rev, forget_qsubst_instance_ctx.
  reflexivity.
Qed.

Definition qinst_case_predicate_context (p : qpredicate qterm) : qcontext :=
  qinst_case_context p.(qpparams) p.(qpuinst) p.(qpcontext).

Definition qinst_case_branch_context (p : qpredicate qterm) (br : qbranch qterm) : qcontext :=
  qinst_case_context p.(qpparams) p.(qpuinst) br.(qb_ctx).

Lemma forget_qinst_case_predicate_context p :
  forget_ctx (qinst_case_predicate_context p) =
  inst_case_predicate_context (forget_predicate p).
Proof. apply forget_qinst_case_context. Qed.

Lemma forget_qinst_case_branch_context p br :
  forget_ctx (qinst_case_branch_context p br) =
  inst_case_branch_context (forget_predicate p) (forget_branch forget br).
Proof. apply forget_qinst_case_context. Qed.

Definition qpre_case_predicate_context_gen ind mdecl idecl qmdecl qidecl params puinst : qcontext :=
  qinst_case_context params puinst (qind_predicate_context ind mdecl idecl qmdecl qidecl).

Definition qcase_predicate_context_gen ind mdecl idecl qmdecl qidecl params puinst pctx : qcontext :=
  map2 qset_binder_name pctx (qpre_case_predicate_context_gen ind mdecl idecl qmdecl qidecl params puinst).

Definition qcase_predicate_context ind mdecl idecl qmdecl qidecl (p : qpredicate qterm) : qcontext :=
  qcase_predicate_context_gen ind mdecl idecl qmdecl qidecl p.(qpparams) p.(qpuinst)
    (qforget_types p.(qpcontext)).

Lemma forget_qcase_predicate_context ind mdecl idecl qmdecl qidecl p :
  forget_ctx qmdecl.(qind_params) = mdecl.(ind_params) ->
  forget_ctx qidecl.(qind_indices) = idecl.(ind_indices) ->
  forget_ctx (qcase_predicate_context ind mdecl idecl qmdecl qidecl p) =
  case_predicate_context ind mdecl idecl (forget_predicate p).
Proof.
  intros Hpar Hind.
  unfold qcase_predicate_context, qcase_predicate_context_gen, qpre_case_predicate_context_gen,
         case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  rewrite forget_map2_qset_binder_name, forget_qinst_case_context,
          (forget_qind_predicate_context ind mdecl idecl qmdecl qidecl Hpar Hind).
  unfold forget_predicate, forget_predicate_gen; cbn [pparams pindices psort puinst pcontext preturn].
  rewrite forget_types_map_forget_decl_gen.
  reflexivity.
Qed.

Definition qcstr_branch_context (_ : inductive) (qmdecl : qmutual_inductive_body)
  (qcdecl : qconstructor_body) : qcontext :=
  qexpand_lets_ctx qmdecl.(qind_params) qcdecl.(qcstr_args).

Lemma forget_qcstr_branch_context ind mdecl cdecl qmdecl qcdecl :
  forget_ctx qmdecl.(qind_params) = mdecl.(ind_params) ->
  forget_ctx qcdecl.(qcstr_args) = cdecl.(cstr_args) ->
  forget_ctx (qcstr_branch_context ind qmdecl qcdecl) =
  cstr_branch_context ind mdecl cdecl.
Proof.
  intros Hpar Hargs.
  unfold qcstr_branch_context, cstr_branch_context.
  rewrite forget_qexpand_lets_ctx, Hpar, Hargs.
  reflexivity.
Qed.

Definition qpre_case_branch_context_gen ind qmdecl qcdecl params puinst : qcontext :=
  qinst_case_context params puinst (qcstr_branch_context ind qmdecl qcdecl).

Definition qcase_branch_context_gen ind qmdecl params puinst bctx qcdecl : qcontext :=
  map2 qset_binder_name bctx (qpre_case_branch_context_gen ind qmdecl qcdecl params puinst).

Definition qcase_branch_context ind qmdecl (p : qpredicate qterm) bctx qcdecl : qcontext :=
  qcase_branch_context_gen ind qmdecl p.(qpparams) p.(qpuinst) bctx qcdecl.

Lemma forget_qcase_branch_context ind mdecl cdecl qmdecl qcdecl p bctx :
  forget_ctx qmdecl.(qind_params) = mdecl.(ind_params) ->
  forget_ctx qcdecl.(qcstr_args) = cdecl.(cstr_args) ->
  forget_ctx (qcase_branch_context ind qmdecl p bctx qcdecl) =
  case_branch_context ind mdecl (forget_predicate p) bctx cdecl.
Proof.
  intros Hpar Hargs.
  unfold qcase_branch_context, qcase_branch_context_gen, qpre_case_branch_context_gen,
         case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  rewrite forget_map2_qset_binder_name, forget_qinst_case_context,
          (forget_qcstr_branch_context ind mdecl cdecl qmdecl qcdecl Hpar Hargs).
  reflexivity.
Qed.

Definition qcase_motive (qpredctx : qcontext) (p : qpredicate qterm) : qterm :=
  qit_mkLambda_or_LetIn qpredctx (qSort p.(qpsort)) (Sort.super p.(qpsort)) p.(qpreturn).

Lemma forget_qcase_motive qpredctx p :
  forget (qcase_motive qpredctx p) =
  case_motive (forget_ctx qpredctx) (forget_predicate p).
Proof.
  unfold qcase_motive, case_motive.
  rewrite forget_qit_mkLambda_or_LetIn. reflexivity.
Qed.

Definition qcase_type (qpredctx : qcontext) (p : qpredicate qterm)
  (indices : list qterm) (c : qterm) : qterm :=
  qmkApps (qcase_motive qpredctx p)
    (qapp_spine qpredctx (Sort.super p.(qpsort)) (qSort p.(qpsort))
       (indices ++ [c])).

Lemma forget_qcase_type qpredctx p indices c :
  forget (qcase_type qpredctx p indices c) =
  case_type (forget_ctx qpredctx) (forget_predicate p) (List.map forget indices) (forget c).
Proof.
  unfold qcase_type, case_type.
  rewrite forget_qmkApps, forget_qcase_motive, forget_qapp_spine, map_app.
  reflexivity.
Qed.

Definition qcase_branch_type_gen ind mdecl idecl qmdecl qidecl
  params puinst psort pctx bctx qptm i qcdecl : qcontext * qterm :=
  let nargs := #|qcdecl.(qcstr_args)| in
  let upars := qsubst_instance_ctx puinst qmdecl.(qind_params) in
  let args := qto_extended_list qcdecl.(qcstr_args) in
  let cstrapp := qConstruct ind i puinst (List.map (qlift0 nargs) params ++ args) in
  let brctx := qcase_branch_context_gen ind qmdecl params puinst bctx qcdecl in
  let indices :=
    List.map (qsubst (List.rev params) nargs)
      (List.map (qexpand_lets_k upars nargs)
        (List.map (qsubst_instance puinst) qcdecl.(qcstr_indices))) in
  let ptel := qlift_ctx nargs 0
    (qcase_predicate_context_gen ind mdecl idecl qmdecl qidecl params puinst pctx) in
  let ty := qmkApps (qlift0 nargs qptm)
    (qapp_spine ptel (Sort.super psort) (qSort psort) (indices ++ [cstrapp])) in
  (brctx, ty).

Definition qcase_branch_type ind mdecl idecl qmdecl qidecl
  (p : qpredicate qterm) (b : qbranch qterm) (qptm : qterm) (i : nat)
  (qcdecl : qconstructor_body) : qcontext * qterm :=
  qcase_branch_type_gen ind mdecl idecl qmdecl qidecl p.(qpparams) p.(qpuinst) p.(qpsort)
    (qforget_types p.(qpcontext)) (qforget_types b.(qb_ctx)) qptm i qcdecl.

Lemma forget_qcase_branch_type ind mdecl idecl cdecl qmdecl qidecl qcdecl p b qptm i :
  forget_ctx qmdecl.(qind_params) = mdecl.(ind_params) ->
  forget_ctx qidecl.(qind_indices) = idecl.(ind_indices) ->
  forget_ctx qcdecl.(qcstr_args) = cdecl.(cstr_args) ->
  List.map forget qcdecl.(qcstr_indices) = cdecl.(cstr_indices) ->
  (forget_ctx (qcase_branch_type ind mdecl idecl qmdecl qidecl p b qptm i qcdecl).1,
   forget (qcase_branch_type ind mdecl idecl qmdecl qidecl p b qptm i qcdecl).2) =
  case_branch_type ind mdecl idecl (forget_predicate p) (forget_branch forget b) (forget qptm) i cdecl.
Proof.
  intros Hpar Hind Hcargs Hcidx.
  unfold qcase_branch_type, qcase_branch_type_gen, case_branch_type, case_branch_type_gen.
  cbn [fst snd].
  assert (Hlen_args : #|qcdecl.(qcstr_args)| = #|cdecl.(cstr_args)|).
  { rewrite <- forget_ctx_length, Hcargs. reflexivity. }
  assert (Hfp : forget_types (forget_predicate p).(pcontext) = qforget_types p.(qpcontext)).
  { unfold forget_predicate, forget_predicate_gen; cbn [pcontext].
    apply forget_types_map_forget_decl_gen. }
  assert (Hfb : forget_types (forget_branch forget b).(bcontext) = qforget_types b.(qb_ctx)).
  { unfold forget_branch; cbn [bcontext].
    apply forget_types_map_forget_decl_gen. }
  rewrite Hfp, Hfb.
  f_equal.
  - exact (forget_qcase_branch_context ind mdecl cdecl qmdecl qcdecl p (qforget_types b.(qb_ctx)) Hpar Hcargs).
  - rewrite forget_qmkApps, forget_qlift0, Hlen_args.
    f_equal.
    rewrite forget_qapp_spine, forget_qlift_ctx.
    replace (forget_ctx (qcase_predicate_context_gen ind mdecl idecl qmdecl qidecl
                           p.(qpparams) p.(qpuinst) (qforget_types p.(qpcontext))))
      with (case_predicate_context_gen ind mdecl idecl (forget_predicate p).(pparams)
              (forget_predicate p).(puinst) (qforget_types p.(qpcontext)))
      by (rewrite <- Hfp at 1; symmetry; exact (forget_qcase_predicate_context ind mdecl idecl qmdecl qidecl p Hpar Hind)).
    rewrite map_app. cbn [List.map].
    f_equal. f_equal.
    + rewrite <- Hcidx.
      rewrite !map_map. apply map_ext. intros x.
      rewrite forget_qsubst, List.map_rev, forget_qexpand_lets_k,
              forget_qsubst_instance_ctx, Hpar, forget_qsubst_instance.
      reflexivity.
    + f_equal. cbn. f_equal.
      rewrite map_app, forget_qto_extended_list, Hcargs.
      f_equal. rewrite !map_map. apply map_ext. intros x. apply forget_qlift0.
Qed.

(** ** Fixpoint Unfolding, Constructor Checks, Projections, and [qiota_red] *)

Definition qfix_subst (l : list (qdef qterm)) : list qterm :=
  let fix aux n :=
    match n with
    | 0 => []
    | S n => qFix l n :: aux n
    end
  in aux #|l|.

Lemma qfix_subst_length l : #|qfix_subst l| = #|l|.
Proof.
  unfold qfix_subst. generalize #|l| as n. induction n; cbn; congruence.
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

Fixpoint qprojs (ind : inductive) (npars : nat) (u : Instance.t)
  (params : list qterm) (mults : list mult) (sorts : list Sort.t) (k : nat) : list qterm :=
  match k with
  | 0 => []
  | S k' =>
      let fm := match nth_error mults k' with Some m => m | None => MMany end in
      let s := match nth_error sorts k' with Some s => s | None => Sort.type0 end in
      qProj (mkProjection ind npars k') u params fm s (qRel 0)
      :: qprojs ind npars u params mults sorts k'
  end.

Lemma qprojs_length ind npars u params mults sorts k :
  #|qprojs ind npars u params mults sorts k| = k.
Proof. induction k; cbn; congruence. Qed.

Lemma forget_qprojs ind npars u params mults sorts k :
  List.map forget (qprojs ind npars u params mults sorts k) =
  projs ind npars u (List.map forget params) sorts k.
Proof.
  induction k as [| k' IH]; cbn; [reflexivity | f_equal; exact IH].
Qed.

Definition qiota_red (npar : nat) (p : qpredicate qterm) (args : list qterm)
  (br : qbranch qterm) : qterm :=
  qsubst0 (List.rev (List.skipn npar args))
    (qexpand_lets (qinst_case_branch_context p br) br.(qb_body)).

Lemma forget_qiota_red npar p args br :
  forget (qiota_red npar p args br) =
  iota_red npar (forget_predicate p) (List.map forget args) (forget_branch forget br).
Proof.
  unfold qiota_red, iota_red.
  rewrite forget_qsubst0, List.map_rev, skipn_map, forget_qexpand_lets,
          forget_qinst_case_branch_context.
  reflexivity.
Qed.

Definition qcontext_no_lets (Δ : qcontext) : bool :=
  forallb (fun d => match d.(qd_body) with None => true | Some _ => false end) Δ.

Definition context_no_lets (Δ : context) : bool :=
  forallb (fun d => match d.(decl_body) with None => true | Some _ => false end) Δ.

Lemma forget_qcontext_no_lets Δ :
  context_no_lets (forget_ctx Δ) = qcontext_no_lets Δ.
Proof.
  unfold forget_ctx.
  induction Δ as [| [na ρ s [b|] ty] Δ' IH]; cbn; auto.
Qed.

Lemma qcontext_no_lets_subst_ctx s k Δ :
  qcontext_no_lets Δ = true -> qcontext_no_lets (qsubst_ctx s k Δ) = true.
Proof.
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; cbn; intro H; try discriminate.
  - reflexivity.
  - apply IH. exact H.
Qed.

Lemma qcontext_no_lets_subst_instance u Δ :
  qcontext_no_lets Δ = true -> qcontext_no_lets (qsubst_instance_ctx u Δ) = true.
Proof.
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; cbn; intro H; try discriminate.
  - reflexivity.
  - apply IH. exact H.
Qed.

Lemma context_no_lets_assumption_context Δ :
  context_no_lets Δ = true -> assumption_context Δ.
Proof.
  induction Δ as [| [na [b|] ty s] Δ' IH]; cbn; intro H; try discriminate.
  - constructor.
  - constructor. exact (IH H).
Qed.
