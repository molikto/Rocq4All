(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Runtime Computational Erasure, Non-Interference, & Simulation

    Models the exact runtime erasure semantics of [mytt/src/erase.rs] directly on
    Phase 1.5 QTT-typed terms [qtyping Σ Μ Γ MMany t T], proving (zero [Admitted]):
    1. [qtyping_erase_no_zero_var]: Static non-interference — no [@0] variable of
       non-propositional sort ever occurs free in [qerase Σ Μ t].
    2. [qtyping_erase_subst_zero_invariant]: Substituting ANY two terms [u1], [u2]
       (e.g. ghost [@0] axioms) for a [@0] variable leaves the erased runtime
       program syntactically identical:
         [qerase Σ Μ (qsubst1 u1 k t) = qerase Σ Μ (qsubst1 u2 k t)].
    3. [qerase_no_zero_or_prop_const]: Erased [@0] axioms and [Prop]/[SProp] axioms
       never appear anywhere in [qerase Σ Μ t] (POPL 2027 Thm 6.1 + Phase 1.5).
    4. [qerase_subst_instance]: Universe instantiation is completely erased at runtime.
    5. Operational simulation theorems ([qerase_beta_sim], [qerase_zeta_sim],
       [qerase_proj_sim], [qerase_transp_zero_steps], [qerase_delta_sim],
       [eBox_never_steps], [ered1_never_unfolds_erased_const]):
       computational steps simulate cleanly in the erased machine [ered1] without
       ever inspecting [eBox] or unfolding a [@0]/[Prop] axiom. *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICEquality PCUICCumulativitySpec PCUICTyping.
From MetaRocq.QTT Require Export QTTMult QTTSyntax QTTTyping.

Set Default Goal Selector "!".

(** ** Erased Runtime Target Language ([eterm]) *)

#[warning="-register-all"] Inductive eterm : Type :=
| eBox
| eRel (n : nat)
| eLambda (body : eterm)
| eLetIn (val body : eterm)
| eApp (f u : eterm)
| eConst (c : kername)
| eConstruct (ind : inductive) (k : nat) (args : list eterm)
| eCase (ind : inductive) (c : eterm) (brs : list (nat * eterm))
| eProj (p : projection) (c : eterm)
| eFix (bodies : list eterm) (idx : nat).

Section ETermRect.
  Variable P : eterm -> Type.
  Hypothesis HBox : P eBox.
  Hypothesis HRel : forall n, P (eRel n).
  Hypothesis HLam : forall b, P b -> P (eLambda b).
  Hypothesis HLet : forall v b, P v -> P b -> P (eLetIn v b).
  Hypothesis HApp : forall f u, P f -> P u -> P (eApp f u).
  Hypothesis HConst : forall c, P (eConst c).
  Hypothesis HConstruct : forall ind k args, All P args -> P (eConstruct ind k args).
  Hypothesis HCase : forall ind c brs, P c -> All (fun br => P (snd br)) brs -> P (eCase ind c brs).
  Hypothesis HProj : forall p c, P c -> P (eProj p c).
  Hypothesis HFix : forall bodies idx, All P bodies -> P (eFix bodies idx).

  Fixpoint eterm_rect_all (e : eterm) : P e :=
    match e with
    | eBox => HBox
    | eRel n => HRel n
    | eLambda b => HLam b (eterm_rect_all b)
    | eLetIn v b => HLet v b (eterm_rect_all v) (eterm_rect_all b)
    | eApp f u => HApp f u (eterm_rect_all f) (eterm_rect_all u)
    | eConst c => HConst c
    | eConstruct ind k args =>
        HConstruct ind k args
          ((fix go l : All P l := match l with [] => All_nil | x :: xs => All_cons (eterm_rect_all x) (go xs) end) args)
    | eCase ind c brs =>
        HCase ind c brs (eterm_rect_all c)
          ((fix go l : All (fun br => P (snd br)) l := match l with [] => All_nil | br :: bs => All_cons (eterm_rect_all (snd br)) (go bs) end) brs)
    | eProj p c => HProj p c (eterm_rect_all c)
    | eFix bodies idx =>
        HFix bodies idx
          ((fix go l : All P l := match l with [] => All_nil | b :: bs => All_cons (eterm_rect_all b) (go bs) end) bodies)
    end.
End ETermRect.

Fixpoint elift (n k : nat) (e : eterm) : eterm :=
  match e with
  | eBox => eBox
  | eRel i => eRel (if Nat.leb k i then n + i else i)
  | eLambda b => eLambda (elift n (S k) b)
  | eLetIn v b => eLetIn (elift n k v) (elift n (S k) b)
  | eApp f u => eApp (elift n k f) (elift n k u)
  | eConst c => eConst c
  | eConstruct ind j args => eConstruct ind j (List.map (elift n k) args)
  | eCase ind c brs =>
      eCase ind (elift n k c) (List.map (fun br => (fst br, elift n (fst br + k) (snd br))) brs)
  | eProj p c => eProj p (elift n k c)
  | eFix bodies idx =>
      let k' := #|bodies| + k in
      eFix (List.map (elift n k') bodies) idx
  end.

Definition elift0 n e := elift n 0 e.

Fixpoint esubst (s : list eterm) (k : nat) (e : eterm) : eterm :=
  match e with
  | eBox => eBox
  | eRel n =>
      if Nat.leb k n then
        match nth_error s (n - k) with
        | Some b => elift0 k b
        | None => eRel (n - #|s|)
        end
      else eRel n
  | eLambda b => eLambda (esubst s (S k) b)
  | eLetIn v b => eLetIn (esubst s k v) (esubst s (S k) b)
  | eApp f u => eApp (esubst s k f) (esubst s k u)
  | eConst c => eConst c
  | eConstruct ind j args => eConstruct ind j (List.map (esubst s k) args)
  | eCase ind c brs =>
      eCase ind (esubst s k c) (List.map (fun br => (fst br, esubst s (fst br + k) (snd br))) brs)
  | eProj p c => eProj p (esubst s k c)
  | eFix bodies idx =>
      let k' := #|bodies| + k in
      eFix (List.map (esubst s k') bodies) idx
  end.

Definition esubst1 (u : eterm) (k : nat) (e : eterm) : eterm := esubst [u] k e.

(** [enoccur k e = true] iff de Bruijn variable [k] does not occur free in [e]. *)
Fixpoint enoccur (k : nat) (e : eterm) : bool :=
  match e with
  | eBox => true
  | eRel n => negb (Nat.eqb n k)
  | eLambda b => enoccur (S k) b
  | eLetIn v b => enoccur k v && enoccur (S k) b
  | eApp f u => enoccur k f && enoccur k u
  | eConst _ => true
  | eConstruct _ _ args => forallb (enoccur k) args
  | eCase _ c brs => enoccur k c && forallb (fun br => enoccur (fst br + k) (snd br)) brs
  | eProj _ c => enoccur k c
  | eFix bodies _ => forallb (enoccur (#|bodies| + k)) bodies
  end.

(** [euses_const c e = true] iff runtime constant [c] appears anywhere in [e]. *)
Fixpoint euses_const (c : kername) (e : eterm) : bool :=
  match e with
  | eBox | eRel _ => false
  | eLambda b => euses_const c b
  | eLetIn v b => euses_const c v || euses_const c b
  | eApp f u => euses_const c f || euses_const c u
  | eConst c' => eqb c c'
  | eConstruct _ _ args => existsb (euses_const c) args
  | eCase _ sc brs => euses_const c sc || existsb (fun br => euses_const c (snd br)) brs
  | eProj _ sc => euses_const c sc
  | eFix bodies _ => existsb (euses_const c) bodies
  end.

Lemma enoccur_esubst_irrel (e : eterm) :
  forall k v1 v2, enoccur k e = true -> esubst1 v1 k e = esubst1 v2 k e.
Proof.
  induction e using eterm_rect_all; intros k0 v1 v2 Hno; cbn in *;
    try reflexivity.
  - (* eRel *)
    destruct (Nat.leb k0 n) eqn:Hle; [| reflexivity].
    apply Nat.leb_le in Hle.
    destruct (Nat.eqb n k0) eqn:Heq; [discriminate |].
    apply Nat.eqb_neq in Heq.
    destruct (n - k0) eqn:Hsub; [lia |].
    destruct n0; reflexivity.
  - (* eLambda *) f_equal. apply IHe. exact Hno.
  - (* eLetIn *)
    apply Bool.andb_true_iff in Hno as [Hv Hb].
    f_equal; [apply IHe1; exact Hv | apply IHe2; exact Hb].
  - (* eApp *)
    apply Bool.andb_true_iff in Hno as [Hf Hu].
    f_equal; [apply IHe1; exact Hf | apply IHe2; exact Hu].
  - (* eConstruct *)
    f_equal. induction X; cbn in *; [reflexivity |].
    apply Bool.andb_true_iff in Hno as [Hx Hxs].
    f_equal; [apply p; exact Hx | apply IHX; exact Hxs].
  - (* eCase *)
    apply Bool.andb_true_iff in Hno as [Hc Hbrs].
    f_equal; [apply IHe; exact Hc |].
    induction X; cbn in *; [reflexivity |].
    apply Bool.andb_true_iff in Hbrs as [Hhd Htl].
    f_equal; [f_equal; apply p; exact Hhd | apply IHX; exact Htl].
  - (* eProj *) f_equal. apply IHe. exact Hno.
  - (* eFix *)
    f_equal.
    revert Hno. generalize (#|bodies| + k0) as kk. intros kk Hno.
    induction X; cbn in *; [reflexivity |].
    apply Bool.andb_true_iff in Hno as [Hhd Htl].
    f_equal; [apply p; exact Hhd | apply IHX; exact Htl].
Qed.

(** ** Phase 1.5 Erasure Map [qerase : global_env_ext -> qenv -> qterm -> eterm] *)

(** Erase constructor field arguments according to field multiplicities and
    propositional-sort flags: erased [@0] fields and propositional fields map to [eBox]. *)
Fixpoint erase_ctor_fields
  (er : qterm -> eterm) (ms : list mult) (props : list bool) (args : list qterm) : list eterm :=
  match args with
  | [] => []
  | a :: args' =>
      let ρ := match ms with m :: _ => m | [] => MMany end in
      let ms' := match ms with _ :: tl => tl | [] => [] end in
      let ip := match props with p :: _ => p | [] => false end in
      let props' := match props with _ :: tl => tl | [] => [] end in
      let ea := if mult_eqb ρ MZero || ip then eBox else er a in
      ea :: erase_ctor_fields er ms' props' args'
  end.

Fixpoint mask_ctor_fields (ms : list mult) (props : list bool) (eargs : list eterm) : list eterm :=
  match eargs with
  | [] => []
  | ea :: eargs' =>
      let ρ := match ms with m :: _ => m | [] => MMany end in
      let ms' := match ms with _ :: tl => tl | [] => [] end in
      let ip := match props with p :: _ => p | [] => false end in
      let props' := match props with _ :: tl => tl | [] => [] end in
      (if mult_eqb ρ MZero || ip then eBox else ea) :: mask_ctor_fields ms' props' eargs'
  end.

Lemma mask_ctor_fields_skip_map er skip ms props args :
  mask_ctor_fields ms props (skipn skip (List.map er args)) =
  erase_ctor_fields er ms props (skipn skip args).
Proof.
  rewrite skipn_map.
  generalize (skipn skip args) as l. intros l. clear skip args.
  induction l as [| a l' IH] in ms, props |- *; cbn; [reflexivity |].
  f_equal. apply IH.
Qed.

Definition lookup_ind_info (Σ : global_env) (ind : inductive)
  : option (mutual_inductive_body * one_inductive_body) :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl => Some (mdecl, idecl)
      | None => None
      end
  | _ => None
  end.

Definition ctor_field_is_prop (cdecl : constructor_body) : list bool :=
  List.map (fun d => Sort.is_propositional d.(decl_sort))
    (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end)
      (List.rev cdecl.(cstr_args))).

Fixpoint qerase (Σ : global_env_ext) (Μ : qenv) (t : qterm) : eterm :=
  match t with
  | qRel n => eRel n
  | qSort _ => eBox
  | qProd _ _ _ _ _ _ => eBox
  | qInd _ _ _ => eBox
  | qUp _ _ _ => eBox
  | qLambda _ _ _ sB _ _ body =>
      if Sort.is_propositional sB then eBox else eLambda (qerase Σ Μ body)
  | qLetIn _ ρ sB sT b _ body _ =>
      if Sort.is_propositional sT then eBox
      else
        let eb := if mult_eqb (eff_mode ρ sB) MZero then eBox else qerase Σ Μ b in
        eLetIn eb (qerase Σ Μ body)
  | qApp _ ρ sA sB _ _ f u =>
      if Sort.is_propositional sB then eBox
      else
        let eu := if mult_eqb (eff_mode ρ sA) MZero then eBox else qerase Σ Μ u in
        eApp (qerase Σ Μ f) eu
  | qConst c _ =>
      if mult_eqb (eff_mode (qenv_const_mult Μ c) (qenv_const_sort Μ c)) MZero
      then eBox else eConst c
  | qConstruct ind k _ args =>
      match lookup_ind_info Σ.1 ind with
      | Some (mdecl, idecl) =>
          if Sort.is_propositional idecl.(ind_sort) then eBox
          else
            let fprops := match nth_error idecl.(ind_ctors) k with
                          | Some cdecl => ctor_field_is_prop cdecl
                          | None => []
                          end in
            eConstruct ind k
              (mask_ctor_fields (qenv_ctor_mults Μ ind k) fprops
                (skipn (context_assumptions mdecl.(ind_params)) (List.map (qerase Σ Μ) args)))
      | None => eBox
      end
  | qCase ci p c brs =>
      if Sort.is_propositional p.(qpsort) then eBox
      else
        match lookup_ind_info Σ.1 ci.(ci_ind) with
        | Some (_, idecl) =>
            (* POPL 2027 Thm 6.1: singleton Prop/SProp elimination (e.g. transp on Eq)
               with a single 0-field branch erases directly to the branch body! *)
            if Sort.is_propositional idecl.(ind_sort) then
              match brs with
              | [br] =>
                  match br.(qb_ctx) with
                  | [] => qerase Σ Μ br.(qb_body)
                  | _ => eCase ci.(ci_ind) eBox
                           (List.map (fun b => (#|b.(qb_ctx)|, qerase Σ Μ b.(qb_body))) brs)
                  end
              | _ => eCase ci.(ci_ind) eBox
                       (List.map (fun b => (#|b.(qb_ctx)|, qerase Σ Μ b.(qb_body))) brs)
              end
            else
              eCase ci.(ci_ind) (qerase Σ Μ c)
                (List.map (fun b => (#|b.(qb_ctx)|, qerase Σ Μ b.(qb_body))) brs)
        | None => eBox
        end
  | qProj p _ _ fm s c =>
      if mult_eqb (eff_mode fm s) MZero then eBox else eProj p (qerase Σ Μ c)
  | qFix mfix idx =>
      match nth_error mfix idx with
      | Some decl =>
          if Sort.is_propositional decl.(qdef_sort) then eBox
          else eFix (List.map (fun d => if Sort.is_propositional d.(qdef_sort) then eBox
                                        else qerase Σ Μ d.(qdef_body)) mfix) idx
      | None => eBox
      end
  end.

Lemma qerase_fix_nonprop_eq Σ Μ mfix idx decl :
  nth_error mfix idx = Some decl ->
  Sort.is_propositional decl.(qdef_sort) = false ->
  qerase Σ Μ (qFix mfix idx) =
  eFix (List.map (fun d => if Sort.is_propositional d.(qdef_sort) then eBox
                           else qerase Σ Μ d.(qdef_body)) mfix) idx.
Proof.
  intros Hnth Hsort. cbn [qerase]. rewrite Hnth, Hsort. reflexivity.
Qed.

(** ** Basic Commutation Properties of [qerase] *)

Lemma erase_ctor_fields_ext f g ms ps args :
  (forall a, In a args -> f a = g a) ->
  erase_ctor_fields f ms ps args = erase_ctor_fields g ms ps args.
Proof.
  revert ms ps.
  induction args as [| a args' IH]; intros ms ps Hfg; cbn; [reflexivity |].
  f_equal.
  - match goal with |- context[if ?c then _ else _] => destruct c end; [reflexivity | apply Hfg; left; reflexivity].
  - apply IH. intros x Hx. apply Hfg; right; exact Hx.
Qed.

Lemma erase_ctor_fields_map f g ms ps args :
  erase_ctor_fields f ms ps (List.map g args) = erase_ctor_fields (fun x => f (g x)) ms ps args.
Proof.
  revert ms ps.
  induction args as [| a args' IH]; intros ms ps; cbn; [reflexivity |].
  f_equal. apply IH.
Qed.

Lemma skipn_In {A : Type} n (l : list A) x : In x (skipn n l) -> In x l.
Proof.
  revert l. induction n as [| n IH]; intros [| y ys] Hin; cbn in *; try exact Hin.
  right. exact (IH ys Hin).
Qed.

(** Universe instantiation has ZERO runtime effect: [qerase] is completely invariant under it. *)
Theorem qerase_subst_instance Σ Μ (t : qterm) :
  forall u, qerase Σ Μ (qsubst_instance u t) = qerase Σ Μ t.
Proof.
  induction t using qterm_rect_all; intros u0; cbn;
    try reflexivity.
  - (* qLambda *)
    destruct sB; cbn; [reflexivity | reflexivity | f_equal; apply IHt3].
  - (* qLetIn *)
    destruct sT; cbn; [reflexivity | reflexivity |].
    rewrite eff_mode_subst_instance.
    f_equal; [destruct (mult_eqb (eff_mode ρ sB) MZero); [reflexivity | apply IHt1] | apply IHt3].
  - (* qApp *)
    destruct sB; cbn; [reflexivity | reflexivity |].
    rewrite eff_mode_subst_instance.
    f_equal; [apply IHt3 | destruct (mult_eqb (eff_mode ρ sA) MZero); [reflexivity | apply IHt4]].
  - (* qConstruct *)
    destruct (lookup_ind_info Σ.1 ind) as [[mdecl idecl]|]; [| reflexivity].
    destruct (Sort.is_propositional idecl.(ind_sort)); [reflexivity |].
    rewrite !mask_ctor_fields_skip_map.
    f_equal. rewrite skipn_map, erase_ctor_fields_map.
    apply erase_ctor_fields_ext.
    intros a Ha.
    assert (Hin : In a args) by (eapply skipn_In; eassumption).
    clear Ha. induction X; inversion Hin; subst; [apply p | apply IHX; assumption].
  - (* qCase *)
    destruct p.(qpsort) eqn:Hps; cbn; [reflexivity | reflexivity |].
    destruct (lookup_ind_info Σ.1 ci.(ci_ind)) as [[mdecl idecl]|]; [| reflexivity].
    assert (Hmap : List.map (fun b => (#|b.(qb_ctx)|, qerase Σ Μ (qsubst_instance u0 b.(qb_body)))) brs =
                   List.map (fun b => (#|b.(qb_ctx)|, qerase Σ Μ b.(qb_body))) brs).
    { clear -X2. induction X2; cbn; [reflexivity | f_equal; [f_equal; apply (snd p) | apply IHX2]]. }
    destruct (Sort.is_propositional idecl.(ind_sort)).
    + destruct brs as [| br [| br2 brs']]; cbn in *.
      * reflexivity.
      * inversion X2 as [| ? ? Hbr _]; subst.
        destruct br.(qb_ctx) as [| d ds]; cbn.
        -- apply (snd Hbr).
        -- f_equal. f_equal. f_equal. apply (snd Hbr).
      * f_equal. rewrite map_map. exact Hmap.
    + f_equal; [apply IHt0 | rewrite map_map; exact Hmap].
  - (* qProj *)
    rewrite eff_mode_subst_instance.
    destruct (mult_eqb (eff_mode fm s) MZero); [reflexivity | f_equal; apply IHt].
  - (* qFix *)
    rewrite nth_error_map.
    destruct (nth_error mfix idx) as [decl|]; [| reflexivity].
    cbn. destruct decl.(qdef_sort); cbn; [reflexivity | reflexivity |].
    f_equal. rewrite map_map.
    induction X; cbn; [reflexivity |].
    f_equal; [| apply IHX].
    destruct p as [_ Hbd].
    destruct x.(qdef_sort); cbn; [reflexivity | reflexivity | apply Hbd].
Qed.

Lemma qerase_qlift Σ Μ (t : qterm) :
  forall n k, qerase Σ Μ (qlift n k t) = elift n k (qerase Σ Μ t).
Proof.
  induction t using qterm_rect_all; intros n0 k0; cbn;
    try reflexivity.
  - (* qLambda *)
    destruct (Sort.is_propositional sB); cbn; [reflexivity | f_equal; apply IHt3].
  - (* qLetIn *)
    destruct (Sort.is_propositional sT); cbn; [reflexivity |].
    f_equal; [destruct (mult_eqb (eff_mode ρ sB) MZero); cbn; [reflexivity | apply IHt1] | apply IHt3].
  - (* qApp *)
    destruct (Sort.is_propositional sB); cbn; [reflexivity |].
    f_equal; [apply IHt3 | destruct (mult_eqb (eff_mode ρ sA) MZero); cbn; [reflexivity | apply IHt4]].
  - (* qConst *)
    destruct (mult_eqb _ MZero); reflexivity.
  - (* qConstruct *)
    destruct (lookup_ind_info Σ.1 ind) as [[mdecl idecl]|]; [| reflexivity].
    destruct (Sort.is_propositional idecl.(ind_sort)); [reflexivity |].
    rewrite !mask_ctor_fields_skip_map.
    cbn. f_equal.
    rewrite skipn_map, erase_ctor_fields_map.
    generalize (qenv_ctor_mults Μ ind k).
    generalize (match nth_error idecl.(ind_ctors) k with Some cdecl => ctor_field_is_prop cdecl | None => [] end).
    assert (Hskip : All (fun x => forall n1 k1, qerase Σ Μ (qlift n1 k1 x) = elift n1 k1 (qerase Σ Μ x))
                        (skipn (context_assumptions mdecl.(ind_params)) args)).
    { apply All_skipn. exact X. }
    clear X.
    induction Hskip; intros ps ms; cbn; [reflexivity |].
    f_equal.
    + match goal with |- context[if ?c then _ else _] => destruct c end; cbn; [reflexivity | apply p].
    + apply IHHskip.
  - (* qCase *)
    destruct (Sort.is_propositional p.(qpsort)); [reflexivity |].
    destruct (lookup_ind_info Σ.1 ci.(ci_ind)) as [[mdecl idecl]|]; [| reflexivity].
    assert (Hmap : List.map (fun b => (#|b.(qb_ctx)|, qerase Σ Μ (qlift n0 (#|b.(qb_ctx)| + k0) b.(qb_body)))) brs =
                   List.map (fun b => (#|b.(qb_ctx)|, elift n0 (#|b.(qb_ctx)| + k0) (qerase Σ Μ b.(qb_body)))) brs).
    { clear -X2. induction X2; cbn; [reflexivity | f_equal; [f_equal; apply (snd p) | apply IHX2]]. }
    destruct (Sort.is_propositional idecl.(ind_sort)).
    + destruct brs as [| br [| br2 brs']]; cbn in *.
      * reflexivity.
      * inversion X2 as [| ? ? Hbr _]; subst.
        destruct br.(qb_ctx) as [| d ds]; cbn.
        -- apply (snd Hbr).
        -- f_equal. f_equal. f_equal. apply (snd Hbr).
      * cbn. f_equal. rewrite !map_map. exact Hmap.
    + cbn. f_equal; [apply IHt0 | rewrite !map_map; exact Hmap].
  - (* qProj *)
    destruct (mult_eqb (eff_mode fm s) MZero); cbn; [reflexivity | f_equal; apply IHt].
  - (* qFix *)
    rewrite nth_error_map.
    destruct (nth_error mfix idx) as [decl|]; [| reflexivity].
    cbn. destruct (Sort.is_propositional decl.(qdef_sort)); [reflexivity |].
    cbn. f_equal. rewrite !map_map, length_map.
    generalize (#|mfix| + k0) as kk. intros kk.
    induction X; cbn; [reflexivity |].
    f_equal; [| apply IHX].
    destruct p as [_ Hbd].
    destruct (Sort.is_propositional x.(qdef_sort)); cbn; [reflexivity | apply Hbd].
Qed.

Lemma qerase_qsubst Σ Μ (t : qterm) :
  forall s k, qerase Σ Μ (qsubst s k t) = esubst (List.map (qerase Σ Μ) s) k (qerase Σ Μ t).
Proof.
  induction t using qterm_rect_all; intros s0 k0; cbn;
    try reflexivity.
  - (* qRel *)
    destruct (Nat.leb k0 n); [| reflexivity].
    rewrite nth_error_map, length_map.
    destruct (nth_error s0 (n - k0)); cbn; [apply qerase_qlift | reflexivity].
  - (* qLambda *)
    destruct (Sort.is_propositional sB); cbn; [reflexivity | f_equal; apply IHt3].
  - (* qLetIn *)
    destruct (Sort.is_propositional sT); cbn; [reflexivity |].
    f_equal; [destruct (mult_eqb (eff_mode ρ sB) MZero); cbn; [reflexivity | apply IHt1] | apply IHt3].
  - (* qApp *)
    destruct (Sort.is_propositional sB); cbn; [reflexivity |].
    f_equal; [apply IHt3 | destruct (mult_eqb (eff_mode ρ sA) MZero); cbn; [reflexivity | apply IHt4]].
  - (* qConst *)
    destruct (mult_eqb _ MZero); reflexivity.
  - (* qConstruct *)
    destruct (lookup_ind_info Σ.1 ind) as [[mdecl idecl]|]; [| reflexivity].
    destruct (Sort.is_propositional idecl.(ind_sort)); [reflexivity |].
    rewrite !mask_ctor_fields_skip_map.
    cbn. f_equal.
    rewrite skipn_map, erase_ctor_fields_map.
    generalize (qenv_ctor_mults Μ ind k).
    generalize (match nth_error idecl.(ind_ctors) k with Some cdecl => ctor_field_is_prop cdecl | None => [] end).
    assert (Hskip : All (fun x => forall s1 k1, qerase Σ Μ (qsubst s1 k1 x) = esubst (List.map (qerase Σ Μ) s1) k1 (qerase Σ Μ x))
                        (skipn (context_assumptions mdecl.(ind_params)) args)).
    { apply All_skipn. exact X. }
    clear X.
    induction Hskip; intros ps ms; cbn; [reflexivity |].
    f_equal.
    + match goal with |- context[if ?c then _ else _] => destruct c end; cbn; [reflexivity | apply p].
    + apply IHHskip.
  - (* qCase *)
    destruct (Sort.is_propositional p.(qpsort)); [reflexivity |].
    destruct (lookup_ind_info Σ.1 ci.(ci_ind)) as [[mdecl idecl]|]; [| reflexivity].
    assert (Hmap : List.map (fun b => (#|b.(qb_ctx)|, qerase Σ Μ (qsubst s0 (#|b.(qb_ctx)| + k0) b.(qb_body)))) brs =
                   List.map (fun b => (#|b.(qb_ctx)|, esubst (List.map (qerase Σ Μ) s0) (#|b.(qb_ctx)| + k0) (qerase Σ Μ b.(qb_body)))) brs).
    { clear -X2. induction X2; cbn; [reflexivity | f_equal; [f_equal; apply (snd p) | apply IHX2]]. }
    destruct (Sort.is_propositional idecl.(ind_sort)).
    + destruct brs as [| br [| br2 brs']]; cbn in *.
      * reflexivity.
      * inversion X2 as [| ? ? Hbr _]; subst.
        destruct br.(qb_ctx) as [| d ds]; cbn.
        -- apply (snd Hbr).
        -- f_equal. f_equal. f_equal. apply (snd Hbr).
      * cbn. f_equal. rewrite !map_map. exact Hmap.
    + cbn. f_equal; [apply IHt0 | rewrite !map_map; exact Hmap].
  - (* qProj *)
    destruct (mult_eqb (eff_mode fm s) MZero); cbn; [reflexivity | f_equal; apply IHt].
  - (* qFix *)
    rewrite nth_error_map.
    destruct (nth_error mfix idx) as [decl|]; [| reflexivity].
    cbn. destruct (Sort.is_propositional decl.(qdef_sort)); [reflexivity |].
    cbn. f_equal. rewrite !map_map, length_map.
    generalize (#|mfix| + k0) as kk. intros kk.
    induction X; cbn; [reflexivity |].
    f_equal; [| apply IHX].
    destruct p as [_ Hbd].
    destruct (Sort.is_propositional x.(qdef_sort)); cbn; [reflexivity | apply Hbd].
Qed.

(** ** Theorem 4: Erased-Axiom & Prop-Axiom Independence (POPL 2027 Thm 6.1 + Phase 1.5)

    NO [@0] constant/axiom and NO [Prop]/[SProp] constant/axiom ever appears
    anywhere in [qerase Σ Μ t]! *)

Lemma erase_ctor_fields_no_const f c ms ps args :
  (forall a, In a args -> euses_const c (f a) = false) ->
  existsb (euses_const c) (erase_ctor_fields f ms ps args) = false.
Proof.
  revert ms ps.
  induction args as [| a args' IH]; intros ms ps H; cbn; [reflexivity |].
  apply Bool.orb_false_iff. split.
  - match goal with |- context[if ?c then _ else _] => destruct c end; [reflexivity | apply H; left; reflexivity].
  - apply IH. intros x Hx. apply H; right; exact Hx.
Qed.

Theorem qerase_no_zero_or_prop_const Σ Μ c (t : qterm) :
  (qenv_const_mult Μ c = MZero \/ Sort.is_propositional (qenv_const_sort Μ c) = true) ->
  euses_const c (qerase Σ Μ t) = false.
Proof.
  intros Hc.
  induction t using qterm_rect_all; cbn;
    try reflexivity.
  - (* qLambda *) destruct (Sort.is_propositional sB); [reflexivity | exact IHt3].
  - (* qLetIn *)
    destruct (Sort.is_propositional sT); [reflexivity |].
    apply Bool.orb_false_iff. split; [| exact IHt3].
    destruct (mult_eqb _ MZero); [reflexivity | exact IHt1].
  - (* qApp *)
    destruct (Sort.is_propositional sB); [reflexivity |].
    apply Bool.orb_false_iff. split; [exact IHt3 |].
    destruct (mult_eqb _ MZero); [reflexivity | exact IHt4].
  - (* qConst *)
    destruct (mult_eqb (eff_mode (qenv_const_mult Μ k) (qenv_const_sort Μ k)) MZero) eqn:He;
      [reflexivity |].
    cbn.
    destruct (eqb c k) eqn:Hck; [| reflexivity].
    apply eqb_eq in Hck. subst k.
    destruct Hc as [Hm | Hp].
    + rewrite Hm, eff_mode_zero in He. discriminate.
    + rewrite (eff_mode_prop _ _ Hp) in He. discriminate.
  - (* qConstruct *)
    destruct (lookup_ind_info Σ.1 ind) as [[mdecl idecl]|]; [| reflexivity].
    destruct (Sort.is_propositional idecl.(ind_sort)); [reflexivity |].
    rewrite mask_ctor_fields_skip_map.
    cbn. apply erase_ctor_fields_no_const.
    intros a Ha. assert (Hin : In a args) by (eapply skipn_In; eassumption).
    clear Ha. induction X; inversion Hin; subst; [exact p | apply IHX; assumption].
  - (* qCase *)
    destruct (Sort.is_propositional p.(qpsort)); [reflexivity |].
    destruct (lookup_ind_info Σ.1 ci.(ci_ind)) as [[mdecl idecl]|]; [| reflexivity].
    assert (Hbrs_no : existsb (fun br : nat * eterm => euses_const c (snd br))
                        (List.map (fun b => (#|b.(qb_ctx)|, qerase Σ Μ b.(qb_body))) brs) = false).
    { clear -X2. induction X2; cbn; [reflexivity | apply Bool.orb_false_iff; split; [exact (snd p) | exact IHX2]]. }
    destruct (Sort.is_propositional idecl.(ind_sort)).
    + destruct brs as [| br [| br2 brs']]; cbn in *.
      * reflexivity.
      * inversion X2 as [| ? ? Hbr _]; subst.
        destruct br.(qb_ctx); cbn; [exact (snd Hbr) | rewrite Bool.orb_false_r; exact (snd Hbr)].
      * exact Hbrs_no.
    + cbn. apply Bool.orb_false_iff. split; [exact IHt0 | exact Hbrs_no].
  - (* qProj *)
    destruct (mult_eqb _ MZero); [reflexivity | exact IHt].
  - (* qFix *)
    destruct (nth_error mfix idx) as [decl|]; [| reflexivity].
    destruct (Sort.is_propositional decl.(qdef_sort)); [reflexivity |].
    cbn. induction X; cbn; [reflexivity |].
    destruct p as [_ Hbd].
    apply Bool.orb_false_iff; split; [| exact IHX].
    destruct (Sort.is_propositional x.(qdef_sort)); [reflexivity | exact Hbd].
Qed.

(** ** Theorem 5: Static Non-Interference & Substitution Invariance for [@0] Variables *)

Section StaticNonInterference.
  Context `{cf : checker_flags} {gc : GuardChecker}.

  Lemma lookup_ind_info_declared Σ ind mdecl idecl :
    NoDup (List.map fst Σ.(declarations)) ->
    declared_inductive Σ ind mdecl idecl ->
    lookup_ind_info Σ ind = Some (mdecl, idecl).
  Proof.
    intros Hnd [H1 H2]. unfold lookup_ind_info.
    rewrite (lookup_env_In_nodup Σ _ _ Hnd H1), H2. reflexivity.
  Qed.

  Lemma is_prop_subst_instance_sort u s :
    Sort.is_propositional (subst_instance_sort u s) = Sort.is_propositional s.
  Proof.
    destruct s; reflexivity.
  Qed.

  Lemma ctor_field_is_prop_subst_instance u (Δ : context) :
    List.map (fun d => Sort.is_propositional d.(decl_sort))
      (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end)
        (List.rev (subst_instance u Δ))) =
    List.map (fun d => Sort.is_propositional d.(decl_sort))
      (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end)
        (List.rev Δ)).
  Proof.
    change (subst_instance u Δ) with (List.map (map_decl_su (subst_instance_sort u) (subst_instance_constr u)) Δ).
    rewrite <- List.map_rev.
    assert (H : forall Γ : context,
      List.map (fun d => Sort.is_propositional d.(decl_sort))
        (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end)
          (List.map (map_decl_su (subst_instance_sort u) (subst_instance_constr u)) Γ)) =
      List.map (fun d => Sort.is_propositional d.(decl_sort))
        (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Γ)).
    { induction Γ as [| [na [b|] ty s] tl IH]; cbn; [reflexivity | exact IH |].
      f_equal; [apply is_prop_subst_instance_sort | exact IH]. }
    apply H.
  Qed.

  Lemma qcontext_assumptions_mapi_rec_qsubst_decl s Δ k :
    qcontext_assumptions (mapi_rec (fun k' decl => qsubst_decl s (k' + 0) decl) Δ k) =
    qcontext_assumptions Δ.
  Proof.
    revert k. induction Δ as [| [? ? ? [?|] ?] tl IH]; intros k; cbn; auto.
    f_equal. apply IH.
  Qed.

  Lemma qctx_mults_mapi_rec_qsubst_decl s (f : nat -> nat) (Δ : qcontext) k :
    List.map qd_mult
      (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end)
        (mapi_rec (fun k' decl => qsubst_decl s (f k') decl) Δ k)) =
    List.map qd_mult
      (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δ).
  Proof.
    revert k. induction Δ as [| [? ? ? [?|] ?] tl IH]; intros k; cbn; auto.
    f_equal. apply IH.
  Qed.

  Lemma qctx_is_prop_mapi_rec_qsubst_decl s (f : nat -> nat) (Δ : qcontext) k :
    List.map (fun d => Sort.is_propositional d.(qd_sort))
      (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end)
        (mapi_rec (fun k' decl => qsubst_decl s (f k') decl) Δ k)) =
    List.map (fun d => Sort.is_propositional d.(qd_sort))
      (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δ).
  Proof.
    revert k. induction Δ as [| [? ? ? [?|] ?] tl IH]; intros k; cbn; auto.
    f_equal. apply IH.
  Qed.

  Lemma qctx_mults_rev_subst_instance u (Δ : qcontext) :
    List.map qd_mult
      (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end)
        (List.rev (qsubst_instance_ctx u Δ))) =
    qctx_assumption_mults Δ.
  Proof.
    unfold qctx_assumption_mults, qsubst_instance_ctx.
    rewrite <- List.map_rev.
    assert (Hrev : forall l : qcontext,
      List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) (List.rev l)) =
      List.rev (List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) l))).
    { induction l as [| [? ? ? [?|] ?] tl IH]; cbn; [reflexivity | |].
      - rewrite filter_app, map_app; cbn. rewrite app_nil_r. exact IH.
      - rewrite filter_app, map_app; cbn. rewrite IH. reflexivity. }
    rewrite <- Hrev.
    generalize (List.rev Δ) as l. intros l.
    induction l as [| [? ? ? [?|] ?] tl IH]; cbn; [reflexivity | exact IH | f_equal; exact IH].
  Qed.

  Lemma qctx_is_prop_rev_subst_instance u (Δ : qcontext) :
    List.map (fun d => Sort.is_propositional d.(qd_sort))
      (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end)
        (List.rev (qsubst_instance_ctx u Δ))) =
    List.map (fun d => Sort.is_propositional d.(decl_sort))
      (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end)
        (List.rev (forget_ctx Δ))).
  Proof.
    unfold qsubst_instance_ctx, forget_ctx.
    rewrite <- !List.map_rev.
    generalize (List.rev Δ) as l. intros l.
    induction l as [| [? ? ? [?|] ?] tl IH]; cbn; [reflexivity | exact IH |].
    f_equal; [apply is_prop_subst_instance_sort | exact IH].
  Qed.

  Lemma qctx_inst_skipn_ctor {P : mult -> qcontext -> qterm -> qterm -> Type}
    {Γ σ params_n args} {Δp Δf : qcontext} :
    qcontext_assumptions Δp = params_n ->
    qctx_inst P Γ σ args (Δp ++ Δf) ->
    exists Δf' : qcontext,
      (List.map qd_mult
         (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf') =
       List.map qd_mult
         (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf)) /\
      (List.map (fun d => Sort.is_propositional d.(qd_sort))
         (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf') =
       List.map (fun d => Sort.is_propositional d.(qd_sort))
         (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf)) /\
      inhabited (qctx_inst P Γ σ (skipn params_n args) Δf').
  Proof.
    remember #|Δp| as len eqn:Hlen_dp.
    revert Δp params_n args Δf Hlen_dp.
    induction len as [| len IH]; intros [| [na ρ s [b|] ty] Δp'] params_n args Δf Hlen_dp Hlen Hinst;
      cbn in *; try discriminate.
    - subst params_n. cbn in *. exists Δf. split; [reflexivity | split; [reflexivity | exact (inhabits Hinst)]].
    - injection Hlen_dp as Hlen_dp.
      inversion Hinst as [| | ? ? ? ? ? ? ? Hrest]; subst.
      unfold qsubst_telescope in Hrest. rewrite mapi_app in Hrest.
      destruct (IH (mapi (fun k' decl => qsubst_decl [b] (k' + 0) decl) Δp')
                  (qcontext_assumptions Δp') args
                  (mapi (fun n x => qsubst_decl [b] (#|Δp'| + n + 0) x) Δf))
        as [Δf' [Hmults [Hprops Hout]]]; [| | exact Hrest |].
      + rewrite mapi_length. reflexivity.
      + unfold mapi. apply qcontext_assumptions_mapi_rec_qsubst_decl.
      + exists Δf'. split; [| split; [| exact Hout]].
        * rewrite Hmults. unfold mapi. apply qctx_mults_mapi_rec_qsubst_decl.
        * rewrite Hprops. unfold mapi. apply qctx_is_prop_mapi_rec_qsubst_decl.
    - injection Hlen_dp as Hlen_dp.
      destruct params_n as [| pn]; [discriminate |].
      injection Hlen as Hlen. cbn in Hinst.
      inversion Hinst as [| ? ? ? ? i inst ? Hi Hrest |]; subst.
      unfold qsubst_telescope in Hrest. rewrite mapi_app in Hrest.
      destruct (IH (mapi (fun k' decl => qsubst_decl [i] (k' + 0) decl) Δp')
                  (qcontext_assumptions Δp') inst
                  (mapi (fun n x => qsubst_decl [i] (#|Δp'| + n + 0) x) Δf))
        as [Δf' [Hmults [Hprops Hout]]]; [| | exact Hrest |].
      + rewrite mapi_length. reflexivity.
      + unfold mapi. apply qcontext_assumptions_mapi_rec_qsubst_decl.
      + exists Δf'. split; [| split; [| exact Hout]].
        * rewrite Hmults. unfold mapi. apply qctx_mults_mapi_rec_qsubst_decl.
        * rewrite Hprops. unfold mapi. apply qctx_is_prop_mapi_rec_qsubst_decl.
  Qed.

  Lemma erase_ctor_fields_enoccur {Σ Μ Γ args Δf k} :
    qctx_inst (fun m Γ' x _ => m = MMany -> enoccur k (qerase Σ Μ x) = true)
      Γ MMany args Δf ->
    forallb (enoccur k)
      (erase_ctor_fields (qerase Σ Μ)
        (List.map qd_mult
          (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf))
        (List.map (fun d => Sort.is_propositional d.(qd_sort))
          (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Δf))
        args) = true.
  Proof.
    induction 1 as [| na ρ s t i inst Δ Hi Hrest IH | na ρ s b t inst Δ Hrest IH]; cbn.
    - reflexivity.
    - apply Bool.andb_true_iff. split.
      + destruct (mult_eqb ρ MZero || Sort.is_propositional s) eqn:He; [reflexivity |].
        apply Bool.orb_false_iff in He as [Hρ Hs].
        apply Hi.
        destruct ρ; [discriminate |].
        rewrite mult_mul_many_l.
        apply eff_mode_type. exact Hs.
      + unfold qsubst_telescope, mapi in IH.
        rewrite (qctx_mults_mapi_rec_qsubst_decl [i] (fun k' => k' + 0) Δ 0) in IH.
        rewrite (qctx_is_prop_mapi_rec_qsubst_decl [i] (fun k' => k' + 0) Δ 0) in IH.
        exact IH.
    - unfold qsubst_telescope, mapi in IH.
      rewrite (qctx_mults_mapi_rec_qsubst_decl [b] (fun k' => k' + 0) Δ 0) in IH.
      rewrite (qctx_is_prop_mapi_rec_qsubst_decl [b] (fun k' => k' + 0) Δ 0) in IH.
      exact IH.
  Qed.

  Lemma qinst_case_context_length params puinst ctx :
    #|qinst_case_context params puinst ctx| = #|ctx|.
  Proof.
    unfold qinst_case_context.
    now rewrite qsubst_ctx_length, qsubst_instance_ctx_length.
  Qed.

  Lemma qcase_branch_ctx_length_eq (ci : case_info) mdecl idecl qmdecl qidecl p br qptm i qcdecl :
    qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl) ->
    #|(qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm i qcdecl).1| = #|br.(qb_ctx)|.
  Proof.
    intros Heq.
    unfold qcase_branch_type, qcase_branch_type_gen; cbn [fst].
    change (qcase_branch_context_gen ci.(ci_ind) qmdecl p.(qpparams) p.(qpuinst) (qforget_types br.(qb_ctx)) qcdecl)
      with (qcase_branch_context ci.(ci_ind) qmdecl p (qforget_types br.(qb_ctx)) qcdecl).
    rewrite (qcase_branch_context_eq _ _ _ _ _ Heq).
    apply qinst_case_context_length.
  Qed.

  Lemma nth_error_app_ge_len {A : Type} (l1 l2 : list A) n :
    nth_error (l1 ++ l2) (#|l1| + n) = nth_error l2 n.
  Proof.
    rewrite nth_error_app2; [| lia].
    replace (#|l1| + n - #|l1|) with n by lia.
    reflexivity.
  Qed.

  Lemma qfix_context_length mfix : #|qfix_context mfix| = #|mfix|.
  Proof.
    unfold qfix_context. rewrite List.length_rev, mapi_length. reflexivity.
  Qed.

  (** ** MAIN STATIC NON-INTERFERENCE THEOREM:
      In any runtime-typed term [qtyping Σ Μ Γ MMany t T], NO [@0] variable of
      non-propositional sort ever occurs free in the erased runtime term [qerase Σ Μ t]! *)
  Theorem qtyping_erase_no_zero_var {Σ Μ Γ σ t T} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qtyping Σ Μ Γ σ t T ->
    σ = MMany ->
    forall k decl,
      nth_error Γ k = Some decl ->
      decl.(qd_mult) = MZero ->
      Sort.is_propositional decl.(qd_sort) = false ->
      enoccur k (qerase Σ Μ t) = true.
  Proof.
    intros Hnd.
    revert Γ σ t T.
    fix IH 5.
    intros Γ0 σ0 t0 T0 H Hsig k0 decl0 Hnth0 Hm0 Hsort0.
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
    ]; subst σ; cbn.
    - (* qtype_Rel *)
      destruct (Nat.eqb n k0) eqn:Heq; [| reflexivity].
      apply Nat.eqb_eq in Heq. subst n.
      rewrite Hnth0 in Hnth. injection Hnth as <-.
      rewrite Hm0 in Hml. exfalso. eapply eff_mode_le_zero_absurd; eassumption.
    - (* qtype_Sort *) reflexivity.
    - (* qtype_Prod *) reflexivity.
    - (* qtype_Lambda *)
      destruct (Sort.is_propositional s2) eqn:Hs2; [reflexivity |].
      eapply IH; [exact Ht | apply eff_mode_type; exact Hs2 | cbn; exact Hnth0 | exact Hm0 | exact Hsort0].
    - (* qtype_LetIn *)
      destruct (Sort.is_propositional sA) eqn:HsA; [reflexivity |].
      apply Bool.andb_true_iff. split.
      + destruct (mult_eqb (eff_mode ρ s) MZero) eqn:He; [reflexivity |].
        eapply IH; [exact Hb | | exact Hnth0 | exact Hm0 | exact Hsort0].
        rewrite (eff_mode_type MMany sA HsA), mult_mul_many_l.
        destruct (eff_mode ρ s); [discriminate | reflexivity].
      + eapply IH; [exact Ht | apply eff_mode_type; exact HsA | cbn; exact Hnth0 | exact Hm0 | exact Hsort0].
    - (* qtype_App *)
      destruct (Sort.is_propositional sB) eqn:HsB; [reflexivity |].
      apply Bool.andb_true_iff. split.
      + eapply IH; [exact Ht | apply eff_mode_type; exact HsB | exact Hnth0 | exact Hm0 | exact Hsort0].
      + destruct (mult_eqb (eff_mode ρ sA) MZero) eqn:He; [reflexivity |].
        eapply IH; [exact Hu | | exact Hnth0 | exact Hm0 | exact Hsort0].
        rewrite (eff_mode_type MMany sB HsB), mult_mul_many_l.
        destruct (eff_mode ρ sA); [discriminate | reflexivity].
    - (* qtype_Const *)
      destruct (mult_eqb _ MZero); reflexivity.
    - (* qtype_Ind *) reflexivity.
    - (* qtype_Construct *)
      pose proof Hdc.(qdc_ind).(qdi_pcuic) as Hdecl_ind.
      pose proof Hdc.(qdc_cdecl) as Hnth_ctor.
      cbn in Hdecl_ind, Hnth_ctor.
      rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdecl_ind).
      destruct (Sort.is_propositional idecl.(ind_sort)) eqn:His; [reflexivity |].
      rewrite Hnth_ctor, mask_ctor_fields_skip_map. cbn.
      unfold qcstr_telescope in Hargs.
      rewrite List.rev_app_distr in Hargs.
      assert (Hpar_len : qcontext_assumptions (List.rev (qsubst_instance_ctx u qmdecl.(qind_params))) =
                         context_assumptions mdecl.(ind_params)).
      { rewrite <- forget_qcontext_assumptions, forget_ctx_rev, forget_qsubst_instance_ctx,
                Hdc.(qdc_ind).(qdi_params_forget), context_assumptions_rev, context_assumptions_subst_instance.
        reflexivity. }
      assert (Hmode_ind : eff_mode MMany (subst_instance_sort u idecl.(ind_sort)) = MMany).
      { rewrite eff_mode_subst_instance. apply eff_mode_type. exact His. }
      unfold ind_sort_u in Hargs.
      rewrite Hmode_ind in Hargs.
      assert (Hargs_no :
        qctx_inst (fun m Γ' x _ => m = MMany -> enoccur k0 (qerase Σ Μ x) = true)
          Γ MMany args
          (List.rev (qsubst_instance_ctx u qmdecl.(qind_params)) ++ List.rev (qsubst_instance_ctx u qcdecl.(qcstr_args)))).
      { clear -IH Hargs Hnth0 Hm0 Hsort0.
        induction Hargs; constructor; [| exact IHHargs | exact IHHargs].
        intros Hm. exact (IH _ _ _ _ p Hm k0 decl0 Hnth0 Hm0 Hsort0). }
      destruct (qctx_inst_skipn_ctor Hpar_len Hargs_no) as [Δf' [Hmults [Hprops [Hfield_inst]]]].
      rewrite (qdeclared_constructor_mults Hdc).
      unfold ctor_field_is_prop.
      rewrite <- Hdc.(qdc_args_forget).
      rewrite <- (qctx_mults_rev_subst_instance u qcdecl.(qcstr_args)), <- Hmults.
      rewrite <- (qctx_is_prop_rev_subst_instance u qcdecl.(qcstr_args)), <- Hprops.
      exact (erase_ctor_fields_enoccur Hfield_inst).
    - (* qtype_Case *)
      destruct (Sort.is_propositional p.(qpsort)) eqn:Hps; [reflexivity |].
      rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdi.(qdi_pcuic)).
      destruct Hside as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hps_eq]]]]]]]]]]].
      rewrite Hps_eq in Hps.
      assert (Hmode_ps : eff_mode MMany ps = MMany) by (apply eff_mode_type; exact Hps).
      assert (Hbrs_no :
        forallb (fun b : nat * eterm => enoccur (fst b + k0) (snd b))
          (List.map (fun b : qbranch qterm => (#|b.(qb_ctx)|, qerase Σ Μ b.(qb_body))) brs) = true).
      { unfold qptm, qpredctx in Hbrs.
        clear -IH Hbrs Hmode_ps Hnth0 Hm0 Hsort0.
        induction Hbrs as [| i qcd br qcds brs' [Heq [_ [Hbody _]]] Hrest IHrest]; cbn; [reflexivity |].
        apply Bool.andb_true_iff. split; [| exact IHrest].
        eapply IH; [exact Hbody | exact Hmode_ps | | exact Hm0 | exact Hsort0].
        rewrite <- (qcase_branch_ctx_length_eq ci mdecl idecl qmdecl qidecl p br
                     (qcase_motive (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p) i qcd Heq).
        rewrite nth_error_app_ge_len. exact Hnth0. }
      destruct (Sort.is_propositional idecl.(ind_sort)) eqn:His.
      + destruct brs as [| br [| br2 brs']].
        * reflexivity.
        * cbn in Hbrs_no. rewrite Bool.andb_true_r in Hbrs_no.
          destruct br.(qb_ctx) as [| d ds] eqn:Hctx; cbn in *.
          -- exact Hbrs_no.
          -- rewrite Hctx, Bool.andb_true_r. exact Hbrs_no.
        * cbn in *. exact Hbrs_no.
      + cbn. apply Bool.andb_true_iff. split; [| exact Hbrs_no].
        eapply IH; [exact Hc | | exact Hnth0 | exact Hm0 | exact Hsort0].
        unfold ind_sort_u. rewrite Hmode_ps, eff_mode_subst_instance. apply eff_mode_type. exact His.
    - (* qtype_Proj *)
      destruct (mult_eqb (eff_mode fm s) MZero) eqn:He; [reflexivity |].
      cbn.
      assert (Hs : Sort.is_propositional s = false).
      { destruct (Sort.is_propositional s) eqn:Hp; [rewrite (eff_mode_prop _ _ Hp) in He; discriminate | reflexivity]. }
      eapply IH; [exact Hc | apply eff_mode_type; exact Hs | exact Hnth0 | exact Hm0 | exact Hsort0].
    - (* qtype_Fix *)
      rewrite Hnth.
      destruct (Sort.is_propositional decl.(qdef_sort)) eqn:Hdecl; [reflexivity |].
      cbn. rewrite length_map.
      assert (Hmode_decl : eff_mode MMany decl.(qdef_sort) = MMany) by (apply eff_mode_type; exact Hdecl).
      assert (Hfix_len : #|qfix_context mfix| = #|mfix|) by apply qfix_context_length.
      assert (Hnth_fix : nth_error (qfix_context mfix ++ Γ) (#|mfix| + k0) = Some decl0).
      { rewrite <- Hfix_len, nth_error_app_ge_len. exact Hnth0. }
      clear -IH Hbodies Hmode_decl Hnth_fix Hm0 Hsort0.
      revert Hbodies Hnth_fix. generalize (#|mfix| + k0) as kk. generalize (qfix_context mfix) as fctx.
      intros fctx kk Hbodies Hnth_fix.
      induction Hbodies as [| d ds [Hb _] Hrest IHb]; cbn; [reflexivity |].
      apply Bool.andb_true_iff. split; [| exact IHb].
      destruct (Sort.is_propositional d.(qdef_sort)) eqn:Hds; [reflexivity |].
      eapply IH; [exact Hb | rewrite Hmode_decl; apply eff_mode_type; exact Hds | exact Hnth_fix | exact Hm0 | exact Hsort0].
    - (* qtype_Conv *)
      eapply IH; [exact Ht | reflexivity | exact Hnth0 | exact Hm0 | exact Hsort0].
    - (* qtype_Up *) reflexivity.
    - (* qtype_Raise *)
      eapply IH; [exact Ht | reflexivity | exact Hnth0 | exact Hm0 | exact Hsort0].
    - (* qtype_Lower *)
      eapply IH; [exact Ht | reflexivity | exact Hnth0 | exact Hm0 | exact Hsort0].
  Qed.

  (** ** COROLLARY (Phase 1.5 Erasure Non-Interference / Ghost Substitution Invariance):
      In any runtime-typed term [qtyping Σ Μ Γ MMany t T], substituting ANY two
      terms [u1], [u2] (e.g. arbitrary [@0] ghost axioms or proofs) for a [@0]
      variable produces the EXACT SAME erased runtime program! *)
  Theorem qtyping_erase_subst_zero_invariant {Σ Μ Γ t T k decl} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qtyping Σ Μ Γ MMany t T ->
    nth_error Γ k = Some decl ->
    decl.(qd_mult) = MZero ->
    Sort.is_propositional decl.(qd_sort) = false ->
    forall u1 u2,
      qerase Σ Μ (qsubst1 u1 k t) = qerase Σ Μ (qsubst1 u2 k t).
  Proof.
    intros Hnd Ht Hnth Hm Hsort u1 u2.
    unfold qsubst1.
    rewrite !qerase_qsubst. cbn.
    change (esubst1 (qerase Σ Μ u1) k (qerase Σ Μ t) =
            esubst1 (qerase Σ Μ u2) k (qerase Σ Μ t)).
    apply enoccur_esubst_irrel.
    eapply qtyping_erase_no_zero_var; eauto.
  Qed.

End StaticNonInterference.

(** ** Theorem 6: Erased Operational Machine ([ered1]) & Phase 1.5 Simulation *)

(** One-step erased runtime reduction.
    Crucially:
    - [eBox] has NO reduction rule and cannot be scrutinized by [ered_case] or [ered_proj].
    - [ered_delta] ONLY unfolds runtime ([@ω], non-propositional) constants. *)
Inductive ered1 (Σ : global_env_ext) (Μ : qenv) : eterm -> eterm -> Prop :=
| ered_beta body arg :
    ered1 Σ Μ (eApp (eLambda body) arg) (esubst1 arg 0 body)
| ered_zeta val body :
    ered1 Σ Μ (eLetIn val body) (esubst1 val 0 body)
| ered_delta c qbody :
    mult_eqb (eff_mode (qenv_const_mult Μ c) (qenv_const_sort Μ c)) MZero = false ->
    qenv_const_body Μ c = Some qbody ->
    ered1 Σ Μ (eConst c) (qerase Σ Μ qbody)
| ered_proj ind k p args v :
    p.(proj_ind) = ind ->
    nth_error args p.(proj_arg) = Some v ->
    ered1 Σ Μ (eProj p (eConstruct ind k args)) v
| ered_case ind k args brs arity body :
    nth_error brs k = Some (arity, body) ->
    arity = #|args| ->
    ered1 Σ Μ (eCase ind (eConstruct ind k args) brs) (esubst (List.rev args) 0 body).

Lemma eBox_never_steps Σ Μ e' : ~ ered1 Σ Μ eBox e'.
Proof. intros H. inversion H. Qed.

Lemma ered1_never_unfolds_erased_const Σ Μ c e' :
  (qenv_const_mult Μ c = MZero \/ Sort.is_propositional (qenv_const_sort Μ c) = true) ->
  ~ ered1 Σ Μ (eConst c) e'.
Proof.
  intros Hc Hstep. inversion Hstep as [| | ? ? He _ | |]; subst.
  destruct Hc as [Hm | Hp].
  - rewrite Hm, eff_mode_zero in He. discriminate.
  - rewrite (eff_mode_prop _ _ Hp) in He. discriminate.
Qed.

(** Beta simulation for BOTH [@ω] and [@0] applications (in [Type] codomain)!
    Notice: when [ρ = MZero] (or [sA] is propositional), [qerase] passes [eBox]
    to [eLambda], and [esubst1 eBox 0 (qerase body) = esubst1 (qerase u) 0 (qerase body)]
    by [qtyping_erase_no_zero_var] when [ρ = MZero] and [sA] is non-propositional! *)
Theorem qerase_beta_sim_many Σ Μ na sA sB A B body u :
  Sort.is_propositional sB = false ->
  Sort.is_propositional sA = false ->
  ered1 Σ Μ
    (qerase Σ Μ (qApp na MMany sA sB A B (qLambda na MMany sA sB A B body) u))
    (qerase Σ Μ (qsubst1 u 0 body)).
Proof.
  intros HsB HsA. cbn.
  rewrite HsB.
  rewrite (eff_mode_type MMany sA HsA). cbn.
  unfold qsubst1. rewrite qerase_qsubst. cbn.
  apply ered_beta.
Qed.

Theorem qerase_beta_sim_zero `{cf : checker_flags} {gc : GuardChecker}
  Σ Μ Γ na sA sB A B body u T :
  NoDup (List.map fst Σ.1.(declarations)) ->
  Sort.is_propositional sB = false ->
  Sort.is_propositional sA = false ->
  qtyping Σ Μ (qvass na MZero sA A :: Γ) MMany body T ->
  ered1 Σ Μ
    (qerase Σ Μ (qApp na MZero sA sB A B (qLambda na MZero sA sB A B body) u))
    (qerase Σ Μ (qsubst1 u 0 body)).
Proof.
  intros Hnd HsB HsA Hbody. cbn.
  rewrite HsB, eff_mode_zero. cbn.
  unfold qsubst1. rewrite qerase_qsubst. cbn.
  change (ered1 Σ Μ (eApp (eLambda (qerase Σ Μ body)) eBox)
                    (esubst1 (qerase Σ Μ u) 0 (qerase Σ Μ body))).
  rewrite <- (enoccur_esubst_irrel (qerase Σ Μ body) 0 eBox (qerase Σ Μ u)).
  - apply ered_beta.
  - eapply qtyping_erase_no_zero_var; [exact Hnd | exact Hbody | reflexivity | cbn; reflexivity | reflexivity | exact HsA].
Qed.

(** Zeta (let-binding) simulation for BOTH [@ω] and [@0] let-bindings (in [Type] result sort)! *)
Theorem qerase_zeta_sim_many Σ Μ na sB sT b B body T :
  Sort.is_propositional sB = false ->
  Sort.is_propositional sT = false ->
  ered1 Σ Μ
    (qerase Σ Μ (qLetIn na MMany sB sT b B body T))
    (qerase Σ Μ (qsubst1 b 0 body)).
Proof.
  intros HsB HsT. cbn.
  rewrite HsT, (eff_mode_type MMany sB HsB). cbn.
  unfold qsubst1. rewrite qerase_qsubst. cbn.
  apply ered_zeta.
Qed.

Theorem qerase_zeta_sim_zero `{cf : checker_flags} {gc : GuardChecker}
  Σ Μ Γ na sB sT b B body T T' :
  NoDup (List.map fst Σ.1.(declarations)) ->
  Sort.is_propositional sB = false ->
  Sort.is_propositional sT = false ->
  qtyping Σ Μ (qvdef na MZero sB b B :: Γ) MMany body T' ->
  ered1 Σ Μ
    (qerase Σ Μ (qLetIn na MZero sB sT b B body T))
    (qerase Σ Μ (qsubst1 b 0 body)).
Proof.
  intros Hnd HsB HsT Hbody. cbn.
  rewrite HsT, eff_mode_zero. cbn.
  unfold qsubst1. rewrite qerase_qsubst. cbn.
  change (ered1 Σ Μ (eLetIn eBox (qerase Σ Μ body))
                    (esubst1 (qerase Σ Μ b) 0 (qerase Σ Μ body))).
  rewrite <- (enoccur_esubst_irrel (qerase Σ Μ body) 0 eBox (qerase Σ Μ b)).
  - apply ered_zeta.
  - eapply qtyping_erase_no_zero_var; [exact Hnd | exact Hbody | reflexivity | cbn; reflexivity | reflexivity | exact HsB].
Qed.

(** Delta simulation: unfolding a universe-polymorphic [@ω] runtime constant
    simulates in 1 [ered1] step, completely erasing the universe instance [u]! *)
Theorem qerase_delta_sim Σ Μ c u qbody :
  qenv_const_mult Μ c = MMany ->
  Sort.is_propositional (qenv_const_sort Μ c) = false ->
  qenv_const_body Μ c = Some qbody ->
  ered1 Σ Μ (qerase Σ Μ (qConst c u)) (qerase Σ Μ (qsubst_instance u qbody)).
Proof.
  intros Hm Hs Hbody. cbn.
  rewrite Hm, (eff_mode_type MMany _ Hs). cbn.
  rewrite qerase_subst_instance.
  eapply ered_delta; [rewrite Hm, (eff_mode_type MMany _ Hs); reflexivity | exact Hbody].
Qed.

(** POPL 2027 Thm 6.1 (Zero-Step Singleton Prop/SProp Elimination, e.g. [transp] on [Eq]):
    Eliminating a propositional inductive with a single 0-field branch into a [Type] motive
    erases in ZERO runtime steps directly to the erased branch body! *)
Theorem qerase_transp_zero_steps Σ Μ ci p c br mdecl idecl :
  NoDup (List.map fst Σ.1.(declarations)) ->
  declared_inductive Σ.1 ci.(ci_ind) mdecl idecl ->
  Sort.is_propositional p.(qpsort) = false ->
  Sort.is_propositional idecl.(ind_sort) = true ->
  br.(qb_ctx) = [] ->
  qerase Σ Μ (qCase ci p c [br]) = qerase Σ Μ br.(qb_body).
Proof.
  intros Hnd Hdecl Hps His Hctx. cbn.
  rewrite Hps, (lookup_ind_info_declared _ _ _ _ Hnd Hdecl), His, Hctx.
  reflexivity.
Qed.

(** Runtime projection simulation: projecting a [@ω] non-propositional field from
    a [Type] constructor simulates in 1 [ered1] step! *)
Lemma nth_error_erase_ctor_fields er ms ps args j a :
  nth_error args j = Some a ->
  nth_error ms j = Some MMany ->
  nth_error ps j = Some false ->
  nth_error (erase_ctor_fields er ms ps args) j = Some (er a).
Proof.
  revert ms ps args.
  induction j as [| j IH]; intros ms ps args Ha Hm Hp;
    destruct args as [| x xs]; try discriminate;
    destruct ms as [| m ms']; try discriminate;
    destruct ps as [| p ps']; try discriminate; cbn in *.
  - injection Ha as ->. injection Hm as ->. injection Hp as ->. reflexivity.
  - apply IH; assumption.
Qed.

Theorem qerase_proj_sim Σ Μ p ui pars s ind k u args mdecl idecl cdecl a :
  NoDup (List.map fst Σ.1.(declarations)) ->
  declared_inductive Σ.1 ind mdecl idecl ->
  p.(proj_ind) = ind ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  Sort.is_propositional s = false ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (skipn (context_assumptions mdecl.(ind_params)) args) p.(proj_arg) = Some a ->
  nth_error (qenv_ctor_mults Μ ind k) p.(proj_arg) = Some MMany ->
  nth_error (ctor_field_is_prop cdecl) p.(proj_arg) = Some false ->
  ered1 Σ Μ
    (qerase Σ Μ (qProj p ui pars MMany s (qConstruct ind k u args)))
    (qerase Σ Μ a).
Proof.
  intros Hnd Hdecl Hpi His Hs Hctor Ha Hm Hp. cbn.
  rewrite (eff_mode_type MMany s Hs). cbn.
  rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdecl), His, Hctor, mask_ctor_fields_skip_map.
  eapply ered_proj; [exact Hpi |].
  eapply nth_error_erase_ctor_fields; eassumption.
Qed.
