(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Multi-Variable Erasure & Full Operational Simulation

    Extends [QTTErasure] with the multi-variable non-interference and full
    operational machinery needed for multi-step erasure simulation (zero [Admitted]):
    1. [eterm_eq_dec]: Constructive decidable equality on erased runtime terms.
    2. [enoccur_esubst_many]: Multi-variable non-interference — parallel substitution
       [esubst s1 k e = esubst s2 k e] whenever every differing slot [j] is free-unused
       ([enoccur (j + k) e = true]).
    3. [ered1_full Σ Μ] and [ered_star Σ Μ]: Full erased operational semantics with
       beta, zeta, [@ω]-only delta, projection, case iota, fixpoint unfolding, and
       all evaluation-context congruences, plus safety theorems ([eBox_never_steps_full],
       [eBox_star_inv], [ered1_full_never_unfolds_erased_const]).
    4. [qerase_case_iota_sim] & [qerase_case_iota_sim_type_fields]: Full single-step
       erasure simulation for [qCase] iota reduction on [Type] inductives with
       arbitrary [@0] and [Prop] constructor fields.
    5. [qerase_qmkApps], [qerase_qfix_subst], [qerase_qunfold_fix], [qerase_fix_sim],
       & [qerase_fix_sim_lambda]: Full single-step erasure simulation for [qFix]
       fixpoint unfolding. *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICEquality PCUICCumulativitySpec PCUICTyping.
From MetaRocq.QTT Require Export QTTMult QTTSyntax QTTTyping QTTErasure.

Set Default Goal Selector "!".

(** ** Constructive Decidable Equality on [eterm] *)

Lemma reflect_eq_dec {A : Type} `{ReflectEq A} (x y : A) : {x = y} + {x <> y}.
Proof.
  destruct (eqb x y) eqn:Heq.
  - left. apply eqb_eq. exact Heq.
  - right. intros Hxy. subst y. rewrite eqb_refl in Heq. discriminate.
Defined.

Lemma list_eq_dec_all {A : Type} (l1 : list A) :
  All (fun x => forall y, {x = y} + {x <> y}) l1 ->
  forall l2, {l1 = l2} + {l1 <> l2}.
Proof.
  intros H.
  induction H as [| x l1' Hx Hrest IH]; intros [| y l2'].
  - left; reflexivity.
  - right; discriminate.
  - right; discriminate.
  - destruct (Hx y) as [-> | Hneq]; [| right; congruence].
    destruct (IH l2') as [-> | Hneq]; [left; reflexivity | right; congruence].
Defined.

Lemma br_list_eq_dec_all (l1 : list (nat * eterm)) :
  All (fun br => forall y, {snd br = y} + {snd br <> y}) l1 ->
  forall l2, {l1 = l2} + {l1 <> l2}.
Proof.
  intros H.
  induction H as [| [n1 e1] l1' He1 Hrest IH]; intros [| [n2 e2] l2']; cbn in *.
  - left; reflexivity.
  - right; discriminate.
  - right; discriminate.
  - destruct (Nat.eq_dec n1 n2) as [-> | Hn]; [| right; congruence].
    destruct (He1 e2) as [-> | He]; [| right; congruence].
    destruct (IH l2') as [-> | Hl]; [left; reflexivity | right; congruence].
Defined.

Lemma eterm_eq_dec (e1 : eterm) : forall e2 : eterm, {e1 = e2} + {e1 <> e2}.
Proof.
  induction e1 using eterm_rect_all; intros e2; destruct e2;
    try (right; discriminate).
  - (* eBox *) left; reflexivity.
  - (* eRel *)
    destruct (Nat.eq_dec n n0) as [-> | Hneq]; [left; reflexivity | right; congruence].
  - (* eLambda *)
    destruct (IHe1 e2) as [-> | Hneq]; [left; reflexivity | right; congruence].
  - (* eLetIn *)
    destruct (IHe1_1 e2_1) as [-> | H1]; [| right; congruence].
    destruct (IHe1_2 e2_2) as [-> | H2]; [left; reflexivity | right; congruence].
  - (* eApp *)
    destruct (IHe1_1 e2_1) as [-> | H1]; [| right; congruence].
    destruct (IHe1_2 e2_2) as [-> | H2]; [left; reflexivity | right; congruence].
  - (* eConst *)
    destruct (reflect_eq_dec c c0) as [-> | Hneq]; [left; reflexivity | right; congruence].
  - (* eConstruct *)
    destruct (reflect_eq_dec ind ind0) as [-> | H1]; [| right; congruence].
    destruct (Nat.eq_dec k k0) as [-> | H2]; [| right; congruence].
    destruct (list_eq_dec_all args X args0) as [-> | H3]; [left; reflexivity | right; congruence].
  - (* eCase *)
    destruct (reflect_eq_dec ind ind0) as [-> | H1]; [| right; congruence].
    destruct (IHe1 e2) as [-> | H2]; [| right; congruence].
    destruct (br_list_eq_dec_all brs X brs0) as [-> | H3]; [left; reflexivity | right; congruence].
  - (* eProj *)
    destruct (reflect_eq_dec p p0) as [-> | H1]; [| right; congruence].
    destruct (IHe1 e2) as [-> | H2]; [left; reflexivity | right; congruence].
  - (* eFix *)
    destruct (list_eq_dec_all bodies X bodies0) as [-> | H1]; [| right; congruence].
    destruct (Nat.eq_dec idx idx0) as [-> | H2]; [left; reflexivity | right; congruence].
Defined.

Lemma option_eterm_eq_dec (o1 o2 : option eterm) : {o1 = o2} + {o1 <> o2}.
Proof.
  destruct o1 as [e1|], o2 as [e2|].
  - destruct (eterm_eq_dec e1 e2) as [-> | Hneq]; [left; reflexivity | right; congruence].
  - right; discriminate.
  - right; discriminate.
  - left; reflexivity.
Defined.

(** ** Multi-Variable Non-Interference ([enoccur_esubst_many]) *)

Theorem enoccur_esubst_many (e : eterm) :
  forall k (s1 s2 : list eterm),
    #|s1| = #|s2| ->
    (forall j, nth_error s1 j <> nth_error s2 j -> enoccur (j + k) e = true) ->
    esubst s1 k e = esubst s2 k e.
Proof.
  induction e using eterm_rect_all; intros k0 s1 s2 Hlen Hno; cbn in *;
    try reflexivity.
  - (* eRel *)
    destruct (Nat.leb k0 n) eqn:Hle; [| reflexivity].
    apply Nat.leb_le in Hle.
    destruct (option_eterm_eq_dec (nth_error s1 (n - k0)) (nth_error s2 (n - k0))) as [Heq | Hneq].
    + rewrite Heq, Hlen. reflexivity.
    + pose proof (Hno (n - k0) Hneq) as Hocc.
      replace (n - k0 + k0) with n in Hocc by lia.
      rewrite Nat.eqb_refl in Hocc. discriminate.
  - (* eLambda *)
    f_equal. apply IHe; [exact Hlen |].
    intros j Hneq.
    pose proof (Hno j Hneq) as Hocc.
    replace (j + S k0) with (S (j + k0)) by lia.
    exact Hocc.
  - (* eLetIn *)
    f_equal.
    + apply IHe1; [exact Hlen |].
      intros j Hneq.
      pose proof (Hno j Hneq) as Hocc.
      apply Bool.andb_true_iff in Hocc as [Hv _]. exact Hv.
    + apply IHe2; [exact Hlen |].
      intros j Hneq.
      pose proof (Hno j Hneq) as Hocc.
      apply Bool.andb_true_iff in Hocc as [_ Hb].
      replace (j + S k0) with (S (j + k0)) by lia.
      exact Hb.
  - (* eApp *)
    f_equal.
    + apply IHe1; [exact Hlen |].
      intros j Hneq.
      pose proof (Hno j Hneq) as Hocc.
      apply Bool.andb_true_iff in Hocc as [Hf _]. exact Hf.
    + apply IHe2; [exact Hlen |].
      intros j Hneq.
      pose proof (Hno j Hneq) as Hocc.
      apply Bool.andb_true_iff in Hocc as [_ Hu]. exact Hu.
  - (* eConstruct *)
    f_equal.
    induction X; cbn in *; [reflexivity |].
    f_equal.
    + apply p; [exact Hlen |].
      intros j Hneq.
      pose proof (Hno j Hneq) as Hocc.
      apply Bool.andb_true_iff in Hocc as [Hx _]. exact Hx.
    + apply IHX.
      intros j Hneq.
      pose proof (Hno j Hneq) as Hocc.
      apply Bool.andb_true_iff in Hocc as [_ Hxs]. exact Hxs.
  - (* eCase *)
    f_equal.
    + apply IHe; [exact Hlen |].
      intros j Hneq.
      pose proof (Hno j Hneq) as Hocc.
      apply Bool.andb_true_iff in Hocc as [Hc _]. exact Hc.
    + assert (Hbrs : forall j, nth_error s1 j <> nth_error s2 j ->
                forallb (fun br : nat * eterm => enoccur (fst br + (j + k0)) (snd br)) brs = true).
      { intros j Hneq. pose proof (Hno j Hneq) as Hocc.
        apply Bool.andb_true_iff in Hocc as [_ Hb]. exact Hb. }
      clear Hno.
      induction X; cbn in *; [reflexivity |].
      f_equal.
      * f_equal. apply p; [exact Hlen |].
        intros j Hneq.
        pose proof (Hbrs j Hneq) as Hocc.
        apply Bool.andb_true_iff in Hocc as [Hhd _].
        replace (j + (fst x + k0)) with (fst x + (j + k0)) by lia.
        exact Hhd.
      * apply IHX.
        intros j Hneq.
        pose proof (Hbrs j Hneq) as Hocc.
        apply Bool.andb_true_iff in Hocc as [_ Htl]. exact Htl.
  - (* eProj *)
    f_equal. apply IHe; [exact Hlen | exact Hno].
  - (* eFix *)
    f_equal.
    assert (Hfix : forall j, nth_error s1 j <> nth_error s2 j ->
              forallb (enoccur (#|bodies| + (j + k0))) bodies = true) by exact Hno.
    clear Hno.
    revert Hfix. generalize #|bodies| as m. intros m Hfix.
    induction X; cbn in *; [reflexivity |].
    f_equal.
    + apply p; [exact Hlen |].
      intros j Hneq.
      pose proof (Hfix j Hneq) as Hocc.
      apply Bool.andb_true_iff in Hocc as [Hhd _].
      replace (j + (m + k0)) with (m + (j + k0)) by lia.
      exact Hhd.
    + apply IHX.
      intros j Hneq.
      pose proof (Hfix j Hneq) as Hocc.
      apply Bool.andb_true_iff in Hocc as [_ Htl]. exact Htl.
Qed.

(** ** Erased Spines and Fixpoint Substitution *)

Fixpoint emkApps (f : eterm) (args : list eterm) : eterm :=
  match args with
  | [] => f
  | a :: args' => emkApps (eApp f a) args'
  end.

Definition efix_subst (bodies : list eterm) : list eterm :=
  let fix aux n :=
    match n with
    | 0 => []
    | S n => eFix bodies n :: aux n
    end
  in aux #|bodies|.

Lemma efix_subst_length bodies : #|efix_subst bodies| = #|bodies|.
Proof.
  unfold efix_subst. generalize #|bodies| as n. intros n.
  induction n as [| n IH]; cbn; [reflexivity | f_equal; exact IH].
Qed.

Lemma emkApps_app f l1 l2 :
  emkApps f (l1 ++ l2) = emkApps (emkApps f l1) l2.
Proof.
  revert f. induction l1 as [| a l1' IH]; intros f; cbn; [reflexivity | apply IH].
Qed.

Lemma emkApps_neq_eBox f args :
  f <> eBox -> emkApps f args <> eBox.
Proof.
  revert f. induction args as [| a args' IH]; intros f Hf; cbn; [exact Hf |].
  apply IH. discriminate.
Qed.

Lemma emkApps_neq_eConst f args c :
  f <> eConst c -> emkApps f args <> eConst c.
Proof.
  revert f. induction args as [| a args' IH]; intros f Hf; cbn; [exact Hf |].
  apply IH. discriminate.
Qed.

(** ** Full Erased Operational Semantics ([ered1_full] and [ered_star]) *)

Inductive ered1_full (Σ : global_env_ext) (Μ : qenv) : eterm -> eterm -> Prop :=
| eredf_beta body arg :
    ered1_full Σ Μ (eApp (eLambda body) arg) (esubst1 arg 0 body)
| eredf_zeta val body :
    ered1_full Σ Μ (eLetIn val body) (esubst1 val 0 body)
| eredf_delta c qbody :
    mult_eqb (eff_mode (qenv_const_mult Μ c) (qenv_const_sort Μ c)) MZero = false ->
    qenv_const_body Μ c = Some qbody ->
    ered1_full Σ Μ (eConst c) (qerase Σ Μ qbody)
| eredf_proj ind k p args v :
    p.(proj_ind) = ind ->
    nth_error args p.(proj_arg) = Some v ->
    ered1_full Σ Μ (eProj p (eConstruct ind k args)) v
| eredf_case ind k args brs arity body :
    nth_error brs k = Some (arity, body) ->
    arity = #|args| ->
    ered1_full Σ Μ (eCase ind (eConstruct ind k args) brs) (esubst (List.rev args) 0 body)
| eredf_fix bodies idx body eargs narg ind k cargs :
    nth_error bodies idx = Some body ->
    body <> eBox ->
    nth_error eargs narg = Some (eConstruct ind k cargs) ->
    ered1_full Σ Μ
      (emkApps (eFix bodies idx) eargs)
      (emkApps (esubst (efix_subst bodies) 0 body) eargs)
| eredf_app_l f f' u :
    ered1_full Σ Μ f f' ->
    ered1_full Σ Μ (eApp f u) (eApp f' u)
| eredf_app_r f u u' :
    ered1_full Σ Μ u u' ->
    ered1_full Σ Μ (eApp f u) (eApp f u')
| eredf_let_v v v' b :
    ered1_full Σ Μ v v' ->
    ered1_full Σ Μ (eLetIn v b) (eLetIn v' b)
| eredf_case_c ind c c' brs :
    ered1_full Σ Μ c c' ->
    ered1_full Σ Μ (eCase ind c brs) (eCase ind c' brs)
| eredf_proj_c p c c' :
    ered1_full Σ Μ c c' ->
    ered1_full Σ Μ (eProj p c) (eProj p c').

Lemma ered1_to_ered1_full Σ Μ e1 e2 :
  ered1 Σ Μ e1 e2 -> ered1_full Σ Μ e1 e2.
Proof.
  destruct 1.
  - apply eredf_beta.
  - apply eredf_zeta.
  - eapply eredf_delta; eassumption.
  - eapply eredf_proj; eassumption.
  - eapply eredf_case; eassumption.
Qed.

Lemma ered1_full_mkApps_l Σ Μ f f' args :
  ered1_full Σ Μ f f' ->
  ered1_full Σ Μ (emkApps f args) (emkApps f' args).
Proof.
  revert f f'. induction args as [| a args' IH]; intros f f' H; cbn; [exact H |].
  apply IH, eredf_app_l, H.
Qed.

(** Reflexive-transitive closure of [ered1_full]. *)
Inductive ered_star (Σ : global_env_ext) (Μ : qenv) : eterm -> eterm -> Prop :=
| ered_star_refl e : ered_star Σ Μ e e
| ered_star_step e1 e2 e3 :
    ered1_full Σ Μ e1 e2 ->
    ered_star Σ Μ e2 e3 ->
    ered_star Σ Μ e1 e3.

Lemma ered_star_single Σ Μ e1 e2 :
  ered1_full Σ Μ e1 e2 -> ered_star Σ Μ e1 e2.
Proof.
  intros H. eapply ered_star_step; [exact H | apply ered_star_refl].
Qed.

Lemma ered_star_trans Σ Μ e1 e2 e3 :
  ered_star Σ Μ e1 e2 -> ered_star Σ Μ e2 e3 -> ered_star Σ Μ e1 e3.
Proof.
  intros H12 H23. induction H12 as [e | e1 e2' e3' Hstep Hrest IH].
  - exact H23.
  - eapply ered_star_step; [exact Hstep | exact (IH H23)].
Qed.

Lemma ered_star_app_l Σ Μ f f' u :
  ered_star Σ Μ f f' -> ered_star Σ Μ (eApp f u) (eApp f' u).
Proof.
  induction 1 as [e | e1 e2 e3 Hstep Hrest IH].
  - apply ered_star_refl.
  - eapply ered_star_step; [apply eredf_app_l; exact Hstep | exact IH].
Qed.

Lemma ered_star_app_r Σ Μ f u u' :
  ered_star Σ Μ u u' -> ered_star Σ Μ (eApp f u) (eApp f u').
Proof.
  induction 1 as [e | e1 e2 e3 Hstep Hrest IH].
  - apply ered_star_refl.
  - eapply ered_star_step; [apply eredf_app_r; exact Hstep | exact IH].
Qed.

Lemma ered_star_let_v Σ Μ v v' b :
  ered_star Σ Μ v v' -> ered_star Σ Μ (eLetIn v b) (eLetIn v' b).
Proof.
  induction 1 as [e | e1 e2 e3 Hstep Hrest IH].
  - apply ered_star_refl.
  - eapply ered_star_step; [apply eredf_let_v; exact Hstep | exact IH].
Qed.

Lemma ered_star_case_c Σ Μ ind c c' brs :
  ered_star Σ Μ c c' -> ered_star Σ Μ (eCase ind c brs) (eCase ind c' brs).
Proof.
  induction 1 as [e | e1 e2 e3 Hstep Hrest IH].
  - apply ered_star_refl.
  - eapply ered_star_step; [apply eredf_case_c; exact Hstep | exact IH].
Qed.

Lemma ered_star_proj_c Σ Μ p c c' :
  ered_star Σ Μ c c' -> ered_star Σ Μ (eProj p c) (eProj p c').
Proof.
  induction 1 as [e | e1 e2 e3 Hstep Hrest IH].
  - apply ered_star_refl.
  - eapply ered_star_step; [apply eredf_proj_c; exact Hstep | exact IH].
Qed.

Lemma ered_star_mkApps_l Σ Μ f f' args :
  ered_star Σ Μ f f' -> ered_star Σ Μ (emkApps f args) (emkApps f' args).
Proof.
  induction 1 as [e | e1 e2 e3 Hstep Hrest IH].
  - apply ered_star_refl.
  - eapply ered_star_step; [apply ered1_full_mkApps_l; exact Hstep | exact IH].
Qed.

(** ** Safety Lemmas for [ered1_full] *)

Theorem eBox_never_steps_full Σ Μ e' : ~ ered1_full Σ Μ eBox e'.
Proof.
  intros H.
  inversion H as [| | | | | bodies idx body eargs narg ind k cargs Hbd Hne Hc Heq | | | | |].
  eapply emkApps_neq_eBox; [| exact Heq].
  discriminate.
Qed.

Corollary eBox_star_inv Σ Μ e' : ered_star Σ Μ eBox e' -> e' = eBox.
Proof.
  intros H. inversion H as [| ? e2 ? Hstep _]; subst; [reflexivity |].
  exfalso. eapply eBox_never_steps_full; exact Hstep.
Qed.

Theorem ered1_full_never_unfolds_erased_const Σ Μ c e' :
  (qenv_const_mult Μ c = MZero \/ Sort.is_propositional (qenv_const_sort Μ c) = true) ->
  ~ ered1_full Σ Μ (eConst c) e'.
Proof.
  intros Hc Hstep.
  inversion Hstep as [| | ? qbody He _ | | | bodies idx body eargs narg ind k cargs Hbd Hne Hct Heq | | | | |];
    subst.
  - destruct Hc as [Hm | Hp].
    + rewrite Hm, eff_mode_zero in He. discriminate.
    + rewrite (eff_mode_prop _ _ Hp) in He. discriminate.
  - eapply emkApps_neq_eConst; [| exact Heq].
    discriminate.
Qed.

(** ** Canonical-Value Safety for Non-Propositional Constructors *)

Theorem qerase_construct_nonprop_eq Σ Μ ind k u args mdecl idecl :
  NoDup (List.map fst Σ.1.(declarations)) ->
  declared_inductive Σ.1 ind mdecl idecl ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  exists eargs, qerase Σ Μ (qConstruct ind k u args) = eConstruct ind k eargs.
Proof.
  intros Hnd Hdecl His. cbn [qerase].
  rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdecl), His.
  eexists. reflexivity.
Qed.

Corollary qerase_construct_nonprop_not_box Σ Μ ind k u args mdecl idecl :
  NoDup (List.map fst Σ.1.(declarations)) ->
  declared_inductive Σ.1 ind mdecl idecl ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  qerase Σ Μ (qConstruct ind k u args) <> eBox.
Proof.
  intros Hnd Hdecl His.
  destruct (qerase_construct_nonprop_eq Σ Μ ind k u args mdecl idecl Hnd Hdecl His)
    as [eargs ->].
  discriminate.
Qed.

(** ** Simplification of [qexpand_lets] and [qiota_red] on Let-Free Contexts *)

Lemma qcontext_no_lets_assumptions Δ :
  qcontext_no_lets Δ = true -> qcontext_assumptions Δ = #|Δ|.
Proof.
  induction Δ as [| [na ρ s [b|] ty] Δ' IH]; cbn; intro H; try discriminate.
  - reflexivity.
  - f_equal. exact (IH H).
Qed.

Lemma nth_error_qextended_subst_no_lets Δ :
  qcontext_no_lets Δ = true ->
  forall m i, (i < #|Δ|)%nat ->
    nth_error (qextended_subst Δ m) i = Some (qRel (m + i)).
Proof.
  induction Δ as [| [na ρ s [b|] ty] Δ' IH]; intros Hnl m i Hi; cbn in *; try discriminate.
  - lia.
  - destruct i as [| i']; cbn.
    + rewrite Nat.add_0_r. reflexivity.
    + rewrite (IH Hnl (S m) i') by lia. f_equal. f_equal. lia.
Qed.

Lemma qsubst_rels_qlift (t : qterm) :
  forall (n k : nat) (s : list qterm),
    #|s| = n ->
    (forall i, (i < n)%nat -> nth_error s i = Some (qRel i)) ->
    qsubst s k (qlift n (k + n) t) = t.
Proof.
  induction t using qterm_rect_all; intros n0 k0 s0 Hlen Hs;
    try (cbn; reflexivity);
    try (cbn; f_equal;
         repeat match goal with
         | |- qsubst s0 (S k0) (qlift n0 (S (k0 + n0)) _) = _ =>
             replace (S (k0 + n0)) with (S k0 + n0) by lia
         end; auto; fail).
  - (* qRel *)
    cbn [qlift qsubst].
    destruct (Nat.leb (k0 + n0) n) eqn:Hkn.
    + apply Nat.leb_le in Hkn.
      assert (Hle : Nat.leb k0 (n0 + n) = true) by (apply Nat.leb_le; lia).
      rewrite Hle.
      destruct (nth_error s0 (n0 + n - k0)) eqn:Hnth.
      * exfalso. assert (Hlt : (n0 + n - k0 < #|s0|)%nat) by (apply nth_error_Some; rewrite Hnth; discriminate). lia.
      * f_equal. lia.
    + apply Nat.leb_gt in Hkn.
      destruct (Nat.leb k0 n) eqn:Hle; [| reflexivity].
      apply Nat.leb_le in Hle.
      rewrite (Hs (n - k0)) by lia.
      cbn. f_equal. lia.
  - (* qInd *)
    cbn. f_equal. rewrite map_map.
    induction X; cbn; [reflexivity | f_equal; [apply p; assumption | apply IHX]].
  - (* qConstruct *)
    cbn. f_equal. rewrite map_map.
    induction X; cbn; [reflexivity | f_equal; [apply p; assumption | apply IHX]].
  - (* qCase *)
    cbn [qlift qsubst].
    unfold qmap_predicate_k; cbn [qpparams qpindices qpsort qpuinst qpcontext qpreturn id].
    f_equal.
    + destruct p; cbn in *. f_equal.
      * rewrite map_map. induction X; cbn; [reflexivity | f_equal; [apply p; assumption | apply IHX]].
      * rewrite map_map. induction X0; cbn; [reflexivity | f_equal; [apply p; assumption | apply IHX0]].
      * replace (#|qpcontext| + (k0 + n0)) with (#|qpcontext| + k0 + n0) by lia.
        apply IHt; assumption.
    + apply IHt0; assumption.
    + rewrite map_map.
      induction X2; cbn; [reflexivity |].
      f_equal; [| apply IHX2].
      destruct x; unfold qlift_branch; cbn in *.
      f_equal.
      replace (#|qb_ctx| + (k0 + n0)) with (#|qb_ctx| + k0 + n0) by lia.
      apply (snd p0); assumption.
  - (* qProj *)
    cbn. f_equal; [| apply IHt; assumption].
    rewrite map_map. induction X; cbn; [reflexivity | f_equal; [apply p0; assumption | apply IHX]].
  - (* qFix *)
    cbn. f_equal. rewrite map_map, length_map.
    assert (Hkk : #|mfix| + (k0 + n0) = #|mfix| + k0 + n0) by lia.
    rewrite Hkk. clear Hkk.
    generalize (#|mfix| + k0) as kk. intros kk.
    induction X; cbn; [reflexivity |].
    f_equal; [| apply IHX].
    destruct x; unfold qlift_def; cbn in *.
    destruct p as [Hty Hbd].
    f_equal; [apply Hty; assumption | apply Hbd; assumption].
Qed.

Lemma qexpand_lets_k_no_lets Δ k t :
  qcontext_no_lets Δ = true ->
  qexpand_lets_k Δ k t = t.
Proof.
  intros Hnl.
  unfold qexpand_lets_k.
  rewrite (qcontext_no_lets_assumptions Δ Hnl).
  apply qsubst_rels_qlift.
  - apply qextended_subst_length.
  - intros i Hi. apply (nth_error_qextended_subst_no_lets Δ Hnl 0 i Hi).
Qed.

Lemma qiota_red_no_lets npar p args br :
  qcontext_no_lets br.(qb_ctx) = true ->
  qiota_red npar p args br = qsubst0 (List.rev (List.skipn npar args)) br.(qb_body).
Proof.
  intros Hnl.
  unfold qiota_red, qexpand_lets.
  rewrite qexpand_lets_k_no_lets; [reflexivity |].
  unfold qinst_case_branch_context, qinst_case_context.
  apply qcontext_no_lets_subst_ctx, qcontext_no_lets_subst_instance.
  exact Hnl.
Qed.

(** ** Single-Step Erasure Simulation for [qCase] Iota Reduction *)

Lemma erase_ctor_fields_length er ms ps args :
  #|erase_ctor_fields er ms ps args| = #|args|.
Proof.
  revert ms ps. induction args as [| a args' IH]; intros ms ps; cbn; [reflexivity |].
  f_equal. apply IH.
Qed.

Lemma nth_error_erase_ctor_fields_gen er ms ps args i a m p :
  nth_error args i = Some a ->
  nth_error ms i = Some m ->
  nth_error ps i = Some p ->
  nth_error (erase_ctor_fields er ms ps args) i =
  Some (if mult_eqb m MZero || p then eBox else er a).
Proof.
  revert ms ps args.
  induction i as [| i IH]; intros ms ps args Ha Hm Hp;
    destruct args as [| x xs]; try discriminate;
    destruct ms as [| m0 ms']; try discriminate;
    destruct ps as [| p0 ps']; try discriminate; cbn in *.
  - injection Ha as ->. injection Hm as ->. injection Hp as ->. reflexivity.
  - apply IH; assumption.
Qed.

Lemma nth_error_rev_idx {A : Type} (l : list A) (j : nat) :
  (j < #|l|)%nat ->
  nth_error (List.rev l) j = nth_error l (#|l| - 1 - j).
Proof.
  intros Hj.
  rewrite (nth_error_rev l (#|l| - 1 - j)) by lia.
  f_equal. lia.
Qed.

Section CaseIotaSimulation.
  Context `{cf : checker_flags} {gc : GuardChecker}.

  (** Full single-step erasure simulation for [qCase] iota reduction on a [Type]
      inductive into a [Type] motive:
      - Every [@0] non-propositional constructor field (which [qerase] replaced with
        [eBox]) is provably ignored by [esubst] via [qtyping_erase_no_zero_var] +
        [enoccur_esubst_many]!
      - Any propositional constructor field is likewise ignored via [Hprop_no]
        (which is vacuous when all fields are non-propositional; see
        [qerase_case_iota_sim_type_fields]). *)
  Theorem qerase_case_iota_sim Σ Μ Γ ci p k u args brs br mdecl idecl cdecl qbr_ctx Tbr :
    NoDup (List.map fst Σ.1.(declarations)) ->
    declared_inductive Σ.1 ci.(ci_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error brs k = Some br ->
    qcontext_no_lets br.(qb_ctx) = true ->
    ci.(ci_npar) = context_assumptions mdecl.(ind_params) ->
    Sort.is_propositional p.(qpsort) = false ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    qtyping Σ Μ (qbr_ctx ++ Γ) MMany br.(qb_body) Tbr ->
    #|qbr_ctx| = #|br.(qb_ctx)| ->
    #|skipn ci.(ci_npar) args| = #|br.(qb_ctx)| ->
    List.map qd_mult qbr_ctx = List.rev (qenv_ctor_mults Μ ci.(ci_ind) k) ->
    List.map (fun d => Sort.is_propositional d.(qd_sort)) qbr_ctx = List.rev (ctor_field_is_prop cdecl) ->
    (forall j d,
       nth_error qbr_ctx j = Some d ->
       Sort.is_propositional d.(qd_sort) = true ->
       enoccur j (qerase Σ Μ br.(qb_body)) = true) ->
    ered1_full Σ Μ
      (qerase Σ Μ (qCase ci p (qConstruct ci.(ci_ind) k u args) brs))
      (qerase Σ Μ (qiota_red ci.(ci_npar) p args br)).
  Proof.
    intros Hnd Hdecl Hctor Hbr Hnl Hnpar Hps His Hbody Hlen_ctx Hlen_args Hmults Hprops Hprop_no.
    cbn [qerase].
    rewrite Hps, (lookup_ind_info_declared _ _ _ _ Hnd Hdecl), His, Hctor.
    rewrite mask_ctor_fields_skip_map, <- Hnpar.
    rewrite (qiota_red_no_lets ci.(ci_npar) p args br Hnl).
    unfold qsubst0.
    rewrite qerase_qsubst, List.map_rev.
    set (field_args := skipn ci.(ci_npar) args) in *.
    set (ms := qenv_ctor_mults Μ ci.(ci_ind) k) in *.
    set (ps := ctor_field_is_prop cdecl) in *.
    set (efields := erase_ctor_fields (qerase Σ Μ) ms ps field_args).
    assert (Hlen_ef : #|efields| = #|field_args|) by apply erase_ctor_fields_length.
    assert (Hlen_ms : #|ms| = #|field_args|).
    { rewrite <- List.length_rev, <- Hmults, length_map, Hlen_ctx, Hlen_args. reflexivity. }
    assert (Hlen_ps : #|ps| = #|field_args|).
    { rewrite <- List.length_rev, <- Hprops, length_map, Hlen_ctx, Hlen_args. reflexivity. }
    assert (Hsubst_eq :
      esubst (List.rev efields) 0 (qerase Σ Μ br.(qb_body)) =
      esubst (List.rev (List.map (qerase Σ Μ) field_args)) 0 (qerase Σ Μ br.(qb_body))).
    { apply enoccur_esubst_many.
      - rewrite !List.length_rev, length_map, Hlen_ef. reflexivity.
      - intros j Hneq.
        rewrite Nat.add_0_r.
        assert (Hj : (j < #|field_args|)%nat).
        { destruct (Nat.lt_ge_cases j #|field_args|) as [Hlt | Hge]; [exact Hlt |].
          exfalso. apply Hneq.
          assert (Hn1 : nth_error (List.rev efields) j = None).
          { apply nth_error_None. rewrite List.length_rev, Hlen_ef. exact Hge. }
          assert (Hn2 : nth_error (List.rev (List.map (qerase Σ Μ) field_args)) j = None).
          { apply nth_error_None. rewrite List.length_rev, length_map. exact Hge. }
          rewrite Hn1, Hn2. reflexivity. }
        assert (Hj_ctx : (j < #|qbr_ctx|)%nat) by lia.
        destruct (nth_error qbr_ctx j) as [d|] eqn:Hd;
          [| exfalso; apply nth_error_None in Hd; lia].
        set (i := #|field_args| - 1 - j).
        assert (Hi : (i < #|field_args|)%nat) by lia.
        destruct (nth_error field_args i) as [a|] eqn:Ha;
          [| exfalso; apply nth_error_None in Ha; lia].
        assert (Hm_i : nth_error ms i = Some d.(qd_mult)).
        { pose proof (nth_error_map qd_mult j qbr_ctx) as H1.
          rewrite Hd, Hmults in H1. cbn in H1.
          rewrite nth_error_rev_idx in H1 by lia.
          rewrite Hlen_ms in H1. exact H1. }
        assert (Hp_i : nth_error ps i = Some (Sort.is_propositional d.(qd_sort))).
        { pose proof (nth_error_map (fun d0 => Sort.is_propositional d0.(qd_sort)) j qbr_ctx) as H1.
          rewrite Hd, Hprops in H1. cbn in H1.
          rewrite nth_error_rev_idx in H1 by lia.
          rewrite Hlen_ps in H1. exact H1. }
        assert (Hs1 : nth_error (List.rev efields) j =
                      Some (if mult_eqb d.(qd_mult) MZero || Sort.is_propositional d.(qd_sort)
                            then eBox else qerase Σ Μ a)).
        { rewrite nth_error_rev_idx by lia.
          rewrite Hlen_ef.
          eapply nth_error_erase_ctor_fields_gen; eassumption. }
        assert (Hs2 : nth_error (List.rev (List.map (qerase Σ Μ) field_args)) j =
                      Some (qerase Σ Μ a)).
        { rewrite nth_error_rev_idx by (rewrite length_map; exact Hj).
          rewrite length_map, nth_error_map. fold i. rewrite Ha. reflexivity. }
        destruct (Sort.is_propositional d.(qd_sort)) eqn:Hdsort.
        + exact (Hprop_no j d Hd Hdsort).
        + destruct d.(qd_mult) eqn:Hdmult.
          * eapply qtyping_erase_no_zero_var;
              [exact Hnd | exact Hbody | reflexivity | | exact Hdmult | exact Hdsort].
            rewrite nth_error_app1 by exact Hj_ctx. exact Hd.
          * exfalso. apply Hneq. rewrite Hs1, Hs2. reflexivity. }
    rewrite <- Hsubst_eq.
    eapply eredf_case.
    - rewrite nth_error_map, Hbr. reflexivity.
    - rewrite Hlen_ef, Hlen_args. reflexivity.
  Qed.

  (** Specialization when all constructor fields live in non-propositional [Type]
      sorts (arbitrary mix of [@0] and [@ω] fields, e.g. [Vec A (@0 n)], [Fin (@0 n)],
      ghost-indexed records): ZERO propositional non-occurrence side-condition needed! *)
  Corollary qerase_case_iota_sim_type_fields Σ Μ Γ ci p k u args brs br mdecl idecl cdecl qbr_ctx Tbr :
    NoDup (List.map fst Σ.1.(declarations)) ->
    declared_inductive Σ.1 ci.(ci_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error brs k = Some br ->
    qcontext_no_lets br.(qb_ctx) = true ->
    ci.(ci_npar) = context_assumptions mdecl.(ind_params) ->
    Sort.is_propositional p.(qpsort) = false ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    qtyping Σ Μ (qbr_ctx ++ Γ) MMany br.(qb_body) Tbr ->
    #|qbr_ctx| = #|br.(qb_ctx)| ->
    #|skipn ci.(ci_npar) args| = #|br.(qb_ctx)| ->
    List.map qd_mult qbr_ctx = List.rev (qenv_ctor_mults Μ ci.(ci_ind) k) ->
    List.map (fun d => Sort.is_propositional d.(qd_sort)) qbr_ctx = List.rev (ctor_field_is_prop cdecl) ->
    Forall (fun b => b = false) (ctor_field_is_prop cdecl) ->
    ered1_full Σ Μ
      (qerase Σ Μ (qCase ci p (qConstruct ci.(ci_ind) k u args) brs))
      (qerase Σ Μ (qiota_red ci.(ci_npar) p args br)).
  Proof.
    intros Hnd Hdecl Hctor Hbr Hnl Hnpar Hps His Hbody Hlen_ctx Hlen_args Hmults Hprops Hall_np.
    eapply qerase_case_iota_sim; try eassumption.
    intros j d Hd Hdsort.
    exfalso.
    assert (Hin : In true (List.rev (ctor_field_is_prop cdecl))).
    { rewrite <- Hprops. apply in_map_iff. exists d. split; [exact Hdsort |].
      eapply nth_error_In; exact Hd. }
    apply in_rev in Hin.
    rewrite Forall_forall in Hall_np.
    pose proof (Hall_np true Hin) as Habs. discriminate.
  Qed.

End CaseIotaSimulation.

(** ** Single-Step Erasure Simulation for [qFix] Unfolding *)

Definition erase_app_arg (Σ : global_env_ext) (Μ : qenv) (a : qapp_annot) : eterm :=
  if mult_eqb (eff_mode a.(qaa_mult) a.(qaa_sdom)) MZero
  then eBox
  else qerase Σ Μ a.(qaa_arg).

Definition erase_fix_bodies (Σ : global_env_ext) (Μ : qenv) (mfix : list (qdef qterm)) : list eterm :=
  List.map (fun d => if Sort.is_propositional d.(qdef_sort) then eBox
                     else qerase Σ Μ d.(qdef_body)) mfix.

Lemma qerase_qmkApps Σ Μ (t : qterm) (l : list qapp_annot) :
  Forall (fun a => Sort.is_propositional a.(qaa_scod) = false) l ->
  qerase Σ Μ (qmkApps t l) = emkApps (qerase Σ Μ t) (List.map (erase_app_arg Σ Μ) l).
Proof.
  revert t.
  induction l as [| a l' IH]; intros t Hall; cbn; [reflexivity |].
  inversion Hall as [| ? ? Ha Hrest]; subst.
  rewrite (IH _ Hrest).
  cbn [qerase]. rewrite Ha. reflexivity.
Qed.

Lemma qerase_qfix_subst Σ Μ mfix :
  Forall (fun d => Sort.is_propositional d.(qdef_sort) = false) mfix ->
  List.map (qerase Σ Μ) (qfix_subst mfix) = efix_subst (erase_fix_bodies Σ Μ mfix).
Proof.
  intros Hall.
  unfold qfix_subst, efix_subst, erase_fix_bodies.
  rewrite length_map.
  assert (Haux : forall n, (n <= #|mfix|)%nat ->
    List.map (qerase Σ Μ)
      ((fix aux (m : nat) : list qterm :=
          match m with
          | 0 => []
          | S m' => qFix mfix m' :: aux m'
          end) n) =
    (fix aux (m : nat) : list eterm :=
       match m with
       | 0 => []
       | S m' =>
           eFix
             (List.map (fun d => if Sort.is_propositional d.(qdef_sort) then eBox
                                 else qerase Σ Μ d.(qdef_body)) mfix) m'
           :: aux m'
       end) n).
  { induction n as [| n IH]; intros Hle; cbn; [reflexivity |].
    f_equal; [| apply IH; lia].
    destruct (nth_error mfix n) as [d|] eqn:Hnth.
    - rewrite Forall_forall in Hall.
      pose proof (Hall d (nth_error_In _ _ Hnth)) as Hds.
      rewrite Hds. reflexivity.
    - exfalso. apply nth_error_None in Hnth. lia. }
  apply Haux. lia.
Qed.

Lemma qerase_qunfold_fix Σ Μ mfix idx d narg fn :
  nth_error mfix idx = Some d ->
  Forall (fun d0 => Sort.is_propositional d0.(qdef_sort) = false) mfix ->
  qunfold_fix mfix idx = Some (narg, fn) ->
  narg = d.(qdef_rarg) /\
  nth_error (erase_fix_bodies Σ Μ mfix) idx = Some (qerase Σ Μ d.(qdef_body)) /\
  qerase Σ Μ fn = esubst (efix_subst (erase_fix_bodies Σ Μ mfix)) 0 (qerase Σ Μ d.(qdef_body)).
Proof.
  intros Hnth Hall Hunf.
  assert (Hsort : Sort.is_propositional d.(qdef_sort) = false).
  { rewrite Forall_forall in Hall. exact (Hall d (nth_error_In _ _ Hnth)). }
  unfold qunfold_fix in Hunf.
  rewrite Hnth in Hunf. injection Hunf as <- <-.
  repeat split.
  - unfold erase_fix_bodies. rewrite nth_error_map, Hnth. cbn. rewrite Hsort. reflexivity.
  - unfold qsubst0. rewrite qerase_qsubst, (qerase_qfix_subst Σ Μ mfix Hall). reflexivity.
Qed.

(** Unfolding a non-propositional [qFix mfix idx] applied to runtime spine [args]
    (with a non-propositional [@ω] constructor at structural argument [narg],
    all mutual-fixpoint members non-propositional, and all application codomains
    non-propositional) simulates in 1 [ered1_full] step! *)
Theorem qerase_fix_sim Σ Μ mfix idx d args narg fn arg ind k u cargs mdecl idecl :
  NoDup (List.map fst Σ.1.(declarations)) ->
  nth_error mfix idx = Some d ->
  Forall (fun d0 => Sort.is_propositional d0.(qdef_sort) = false) mfix ->
  qerase Σ Μ d.(qdef_body) <> eBox ->
  qunfold_fix mfix idx = Some (narg, fn) ->
  Forall (fun a => Sort.is_propositional a.(qaa_scod) = false) args ->
  nth_error args narg = Some arg ->
  arg.(qaa_mult) = MMany ->
  Sort.is_propositional arg.(qaa_sdom) = false ->
  arg.(qaa_arg) = qConstruct ind k u cargs ->
  declared_inductive Σ.1 ind mdecl idecl ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  ered1_full Σ Μ
    (qerase Σ Μ (qmkApps (qFix mfix idx) args))
    (qerase Σ Μ (qmkApps fn args)).
Proof.
  intros Hnd Hnth Hall Hbody_ne Hunf Hcods Harg Hm_arg Hsdom_arg Hctor Hdecl Hisort.
  assert (Hdsort : Sort.is_propositional d.(qdef_sort) = false).
  { rewrite Forall_forall in Hall. exact (Hall d (nth_error_In _ _ Hnth)). }
  rewrite !qerase_qmkApps by exact Hcods.
  destruct (qerase_qunfold_fix Σ Μ mfix idx d narg fn Hnth Hall Hunf)
    as [_ [Hbd_nth Hfn_eq]].
  rewrite Hfn_eq.
  rewrite (qerase_fix_nonprop_eq Σ Μ mfix idx d Hnth Hdsort).
  fold (erase_fix_bodies Σ Μ mfix).
  eapply eredf_fix; [exact Hbd_nth | exact Hbody_ne |].
  rewrite nth_error_map, Harg. cbn.
  unfold erase_app_arg.
  rewrite Hm_arg, (eff_mode_type MMany _ Hsdom_arg), Hctor. cbn.
  rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdecl), Hisort.
  reflexivity.
Qed.

Lemma nth_error_qfix_subst mfix j :
  (j < #|mfix|)%nat ->
  nth_error (qfix_subst mfix) j = Some (qFix mfix (#|mfix| - 1 - j)).
Proof.
  unfold qfix_subst.
  assert (H : forall n j0, (j0 < n)%nat ->
    nth_error
      ((fix aux (m : nat) : list qterm :=
          match m with 0 => [] | S m' => qFix mfix m' :: aux m' end) n) j0 =
    Some (qFix mfix (n - 1 - j0))).
  { induction n as [| n IH]; intros [| j'] Hj; cbn in *; try lia.
    - f_equal. f_equal. lia.
    - rewrite IH by lia. f_equal. f_equal. lia. }
  apply H.
Qed.

Lemma nth_error_efix_subst bodies j :
  (j < #|bodies|)%nat ->
  nth_error (efix_subst bodies) j = Some (eFix bodies (#|bodies| - 1 - j)).
Proof.
  unfold efix_subst.
  assert (H : forall n j0, (j0 < n)%nat ->
    nth_error
      ((fix aux (m : nat) : list eterm :=
          match m with 0 => [] | S m' => eFix bodies m' :: aux m' end) n) j0 =
    Some (eFix bodies (n - 1 - j0))).
  { induction n as [| n IH]; intros [| j'] Hj; cbn in *; try lia.
    - f_equal. f_equal. lia.
    - rewrite IH by lia. f_equal. f_equal. lia. }
  apply H.
Qed.

(** Mixed [Prop]/[Type] mutual fixpoint unfolding: handles mutual fixpoint blocks
    containing propositional partners, provided propositional partner slots do not
    occur free in the erased body [qerase Σ Μ d.(qdef_body)]. *)
Theorem qerase_fix_sim_mixed Σ Μ mfix idx d args narg fn arg ind k u cargs mdecl idecl :
  NoDup (List.map fst Σ.1.(declarations)) ->
  nth_error mfix idx = Some d ->
  Sort.is_propositional d.(qdef_sort) = false ->
  qerase Σ Μ d.(qdef_body) <> eBox ->
  (forall j d_j,
     nth_error mfix j = Some d_j ->
     Sort.is_propositional d_j.(qdef_sort) = true ->
     enoccur (#|mfix| - 1 - j) (qerase Σ Μ d.(qdef_body)) = true) ->
  qunfold_fix mfix idx = Some (narg, fn) ->
  Forall (fun a => Sort.is_propositional a.(qaa_scod) = false) args ->
  nth_error args narg = Some arg ->
  arg.(qaa_mult) = MMany ->
  Sort.is_propositional arg.(qaa_sdom) = false ->
  arg.(qaa_arg) = qConstruct ind k u cargs ->
  declared_inductive Σ.1 ind mdecl idecl ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  ered1_full Σ Μ
    (qerase Σ Μ (qmkApps (qFix mfix idx) args))
    (qerase Σ Μ (qmkApps fn args)).
Proof.
  intros Hnd Hnth Hdsort Hbody_ne Hprop_no Hunf Hcods Harg Hm_arg Hsdom_arg Hctor Hdecl Hisort.
  rewrite !qerase_qmkApps by exact Hcods.
  unfold qunfold_fix in Hunf. rewrite Hnth in Hunf. injection Hunf as <- <-.
  unfold qsubst0. rewrite qerase_qsubst.
  assert (Hsubst_eq :
    esubst (efix_subst (erase_fix_bodies Σ Μ mfix)) 0 (qerase Σ Μ d.(qdef_body)) =
    esubst (List.map (qerase Σ Μ) (qfix_subst mfix)) 0 (qerase Σ Μ d.(qdef_body))).
  { apply enoccur_esubst_many.
    - unfold erase_fix_bodies.
      rewrite efix_subst_length, !length_map, qfix_subst_length. reflexivity.
    - intros j Hneq. rewrite Nat.add_0_r.
      assert (Hj : (j < #|mfix|)%nat).
      { destruct (Nat.lt_ge_cases j #|mfix|) as [Hlt | Hge]; [exact Hlt |].
        exfalso. apply Hneq.
        assert (Hn1 : nth_error (efix_subst (erase_fix_bodies Σ Μ mfix)) j = None).
        { apply nth_error_None. unfold erase_fix_bodies. rewrite efix_subst_length, length_map. exact Hge. }
        assert (Hn2 : nth_error (List.map (qerase Σ Μ) (qfix_subst mfix)) j = None).
        { apply nth_error_None. rewrite length_map, qfix_subst_length. exact Hge. }
        rewrite Hn1, Hn2. reflexivity. }
      set (k' := #|mfix| - 1 - j).
      assert (Hk' : (k' < #|mfix|)%nat) by lia.
      destruct (nth_error mfix k') as [d_k|] eqn:Hnk;
        [| exfalso; apply nth_error_None in Hnk; lia].
      destruct (Sort.is_propositional d_k.(qdef_sort)) eqn:Hdk.
      + replace j with (#|mfix| - 1 - k') by lia.
        exact (Hprop_no k' d_k Hnk Hdk).
      + exfalso. apply Hneq.
        rewrite nth_error_efix_subst by (unfold erase_fix_bodies; rewrite length_map; exact Hj).
        unfold erase_fix_bodies. rewrite length_map.
        rewrite nth_error_map, nth_error_qfix_subst by exact Hj. cbn [option_map].
        fold k'.
        rewrite (qerase_fix_nonprop_eq Σ Μ mfix k' d_k Hnk Hdk).
        reflexivity. }
  rewrite <- Hsubst_eq.
  rewrite (qerase_fix_nonprop_eq Σ Μ mfix idx d Hnth Hdsort).
  fold (erase_fix_bodies Σ Μ mfix).
  eapply eredf_fix; [| exact Hbody_ne |].
  - unfold erase_fix_bodies. rewrite nth_error_map, Hnth. cbn. rewrite Hdsort. reflexivity.
  - rewrite nth_error_map, Harg. cbn.
    unfold erase_app_arg.
    rewrite Hm_arg, (eff_mode_type MMany _ Hsdom_arg), Hctor. cbn.
    rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdecl), Hisort.
    reflexivity.
Qed.

Lemma qerase_qLambda_neq_eBox Σ Μ na ρ sA sB A B body :
  Sort.is_propositional sB = false ->
  qerase Σ Μ (qLambda na ρ sA sB A B body) <> eBox.
Proof.
  intros HsB. cbn. rewrite HsB. discriminate.
Qed.

(** Corollary for fixpoints whose body is a [qLambda] with non-propositional codomain
    (discharging [qerase Σ Μ d.(qdef_body) <> eBox] automatically). *)
Corollary qerase_fix_sim_lambda Σ Μ mfix idx d na ρ sA sB A B body args narg fn arg ind k u cargs mdecl idecl :
  NoDup (List.map fst Σ.1.(declarations)) ->
  nth_error mfix idx = Some d ->
  Forall (fun d0 => Sort.is_propositional d0.(qdef_sort) = false) mfix ->
  d.(qdef_body) = qLambda na ρ sA sB A B body ->
  Sort.is_propositional sB = false ->
  qunfold_fix mfix idx = Some (narg, fn) ->
  Forall (fun a => Sort.is_propositional a.(qaa_scod) = false) args ->
  nth_error args narg = Some arg ->
  arg.(qaa_mult) = MMany ->
  Sort.is_propositional arg.(qaa_sdom) = false ->
  arg.(qaa_arg) = qConstruct ind k u cargs ->
  declared_inductive Σ.1 ind mdecl idecl ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  ered1_full Σ Μ
    (qerase Σ Μ (qmkApps (qFix mfix idx) args))
    (qerase Σ Μ (qmkApps fn args)).
Proof.
  intros Hnd Hnth Hall Hlam HsB Hunf Hcods Harg Hm_arg Hsdom_arg Hctor Hdecl Hisort.
  eapply qerase_fix_sim; try eassumption.
  rewrite Hlam. apply qerase_qLambda_neq_eBox. exact HsB.
Qed.
