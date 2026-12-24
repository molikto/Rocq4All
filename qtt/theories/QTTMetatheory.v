(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Core Structural Metatheory

    Proves the core structural metatheory of [qtyping] and [qconv]:
    1. Syntactic lifting and substitution algebra on [qterm] and [qcontext].
    2. Context multiplicity monotonicity ([qtyping_ctx_mono], [qconv_ctx_mono]).
    3. QTT weakening ([qlift_typing], [qlift_qconv]).
    4. QTT semiring substitution ([qsubslet], [qsubst_typing], [qsubst_qconv],
       and single-variable corollaries [qsubst1_typing], [qsubst1_let_typing]).
    5. QTT inversion lemmas through [qtype_Conv]/[qtype_Raise]/[qtype_Lower]
       via [qsubty_chain] ([qtype_Lambda_inv], [qtype_LetIn_inv], [qtype_App_inv],
       [qtype_Construct_inv], [qtype_Fix_inv], [qtype_Case_inv], [qtype_Proj_inv]). *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICClosed PCUICOnFreeVars PCUICEquality PCUICCumulativitySpec PCUICTyping
  PCUICSigmaCalculus PCUICClosedConv PCUICClosedTyp PCUICCumulSize
  PCUICRenameDef PCUICRenameConv PCUICRenameTyp PCUICWeakeningConv PCUICWeakeningTyp
  PCUICInstDef PCUICInstConv PCUICInstTyp PCUICSubslet PCUICSubstitution
  PCUICGuardObligations PCUICFixObligationSubst PCUICGuardSpecification PCUICCtxInst.
From MetaRocq.QTT Require Export QTTMult QTTSyntax QTTTyping.

Set Default Goal Selector "!".

(* ========================================================================= *)
(** * Section 1: Syntactic Lifting & Substitution Algebra on [qterm]         *)
(* ========================================================================= *)

(** Helper lemmas for [map_predicate_k] on plain PCUIC predicates. *)

Lemma map_predicate_k_lift_0 k (p : predicate term) :
  map_predicate_k id (lift 0) k p = p.
Proof.
  destruct p; unfold map_predicate_k; cbn.
  f_equal.
  - induction pparams; cbn; [reflexivity | f_equal; [apply lift0_id | exact IHpparams]].
  - induction pindices; cbn; [reflexivity | f_equal; [apply lift0_id | exact IHpindices]].
  - apply lift0_id.
Qed.

Lemma map_predicate_k_simpl_lift n k p0 i (p : predicate term) :
  i <= k + n -> k <= i ->
  map_predicate_k id (lift p0) i (map_predicate_k id (lift n) k p) =
  map_predicate_k id (lift (p0 + n)) k p.
Proof.
  intros H1 H2. destruct p; unfold map_predicate_k; cbn.
  f_equal.
  - rewrite map_map. apply map_ext. intro x. apply simpl_lift; lia.
  - rewrite map_map. apply map_ext. intro x. apply simpl_lift; lia.
  - apply simpl_lift; lia.
Qed.

Lemma map_predicate_k_permute_lift n k p0 i (p : predicate term) :
  i <= k ->
  map_predicate_k id (lift p0) i (map_predicate_k id (lift n) k p) =
  map_predicate_k id (lift n) (k + p0) (map_predicate_k id (lift p0) i p).
Proof.
  intros H. destruct p; unfold map_predicate_k; cbn.
  f_equal.
  - rewrite !map_map. apply map_ext. intro x. apply permute_lift; lia.
  - rewrite !map_map. apply map_ext. intro x. apply permute_lift; lia.
  - rewrite Nat.add_assoc. apply permute_lift; lia.
Qed.

Lemma map_predicate_k_subst_empty k (p : predicate term) :
  map_predicate_k id (subst []) k p = p.
Proof.
  destruct p; unfold map_predicate_k; cbn.
  f_equal.
  - induction pparams; cbn; [reflexivity | f_equal; [apply subst_empty | exact IHpparams]].
  - induction pindices; cbn; [reflexivity | f_equal; [apply subst_empty | exact IHpindices]].
  - apply subst_empty.
Qed.

Lemma map_predicate_k_simpl_subst_rec N n p0 k (p : predicate term) :
  p0 <= n + k -> k <= p0 ->
  map_predicate_k id (subst N) p0 (map_predicate_k id (lift (#|N| + n)) k p) =
  map_predicate_k id (lift n) k p.
Proof.
  intros H1 H2. destruct p; unfold map_predicate_k; cbn.
  f_equal.
  - rewrite map_map. apply map_ext. intro x. apply simpl_subst_rec; lia.
  - rewrite map_map. apply map_ext. intro x. apply simpl_subst_rec; lia.
  - apply simpl_subst_rec; lia.
Qed.

Lemma map_predicate_k_commut_lift_subst_rec N n p0 k (p : predicate term) :
  k <= p0 ->
  map_predicate_k id (lift n) k (map_predicate_k id (subst N) p0 p) =
  map_predicate_k id (subst N) (p0 + n) (map_predicate_k id (lift n) k p).
Proof.
  intros H. destruct p; unfold map_predicate_k; cbn.
  f_equal.
  - rewrite !map_map. apply map_ext. intro x. apply commut_lift_subst_rec; lia.
  - rewrite !map_map. apply map_ext. intro x. apply commut_lift_subst_rec; lia.
  - rewrite Nat.add_assoc. apply commut_lift_subst_rec; lia.
Qed.

Lemma map_predicate_k_distr_lift_subst_rec N n p0 k (p : predicate term) :
  map_predicate_k id (lift n) (p0 + k) (map_predicate_k id (subst N) p0 p) =
  map_predicate_k id (subst (List.map (lift n k) N)) p0
    (map_predicate_k id (lift n) (p0 + #|N| + k) p).
Proof.
  destruct p; unfold map_predicate_k; cbn.
  f_equal.
  - rewrite !map_map. apply map_ext. intro x. apply distr_lift_subst_rec.
  - rewrite !map_map. apply map_ext. intro x. apply distr_lift_subst_rec.
  - replace (#|pcontext| + (p0 + k)) with ((#|pcontext| + p0) + k) by lia.
    replace (#|pcontext| + (p0 + #|N| + k)) with ((#|pcontext| + p0) + #|N| + k) by lia.
    apply distr_lift_subst_rec.
Qed.

Lemma map_predicate_k_distr_subst_rec N P n p0 (p : predicate term) :
  map_predicate_k id (subst P) (p0 + n) (map_predicate_k id (subst N) p0 p) =
  map_predicate_k id (subst (List.map (subst P n) N)) p0
    (map_predicate_k id (subst P) (p0 + #|N| + n) p).
Proof.
  destruct p; unfold map_predicate_k; cbn.
  f_equal.
  - rewrite !map_map. apply map_ext. intro x. apply distr_subst_rec.
  - rewrite !map_map. apply map_ext. intro x. apply distr_subst_rec.
  - replace (#|pcontext| + (p0 + n)) with ((#|pcontext| + p0) + n) by lia.
    replace (#|pcontext| + (p0 + #|N| + n)) with ((#|pcontext| + p0) + #|N| + n) by lia.
    apply distr_subst_rec.
Qed.

Lemma map_predicate_k_subst_app_simpl l l' k (p : predicate term) :
  map_predicate_k id (subst (l ++ l')) k p =
  map_predicate_k id (subst l) k (map_predicate_k id (subst l') (k + #|l|) p).
Proof.
  destruct p; unfold map_predicate_k; cbn.
  f_equal.
  - rewrite !map_map. apply map_ext. intro x. apply subst_app_simpl.
  - rewrite !map_map. apply map_ext. intro x. apply subst_app_simpl.
  - replace (#|pcontext| + (k + #|l|)) with ((#|pcontext| + k) + #|l|) by lia.
    apply subst_app_simpl.
Qed.

(** Basic [qRel] reduction lemmas for [qlift] and [qsubst]. *)

Lemma qlift_rel_ge n k i : k <= i -> qlift n k (qRel i) = qRel (n + i).
Proof.
  intros H. cbn. destruct (Nat.leb_spec k i); [reflexivity | lia].
Qed.

Lemma qlift_rel_lt n k i : i < k -> qlift n k (qRel i) = qRel i.
Proof.
  intros H. cbn. destruct (Nat.leb_spec k i); [lia | reflexivity].
Qed.

Lemma qsubst_rel_lt s k i : i < k -> qsubst s k (qRel i) = qRel i.
Proof.
  intros H. cbn. destruct (Nat.leb_spec k i); [lia | reflexivity].
Qed.

Lemma qsubst_rel_gt s k i : i >= k + #|s| -> qsubst s k (qRel i) = qRel (i - #|s|).
Proof.
  intros H. cbn. destruct (Nat.leb_spec k i); [| lia].
  destruct (nth_error s (i - k)) eqn:Hnth; [| reflexivity].
  apply nth_error_Some_length in Hnth. lia.
Qed.

Lemma qsubst_rel_eq s k j t i :
  nth_error s j = Some t -> i = k + j ->
  qsubst s k (qRel i) = qlift0 k t.
Proof.
  intros Hnth ->. cbn.
  destruct (Nat.leb_spec k (k + j)); [| lia].
  replace (k + j - k) with j by lia.
  rewrite Hnth. reflexivity.
Qed.

(** Core lifting and substitution identities on [qterm]. *)

Lemma qlift_0 : forall k t, qlift 0 k t = t.
Proof.
  intros k t. revert k.
  induction t using qterm_rect_all; intros k0; cbn;
    try reflexivity;
    try (f_equal; auto; fail).
  - destruct (Nat.leb k0 n); reflexivity.
  - f_equal. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal; [apply map_predicate_k_lift_0 | apply IHt |].
    induction X; cbn; [reflexivity |].
    f_equal; [destruct x; unfold qlift_branch; cbn in *; f_equal; auto | exact IHX].
  - f_equal; [| apply IHt].
    induction pars; cbn; [reflexivity | f_equal; [apply lift0_id | exact IHpars]].
  - f_equal. generalize (#|mfix| + k0) as kk. intros kk.
    induction X; cbn; [reflexivity |].
    f_equal; [destruct x, p; unfold qlift_def; cbn in *; f_equal; auto | exact IHX].
Qed.

Lemma qlift0_0 t : qlift0 0 t = t.
Proof. apply qlift_0. Qed.

Lemma qsimpl_lift :
  forall t n k p i,
    i <= k + n -> k <= i ->
    qlift p i (qlift n k t) = qlift (p + n) k t.
Proof.
  induction t using qterm_rect_all; intros n0 k0 p0 i0 H1 H2; cbn;
    try reflexivity.
  - destruct (Nat.leb_spec k0 n).
    + destruct (Nat.leb_spec i0 (n0 + n)); [f_equal; lia | lia].
    + destruct (Nat.leb_spec i0 n); [lia | reflexivity].
  - f_equal; auto.
  - f_equal; [apply IHt1; lia | apply IHt2; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal; [apply map_predicate_k_simpl_lift; lia | apply IHt; lia |].
    rewrite map_map. induction X as [| x xs Hx X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_branch; cbn. f_equal. apply Hx; lia.
  - f_equal; [| apply IHt; lia].
    rewrite map_map. apply map_ext. intro x. apply simpl_lift; lia.
  - f_equal. rewrite map_map, length_map.
    assert (Hlen : #|mfix| + i0 <= (#|mfix| + k0) + n0 /\ #|mfix| + k0 <= #|mfix| + i0) by lia.
    generalize (#|mfix| + k0) (#|mfix| + i0) Hlen. clear Hlen.
    intros kk ii [Hk1 Hk2].
    induction X as [| x xs [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_def; cbn.
    f_equal; [apply Ht; lia | apply Hb; lia].
Qed.

Lemma qsimpl_lift0 t n : qlift0 (S n) t = qlift0 1 (qlift0 n t).
Proof.
  unfold qlift0. rewrite qsimpl_lift; [reflexivity | lia | lia].
Qed.

Lemma qlift_qlift :
  forall t n k p i,
    i <= k ->
    qlift p i (qlift n k t) = qlift n (k + p) (qlift p i t).
Proof.
  induction t using qterm_rect_all; intros n0 k0 p0 i0 H; cbn;
    try reflexivity.
  - destruct (Nat.leb_spec k0 n), (Nat.leb_spec i0 n); try lia.
    + destruct (Nat.leb_spec i0 (n0 + n)), (Nat.leb_spec (k0 + p0) (p0 + n)); try lia.
      f_equal; lia.
    + destruct (Nat.leb_spec (k0 + p0) (p0 + n)); try lia. reflexivity.
    + destruct (Nat.leb_spec (k0 + p0) n); try lia. reflexivity.
  - f_equal; auto.
  - f_equal; [apply IHt1; lia | apply IHt2; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal; [apply map_predicate_k_permute_lift; lia | apply IHt; lia |].
    rewrite !map_map. induction X as [| x xs Hx X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_branch; cbn. f_equal.
    rewrite Nat.add_assoc. apply Hx; lia.
  - f_equal; [| apply IHt; lia].
    rewrite !map_map. apply map_ext. intro x. apply permute_lift; lia.
  - f_equal. rewrite !map_map, !length_map.
    assert (Hkk : #|mfix| + i0 <= #|mfix| + k0) by lia.
    replace (#|mfix| + (k0 + p0)) with ((#|mfix| + k0) + p0) by lia.
    generalize (#|mfix| + k0) (#|mfix| + i0) Hkk. clear Hkk.
    intros kk ii Hkk.
    induction X as [| x xs [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_def; cbn.
    f_equal; [apply Ht; lia | apply Hb; lia].
Qed.

Lemma qsubst_empty : forall k t, qsubst [] k t = t.
Proof.
  intros k t. revert k.
  induction t using qterm_rect_all; intros k0; cbn;
    try reflexivity;
    try (f_equal; auto; fail).
  - destruct (Nat.leb_spec k0 n); [| reflexivity].
    rewrite nth_error_nil. f_equal; lia.
  - f_equal. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal; [apply map_predicate_k_subst_empty | apply IHt |].
    induction X; cbn; [reflexivity |].
    f_equal; [destruct x; unfold qlift_branch; cbn in *; f_equal; auto | exact IHX].
  - f_equal; [| apply IHt].
    induction pars; cbn; [reflexivity | f_equal; [apply subst_empty | exact IHpars]].
  - f_equal. generalize (#|mfix| + k0) as kk. intros kk.
    induction X; cbn; [reflexivity |].
    f_equal; [destruct x, p; unfold qlift_def; cbn in *; f_equal; auto | exact IHX].
Qed.

Lemma qsimpl_subst_rec :
  forall t s n p k,
    p <= n + k -> k <= p ->
    qsubst s p (qlift (#|s| + n) k t) = qlift n k t.
Proof.
  induction t using qterm_rect_all; intros s0 n0 p0 k0 H1 H2; cbn;
    try reflexivity.
  - destruct (Nat.leb_spec k0 n).
    + destruct (Nat.leb_spec p0 (#|s0| + n0 + n)); [| lia].
      destruct (nth_error s0 (#|s0| + n0 + n - p0)) eqn:Hnth.
      * apply nth_error_Some_length in Hnth. lia.
      * f_equal; lia.
    + destruct (Nat.leb_spec p0 n); [lia | reflexivity].
  - f_equal; apply IHt; lia.
  - f_equal; [apply IHt1; lia | apply IHt2; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal; [| apply IHt; lia |].
    + replace (#|s0| + n0) with (#|List.map forget s0| + n0) by (rewrite length_map; reflexivity).
      apply map_predicate_k_simpl_subst_rec; lia.
    + rewrite map_map. induction X as [| x xs Hx X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal. apply Hx; lia.
  - f_equal; [| apply IHt; lia].
    rewrite map_map. apply map_ext. intro x.
    replace (#|s0| + n0) with (#|List.map forget s0| + n0) by (rewrite length_map; reflexivity).
    apply simpl_subst_rec; lia.
  - f_equal. rewrite map_map, length_map.
    assert (Hlen : #|mfix| + p0 <= n0 + (#|mfix| + k0) /\ #|mfix| + k0 <= #|mfix| + p0) by lia.
    generalize (#|mfix| + k0) (#|mfix| + p0) Hlen. clear Hlen.
    intros kk pp [Hk1 Hk2].
    induction X as [| x xs [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_def; cbn.
    f_equal; [apply Ht; lia | apply Hb; lia].
Qed.

Lemma qsimpl_subst s t n p :
  p <= n ->
  qsubst s p (qlift0 (#|s| + n) t) = qlift0 n t.
Proof.
  intros H. unfold qlift0.
  apply qsimpl_subst_rec; lia.
Qed.

Lemma qsimpl_subst_k s t k p :
  p = #|s| ->
  qsubst s k (qlift p k t) = t.
Proof.
  intros ->.
  replace #|s| with (#|s| + 0) by lia.
  rewrite qsimpl_subst_rec; [apply qlift_0 | lia | lia].
Qed.

Lemma qcommut_lift_subst_rec :
  forall t s n p k,
    k <= p ->
    qlift n k (qsubst s p t) = qsubst s (p + n) (qlift n k t).
Proof.
  induction t using qterm_rect_all; intros s0 n0 p0 k0 H; cbn;
    try reflexivity.
  - destruct (Nat.leb_spec p0 n), (Nat.leb_spec k0 n); try lia.
    + destruct (Nat.leb_spec (p0 + n0) (n0 + n)); [| lia].
      replace (n0 + n - (p0 + n0)) with (n - p0) by lia.
      destruct (nth_error s0 (n - p0)) as [b|] eqn:Hnth.
      * unfold qlift0. rewrite qsimpl_lift; [f_equal; lia | lia | lia].
      * apply nth_error_None in Hnth.
        cbn. destruct (Nat.leb_spec k0 (n - #|s0|)); [f_equal; lia | lia].
    + destruct (Nat.leb_spec (p0 + n0) (n0 + n)); [lia |].
      cbn. destruct (Nat.leb_spec k0 n); [reflexivity | lia].
    + destruct (Nat.leb_spec (p0 + n0) n); [lia |].
      cbn. destruct (Nat.leb_spec k0 n); [lia | reflexivity].
  - f_equal; apply IHt; lia.
  - f_equal; [apply IHt1; lia | apply IHt2; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal; [apply map_predicate_k_commut_lift_subst_rec; lia | apply IHt; lia |].
    rewrite !map_map. induction X as [| x xs Hx X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_branch; cbn. f_equal.
    rewrite Nat.add_assoc. apply Hx; lia.
  - f_equal; [| apply IHt; lia].
    rewrite !map_map. apply map_ext. intro x. apply commut_lift_subst_rec; lia.
  - f_equal. rewrite !map_map, !length_map.
    assert (Hkk : #|mfix| + k0 <= #|mfix| + p0) by lia.
    replace (#|mfix| + (p0 + n0)) with ((#|mfix| + p0) + n0) by lia.
    generalize (#|mfix| + k0) (#|mfix| + p0) Hkk. clear Hkk.
    intros kk pp Hkk.
    induction X as [| x xs [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_def; cbn.
    f_equal; [apply Ht; lia | apply Hb; lia].
Qed.

Lemma qdistr_lift_subst_rec :
  forall t s n p k,
    qlift n (p + k) (qsubst s p t) =
    qsubst (List.map (qlift n k) s) p (qlift n (p + #|s| + k) t).
Proof.
  induction t using qterm_rect_all; intros s0 n0 p0 k0; cbn;
    try reflexivity.
  - destruct (Nat.leb_spec p0 n).
    + destruct (Nat.leb_spec (p0 + #|s0| + k0) n).
      * destruct (Nat.leb_spec p0 (n0 + n)); [| lia].
        destruct (nth_error s0 (n - p0)) eqn:Hnth.
        { apply nth_error_Some_length in Hnth. lia. }
        destruct (nth_error (List.map (qlift n0 k0) s0) (n0 + n - p0)) eqn:Hnth2.
        { apply nth_error_Some_length in Hnth2. rewrite length_map in Hnth2. lia. }
        rewrite length_map. cbn.
        destruct (Nat.leb_spec (p0 + k0) (n - #|s0|)); [f_equal; lia | lia].
      * destruct (Nat.leb_spec p0 n); [| lia].
        rewrite nth_error_map.
        destruct (nth_error s0 (n - p0)) as [b|] eqn:Hnth.
        { cbn. unfold qlift0. rewrite (qlift_qlift b n0 k0 p0 0); [| lia].
          f_equal; lia. }
        { apply nth_error_None in Hnth. cbn. rewrite length_map.
          destruct (Nat.leb_spec (p0 + k0) (n - #|s0|)); [lia | reflexivity]. }
    + destruct (Nat.leb_spec (p0 + #|s0| + k0) n); [lia |].
      destruct (Nat.leb_spec p0 n); [lia |].
      cbn. destruct (Nat.leb_spec (p0 + k0) n); [lia | reflexivity].
  - f_equal; apply IHt.
  - f_equal; [apply IHt1 | apply (IHt2 s0 n0 (S p0) k0)].
  - f_equal; [apply IHt1 | apply (IHt2 s0 n0 (S p0) k0) | apply (IHt3 s0 n0 (S p0) k0)].
  - f_equal; [apply IHt1 | apply IHt2 | apply (IHt3 s0 n0 (S p0) k0) | apply (IHt4 s0 n0 (S p0) k0)].
  - f_equal; [apply IHt1 | apply (IHt2 s0 n0 (S p0) k0) | apply IHt3 | apply IHt4].
  - f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - f_equal; [| apply IHt |].
    + replace (List.map forget (List.map (qlift n0 k0) s0))
        with (List.map (lift n0 k0) (List.map forget s0)).
      * rewrite <- (length_map forget s0). apply map_predicate_k_distr_lift_subst_rec.
      * rewrite !map_map. apply map_ext. intro x. symmetry; apply forget_qlift.
    + rewrite !map_map. induction X as [| x xs Hx X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal.
      replace (#|qb_ctx x| + (p0 + k0)) with ((#|qb_ctx x| + p0) + k0) by lia.
      replace (#|qb_ctx x| + (p0 + #|s0| + k0)) with ((#|qb_ctx x| + p0) + #|s0| + k0) by lia.
      apply Hx.
  - f_equal; [| apply IHt].
    replace (List.map forget (List.map (qlift n0 k0) s0))
      with (List.map (lift n0 k0) (List.map forget s0)).
    + rewrite <- (length_map forget s0).
      generalize (List.map forget s0) as sf. intros sf.
      rewrite !map_map. apply map_ext. intro x. apply distr_lift_subst_rec.
    + rewrite !map_map. apply map_ext. intro x. symmetry; apply forget_qlift.
  - f_equal. rewrite !map_map, !length_map.
    replace (#|mfix| + (p0 + k0)) with ((#|mfix| + p0) + k0) by lia.
    replace (#|mfix| + (p0 + #|s0| + k0)) with ((#|mfix| + p0) + #|s0| + k0) by lia.
    generalize (#|mfix| + p0) as pp. intros pp.
    induction X as [| x xs [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_def; cbn.
    f_equal; [apply Ht | apply Hb].
Qed.

Lemma qdistr_lift_subst t s n k :
  qlift n k (qsubst0 s t) =
  qsubst0 (List.map (qlift n k) s) (qlift n (#|s| + k) t).
Proof.
  unfold qsubst0.
  exact (qdistr_lift_subst_rec t s n 0 k).
Qed.

Lemma qlift_qsubst1 n k u t :
  qlift n k (qsubst1 u 0 t) = qsubst1 (qlift n k u) 0 (qlift n (S k) t).
Proof.
  unfold qsubst1.
  change (qsubst [u] 0 t) with (qsubst0 [u] t).
  rewrite qdistr_lift_subst. cbn. reflexivity.
Qed.

Lemma qdistr_subst_rec :
  forall t s P n p,
    qsubst P (p + n) (qsubst s p t) =
    qsubst (List.map (qsubst P n) s) p (qsubst P (p + #|s| + n) t).
Proof.
  induction t using qterm_rect_all; intros s0 P0 n0 p0;
    try (cbn; reflexivity).
  - (* qRel *)
    cbn [qsubst].
    destruct (Nat.leb_spec p0 n).
    + destruct (nth_error s0 (n - p0)) as [b|] eqn:Hnth.
      * assert (Hnlt : n < p0 + #|s0| + n0).
        { apply nth_error_Some_length in Hnth. lia. }
        destruct (Nat.leb_spec (p0 + #|s0| + n0) n); [lia |].
        cbn [qsubst]. destruct (Nat.leb_spec p0 n); [| lia].
        rewrite nth_error_map, Hnth. cbn.
        unfold qlift0.
        rewrite (qcommut_lift_subst_rec b P0 p0 n0 0); [| lia].
        f_equal; lia.
      * apply nth_error_None in Hnth.
        destruct (Nat.leb_spec (p0 + #|s0| + n0) n).
        -- destruct (nth_error P0 (n - (p0 + #|s0| + n0))) as [c|] eqn:HnthP.
           ++ cbn [qsubst].
              destruct (Nat.leb_spec (p0 + n0) (n - #|s0|)); [| lia].
              replace (n - #|s0| - (p0 + n0)) with (n - (p0 + #|s0| + n0)) by lia.
              rewrite HnthP.
              unfold qlift0.
              replace (p0 + #|s0| + n0) with (#|List.map (qsubst P0 n0) s0| + (p0 + n0))
                by (rewrite length_map; lia).
              rewrite qsimpl_subst_rec; [reflexivity | lia | lia].
           ++ cbn [qsubst].
              destruct (Nat.leb_spec (p0 + n0) (n - #|s0|)); [| lia].
              replace (n - #|s0| - (p0 + n0)) with (n - (p0 + #|s0| + n0)) by lia.
              rewrite HnthP.
              apply nth_error_None in HnthP.
              destruct (Nat.leb_spec p0 (n - #|P0|)); [| lia].
              destruct (nth_error (List.map (qsubst P0 n0) s0) (n - #|P0| - p0)) eqn:Hnth2.
              { apply nth_error_Some_length in Hnth2. rewrite length_map in Hnth2. lia. }
              rewrite length_map. f_equal; lia.
        -- cbn [qsubst].
           destruct (Nat.leb_spec (p0 + n0) (n - #|s0|)); [lia |].
           destruct (Nat.leb_spec p0 n); [| lia].
           rewrite nth_error_map.
           destruct (nth_error s0 (n - p0)) eqn:Hnth2.
           { apply nth_error_Some_length in Hnth2. lia. }
           rewrite length_map. reflexivity.
    + destruct (Nat.leb_spec (p0 + #|s0| + n0) n); [lia |].
      cbn [qsubst].
      destruct (Nat.leb_spec (p0 + n0) n); [lia |].
      destruct (Nat.leb_spec p0 n); [lia | reflexivity].
  - cbn; f_equal; apply IHt.
  - cbn; f_equal; [apply IHt1 | apply (IHt2 s0 P0 n0 (S p0))].
  - cbn; f_equal; [apply IHt1 | apply (IHt2 s0 P0 n0 (S p0)) | apply (IHt3 s0 P0 n0 (S p0))].
  - cbn; f_equal; [apply IHt1 | apply IHt2 | apply (IHt3 s0 P0 n0 (S p0)) | apply (IHt4 s0 P0 n0 (S p0))].
  - cbn; f_equal; [apply IHt1 | apply (IHt2 s0 P0 n0 (S p0)) | apply IHt3 | apply IHt4].
  - cbn; f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn; f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn; f_equal; [| apply IHt |].
    + replace (List.map forget (List.map (qsubst P0 n0) s0))
        with (List.map (subst (List.map forget P0) n0) (List.map forget s0)).
      * rewrite <- (length_map forget s0). apply map_predicate_k_distr_subst_rec.
      * rewrite !map_map. apply map_ext. intro x. symmetry; apply forget_qsubst.
    + rewrite !map_map. induction X as [| x xs Hx X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal.
      replace (#|qb_ctx x| + (p0 + n0)) with ((#|qb_ctx x| + p0) + n0) by lia.
      replace (#|qb_ctx x| + (p0 + #|s0| + n0)) with ((#|qb_ctx x| + p0) + #|s0| + n0) by lia.
      apply Hx.
  - cbn; f_equal; [| apply IHt].
    replace (List.map forget (List.map (qsubst P0 n0) s0))
      with (List.map (subst (List.map forget P0) n0) (List.map forget s0)).
    + rewrite <- (length_map forget s0).
      generalize (List.map forget s0) as sf. intros sf.
      rewrite !map_map. apply map_ext. intro x. apply distr_subst_rec.
    + rewrite !map_map. apply map_ext. intro x. symmetry; apply forget_qsubst.
  - cbn; f_equal. rewrite !map_map, !length_map.
    replace (#|mfix| + (p0 + n0)) with ((#|mfix| + p0) + n0) by lia.
    replace (#|mfix| + (p0 + #|s0| + n0)) with ((#|mfix| + p0) + #|s0| + n0) by lia.
    generalize (#|mfix| + p0) as pp. intros pp.
    induction X as [| x xs [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_def; cbn.
    f_equal; [apply Ht | apply Hb].
Qed.

Lemma qdistr_subst P s t k :
  qsubst P k (qsubst0 s t) =
  qsubst0 (List.map (qsubst P k) s) (qsubst P (#|s| + k) t).
Proof.
  unfold qsubst0.
  exact (qdistr_subst_rec t s P k 0).
Qed.

Lemma qsubst_qsubst1 P k u t :
  qsubst P k (qsubst1 u 0 t) = qsubst1 (qsubst P k u) 0 (qsubst P (S k) t).
Proof.
  unfold qsubst1.
  change (qsubst [u] 0 t) with (qsubst0 [u] t).
  rewrite qdistr_subst. cbn. reflexivity.
Qed.

Lemma qsubst_app_simpl :
  forall t l l' k,
    qsubst (l ++ l') k t = qsubst l k (qsubst l' (k + #|l|) t).
Proof.
  induction t using qterm_rect_all; intros l l' k0;
    try (cbn; reflexivity).
  - (* qRel *)
    cbn [qsubst].
    destruct (Nat.leb_spec k0 n).
    + destruct (Nat.leb_spec (k0 + #|l|) n).
      * rewrite nth_error_app2; [| lia].
        replace (n - (k0 + #|l|)) with (n - k0 - #|l|) by lia.
        destruct (nth_error l' (n - k0 - #|l|)) as [b|] eqn:Hnth.
        -- replace (k0 + #|l|) with (#|l| + k0) by lia.
           rewrite qsimpl_subst; [reflexivity | lia].
        -- apply nth_error_None in Hnth.
           cbn [qsubst]. destruct (Nat.leb_spec k0 (n - #|l'|)); [| lia].
           destruct (nth_error l (n - #|l'| - k0)) eqn:Hnth2.
           { apply nth_error_Some_length in Hnth2. lia. }
           rewrite length_app. f_equal; lia.
      * rewrite nth_error_app1; [| lia].
        cbn [qsubst]. destruct (Nat.leb_spec k0 n); [| lia].
        destruct (nth_error l (n - k0)) eqn:Hnth; [reflexivity |].
        apply nth_error_None in Hnth. lia.
    + destruct (Nat.leb_spec (k0 + #|l|) n); [lia |].
      cbn [qsubst]. destruct (Nat.leb_spec k0 n); [lia | reflexivity].
  - cbn; f_equal; apply IHt.
  - cbn; f_equal; [apply IHt1 | apply (IHt2 l l' (S k0))].
  - cbn; f_equal; [apply IHt1 | apply (IHt2 l l' (S k0)) | apply (IHt3 l l' (S k0))].
  - cbn; f_equal; [apply IHt1 | apply IHt2 | apply (IHt3 l l' (S k0)) | apply (IHt4 l l' (S k0))].
  - cbn; f_equal; [apply IHt1 | apply (IHt2 l l' (S k0)) | apply IHt3 | apply IHt4].
  - cbn; f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn; f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn; f_equal; [| apply IHt |].
    + rewrite map_app, <- (length_map forget l).
      apply map_predicate_k_subst_app_simpl.
    + rewrite !map_map. induction X as [| x xs Hx X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal.
      replace (#|qb_ctx x| + (k0 + #|l|)) with ((#|qb_ctx x| + k0) + #|l|) by lia.
      apply Hx.
  - cbn; f_equal; [| apply IHt].
    rewrite map_app, map_map. apply map_ext. intro x.
    rewrite <- (length_map forget l). apply subst_app_simpl.
  - cbn; f_equal. rewrite !map_map, !length_map.
    replace (#|mfix| + (k0 + #|l|)) with ((#|mfix| + k0) + #|l|) by lia.
    generalize (#|mfix| + k0) as kk. intros kk.
    induction X as [| x xs [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_def; cbn.
    f_equal; [apply Ht | apply Hb].
Qed.

(** Key helper for substituting a variable inside [Δ]:
    [qsubst s k (qlift0 (k + S j) t) = qlift0 k (qsubst0 (skipn (S j) s) t)]
    whenever [j < #|s|]. *)
Lemma qsubst_qlift0_skipn s k j t :
  j < #|s| ->
  qsubst s k (qlift0 (k + S j) t) = qlift0 k (qsubst0 (skipn (S j) s) t).
Proof.
  intros Hj.
  rewrite <- (firstn_skipn (S j) s) at 1.
  rewrite qsubst_app_simpl.
  assert (Hlen : #|firstn (S j) s| = S j) by (rewrite length_firstn; lia).
  rewrite Hlen.
  unfold qlift0.
  replace (qlift (k + S j) 0 t) with (qlift (S j + k) 0 t) by (f_equal; lia).
  rewrite <- (qsimpl_lift t k 0 (S j) k); [| lia | lia].
  rewrite <- (qcommut_lift_subst_rec (qlift k 0 t) (skipn (S j) s) (S j) k k); [| lia].
  rewrite (qsimpl_subst_k (firstn (S j) s) _ k (S j) (eq_sym Hlen)).
  unfold qsubst0.
  rewrite (qcommut_lift_subst_rec t (skipn (S j) s) k 0 0); [| lia].
  reflexivity.
Qed.

(** Closedness via [forget]: any [qterm] whose [forget] is [closedn k] is
    invariant under [qlift n k] and [qsubst s k]. *)

Lemma qlift_closed :
  forall t n k, closedn k (forget t) = true -> qlift n k t = t.
Proof.
  induction t using qterm_rect_all; intros n0 k0 Hcl; cbn in *;
    try reflexivity.
  - apply Nat.ltb_lt in Hcl. destruct (Nat.leb_spec k0 n); [lia | reflexivity].
  - f_equal; apply IHt; exact Hcl.
  - apply andb_and in Hcl as [H1 H2]. f_equal; [apply IHt1 | apply IHt2]; assumption.
  - apply andb_and in Hcl as [[H1 H2]%andb_and H3].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3]; assumption.
  - apply andb_and in Hcl as [[[H1 H2]%andb_and H3]%andb_and H4].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4]; assumption.
  - apply andb_and in Hcl as [[[H1 H2]%andb_and H3]%andb_and H4].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4]; assumption.
  - f_equal. rewrite forallb_map in Hcl.
    induction X; cbn in *; [reflexivity |].
    apply andb_and in Hcl as [Hx Hxs]. f_equal; [apply p; exact Hx | apply IHX; exact Hxs].
  - f_equal. rewrite forallb_map in Hcl.
    induction X; cbn in *; [reflexivity |].
    apply andb_and in Hcl as [Hx Hxs]. f_equal; [apply p; exact Hx | apply IHX; exact Hxs].
  - apply andb_and in Hcl as [[Hp Hc]%andb_and Hbrs].
    f_equal.
    + destruct p; unfold test_predicate_k, map_predicate_k in *; cbn in *.
      clear Hbrs.
      apply andb_and in Hp as [[[Hpars Hinds]%andb_and _]%andb_and Hret].
      f_equal.
      * clear -Hpars. induction pparams; cbn in *; [reflexivity |].
        apply andb_and in Hpars as [H1 H2]. f_equal; [apply lift_closed; exact H1 | exact (IHpparams H2)].
      * clear -Hinds. induction pindices; cbn in *; [reflexivity |].
        apply andb_and in Hinds as [H1 H2]. f_equal; [apply lift_closed; exact H1 | exact (IHpindices H2)].
      * apply lift_closed; exact Hret.
    + apply IHt; exact Hc.
    + rewrite forallb_map in Hbrs.
      induction X as [| x xs Hx X' IHX]; cbn in *; [reflexivity |].
      apply andb_and in Hbrs as [Hb Hbs].
      f_equal; [| apply IHX; exact Hbs].
      destruct x; unfold qlift_branch, forget_branch, test_branch_k in *; cbn in *.
      apply andb_and in Hb as [_ Hb].
      f_equal. apply Hx; exact Hb.
  - apply andb_and in Hcl as [Hpars Hc].
    f_equal; [| apply IHt; exact Hc].
    induction pars; cbn in *; [reflexivity |].
    apply andb_and in Hpars as [H1 H2]. f_equal; [apply lift_closed; exact H1 | exact (IHpars H2)].
  - f_equal. rewrite forallb_map, length_map in Hcl.
    revert Hcl. generalize (#|mfix| + k0) as kk. intros kk.
    induction X; cbn; intro Hcl; [reflexivity |].
    apply andb_and in Hcl as [[Hty Hbd]%andb_and Hrest].
    f_equal; [| apply IHX; exact Hrest].
    destruct x, p as [IHty IHbd]. unfold qlift_def; cbn in *.
    f_equal; [apply IHty; exact Hty | apply IHbd; exact Hbd].
Qed.

Lemma qsubst_closed :
  forall t s k, closedn k (forget t) = true -> qsubst s k t = t.
Proof.
  induction t using qterm_rect_all; intros s0 k0 Hcl; cbn in *;
    try reflexivity.
  - apply Nat.ltb_lt in Hcl. destruct (Nat.leb_spec k0 n); [lia | reflexivity].
  - f_equal; apply IHt; exact Hcl.
  - apply andb_and in Hcl as [H1 H2]. f_equal; [apply IHt1 | apply IHt2]; assumption.
  - apply andb_and in Hcl as [[H1 H2]%andb_and H3].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3]; assumption.
  - apply andb_and in Hcl as [[[H1 H2]%andb_and H3]%andb_and H4].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4]; assumption.
  - apply andb_and in Hcl as [[[H1 H2]%andb_and H3]%andb_and H4].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4]; assumption.
  - f_equal. rewrite forallb_map in Hcl.
    induction X; cbn in *; [reflexivity |].
    apply andb_and in Hcl as [Hx Hxs]. f_equal; [apply p; exact Hx | apply IHX; exact Hxs].
  - f_equal. rewrite forallb_map in Hcl.
    induction X; cbn in *; [reflexivity |].
    apply andb_and in Hcl as [Hx Hxs]. f_equal; [apply p; exact Hx | apply IHX; exact Hxs].
  - apply andb_and in Hcl as [[Hp Hc]%andb_and Hbrs].
    f_equal.
    + destruct p; unfold test_predicate_k, map_predicate_k in *; cbn in *.
      clear Hbrs.
      apply andb_and in Hp as [[[Hpars Hinds]%andb_and _]%andb_and Hret].
      f_equal.
      * clear -Hpars. induction pparams; cbn in *; [reflexivity |].
        apply andb_and in Hpars as [H1 H2]. f_equal; [apply subst_closedn; exact H1 | exact (IHpparams H2)].
      * clear -Hinds. induction pindices; cbn in *; [reflexivity |].
        apply andb_and in Hinds as [H1 H2]. f_equal; [apply subst_closedn; exact H1 | exact (IHpindices H2)].
      * apply subst_closedn; exact Hret.
    + apply IHt; exact Hc.
    + rewrite forallb_map in Hbrs.
      induction X as [| x xs Hx X' IHX]; cbn in *; [reflexivity |].
      apply andb_and in Hbrs as [Hb Hbs].
      f_equal; [| apply IHX; exact Hbs].
      destruct x; unfold qlift_branch, forget_branch, test_branch_k in *; cbn in *.
      apply andb_and in Hb as [_ Hb].
      f_equal. apply Hx; exact Hb.
  - apply andb_and in Hcl as [Hpars Hc].
    f_equal; [| apply IHt; exact Hc].
    induction pars; cbn in *; [reflexivity |].
    apply andb_and in Hpars as [H1 H2]. f_equal; [apply subst_closedn; exact H1 | exact (IHpars H2)].
  - f_equal. rewrite forallb_map, length_map in Hcl.
    revert Hcl. generalize (#|mfix| + k0) as kk. intros kk.
    induction X; cbn; intro Hcl; [reflexivity |].
    apply andb_and in Hcl as [[Hty Hbd]%andb_and Hrest].
    f_equal; [| apply IHX; exact Hrest].
    destruct x, p as [IHty IHbd]. unfold qlift_def; cbn in *.
    f_equal; [apply IHty; exact Hty | apply IHbd; exact Hbd].
Qed.

(** Context lifting and substitution lemmas. *)

Lemma qlift_ctx_app n k Γ1 Γ2 :
  qlift_ctx n k (Γ1 ++ Γ2) = qlift_ctx n (#|Γ2| + k) Γ1 ++ qlift_ctx n k Γ2.
Proof.
  induction Γ1 as [| d Γ1' IH]; cbn; [reflexivity |].
  rewrite IH, length_app. f_equal. f_equal. lia.
Qed.

Lemma qsubst_ctx_app s k Γ1 Γ2 :
  qsubst_ctx s k (Γ1 ++ Γ2) = qsubst_ctx s (#|Γ2| + k) Γ1 ++ qsubst_ctx s k Γ2.
Proof.
  induction Γ1 as [| d Γ1' IH]; cbn; [reflexivity |].
  rewrite IH, length_app. f_equal. f_equal. lia.
Qed.

Lemma nth_error_qlift_ctx n k Γ v :
  nth_error (qlift_ctx n k Γ) v =
  option_map (qlift_decl n (#|Γ| - S v + k)) (nth_error Γ v).
Proof.
  revert v. induction Γ as [| d Γ' IH]; intros v; cbn.
  - rewrite !nth_error_nil. reflexivity.
  - destruct v; cbn.
    + f_equal. f_equal. lia.
    + rewrite IH. reflexivity.
Qed.

Lemma nth_error_qsubst_ctx s k Γ v :
  nth_error (qsubst_ctx s k Γ) v =
  option_map (qsubst_decl s (#|Γ| - S v + k)) (nth_error Γ v).
Proof.
  revert v. induction Γ as [| d Γ' IH]; intros v; cbn.
  - rewrite !nth_error_nil. reflexivity.
  - destruct v; cbn.
    + f_equal. f_equal. lia.
    + rewrite IH. reflexivity.
Qed.

Lemma qlift_ctx_filter_mults n k Γ :
  List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) (qlift_ctx n k Γ)) =
  List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Γ).
Proof.
  induction Γ as [| d Γ' IH]; cbn; [reflexivity |].
  destruct d.(qd_body); unfold qlift_decl; cbn; [exact IH | f_equal; exact IH].
Qed.

Lemma qsubst_ctx_filter_mults s k Γ :
  List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) (qsubst_ctx s k Γ)) =
  List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) Γ).
Proof.
  induction Γ as [| d Γ' IH]; cbn; [reflexivity |].
  destruct d.(qd_body); unfold qsubst_decl; cbn; [exact IH | f_equal; exact IH].
Qed.

(** Lifting/substitution interaction with [qfix_context], [qmkApps],
    [qfix_subst], [qunfold_fix], and [is_qconstructor]. *)

Lemma qlift_ctx_qfix_context n k mfix :
  qlift_ctx n k (qfix_context mfix) =
  qfix_context (List.map (qlift_def (qlift n) k (#|mfix| + k)) mfix).
Proof.
  unfold qfix_context, mapi.
  assert (Hgen : forall l j,
    qlift_ctx n (j + k) (List.rev (mapi_rec (fun i d => qvass d.(qdef_name) MMany d.(qdef_sort) (qlift i 0 d.(qdef_type))) l j)) =
    List.rev (mapi_rec (fun i d => qvass d.(qdef_name) MMany d.(qdef_sort) (qlift i 0 d.(qdef_type)))
      (List.map (qlift_def (qlift n) k (#|mfix| + k)) l) j)).
  { induction l as [| d ds IH]; intros j; cbn; [reflexivity |].
    rewrite qlift_ctx_app. cbn.
    f_equal.
    - change (S (j + k)) with (S j + k). apply IH.
    - f_equal. unfold qlift_decl, qlift_def, qvass; cbn.
      f_equal. rewrite (qlift_qlift d.(qdef_type) n k j 0); [| lia].
      f_equal; lia. }
  exact (Hgen mfix 0).
Qed.

Lemma qsubst_ctx_qfix_context s k mfix :
  qsubst_ctx s k (qfix_context mfix) =
  qfix_context (List.map (qlift_def (qsubst s) k (#|mfix| + k)) mfix).
Proof.
  unfold qfix_context, mapi.
  assert (Hgen : forall l j,
    qsubst_ctx s (j + k) (List.rev (mapi_rec (fun i d => qvass d.(qdef_name) MMany d.(qdef_sort) (qlift i 0 d.(qdef_type))) l j)) =
    List.rev (mapi_rec (fun i d => qvass d.(qdef_name) MMany d.(qdef_sort) (qlift i 0 d.(qdef_type)))
      (List.map (qlift_def (qsubst s) k (#|mfix| + k)) l) j)).
  { induction l as [| d ds IH]; intros j; cbn; [reflexivity |].
    rewrite qsubst_ctx_app. cbn.
    f_equal.
    - change (S (j + k)) with (S j + k). apply IH.
    - f_equal. unfold qsubst_decl, qlift_def, qvass; cbn.
      f_equal. rewrite (qcommut_lift_subst_rec d.(qdef_type) s j k 0); [| lia].
      f_equal; lia. }
  exact (Hgen mfix 0).
Qed.

Definition qlift_app_annot (n k : nat) (a : qapp_annot) : qapp_annot :=
  {| qaa_name := a.(qaa_name);
     qaa_mult := a.(qaa_mult);
     qaa_sdom := a.(qaa_sdom);
     qaa_scod := a.(qaa_scod);
     qaa_dom := qlift n k a.(qaa_dom);
     qaa_cod := qlift n (S k) a.(qaa_cod);
     qaa_arg := qlift n k a.(qaa_arg) |}.

Definition qsubst_app_annot (s : list qterm) (k : nat) (a : qapp_annot) : qapp_annot :=
  {| qaa_name := a.(qaa_name);
     qaa_mult := a.(qaa_mult);
     qaa_sdom := a.(qaa_sdom);
     qaa_scod := a.(qaa_scod);
     qaa_dom := qsubst s k a.(qaa_dom);
     qaa_cod := qsubst s (S k) a.(qaa_cod);
     qaa_arg := qsubst s k a.(qaa_arg) |}.

Lemma qlift_qmkApps n k t l :
  qlift n k (qmkApps t l) = qmkApps (qlift n k t) (List.map (qlift_app_annot n k) l).
Proof.
  revert t. induction l as [| a l' IH]; intros t; cbn; [reflexivity |].
  rewrite IH. reflexivity.
Qed.

Lemma qsubst_qmkApps s k t l :
  qsubst s k (qmkApps t l) = qmkApps (qsubst s k t) (List.map (qsubst_app_annot s k) l).
Proof.
  revert t. induction l as [| a l' IH]; intros t; cbn; [reflexivity |].
  rewrite IH. reflexivity.
Qed.

Lemma qlift_qfix_subst n k mfix :
  List.map (qlift n k) (qfix_subst mfix) =
  qfix_subst (List.map (qlift_def (qlift n) k (#|mfix| + k)) mfix).
Proof.
  unfold qfix_subst. rewrite length_map.
  generalize #|mfix| at 1 3 as m. induction m; cbn; [reflexivity | f_equal; exact IHm].
Qed.

Lemma qsubst_qfix_subst s k mfix :
  List.map (qsubst s k) (qfix_subst mfix) =
  qfix_subst (List.map (qlift_def (qsubst s) k (#|mfix| + k)) mfix).
Proof.
  unfold qfix_subst. rewrite length_map.
  generalize #|mfix| at 1 3 as m. induction m; cbn; [reflexivity | f_equal; exact IHm].
Qed.

Lemma qlift_qunfold_fix n k mfix idx narg fn :
  qunfold_fix mfix idx = Some (narg, fn) ->
  qunfold_fix (List.map (qlift_def (qlift n) k (#|mfix| + k)) mfix) idx =
  Some (narg, qlift n k fn).
Proof.
  unfold qunfold_fix. rewrite nth_error_map.
  destruct (nth_error mfix idx) as [d|]; [| discriminate].
  cbn. intros Heq. injection Heq as <- <-.
  f_equal. f_equal.
  rewrite qdistr_lift_subst, qfix_subst_length, qlift_qfix_subst. reflexivity.
Qed.

Lemma qsubst_qunfold_fix s k mfix idx narg fn :
  qunfold_fix mfix idx = Some (narg, fn) ->
  qunfold_fix (List.map (qlift_def (qsubst s) k (#|mfix| + k)) mfix) idx =
  Some (narg, qsubst s k fn).
Proof.
  unfold qunfold_fix. rewrite nth_error_map.
  destruct (nth_error mfix idx) as [d|]; [| discriminate].
  cbn. intros Heq. injection Heq as <- <-.
  f_equal. f_equal.
  rewrite qdistr_subst, qfix_subst_length, qsubst_qfix_subst. reflexivity.
Qed.

Lemma qlift_is_qconstructor n k idx args :
  is_qconstructor idx args = true ->
  is_qconstructor idx (List.map (qlift n k) args) = true.
Proof.
  unfold is_qconstructor. rewrite nth_error_map.
  destruct (nth_error args idx) as [a|]; [| discriminate].
  destruct a; cbn; intro H; try discriminate; reflexivity.
Qed.

Lemma qsubst_is_qconstructor s k idx args :
  is_qconstructor idx args = true ->
  is_qconstructor idx (List.map (qsubst s k) args) = true.
Proof.
  unfold is_qconstructor. rewrite nth_error_map.
  destruct (nth_error args idx) as [a|]; [| discriminate].
  destruct a; cbn; intro H; try discriminate; reflexivity.
Qed.

Lemma context_no_lets_assumptions Δ :
  context_no_lets Δ = true -> context_assumptions Δ = #|Δ|.
Proof.
  induction Δ as [| [na [b|] ty s] Δ' IH]; cbn; intro H; try discriminate.
  - reflexivity.
  - f_equal. exact (IH H).
Qed.

Lemma qlift_qiota_red n k npar args br :
  context_no_lets br.(qb_ctx) = true ->
  #|args| = (npar + context_assumptions br.(qb_ctx))%nat ->
  qlift n k (qiota_red npar args br) =
  qiota_red npar (List.map (qlift n k) args) (qlift_branch (qlift n) k br).
Proof.
  intros Hnl Hlen.
  unfold qiota_red, qlift_branch; cbn.
  rewrite qdistr_lift_subst.
  rewrite List.length_rev, length_skipn, Hlen, (context_no_lets_assumptions _ Hnl).
  replace (npar + #|qb_ctx br| - npar) with #|qb_ctx br| by lia.
  rewrite List.map_rev, skipn_map. reflexivity.
Qed.

Lemma qsubst_qiota_red s k npar args br :
  context_no_lets br.(qb_ctx) = true ->
  #|args| = (npar + context_assumptions br.(qb_ctx))%nat ->
  qsubst s k (qiota_red npar args br) =
  qiota_red npar (List.map (qsubst s k) args) (qlift_branch (qsubst s) k br).
Proof.
  intros Hnl Hlen.
  unfold qiota_red, qlift_branch; cbn.
  rewrite qdistr_subst.
  rewrite List.length_rev, length_skipn, Hlen, (context_no_lets_assumptions _ Hnl).
  replace (npar + #|qb_ctx br| - npar) with #|qb_ctx br| by lia.
  rewrite List.map_rev, skipn_map. reflexivity.
Qed.

(* ========================================================================= *)
(** * Section 2: Context Multiplicity Monotonicity                           *)
(* ========================================================================= *)

Definition qdecl_mult_le (d d' : qcontext_decl) : Prop :=
  d.(qd_name) = d'.(qd_name) /\
  d.(qd_sort) = d'.(qd_sort) /\
  d.(qd_body) = d'.(qd_body) /\
  d.(qd_type) = d'.(qd_type) /\
  mult_le d.(qd_mult) d'.(qd_mult) = true.

Definition qctx_mult_le (Γ Γ' : qcontext) : Prop :=
  Forall2 qdecl_mult_le Γ Γ'.

Lemma qdecl_mult_le_refl d : qdecl_mult_le d d.
Proof.
  repeat split; apply mult_le_refl.
Qed.

Lemma qdecl_mult_le_trans d1 d2 d3 :
  qdecl_mult_le d1 d2 -> qdecl_mult_le d2 d3 -> qdecl_mult_le d1 d3.
Proof.
  intros [Hn1 [Hs1 [Hb1 [Ht1 Hm1]]]] [Hn2 [Hs2 [Hb2 [Ht2 Hm2]]]].
  repeat split; try congruence.
  eapply mult_le_trans; eassumption.
Qed.

Lemma qctx_mult_le_refl Γ : qctx_mult_le Γ Γ.
Proof.
  induction Γ; constructor; [apply qdecl_mult_le_refl | exact IHΓ].
Qed.

Lemma qctx_mult_le_trans Γ1 Γ2 Γ3 :
  qctx_mult_le Γ1 Γ2 -> qctx_mult_le Γ2 Γ3 -> qctx_mult_le Γ1 Γ3.
Proof.
  intros H12. revert Γ3.
  induction H12; intros Γ3 H23; inversion H23; subst; constructor.
  - eapply qdecl_mult_le_trans; eassumption.
  - apply IHForall2; assumption.
Qed.

Lemma qctx_mult_le_cons d Γ Γ' :
  qctx_mult_le Γ Γ' -> qctx_mult_le (d :: Γ) (d :: Γ').
Proof.
  intros H. constructor; [apply qdecl_mult_le_refl | exact H].
Qed.

Lemma qctx_mult_le_app Γ1 Γ1' Γ2 Γ2' :
  qctx_mult_le Γ1 Γ1' -> qctx_mult_le Γ2 Γ2' ->
  qctx_mult_le (Γ1 ++ Γ2) (Γ1' ++ Γ2').
Proof.
  intros H1 H2. induction H1; cbn; [exact H2 | constructor; assumption].
Qed.

Lemma qctx_mult_le_forget Γ Γ' :
  qctx_mult_le Γ Γ' -> forget_ctx Γ = forget_ctx Γ'.
Proof.
  induction 1 as [| d d' Γ Γ' [Hn [Hs [Hb [Ht _]]]] Hrest IH]; cbn; [reflexivity |].
  f_equal; [| exact IH].
  unfold forget_decl. congruence.
Qed.

Lemma qctx_mult_le_nth_error Γ Γ' n d d' :
  qctx_mult_le Γ Γ' ->
  nth_error Γ n = Some d ->
  nth_error Γ' n = Some d' ->
  qdecl_mult_le d d'.
Proof.
  intros H. revert n.
  induction H; intros [| n] H1 H2; cbn in *; try discriminate.
  - injection H1 as <-. injection H2 as <-. exact H.
  - exact (IHForall2 n H1 H2).
Qed.

Lemma qctx_mult_le_length Γ Γ' :
  qctx_mult_le Γ Γ' -> #|Γ| = #|Γ'|.
Proof.
  induction 1; cbn; [reflexivity | f_equal; assumption].
Qed.

Lemma qctx_inst_ctx_mono {P : mult -> qcontext -> qterm -> term -> Type} {Γ Γ' σ ms args Δ} :
  qctx_inst P Γ σ ms args Δ ->
  (forall m x T, P m Γ x T -> P m Γ' x T) ->
  qctx_inst P Γ' σ ms args Δ.
Proof.
  intros H Himpl.
  induction H as [| na s t ρ ms i inst Δ Hi Hrest IH | na s b t ms inst Δ Hrest IH].
  - constructor.
  - apply qctx_inst_ass; [exact (Himpl _ _ _ Hi) | exact IH].
  - apply qctx_inst_def; exact IH.
Defined.

Lemma qconv_ctx_inst_ctx_mono {R : qcontext -> qterm -> qterm -> term -> Type} {Γ Γ' args args' Δ} :
  qconv_ctx_inst R Γ args args' Δ ->
  (forall x y T, R Γ x y T -> R Γ' x y T) ->
  qconv_ctx_inst R Γ' args args' Δ.
Proof.
  intros H Himpl.
  induction H as [| na s t i i' inst inst' Δ Hi Hrest IH | na s b t inst inst' Δ Hrest IH].
  - constructor.
  - apply qconv_ctx_inst_ass; [exact (Himpl _ _ _ Hi) | exact IH].
  - apply qconv_ctx_inst_def; exact IH.
Defined.

Section CtxMono.
  Context `{cf : checker_flags} {gc : GuardChecker}.
  Local Abbreviation qconv := (qconv0 qtyping).

  Theorem qconv_ctx_mono_gen {Σ Μ}
    (IHty : forall Γ σ t T, qtyping Σ Μ Γ σ t T -> forall Γ', qctx_mult_le Γ Γ' -> qtyping Σ Μ Γ' σ t T) :
    forall Γ t u T,
      qconv Σ Μ Γ t u T ->
      forall Γ', qctx_mult_le Γ Γ' ->
      qconv Σ Μ Γ' t u T.
  Proof.
    fix IHc 5.
    intros Γ t u T H Γ' Hle.
    pose proof (Hfg := qctx_mult_le_forget _ _ Hle).
    destruct H as [
      t u v A Hcl H1 H2
    | t u A H1
    | t A Ht
    | t u A B s Htu HB HAB
    | s s' Hwf Hs Hs' Heq
    | c decl u u' qT Hwf Hdecl Hu Hu' Hcmp Hqt Hft
    | i u u' args args' mdecl idecl Hwf Hdecl Hu Hu' Hcmp Hargs
    | i k u u' args args' mdecl idecl cdecl qret Hwf Hdecl Hu Hu' Hcmp Hargs Hret
    | na na' ρ a a' b b' s1 s1' s2 s2' Hna Hs1 Hwfs1 Hs2 Hwfs2 Ha Hrel Hca Hcb
    | na na' ρ ty ty' codom codom' s s' s2 s2' t t' Hna Hs Hwfs Hs2 Hwfs2 Hty Hrel Hcty Hcc Hct
    | na na' ρ t t' ty ty' codom codom' s s' s2 u u' Hna Hs Hwfs Ht Hty Hrel Hct Hcty Hcc Hcu
    | na na' ρ t t' u u' A A' B B' sA sA' sB sB' Hna HsA HwfsA HsB HwfsB HA Hrel HcA HcB Hct Hcu
    | p c c' u u' mdecl idecl cdecl pdecl args args' fm s s' qsc_ty qfty
        Hdecl Hs Hwfs Hcmp Hu Hu' Hlen Hsty Hpars Hcc Hsc_eq Heqs Hfty
    | na ρ A t a B sA sB na' A' B' sA' sB' HA Hrel HB Ht Ha Hlam
    | na ρ A t a B sA sB Ha HA Hrel Ht HB
    | i body decl Hwf Hnth Hbody
    | c decl body qbody qT u Hdecl Hcst Hft Hbd Hqbd Hfb
    | ci mdecl idecl cdecl c u args p ps brs br indices qsc_ty qret predctx ptm
        Hdecl Hcmp Hrel Hc Hsc_eq Hirr Hctor Hargs Hnode Hpret Hside Hbrs Hcty Hbr Hnl Hlen Hret
    | p u pars fm s mdecl idecl cdecl pdecl args u' arg T Hp Harg Hnth Hdecl Hargs Hnode
    | mfix idx args narg fn arg Targ T Hfix Hunf Hctor Hnth Harg Hrel
    | t u A Ht Hu Hirr
    | na ρ t u A B sA sB HA Hrel HB Ht Hu Heta
    | t u A s s' Htu HA Hs' Hleq
    | t u A s s' Htu HA Hs' Hleq
    | A A' s s' t t' Hs Hs' Ht Ht' Hst Hs't' Hleq1 Hleq2 HAA'
    | A s s' HA Hs' Heq
    | A s s' s'' HA Hs' Hs'' Hleq1 Hleq2
    ].
    - eapply qconv_Trans; [rewrite <- Hfg; exact Hcl | exact (IHc _ _ _ _ H1 _ Hle) | exact (IHc _ _ _ _ H2 _ Hle)].
    - apply qconv_Sym. exact (IHc _ _ _ _ H1 _ Hle).
    - apply qconv_Refl. exact (IHty _ _ _ _ Ht _ Hle).
    - eapply qconv_Conv; [exact (IHc _ _ _ _ Htu _ Hle) | exact (IHty _ _ _ _ HB _ Hle) | exact (IHc _ _ _ _ HAB _ Hle)].
    - apply qconv_Sort; [rewrite <- Hfg; exact Hwf | exact Hs | exact Hs' | exact Heq].
    - eapply qconv_Const; try eassumption. rewrite <- Hfg; exact Hwf.
    - eapply qconv_Ind; try eassumption.
      + rewrite <- Hfg; exact Hwf.
      + eapply qconv_ctx_inst_ctx_mono; [exact Hargs |].
        intros x y T0 [qT' [Hxy Hfq]]. exists qT'. split; [exact (IHc _ _ _ _ Hxy _ Hle) | exact Hfq].
    - eapply qconv_Construct; try eassumption.
      + rewrite <- Hfg; exact Hwf.
      + eapply qconv_ctx_inst_ctx_mono; [exact Hargs |].
        intros x y T0 [qT' [Hxy Hfq]]. exists qT'. split; [exact (IHc _ _ _ _ Hxy _ Hle) | exact Hfq].
    - eapply qconv_Prod; try eassumption.
      + exact (IHty _ _ _ _ Ha _ Hle).
      + exact (IHc _ _ _ _ Hca _ Hle).
      + exact (IHc _ _ _ _ Hcb _ (qctx_mult_le_cons _ _ _ Hle)).
    - eapply qconv_Lambda; try eassumption.
      + exact (IHty _ _ _ _ Hty _ Hle).
      + exact (IHc _ _ _ _ Hcty _ Hle).
      + exact (IHc _ _ _ _ Hcc _ (qctx_mult_le_cons _ _ _ Hle)).
      + exact (IHc _ _ _ _ Hct _ (qctx_mult_le_cons _ _ _ Hle)).
    - eapply qconv_LetIn; try eassumption.
      + exact (IHty _ _ _ _ Ht _ Hle).
      + exact (IHty _ _ _ _ Hty _ Hle).
      + exact (IHc _ _ _ _ Hct _ Hle).
      + exact (IHc _ _ _ _ Hcty _ Hle).
      + exact (IHc _ _ _ _ Hcc _ (qctx_mult_le_cons _ _ _ Hle)).
      + exact (IHc _ _ _ _ Hcu _ (qctx_mult_le_cons _ _ _ Hle)).
    - eapply qconv_App; try eassumption.
      + exact (IHty _ _ _ _ HA _ Hle).
      + exact (IHc _ _ _ _ HcA _ Hle).
      + exact (IHc _ _ _ _ HcB _ (qctx_mult_le_cons _ _ _ Hle)).
      + exact (IHc _ _ _ _ Hct _ Hle).
      + exact (IHc _ _ _ _ Hcu _ Hle).
    - eapply qconv_Proj; try eassumption.
      + rewrite <- Hfg; exact Hsty.
      + rewrite <- Hfg; exact Hpars.
      + exact (IHc _ _ _ _ Hcc _ Hle).
    - eapply qconv_Beta; try eassumption.
      + exact (IHty _ _ _ _ HA _ Hle).
      + exact (IHty _ _ _ _ HB _ (qctx_mult_le_cons _ _ _ Hle)).
      + exact (IHty _ _ _ _ Ht _ (qctx_mult_le_cons _ _ _ Hle)).
      + exact (IHty _ _ _ _ Ha _ Hle).
      + exact (IHty _ _ _ _ Hlam _ Hle).
    - eapply qconv_Zeta; try eassumption.
      + exact (IHty _ _ _ _ Ha _ Hle).
      + exact (IHty _ _ _ _ HA _ Hle).
      + exact (IHty _ _ _ _ Ht _ (qctx_mult_le_cons _ _ _ Hle)).
      + exact (IHty _ _ _ _ HB _ (qctx_mult_le_cons _ _ _ Hle)).
    - (* qconv_Rel *)
      destruct (nth_error Γ' i) as [decl'|] eqn:Hnth'.
      + pose proof (qctx_mult_le_nth_error _ _ _ _ _ Hle Hnth Hnth') as [_ [_ [Hb [Ht _]]]].
        rewrite Ht.
        eapply qconv_Rel; [rewrite <- Hfg; exact Hwf | exact Hnth' | congruence].
      + exfalso. apply nth_error_None in Hnth'.
        apply nth_error_Some_length in Hnth.
        pose proof (qctx_mult_le_length _ _ Hle). lia.
    - eapply qconv_Delta; try eassumption. exact (IHty _ _ _ _ Hcst _ Hle).
    - eapply qconv_Iota; try eassumption.
      + exact (IHty _ _ _ _ Hc _ Hle).
      + rewrite <- Hfg; exact Hirr.
      + rewrite <- Hfg; exact Hargs.
      + rewrite <- Hfg; exact Hpret.
      + rewrite <- Hfg; exact Hside.
      + rewrite <- Hfg; exact Hbrs.
      + rewrite <- Hfg; exact Hcty.
    - eapply qconv_Proj_red; try eassumption.
      + exact (IHty _ _ _ _ Hp _ Hle).
      + exact (IHty _ _ _ _ Harg _ Hle).
      + rewrite <- Hfg; exact Hargs.
    - eapply qconv_Fix_red; try eassumption.
      + exact (IHty _ _ _ _ Hfix _ Hle).
      + exact (IHty _ _ _ _ Harg _ Hle).
      + rewrite <- Hfg; exact Hrel.
    - eapply qconv_PI; [exact (IHty _ _ _ _ Ht _ Hle) | exact (IHty _ _ _ _ Hu _ Hle) | rewrite <- Hfg; exact Hirr].
    - eapply qconv_Eta_fun; try eassumption.
      + exact (IHty _ _ _ _ HA _ Hle).
      + exact (IHty _ _ _ _ HB _ (qctx_mult_le_cons _ _ _ Hle)).
      + exact (IHty _ _ _ _ Ht _ Hle).
      + exact (IHty _ _ _ _ Hu _ Hle).
      + exact (IHc _ _ _ _ Heta _ (qctx_mult_le_cons _ _ _ Hle)).
    - eapply qconv_Raise; [exact (IHc _ _ _ _ Htu _ Hle) | exact (IHty _ _ _ _ HA _ Hle) | exact Hs' | exact Hleq].
    - eapply qconv_Lower; [exact (IHc _ _ _ _ Htu _ Hle) | exact (IHty _ _ _ _ HA _ Hle) | exact Hs' | exact Hleq].
    - eapply qconv_Up; try eassumption. exact (IHc _ _ _ _ HAA' _ Hle).
    - eapply qconv_Up_refl; [exact (IHty _ _ _ _ HA _ Hle) | exact Hs' | exact Heq].
    - eapply qconv_Up_up; [exact (IHty _ _ _ _ HA _ Hle) | exact Hs' | exact Hs'' | exact Hleq1 | exact Hleq2].
  Defined.

  Theorem qtyping_ctx_mono {Σ Μ Γ Γ' σ t T} :
    qctx_mult_le Γ Γ' ->
    qtyping Σ Μ Γ σ t T ->
    qtyping Σ Μ Γ' σ t T.
  Proof.
    intros Hle H. revert Γ' Hle. revert Γ σ t T H.
    fix IH 5.
    intros Γ0 σ0 t0 T0 H Γ' Hle.
    pose proof (Hfg := qctx_mult_le_forget _ _ Hle).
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
      destruct (nth_error Γ' n) as [decl'|] eqn:Hnth'.
      + pose proof (qctx_mult_le_nth_error _ _ _ _ _ Hle Hnth Hnth') as [_ [Hs [_ [Ht Hm]]]].
        rewrite Ht.
        eapply qtype_Rel; [rewrite <- Hfg; exact Hwf | exact Hnth' |].
        rewrite <- Hs. eapply mult_le_trans; [exact Hml | exact Hm].
      + exfalso. apply nth_error_None in Hnth'.
        apply nth_error_Some_length in Hnth.
        pose proof (qctx_mult_le_length _ _ Hle). lia.
    - apply qtype_Sort; [rewrite <- Hfg; exact Hwf | exact Hs].
    - eapply qtype_Prod; try eassumption.
      + exact (IH _ _ _ _ HA _ Hle).
      + exact (IH _ _ _ _ HB _ (qctx_mult_le_cons _ _ _ Hle)).
    - eapply qtype_Lambda; try eassumption.
      + exact (IH _ _ _ _ HA _ Hle).
      + exact (IH _ _ _ _ HB _ (qctx_mult_le_cons _ _ _ Hle)).
      + exact (IH _ _ _ _ Ht _ (qctx_mult_le_cons _ _ _ Hle)).
    - eapply qtype_LetIn; try eassumption.
      + exact (IH _ _ _ _ HB _ Hle).
      + exact (IH _ _ _ _ Hb _ Hle).
      + exact (IH _ _ _ _ HA _ (qctx_mult_le_cons _ _ _ Hle)).
      + exact (IH _ _ _ _ Ht _ (qctx_mult_le_cons _ _ _ Hle)).
    - eapply qtype_App; try eassumption.
      + exact (IH _ _ _ _ HA _ Hle).
      + exact (IH _ _ _ _ HB _ (qctx_mult_le_cons _ _ _ Hle)).
      + exact (IH _ _ _ _ Ht _ Hle).
      + exact (IH _ _ _ _ Hu _ Hle).
    - eapply qtype_Const; try eassumption. rewrite <- Hfg; exact Hwf.
    - eapply qtype_Ind; try eassumption.
      + rewrite <- Hfg; exact Hwf.
      + eapply qctx_inst_ctx_mono; [exact Hargs |].
        intros m x T [qT' [Hx Hfq]]. exists qT'. split; [exact (IH _ _ _ _ Hx _ Hle) | exact Hfq].
    - eapply qtype_Construct; try eassumption.
      + rewrite <- Hfg; exact Hwf.
      + eapply qctx_inst_ctx_mono; [exact Hargs |].
        intros m x T [qT' [Hx Hfq]]. exists qT'. split; [exact (IH _ _ _ _ Hx _ Hle) | exact Hfq].
    - eapply qtype_Case; try eassumption.
      + rewrite <- Hfg; exact Hpret.
      + exact (IH _ _ _ _ Hc _ Hle).
      + rewrite <- Hfg; exact Hside.
      + clear -IH Hle Hfg Hbrs.
        induction Hbrs as [| i cd br cds brs' X Hrest IHrest]; constructor; [| exact IHrest].
        destruct X as [Hm [Heq [Hwf_b [[qbr_ctx [[Hfctx Hfm] [qbr_ty [Hbody Hfty]]]] Hty_b]]]].
        split; [exact Hm |]. split; [exact Heq |]. split; [rewrite <- Hfg; exact Hwf_b |].
        split; [| rewrite <- Hfg; exact Hty_b].
        exists qbr_ctx. split; [split; [exact Hfctx | exact Hfm] |].
        exists qbr_ty. split; [exact (IH _ _ _ _ Hbody _ (qctx_mult_le_app _ _ _ _ (qctx_mult_le_refl qbr_ctx) Hle)) | exact Hfty].
      + rewrite <- Hfg; exact Hcty.
    - eapply qtype_Proj; try eassumption.
      + exact (IH _ _ _ _ Hc _ Hle).
      + rewrite <- Hfg; exact Hpars.
      + rewrite <- Hfg; exact Hsty.
    - eapply qtype_Fix; try eassumption.
      + rewrite <- Hfg; exact Hwf.
      + rewrite <- Hfg; exact Hguard.
      + clear -IH Hle Htypes.
        induction Htypes as [| d ds [Hd Hrel] Hrest IHt]; constructor; [| exact IHt].
        split; [exact (IH _ _ _ _ Hd _ Hle) | exact Hrel].
      + revert Hbodies. generalize (qfix_context mfix) as fctx. generalize #|mfix| as k.
        intros k fctx Hbodies.
        clear -IH Hle Hbodies.
        induction Hbodies as [| d ds [Hb [Ht Hrel]] Hrest IHb]; constructor; [| exact IHb].
        split; [exact (IH _ _ _ _ Hb _ (qctx_mult_le_app _ _ _ _ (qctx_mult_le_refl fctx) Hle)) |].
        split; [exact (IH _ _ _ _ Ht _ (qctx_mult_le_app _ _ _ _ (qctx_mult_le_refl fctx) Hle)) | exact Hrel].
      + rewrite <- Hfg; exact Hobs.
    - eapply qtype_Conv.
      + exact (IH _ _ _ _ Ht _ Hle).
      + exact (IH _ _ _ _ HB _ Hle).
      + exact (qconv_ctx_mono_gen IH _ _ _ _ Hconv _ Hle).
    - eapply qtype_Up; [exact (IH _ _ _ _ HA _ Hle) | exact Hs' | exact Hleq].
    - eapply qtype_Raise; [exact (IH _ _ _ _ Ht _ Hle) | exact (IH _ _ _ _ HA _ Hle) | exact Hs' | exact Hleq].
    - eapply qtype_Lower; [exact (IH _ _ _ _ Ht _ Hle) | exact (IH _ _ _ _ HA _ Hle) | exact Hs' | exact Hleq].
  Qed.

  Theorem qconv_ctx_mono {Σ Μ Γ Γ' t u T} :
    qctx_mult_le Γ Γ' ->
    qconv Σ Μ Γ t u T ->
    qconv Σ Μ Γ' t u T.
  Proof.
    intros Hle H.
    exact (qconv_ctx_mono_gen (fun Γ0 σ0 t0 T0 Ht Γ0' Hle0 => qtyping_ctx_mono Hle0 Ht) _ _ _ _ H _ Hle).
  Qed.

End CtxMono.

(* ========================================================================= *)
(** * Section 3: QTT Weakening ([qlift_typing] & [qlift_qconv])              *)
(* ========================================================================= *)

(** Generic map lemmas for [qctx_inst] and [qconv_ctx_inst] over closed
    telescopes (shared by both weakening and substitution). *)

Lemma qctx_inst_map {P Q : mult -> qcontext -> qterm -> term -> Type}
  {Γ Γ' σ ms args Ξ} {h_q : qterm -> qterm} {h : term -> term} {H H1 : context -> context} :
  qctx_inst P Γ σ ms args Ξ ->
  (forall m x T, mult_le m σ = true -> P m Γ x T -> Q m Γ' (h_q x) (h T)) ->
  (forall x, forget (h_q x) = h (forget x)) ->
  H [] = [] ->
  (forall d Ξ', H (d :: Ξ') = map_decl h d :: H1 Ξ') ->
  (forall a Ξ', H (subst_telescope [a] 0 Ξ') = subst_telescope [h a] 0 (H1 Ξ')) ->
  qctx_inst Q Γ' σ ms (List.map h_q args) (H Ξ).
Proof.
  intros X Himpl Hfg Hnil Hcons Hsub.
  induction X as [| na s t ρ ms i inst Δ Hi Hrest IH | na s b t ms inst Δ Hrest IH]; cbn.
  - rewrite Hnil. constructor.
  - rewrite Hcons. cbn. constructor.
    + exact (Himpl _ _ _ (mult_le_trans _ _ _ (eff_mode_le _ _) (mult_mul_le_l _ _)) Hi).
    + rewrite Hfg, <- Hsub. exact IH.
  - rewrite Hcons. cbn. constructor.
    rewrite <- Hsub. exact IH.
Defined.

Lemma qconv_ctx_inst_map {R S : qcontext -> qterm -> qterm -> term -> Type}
  {Γ Γ' args args' Ξ} {h_q : qterm -> qterm} {h : term -> term} {H H1 : context -> context} :
  qconv_ctx_inst R Γ args args' Ξ ->
  (forall x y T, R Γ x y T -> S Γ' (h_q x) (h_q y) (h T)) ->
  (forall x, forget (h_q x) = h (forget x)) ->
  H [] = [] ->
  (forall d Ξ', H (d :: Ξ') = map_decl h d :: H1 Ξ') ->
  (forall a Ξ', H (subst_telescope [a] 0 Ξ') = subst_telescope [h a] 0 (H1 Ξ')) ->
  qconv_ctx_inst S Γ' (List.map h_q args) (List.map h_q args') (H Ξ).
Proof.
  intros X Himpl Hfg Hnil Hcons Hsub.
  induction X as [| na s t i i' inst inst' Δ Hi Hrest IH | na s b t inst inst' Δ Hrest IH]; cbn.
  - rewrite Hnil. constructor.
  - rewrite Hcons. cbn. constructor.
    + exact (Himpl _ _ _ Hi).
    + rewrite Hfg, <- Hsub. exact IH.
  - rewrite Hcons. cbn. constructor.
    rewrite <- Hsub. exact IH.
Defined.

Lemma qctx_inst_length {P : mult -> qcontext -> qterm -> term -> Type} {Γ σ ms args Ξ} :
  qctx_inst P Γ σ ms args Ξ -> #|args| = context_assumptions Ξ.
Proof.
  induction 1; cbn; [reflexivity | |].
  - rewrite IHX, context_assumptions_subst_telescope. reflexivity.
  - rewrite IHX, context_assumptions_subst_telescope. reflexivity.
Qed.

Lemma qconv_ctx_inst_length {R : qcontext -> qterm -> qterm -> term -> Type} {Γ args args' Ξ} :
  qconv_ctx_inst R Γ args args' Ξ -> #|args| = context_assumptions Ξ.
Proof.
  induction 1; cbn; [reflexivity | |].
  - rewrite IHX, context_assumptions_subst_telescope. reflexivity.
  - rewrite IHX, context_assumptions_subst_telescope. reflexivity.
Qed.

(** Bridging [map_predicate_k] / [qlift_branch] / [qlift_def] with PCUIC's
    [rename_predicate] / [rename_branch] / [rename_mfix] and
    [inst_predicate] / [inst_branch] / [inst_mfix]. *)

Lemma shiftn_lift_renaming m n k :
  forall i, shiftn m (lift_renaming n k) i = lift_renaming n (m + k) i.
Proof.
  intros i. unfold shiftn, lift_renaming.
  destruct (Nat.ltb_spec i m).
  - destruct (Nat.leb_spec (m + k) i); [lia | reflexivity].
  - destruct (Nat.leb_spec k (i - m)), (Nat.leb_spec (m + k) i); try lia; reflexivity.
Qed.

Lemma map_predicate_k_lift_rename n k (p : predicate term) :
  map_predicate_k id (lift n) k p = rename_predicate (lift_renaming n k) p.
Proof.
  destruct p; unfold map_predicate_k, rename_predicate, map_predicate_shift; cbn.
  f_equal.
  - apply map_ext. intro x. apply lift_rename.
  - apply map_ext. intro x. apply lift_rename.
  - rewrite lift_rename. apply rename_ext. intro i. symmetry. apply shiftn_lift_renaming.
Qed.

Lemma forget_qlift_branch_rename n k (br : qbranch qterm) :
  forget_branch forget (qlift_branch (qlift n) k br) =
  rename_branch (lift_renaming n k) (forget_branch forget br).
Proof.
  unfold forget_branch, qlift_branch, rename_branch, map_branch_shift; cbn.
  f_equal. rewrite forget_qlift, lift_rename.
  apply rename_ext. intro i. symmetry. apply shiftn_lift_renaming.
Qed.

Lemma forget_qlift_mfix_rename n k (mfix : list (qdef qterm)) :
  List.map (forget_def forget) (List.map (qlift_def (qlift n) k (#|mfix| + k)) mfix) =
  rename_mfix (List.map (forget_def forget) mfix) (lift_renaming n k).
Proof.
  unfold rename_mfix. rewrite !map_map, length_map.
  apply map_ext. intro d.
  unfold forget_def, qlift_def, map_def; cbn.
  f_equal.
  - rewrite forget_qlift, lift_rename. reflexivity.
  - rewrite forget_qlift, lift_rename.
    apply rename_ext. intro i. symmetry. apply shiftn_lift_renaming.
Qed.

Lemma up_up_ext m k (σ : nat -> term) :
  forall i, up m (up k σ) i = up (m + k) σ i.
Proof.
  apply up_up.
Qed.

Lemma map_predicate_k_subst_inst s k (p : predicate term) :
  map_predicate_k id (subst s) k p = inst_predicate (up k (subst_fn s)) p.
Proof.
  destruct p; unfold map_predicate_k, inst_predicate, map_predicate_shift; cbn.
  f_equal.
  - apply map_ext. intro x. apply subst_inst_aux.
  - apply map_ext. intro x. apply subst_inst_aux.
  - rewrite subst_inst_aux. apply inst_ext. intro i. symmetry. apply up_up_ext.
Qed.

Lemma forget_qsubst_branch_inst s k (br : qbranch qterm) :
  forget_branch forget (qlift_branch (qsubst s) k br) =
  inst_branch (up k (subst_fn (List.map forget s))) (forget_branch forget br).
Proof.
  unfold forget_branch, qlift_branch, inst_branch, map_branch_shift; cbn.
  f_equal. rewrite forget_qsubst, subst_inst_aux.
  apply inst_ext. intro i. symmetry. apply up_up_ext.
Qed.

Lemma forget_qsubst_mfix_inst s k (mfix : list (qdef qterm)) :
  List.map (forget_def forget) (List.map (qlift_def (qsubst s) k (#|mfix| + k)) mfix) =
  inst_mfix (List.map (forget_def forget) mfix) (up k (subst_fn (List.map forget s))).
Proof.
  unfold inst_mfix. rewrite !map_map, length_map.
  apply map_ext. intro d.
  unfold forget_def, qlift_def, map_def; cbn.
  f_equal.
  - rewrite forget_qsubst, subst_inst_aux. reflexivity.
  - rewrite forget_qsubst, subst_inst_aux.
    apply inst_ext. intro i. symmetry. apply up_up_ext.
Qed.

Section QWeakening.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
  Local Abbreviation qconv := (qconv0 qtyping).

  (** Helper: build the PCUIC [renaming] witness for QTT weakening. *)
  Lemma qweakening_renaming {Σ : global_env_ext} {wfΣ : wf Σ.1} (Γ Γ' Δ : qcontext) :
    wf_local Σ (forget_ctx (Γ' ++ Γ)) ->
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    renaming (shiftnP #|forget_ctx (Γ' ++ Γ)| (fun _ => true)) Σ
      (forget_ctx (Γ' ++ Γ))
      (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ))
      (lift_renaming #|Δ| #|Γ'|).
  Proof.
    intros Hwf_src Hwf_ΔΓ.
    rewrite !forget_ctx_app, forget_qlift_ctx.
    rewrite !forget_ctx_app in Hwf_src, Hwf_ΔΓ.
    change (forget_ctx Γ' ++ forget_ctx Γ) with (forget_ctx Γ ,,, forget_ctx Γ') in *.
    change (forget_ctx Δ ++ forget_ctx Γ) with (forget_ctx Γ ,,, forget_ctx Δ) in *.
    change (lift_context #|Δ| 0 (forget_ctx Γ') ++ forget_ctx Δ ++ forget_ctx Γ)
      with (forget_ctx Γ ,,, forget_ctx Δ ,,, lift_context #|Δ| 0 (forget_ctx Γ')).
    rewrite <- (forget_ctx_length Δ), <- (forget_ctx_length Γ').
    split.
    - eapply weakening_wf_local; [exact Hwf_src | exact Hwf_ΔΓ].
    - apply weakening_renaming_P.
  Qed.

  Lemma qweakening_wf_local {Σ : global_env_ext} {wfΣ : wf Σ.1} (Γ Γ' Δ : qcontext) :
    wf_local Σ (forget_ctx (Γ' ++ Γ)) ->
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    wf_local Σ (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)).
  Proof.
    intros H1 H2. exact (qweakening_renaming Γ Γ' Δ H1 H2).1.
  Qed.

  (** PCUIC wrappers transporting [case_side_conditions], [case_branch_typing],
      [ctx_inst], [conv_ctx_inst], [is_relevant], [is_irrelevant], and
      [guard_obligations] along a PCUIC [renaming]. *)

  Lemma pcuic_ctx_inst_rename {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst f args Ξ} :
    renaming (shiftnP #|Γ| (fun _ => true)) Σ Γ Γ_dst f ->
    ctx_inst (typing Σ) Γ args Ξ ->
    ctx_inst (typing Σ) Γ_dst (List.map (rename f) args) (rename_telescope f Ξ).
  Proof.
    intros Hf H.
    assert (H' : ctx_inst (fun Δ' t T => ((Σ ;;; Δ' |- t : T) × rename_typing_pred (Σ := Σ) Δ' t T)%type) Γ args Ξ).
    { clear -wfΣ gcc positivity_stable H.
      induction H; [apply PCUICTyping.ctx_inst_nil | apply PCUICTyping.ctx_inst_ass; [split; [exact t0 | intros P' Δ' f' hf'; exact (typing_rename_P hf' t0)] | exact IHctx_inst] | apply PCUICTyping.ctx_inst_def; exact IHctx_inst]. }
    exact (ctx_inst_conj_map Σ _ (Δ := Γ_dst) H'
             (fun t T _ ht => ht _ _ _ Hf)
             eq_refl (rename_telescope_cons f)
             (fun a Ξ0 => rename_subst_telescope f [a] Ξ0)).
  Qed.

  Lemma pcuic_conv_ctx_inst_rename {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst f args args' Ξ} :
    renaming (shiftnP #|Γ| (fun _ => true)) Σ Γ Γ_dst f ->
    is_closed_context Γ ->
    conv_ctx_inst (fun Γ0 t1 t2 T => convSpec0 typing Σ Γ0 t1 t2 T) Γ args args' Ξ ->
    conv_ctx_inst (fun Γ0 t1 t2 T => convSpec0 typing Σ Γ0 t1 t2 T) Γ_dst
      (List.map (rename f) args) (List.map (rename f) args') (rename_telescope f Ξ).
  Proof.
    intros Hf Hcl H.
    assert (H' : conv_ctx_inst
      (fun Δ' t u A => (convSpec0 typing Σ Δ' t u A × rename_conv_pred (Σ := Σ) Δ' t u A)%type)
      Γ args args' Ξ).
    { clear -wfΣ gcc positivity_stable H.
      induction H; [apply conv_ctx_inst_nil | apply conv_ctx_inst_ass; [split; [exact c | intros P' Δ' f' hf' hcl'; exact (convSpec0_rename hf' hcl' c)] | exact IHconv_ctx_inst] | apply conv_ctx_inst_def; exact IHconv_ctx_inst]. }
    exact (conv_ctx_inst_conj_map Σ _ (Δ := Γ_dst)
             (Q := fun Δ' => convSpec0 typing Σ Δ')
             H' (fun t u A _ hc => hc _ _ _ Hf Hcl)
             eq_refl (rename_telescope_cons f)
             (fun a Ξ0 => rename_subst_telescope f [a] Ξ0)).
  Qed.

  Lemma pcuic_csc_rename {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst f ci p ps mdecl idecl indices} :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    renaming (shiftnP #|Γ| (fun _ => true)) Σ Γ Γ_dst f ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl indices
      (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ_dst ci
      (rename_predicate f p) ps mdecl idecl (List.map (rename f) indices)
      (case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p)).
  Proof.
    intros Hdecl Hf [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof npars_eq ind_eq sort_eq].
    eapply (csc_rename (Σ := Σ) (P := (fun _ => true)) Hdecl); [| exact Hf].
    econstructor; try eassumption.
    - eapply All_local_env_impl; [exact wfpctx |].
      intros Δ' j hj. eapply lift_typing_impl; [exact hj |].
      intros t T ht. split; [exact ht | intros P' Δ0 f0 hf0; exact (typing_rename_P hf0 ht)].
    - clear -wfΣ gcc positivity_stable ind_inst.
      induction ind_inst; [apply PCUICTyping.ctx_inst_nil | apply PCUICTyping.ctx_inst_ass; [split; [exact t0 | intros P' Δ0 f0 hf0; exact (typing_rename_P hf0 t0)] | exact IHind_inst] | apply PCUICTyping.ctx_inst_def; exact IHind_inst].
  Qed.

  Lemma pcuic_cbt_rename {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst f ci p ps mdecl idecl brs} :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    wf_predicate mdecl idecl p ->
    renaming (shiftnP #|Γ| (fun _ => true)) Σ Γ Γ_dst f ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) brs ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ_dst ci
      (rename_predicate f p) ps mdecl idecl
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
        (rename_predicate f p))
      (List.map (rename_branch f) brs).
  Proof.
    intros Hdecl Hwfp Hf [Hwfbrs Hbrs].
    eapply (cbt_rename (Σ := Σ) (P := (fun _ => true)) Hdecl Hwfp); [| exact Hf].
    constructor; [exact Hwfbrs |].
    eapply All2i_impl; [exact Hbrs |].
    intros i cd br [Heq [Hwfb [Hbod Hty]]].
    split; [exact Heq |].
    split.
    - eapply All_local_env_impl; [exact Hwfb |].
      intros Δ' j hj. eapply lift_typing_impl; [exact hj |].
      intros t T ht. split; [exact ht | intros P' Δ0 f0 hf0; exact (typing_rename_P hf0 ht)].
    - split.
      + split; [exact Hbod | intros P' Δ0 f0 hf0; exact (typing_rename_P hf0 Hbod)].
      + split; [exact Hty | intros P' Δ0 f0 hf0; exact (typing_rename_P hf0 Hty)].
  Qed.

  Lemma pcuic_is_relevant_rename {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst f A} :
    renaming (shiftnP #|Γ| (fun _ => true)) Σ Γ Γ_dst f ->
    is_relevant typing Σ Γ A ->
    is_relevant typing Σ Γ_dst (rename f A).
  Proof.
    intros Hf [s [Ht Hr]]. exists s. split; [| exact Hr].
    exact (typing_rename_P Hf Ht).
  Qed.

  Lemma pcuic_is_irrelevant_rename {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst f A} :
    renaming (shiftnP #|Γ| (fun _ => true)) Σ Γ Γ_dst f ->
    is_irrelevant typing Σ Γ A ->
    is_irrelevant typing Σ Γ_dst (rename f A).
  Proof.
    intros Hf [s [Ht Hr]]. exists s. split; [| exact Hr].
    exact (typing_rename_P Hf Ht).
  Qed.

  Lemma pcuic_fix_obligations_rename {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst f mfix} :
    renaming (shiftnP #|Γ| (fun _ => true)) Σ Γ Γ_dst f ->
    fix_guard Σ Γ mfix ->
    All (fun ob => on_obligation (typing Σ) Γ ob) (guard_obligations Σ mfix) ->
    All (fun ob => on_obligation (typing Σ) Γ_dst ob) (guard_obligations Σ (rename_mfix mfix f)).
  Proof.
    intros Hf Hguard Hobs.
    eapply (fix_obligations_All_rename (goc := PCUICGuardSpecification.guard_obligations_correct)
              (pc := positivity_criterion) Σ wfΣ Γ mfix f Hguard Hobs);
      [| intros ob Hob; exact Hob].
    intros ob [H1 H2].
    unfold on_obligation in *.
    rewrite ob_lambda_rename, ob_pi_rename, ob_pi_sort_inst.
    split; [exact (typing_rename_P Hf H1) | exact (typing_rename_P Hf H2)].
  Qed.

  Lemma rename_telescope_closed f (Ξ : context) :
    closed_ctx Ξ = true ->
    rename_telescope f (List.rev Ξ) = List.rev Ξ.
  Proof.
    intros Hcl.
    rewrite <- rename_telescope_shiftn0, <- rename_context_telescope, rename_closedn_ctx; [reflexivity | exact Hcl].
  Qed.

  Lemma cstr_telescope_closed {Σ : global_env_ext} {wfΣ : wf Σ.1} {ind k mdecl idecl cdecl u} :
    declared_constructor Σ (ind, k) mdecl idecl cdecl ->
    closed_ctx (cstr_telescope ind mdecl cdecl u) = true.
  Proof.
    intros Hdecl.
    unfold cstr_telescope. rewrite closedn_ctx_app. apply andb_and. split.
    - rewrite closedn_subst_instance_context. exact (declared_inductive_closed_params (proj1 Hdecl)).
    - rewrite closedn_subst_instance_context. len.
      exact (declared_constructor_closed_args Hdecl).
  Qed.

  (** Helper: [forget (qsubst_instance u qT)] is closed when [forget qT = decl.(cst_type)]. *)
  Lemma qconst_type_closed {Σ : global_env_ext} {wfΣ : wf Σ.1} {c decl qT u} :
    declared_constant Σ c decl ->
    forget qT = decl.(cst_type) ->
    closedn 0 (forget (qsubst_instance u qT)) = true.
  Proof.
    intros Hdecl Hft.
    rewrite forget_qsubst_instance, Hft, closedn_subst_instance.
    exact (declared_constant_closed_type (wfΣ := wfΣ) Hdecl).
  Qed.

  Lemma qconst_body_closed {Σ : global_env_ext} {wfΣ : wf Σ.1} {c decl body qbody u} :
    declared_constant Σ c decl ->
    decl.(cst_body) = Some body ->
    forget qbody = body ->
    closedn 0 (forget (qsubst_instance u qbody)) = true.
  Proof.
    intros Hdecl Hbd Hfb.
    rewrite forget_qsubst_instance, Hfb, closedn_subst_instance.
    eapply declared_constant_closed_body; [exact wfΣ | exact Hdecl | exact Hbd].
  Qed.

  Local Ltac qlift_ext H :=
    cbn [qlift qlift_ctx qlift_decl length qvass qvdef qd_name qd_mult qd_sort qd_body qd_type option_map app] in H;
    rewrite ?Nat.add_0_r in H; exact H.

  (** ** Simultaneous Weakening for [qconv] and [qtyping] *)

  Theorem qlift_qconv_gen {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (IHty : forall Γ_src σ t T, qtyping Σ Μ Γ_src σ t T ->
      forall Γ Γ' Δ, Γ_src = Γ' ++ Γ ->
        wf_local Σ (forget_ctx (Δ ++ Γ)) ->
        qtyping Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) σ (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| T)) :
    forall Γ_src t u T,
      qconv Σ Μ Γ_src t u T ->
      forall Γ Γ' Δ, Γ_src = Γ' ++ Γ ->
        wf_local Σ (forget_ctx (Δ ++ Γ)) ->
        qconv Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)
          (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| u) (qlift #|Δ| #|Γ'| T).
  Proof.
    fix IHc 5.
    intros Γ_src t u T H Γ Γ' Δ Heq HwfΔ.
    pose proof (Hwf_src := convSpec0_wf_local (forget_qconv H)).
    subst Γ_src.
    pose proof (Hren := qweakening_renaming Γ Γ' Δ Hwf_src HwfΔ).
    pose proof (Hwf_dst := Hren.1).
    pose proof (Hcl_src := wf_local_closed_context Hwf_src).
    pose proof (Hcl_dst := wf_local_closed_context Hwf_dst).
    set (f := lift_renaming #|Δ| #|Γ'|) in *.
    destruct H as [
      t u v A Hcl H1 H2
    | t u A H1
    | t A Ht
    | t u A B s Htu HB HAB
    | s s' Hwf Hs Hs' Heq
    | c decl u u' qT Hwf Hdecl Hu Hu' Hcmp Hqt Hft
    | i u u' args args' mdecl idecl Hwf Hdecl Hu Hu' Hcmp Hargs
    | i k u u' args args' mdecl idecl cdecl qret Hwf Hdecl Hu Hu' Hcmp Hargs Hret
    | na na' ρ a a' b b' s1 s1' s2 s2' Hna Hs1 Hwfs1 Hs2 Hwfs2 Ha Hrel Hca Hcb
    | na na' ρ ty ty' codom codom' s s' s2 s2' t t' Hna Hs Hwfs Hs2 Hwfs2 Hty Hrel Hcty Hcc Hct
    | na na' ρ t t' ty ty' codom codom' s s' s2 u u' Hna Hs Hwfs Ht Hty Hrel Hct Hcty Hcc Hcu
    | na na' ρ t t' u u' A A' B B' sA sA' sB sB' Hna HsA HwfsA HsB HwfsB HA Hrel HcA HcB Hct Hcu
    | p c c' u u' mdecl idecl cdecl pdecl args args' fm s s' qsc_ty qfty
        Hdecl Hs Hwfs Hcmp Hu Hu' Hlen Hsty Hpars Hcc Hsc_eq Heqs Hfty
    | na ρ A t a B sA sB na' A' B' sA' sB' HA Hrel HB Ht Ha Hlam
    | na ρ A t a B sA sB Ha HA Hrel Ht HB
    | i body decl Hwf Hnth Hbody
    | c decl body qbody qT u Hdecl Hcst Hft Hbd Hqbd Hfb
    | ci mdecl idecl cdecl c u args p ps brs br indices qsc_ty qret predctx ptm
        Hdecl Hcmp Hrel Hc Hsc_eq Hirr Hctor Hargs Hnode Hpret Hside Hbrs Hcty Hbr Hnl Hlen Hret
    | p u pars fm s mdecl idecl cdecl pdecl args u' arg T Hp Harg Hnth Hdecl Hargs Hnode
    | mfix idx args narg fn arg Targ T Hfix Hunf Hctor Hnth Harg Hrel
    | t u A Ht Hu Hirr
    | na ρ t u A B sA sB HA Hrel HB Ht Hu Heta
    | t u A s s' Htu HA Hs' Hleq
    | t u A s s' Htu HA Hs' Hleq
    | A A' s s' t t' Hs Hs' Ht Ht' Hst Hs't' Hleq1 Hleq2 HAA'
    | A s s' HA Hs' Heq
    | A s s' s'' HA Hs' Hs'' Hleq1 Hleq2
    ]; cbn [qlift].
    - (* qconv_Trans *)
      eapply qconv_Trans; [exact Hcl_dst | exact (IHc _ _ _ _ H1 _ _ _ eq_refl HwfΔ) | exact (IHc _ _ _ _ H2 _ _ _ eq_refl HwfΔ)].
    - (* qconv_Sym *)
      apply qconv_Sym. exact (IHc _ _ _ _ H1 _ _ _ eq_refl HwfΔ).
    - (* qconv_Refl *)
      apply qconv_Refl. exact (IHty _ _ _ _ Ht _ _ _ eq_refl HwfΔ).
    - (* qconv_Conv *)
      eapply qconv_Conv; [exact (IHc _ _ _ _ Htu _ _ _ eq_refl HwfΔ) | exact (IHty _ _ _ _ HB _ _ _ eq_refl HwfΔ) | exact (IHc _ _ _ _ HAB _ _ _ eq_refl HwfΔ)].
    - (* qconv_Sort *)
      apply qconv_Sort; [exact Hwf_dst | exact Hs | exact Hs' | exact Heq].
    - (* qconv_Const *)
      rewrite (qlift_closed (qsubst_instance u qT) #|Δ| #|Γ'|).
      + eapply qconv_Const; try eassumption.
      + eapply closed_upwards; [eapply (qconst_type_closed (wfΣ := wfΣ) Hdecl Hft) | lia].
    - (* qconv_Ind *)
      eapply qconv_Ind; try eassumption.
      assert (Htel : rename_telescope f (List.rev (ind_telescope mdecl idecl u)) = List.rev (ind_telescope mdecl idecl u)).
      { apply rename_telescope_closed.
        unfold ind_telescope. rewrite closedn_subst_instance_context.
        exact (declared_inductive_closed_pars_indices Hdecl). }
      rewrite <- Htel.
      eapply (qconv_ctx_inst_map (h_q := qlift #|Δ| #|Γ'|) (h := rename f)
                (H := rename_telescope f) (H1 := rename_telescope (shiftn 1 f)));
        [exact Hargs | | | reflexivity | apply rename_telescope_cons | intro a; apply rename_subst_telescope].
      + intros x y T0 [qT' [Hxy Hfq]].
        exists (qlift #|Δ| #|Γ'| qT'). split.
        * exact (IHc _ _ _ _ Hxy _ _ _ eq_refl HwfΔ).
        * rewrite forget_qlift, lift_rename, Hfq. reflexivity.
      + intros x. rewrite forget_qlift, lift_rename. reflexivity.
    - (* qconv_Construct *)
      assert (Hlen_args : #|List.map forget args| = context_assumptions (cstr_telescope i mdecl cdecl u)).
      { rewrite length_map, (qconv_ctx_inst_length Hargs), context_assumptions_rev. reflexivity. }
      eapply qconv_Construct; try eassumption.
      + assert (Htel : rename_telescope f (List.rev (cstr_telescope i mdecl cdecl u)) = List.rev (cstr_telescope i mdecl cdecl u))
          by (apply rename_telescope_closed; exact (cstr_telescope_closed Hdecl)).
        rewrite <- Htel.
        eapply (qconv_ctx_inst_map (h_q := qlift #|Δ| #|Γ'|) (h := rename f)
                  (H := rename_telescope f) (H1 := rename_telescope (shiftn 1 f)));
          [exact Hargs | | | reflexivity | apply rename_telescope_cons | intro a; apply rename_subst_telescope].
        * intros x y T0 [qT' [Hxy Hfq]].
          exists (qlift #|Δ| #|Γ'| qT'). split.
          -- exact (IHc _ _ _ _ Hxy _ _ _ eq_refl HwfΔ).
          -- rewrite forget_qlift, lift_rename, Hfq. reflexivity.
        * intros x. rewrite forget_qlift, lift_rename. reflexivity.
      + rewrite forget_qlift, lift_rename, Hret. fold f. rewrite (rename_cstr_node_type (wfΣ := wfΣ) f Hdecl Hlen_args).
        f_equal. rewrite !map_map. apply map_ext. intro x. rewrite forget_qlift, lift_rename. reflexivity.
    - (* qconv_Prod *)
      eapply qconv_Prod; try eassumption.
      + exact (IHty _ _ _ _ Ha _ _ _ eq_refl HwfΔ).
      + exact (IHc _ _ _ _ Hca _ _ _ eq_refl HwfΔ).
      + pose proof (IHc _ _ _ _ Hcb Γ (qvass na ρ s1 a :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
    - (* qconv_Lambda *)
      eapply qconv_Lambda; try eassumption.
      + exact (IHty _ _ _ _ Hty _ _ _ eq_refl HwfΔ).
      + exact (IHc _ _ _ _ Hcty _ _ _ eq_refl HwfΔ).
      + pose proof (IHc _ _ _ _ Hcc Γ (qvass na ρ s ty :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
      + pose proof (IHc _ _ _ _ Hct Γ (qvass na ρ s ty :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
    - (* qconv_LetIn *)
      rewrite qlift_qsubst1.
      eapply qconv_LetIn; try eassumption.
      + exact (IHty _ _ _ _ Ht _ _ _ eq_refl HwfΔ).
      + exact (IHty _ _ _ _ Hty _ _ _ eq_refl HwfΔ).
      + exact (IHc _ _ _ _ Hct _ _ _ eq_refl HwfΔ).
      + exact (IHc _ _ _ _ Hcty _ _ _ eq_refl HwfΔ).
      + pose proof (IHc _ _ _ _ Hcc Γ (qvdef na ρ s t ty :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
      + pose proof (IHc _ _ _ _ Hcu Γ (qvdef na ρ s t ty :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
    - (* qconv_App *)
      rewrite qlift_qsubst1.
      eapply qconv_App; try eassumption.
      + exact (IHty _ _ _ _ HA _ _ _ eq_refl HwfΔ).
      + exact (IHc _ _ _ _ HcA _ _ _ eq_refl HwfΔ).
      + pose proof (IHc _ _ _ _ HcB Γ (qvass na ρ sA A :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
      + exact (IHc _ _ _ _ Hct _ _ _ eq_refl HwfΔ).
      + exact (IHc _ _ _ _ Hcu _ _ _ eq_refl HwfΔ).
    - (* qconv_Proj *)
      assert (He0 : rename f (subst0 (forget c :: List.rev args) pdecl.(proj_type)@[u])
                  = subst0 (forget (qlift #|Δ| #|Γ'| c) :: List.rev (List.map (lift #|Δ| #|Γ'|) args))
                      pdecl.(proj_type)@[u]).
      { rewrite rename_subst0; cbn. rewrite forget_qlift, lift_rename, map_rev. f_equal.
        - f_equal. f_equal. apply map_ext. intro x. symmetry; apply lift_rename.
        - rewrite rename_subst_instance. f_equal.
          rewrite rename_closedn; [reflexivity |].
          eapply declared_projection_closed_type in Hdecl.
          rewrite List.length_rev, Hlen. exact Hdecl. }
      eapply qconv_Proj; try eassumption.
      + rewrite length_map. exact Hlen.
      + rewrite <- He0. exact (typing_rename_P Hren Hsty).
      + assert (Htel : rename_telescope f (List.rev (subst_instance u (ind_params mdecl : context))) =
                       List.rev (subst_instance u (ind_params mdecl : context))).
        { apply rename_telescope_closed.
          rewrite closedn_subst_instance_context.
          exact (declared_inductive_closed_params (proj1 (proj1 Hdecl))). }
        replace (List.map (lift #|Δ| #|Γ'|) args) with (List.map (rename f) args)
          by (apply map_ext; intro x; symmetry; apply lift_rename).
        replace (List.map (lift #|Δ| #|Γ'|) args') with (List.map (rename f) args')
          by (apply map_ext; intro x; symmetry; apply lift_rename).
        rewrite <- Htel.
        exact (pcuic_conv_ctx_inst_rename Hren Hcl_src Hpars).
      + exact (IHc _ _ _ _ Hcc _ _ _ eq_refl HwfΔ).
      + rewrite forget_qlift, Hsc_eq. reflexivity.
      + rewrite forget_qlift, lift_rename, Hfty. fold f. exact He0.
    - (* qconv_Beta *)
      rewrite !qlift_qsubst1.
      eapply qconv_Beta; try eassumption.
      + exact (IHty _ _ _ _ HA _ _ _ eq_refl HwfΔ).
      + pose proof (IHty _ _ _ _ HB Γ (qvass na ρ sA A :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
      + pose proof (IHty _ _ _ _ Ht Γ (qvass na ρ sA A :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
      + exact (IHty _ _ _ _ Ha _ _ _ eq_refl HwfΔ).
      + exact (IHty _ _ _ _ Hlam _ _ _ eq_refl HwfΔ).
    - (* qconv_Zeta *)
      rewrite !qlift_qsubst1.
      eapply qconv_Zeta; try eassumption.
      + exact (IHty _ _ _ _ Ha _ _ _ eq_refl HwfΔ).
      + exact (IHty _ _ _ _ HA _ _ _ eq_refl HwfΔ).
      + pose proof (IHty _ _ _ _ Ht Γ (qvdef na ρ sA a A :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
      + pose proof (IHty _ _ _ _ HB Γ (qvdef na ρ sA a A :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
    - (* qconv_Rel *)
      destruct (Nat.leb #|Γ'| i) eqn:Hleb.
      + apply Nat.leb_le in Hleb.
        (* i >= #|Γ'| : variable in Γ *)
        rewrite nth_error_app2 in Hnth; [| lia].
        assert (Hnth' : nth_error (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) (#|Δ| + i) = Some decl).
        { rewrite nth_error_app2; [| rewrite qlift_ctx_length; lia].
          rewrite nth_error_app2; [| rewrite qlift_ctx_length; lia].
          rewrite qlift_ctx_length.
          replace (#|Δ| + i - #|Γ'| - #|Δ|) with (i - #|Γ'|) by lia. exact Hnth. }
        unfold qlift0.
        rewrite !qsimpl_lift; try lia.
        replace (#|Δ| + S i) with (S (#|Δ| + i)) by lia.
        exact (qconv_Rel qtyping Σ Μ _ (#|Δ| + i) body decl Hwf_dst Hnth' Hbody).
      + apply Nat.leb_gt in Hleb.
        (* i < #|Γ'| : variable in Γ' *)
        rewrite nth_error_app1 in Hnth; [| lia].
        assert (Hnth' : nth_error (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) i =
                        Some (qlift_decl #|Δ| (#|Γ'| - S i) decl)).
        { rewrite nth_error_app1; [| rewrite qlift_ctx_length; lia].
          rewrite nth_error_qlift_ctx, Hnth. cbn. f_equal. f_equal. lia. }
        assert (Hbd' : (qlift_decl #|Δ| (#|Γ'| - S i) decl).(qd_body) = Some (qlift #|Δ| (#|Γ'| - S i) body)).
        { unfold qlift_decl; cbn. rewrite Hbody. reflexivity. }
        pose proof (qconv_Rel qtyping Σ Μ _ i _ _ Hwf_dst Hnth' Hbd') as Hrel_res.
        cbn [qd_type qlift_decl] in Hrel_res.
        unfold qlift0 in *.
        rewrite !(qlift_qlift _ #|Δ| (#|Γ'| - S i) (S i) 0) in Hrel_res; try lia.
        replace (#|Γ'| - S i + S i) with #|Γ'| in Hrel_res by lia.
        exact Hrel_res.
    - (* qconv_Delta *)
      rewrite (qlift_closed (qsubst_instance u qT) #|Δ| #|Γ'|);
        [| eapply closed_upwards; [eapply (qconst_type_closed (wfΣ := wfΣ) Hdecl Hft) | lia]].
      rewrite (qlift_closed (qsubst_instance u qbody) #|Δ| #|Γ'|);
        [| eapply closed_upwards; [eapply (qconst_body_closed (wfΣ := wfΣ) Hdecl Hbd Hfb) | lia]].
      eapply qconv_Delta; try eassumption.
      pose proof (IHty _ _ _ _ Hcst _ _ _ eq_refl HwfΔ) as Hcst'.
      cbn [qlift] in Hcst'.
      rewrite (qlift_closed (qsubst_instance u qT) #|Δ| #|Γ'|) in Hcst';
        [exact Hcst' | eapply closed_upwards; [eapply (qconst_type_closed (wfΣ := wfΣ) Hdecl Hft) | lia]].
    - (* qconv_Iota *)
      assert (Hwfp : wf_predicate mdecl idecl p) by (destruct Hside; assumption).
      assert (Hlen_args : #|List.map forget args| = context_assumptions (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))).
      { rewrite (ctx_inst_length Hargs), context_assumptions_rev. reflexivity. }
      rewrite (qlift_qiota_red #|Δ| #|Γ'| ci.(ci_npar) args br Hnl Hlen).
      rewrite map_predicate_k_lift_rename.
      assert (Hctor_decl : declared_constructor Σ (ci.(ci_ind), c) mdecl idecl cdecl) by (split; assumption).
      eapply (qconv_Iota _ _ _ _ ci mdecl idecl cdecl c u (List.map (qlift #|Δ| #|Γ'|) args)
                (rename_predicate f p) ps
                (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs)
                (qlift_branch (qlift #|Δ|) #|Γ'| br)
                (List.map (rename f) indices)
                (qlift #|Δ| #|Γ'| qsc_ty)
                (qlift #|Δ| #|Γ'| qret)); try eassumption.
      + exact (IHty _ _ _ _ Hc _ _ _ eq_refl HwfΔ).
      + rewrite forget_qlift, lift_rename, Hsc_eq. cbn. rewrite map_app. reflexivity.
      + pose proof (pcuic_is_relevant_rename Hren Hirr) as Hirr'.
        cbn in Hirr'. rewrite map_app in Hirr'. exact Hirr'.
      + assert (Htel : rename_telescope f (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) =
                       List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst)))
          by (apply rename_telescope_closed; exact (cstr_telescope_closed Hctor_decl)).
        replace (List.map forget (List.map (qlift #|Δ| #|Γ'|) args))
          with (List.map (rename f) (List.map forget args))
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qlift, lift_rename; reflexivity).
        change (puinst (rename_predicate f p)) with (puinst p). rewrite <- Htel. exact (pcuic_ctx_inst_rename Hren Hargs).
      + replace (List.map forget (List.map (qlift #|Δ| #|Γ'|) args))
          with (List.map (rename f) (List.map forget args))
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qlift, lift_rename; reflexivity).
        change (puinst (rename_predicate f p)) with (puinst p). rewrite <- (rename_cstr_node_type (wfΣ := wfΣ) f Hctor_decl Hlen_args), Hnode.
        cbn. rewrite map_app. reflexivity.
      + (* preturn *)
        assert (Hpctx : rename_context f predctx =
                        case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
          by exact (rename_case_predicate_context (Σ := Σ) (wfΣ := wfΣ) Hdecl Hwfp).
        rewrite <- Hpctx.
        assert (Hwf_pctx : wf_local Σ (forget_ctx (Γ' ++ Γ) ,,, predctx))
          by exact (typing_wf_local Hpret).
        assert (Hren_p : renaming (shiftnP #|forget_ctx (Γ' ++ Γ) ,,, predctx| (fun _ => true)) Σ
                           (forget_ctx (Γ' ++ Γ) ,,, predctx)
                           (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) ,,, rename_context f predctx)
                           (shiftn #|predctx| f)).
        { split.
          - eapply (wfl_ren (Σ := Σ) (P := (fun _ => true))); [| exact Hren].
            eapply All_local_env_impl; [exact Hwf_pctx |].
            intros Δ0 j hj. eapply lift_typing_impl; [exact hj |].
            intros t0 T0 ht0. split; [exact ht0 | intros P0 Δ1 f1 hf1; exact (typing_rename_P hf1 ht0)].
          - eapply urenaming_ext.
            + rewrite app_context_length, <- shiftnP_add. reflexivity.
            + reflexivity.
            + apply urenaming_context. exact Hren.2. }
        pose proof (typing_rename_P Hren_p Hpret) as Hpret'.
        cbn in Hpret'.
        replace #|predctx| with #|p.(pcontext)| in Hpret'
          by (unfold predctx; symmetry; apply (case_predicate_context_length (ci := ci) Hwfp)).
        exact Hpret'.
      + exact (pcuic_csc_rename Hdecl Hren Hside).
      + replace (List.map (forget_branch forget) (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs))
          with (List.map (rename_branch f) (List.map (forget_branch forget) brs)).
        * exact (pcuic_cbt_rename Hdecl Hwfp Hren Hbrs).
        * rewrite !map_map. apply map_ext. intro x. symmetry. apply forget_qlift_branch_rename.
      + pose proof (typing_rename_P Hren Hcty) as Hcty'.
        cbn in Hcty'.
        rewrite (rename_case_type (Σ := Σ) (wfΣ := wfΣ) f Hdecl Hwfp) in Hcty'.
        cbn in Hcty'.
        replace (List.map (rename f) (List.map forget args))
          with (List.map forget (List.map (qlift #|Δ| #|Γ'|) args)) in Hcty'
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qlift, lift_rename; reflexivity).
        exact Hcty'.
      + rewrite nth_error_map, Hbr. reflexivity.
      + rewrite length_map. exact Hlen.
      + rewrite forget_qlift, lift_rename, Hret. fold f. rewrite (rename_case_type (Σ := Σ) (wfΣ := wfΣ) f Hdecl Hwfp).
        cbn. replace (List.map (rename f) (List.map forget args))
          with (List.map forget (List.map (qlift #|Δ| #|Γ'|) args))
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qlift, lift_rename; reflexivity).
        reflexivity.
    - (* qconv_Proj_red *)
      assert (Hctor_decl : declared_constructor Σ (p.(proj_ind), 0) mdecl idecl cdecl) by exact (proj1 Hdecl).
      assert (Hlen_args : #|List.map forget args| = context_assumptions (cstr_telescope p.(proj_ind) mdecl cdecl u)).
      { rewrite (ctx_inst_length Hargs), context_assumptions_rev. reflexivity. }
      eapply qconv_Proj_red; try eassumption.
      + exact (IHty _ _ _ _ Hp _ _ _ eq_refl HwfΔ).
      + exact (IHty _ _ _ _ Harg _ _ _ eq_refl HwfΔ).
      + rewrite nth_error_map, Hnth. reflexivity.
      + assert (Htel : rename_telescope f (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) =
                       List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u))
          by (apply rename_telescope_closed; exact (cstr_telescope_closed Hctor_decl)).
        replace (List.map forget (List.map (qlift #|Δ| #|Γ'|) args))
          with (List.map (rename f) (List.map forget args))
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qlift, lift_rename; reflexivity).
        rewrite <- Htel. exact (pcuic_ctx_inst_rename Hren Hargs).
      + replace (List.map forget (List.map (qlift #|Δ| #|Γ'|) args))
          with (List.map (rename f) (List.map forget args))
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qlift, lift_rename; reflexivity).
        rewrite <- (rename_cstr_node_type (wfΣ := wfΣ) f Hctor_decl Hlen_args), Hnode.
        cbn. f_equal. apply map_ext. intro x. symmetry; apply lift_rename.
    - (* qconv_Fix_red *)
      rewrite !qlift_qmkApps. cbn [qlift].
      eapply qconv_Fix_red.
      + pose proof (IHty _ _ _ _ Hfix _ _ _ eq_refl HwfΔ) as Hfix'.
        rewrite qlift_qmkApps in Hfix'. exact Hfix'.
      + exact (qlift_qunfold_fix #|Δ| #|Γ'| mfix idx narg fn Hunf).
      + rewrite map_map. unfold qlift_app_annot; cbn.
        rewrite <- map_map. exact (qlift_is_qconstructor #|Δ| #|Γ'| narg _ Hctor).
      + rewrite nth_error_map, Hnth. reflexivity.
      + exact (IHty _ _ _ _ Harg _ _ _ eq_refl HwfΔ).
      + rewrite forget_qlift, lift_rename. exact (pcuic_is_relevant_rename Hren Hrel).
    - (* qconv_PI *)
      eapply qconv_PI.
      + exact (IHty _ _ _ _ Ht _ _ _ eq_refl HwfΔ).
      + exact (IHty _ _ _ _ Hu _ _ _ eq_refl HwfΔ).
      + rewrite forget_qlift, lift_rename. exact (pcuic_is_irrelevant_rename Hren Hirr).
    - (* qconv_Eta_fun *)
      eapply qconv_Eta_fun; try eassumption.
      + exact (IHty _ _ _ _ HA _ _ _ eq_refl HwfΔ).
      + pose proof (IHty _ _ _ _ HB Γ (qvass na ρ sA A :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
      + exact (IHty _ _ _ _ Ht _ _ _ eq_refl HwfΔ).
      + exact (IHty _ _ _ _ Hu _ _ _ eq_refl HwfΔ).
      + pose proof (IHc _ _ _ _ Heta Γ (qvass na ρ sA A :: Γ') Δ eq_refl HwfΔ) as Heta'.
        cbn [qlift qlift_ctx qlift_decl length qvass qd_name qd_mult qd_sort qd_body qd_type option_map app] in Heta'.
        rewrite ?Nat.add_0_r in Heta'.
        unfold qlift0 in Heta' |- *.
        rewrite (qlift_qlift A #|Δ| #|Γ'| 1 0); [| lia].
        rewrite (qlift_qlift t #|Δ| #|Γ'| 1 0); [| lia].
        rewrite (qlift_qlift u #|Δ| #|Γ'| 1 0); [| lia].
        rewrite (qlift_qlift B #|Δ| (S #|Γ'|) 1 1); [| lia].
        replace (#|Γ'| + 1) with (S #|Γ'|) by lia.
        replace (S #|Γ'| + 1) with (S (S #|Γ'|)) by lia.
        exact Heta'.
    - (* qconv_Raise *)
      eapply qconv_Raise; [exact (IHc _ _ _ _ Htu _ _ _ eq_refl HwfΔ) | exact (IHty _ _ _ _ HA _ _ _ eq_refl HwfΔ) | exact Hs' | exact Hleq].
    - (* qconv_Lower *)
      eapply qconv_Lower; [exact (IHc _ _ _ _ Htu _ _ _ eq_refl HwfΔ) | exact (IHty _ _ _ _ HA _ _ _ eq_refl HwfΔ) | exact Hs' | exact Hleq].
    - (* qconv_Up *)
      eapply qconv_Up; try eassumption. exact (IHc _ _ _ _ HAA' _ _ _ eq_refl HwfΔ).
    - (* qconv_Up_refl *)
      eapply qconv_Up_refl; [exact (IHty _ _ _ _ HA _ _ _ eq_refl HwfΔ) | exact Hs' | exact Heq].
    - (* qconv_Up_up *)
      eapply qconv_Up_up; [exact (IHty _ _ _ _ HA _ _ _ eq_refl HwfΔ) | exact Hs' | exact Hs'' | exact Hleq1 | exact Hleq2].
  Defined.

  Theorem qlift_typing {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv} {Γ Γ' Δ : qcontext} {σ t T} :
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    qtyping Σ Μ (Γ' ++ Γ) σ t T ->
    qtyping Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) σ (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| T).
  Proof.
    intros HwfΔ H.
    remember (Γ' ++ Γ) as Γ_src eqn:Heq.
    revert Γ Γ' Δ Heq HwfΔ. revert Γ_src σ t T H.
    fix IH 5.
    intros Γ_src σ0 t0 T0 H Γ Γ' Δ Heq HwfΔ.
    pose proof (Hwf_src := typing_wf_local (forget_typing H)).
    revert Γ Γ' Δ Heq HwfΔ Hwf_src.
    destruct H as [
      Γ0 σ n decl Hwf Hnth Hml
    | Γ0 σ s Hwf Hs
    | Γ0 σ na ρ A B s1 s2 HA Hrel HB
    | Γ0 σ na ρ A t B s1 s2 HA Hrel HB Ht
    | Γ0 σ na ρ b B t A s sA HB Hrel Hb HA Ht
    | Γ0 σ t na ρ A B sA sB u HA Hrel HB Ht Hu
    | Γ0 σ cst u decl qT Hwf Hdecl Hinst Hqt Hft Hml
    | Γ0 σ ind u args mdecl idecl Hwf Hdecl Hinst Hargs
    | Γ0 σ ind i u args mdecl idecl cdecl qret Hwf Hdecl Hinst ind_sort_u Hargs Hret
    | Γ0 σ ci p c brs indices ps mdecl idecl qsc_ty qret predctx ptm ind_sort_u
        Hdecl Hpret Hc Hsc_eq Hside Hwfbrs Hbrs Hcty Hret
    | Γ0 σ p c u mdecl idecl cdecl pdecl args fm s qsc_ty qfty
        Hdecl Hinst Hfm Hml Hc Hsc_eq Hlen Hpars Hsty Heqs Hfty
    | Γ0 σ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
    | Γ0 σ t A B s Ht HB Hconv
    | Γ0 σ A s s' HA Hs' Hleq
    | Γ0 σ t A s s' Ht HA Hs' Hleq
    | Γ0 σ t A s s' Ht HA Hs' Hleq
    ]; intros Γ Γ' Δ Heq HwfΔ Hwf_src; subst Γ0;
    pose proof (Hren := qweakening_renaming Γ Γ' Δ Hwf_src HwfΔ);
    pose proof (Hwf_dst := Hren.1);
    set (f := lift_renaming #|Δ| #|Γ'|) in *;
    cbn [qlift].
    - (* qtype_Rel *)
      destruct (Nat.leb #|Γ'| n) eqn:Hleb.
      + apply Nat.leb_le in Hleb.
        rewrite nth_error_app2 in Hnth; [| lia].
        assert (Hnth' : nth_error (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) (#|Δ| + n) = Some decl).
        { rewrite nth_error_app2; [| rewrite qlift_ctx_length; lia].
          rewrite nth_error_app2; [| rewrite qlift_ctx_length; lia].
          rewrite qlift_ctx_length.
          replace (#|Δ| + n - #|Γ'| - #|Δ|) with (n - #|Γ'|) by lia. exact Hnth. }
        unfold qlift0. rewrite qsimpl_lift; try lia.
        replace (#|Δ| + S n) with (S (#|Δ| + n)) by lia.
        exact (qtype_Rel Σ Μ _ σ (#|Δ| + n) decl Hwf_dst Hnth' Hml).
      + apply Nat.leb_gt in Hleb.
        rewrite nth_error_app1 in Hnth; [| lia].
        assert (Hnth' : nth_error (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) n =
                        Some (qlift_decl #|Δ| (#|Γ'| - S n) decl)).
        { rewrite nth_error_app1; [| rewrite qlift_ctx_length; lia].
          rewrite nth_error_qlift_ctx, Hnth. cbn. f_equal. f_equal. lia. }
        pose proof (qtype_Rel Σ Μ _ σ n (qlift_decl #|Δ| (#|Γ'| - S n) decl) Hwf_dst Hnth' Hml) as Hres.
        cbn [qd_type qlift_decl] in Hres.
        unfold qlift0 in *.
        rewrite (qlift_qlift _ #|Δ| (#|Γ'| - S n) (S n) 0) in Hres; try lia.
        replace (#|Γ'| - S n + S n) with #|Γ'| in Hres by lia.
        exact Hres.
    - (* qtype_Sort *)
      apply qtype_Sort; [exact Hwf_dst | exact Hs].
    - (* qtype_Prod *)
      eapply qtype_Prod; try eassumption.
      + exact (IH _ _ _ _ HA _ _ _ eq_refl HwfΔ).
      + pose proof (IH _ _ _ _ HB Γ (qvass na ρ s1 A :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
    - (* qtype_Lambda *)
      eapply qtype_Lambda; try eassumption.
      + exact (IH _ _ _ _ HA _ _ _ eq_refl HwfΔ).
      + pose proof (IH _ _ _ _ HB Γ (qvass na ρ s1 A :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
      + pose proof (IH _ _ _ _ Ht Γ (qvass na ρ s1 A :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
    - (* qtype_LetIn *)
      rewrite qlift_qsubst1.
      eapply qtype_LetIn; try eassumption.
      + exact (IH _ _ _ _ HB _ _ _ eq_refl HwfΔ).
      + exact (IH _ _ _ _ Hb _ _ _ eq_refl HwfΔ).
      + pose proof (IH _ _ _ _ HA Γ (qvdef na ρ s b B :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
      + pose proof (IH _ _ _ _ Ht Γ (qvdef na ρ s b B :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
    - (* qtype_App *)
      rewrite qlift_qsubst1.
      eapply qtype_App; try eassumption.
      + exact (IH _ _ _ _ HA _ _ _ eq_refl HwfΔ).
      + pose proof (IH _ _ _ _ HB Γ (qvass na ρ sA A :: Γ') Δ eq_refl HwfΔ) as H'. qlift_ext H'.
      + exact (IH _ _ _ _ Ht _ _ _ eq_refl HwfΔ).
      + exact (IH _ _ _ _ Hu _ _ _ eq_refl HwfΔ).
    - (* qtype_Const *)
      rewrite (qlift_closed (qsubst_instance u qT) #|Δ| #|Γ'|);
        [| eapply closed_upwards; [eapply (qconst_type_closed (wfΣ := wfΣ) Hdecl Hft) | lia]].
      eapply qtype_Const; try eassumption.
    - (* qtype_Ind *)
      eapply qtype_Ind; try eassumption.
      assert (Htel : rename_telescope f (List.rev (ind_telescope mdecl idecl u)) = List.rev (ind_telescope mdecl idecl u)).
      { apply rename_telescope_closed.
        unfold ind_telescope. rewrite closedn_subst_instance_context.
        exact (declared_inductive_closed_pars_indices Hdecl). }
      rewrite <- Htel at 2.
      eapply (qctx_inst_map (h_q := qlift #|Δ| #|Γ'|) (h := rename f)
                (H := rename_telescope f) (H1 := rename_telescope (shiftn 1 f)));
        [exact Hargs | | | reflexivity | apply rename_telescope_cons | intro a; apply rename_subst_telescope].
      + intros m x T _ [qT' [Hx Hfq]].
        exists (qlift #|Δ| #|Γ'| qT'). split.
        * exact (IH _ _ _ _ Hx _ _ _ eq_refl HwfΔ).
        * rewrite forget_qlift, lift_rename, Hfq. reflexivity.
      + intros x. rewrite forget_qlift, lift_rename. reflexivity.
    - (* qtype_Construct *)
      assert (Hlen_args : #|List.map forget args| = context_assumptions (cstr_telescope ind mdecl cdecl u)).
      { rewrite length_map, (qctx_inst_length Hargs), context_assumptions_rev. reflexivity. }
      eapply qtype_Construct; try eassumption.
      + assert (Htel : rename_telescope f (List.rev (cstr_telescope ind mdecl cdecl u)) = List.rev (cstr_telescope ind mdecl cdecl u))
          by (apply rename_telescope_closed; exact (cstr_telescope_closed Hdecl)).
        rewrite <- Htel.
        eapply (qctx_inst_map (h_q := qlift #|Δ| #|Γ'|) (h := rename f)
                  (H := rename_telescope f) (H1 := rename_telescope (shiftn 1 f)));
          [exact Hargs | | | reflexivity | apply rename_telescope_cons | intro a; apply rename_subst_telescope].
        * intros m x T _ [qT' [Hx Hfq]].
          exists (qlift #|Δ| #|Γ'| qT'). split.
          -- exact (IH _ _ _ _ Hx _ _ _ eq_refl HwfΔ).
          -- rewrite forget_qlift, lift_rename, Hfq. reflexivity.
        * intros x. rewrite forget_qlift, lift_rename. reflexivity.
      + rewrite forget_qlift, lift_rename, Hret. fold f. rewrite (rename_cstr_node_type (wfΣ := wfΣ) f Hdecl Hlen_args).
        f_equal. rewrite !map_map. apply map_ext. intro x. rewrite forget_qlift, lift_rename. reflexivity.
    - (* qtype_Case *)
      assert (Hwfp : wf_predicate mdecl idecl p) by (destruct Hside; assumption).
      rewrite map_predicate_k_lift_rename.
      eapply (qtype_Case _ _ _ _ ci (rename_predicate f p) (qlift #|Δ| #|Γ'| c)
                (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs)
                (List.map (rename f) indices) ps mdecl idecl
                (qlift #|Δ| #|Γ'| qsc_ty) (qlift #|Δ| #|Γ'| qret)); try eassumption.
      + (* preturn *)
        assert (Hpctx : rename_context f predctx =
                        case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
          by exact (rename_case_predicate_context (Σ := Σ) (wfΣ := wfΣ) Hdecl Hwfp).
        rewrite <- Hpctx.
        assert (Hwf_pctx : wf_local Σ (forget_ctx (Γ' ++ Γ) ,,, predctx))
          by exact (typing_wf_local Hpret).
        assert (Hren_p : renaming (shiftnP #|forget_ctx (Γ' ++ Γ) ,,, predctx| (fun _ => true)) Σ
                           (forget_ctx (Γ' ++ Γ) ,,, predctx)
                           (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) ,,, rename_context f predctx)
                           (shiftn #|predctx| f)).
        { split.
          - eapply (wfl_ren (Σ := Σ) (P := (fun _ => true))); [| exact Hren].
            eapply All_local_env_impl; [exact Hwf_pctx |].
            intros Δ0 j hj. eapply lift_typing_impl; [exact hj |].
            intros t0 T0 ht0. split; [exact ht0 | intros P0 Δ1 f1 hf1; exact (typing_rename_P hf1 ht0)].
          - eapply urenaming_ext.
            + rewrite app_context_length, <- shiftnP_add. reflexivity.
            + reflexivity.
            + apply urenaming_context. exact Hren.2. }
        pose proof (typing_rename_P Hren_p Hpret) as Hpret'.
        cbn in Hpret'.
        replace #|predctx| with #|p.(pcontext)| in Hpret'
          by (unfold predctx; symmetry; apply (case_predicate_context_length (ci := ci) Hwfp)).
        exact Hpret'.
      + exact (IH _ _ _ _ Hc _ _ _ eq_refl HwfΔ).
      + rewrite forget_qlift, lift_rename, Hsc_eq. cbn. rewrite map_app. reflexivity.
      + exact (pcuic_csc_rename Hdecl Hren Hside).
      + replace (List.map (forget_branch forget) (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs))
          with (List.map (rename_branch f) (List.map (forget_branch forget) brs)).
        * eapply rename_wf_branches; exact Hwfbrs.
        * rewrite !map_map. apply map_ext. intro x. symmetry. apply forget_qlift_branch_rename.
      + (* All2i branches — direct structural fixpoint on Hbrs for syntactic guardedness *)
        refine ((fix IHbr idx0 cds0 brs0
          (Hb : All2i (fun i cdecl (br : qbranch qterm) =>
            (br.(qb_mults) = qenv_ctor_mults Μ ci.(ci_ind) i) ×
            eq_context_upto_names br.(qb_ctx) (cstr_branch_context ci mdecl cdecl) ×
            let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p (forget_branch forget br) ptm i cdecl in
            wf_local Σ (forget_ctx (Γ' ++ Γ) ,,, brctxty.1) ×
            { qbr_ctx : qcontext &
              (forget_ctx qbr_ctx = brctxty.1) *
              (List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) qbr_ctx)
               = List.rev (qenv_ctor_mults Μ ci.(ci_ind) i)) *
              { qbr_ty : qterm &
                (qtyping Σ Μ (qbr_ctx ++ Γ' ++ Γ) (eff_mode σ ps) br.(qb_body) qbr_ty *
                 (forget qbr_ty = brctxty.2))%type } }%type ×
            typing Σ (forget_ctx (Γ' ++ Γ) ,,, brctxty.1) brctxty.2 (tSort ps)) idx0 cds0 brs0)
          (Hwfb : Forall2 wf_branch cds0 (List.map (forget_branch forget) brs0))
          (Hnth_cur : forall j cd, nth_error cds0 j = Some cd -> nth_error idecl.(ind_ctors) (idx0 + j) = Some cd)
          : All2i _ idx0 cds0 (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs0) :=
          match Hb in All2i _ _ cds0 brs0 return
            Forall2 wf_branch cds0 (List.map (forget_branch forget) brs0) ->
            (forall j cd, nth_error cds0 j = Some cd -> nth_error idecl.(ind_ctors) (idx0 + j) = Some cd) ->
            All2i _ idx0 cds0 (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs0) with
          | All2i_nil => fun _ _ => All2i_nil
          | All2i_cons cdecl br cds brs' X Hrest => fun Hwfb Hnth_cur =>
              All2i_cons _ (IHbr (S idx0) cds brs' Hrest
                ltac:(inversion Hwfb; assumption)
                ltac:(intros j cd Hj; replace (S idx0 + j) with (idx0 + S j) by lia; exact (Hnth_cur (S j) cd Hj)))
          end Hwfb Hnth_cur) 0 idecl.(ind_ctors) brs Hbrs Hwfbrs (fun j cd Hj => Hj)).
        assert (Hnth_c : nth_error idecl.(ind_ctors) idx0 = Some cdecl).
        { replace idx0 with (idx0 + 0) by lia. exact (Hnth_cur 0 cdecl eq_refl). }
        assert (Hwf_b : wf_branch cdecl (forget_branch forget br)) by (inversion Hwfb; assumption).
        destruct X as [Hbm [Heq_b [Hwf_bl [[qbr_ctx [[Hfctx Hfm] [qbr_ty [Hbody Hfty]]]] Hty_b]]]].
        rename idx0 into i.
        assert (Hctor_decl : declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl) by (split; assumption).
        split; [exact Hbm |].
        split; [exact Heq_b |].
        rewrite forget_qlift_branch_rename. fold f.
        assert (Hcbt_eq :
          case_branch_type ci.(ci_ind) mdecl idecl (rename_predicate f p)
            (rename_branch f (forget_branch forget br))
            (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p)) (rename_predicate f p))
            i cdecl =
          map_pair (rename_context f) (rename (shiftn #|br.(qb_ctx)| f))
            (case_branch_type ci.(ci_ind) mdecl idecl p (forget_branch forget br) ptm i cdecl)).
        { rewrite <- (rename_closed_constructor_body mdecl cdecl f) at 1;
            [| exact (declared_constructor_closed (c := (ci.(ci_ind), i)) Hctor_decl)].
          exact (rename_case_branch_type (wfΣ := wfΣ) f ci i mdecl idecl p (forget_branch forget br) cdecl Hctor_decl Hwfp Hwf_b). }
        cbv zeta. rewrite Hcbt_eq. cbn [fst snd map_pair].
        set (brctxty := case_branch_type ci.(ci_ind) mdecl idecl p (forget_branch forget br) ptm i cdecl) in *.
        assert (Hbrlen : #|qbr_ctx| = #|br.(qb_ctx)|).
        { rewrite <- forget_ctx_length, Hfctx.
          unfold brctxty. rewrite case_branch_type_fst.
          unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen, inst_case_context.
          rewrite map2_length; [len; reflexivity | len; pose proof (wf_branch_length Hwf_b) as Hwl; cbn in Hwl; exact Hwl]. }
        assert (Hwf_br_dst : wf_local Σ (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) ,,, rename_context f brctxty.1)).
        { eapply (wfl_ren (Σ := Σ) (P := (fun _ => true))); [| exact Hren].
          eapply All_local_env_impl; [exact Hwf_bl |].
          intros Δ0 j hj. eapply lift_typing_impl; [exact hj |].
          intros t0 T0 ht0. split; [exact ht0 | intros P0 Δ1 f1 hf1; exact (typing_rename_P hf1 ht0)]. }
        split; [exact Hwf_br_dst |].
        split.
        * exists (qlift_ctx #|Δ| #|Γ'| qbr_ctx).
          split.
          -- split.
             ++ rewrite forget_qlift_ctx, Hfctx. symmetry. apply rename_context_lift_context.
             ++ rewrite qlift_ctx_filter_mults. exact Hfm.
          -- exists (qlift #|Δ| (#|qbr_ctx| + #|Γ'|) qbr_ty).
             split.
             ++ pose proof (IH _ _ _ _ Hbody Γ (qbr_ctx ++ Γ') Δ (app_assoc qbr_ctx Γ' Γ) HwfΔ) as Hbody'.
                rewrite qlift_ctx_app, Nat.add_0_r, length_app, <- app_assoc in Hbody'.
                unfold qlift_branch; cbn. rewrite <- Hbrlen. exact Hbody'.
             ++ rewrite forget_qlift, lift_rename, Hfty, <- Hbrlen.
                apply rename_ext. intro j. symmetry. apply shiftn_lift_renaming.
        * assert (Hren_b : renaming (shiftnP #|forget_ctx (Γ' ++ Γ) ,,, brctxty.1| (fun _ => true)) Σ
                             (forget_ctx (Γ' ++ Γ) ,,, brctxty.1)
                             (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) ,,, rename_context f brctxty.1)
                             (shiftn #|brctxty.1| f)).
          { split; [exact Hwf_br_dst |].
            eapply urenaming_ext.
            - rewrite app_context_length, <- shiftnP_add. reflexivity.
            - reflexivity.
            - apply urenaming_context. exact Hren.2. }
          pose proof (typing_rename_P Hren_b Hty_b) as Hty_b'.
          cbn in Hty_b'.
          replace #|brctxty.1| with #|qb_ctx br| in Hty_b'
            by (rewrite <- Hfctx, forget_ctx_length; symmetry; exact Hbrlen).
          exact Hty_b'.
      + pose proof (typing_rename_P Hren Hcty) as Hcty'.
        cbn in Hcty'.
        rewrite (rename_case_type (Σ := Σ) (wfΣ := wfΣ) f Hdecl Hwfp) in Hcty'.
        rewrite forget_qlift, lift_rename. exact Hcty'.
      + rewrite forget_qlift, lift_rename, Hret. fold f. rewrite (rename_case_type (Σ := Σ) (wfΣ := wfΣ) f Hdecl Hwfp).
        rewrite forget_qlift, lift_rename. reflexivity.
    - (* qtype_Proj *)
      assert (He0 : rename f (subst0 (forget c :: List.rev args) pdecl.(proj_type)@[u])
                  = subst0 (forget (qlift #|Δ| #|Γ'| c) :: List.rev (List.map (lift #|Δ| #|Γ'|) args))
                      pdecl.(proj_type)@[u]).
      { rewrite rename_subst0; cbn. rewrite forget_qlift, lift_rename, map_rev. f_equal.
        - f_equal. f_equal. apply map_ext. intro x. symmetry; apply lift_rename.
        - rewrite rename_subst_instance. f_equal.
          rewrite rename_closedn; [reflexivity |].
          eapply declared_projection_closed_type in Hdecl.
          rewrite List.length_rev, Hlen. exact Hdecl. }
      eapply qtype_Proj; try eassumption.
      + exact (IH _ _ _ _ Hc _ _ _ eq_refl HwfΔ).
      + rewrite forget_qlift, Hsc_eq. reflexivity.
      + rewrite length_map. exact Hlen.
      + assert (Htel : rename_telescope f (List.rev (subst_instance u (ind_params mdecl : context))) =
                       List.rev (subst_instance u (ind_params mdecl : context))).
        { apply rename_telescope_closed.
          rewrite closedn_subst_instance_context.
          exact (declared_inductive_closed_params (proj1 (proj1 Hdecl))). }
        replace (List.map (lift #|Δ| #|Γ'|) args) with (List.map (rename f) args)
          by (apply map_ext; intro x; symmetry; apply lift_rename).
        rewrite <- Htel. exact (pcuic_ctx_inst_rename Hren Hpars).
      + rewrite <- He0. exact (typing_rename_P Hren Hsty).
      + rewrite forget_qlift, lift_rename, Hfty. fold f. exact He0.
    - (* qtype_Fix *)
      change (qlift #|Δ| #|Γ'| decl.(qdef_type))
        with (qlift_def (qlift #|Δ|) #|Γ'| (#|mfix| + #|Γ'|) decl).(qdef_type).
      eapply qtype_Fix; try eassumption.
      + rewrite forget_qlift_mfix_rename.
        eapply (guard_rename Fix _ Σ (wfΣ := wfΣ)); [exact Hren.2 | exact Hguard].
      + rewrite nth_error_map, Hnth. reflexivity.
      + apply All_map.
        clear -IH HwfΔ Htypes.
        induction Htypes as [| d ds [Hd Hrel] Hrest IHt]; constructor; [| exact IHt].
        split; [exact (IH _ _ _ _ Hd _ _ _ eq_refl HwfΔ) | exact Hrel].
      + apply All_map. rewrite length_map, <- qlift_ctx_qfix_context.
        assert (Hflen : #|qfix_context mfix| = #|mfix|)
          by (unfold qfix_context; rewrite List.length_rev, mapi_length; reflexivity).
        revert Hbodies Hflen.
        generalize (qfix_context mfix) as fctx.
        generalize #|mfix| as mlen.
        intros mlen fctx Hbodies Hflen.
        clear -IH HwfΔ Hflen Hbodies.
        induction Hbodies as [| d ds [Hb [Ht Hrel]] Hrest IHb]; constructor; [| exact IHb].
        unfold qlift_def; cbn.
        pose proof (IH _ _ _ _ Hb Γ (fctx ++ Γ') Δ (app_assoc fctx Γ' Γ) HwfΔ) as Hb'.
        pose proof (IH _ _ _ _ Ht Γ (fctx ++ Γ') Δ (app_assoc fctx Γ' Γ) HwfΔ) as Ht'.
        rewrite qlift_ctx_app, Nat.add_0_r, length_app, Hflen, <- app_assoc in Hb', Ht'.
        unfold qlift0 in *.
        replace (qlift mlen 0 (qlift #|Δ| #|Γ'| d.(qdef_type)))
          with (qlift #|Δ| (mlen + #|Γ'|) (qlift mlen 0 d.(qdef_type)))
          by (rewrite (qlift_qlift d.(qdef_type) #|Δ| #|Γ'| mlen 0); [f_equal; lia | lia]).
        split; [exact Hb' | split; [exact Ht' | exact Hrel]].
      + rewrite forget_qlift_mfix_rename. exact (rename_wf_fixpoint Σ f _ Hwffix).
      + rewrite forget_qlift_mfix_rename.
        exact (pcuic_fix_obligations_rename Hren Hguard Hobs).
    - (* qtype_Conv *)
      eapply qtype_Conv.
      + exact (IH _ _ _ _ Ht _ _ _ eq_refl HwfΔ).
      + exact (IH _ _ _ _ HB _ _ _ eq_refl HwfΔ).
      + exact (qlift_qconv_gen (wfΣ := wfΣ) IH _ _ _ _ Hconv _ _ _ eq_refl HwfΔ).
    - (* qtype_Up *)
      eapply qtype_Up; [exact (IH _ _ _ _ HA _ _ _ eq_refl HwfΔ) | exact Hs' | exact Hleq].
    - (* qtype_Raise *)
      eapply qtype_Raise; [exact (IH _ _ _ _ Ht _ _ _ eq_refl HwfΔ) | exact (IH _ _ _ _ HA _ _ _ eq_refl HwfΔ) | exact Hs' | exact Hleq].
    - (* qtype_Lower *)
      eapply qtype_Lower; [exact (IH _ _ _ _ Ht _ _ _ eq_refl HwfΔ) | exact (IH _ _ _ _ HA _ _ _ eq_refl HwfΔ) | exact Hs' | exact Hleq].
  Qed.

  Theorem qlift_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv} {Γ Γ' Δ : qcontext} {t u T} :
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    qconv Σ Μ (Γ' ++ Γ) t u T ->
    qconv Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)
      (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| u) (qlift #|Δ| #|Γ'| T).
  Proof.
    intros HwfΔ H.
    eapply (qlift_qconv_gen (wfΣ := wfΣ)); [| exact H | reflexivity | exact HwfΔ].
    intros Γ_src σ t0 T0 Ht Γ0 Γ0' Δ0 -> Hwf.
    exact (qlift_typing (wfΣ := wfΣ) Hwf Ht).
  Qed.

  Corollary qlift_typing_wf_dst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv} {Γ Γ' Δ : qcontext} {σ t T} :
    wf_local Σ (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)) ->
    qtyping Σ Μ (Γ' ++ Γ) σ t T ->
    qtyping Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) σ (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| T).
  Proof.
    intros Hwf Ht.
    rewrite forget_ctx_app in Hwf.
    apply All_local_env_app_inv in Hwf as [HwfΔ _].
    exact (qlift_typing HwfΔ Ht).
  Qed.

  Corollary qlift_qconv_wf_dst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv} {Γ Γ' Δ : qcontext} {t u T} :
    wf_local Σ (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)) ->
    qconv Σ Μ (Γ' ++ Γ) t u T ->
    qconv Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)
      (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| u) (qlift #|Δ| #|Γ'| T).
  Proof.
    intros Hwf Hc.
    rewrite forget_ctx_app in Hwf.
    apply All_local_env_app_inv in Hwf as [HwfΔ _].
    exact (qlift_qconv HwfΔ Hc).
  Qed.

  Corollary qlift0_typing {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv} {Γ Δ : qcontext} {σ t T} :
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    qtyping Σ Μ Γ σ t T ->
    qtyping Σ Μ (Δ ++ Γ) σ (qlift0 #|Δ| t) (qlift0 #|Δ| T).
  Proof.
    intros Hwf Ht.
    exact (qlift_typing (Γ' := []) Hwf Ht).
  Qed.

  Corollary qlift0_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv} {Γ Δ : qcontext} {t u T} :
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    qconv Σ Μ Γ t u T ->
    qconv Σ Μ (Δ ++ Γ) (qlift0 #|Δ| t) (qlift0 #|Δ| u) (qlift0 #|Δ| T).
  Proof.
    intros Hwf Hc.
    exact (qlift_qconv (Γ' := []) Hwf Hc).
  Qed.

End QWeakening.

(* ========================================================================= *)
(** * Section 4: QTT Semiring Substitution ([qsubst_typing] & [qsubst_qconv]) *)
(* ========================================================================= *)

(** Effective mode required for a substituted term bound with multiplicity [ρ]
    at sort [s] under ambient substitution mode [σ]:
    - For computational sorts ([Sort.is_propositional s = false]), the mode is
      [mult_mul σ ρ = eff_mode (mult_mul σ ρ) s].
    - For propositional sorts ([Sort.is_propositional s = true]), [qtype_Rel]
      permits referencing the variable at any mode [τ <= σ] (since
      [eff_mode τ s = MZero <= ρ]), so the substituted term must be typable
      at mode [σ] (which equals [MZero] whenever [σ = MZero]). *)
Definition qsubst_mode (σ ρ : mult) (s : sort) : mult :=
  if Sort.is_propositional s then σ else mult_mul σ ρ.

Lemma qsubst_mode_zero (ρ : mult) (s : sort) :
  qsubst_mode MZero ρ s = MZero.
Proof.
  unfold qsubst_mode. destruct (Sort.is_propositional s); reflexivity.
Qed.

Lemma qsubst_mode_type (σ ρ : mult) (s : sort) :
  Sort.is_propositional s = false ->
  qsubst_mode σ ρ s = eff_mode (mult_mul σ ρ) s.
Proof.
  intros Hs. unfold qsubst_mode, eff_mode. rewrite Hs. reflexivity.
Qed.

Lemma qsubst_mode_mono (σ σ' ρ : mult) (s : sort) :
  mult_le σ' σ = true ->
  mult_le (qsubst_mode σ' ρ s) (qsubst_mode σ ρ s) = true.
Proof.
  intros Hle. unfold qsubst_mode. destruct (Sort.is_propositional s).
  - exact Hle.
  - apply mult_mul_mono; [exact Hle | apply mult_le_refl].
Qed.

Lemma qsubst_mode_rel (σ τ ρ : mult) (s : sort) :
  mult_le τ σ = true ->
  mult_le (eff_mode τ s) ρ = true ->
  mult_le τ (qsubst_mode σ ρ s) = true.
Proof.
  intros Hτσ Hrel. unfold qsubst_mode, eff_mode in *.
  destruct (Sort.is_propositional s).
  - exact Hτσ.
  - rewrite <- (mult_mul_idem τ). apply mult_mul_mono; assumption.
Qed.

(** Helpers for [Upn k (subst_consn s ids)] matching PCUIC's [subst_inst]. *)

Lemma map_predicate_k_subst_Upn s k (p : predicate term) :
  map_predicate_k id (subst s) k p = inst_predicate (Upn k (subst_consn s ids)) p.
Proof.
  destruct p; unfold map_predicate_k, inst_predicate, map_predicate_shift; cbn.
  f_equal.
  - apply map_ext. intro x. apply subst_inst.
  - apply map_ext. intro x. apply subst_inst.
  - rewrite subst_inst. apply inst_ext. intro i.
    rewrite up_Upn. rewrite Upn_Upn. reflexivity.
Qed.

Lemma forget_qsubst_branch_Upn s k (br : qbranch qterm) :
  forget_branch forget (qlift_branch (qsubst s) k br) =
  inst_branch (Upn k (subst_consn (List.map forget s) ids)) (forget_branch forget br).
Proof.
  unfold forget_branch, qlift_branch, inst_branch, map_branch_shift; cbn.
  f_equal. rewrite forget_qsubst, subst_inst.
  apply inst_ext. intro i. rewrite up_Upn, Upn_Upn. reflexivity.
Qed.

Lemma forget_qsubst_mfix_Upn s k (mfix : list (qdef qterm)) :
  List.map (forget_def forget) (List.map (qlift_def (qsubst s) k (#|mfix| + k)) mfix) =
  inst_mfix (List.map (forget_def forget) mfix) (Upn k (subst_consn (List.map forget s) ids)).
Proof.
  unfold inst_mfix. rewrite !map_map, length_map.
  apply map_ext. intro d.
  unfold forget_def, qlift_def, map_def; cbn.
  f_equal.
  - rewrite forget_qsubst, subst_inst. reflexivity.
  - rewrite forget_qsubst, subst_inst.
    apply inst_ext. intro i. rewrite up_Upn, Upn_Upn. reflexivity.
Qed.

Section QSubstitution.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
  Local Abbreviation qconv := (qconv0 qtyping).

  (** Parallel QTT substitution telescope [qsubslet Σ Μ Γ σ s Δ]. *)
  Inductive qsubslet (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext) (σ : mult)
    : list qterm -> qcontext -> Type :=
  | qemptyslet : qsubslet Σ Μ Γ σ [] []
  | qcons_let_ass Δ s na ρ sT t T :
      qsubslet Σ Μ Γ σ s Δ ->
      qtyping Σ Μ Γ (qsubst_mode σ ρ sT) t (qsubst0 s T) ->
      qsubslet Σ Μ Γ σ (t :: s) (qvass na ρ sT T :: Δ)
  | qcons_let_def Δ s na ρ sT t T :
      qsubslet Σ Μ Γ σ s Δ ->
      qtyping Σ Μ Γ (qsubst_mode σ ρ sT) (qsubst0 s t) (qsubst0 s T) ->
      qsubslet Σ Μ Γ σ (qsubst0 s t :: s) (qvdef na ρ sT t T :: Δ).

  Lemma qsubslet_length {Σ Μ Γ σ s Δ} :
    qsubslet Σ Μ Γ σ s Δ -> #|s| = #|Δ|.
  Proof.
    induction 1; cbn; [reflexivity | f_equal; assumption | f_equal; assumption].
  Qed.

  Lemma qsubslet_mode_mono {Σ Μ Γ σ σ' s Δ} :
    mult_le σ' σ = true ->
    qsubslet Σ Μ Γ σ s Δ ->
    qsubslet Σ Μ Γ σ' s Δ.
  Proof.
    intros Hle H.
    induction H; constructor; auto.
    - eapply qtyping_mode_mono; [apply qsubst_mode_mono; exact Hle | exact q].
    - eapply qtyping_mode_mono; [apply qsubst_mode_mono; exact Hle | exact q].
  Qed.

  Lemma qsubslet_forget {Σ Μ Γ σ s Δ} :
    qsubslet Σ Μ Γ σ s Δ ->
    subslet Σ (forget_ctx Γ) (List.map forget s) (forget_ctx Δ).
  Proof.
    induction 1 as [| Δ s na ρ sT t T Hs IHs Ht | Δ s na ρ sT t T Hs IHs Ht]; cbn.
    - constructor.
    - apply cons_let_ass; [exact IHs |].
      pose proof (forget_typing Ht) as Ht'. rewrite forget_qsubst0 in Ht'. exact Ht'.
    - rewrite forget_qsubst0.
      apply cons_let_def; [exact IHs |].
      pose proof (forget_typing Ht) as Ht'. rewrite !forget_qsubst0 in Ht'. exact Ht'.
  Qed.

  Lemma qsubslet_nth_error {Σ Μ Γ σ s Δ decl n} :
    qsubslet Σ Μ Γ σ s Δ ->
    nth_error Δ n = Some decl ->
    { u : qterm &
      (nth_error s n = Some u) *
      qtyping Σ Μ Γ (qsubst_mode σ decl.(qd_mult) decl.(qd_sort)) u
        (qsubst0 (skipn (S n) s) decl.(qd_type)) *
      match decl.(qd_body) return Type with
      | Some b => u = qsubst0 (skipn (S n) s) b
      | None => unit
      end }%type.
  Proof.
    intros H. revert n.
    induction H as [| Δ s na ρ sT t T Hs IHs Ht | Δ s na ρ sT t T Hs IHs Ht]; intros [| n] Hnth; cbn in *;
      try discriminate.
    - injection Hnth as <-. exists t. cbn. split; [split; [reflexivity | exact Ht] | exact tt].
    - exact (IHs n Hnth).
    - injection Hnth as <-. exists (qsubst0 s t). cbn. split; [split; [reflexivity | exact Ht] | reflexivity].
    - exact (IHs n Hnth).
  Qed.

  Lemma qsubslet_ass_tip {Σ Μ Γ σ na ρ sT t T} :
    qtyping Σ Μ Γ (qsubst_mode σ ρ sT) t T ->
    qsubslet Σ Μ Γ σ [t] [qvass na ρ sT T].
  Proof.
    intros Ht. constructor; [constructor |].
    unfold qsubst0. rewrite qsubst_empty. exact Ht.
  Qed.

  Lemma qsubslet_def_tip {Σ Μ Γ σ na ρ sT t T} :
    qtyping Σ Μ Γ (qsubst_mode σ ρ sT) t T ->
    qsubslet Σ Μ Γ σ [t] [qvdef na ρ sT t T].
  Proof.
    intros Ht.
    replace [t] with [qsubst0 [] t] by (unfold qsubst0; rewrite qsubst_empty; reflexivity).
    constructor; [constructor |].
    unfold qsubst0. rewrite !qsubst_empty. exact Ht.
  Qed.

  (** Helper: build PCUIC [wf_local] and [well_subst] for QTT substitution. *)
  Lemma qsubstitution_wf_local {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ Γ' Δ : qcontext} {σ : mult} {s : list qterm} :
    qsubslet Σ Μ Γ σ s Δ ->
    wf_local Σ (forget_ctx (Γ' ++ Δ ++ Γ)) ->
    wf_local Σ (forget_ctx (qsubst_ctx s 0 Γ' ++ Γ)).
  Proof.
    intros Hs Hwf.
    rewrite !forget_ctx_app, forget_qsubst_ctx.
    rewrite !forget_ctx_app in Hwf.
    change (subst_context (List.map forget s) 0 (forget_ctx Γ') ++ forget_ctx Γ)
      with (forget_ctx Γ ,,, subst_context (List.map forget s) 0 (forget_ctx Γ')).
    change (forget_ctx Γ' ++ forget_ctx Δ ++ forget_ctx Γ)
      with (forget_ctx Γ ,,, forget_ctx Δ ,,, forget_ctx Γ') in Hwf.
    exact (substitution_wf_local (qsubslet_forget Hs) Hwf).
  Qed.

  Lemma qsubstitution_well_subst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ Γ' Δ : qcontext} {σ : mult} {s : list qterm} :
    qsubslet Σ Μ Γ σ s Δ ->
    wf_local Σ (forget_ctx (Γ' ++ Δ ++ Γ)) ->
    well_subst Σ (forget_ctx (Γ' ++ Δ ++ Γ))
      (Upn #|Γ'| (subst_consn (List.map forget s) ids))
      (forget_ctx (qsubst_ctx s 0 Γ' ++ Γ)).
  Proof.
    intros Hs Hwf.
    pose proof (Hwf_dst := qsubstitution_wf_local Hs Hwf).
    rewrite !forget_ctx_app, forget_qsubst_ctx in Hwf_dst.
    rewrite !forget_ctx_app, forget_qsubst_ctx.
    rewrite !forget_ctx_app in Hwf.
    change (subst_context (List.map forget s) 0 (forget_ctx Γ') ++ forget_ctx Γ)
      with (forget_ctx Γ ,,, subst_context (List.map forget s) 0 (forget_ctx Γ')) in Hwf_dst |- *.
    change (forget_ctx Γ' ++ forget_ctx Δ ++ forget_ctx Γ)
      with (forget_ctx Γ ,,, forget_ctx Δ ,,, forget_ctx Γ') in *.
    rewrite <- (forget_ctx_length Γ').
    exact (subslet_well_subst (qsubslet_forget Hs) Hwf_dst).
  Qed.

  Lemma inst_telescope_closed σ (Ξ : context) :
    closed_ctx Ξ = true ->
    inst_telescope σ (List.rev Ξ) = List.rev Ξ.
  Proof.
    intros Hcl.
    rewrite <- inst_telescope_upn0, <- inst_context_telescope, inst_closedn_ctx; [reflexivity | exact Hcl].
  Qed.

  (** PCUIC wrappers transporting [ctx_inst], [conv_ctx_inst], [case_side_conditions],
      [case_branch_typing], [is_relevant], [is_irrelevant], and [guard_obligations]
      along a PCUIC [well_subst]. *)

  Lemma pcuic_ctx_inst_inst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst σ args Ξ} :
    wf_local Σ Γ_dst ->
    well_subst Σ Γ σ Γ_dst ->
    ctx_inst (typing Σ) Γ args Ξ ->
    ctx_inst (typing Σ) Γ_dst (List.map (inst σ) args) (inst_telescope σ Ξ).
  Proof.
    intros Hwf Hσ H.
    assert (H' : ctx_inst (fun Δ' t T => ((Σ ;;; Δ' |- t : T) × inst_typing_pred (Σ := Σ) Δ' t T)%type) Γ args Ξ).
    { clear -wfΣ gcc positivity_stable H.
      induction H;
        [apply PCUICTyping.ctx_inst_nil
        | apply PCUICTyping.ctx_inst_ass; [split; [exact t0 | intros Δ' σ' hΔ' hσ'; exact (type_inst hΔ' hσ' t0)] | exact IHctx_inst]
        | apply PCUICTyping.ctx_inst_def; exact IHctx_inst]. }
    exact (ctx_inst_conj_map Σ _ (Δ := Γ_dst) H'
             (fun t T _ ht => ht _ _ Hwf Hσ)
             eq_refl (inst_telescope_cons σ)
             (fun a Ξ0 => inst_subst_telescope σ [a] Ξ0)).
  Qed.

  Lemma pcuic_conv_ctx_inst_inst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst σ args args' Ξ} :
    wf_local Σ Γ_dst ->
    well_subst Σ Γ σ Γ_dst ->
    is_closed_context Γ ->
    conv_ctx_inst (fun Γ0 t1 t2 T => convSpec0 typing Σ Γ0 t1 t2 T) Γ args args' Ξ ->
    conv_ctx_inst (fun Γ0 t1 t2 T => convSpec0 typing Σ Γ0 t1 t2 T) Γ_dst
      (List.map (inst σ) args) (List.map (inst σ) args') (inst_telescope σ Ξ).
  Proof.
    intros Hwf Hσ Hcl H.
    assert (H' : conv_ctx_inst
      (fun Δ' t u A => (convSpec0 typing Σ Δ' t u A × inst_conv_pred (Σ := Σ) Δ' t u A)%type)
      Γ args args' Ξ).
    { clear -wfΣ gcc positivity_stable H.
      induction H;
        [apply conv_ctx_inst_nil
        | apply conv_ctx_inst_ass; [split; [exact c | intros Δ' σ' hΔ' hσ' hcl'; exact (convSpec0_inst hΔ' hσ' hcl' c)] | exact IHconv_ctx_inst]
        | apply conv_ctx_inst_def; exact IHconv_ctx_inst]. }
    exact (conv_ctx_inst_conj_map Σ _ (Δ := Γ_dst)
             (Q := fun Δ' => convSpec0 typing Σ Δ')
             H' (fun t u A _ hc => hc _ _ Hwf Hσ Hcl)
             eq_refl (inst_telescope_cons σ)
             (fun a Ξ0 => inst_subst_telescope σ [a] Ξ0)).
  Qed.

  Lemma pcuic_csc_inst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst σ ci p ps mdecl idecl indices} :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    wf_local Σ Γ_dst ->
    well_subst Σ Γ σ Γ_dst ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl indices
      (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ_dst ci
      (inst_predicate σ p) ps mdecl idecl (List.map (inst σ) indices)
      (case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p)).
  Proof.
    intros Hdecl Hwf Hσ [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof npars_eq ind_eq sort_eq].
    eapply (csc_inst (Σ := Σ) Hdecl); [| exact Hwf | exact Hσ].
    econstructor; try eassumption.
    - eapply All_local_env_impl; [exact wfpctx |].
      intros Δ' j hj. eapply lift_typing_impl; [exact hj |].
      intros t T ht. split; [exact ht | intros Δ0 σ0 hΔ0 hσ0; exact (type_inst hΔ0 hσ0 ht)].
    - clear -wfΣ gcc positivity_stable ind_inst.
      induction ind_inst;
        [apply PCUICTyping.ctx_inst_nil
        | apply PCUICTyping.ctx_inst_ass; [split; [exact t0 | intros Δ0 σ0 hΔ0 hσ0; exact (type_inst hΔ0 hσ0 t0)] | exact IHind_inst]
        | apply PCUICTyping.ctx_inst_def; exact IHind_inst].
  Qed.

  Lemma pcuic_cbt_inst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst σ ci p ps mdecl idecl brs} :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    wf_predicate mdecl idecl p ->
    wf_local Σ Γ_dst ->
    well_subst Σ Γ σ Γ_dst ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) brs ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ_dst ci
      (inst_predicate σ p) ps mdecl idecl
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
        (inst_predicate σ p))
      (List.map (inst_branch σ) brs).
  Proof.
    intros Hdecl Hwfp Hwf Hσ [Hwfbrs Hbrs].
    eapply (cbt_inst (Σ := Σ) Hdecl Hwfp); [| exact Hwf | exact Hσ].
    constructor; [exact Hwfbrs |].
    eapply All2i_impl; [exact Hbrs |].
    intros i cd br [Heq [Hwfb [Hbod Hty]]].
    split; [exact Heq |].
    split.
    - eapply All_local_env_impl; [exact Hwfb |].
      intros Δ' j hj. eapply lift_typing_impl; [exact hj |].
      intros t T ht. split; [exact ht | intros Δ0 σ0 hΔ0 hσ0; exact (type_inst hΔ0 hσ0 ht)].
    - split.
      + split; [exact Hbod | intros Δ0 σ0 hΔ0 hσ0; exact (type_inst hΔ0 hσ0 Hbod)].
      + split; [exact Hty | intros Δ0 σ0 hΔ0 hσ0; exact (type_inst hΔ0 hσ0 Hty)].
  Qed.

  Lemma pcuic_is_relevant_inst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst σ A} :
    wf_local Σ Γ_dst ->
    well_subst Σ Γ σ Γ_dst ->
    is_relevant typing Σ Γ A ->
    is_relevant typing Σ Γ_dst (inst σ A).
  Proof.
    intros Hwf Hσ [s [Ht Hr]]. exists s. split; [| exact Hr].
    exact (type_inst Hwf Hσ Ht).
  Qed.

  Lemma pcuic_is_irrelevant_inst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst σ A} :
    wf_local Σ Γ_dst ->
    well_subst Σ Γ σ Γ_dst ->
    is_irrelevant typing Σ Γ A ->
    is_irrelevant typing Σ Γ_dst (inst σ A).
  Proof.
    intros Hwf Hσ [s [Ht Hr]]. exists s. split; [| exact Hr].
    exact (type_inst Hwf Hσ Ht).
  Qed.

  Lemma pcuic_fix_obligations_inst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Γ_dst σ mfix} :
    wf_local Σ Γ_dst ->
    well_subst Σ Γ σ Γ_dst ->
    fix_guard Σ Γ mfix ->
    All (fun ob => on_obligation (typing Σ) Γ ob) (guard_obligations Σ mfix) ->
    All (fun ob => on_obligation (typing Σ) Γ_dst ob) (guard_obligations Σ (inst_mfix mfix σ)).
  Proof.
    intros Hwf Hσ Hguard Hobs.
    eapply (fix_obligations_All_inst (goc := PCUICGuardSpecification.guard_obligations_correct)
              (pc := positivity_criterion) Σ wfΣ Γ mfix σ Hguard Hobs);
      [| intros ob Hob; exact Hob].
    intros ob [H1 H2].
    unfold on_obligation in *.
    rewrite ob_lambda_inst, ob_pi_inst, ob_pi_sort_inst.
    split; [exact (type_inst Hwf Hσ H1) | exact (type_inst Hwf Hσ H2)].
  Qed.

  Local Ltac qsubst_ext H :=
    cbn [qsubst qsubst_ctx qsubst_decl length qvass qvdef qd_name qd_mult qd_sort qd_body qd_type option_map app] in H;
    rewrite ?Nat.add_0_r in H; exact H.

  (** ** Simultaneous Substitution for [qconv] and [qtyping] *)

  Theorem qsubst_qconv_gen {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (IHty : forall Γ_src τ t T, qtyping Σ Μ Γ_src τ t T ->
      forall Γ Γ' Δ σ s, Γ_src = Γ' ++ Δ ++ Γ ->
        qsubslet Σ Μ Γ σ s Δ ->
        mult_le τ σ = true ->
        qtyping Σ Μ (qsubst_ctx s 0 Γ' ++ Γ) τ (qsubst s #|Γ'| t) (qsubst s #|Γ'| T)) :
    forall Γ_src t u T,
      qconv Σ Μ Γ_src t u T ->
      forall Γ Γ' Δ σ s, Γ_src = Γ' ++ Δ ++ Γ ->
        qsubslet Σ Μ Γ σ s Δ ->
        qconv Σ Μ (qsubst_ctx s 0 Γ' ++ Γ)
          (qsubst s #|Γ'| t) (qsubst s #|Γ'| u) (qsubst s #|Γ'| T).
  Proof.
    fix IHc 5.
    intros Γ_src t u T H Γ Γ' Δ σ s Heq Hs.
    pose proof (Hwf_src := convSpec0_wf_local (forget_qconv H)).
    subst Γ_src.
    pose proof (Hwf_dst := qsubstitution_wf_local Hs Hwf_src).
    pose proof (Hwsub := qsubstitution_well_subst Hs Hwf_src).
    pose proof (Hcl_src := wf_local_closed_context Hwf_src).
    pose proof (Hcl_dst := wf_local_closed_context Hwf_dst).
    set (σ_sub := Upn #|Γ'| (subst_consn (List.map forget s) ids)) in *.
    destruct H as [
      t u v A Hcl H1 H2
    | t u A H1
    | t A Ht
    | t u A B s0 Htu HB HAB
    | s0 s' Hwf Hs0 Hs' Heq
    | c decl u u' qT Hwf Hdecl Hu Hu' Hcmp Hqt Hft
    | i u u' args args' mdecl idecl Hwf Hdecl Hu Hu' Hcmp Hargs
    | i k u u' args args' mdecl idecl cdecl qret Hwf Hdecl Hu Hu' Hcmp Hargs Hret
    | na na' ρ a a' b b' s1 s1' s2 s2' Hna Hs1 Hwfs1 Hs2 Hwfs2 Ha Hrel Hca Hcb
    | na na' ρ ty ty' codom codom' s0 s' s2 s2' t t' Hna Hs0 Hwfs Hs2 Hwfs2 Hty Hrel Hcty Hcc Hct
    | na na' ρ t t' ty ty' codom codom' s0 s' s2 u u' Hna Hs0 Hwfs Ht Hty Hrel Hct Hcty Hcc Hcu
    | na na' ρ t t' u u' A A' B B' sA sA' sB sB' Hna HsA HwfsA HsB HwfsB HA Hrel HcA HcB Hct Hcu
    | p c c' u u' mdecl idecl cdecl pdecl args args' fm s0 s' qsc_ty qfty
        Hdecl Hs0 Hwfs Hcmp Hu Hu' Hlen Hsty Hpars Hcc Hsc_eq Heqs Hfty
    | na ρ A t a B sA sB na' A' B' sA' sB' HA Hrel HB Ht Ha Hlam
    | na ρ A t a B sA sB Ha HA Hrel Ht HB
    | i body decl Hwf Hnth Hbody
    | c decl body qbody qT u Hdecl Hcst Hft Hbd Hqbd Hfb
    | ci mdecl idecl cdecl c u args p ps brs br indices qsc_ty qret predctx ptm
        Hdecl Hcmp Hrel Hc Hsc_eq Hirr Hctor Hargs Hnode Hpret Hside Hbrs Hcty Hbr Hnl Hlen Hret
    | p u pars fm s0 mdecl idecl cdecl pdecl args u' arg T Hp Harg Hnth Hdecl Hargs Hnode
    | mfix idx args narg fn arg Targ T Hfix Hunf Hctor Hnth Harg Hrel
    | t u A Ht Hu Hirr
    | na ρ t u A B sA sB HA Hrel HB Ht Hu Heta
    | t u A s0 s' Htu HA Hs' Hleq
    | t u A s0 s' Htu HA Hs' Hleq
    | A A' s0 s' t t' Hs0 Hs' Ht Ht' Hst Hs't' Hleq1 Hleq2 HAA'
    | A s0 s' HA Hs' Heq
    | A s0 s' s'' HA Hs' Hs'' Hleq1 Hleq2
    ]; cbn [qsubst].
    - (* qconv_Trans *)
      eapply qconv_Trans; [exact Hcl_dst | exact (IHc _ _ _ _ H1 _ _ _ _ _ eq_refl Hs) | exact (IHc _ _ _ _ H2 _ _ _ _ _ eq_refl Hs)].
    - (* qconv_Sym *)
      apply qconv_Sym. exact (IHc _ _ _ _ H1 _ _ _ _ _ eq_refl Hs).
    - (* qconv_Refl *)
      apply qconv_Refl. exact (IHty _ _ _ _ Ht _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
    - (* qconv_Conv *)
      eapply qconv_Conv;
        [exact (IHc _ _ _ _ Htu _ _ _ _ _ eq_refl Hs)
        | exact (IHty _ _ _ _ HB _ _ _ _ _ eq_refl Hs (mult_le_zero_l _))
        | exact (IHc _ _ _ _ HAB _ _ _ _ _ eq_refl Hs)].
    - (* qconv_Sort *)
      apply qconv_Sort; [exact Hwf_dst | exact Hs0 | exact Hs' | exact Heq].
    - (* qconv_Const *)
      rewrite (qsubst_closed (qsubst_instance u qT) s #|Γ'|);
        [| eapply closed_upwards; [eapply (qconst_type_closed (wfΣ := wfΣ) Hdecl Hft) | lia]].
      eapply qconv_Const; try eassumption.
    - (* qconv_Ind *)
      eapply qconv_Ind; try eassumption.
      assert (Htel : inst_telescope σ_sub (List.rev (ind_telescope mdecl idecl u)) = List.rev (ind_telescope mdecl idecl u)).
      { apply inst_telescope_closed.
        unfold ind_telescope. rewrite closedn_subst_instance_context.
        exact (declared_inductive_closed_pars_indices Hdecl). }
      rewrite <- Htel.
      eapply (qconv_ctx_inst_map (h_q := qsubst s #|Γ'|) (h := inst σ_sub)
                (H := inst_telescope σ_sub) (H1 := inst_telescope (Upn 1 σ_sub)));
        [exact Hargs | | | reflexivity | apply inst_telescope_cons | intro a; apply inst_subst_telescope].
      + intros x y T0 [qT' [Hxy Hfq]].
        exists (qsubst s #|Γ'| qT'). split.
        * exact (IHc _ _ _ _ Hxy _ _ _ _ _ eq_refl Hs).
        * rewrite forget_qsubst, subst_inst, Hfq. reflexivity.
      + intros x. rewrite forget_qsubst, subst_inst. reflexivity.
    - (* qconv_Construct *)
      assert (Hlen_args : #|List.map forget args| = context_assumptions (cstr_telescope i mdecl cdecl u)).
      { rewrite length_map, (qconv_ctx_inst_length Hargs), context_assumptions_rev. reflexivity. }
      eapply qconv_Construct; try eassumption.
      + assert (Htel : inst_telescope σ_sub (List.rev (cstr_telescope i mdecl cdecl u)) = List.rev (cstr_telescope i mdecl cdecl u))
          by (apply inst_telescope_closed; exact (cstr_telescope_closed Hdecl)).
        rewrite <- Htel.
        eapply (qconv_ctx_inst_map (h_q := qsubst s #|Γ'|) (h := inst σ_sub)
                  (H := inst_telescope σ_sub) (H1 := inst_telescope (Upn 1 σ_sub)));
          [exact Hargs | | | reflexivity | apply inst_telescope_cons | intro a; apply inst_subst_telescope].
        * intros x y T0 [qT' [Hxy Hfq]].
          exists (qsubst s #|Γ'| qT'). split.
          -- exact (IHc _ _ _ _ Hxy _ _ _ _ _ eq_refl Hs).
          -- rewrite forget_qsubst, subst_inst, Hfq. reflexivity.
        * intros x. rewrite forget_qsubst, subst_inst. reflexivity.
      + rewrite forget_qsubst, subst_inst, Hret. fold σ_sub.
        rewrite (inst_cstr_node_type (wfΣ := wfΣ) σ_sub Hdecl Hlen_args).
        f_equal. rewrite !map_map. apply map_ext. intro x. rewrite forget_qsubst, subst_inst. reflexivity.
    - (* qconv_Prod *)
      eapply qconv_Prod; try eassumption.
      + exact (IHty _ _ _ _ Ha _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (IHc _ _ _ _ Hca _ _ _ _ _ eq_refl Hs).
      + pose proof (IHc _ _ _ _ Hcb Γ (qvass na ρ s1 a :: Γ') Δ σ s eq_refl Hs) as H'. qsubst_ext H'.
    - (* qconv_Lambda *)
      eapply qconv_Lambda; try eassumption.
      + exact (IHty _ _ _ _ Hty _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (IHc _ _ _ _ Hcty _ _ _ _ _ eq_refl Hs).
      + pose proof (IHc _ _ _ _ Hcc Γ (qvass na ρ s0 ty :: Γ') Δ σ s eq_refl Hs) as H'. qsubst_ext H'.
      + pose proof (IHc _ _ _ _ Hct Γ (qvass na ρ s0 ty :: Γ') Δ σ s eq_refl Hs) as H'. qsubst_ext H'.
    - (* qconv_LetIn *)
      rewrite qsubst_qsubst1.
      eapply qconv_LetIn; try eassumption.
      + exact (IHty _ _ _ _ Ht _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (IHty _ _ _ _ Hty _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (IHc _ _ _ _ Hct _ _ _ _ _ eq_refl Hs).
      + exact (IHc _ _ _ _ Hcty _ _ _ _ _ eq_refl Hs).
      + pose proof (IHc _ _ _ _ Hcc Γ (qvdef na ρ s0 t ty :: Γ') Δ σ s eq_refl Hs) as H'. qsubst_ext H'.
      + pose proof (IHc _ _ _ _ Hcu Γ (qvdef na ρ s0 t ty :: Γ') Δ σ s eq_refl Hs) as H'. qsubst_ext H'.
    - (* qconv_App *)
      rewrite qsubst_qsubst1.
      eapply qconv_App; try eassumption.
      + exact (IHty _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (IHc _ _ _ _ HcA _ _ _ _ _ eq_refl Hs).
      + pose proof (IHc _ _ _ _ HcB Γ (qvass na ρ sA A :: Γ') Δ σ s eq_refl Hs) as H'. qsubst_ext H'.
      + exact (IHc _ _ _ _ Hct _ _ _ _ _ eq_refl Hs).
      + exact (IHc _ _ _ _ Hcu _ _ _ _ _ eq_refl Hs).
    - (* qconv_Proj *)
      assert (He0 : inst σ_sub (subst0 (forget c :: List.rev args) pdecl.(proj_type)@[u])
                  = subst0 (forget (qsubst s #|Γ'| c) :: List.rev (List.map (subst (List.map forget s) #|Γ'|) args))
                      pdecl.(proj_type)@[u]).
      { rewrite inst_subst0, forget_qsubst. cbn [List.map]. rewrite map_rev. f_equal.
        - f_equal; [symmetry; apply subst_inst | f_equal; apply map_ext; intro x; symmetry; apply subst_inst].
        - rewrite inst_closed; [reflexivity |].
          rewrite closedn_subst_instance.
          eapply declared_projection_closed_type in Hdecl.
          cbn. rewrite List.length_rev, Hlen. exact Hdecl. }
      eapply qconv_Proj; try eassumption.
      + rewrite length_map. exact Hlen.
      + rewrite <- He0. exact (type_inst Hwf_dst Hwsub Hsty).
      + assert (Htel : inst_telescope σ_sub (List.rev (subst_instance u (ind_params mdecl : context))) =
                       List.rev (subst_instance u (ind_params mdecl : context))).
        { apply inst_telescope_closed.
          rewrite closedn_subst_instance_context.
          exact (declared_inductive_closed_params (proj1 (proj1 Hdecl))). }
        replace (List.map (subst (List.map forget s) #|Γ'|) args) with (List.map (inst σ_sub) args)
          by (apply map_ext; intro x; symmetry; apply subst_inst).
        replace (List.map (subst (List.map forget s) #|Γ'|) args') with (List.map (inst σ_sub) args')
          by (apply map_ext; intro x; symmetry; apply subst_inst).
        rewrite <- Htel.
        exact (pcuic_conv_ctx_inst_inst Hwf_dst Hwsub Hcl_src Hpars).
      + exact (IHc _ _ _ _ Hcc _ _ _ _ _ eq_refl Hs).
      + rewrite forget_qsubst, Hsc_eq. reflexivity.
      + rewrite forget_qsubst, subst_inst, Hfty. fold σ_sub. exact He0.
    - (* qconv_Beta *)
      rewrite !qsubst_qsubst1.
      eapply qconv_Beta; try eassumption.
      + exact (IHty _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + pose proof (IHty _ _ _ _ HB Γ (qvass na ρ sA A :: Γ') Δ σ s eq_refl Hs (mult_le_zero_l _)) as H'. qsubst_ext H'.
      + pose proof (IHty _ _ _ _ Ht Γ (qvass na ρ sA A :: Γ') Δ σ s eq_refl Hs (mult_le_zero_l _)) as H'. qsubst_ext H'.
      + exact (IHty _ _ _ _ Ha _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (IHty _ _ _ _ Hlam _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
    - (* qconv_Zeta *)
      rewrite !qsubst_qsubst1.
      eapply qconv_Zeta; try eassumption.
      + exact (IHty _ _ _ _ Ha _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (IHty _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + pose proof (IHty _ _ _ _ Ht Γ (qvdef na ρ sA a A :: Γ') Δ σ s eq_refl Hs (mult_le_zero_l _)) as H'. qsubst_ext H'.
      + pose proof (IHty _ _ _ _ HB Γ (qvdef na ρ sA a A :: Γ') Δ σ s eq_refl Hs (mult_le_zero_l _)) as H'. qsubst_ext H'.
    - (* qconv_Rel *)
      destruct (Nat.leb #|Γ'| i) eqn:Hleb.
      + apply Nat.leb_le in Hleb.
        rewrite nth_error_app2 in Hnth; [| lia].
        destruct (nth_error s (i - #|Γ'|)) as [u|] eqn:Hnths.
        * (* variable inside Δ *)
          assert (Hjlt : i - #|Γ'| < #|Δ|).
          { rewrite <- (qsubslet_length Hs). exact (nth_error_Some_length Hnths). }
          rewrite nth_error_app1 in Hnth; [| exact Hjlt].
          destruct (qsubslet_nth_error Hs Hnth) as [u' [[Hnths' Hu'] Hbd_eq]].
          rewrite Hnths in Hnths'. injection Hnths' as <-.
          rewrite Hbody in Hbd_eq.
          replace (S i) with (#|Γ'| + S (i - #|Γ'|)) by lia.
          rewrite !qsubst_qlift0_skipn; [| rewrite (qsubslet_length Hs); exact Hjlt | rewrite (qsubslet_length Hs); exact Hjlt].
          rewrite <- Hbd_eq.
          apply qconv_Refl.
          replace (qlift0 #|Γ'| u) with (qlift0 #|qsubst_ctx s 0 Γ'| u) by (rewrite qsubst_ctx_length; reflexivity).
          replace (qlift0 #|Γ'| (qsubst0 (skipn (S (i - #|Γ'|)) s) decl.(qd_type)))
            with (qlift0 #|qsubst_ctx s 0 Γ'| (qsubst0 (skipn (S (i - #|Γ'|)) s) decl.(qd_type)))
            by (rewrite qsubst_ctx_length; reflexivity).
          apply (qlift0_typing (wfΣ := wfΣ) (Δ := qsubst_ctx s 0 Γ') Hwf_dst).
          eapply qtyping_mode_mono; [apply mult_le_zero_l | exact Hu'].
        * (* variable inside Γ *)
          apply nth_error_None in Hnths.
          pose proof (Hlen := qsubslet_length Hs).
          rewrite nth_error_app2 in Hnth; [| lia].
          assert (Hnth' : nth_error (qsubst_ctx s 0 Γ' ++ Γ) (i - #|s|) = Some decl).
          { rewrite nth_error_app2; [| rewrite qsubst_ctx_length; lia].
            rewrite qsubst_ctx_length.
            replace (i - #|s| - #|Γ'|) with (i - #|Γ'| - #|Δ|) by lia. exact Hnth. }
          replace (S i) with (#|s| + S (i - #|s|)) by lia.
          rewrite !qsimpl_subst; [| lia | lia].
          exact (qconv_Rel qtyping Σ Μ _ (i - #|s|) body decl Hwf_dst Hnth' Hbody).
      + apply Nat.leb_gt in Hleb.
        (* variable inside Γ' *)
        rewrite nth_error_app1 in Hnth; [| lia].
        assert (Hnth' : nth_error (qsubst_ctx s 0 Γ' ++ Γ) i =
                        Some (qsubst_decl s (#|Γ'| - S i) decl)).
        { rewrite nth_error_app1; [| rewrite qsubst_ctx_length; lia].
          rewrite nth_error_qsubst_ctx, Hnth. cbn. f_equal. f_equal. lia. }
        assert (Hbd' : (qsubst_decl s (#|Γ'| - S i) decl).(qd_body) = Some (qsubst s (#|Γ'| - S i) body)).
        { unfold qsubst_decl; cbn. rewrite Hbody. reflexivity. }
        pose proof (qconv_Rel qtyping Σ Μ _ i _ _ Hwf_dst Hnth' Hbd') as Hrel_res.
        cbn [qd_type qsubst_decl] in Hrel_res.
        unfold qlift0 in *.
        rewrite !(qcommut_lift_subst_rec _ s (S i) (#|Γ'| - S i) 0) in Hrel_res; try lia.
        replace (#|Γ'| - S i + S i) with #|Γ'| in Hrel_res by lia.
        exact Hrel_res.
    - (* qconv_Delta *)
      rewrite (qsubst_closed (qsubst_instance u qT) s #|Γ'|);
        [| eapply closed_upwards; [eapply (qconst_type_closed (wfΣ := wfΣ) Hdecl Hft) | lia]].
      rewrite (qsubst_closed (qsubst_instance u qbody) s #|Γ'|);
        [| eapply closed_upwards; [eapply (qconst_body_closed (wfΣ := wfΣ) Hdecl Hbd Hfb) | lia]].
      eapply qconv_Delta; try eassumption.
      pose proof (IHty _ _ _ _ Hcst _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)) as Hcst'.
      cbn [qsubst] in Hcst'.
      rewrite (qsubst_closed (qsubst_instance u qT) s #|Γ'|) in Hcst';
        [exact Hcst' | eapply closed_upwards; [eapply (qconst_type_closed (wfΣ := wfΣ) Hdecl Hft) | lia]].
    - (* qconv_Iota *)
      assert (Hwfp : wf_predicate mdecl idecl p) by (destruct Hside; assumption).
      assert (Hlen_args : #|List.map forget args| = context_assumptions (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))).
      { rewrite (ctx_inst_length Hargs), context_assumptions_rev. reflexivity. }
      rewrite (qsubst_qiota_red s #|Γ'| ci.(ci_npar) args br Hnl Hlen).
      rewrite map_predicate_k_subst_Upn. fold σ_sub.
      assert (Hctor_decl : declared_constructor Σ (ci.(ci_ind), c) mdecl idecl cdecl) by (split; assumption).
      eapply (qconv_Iota _ _ _ _ ci mdecl idecl cdecl c u (List.map (qsubst s #|Γ'|) args)
                (inst_predicate σ_sub p) ps
                (List.map (qlift_branch (qsubst s) #|Γ'|) brs)
                (qlift_branch (qsubst s) #|Γ'| br)
                (List.map (inst σ_sub) indices)
                (qsubst s #|Γ'| qsc_ty)
                (qsubst s #|Γ'| qret)); try eassumption.
      + exact (IHty _ _ _ _ Hc _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + rewrite forget_qsubst, subst_inst, Hsc_eq. fold σ_sub. cbn. rewrite map_app. reflexivity.
      + pose proof (pcuic_is_relevant_inst Hwf_dst Hwsub Hirr) as Hirr'.
        cbn in Hirr'. rewrite map_app in Hirr'. exact Hirr'.
      + assert (Htel : inst_telescope σ_sub (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) =
                       List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst)))
          by (apply inst_telescope_closed; exact (cstr_telescope_closed Hctor_decl)).
        replace (List.map forget (List.map (qsubst s #|Γ'|) args))
          with (List.map (inst σ_sub) (List.map forget args))
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qsubst, subst_inst; reflexivity).
        change (puinst (inst_predicate σ_sub p)) with (puinst p).
        rewrite <- Htel. exact (pcuic_ctx_inst_inst Hwf_dst Hwsub Hargs).
      + replace (List.map forget (List.map (qsubst s #|Γ'|) args))
          with (List.map (inst σ_sub) (List.map forget args))
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qsubst, subst_inst; reflexivity).
        change (puinst (inst_predicate σ_sub p)) with (puinst p).
        rewrite <- (inst_cstr_node_type (wfΣ := wfΣ) σ_sub Hctor_decl Hlen_args), Hnode.
        cbn. rewrite map_app. reflexivity.
      + (* preturn *)
        assert (Hpctx : inst_context σ_sub predctx =
                        case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ_sub p))
          by exact (inst_case_predicate_context (Σ := Σ) (wfΣ := wfΣ) Hdecl Hwfp).
        rewrite <- Hpctx.
        assert (Hwf_pctx : wf_local Σ (forget_ctx (Γ' ++ Δ ++ Γ) ,,, predctx))
          by exact (typing_wf_local Hpret).
        assert (Hwf_p_dst : wf_local Σ (forget_ctx (qsubst_ctx s 0 Γ' ++ Γ) ,,, inst_context σ_sub predctx)).
        { eapply (wfl_inst (Σ := Σ)); [| exact Hwf_dst | exact Hwsub].
          eapply All_local_env_impl; [exact Hwf_pctx |].
          intros Δ0 j hj. eapply lift_typing_impl; [exact hj |].
          intros t0 T0 ht0. split; [exact ht0 | intros Δ1 σ1 hΔ1 hσ1; exact (type_inst hΔ1 hσ1 ht0)]. }
        assert (Hwsub_p : well_subst Σ (forget_ctx (Γ' ++ Δ ++ Γ) ,,, predctx)
                            (up #|predctx| σ_sub)
                            (forget_ctx (qsubst_ctx s 0 Γ' ++ Γ) ,,, inst_context σ_sub predctx)).
        { exact (well_subst_app_up (wfΣ := wfΣ) Hwf_p_dst Hwsub). }
        pose proof (type_inst Hwf_p_dst Hwsub_p Hpret) as Hpret'.
        cbn in Hpret'.
        replace #|predctx| with #|p.(pcontext)| in Hpret'
          by (unfold predctx; symmetry; apply (case_predicate_context_length (ci := ci) Hwfp)).
        exact Hpret'.
      + exact (pcuic_csc_inst Hdecl Hwf_dst Hwsub Hside).
      + replace (List.map (forget_branch forget) (List.map (qlift_branch (qsubst s) #|Γ'|) brs))
          with (List.map (inst_branch σ_sub) (List.map (forget_branch forget) brs)).
        * exact (pcuic_cbt_inst Hdecl Hwfp Hwf_dst Hwsub Hbrs).
        * rewrite !map_map. apply map_ext. intro x. symmetry. apply forget_qsubst_branch_Upn.
      + pose proof (type_inst Hwf_dst Hwsub Hcty) as Hcty'.
        cbn in Hcty'.
        rewrite (inst_case_type (Σ := Σ) (wfΣ := wfΣ) σ_sub Hdecl Hwfp) in Hcty'.
        cbn in Hcty'.
        replace (List.map (inst σ_sub) (List.map forget args))
          with (List.map forget (List.map (qsubst s #|Γ'|) args)) in Hcty'
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qsubst, subst_inst; reflexivity).
        exact Hcty'.
      + rewrite nth_error_map, Hbr. reflexivity.
      + rewrite length_map. exact Hlen.
      + rewrite forget_qsubst, subst_inst, Hret. fold σ_sub.
        rewrite (inst_case_type (Σ := Σ) (wfΣ := wfΣ) σ_sub Hdecl Hwfp).
        cbn. replace (List.map (inst σ_sub) (List.map forget args))
          with (List.map forget (List.map (qsubst s #|Γ'|) args))
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qsubst, subst_inst; reflexivity).
        reflexivity.
    - (* qconv_Proj_red *)
      assert (Hctor_decl : declared_constructor Σ (p.(proj_ind), 0) mdecl idecl cdecl) by exact (proj1 Hdecl).
      assert (Hlen_args : #|List.map forget args| = context_assumptions (cstr_telescope p.(proj_ind) mdecl cdecl u)).
      { rewrite (ctx_inst_length Hargs), context_assumptions_rev. reflexivity. }
      eapply qconv_Proj_red; try eassumption.
      + exact (IHty _ _ _ _ Hp _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (IHty _ _ _ _ Harg _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + rewrite nth_error_map, Hnth. reflexivity.
      + assert (Htel : inst_telescope σ_sub (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) =
                       List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u))
          by (apply inst_telescope_closed; exact (cstr_telescope_closed Hctor_decl)).
        replace (List.map forget (List.map (qsubst s #|Γ'|) args))
          with (List.map (inst σ_sub) (List.map forget args))
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qsubst, subst_inst; reflexivity).
        rewrite <- Htel. exact (pcuic_ctx_inst_inst Hwf_dst Hwsub Hargs).
      + replace (List.map forget (List.map (qsubst s #|Γ'|) args))
          with (List.map (inst σ_sub) (List.map forget args))
          by (rewrite !map_map; apply map_ext; intro x; rewrite forget_qsubst, subst_inst; reflexivity).
        rewrite <- (inst_cstr_node_type (wfΣ := wfΣ) σ_sub Hctor_decl Hlen_args), Hnode.
        cbn. f_equal. apply map_ext. intro x. symmetry; apply subst_inst.
    - (* qconv_Fix_red *)
      rewrite !qsubst_qmkApps. cbn [qsubst].
      eapply qconv_Fix_red.
      + pose proof (IHty _ _ _ _ Hfix _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)) as Hfix'.
        rewrite qsubst_qmkApps in Hfix'. exact Hfix'.
      + exact (qsubst_qunfold_fix s #|Γ'| mfix idx narg fn Hunf).
      + rewrite map_map. unfold qsubst_app_annot; cbn.
        rewrite <- map_map. exact (qsubst_is_qconstructor s #|Γ'| narg _ Hctor).
      + rewrite nth_error_map, Hnth. reflexivity.
      + exact (IHty _ _ _ _ Harg _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + rewrite forget_qsubst, subst_inst. exact (pcuic_is_relevant_inst Hwf_dst Hwsub Hrel).
    - (* qconv_PI *)
      eapply qconv_PI.
      + exact (IHty _ _ _ _ Ht _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (IHty _ _ _ _ Hu _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + rewrite forget_qsubst, subst_inst. exact (pcuic_is_irrelevant_inst Hwf_dst Hwsub Hirr).
    - (* qconv_Eta_fun *)
      eapply qconv_Eta_fun; try eassumption.
      + exact (IHty _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + pose proof (IHty _ _ _ _ HB Γ (qvass na ρ sA A :: Γ') Δ σ s eq_refl Hs (mult_le_zero_l _)) as H'. qsubst_ext H'.
      + exact (IHty _ _ _ _ Ht _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (IHty _ _ _ _ Hu _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + pose proof (IHc _ _ _ _ Heta Γ (qvass na ρ sA A :: Γ') Δ σ s eq_refl Hs) as Heta'.
        cbn [qsubst qsubst_ctx qsubst_decl length qvass qd_name qd_mult qd_sort qd_body qd_type option_map app] in Heta'.
        rewrite ?Nat.add_0_r in Heta'.
        unfold qlift0 in Heta' |- *.
        rewrite (qcommut_lift_subst_rec A s 1 #|Γ'| 0); [| lia].
        rewrite (qcommut_lift_subst_rec t s 1 #|Γ'| 0); [| lia].
        rewrite (qcommut_lift_subst_rec u s 1 #|Γ'| 0); [| lia].
        rewrite (qcommut_lift_subst_rec B s 1 (S #|Γ'|) 1); [| lia].
        replace (#|Γ'| + 1) with (S #|Γ'|) by lia.
        replace (S #|Γ'| + 1) with (S (S #|Γ'|)) by lia.
        exact Heta'.
    - (* qconv_Raise *)
      eapply qconv_Raise; [exact (IHc _ _ _ _ Htu _ _ _ _ _ eq_refl Hs) | exact (IHty _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)) | exact Hs' | exact Hleq].
    - (* qconv_Lower *)
      eapply qconv_Lower; [exact (IHc _ _ _ _ Htu _ _ _ _ _ eq_refl Hs) | exact (IHty _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)) | exact Hs' | exact Hleq].
    - (* qconv_Up *)
      eapply qconv_Up; try eassumption. exact (IHc _ _ _ _ HAA' _ _ _ _ _ eq_refl Hs).
    - (* qconv_Up_refl *)
      eapply qconv_Up_refl; [exact (IHty _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)) | exact Hs' | exact Heq].
    - (* qconv_Up_up *)
      eapply qconv_Up_up; [exact (IHty _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)) | exact Hs' | exact Hs'' | exact Hleq1 | exact Hleq2].
  Defined.

  Theorem qsubst_typing_gen {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ Γ' Δ : qcontext} {σ τ : mult} {s : list qterm} {t T : qterm} :
    qsubslet Σ Μ Γ σ s Δ ->
    mult_le τ σ = true ->
    qtyping Σ Μ (Γ' ++ Δ ++ Γ) τ t T ->
    qtyping Σ Μ (qsubst_ctx s 0 Γ' ++ Γ) τ (qsubst s #|Γ'| t) (qsubst s #|Γ'| T).
  Proof.
    intros Hs Hτσ H.
    remember (Γ' ++ Δ ++ Γ) as Γ_src eqn:Heq.
    revert Γ Γ' Δ σ s Heq Hs Hτσ. revert Γ_src τ t T H.
    fix IH 5.
    intros Γ_src τ0 t0 T0 H Γ Γ' Δ σ s Heq Hs Hτσ.
    pose proof (Hwf_src := typing_wf_local (forget_typing H)).
    revert Γ Γ' Δ σ s Heq Hs Hτσ Hwf_src.
    destruct H as [
      Γ0 τ n decl Hwf Hnth Hml
    | Γ0 τ s0 Hwf Hs0
    | Γ0 τ na ρ A B s1 s2 HA Hrel HB
    | Γ0 τ na ρ A t B s1 s2 HA Hrel HB Ht
    | Γ0 τ na ρ b B t A s0 sA HB Hrel Hb HA Ht
    | Γ0 τ t na ρ A B sA sB u HA Hrel HB Ht Hu
    | Γ0 τ cst u decl qT Hwf Hdecl Hinst Hqt Hft Hml
    | Γ0 τ ind u args mdecl idecl Hwf Hdecl Hinst Hargs
    | Γ0 τ ind i u args mdecl idecl cdecl qret Hwf Hdecl Hinst ind_sort_u Hargs Hret
    | Γ0 τ ci p c brs indices ps mdecl idecl qsc_ty qret predctx ptm ind_sort_u
        Hdecl Hpret Hc Hsc_eq Hside Hwfbrs Hbrs Hcty Hret
    | Γ0 τ p c u mdecl idecl cdecl pdecl args fm s0 qsc_ty qfty
        Hdecl Hinst Hfm Hml Hc Hsc_eq Hlen Hpars Hsty Heqs Hfty
    | Γ0 τ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
    | Γ0 τ t A B s0 Ht HB Hconv
    | Γ0 τ A s0 s' HA Hs' Hleq
    | Γ0 τ t A s0 s' Ht HA Hs' Hleq
    | Γ0 τ t A s0 s' Ht HA Hs' Hleq
    ]; intros Γ Γ' Δ σ s Heq Hs Hτσ Hwf_src; subst Γ0;
    pose proof (Hwf_dst := qsubstitution_wf_local Hs Hwf_src);
    pose proof (Hwsub := qsubstitution_well_subst Hs Hwf_src);
    set (σ_sub := Upn #|Γ'| (subst_consn (List.map forget s) ids)) in *;
    cbn [qsubst].
    - (* qtype_Rel *)
      destruct (Nat.leb #|Γ'| n) eqn:Hleb.
      + apply Nat.leb_le in Hleb.
        rewrite nth_error_app2 in Hnth; [| lia].
        destruct (nth_error s (n - #|Γ'|)) as [u|] eqn:Hnths.
        * (* variable inside Δ *)
          assert (Hjlt : n - #|Γ'| < #|Δ|).
          { rewrite <- (qsubslet_length Hs). exact (nth_error_Some_length Hnths). }
          rewrite nth_error_app1 in Hnth; [| exact Hjlt].
          destruct (qsubslet_nth_error Hs Hnth) as [u' [[Hnths' Hu'] _]].
          rewrite Hnths in Hnths'. injection Hnths' as <-.
          replace (S n) with (#|Γ'| + S (n - #|Γ'|)) by lia.
          rewrite qsubst_qlift0_skipn; [| rewrite (qsubslet_length Hs); exact Hjlt].
          replace (qlift0 #|Γ'| u) with (qlift0 #|qsubst_ctx s 0 Γ'| u) by (rewrite qsubst_ctx_length; reflexivity).
          replace (qlift0 #|Γ'| (qsubst0 (skipn (S (n - #|Γ'|)) s) decl.(qd_type)))
            with (qlift0 #|qsubst_ctx s 0 Γ'| (qsubst0 (skipn (S (n - #|Γ'|)) s) decl.(qd_type)))
            by (rewrite qsubst_ctx_length; reflexivity).
          apply (qlift0_typing (wfΣ := wfΣ) (Δ := qsubst_ctx s 0 Γ') Hwf_dst).
          eapply qtyping_mode_mono; [| exact Hu'].
          exact (qsubst_mode_rel σ τ decl.(qd_mult) decl.(qd_sort) Hτσ Hml).
        * (* variable inside Γ *)
          apply nth_error_None in Hnths.
          pose proof (Hlen := qsubslet_length Hs).
          rewrite nth_error_app2 in Hnth; [| lia].
          assert (Hnth' : nth_error (qsubst_ctx s 0 Γ' ++ Γ) (n - #|s|) = Some decl).
          { rewrite nth_error_app2; [| rewrite qsubst_ctx_length; lia].
            rewrite qsubst_ctx_length.
            replace (n - #|s| - #|Γ'|) with (n - #|Γ'| - #|Δ|) by lia. exact Hnth. }
          replace (S n) with (#|s| + S (n - #|s|)) by lia.
          rewrite qsimpl_subst; [| lia].
          exact (qtype_Rel Σ Μ _ τ (n - #|s|) decl Hwf_dst Hnth' Hml).
      + apply Nat.leb_gt in Hleb.
        (* variable inside Γ' *)
        rewrite nth_error_app1 in Hnth; [| lia].
        assert (Hnth' : nth_error (qsubst_ctx s 0 Γ' ++ Γ) n =
                        Some (qsubst_decl s (#|Γ'| - S n) decl)).
        { rewrite nth_error_app1; [| rewrite qsubst_ctx_length; lia].
          rewrite nth_error_qsubst_ctx, Hnth. cbn. f_equal. f_equal. lia. }
        pose proof (qtype_Rel Σ Μ _ τ n (qsubst_decl s (#|Γ'| - S n) decl) Hwf_dst Hnth' Hml) as Hres.
        cbn [qd_type qsubst_decl] in Hres.
        unfold qlift0 in *.
        rewrite (qcommut_lift_subst_rec _ s (S n) (#|Γ'| - S n) 0) in Hres; try lia.
        replace (#|Γ'| - S n + S n) with #|Γ'| in Hres by lia.
        exact Hres.
    - (* qtype_Sort *)
      apply qtype_Sort; [exact Hwf_dst | exact Hs0].
    - (* qtype_Prod *)
      eapply qtype_Prod; try eassumption.
      + exact (IH _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + pose proof (IH _ _ _ _ HB Γ (qvass na ρ s1 A :: Γ') Δ σ s eq_refl Hs (mult_le_zero_l _)) as H'. qsubst_ext H'.
    - (* qtype_Lambda *)
      eapply qtype_Lambda; try eassumption.
      + exact (IH _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + pose proof (IH _ _ _ _ HB Γ (qvass na ρ s1 A :: Γ') Δ σ s eq_refl Hs (mult_le_zero_l _)) as H'. qsubst_ext H'.
      + pose proof (IH _ _ _ _ Ht Γ (qvass na ρ s1 A :: Γ') Δ σ s eq_refl Hs
                      (mult_le_trans _ _ _ (eff_mode_le _ _) Hτσ)) as H'. qsubst_ext H'.
    - (* qtype_LetIn *)
      rewrite qsubst_qsubst1.
      eapply qtype_LetIn; try eassumption.
      + exact (IH _ _ _ _ HB _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (IH _ _ _ _ Hb _ _ _ _ _ eq_refl Hs
                 (mult_le_trans _ _ _ (eff_mode_le _ _) (mult_le_trans _ _ _ (mult_mul_le_l _ _) Hτσ))).
      + pose proof (IH _ _ _ _ HA Γ (qvdef na ρ s0 b B :: Γ') Δ σ s eq_refl Hs (mult_le_zero_l _)) as H'. qsubst_ext H'.
      + pose proof (IH _ _ _ _ Ht Γ (qvdef na ρ s0 b B :: Γ') Δ σ s eq_refl Hs Hτσ) as H'. qsubst_ext H'.
    - (* qtype_App *)
      rewrite qsubst_qsubst1.
      eapply qtype_App; try eassumption.
      + exact (IH _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + pose proof (IH _ _ _ _ HB Γ (qvass na ρ sA A :: Γ') Δ σ s eq_refl Hs (mult_le_zero_l _)) as H'. qsubst_ext H'.
      + exact (IH _ _ _ _ Ht _ _ _ _ _ eq_refl Hs (mult_le_trans _ _ _ (eff_mode_le _ _) Hτσ)).
      + exact (IH _ _ _ _ Hu _ _ _ _ _ eq_refl Hs
                 (mult_le_trans _ _ _ (eff_mode_le _ _)
                   (mult_le_trans _ _ _ (mult_mul_le_l _ _) (mult_le_trans _ _ _ (eff_mode_le _ _) Hτσ)))).
    - (* qtype_Const *)
      rewrite (qsubst_closed (qsubst_instance u qT) s #|Γ'|);
        [| eapply closed_upwards; [eapply (qconst_type_closed (wfΣ := wfΣ) Hdecl Hft) | lia]].
      eapply qtype_Const; try eassumption.
    - (* qtype_Ind *)
      eapply qtype_Ind; try eassumption.
      assert (Htel : inst_telescope σ_sub (List.rev (ind_telescope mdecl idecl u)) = List.rev (ind_telescope mdecl idecl u)).
      { apply inst_telescope_closed.
        unfold ind_telescope. rewrite closedn_subst_instance_context.
        exact (declared_inductive_closed_pars_indices Hdecl). }
      rewrite <- Htel at 2.
      eapply (qctx_inst_map (h_q := qsubst s #|Γ'|) (h := inst σ_sub)
                (H := inst_telescope σ_sub) (H1 := inst_telescope (Upn 1 σ_sub)));
        [exact Hargs | | | reflexivity | apply inst_telescope_cons | intro a; apply inst_subst_telescope].
      + intros m x T Hm [qT' [Hx Hfq]].
        exists (qsubst s #|Γ'| qT'). split.
        * exact (IH _ _ _ _ Hx _ _ _ _ _ eq_refl Hs (mult_le_trans _ _ _ Hm (mult_le_zero_l _))).
        * rewrite forget_qsubst, subst_inst, Hfq. reflexivity.
      + intros x. rewrite forget_qsubst, subst_inst. reflexivity.
    - (* qtype_Construct *)
      assert (Hlen_args : #|List.map forget args| = context_assumptions (cstr_telescope ind mdecl cdecl u)).
      { rewrite length_map, (qctx_inst_length Hargs), context_assumptions_rev. reflexivity. }
      eapply qtype_Construct; try eassumption.
      + assert (Htel : inst_telescope σ_sub (List.rev (cstr_telescope ind mdecl cdecl u)) = List.rev (cstr_telescope ind mdecl cdecl u))
          by (apply inst_telescope_closed; exact (cstr_telescope_closed Hdecl)).
        rewrite <- Htel.
        eapply (qctx_inst_map (h_q := qsubst s #|Γ'|) (h := inst σ_sub)
                  (H := inst_telescope σ_sub) (H1 := inst_telescope (Upn 1 σ_sub)));
          [exact Hargs | | | reflexivity | apply inst_telescope_cons | intro a; apply inst_subst_telescope].
        * intros m x T Hm [qT' [Hx Hfq]].
          exists (qsubst s #|Γ'| qT'). split.
          -- exact (IH _ _ _ _ Hx _ _ _ _ _ eq_refl Hs
                      (mult_le_trans _ _ _ Hm (mult_le_trans _ _ _ (eff_mode_le _ _) Hτσ))).
          -- rewrite forget_qsubst, subst_inst, Hfq. reflexivity.
        * intros x. rewrite forget_qsubst, subst_inst. reflexivity.
      + rewrite forget_qsubst, subst_inst, Hret. fold σ_sub.
        rewrite (inst_cstr_node_type (wfΣ := wfΣ) σ_sub Hdecl Hlen_args).
        f_equal. rewrite !map_map. apply map_ext. intro x. rewrite forget_qsubst, subst_inst. reflexivity.
    - (* qtype_Case *)
      assert (Hwfp : wf_predicate mdecl idecl p) by (destruct Hside; assumption).
      rewrite map_predicate_k_subst_Upn. fold σ_sub.
      eapply (qtype_Case _ _ _ _ ci (inst_predicate σ_sub p) (qsubst s #|Γ'| c)
                (List.map (qlift_branch (qsubst s) #|Γ'|) brs)
                (List.map (inst σ_sub) indices) ps mdecl idecl
                (qsubst s #|Γ'| qsc_ty) (qsubst s #|Γ'| qret)); try eassumption.
      + (* preturn *)
        assert (Hpctx : inst_context σ_sub predctx =
                        case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ_sub p))
          by exact (inst_case_predicate_context (Σ := Σ) (wfΣ := wfΣ) Hdecl Hwfp).
        rewrite <- Hpctx.
        assert (Hwf_pctx : wf_local Σ (forget_ctx (Γ' ++ Δ ++ Γ) ,,, predctx))
          by exact (typing_wf_local Hpret).
        assert (Hwf_p_dst : wf_local Σ (forget_ctx (qsubst_ctx s 0 Γ' ++ Γ) ,,, inst_context σ_sub predctx)).
        { eapply (wfl_inst (Σ := Σ)); [| exact Hwf_dst | exact Hwsub].
          eapply All_local_env_impl; [exact Hwf_pctx |].
          intros Δ0 j hj. eapply lift_typing_impl; [exact hj |].
          intros t0 T0 ht0. split; [exact ht0 | intros Δ1 σ1 hΔ1 hσ1; exact (type_inst hΔ1 hσ1 ht0)]. }
        assert (Hwsub_p : well_subst Σ (forget_ctx (Γ' ++ Δ ++ Γ) ,,, predctx)
                            (up #|predctx| σ_sub)
                            (forget_ctx (qsubst_ctx s 0 Γ' ++ Γ) ,,, inst_context σ_sub predctx))
          by exact (well_subst_app_up (wfΣ := wfΣ) Hwf_p_dst Hwsub).
        pose proof (type_inst Hwf_p_dst Hwsub_p Hpret) as Hpret'.
        cbn in Hpret'.
        replace #|predctx| with #|p.(pcontext)| in Hpret'
          by (unfold predctx; symmetry; apply (case_predicate_context_length (ci := ci) Hwfp)).
        exact Hpret'.
      + exact (IH _ _ _ _ Hc _ _ _ _ _ eq_refl Hs
                 (mult_le_trans _ _ _ (eff_mode_le _ _) (mult_le_trans _ _ _ (eff_mode_le _ _) Hτσ))).
      + rewrite forget_qsubst, subst_inst, Hsc_eq. fold σ_sub. cbn. rewrite map_app. reflexivity.
      + exact (pcuic_csc_inst Hdecl Hwf_dst Hwsub Hside).
      + replace (List.map (forget_branch forget) (List.map (qlift_branch (qsubst s) #|Γ'|) brs))
          with (List.map (inst_branch σ_sub) (List.map (forget_branch forget) brs)).
        * eapply inst_wf_branches; exact Hwfbrs.
        * rewrite !map_map. apply map_ext. intro x. symmetry. apply forget_qsubst_branch_Upn.
      + (* All2i branches — direct structural fixpoint on Hbrs for syntactic guardedness *)
        refine ((fix IHbr idx0 cds0 brs0
          (Hb : All2i (fun i cdecl (br : qbranch qterm) =>
            (br.(qb_mults) = qenv_ctor_mults Μ ci.(ci_ind) i) ×
            eq_context_upto_names br.(qb_ctx) (cstr_branch_context ci mdecl cdecl) ×
            let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p (forget_branch forget br) ptm i cdecl in
            wf_local Σ (forget_ctx (Γ' ++ Δ ++ Γ) ,,, brctxty.1) ×
            { qbr_ctx : qcontext &
              (forget_ctx qbr_ctx = brctxty.1) *
              (List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) qbr_ctx)
               = List.rev (qenv_ctor_mults Μ ci.(ci_ind) i)) *
              { qbr_ty : qterm &
                (qtyping Σ Μ (qbr_ctx ++ Γ' ++ Δ ++ Γ) (eff_mode τ ps) br.(qb_body) qbr_ty *
                 (forget qbr_ty = brctxty.2))%type } }%type ×
            typing Σ (forget_ctx (Γ' ++ Δ ++ Γ) ,,, brctxty.1) brctxty.2 (tSort ps)) idx0 cds0 brs0)
          (Hwfb : Forall2 wf_branch cds0 (List.map (forget_branch forget) brs0))
          (Hnth_cur : forall j cd, nth_error cds0 j = Some cd -> nth_error idecl.(ind_ctors) (idx0 + j) = Some cd)
          : All2i _ idx0 cds0 (List.map (qlift_branch (qsubst s) #|Γ'|) brs0) :=
          match Hb in All2i _ _ cds0 brs0 return
            Forall2 wf_branch cds0 (List.map (forget_branch forget) brs0) ->
            (forall j cd, nth_error cds0 j = Some cd -> nth_error idecl.(ind_ctors) (idx0 + j) = Some cd) ->
            All2i _ idx0 cds0 (List.map (qlift_branch (qsubst s) #|Γ'|) brs0) with
          | All2i_nil => fun _ _ => All2i_nil
          | All2i_cons cdecl br cds brs' X Hrest => fun Hwfb Hnth_cur =>
              All2i_cons _ (IHbr (S idx0) cds brs' Hrest
                ltac:(inversion Hwfb; assumption)
                ltac:(intros j cd Hj; replace (S idx0 + j) with (idx0 + S j) by lia; exact (Hnth_cur (S j) cd Hj)))
          end Hwfb Hnth_cur) 0 idecl.(ind_ctors) brs Hbrs Hwfbrs (fun j cd Hj => Hj)).
        assert (Hnth_c : nth_error idecl.(ind_ctors) idx0 = Some cdecl).
        { replace idx0 with (idx0 + 0) by lia. exact (Hnth_cur 0 cdecl eq_refl). }
        assert (Hwf_b : wf_branch cdecl (forget_branch forget br)) by (inversion Hwfb; assumption).
        destruct X as [Hbm [Heq_b [Hwf_bl [[qbr_ctx [[Hfctx Hfm] [qbr_ty [Hbody Hfty]]]] Hty_b]]]].
        rename idx0 into i.
        assert (Hctor_decl : declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl) by (split; assumption).
        split; [exact Hbm |].
        split; [exact Heq_b |].
        rewrite forget_qsubst_branch_Upn. fold σ_sub.
        assert (Hcbt_eq :
          case_branch_type ci.(ci_ind) mdecl idecl (inst_predicate σ_sub p)
            (inst_branch σ_sub (forget_branch forget br))
            (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ_sub p)) (inst_predicate σ_sub p))
            i cdecl =
          map_pair (inst_context σ_sub) (inst (up #|br.(qb_ctx)| σ_sub))
            (case_branch_type ci.(ci_ind) mdecl idecl p (forget_branch forget br) ptm i cdecl)).
        { rewrite <- (inst_closed_constructor_body mdecl cdecl σ_sub) at 1;
            [| exact (declared_constructor_closed (c := (ci.(ci_ind), i)) Hctor_decl)].
          exact (inst_case_branch_type (wfΣ := wfΣ) σ_sub ci i mdecl idecl p (forget_branch forget br) cdecl Hctor_decl Hwfp Hwf_b). }
        cbv zeta. rewrite Hcbt_eq. cbn [fst snd map_pair].
        set (brctxty := case_branch_type ci.(ci_ind) mdecl idecl p (forget_branch forget br) ptm i cdecl) in *.
        assert (Hbrlen : #|qbr_ctx| = #|br.(qb_ctx)|).
        { rewrite <- forget_ctx_length, Hfctx.
          unfold brctxty. rewrite case_branch_type_fst.
          unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen, inst_case_context.
          rewrite map2_length; [len; reflexivity | len; pose proof (wf_branch_length Hwf_b) as Hwl; cbn in Hwl; exact Hwl]. }
        assert (Hwf_br_dst : wf_local Σ (forget_ctx (qsubst_ctx s 0 Γ' ++ Γ) ,,, inst_context σ_sub brctxty.1)).
        { eapply (wfl_inst (Σ := Σ)); [| exact Hwf_dst | exact Hwsub].
          eapply All_local_env_impl; [exact Hwf_bl |].
          intros Δ0 j hj. eapply lift_typing_impl; [exact hj |].
          intros t0 T0 ht0. split; [exact ht0 | intros Δ1 σ1 hΔ1 hσ1; exact (type_inst hΔ1 hσ1 ht0)]. }
        split; [exact Hwf_br_dst |].
        split.
        * exists (qsubst_ctx s #|Γ'| qbr_ctx).
          split.
          -- split.
             ++ rewrite forget_qsubst_ctx, Hfctx. apply subst_context_inst_context.
             ++ rewrite qsubst_ctx_filter_mults. exact Hfm.
          -- exists (qsubst s (#|qbr_ctx| + #|Γ'|) qbr_ty).
             split.
             ++ pose proof (IH _ _ _ _ Hbody Γ (qbr_ctx ++ Γ') Δ σ s (app_assoc qbr_ctx Γ' (Δ ++ Γ)) Hs
                              (mult_le_trans _ _ _ (eff_mode_le _ _) Hτσ)) as Hbody'.
                rewrite qsubst_ctx_app, Nat.add_0_r, length_app, <- app_assoc in Hbody'.
                unfold qlift_branch; cbn. rewrite <- Hbrlen. exact Hbody'.
             ++ rewrite forget_qsubst, subst_inst, Hfty, <- Hbrlen.
                apply inst_ext. intro j. rewrite up_Upn, Upn_Upn. reflexivity.
        * assert (Hwsub_b : well_subst Σ (forget_ctx (Γ' ++ Δ ++ Γ) ,,, brctxty.1)
                              (up #|brctxty.1| σ_sub)
                              (forget_ctx (qsubst_ctx s 0 Γ' ++ Γ) ,,, inst_context σ_sub brctxty.1))
            by exact (well_subst_app_up (wfΣ := wfΣ) Hwf_br_dst Hwsub).
          pose proof (type_inst Hwf_br_dst Hwsub_b Hty_b) as Hty_b'.
          cbn in Hty_b'.
          replace #|brctxty.1| with #|qb_ctx br| in Hty_b'
            by (rewrite <- Hfctx, forget_ctx_length; symmetry; exact Hbrlen).
          exact Hty_b'.
      + pose proof (type_inst Hwf_dst Hwsub Hcty) as Hcty'.
        cbn in Hcty'.
        rewrite (inst_case_type (Σ := Σ) (wfΣ := wfΣ) σ_sub Hdecl Hwfp) in Hcty'.
        rewrite forget_qsubst, subst_inst. exact Hcty'.
      + rewrite forget_qsubst, subst_inst, Hret. fold σ_sub.
        rewrite (inst_case_type (Σ := Σ) (wfΣ := wfΣ) σ_sub Hdecl Hwfp).
        rewrite forget_qsubst, subst_inst. reflexivity.
    - (* qtype_Proj *)
      assert (He0 : inst σ_sub (subst0 (forget c :: List.rev args) pdecl.(proj_type)@[u])
                  = subst0 (forget (qsubst s #|Γ'| c) :: List.rev (List.map (subst (List.map forget s) #|Γ'|) args))
                      pdecl.(proj_type)@[u]).
      { rewrite inst_subst0, forget_qsubst. cbn [List.map]. rewrite map_rev. f_equal.
        - f_equal; [symmetry; apply subst_inst | f_equal; apply map_ext; intro x; symmetry; apply subst_inst].
        - rewrite inst_closed; [reflexivity |].
          rewrite closedn_subst_instance.
          eapply declared_projection_closed_type in Hdecl.
          cbn. rewrite List.length_rev, Hlen. exact Hdecl. }
      eapply qtype_Proj; try eassumption.
      + exact (IH _ _ _ _ Hc _ _ _ _ _ eq_refl Hs (mult_le_trans _ _ _ (eff_mode_le _ _) Hτσ)).
      + rewrite forget_qsubst, Hsc_eq. reflexivity.
      + rewrite length_map. exact Hlen.
      + assert (Htel : inst_telescope σ_sub (List.rev (subst_instance u (ind_params mdecl : context))) =
                       List.rev (subst_instance u (ind_params mdecl : context))).
        { apply inst_telescope_closed.
          rewrite closedn_subst_instance_context.
          exact (declared_inductive_closed_params (proj1 (proj1 Hdecl))). }
        replace (List.map (subst (List.map forget s) #|Γ'|) args) with (List.map (inst σ_sub) args)
          by (apply map_ext; intro x; symmetry; apply subst_inst).
        rewrite <- Htel. exact (pcuic_ctx_inst_inst Hwf_dst Hwsub Hpars).
      + rewrite <- He0. exact (type_inst Hwf_dst Hwsub Hsty).
      + rewrite forget_qsubst, subst_inst, Hfty. fold σ_sub. exact He0.
    - (* qtype_Fix *)
      change (qsubst s #|Γ'| decl.(qdef_type))
        with (qlift_def (qsubst s) #|Γ'| (#|mfix| + #|Γ'|) decl).(qdef_type).
      eapply qtype_Fix; try eassumption.
      + rewrite forget_qsubst_mfix_Upn. fold σ_sub.
        exact (guard_inst Fix Σ (wfΣ := wfΣ) _ _ _ _ Hwsub Hguard).
      + rewrite nth_error_map, Hnth. reflexivity.
      + apply All_map.
        clear -IH Hs Htypes.
        induction Htypes as [| d ds [Hd Hrel] Hrest IHt]; constructor; [| exact IHt].
        split; [exact (IH _ _ _ _ Hd _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)) | exact Hrel].
      + apply All_map. rewrite length_map, <- qsubst_ctx_qfix_context.
        assert (Hflen : #|qfix_context mfix| = #|mfix|)
          by (unfold qfix_context; rewrite List.length_rev, mapi_length; reflexivity).
        revert Hbodies Hflen.
        generalize (qfix_context mfix) as fctx.
        generalize #|mfix| as mlen.
        intros mlen fctx Hbodies Hflen.
        clear -IH Hs Hτσ Hflen Hbodies.
        induction Hbodies as [| d ds [Hb [Ht Hrel]] Hrest IHb]; constructor; [| exact IHb].
        unfold qlift_def; cbn.
        pose proof (IH _ _ _ _ Hb Γ (fctx ++ Γ') Δ σ s (app_assoc fctx Γ' (Δ ++ Γ)) Hs
                      (mult_le_trans _ _ _ (eff_mode_le _ _) Hτσ)) as Hb'.
        pose proof (IH _ _ _ _ Ht Γ (fctx ++ Γ') Δ σ s (app_assoc fctx Γ' (Δ ++ Γ)) Hs
                      (mult_le_zero_l _)) as Ht'.
        rewrite qsubst_ctx_app, Nat.add_0_r, length_app, Hflen, <- app_assoc in Hb', Ht'.
        unfold qlift0 in *.
        replace (qlift mlen 0 (qsubst s #|Γ'| d.(qdef_type)))
          with (qsubst s (mlen + #|Γ'|) (qlift mlen 0 d.(qdef_type)))
          by (rewrite (qcommut_lift_subst_rec d.(qdef_type) s mlen #|Γ'| 0); [f_equal; lia | lia]).
        split; [exact Hb' | split; [exact Ht' | exact Hrel]].
      + rewrite forget_qsubst_mfix_Upn. exact (inst_wf_fixpoint Σ _ _ Hwffix).
      + rewrite forget_qsubst_mfix_Upn. fold σ_sub.
        exact (pcuic_fix_obligations_inst Hwf_dst Hwsub Hguard Hobs).
    - (* qtype_Conv *)
      eapply qtype_Conv.
      + exact (IH _ _ _ _ Ht _ _ _ _ _ eq_refl Hs Hτσ).
      + exact (IH _ _ _ _ HB _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)).
      + exact (qsubst_qconv_gen (wfΣ := wfΣ) IH _ _ _ _ Hconv _ _ _ _ _ eq_refl Hs).
    - (* qtype_Up *)
      eapply qtype_Up; [exact (IH _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _)) | exact Hs' | exact Hleq].
    - (* qtype_Raise *)
      eapply qtype_Raise;
        [exact (IH _ _ _ _ Ht _ _ _ _ _ eq_refl Hs Hτσ)
        | exact (IH _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _))
        | exact Hs' | exact Hleq].
    - (* qtype_Lower *)
      eapply qtype_Lower;
        [exact (IH _ _ _ _ Ht _ _ _ _ _ eq_refl Hs Hτσ)
        | exact (IH _ _ _ _ HA _ _ _ _ _ eq_refl Hs (mult_le_zero_l _))
        | exact Hs' | exact Hleq].
  Qed.

  Theorem qsubst_typing {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ Γ' Δ : qcontext} {σ : mult} {s : list qterm} {t T : qterm} :
    qsubslet Σ Μ Γ σ s Δ ->
    qtyping Σ Μ (Γ' ++ Δ ++ Γ) σ t T ->
    qtyping Σ Μ (qsubst_ctx s 0 Γ' ++ Γ) σ (qsubst s #|Γ'| t) (qsubst s #|Γ'| T).
  Proof.
    intros Hs Ht.
    exact (qsubst_typing_gen Hs (mult_le_refl σ) Ht).
  Qed.

  Theorem qsubst_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ Γ' Δ : qcontext} {σ : mult} {s : list qterm} {t u T : qterm} :
    qsubslet Σ Μ Γ σ s Δ ->
    qconv Σ Μ (Γ' ++ Δ ++ Γ) t u T ->
    qconv Σ Μ (qsubst_ctx s 0 Γ' ++ Γ) (qsubst s #|Γ'| t) (qsubst s #|Γ'| u) (qsubst s #|Γ'| T).
  Proof.
    intros Hs Hc.
    eapply (qsubst_qconv_gen (wfΣ := wfΣ)); [| exact Hc | reflexivity | exact Hs].
    intros Γ_src τ t0 T0 Ht Γ0 Γ0' Δ0 σ0 s0 -> Hs0 Hτσ0.
    exact (qsubst_typing_gen (wfΣ := wfΣ) Hs0 Hτσ0 Ht).
  Qed.

  (** Single-variable substitution corollaries for [qvass] (beta) and [qvdef] (zeta). *)

  Corollary qsubst1_typing {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ : qcontext} {σ : mult} {na ρ sA u A t T} :
    qtyping Σ Μ Γ (qsubst_mode σ ρ sA) u A ->
    qtyping Σ Μ (qvass na ρ sA A :: Γ) σ t T ->
    qtyping Σ Μ Γ σ (qsubst1 u 0 t) (qsubst1 u 0 T).
  Proof.
    intros Hu Ht.
    exact (qsubst_typing (Γ' := []) (Δ := [qvass na ρ sA A]) (qsubslet_ass_tip Hu) Ht).
  Qed.

  Corollary qsubst1_typing_nonprop {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ : qcontext} {σ : mult} {na ρ sA u A t T} :
    Sort.is_propositional sA = false ->
    qtyping Σ Μ Γ (eff_mode (mult_mul σ ρ) sA) u A ->
    qtyping Σ Μ (qvass na ρ sA A :: Γ) σ t T ->
    qtyping Σ Μ Γ σ (qsubst1 u 0 t) (qsubst1 u 0 T).
  Proof.
    intros HsA Hu Ht.
    rewrite <- (qsubst_mode_type σ ρ sA HsA) in Hu.
    exact (qsubst1_typing Hu Ht).
  Qed.

  Corollary qsubst1_typing_zero {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ : qcontext} {na ρ sA u A t T} :
    qtyping Σ Μ Γ MZero u A ->
    qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero t T ->
    qtyping Σ Μ Γ MZero (qsubst1 u 0 t) (qsubst1 u 0 T).
  Proof.
    intros Hu Ht.
    rewrite <- (qsubst_mode_zero ρ sA) in Hu.
    exact (qsubst1_typing Hu Ht).
  Qed.

  Corollary qsubst1_let_typing {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ : qcontext} {σ : mult} {na ρ sA b A t T} :
    qtyping Σ Μ Γ (qsubst_mode σ ρ sA) b A ->
    qtyping Σ Μ (qvdef na ρ sA b A :: Γ) σ t T ->
    qtyping Σ Μ Γ σ (qsubst1 b 0 t) (qsubst1 b 0 T).
  Proof.
    intros Hb Ht.
    exact (qsubst_typing (Γ' := []) (Δ := [qvdef na ρ sA b A]) (qsubslet_def_tip Hb) Ht).
  Qed.

  Corollary qsubst1_let_typing_nonprop {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ : qcontext} {σ : mult} {na ρ sA b A t T} :
    Sort.is_propositional sA = false ->
    qtyping Σ Μ Γ (eff_mode (mult_mul σ ρ) sA) b A ->
    qtyping Σ Μ (qvdef na ρ sA b A :: Γ) σ t T ->
    qtyping Σ Μ Γ σ (qsubst1 b 0 t) (qsubst1 b 0 T).
  Proof.
    intros HsA Hb Ht.
    rewrite <- (qsubst_mode_type σ ρ sA HsA) in Hb.
    exact (qsubst1_let_typing Hb Ht).
  Qed.

  Corollary qsubst1_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ : qcontext} {na ρ sA u A t t' T} :
    qtyping Σ Μ Γ MZero u A ->
    qconv Σ Μ (qvass na ρ sA A :: Γ) t t' T ->
    qconv Σ Μ Γ (qsubst1 u 0 t) (qsubst1 u 0 t') (qsubst1 u 0 T).
  Proof.
    intros Hu Hc.
    rewrite <- (qsubst_mode_zero ρ sA) in Hu.
    exact (qsubst_qconv (Γ' := []) (Δ := [qvass na ρ sA A]) (qsubslet_ass_tip Hu) Hc).
  Qed.

  Corollary qsubst1_let_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ : qcontext} {na ρ sA b A t t' T} :
    qtyping Σ Μ Γ MZero b A ->
    qconv Σ Μ (qvdef na ρ sA b A :: Γ) t t' T ->
    qconv Σ Μ Γ (qsubst1 b 0 t) (qsubst1 b 0 t') (qsubst1 b 0 T).
  Proof.
    intros Hb Hc.
    rewrite <- (qsubst_mode_zero ρ sA) in Hb.
    exact (qsubst_qconv (Γ' := []) (Δ := [qvdef na ρ sA b A]) (qsubslet_def_tip Hb) Hc).
  Qed.

End QSubstitution.

(* ========================================================================= *)
(** * Section 5: QTT Subtyping Chains & Full Inversion Lemmas                *)
(* ========================================================================= *)

Section QInversion.
  Context `{cf : checker_flags} {gc : GuardChecker}.
  Local Abbreviation qconv := (qconv0 qtyping).

  (** Sequence of [qtype_Conv] / [qtype_Raise] / [qtype_Lower] steps connecting
      a structural principal type [A] to the conclusion type [B]. *)
  Inductive qsubty_chain (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext) : qterm -> qterm -> Type :=
  | qsubty_refl A :
      qsubty_chain Σ Μ Γ A A
  | qsubty_conv A B C s :
      qsubty_chain Σ Μ Γ A B ->
      qtyping Σ Μ Γ MZero C (qSort s) ->
      qconv Σ Μ Γ B C (qSort s) ->
      qsubty_chain Σ Μ Γ A C
  | qsubty_raise A B s s' :
      qsubty_chain Σ Μ Γ A B ->
      qtyping Σ Μ Γ MZero B (qSort s) ->
      wf_sort Σ s' ->
      leq_sort (global_ext_constraints Σ) s s' ->
      qsubty_chain Σ Μ Γ A (qUp s s' B)
  | qsubty_lower A B s s' :
      qsubty_chain Σ Μ Γ A (qUp s s' B) ->
      qtyping Σ Μ Γ MZero B (qSort s) ->
      wf_sort Σ s' ->
      leq_sort (global_ext_constraints Σ) s s' ->
      qsubty_chain Σ Μ Γ A B.

  Lemma qsubty_chain_typing {Σ Μ Γ σ t A B} :
    qsubty_chain Σ Μ Γ A B ->
    qtyping Σ Μ Γ σ t A ->
    qtyping Σ Μ Γ σ t B.
  Proof.
    intros Hc Ht. induction Hc.
    - exact Ht.
    - eapply qtype_Conv; [exact (IHHc Ht) | exact q | exact q0].
    - eapply qtype_Raise; [exact (IHHc Ht) | exact q | exact w | exact l].
    - eapply qtype_Lower; [exact (IHHc Ht) | exact q | exact w | exact l].
  Qed.

  Lemma qsubty_chain_qconv {Σ Μ Γ t u A B} :
    qsubty_chain Σ Μ Γ A B ->
    qconv Σ Μ Γ t u A ->
    qconv Σ Μ Γ t u B.
  Proof.
    intros Hc Htu. induction Hc.
    - exact Htu.
    - eapply qconv_Conv; [exact (IHHc Htu) | exact q | exact q0].
    - eapply qconv_Raise; [exact (IHHc Htu) | exact q | exact w | exact l].
    - eapply qconv_Lower; [exact (IHHc Htu) | exact q | exact w | exact l].
  Qed.

  Lemma qsubty_chain_trans {Σ Μ Γ A B C} :
    qsubty_chain Σ Μ Γ A B ->
    qsubty_chain Σ Μ Γ B C ->
    qsubty_chain Σ Μ Γ A C.
  Proof.
    intros H1 H2. induction H2.
    - exact H1.
    - eapply qsubty_conv; [exact (IHqsubty_chain H1) | exact q | exact q0].
    - eapply qsubty_raise; [exact (IHqsubty_chain H1) | exact q | exact w | exact l].
    - eapply qsubty_lower; [exact (IHqsubty_chain H1) | exact q | exact w | exact l].
  Qed.

  Lemma qsubty_chain_ctx_mono {Σ Μ Γ Γ' A B} :
    qctx_mult_le Γ Γ' ->
    qsubty_chain Σ Μ Γ A B ->
    qsubty_chain Σ Μ Γ' A B.
  Proof.
    intros Hle H. induction H.
    - apply qsubty_refl.
    - eapply qsubty_conv; [exact IHqsubty_chain | exact (qtyping_ctx_mono Hle q) | exact (qconv_ctx_mono Hle q0)].
    - eapply qsubty_raise; [exact IHqsubty_chain | exact (qtyping_ctx_mono Hle q) | exact w | exact l].
    - eapply qsubty_lower; [exact IHqsubty_chain | exact (qtyping_ctx_mono Hle q) | exact w | exact l].
  Qed.

  (** ** Full Inversion Lemmas through [qtype_Conv] / [qtype_Raise] / [qtype_Lower] *)

  Lemma qtype_Rel_inv_chain {Σ Μ Γ σ n T} :
    qtyping Σ Μ Γ σ (qRel n) T ->
    { decl : qcontext_decl &
      wf_local Σ (forget_ctx Γ) ×
      (nth_error Γ n = Some decl) ×
      (mult_le (eff_mode σ decl.(qd_sort)) decl.(qd_mult) = true) ×
      qsubty_chain Σ Μ Γ (qlift0 (S n) decl.(qd_type)) T }.
  Proof.
    intros H. remember (qRel n) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as ->. exists decl.
      repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hnth [Hml Hch]]]].
      exists decl. repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hnth [Hml Hch]]]].
      exists decl. repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hnth [Hml Hch]]]].
      exists decl. repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Sort_inv {Σ Μ Γ σ s T} :
    qtyping Σ Μ Γ σ (qSort s) T ->
    wf_local Σ (forget_ctx Γ) ×
    wf_sort Σ s ×
    qsubty_chain Σ Μ Γ (qSort (Sort.super s)) T.
  Proof.
    intros H. remember (qSort s) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as ->. repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [Hwf [Hs Hch]].
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [Hwf [Hs Hch]].
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [Hwf [Hs Hch]].
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Prod_inv {Σ Μ Γ σ na ρ s1 s2 A B T} :
    qtyping Σ Μ Γ σ (qProd na ρ s1 s2 A B) T ->
    qtyping Σ Μ Γ MZero A (qSort s1) ×
    Box (isSortRel s1 na.(binder_relevance)) ×
    qtyping Σ Μ (qvass na ρ s1 A :: Γ) MZero B (qSort s2) ×
    qsubty_chain Σ Μ Γ (qSort (Sort.sort_of_product s1 s2)) T.
  Proof.
    intros H. remember (qProd na ρ s1 s2 A B) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as -> -> -> -> -> ->.
      repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB Hch]]].
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB Hch]]].
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB Hch]]].
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Lambda_inv {Σ Μ Γ σ na ρ s1 s2 A B t T} :
    qtyping Σ Μ Γ σ (qLambda na ρ s1 s2 A B t) T ->
    qtyping Σ Μ Γ MZero A (qSort s1) ×
    Box (isSortRel s1 na.(binder_relevance)) ×
    qtyping Σ Μ (qvass na ρ s1 A :: Γ) MZero B (qSort s2) ×
    qtyping Σ Μ (qvass na ρ s1 A :: Γ) (eff_mode σ s2) t B ×
    qsubty_chain Σ Μ Γ (qProd na ρ s1 s2 A B) T.
  Proof.
    intros H. remember (qLambda na ρ s1 s2 A B t) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as -> -> -> -> -> -> ->.
      repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB [Ht Hch]]]].
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB [Ht Hch]]]].
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB [Ht Hch]]]].
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_LetIn_inv {Σ Μ Γ σ na ρ s b B t A T} :
    qtyping Σ Μ Γ σ (qLetIn na ρ s b B t A) T ->
    { sA : sort &
      qtyping Σ Μ Γ MZero B (qSort s) ×
      Box (isSortRel s na.(binder_relevance)) ×
      qtyping Σ Μ Γ (eff_mode (mult_mul σ ρ) s) b B ×
      qtyping Σ Μ (qvdef na ρ s b B :: Γ) MZero A (qSort sA) ×
      qtyping Σ Μ (qvdef na ρ s b B :: Γ) σ t A ×
      qsubty_chain Σ Μ Γ (qsubst1 b 0 A) T }.
  Proof.
    intros H. remember (qLetIn na ρ s b B t A) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as -> -> -> -> -> -> ->.
      exists sA. repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [sA [HB [Hrel [Hb [HA [Ht Hch]]]]]].
      exists sA. repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [sA [HB [Hrel [Hb [HA [Ht Hch]]]]]].
      exists sA. repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [sA [HB [Hrel [Hb [HA [Ht Hch]]]]]].
      exists sA. repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_App_inv {Σ Μ Γ σ na ρ sA sB A B t u T} :
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B t u) T ->
    qtyping Σ Μ Γ MZero A (qSort sA) ×
    Box (isSortRel sA na.(binder_relevance)) ×
    qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero B (qSort sB) ×
    qtyping Σ Μ Γ (eff_mode σ sB) t (qProd na ρ sA sB A B) ×
    qtyping Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sB) ρ) sA) u A ×
    qsubty_chain Σ Μ Γ (qsubst1 u 0 B) T.
  Proof.
    intros H. remember (qApp na ρ sA sB A B t u) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as -> -> -> -> -> -> -> ->.
      repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB [Ht [Hu Hch]]]]].
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB [Ht [Hu Hch]]]]].
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB [Ht [Hu Hch]]]]].
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Const_inv_chain {Σ Μ Γ σ cst u T} :
    qtyping Σ Μ Γ σ (qConst cst u) T ->
    { decl : constant_body & { qT : qterm &
      wf_local Σ (forget_ctx Γ) ×
      declared_constant Σ cst decl ×
      consistent_instance_ext Σ decl.(cst_universes) u ×
      (qenv_const_type Μ cst = Some qT) ×
      (forget qT = decl.(cst_type)) ×
      (mult_le (eff_mode σ (subst_instance_sort u (qenv_const_sort Μ cst)))
               (qenv_const_mult Μ cst) = true) ×
      qsubty_chain Σ Μ Γ (qsubst_instance u qT) T } }.
  Proof.
    intros H. remember (qConst cst u) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as -> ->.
      exists decl, qT. repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [decl [qT [Hwf [Hdecl [Hinst [Hqt [Hft [Hml Hch]]]]]]]].
      exists decl, qT. repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [decl [qT [Hwf [Hdecl [Hinst [Hqt [Hft [Hml Hch]]]]]]]].
      exists decl, qT. repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [decl [qT [Hwf [Hdecl [Hinst [Hqt [Hft [Hml Hch]]]]]]]].
      exists decl, qT. repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Ind_inv {Σ Μ Γ σ ind u args T} :
    qtyping Σ Μ Γ σ (qInd ind u args) T ->
    { mdecl : mutual_inductive_body & { idecl : one_inductive_body &
      wf_local Σ (forget_ctx Γ) ×
      declared_inductive Σ ind mdecl idecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      qctx_inst (fun m Γ' x T0 => { qT : qterm & (qtyping Σ Μ Γ' m x qT * (forget qT = T0))%type })
        Γ MZero
        (repeat MZero (context_assumptions (List.rev (ind_telescope mdecl idecl u))))
        args
        (List.rev (ind_telescope mdecl idecl u)) ×
      qsubty_chain Σ Μ Γ (qSort (subst_instance_sort u idecl.(ind_sort))) T } }.
  Proof.
    intros H. remember (qInd ind u args) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as -> -> ->.
      exists mdecl, idecl. repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [mdecl [idecl [Hwf [Hdecl [Hinst [Hargs Hch]]]]]].
      exists mdecl, idecl. repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [mdecl [idecl [Hwf [Hdecl [Hinst [Hargs Hch]]]]]].
      exists mdecl, idecl. repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [mdecl [idecl [Hwf [Hdecl [Hinst [Hargs Hch]]]]]].
      exists mdecl, idecl. repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Construct_inv {Σ Μ Γ σ ind i u args T} :
    qtyping Σ Μ Γ σ (qConstruct ind i u args) T ->
    { mdecl : mutual_inductive_body & { idecl : one_inductive_body &
    { cdecl : constructor_body & { qret : qterm &
      wf_local Σ (forget_ctx Γ) ×
      declared_constructor Σ (ind, i) mdecl idecl cdecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      qctx_inst (fun m Γ' x T0 => { qT : qterm & (qtyping Σ Μ Γ' m x qT * (forget qT = T0))%type })
        Γ (eff_mode σ (subst_instance_sort u idecl.(ind_sort)))
        (repeat MZero (context_assumptions mdecl.(ind_params)) ++ qenv_ctor_mults Μ ind i)
        args
        (List.rev (cstr_telescope ind mdecl cdecl u)) ×
      (forget qret = cstr_node_type ind mdecl cdecl u (List.map forget args)) ×
      qsubty_chain Σ Μ Γ qret T } } } }.
  Proof.
    intros H. remember (qConstruct ind i u args) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as -> -> -> ->.
      exists mdecl, idecl, cdecl, qret. repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [mdecl [idecl [cdecl [qret [Hwf [Hdecl [Hinst [Hargs [Hret Hch]]]]]]]]].
      exists mdecl, idecl, cdecl, qret. repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [mdecl [idecl [cdecl [qret [Hwf [Hdecl [Hinst [Hargs [Hret Hch]]]]]]]]].
      exists mdecl, idecl, cdecl, qret. repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [mdecl [idecl [cdecl [qret [Hwf [Hdecl [Hinst [Hargs [Hret Hch]]]]]]]]].
      exists mdecl, idecl, cdecl, qret. repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Case_inv {Σ Μ Γ σ ci p c brs T} :
    qtyping Σ Μ Γ σ (qCase ci p c brs) T ->
    { indices : list term & { ps : sort & { mdecl : mutual_inductive_body &
    { idecl : one_inductive_body & { qsc_ty : qterm & { qret : qterm &
      let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
      let ptm := case_motive predctx p in
      let ind_sort_u := subst_instance_sort p.(puinst) idecl.(ind_sort) in
      declared_inductive Σ ci.(ci_ind) mdecl idecl ×
      typing Σ (forget_ctx Γ ,,, predctx) p.(preturn) (tSort ps) ×
      qtyping Σ Μ Γ (eff_mode (eff_mode σ ps) ind_sort_u) c qsc_ty ×
      (forget qsc_ty = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ×
      case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ (forget_ctx Γ) ci p ps
                           mdecl idecl indices predctx ×
      wf_branches idecl (List.map (forget_branch forget) brs) ×
      All2i (fun i cdecl (br : qbranch qterm) =>
        (br.(qb_mults) = qenv_ctor_mults Μ ci.(ci_ind) i) ×
        eq_context_upto_names br.(qb_ctx) (cstr_branch_context ci mdecl cdecl) ×
        let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p (forget_branch forget br) ptm i cdecl in
        wf_local Σ (forget_ctx Γ ,,, brctxty.1) ×
        { qbr_ctx : qcontext &
          (forget_ctx qbr_ctx = brctxty.1) *
          (List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) qbr_ctx)
           = List.rev (qenv_ctor_mults Μ ci.(ci_ind) i)) *
          { qbr_ty : qterm &
            (qtyping Σ Μ (qbr_ctx ++ Γ) (eff_mode σ ps) br.(qb_body) qbr_ty *
             (forget qbr_ty = brctxty.2))%type } }%type ×
        typing Σ (forget_ctx Γ ,,, brctxty.1) brctxty.2 (tSort ps))
        0 idecl.(ind_ctors) brs ×
      typing Σ (forget_ctx Γ) (case_type predctx p indices (forget c)) (tSort ps) ×
      (forget qret = case_type predctx p indices (forget c)) ×
      qsubty_chain Σ Μ Γ qret T } } } } } }.
  Proof.
    intros H. remember (qCase ci p c brs) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as -> -> -> ->.
      exists indices, ps, mdecl, idecl, qsc_ty, qret.
      repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [indices [ps [mdecl [idecl [qsc_ty [qret [H1' [H2' [H3' [H4' [H5' [H6' [H7' [H8' [H9' Hch]]]]]]]]]]]]]]].
      exists indices, ps, mdecl, idecl, qsc_ty, qret.
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [indices [ps [mdecl [idecl [qsc_ty [qret [H1' [H2' [H3' [H4' [H5' [H6' [H7' [H8' [H9' Hch]]]]]]]]]]]]]]].
      exists indices, ps, mdecl, idecl, qsc_ty, qret.
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [indices [ps [mdecl [idecl [qsc_ty [qret [H1' [H2' [H3' [H4' [H5' [H6' [H7' [H8' [H9' Hch]]]]]]]]]]]]]]].
      exists indices, ps, mdecl, idecl, qsc_ty, qret.
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Proj_inv {Σ Μ Γ σ p u args fm s c T} :
    qtyping Σ Μ Γ σ (qProj p u args fm s c) T ->
    { mdecl : mutual_inductive_body & { idecl : one_inductive_body &
    { cdecl : constructor_body & { pdecl : projection_body &
    { qsc_ty : qterm & { qfty : qterm &
      declared_projection Σ p mdecl idecl cdecl pdecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      (fm = qenv_proj_mult Μ p) ×
      (mult_le (eff_mode σ s) fm = true) ×
      qtyping Σ Μ Γ (eff_mode σ s) c qsc_ty ×
      (forget qsc_ty = tInd p.(proj_ind) u args) ×
      (#|args| = ind_npars mdecl) ×
      ctx_inst (typing Σ) (forget_ctx Γ) args
        (List.rev (subst_instance u (ind_params mdecl : context))) ×
      typing Σ (forget_ctx Γ) (subst0 (forget c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s) ×
      eq_sort Σ (subst_instance_sort u pdecl.(proj_sort)) s ×
      (forget qfty = subst0 (forget c :: List.rev args) pdecl.(proj_type)@[u]) ×
      qsubty_chain Σ Μ Γ qfty T } } } } } }.
  Proof.
    intros H. remember (qProj p u args fm s c) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as -> -> -> -> -> ->.
      exists mdecl, idecl, cdecl, pdecl, qsc_ty, qfty.
      repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [mdecl [idecl [cdecl [pdecl [qsc_ty [qfty [H1' [H2' [H3' [H4' [H5' [H6' [H7' [H8' [H9' [H10' [H11' Hch]]]]]]]]]]]]]]]]].
      exists mdecl, idecl, cdecl, pdecl, qsc_ty, qfty.
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [mdecl [idecl [cdecl [pdecl [qsc_ty [qfty [H1' [H2' [H3' [H4' [H5' [H6' [H7' [H8' [H9' [H10' [H11' Hch]]]]]]]]]]]]]]]]].
      exists mdecl, idecl, cdecl, pdecl, qsc_ty, qfty.
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [mdecl [idecl [cdecl [pdecl [qsc_ty [qfty [H1' [H2' [H3' [H4' [H5' [H6' [H7' [H8' [H9' [H10' [H11' Hch]]]]]]]]]]]]]]]]].
      exists mdecl, idecl, cdecl, pdecl, qsc_ty, qfty.
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Fix_inv {Σ Μ Γ σ mfix n T} :
    qtyping Σ Μ Γ σ (qFix mfix n) T ->
    { decl : qdef qterm &
      wf_local Σ (forget_ctx Γ) ×
      fix_guard Σ (forget_ctx Γ) (List.map (forget_def forget) mfix) ×
      (nth_error mfix n = Some decl) ×
      All (fun d =>
        qtyping Σ Μ Γ MZero d.(qdef_type) (qSort d.(qdef_sort)) ×
        Box (isSortRel d.(qdef_sort) d.(qdef_name).(binder_relevance))) mfix ×
      All (fun d =>
        qtyping Σ Μ (qfix_context mfix ++ Γ) (eff_mode σ d.(qdef_sort))
          d.(qdef_body) (qlift0 #|mfix| d.(qdef_type)) ×
        qtyping Σ Μ (qfix_context mfix ++ Γ) MZero
          (qlift0 #|mfix| d.(qdef_type)) (qSort d.(qdef_sort)) ×
        Box (isSortRel d.(qdef_sort) d.(qdef_name).(binder_relevance))) mfix ×
      wf_fixpoint Σ (List.map (forget_def forget) mfix) ×
      All (fun ob => on_obligation (typing Σ) (forget_ctx Γ) ob)
          (guard_obligations Σ (List.map (forget_def forget) mfix)) ×
      qsubty_chain Σ Μ Γ decl.(qdef_type) T }.
  Proof.
    intros H. remember (qFix mfix n) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - injection Heq as -> ->.
      exists decl. repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hg [Hnth [Ht [Hb [Hwff [Hobs Hch]]]]]]]].
      exists decl. repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hg [Hnth [Ht [Hb [Hwff [Hobs Hch]]]]]]]].
      exists decl. repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hg [Hnth [Ht [Hb [Hwff [Hobs Hch]]]]]]]].
      exists decl. repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Up_inv {Σ Μ Γ σ s s' A T} :
    qtyping Σ Μ Γ σ (qUp s s' A) T ->
    qtyping Σ Μ Γ MZero A (qSort s) ×
    wf_sort Σ s' ×
    leq_sort (global_ext_constraints Σ) s s' ×
    qsubty_chain Σ Μ Γ (qSort s') T.
  Proof.
    intros H. remember (qUp s s' A) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq.
    destruct H; try (exfalso; discriminate).
    - destruct (IH _ _ _ _ H Heq) as [HA [Hs' [Hleq Hch]]].
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - injection Heq as -> -> ->.
      repeat (assumption || split); apply qsubty_refl.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hs' [Hleq Hch]]].
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hs' [Hleq Hch]]].
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

End QInversion.
