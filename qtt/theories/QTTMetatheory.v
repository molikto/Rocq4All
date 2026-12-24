(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Core Structural Metatheory

    Proves the core structural metatheory of [qtyping] and [qconv] on the
    bridge-free [QTTSyntax] / [QTTTyping]:
    1. Syntactic lifting and substitution algebra on [qterm], [qcontext],
       telescopes, annotated spines, motives, case types, and branch types.
    2. Context multiplicity monotonicity ([qtyping_ctx_mono], [qconv_ctx_mono]).
    3. QTT weakening ([qlift_typing], [qlift_qconv]).
    4. QTT semiring substitution ([qsubslet], [qsubst_typing], [qsubst_qconv],
       and single-variable corollaries [qsubst1_typing], [qsubst1_let_typing]).
    5. QTT subtyping chains ([qsubty_chain]), all 13 typing inversion lemmas
       ([qtype_*_inv]), and [qtyping_head_chain].
    6. QTT branch instantiation lemmas ([qcstr_node_type_parameters],
       [qexpand_lets_k_no_lets], [qcase_branch_type_subst_no_lets],
       [qiota_red_no_lets], [qcase_branch_qctx_inst_no_lets]). *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICClosed PCUICOnFreeVars PCUICEquality PCUICCumulativitySpec PCUICTyping
  PCUICSigmaCalculus PCUICGlobalEnv PCUICClosedConv PCUICClosedTyp PCUICCumulSize
  PCUICRenameDef PCUICRenameConv PCUICRenameTyp PCUICWeakeningConv PCUICWeakeningTyp
  PCUICInstDef PCUICInstConv PCUICInstTyp PCUICSubslet PCUICSubstitution
  PCUICGuardObligations PCUICFixObligationSubst PCUICGuardSpecification PCUICCtxInst
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.QTT Require Export QTTMult QTTSyntax QTTTyping.

Set Default Goal Selector "!".

(* ========================================================================= *)
(** * Section 1: Syntactic Lifting & Substitution Algebra on [qterm]         *)
(* ========================================================================= *)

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
  induction t using qterm_rect_all; intros k0;
    try (cbn; reflexivity);
    try (cbn; f_equal; auto; fail).
  - cbn. destruct (Nat.leb k0 n); reflexivity.
  - cbn. f_equal. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn [qlift]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * induction X; cbn; [reflexivity | f_equal; auto].
      * induction X0; cbn; [reflexivity | f_equal; auto].
      * apply IHt.
    + apply IHt0.
    + induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [destruct br; unfold qlift_branch; cbn in *; f_equal; auto | exact IHX].
  - cbn. f_equal; [| apply IHt].
    induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. generalize (#|mfix| + k0) as kk. intros kk.
    induction X as [| d ds [Hty Hbd] X' IHX]; cbn; [reflexivity |].
    f_equal; [destruct d; unfold qlift_def; cbn in *; f_equal; auto | exact IHX].
Qed.

Lemma qlift0_0 t : qlift0 0 t = t.
Proof. apply qlift_0. Qed.

Lemma qsimpl_lift :
  forall t n k p i,
    i <= k + n -> k <= i ->
    qlift p i (qlift n k t) = qlift (p + n) k t.
Proof.
  induction t using qterm_rect_all; intros n0 k0 p0 i0 H1 H2;
    try (cbn; reflexivity).
  - cbn. destruct (Nat.leb_spec k0 n).
    + destruct (Nat.leb_spec i0 (n0 + n)); [f_equal; lia | lia].
    + destruct (Nat.leb_spec i0 n); [lia | reflexivity].
  - cbn. f_equal; apply IHt; lia.
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - cbn. f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn [qlift]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * apply IHt; lia.
    + apply IHt0; lia.
    + rewrite map_map. induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal. apply Hbd; lia.
  - cbn. f_equal; [| apply IHt; lia].
    rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite map_map, length_map.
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
  induction t using qterm_rect_all; intros n0 k0 p0 i0 H;
    try (cbn; reflexivity).
  - cbn. destruct (Nat.leb_spec k0 n), (Nat.leb_spec i0 n); try lia.
    + destruct (Nat.leb_spec i0 (n0 + n)), (Nat.leb_spec (k0 + p0) (p0 + n)); try lia.
      f_equal; lia.
    + destruct (Nat.leb_spec (k0 + p0) (p0 + n)); try lia. reflexivity.
    + destruct (Nat.leb_spec (k0 + p0) n); try lia. reflexivity.
  - cbn. f_equal; apply IHt; lia.
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn [qlift]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite !map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * rewrite Nat.add_assoc. apply IHt; lia.
    + apply IHt0; lia.
    + rewrite !map_map. induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal.
      rewrite Nat.add_assoc. apply Hbd; lia.
  - cbn. f_equal; [| apply IHt; lia].
    rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite !map_map, !length_map.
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
  induction t using qterm_rect_all; intros k0;
    try (cbn; reflexivity);
    try (cbn; f_equal; auto; fail).
  - cbn. destruct (Nat.leb_spec k0 n); [| reflexivity].
    rewrite nth_error_nil. f_equal; lia.
  - cbn. f_equal. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn [qsubst]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * induction X; cbn; [reflexivity | f_equal; auto].
      * induction X0; cbn; [reflexivity | f_equal; auto].
      * apply IHt.
    + apply IHt0.
    + induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [destruct br; unfold qlift_branch; cbn in *; f_equal; auto | exact IHX].
  - cbn. f_equal; [| apply IHt].
    induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. generalize (#|mfix| + k0) as kk. intros kk.
    induction X as [| d ds [Hty Hbd] X' IHX]; cbn; [reflexivity |].
    f_equal; [destruct d; unfold qlift_def; cbn in *; f_equal; auto | exact IHX].
Qed.

Lemma qsimpl_subst_rec :
  forall t s n p k,
    p <= n + k -> k <= p ->
    qsubst s p (qlift (#|s| + n) k t) = qlift n k t.
Proof.
  induction t using qterm_rect_all; intros s0 n0 p0 k0 H1 H2;
    try (cbn; reflexivity).
  - cbn. destruct (Nat.leb_spec k0 n).
    + destruct (Nat.leb_spec p0 (#|s0| + n0 + n)); [| lia].
      destruct (nth_error s0 (#|s0| + n0 + n - p0)) eqn:Hnth.
      * apply nth_error_Some_length in Hnth. lia.
      * f_equal; lia.
    + destruct (Nat.leb_spec p0 n); [lia | reflexivity].
  - cbn. f_equal; apply IHt; lia.
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - cbn. f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn [qlift qsubst]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * apply IHt; lia.
    + apply IHt0; lia.
    + rewrite map_map. induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal. apply Hbd; lia.
  - cbn. f_equal; [| apply IHt; lia].
    rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite map_map, length_map.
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
  induction t using qterm_rect_all; intros s0 n0 p0 k0 H;
    try (cbn; reflexivity).
  - cbn. destruct (Nat.leb_spec p0 n), (Nat.leb_spec k0 n); try lia.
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
  - cbn. f_equal; apply IHt; lia.
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - cbn. f_equal; [apply IHt1; lia | apply IHt2; lia | apply IHt3; lia | apply IHt4; lia].
  - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn [qlift qsubst]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite !map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * rewrite Nat.add_assoc. apply IHt; lia.
    + apply IHt0; lia.
    + rewrite !map_map. induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal.
      rewrite Nat.add_assoc. apply Hbd; lia.
  - cbn. f_equal; [| apply IHt; lia].
    rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite !map_map, !length_map.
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
  induction t using qterm_rect_all; intros s0 n0 p0 k0;
    try (cbn; reflexivity).
  - cbn. destruct (Nat.leb_spec p0 n).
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
  - cbn. f_equal; apply IHt.
  - cbn. f_equal; [apply IHt1 | apply (IHt2 s0 n0 (S p0) k0)].
  - cbn. f_equal; [apply IHt1 | apply (IHt2 s0 n0 (S p0) k0) | apply (IHt3 s0 n0 (S p0) k0)].
  - cbn. f_equal; [apply IHt1 | apply IHt2 | apply (IHt3 s0 n0 (S p0) k0) | apply (IHt4 s0 n0 (S p0) k0)].
  - cbn. f_equal; [apply IHt1 | apply (IHt2 s0 n0 (S p0) k0) | apply IHt3 | apply IHt4].
  - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn [qlift qsubst]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite !map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * replace (#|qpcontext| + (p0 + k0)) with ((#|qpcontext| + p0) + k0) by lia.
        replace (#|qpcontext| + (p0 + #|s0| + k0)) with ((#|qpcontext| + p0) + #|s0| + k0) by lia.
        apply IHt.
    + apply IHt0.
    + rewrite !map_map. induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal.
      replace (#|qb_ctx br| + (p0 + k0)) with ((#|qb_ctx br| + p0) + k0) by lia.
      replace (#|qb_ctx br| + (p0 + #|s0| + k0)) with ((#|qb_ctx br| + p0) + #|s0| + k0) by lia.
      apply Hbd.
  - cbn. f_equal; [| apply IHt].
    rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite !map_map, !length_map.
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
  - cbn [qsubst].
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
  - cbn [qsubst]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite !map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * replace (#|qpcontext| + (p0 + n0)) with ((#|qpcontext| + p0) + n0) by lia.
        replace (#|qpcontext| + (p0 + #|s0| + n0)) with ((#|qpcontext| + p0) + #|s0| + n0) by lia.
        apply IHt.
    + apply IHt0.
    + rewrite !map_map. induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal.
      replace (#|qb_ctx br| + (p0 + n0)) with ((#|qb_ctx br| + p0) + n0) by lia.
      replace (#|qb_ctx br| + (p0 + #|s0| + n0)) with ((#|qb_ctx br| + p0) + #|s0| + n0) by lia.
      apply Hbd.
  - cbn; f_equal; [| apply IHt].
    rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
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
  - cbn [qsubst].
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
  - cbn [qsubst]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite !map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * replace (#|qpcontext| + (k0 + #|l|)) with ((#|qpcontext| + k0) + #|l|) by lia.
        apply IHt.
    + apply IHt0.
    + rewrite !map_map. induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal.
      replace (#|qb_ctx br| + (k0 + #|l|)) with ((#|qb_ctx br| + k0) + #|l|) by lia.
      apply Hbd.
  - cbn; f_equal; [| apply IHt].
    rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn; f_equal. rewrite !map_map, !length_map.
    replace (#|mfix| + (k0 + #|l|)) with ((#|mfix| + k0) + #|l|) by lia.
    generalize (#|mfix| + k0) as kk. intros kk.
    induction X as [| x xs [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_def; cbn.
    f_equal; [apply Ht | apply Hb].
Qed.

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
  induction t using qterm_rect_all; intros n0 k0 Hcl;
    try (cbn; reflexivity).
  - cbn in *. apply Nat.ltb_lt in Hcl. destruct (Nat.leb_spec k0 n); [lia | reflexivity].
  - cbn in *. f_equal; apply IHt; exact Hcl.
  - cbn in *. apply andb_and in Hcl as [H1 H2]. f_equal; [apply IHt1 | apply IHt2]; assumption.
  - cbn in *. apply andb_and in Hcl as [[H1 H2]%andb_and H3].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3]; assumption.
  - cbn in *. apply andb_and in Hcl as [[[H1 H2]%andb_and H3]%andb_and H4].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4]; assumption.
  - cbn in *. apply andb_and in Hcl as [[[H1 H2]%andb_and H3]%andb_and H4].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4]; assumption.
  - cbn in *. f_equal. rewrite forallb_map in Hcl.
    induction X; cbn in *; [reflexivity |].
    apply andb_and in Hcl as [Hx Hxs]. f_equal; [apply p; exact Hx | apply IHX; exact Hxs].
  - cbn in *. f_equal. rewrite forallb_map in Hcl.
    induction X; cbn in *; [reflexivity |].
    apply andb_and in Hcl as [Hx Hxs]. f_equal; [apply p; exact Hx | apply IHX; exact Hxs].
  - rewrite forget_qCase_eq in Hcl. cbn [closedn] in Hcl.
    apply andb_and in Hcl as [[Hp Hc]%andb_and Hbrs].
    cbn [qlift]. f_equal.
    + destruct p; unfold test_predicate_k, forget_predicate, forget_predicate_gen, qmap_predicate_k in *; cbn in *.
      clear Hbrs.
      apply andb_and in Hp as [[[Hpars Hinds]%andb_and _]%andb_and Hret].
      rewrite forallb_map in Hpars, Hinds.
      rewrite length_map in Hret.
      f_equal.
      * clear -X Hpars. induction X; cbn in *; [reflexivity |].
        apply andb_and in Hpars as [H1 H2]. f_equal; [apply p; exact H1 | exact (IHX H2)].
      * clear -X0 Hinds. induction X0; cbn in *; [reflexivity |].
        apply andb_and in Hinds as [H1 H2]. f_equal; [apply p; exact H1 | exact (IHX0 H2)].
      * apply IHt; exact Hret.
    + apply IHt0; exact Hc.
    + rewrite forallb_map in Hbrs.
      induction X2 as [| br bs [_ Hbd] X' IHX]; cbn in *; [reflexivity |].
      apply andb_and in Hbrs as [Hb Hbs].
      f_equal; [| apply IHX; exact Hbs].
      destruct br; unfold qlift_branch, forget_branch, test_branch_k in *; cbn in *.
      apply andb_and in Hb as [_ Hb]. rewrite length_map in Hb.
      f_equal. apply Hbd; exact Hb.
  - cbn in *. apply andb_and in Hcl as [Hpars Hc].
    rewrite forallb_map in Hpars.
    f_equal; [| apply IHt; exact Hc].
    induction X; cbn in *; [reflexivity |].
    apply andb_and in Hpars as [H1 H2]. f_equal; [apply p0; exact H1 | exact (IHX H2)].
  - cbn in *. f_equal. rewrite forallb_map, length_map in Hcl.
    revert Hcl. generalize (#|mfix| + k0) as kk. intros kk.
    induction X as [| d ds [IHty IHbd] X' IHX]; cbn; intro Hcl; [reflexivity |].
    apply andb_and in Hcl as [[Hty Hbd]%andb_and Hrest].
    f_equal; [| apply IHX; exact Hrest].
    destruct d; unfold qlift_def; cbn in *.
    f_equal; [apply IHty; exact Hty | apply IHbd; exact Hbd].
Qed.

Lemma qsubst_closed :
  forall t s k, closedn k (forget t) = true -> qsubst s k t = t.
Proof.
  induction t using qterm_rect_all; intros s0 k0 Hcl;
    try (cbn; reflexivity).
  - cbn in *. apply Nat.ltb_lt in Hcl. destruct (Nat.leb_spec k0 n); [lia | reflexivity].
  - cbn in *. f_equal; apply IHt; exact Hcl.
  - cbn in *. apply andb_and in Hcl as [H1 H2]. f_equal; [apply IHt1 | apply IHt2]; assumption.
  - cbn in *. apply andb_and in Hcl as [[H1 H2]%andb_and H3].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3]; assumption.
  - cbn in *. apply andb_and in Hcl as [[[H1 H2]%andb_and H3]%andb_and H4].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4]; assumption.
  - cbn in *. apply andb_and in Hcl as [[[H1 H2]%andb_and H3]%andb_and H4].
    f_equal; [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4]; assumption.
  - cbn in *. f_equal. rewrite forallb_map in Hcl.
    induction X; cbn in *; [reflexivity |].
    apply andb_and in Hcl as [Hx Hxs]. f_equal; [apply p; exact Hx | apply IHX; exact Hxs].
  - cbn in *. f_equal. rewrite forallb_map in Hcl.
    induction X; cbn in *; [reflexivity |].
    apply andb_and in Hcl as [Hx Hxs]. f_equal; [apply p; exact Hx | apply IHX; exact Hxs].
  - rewrite forget_qCase_eq in Hcl. cbn [closedn] in Hcl.
    apply andb_and in Hcl as [[Hp Hc]%andb_and Hbrs].
    cbn [qsubst]. f_equal.
    + destruct p; unfold test_predicate_k, forget_predicate, forget_predicate_gen, qmap_predicate_k in *; cbn in *.
      clear Hbrs.
      apply andb_and in Hp as [[[Hpars Hinds]%andb_and _]%andb_and Hret].
      rewrite forallb_map in Hpars, Hinds.
      rewrite length_map in Hret.
      f_equal.
      * clear -X Hpars. induction X; cbn in *; [reflexivity |].
        apply andb_and in Hpars as [H1 H2]. f_equal; [apply p; exact H1 | exact (IHX H2)].
      * clear -X0 Hinds. induction X0; cbn in *; [reflexivity |].
        apply andb_and in Hinds as [H1 H2]. f_equal; [apply p; exact H1 | exact (IHX0 H2)].
      * apply IHt; exact Hret.
    + apply IHt0; exact Hc.
    + rewrite forallb_map in Hbrs.
      induction X2 as [| br bs [_ Hbd] X' IHX]; cbn in *; [reflexivity |].
      apply andb_and in Hbrs as [Hb Hbs].
      f_equal; [| apply IHX; exact Hbs].
      destruct br; unfold qlift_branch, forget_branch, test_branch_k in *; cbn in *.
      apply andb_and in Hb as [_ Hb]. rewrite length_map in Hb.
      f_equal. apply Hbd; exact Hb.
  - cbn in *. apply andb_and in Hcl as [Hpars Hc].
    rewrite forallb_map in Hpars.
    f_equal; [| apply IHt; exact Hc].
    induction X; cbn in *; [reflexivity |].
    apply andb_and in Hpars as [H1 H2]. f_equal; [apply p0; exact H1 | exact (IHX H2)].
  - cbn in *. f_equal. rewrite forallb_map, length_map in Hcl.
    revert Hcl. generalize (#|mfix| + k0) as kk. intros kk.
    induction X as [| d ds [IHty IHbd] X' IHX]; cbn; intro Hcl; [reflexivity |].
    apply andb_and in Hcl as [[Hty Hbd]%andb_and Hrest].
    f_equal; [| apply IHX; exact Hrest].
    destruct d; unfold qlift_def; cbn in *.
    f_equal; [apply IHty; exact Hty | apply IHbd; exact Hbd].
Qed.

(** Context & telescope lifting and substitution lemmas. *)

Definition qmap_decl (f : qterm -> qterm) (d : qcontext_decl) : qcontext_decl :=
  {| qd_name := d.(qd_name);
     qd_mult := d.(qd_mult);
     qd_sort := d.(qd_sort);
     qd_body := option_map f d.(qd_body);
     qd_type := f d.(qd_type) |}.

Definition qlift_telescope (n k : nat) (Γ : qcontext) : qcontext :=
  mapi (fun k' decl => qlift_decl n (k' + k) decl) Γ.

Lemma qlift_telescope_length n k Γ : #|qlift_telescope n k Γ| = #|Γ|.
Proof. unfold qlift_telescope. apply mapi_length. Qed.

Lemma qlift_telescope_cons n k d Γ :
  qlift_telescope n k (d :: Γ) = qlift_decl n k d :: qlift_telescope n (S k) Γ.
Proof.
  unfold qlift_telescope, mapi. cbn. f_equal.
  generalize 0 as i. induction Γ as [| x xs IH]; intros i; cbn; [reflexivity |].
  f_equal; [f_equal; lia | apply IH].
Qed.

Lemma qsubst_telescope_cons s k d Γ :
  qsubst_telescope s k (d :: Γ) = qsubst_decl s k d :: qsubst_telescope s (S k) Γ.
Proof.
  unfold qsubst_telescope, mapi. cbn. f_equal.
  generalize 0 as i. induction Γ as [| x xs IH]; intros i; cbn; [reflexivity |].
  f_equal; [f_equal; lia | apply IH].
Qed.

Lemma qlift_subst_telescope n k a Γ :
  qlift_telescope n k (qsubst_telescope [a] 0 Γ) =
  qsubst_telescope [qlift n k a] 0 (qlift_telescope n (S k) Γ).
Proof.
  unfold qlift_telescope, qsubst_telescope.
  rewrite !mapi_mapi. apply mapi_ext. intros i d.
  unfold qlift_decl, qsubst_decl; cbn. f_equal.
  - destruct d.(qd_body) as [b|]; cbn; [| reflexivity].
    f_equal. rewrite Nat.add_0_r.
    pose proof (qdistr_lift_subst_rec b [a] n i k) as H. cbn in H.
    rewrite H. f_equal; f_equal; lia.
  - rewrite Nat.add_0_r.
    pose proof (qdistr_lift_subst_rec d.(qd_type) [a] n i k) as H. cbn in H.
    rewrite H. f_equal; f_equal; lia.
Qed.

Lemma qsubst_subst_telescope s k a Γ :
  qsubst_telescope s k (qsubst_telescope [a] 0 Γ) =
  qsubst_telescope [qsubst s k a] 0 (qsubst_telescope s (S k) Γ).
Proof.
  unfold qsubst_telescope.
  rewrite !mapi_mapi. apply mapi_ext. intros i d.
  unfold qsubst_decl; cbn. f_equal.
  - destruct d.(qd_body) as [b|]; cbn; [| reflexivity].
    f_equal. rewrite Nat.add_0_r.
    pose proof (qdistr_subst_rec b [a] s k i) as H. cbn in H.
    rewrite H. f_equal; f_equal; lia.
  - rewrite Nat.add_0_r.
    pose proof (qdistr_subst_rec d.(qd_type) [a] s k i) as H. cbn in H.
    rewrite H. f_equal; f_equal; lia.
Qed.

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

Lemma qlift_ctx_rev n k Γ :
  List.rev (qlift_ctx n k Γ) = qlift_telescope n k (List.rev Γ).
Proof.
  unfold qlift_telescope.
  induction Γ as [| d Γ' IH]; [reflexivity |].
  cbn [List.rev qlift_ctx]. rewrite IH, mapi_app, List.length_rev. cbn.
  f_equal. f_equal. f_equal; lia.
Qed.

Lemma qsubst_ctx_rev s k Γ :
  List.rev (qsubst_ctx s k Γ) = qsubst_telescope s k (List.rev Γ).
Proof.
  unfold qsubst_telescope.
  induction Γ as [| d Γ' IH]; [reflexivity |].
  cbn [List.rev qsubst_ctx]. rewrite IH, mapi_app, List.length_rev. cbn.
  f_equal. f_equal. f_equal; lia.
Qed.

Lemma rev_qlift_telescope n k Δ :
  List.rev (qlift_telescope n k Δ) = qlift_ctx n k (List.rev Δ).
Proof.
  rewrite <- (List.rev_involutive Δ) at 1.
  rewrite <- qlift_ctx_rev, List.rev_involutive. reflexivity.
Qed.

Lemma rev_qsubst_telescope s k Δ :
  List.rev (qsubst_telescope s k Δ) = qsubst_ctx s k (List.rev Δ).
Proof.
  rewrite <- (List.rev_involutive Δ) at 1.
  rewrite <- qsubst_ctx_rev, List.rev_involutive. reflexivity.
Qed.

Lemma qlift_ctx_closed n k Γ :
  closedn_ctx k (forget_ctx Γ) = true ->
  qlift_ctx n k Γ = Γ.
Proof.
  induction Γ as [| d Γ' IH]; intros Hcl; cbn; [reflexivity |].
  rewrite forget_ctx_cons in Hcl.
  cbn [closedn_ctx] in Hcl.
  apply andb_and in Hcl as [HΓ' Hd].
  rewrite (IH HΓ'). f_equal.
  destruct d as [na ρ s [b|] ty]; unfold qlift_decl, test_decl, forget_decl, forget_decl_gen in *; cbn in *.
  - apply andb_and in Hd as [Hb Hty].
    rewrite forget_ctx_length in Hb, Hty.
    rewrite (qlift_closed b n (#|Γ'| + k) Hb), (qlift_closed ty n (#|Γ'| + k) Hty).
    reflexivity.
  - rewrite forget_ctx_length in Hd.
    rewrite (qlift_closed ty n (#|Γ'| + k) Hd).
    reflexivity.
Qed.

Lemma qsubst_ctx_closed s k Γ :
  closedn_ctx k (forget_ctx Γ) = true ->
  qsubst_ctx s k Γ = Γ.
Proof.
  induction Γ as [| d Γ' IH]; intros Hcl; cbn; [reflexivity |].
  rewrite forget_ctx_cons in Hcl.
  cbn [closedn_ctx] in Hcl.
  apply andb_and in Hcl as [HΓ' Hd].
  rewrite (IH HΓ'). f_equal.
  destruct d as [na ρ ds [b|] ty]; unfold qsubst_decl, test_decl, forget_decl, forget_decl_gen in *; cbn in *.
  - apply andb_and in Hd as [Hb Hty].
    rewrite forget_ctx_length in Hb, Hty.
    rewrite (qsubst_closed b s (#|Γ'| + k) Hb), (qsubst_closed ty s (#|Γ'| + k) Hty).
    reflexivity.
  - rewrite forget_ctx_length in Hd.
    rewrite (qsubst_closed ty s (#|Γ'| + k) Hd).
    reflexivity.
Qed.

Lemma qlift_telescope_closed n k Γ :
  closedn_ctx k (forget_ctx Γ) = true ->
  qlift_telescope n k (List.rev Γ) = List.rev Γ.
Proof.
  intros Hcl. rewrite <- qlift_ctx_rev, qlift_ctx_closed; [reflexivity | exact Hcl].
Qed.

Lemma qsubst_telescope_closed s k Γ :
  closedn_ctx k (forget_ctx Γ) = true ->
  qsubst_telescope s k (List.rev Γ) = List.rev Γ.
Proof.
  intros Hcl. rewrite <- qsubst_ctx_rev, qsubst_ctx_closed; [reflexivity | exact Hcl].
Qed.

Lemma qlift_ctx_qlift_ctx n k p i Γ :
  i <= k ->
  qlift_ctx p i (qlift_ctx n k Γ) = qlift_ctx n (k + p) (qlift_ctx p i Γ).
Proof.
  intros H. induction Γ as [| d Γ' IH]; cbn; [reflexivity |].
  rewrite IH, !qlift_ctx_length. f_equal.
  unfold qlift_decl; cbn. f_equal.
  - destruct d.(qd_body) as [b|]; cbn; [| reflexivity].
    f_equal. rewrite (qlift_qlift b n (#|Γ'| + k) p (#|Γ'| + i)); [| lia].
    f_equal; lia.
  - rewrite (qlift_qlift d.(qd_type) n (#|Γ'| + k) p (#|Γ'| + i)); [| lia].
    f_equal; lia.
Qed.

Lemma qcommut_lift_subst_ctx n k s p Γ :
  k <= p ->
  qlift_ctx n k (qsubst_ctx s p Γ) = qsubst_ctx s (p + n) (qlift_ctx n k Γ).
Proof.
  intros H. induction Γ as [| d Γ' IH]; cbn; [reflexivity |].
  rewrite IH, qlift_ctx_length, qsubst_ctx_length. f_equal.
  unfold qlift_decl, qsubst_decl; cbn. f_equal.
  - destruct d.(qd_body) as [b|]; cbn; [| reflexivity].
    f_equal. rewrite (qcommut_lift_subst_rec b s n (#|Γ'| + p) (#|Γ'| + k)); [| lia].
    f_equal; lia.
  - rewrite (qcommut_lift_subst_rec d.(qd_type) s n (#|Γ'| + p) (#|Γ'| + k)); [| lia].
    f_equal; lia.
Qed.

Lemma qdistr_lift_subst_ctx n k s Γ :
  qlift_ctx n k (qsubst_ctx s 0 Γ) =
  qsubst_ctx (List.map (qlift n k) s) 0 (qlift_ctx n (#|s| + k) Γ).
Proof.
  induction Γ as [| d Γ' IH]; cbn; [reflexivity |].
  rewrite IH, qlift_ctx_length, qsubst_ctx_length, !Nat.add_0_r. f_equal.
  unfold qlift_decl, qsubst_decl; cbn. f_equal.
  - destruct d.(qd_body) as [b|]; cbn; [| reflexivity].
    f_equal. rewrite (qdistr_lift_subst_rec b s n #|Γ'| k). f_equal; f_equal; lia.
  - rewrite (qdistr_lift_subst_rec d.(qd_type) s n #|Γ'| k). f_equal; f_equal; lia.
Qed.

Lemma qdistr_subst_ctx P k s Γ :
  qsubst_ctx P k (qsubst_ctx s 0 Γ) =
  qsubst_ctx (List.map (qsubst P k) s) 0 (qsubst_ctx P (#|s| + k) Γ).
Proof.
  induction Γ as [| d Γ' IH]; cbn; [reflexivity |].
  rewrite IH, !qsubst_ctx_length, !Nat.add_0_r. f_equal.
  unfold qsubst_decl; cbn. f_equal.
  - destruct d.(qd_body) as [b|]; cbn; [| reflexivity].
    f_equal. rewrite (qdistr_subst_rec b s P k #|Γ'|). f_equal; f_equal; lia.
  - rewrite (qdistr_subst_rec d.(qd_type) s P k #|Γ'|). f_equal; f_equal; lia.
Qed.

Lemma qsubst_ctx_qlift_ctx_cancel s k n Γ :
  n = #|s| ->
  qsubst_ctx s k (qlift_ctx n k Γ) = Γ.
Proof.
  intros ->. induction Γ as [| d Γ' IH]; cbn; [reflexivity |].
  rewrite IH, qlift_ctx_length. f_equal.
  destruct d as [na ρ ds [b|] ty]; unfold qsubst_decl, qlift_decl; cbn; f_equal.
  - f_equal; apply qsimpl_subst_k; reflexivity.
  - apply qsimpl_subst_k; reflexivity.
  - apply qsimpl_subst_k; reflexivity.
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

Lemma qlift_ctx_assumptions n k Γ :
  qcontext_assumptions (qlift_ctx n k Γ) = qcontext_assumptions Γ.
Proof.
  induction Γ as [| [na ρ s [b|] ty] Γ' IH]; cbn; congruence.
Qed.

Lemma qsubst_ctx_assumptions sub k Γ :
  qcontext_assumptions (qsubst_ctx sub k Γ) = qcontext_assumptions Γ.
Proof.
  induction Γ as [| [na ρ s [b|] ty] Γ' IH]; cbn; congruence.
Qed.

Lemma qsubst_instance_ctx_assumptions u Γ :
  qcontext_assumptions (qsubst_instance_ctx u Γ) = qcontext_assumptions Γ.
Proof.
  unfold qsubst_instance_ctx.
  induction Γ as [| [na ρ s [b|] ty] Γ' IH]; cbn; congruence.
Qed.

Lemma qcontext_assumptions_app Γ1 Γ2 :
  qcontext_assumptions (Γ1 ++ Γ2) = (qcontext_assumptions Γ1 + qcontext_assumptions Γ2)%nat.
Proof.
  induction Γ1 as [| [na ρ s [b|] ty] Γ1' IH]; cbn; [reflexivity | exact IH | f_equal; exact IH].
Qed.

Lemma qcontext_assumptions_rev Γ :
  qcontext_assumptions (List.rev Γ) = qcontext_assumptions Γ.
Proof.
  induction Γ as [| [na ρ s [b|] ty] Γ' IH]; cbn; [reflexivity | |];
    rewrite qcontext_assumptions_app; cbn; lia.
Qed.

Lemma qcontext_assumptions_qsubst_telescope s k Γ :
  qcontext_assumptions (qsubst_telescope s k Γ) = qcontext_assumptions Γ.
Proof.
  unfold qsubst_telescope, mapi. generalize 0 as i.
  induction Γ as [| [na ρ ds [b|] ty] Γ' IH]; intros i; cbn; [reflexivity | apply IH | f_equal; apply IH].
Qed.

Lemma map2_qset_binder_name_qlift_ctx n k nas Δ :
  #|nas| = #|Δ| ->
  qlift_ctx n k (map2 qset_binder_name nas Δ) =
  map2 qset_binder_name nas (qlift_ctx n k Δ).
Proof.
  revert Δ. induction nas as [| na nas' IH]; intros [| d Δ'] Hlen; cbn in *; try discriminate; [reflexivity |].
  injection Hlen as Hlen.
  rewrite (IH Δ' Hlen). f_equal.
  rewrite map2_length; [| exact Hlen].
  rewrite Hlen. unfold qlift_decl, qset_binder_name; cbn. reflexivity.
Qed.

Lemma map2_qset_binder_name_qsubst_ctx s k nas Δ :
  #|nas| = #|Δ| ->
  qsubst_ctx s k (map2 qset_binder_name nas Δ) =
  map2 qset_binder_name nas (qsubst_ctx s k Δ).
Proof.
  revert Δ. induction nas as [| na nas' IH]; intros [| d Δ'] Hlen; cbn in *; try discriminate; [reflexivity |].
  injection Hlen as Hlen.
  rewrite (IH Δ' Hlen). f_equal.
  rewrite map2_length; [| exact Hlen].
  rewrite Hlen. unfold qsubst_decl, qset_binder_name; cbn. reflexivity.
Qed.

(** Commutation of [qlift] and [qsubst] with [qfix_context], [qmkApps],
    [qit_mkLambda_or_LetIn], [qit_mkProd_or_LetIn], [qapp_spine],
    [qextended_subst], [qexpand_lets], [qfix_subst], [qunfold_fix], and [is_qconstructor]. *)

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

Lemma qlift_qit_sort_of_prod n k Δ s :
  qit_sort_of_prod (qlift_ctx n k Δ) s = qit_sort_of_prod Δ s.
Proof.
  unfold qit_sort_of_prod. revert s.
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros s; cbn; auto.
Qed.

Lemma qsubst_qit_sort_of_prod sub k Δ s :
  qit_sort_of_prod (qsubst_ctx sub k Δ) s = qit_sort_of_prod Δ s.
Proof.
  unfold qit_sort_of_prod. revert s.
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros s; cbn; auto.
Qed.

Lemma qlift_qit_mkProd_or_LetIn n k Δ s t :
  qlift n k (qit_mkProd_or_LetIn Δ s t) =
  qit_mkProd_or_LetIn (qlift_ctx n k Δ) s (qlift n (#|Δ| + k) t).
Proof.
  unfold qit_mkProd_or_LetIn.
  assert (H : forall tm s0,
    (qlift n k (fst (List.fold_left
                       (fun a d => (qmkProd_or_LetIn d (snd a) (fst a),
                                    qsort_of_prod_or_LetIn d (snd a)))
                       Δ (tm, s0))),
     snd (List.fold_left
            (fun a d => (qmkProd_or_LetIn d (snd a) (fst a),
                         qsort_of_prod_or_LetIn d (snd a)))
            Δ (tm, s0))) =
    List.fold_left
      (fun a d => (qmkProd_or_LetIn d (snd a) (fst a),
                   qsort_of_prod_or_LetIn d (snd a)))
      (qlift_ctx n k Δ) (qlift n (#|Δ| + k) tm, s0)).
  { induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros tm s0; cbn [qlift_ctx List.fold_left length].
    - reflexivity.
    - specialize (IH (qLetIn na ρ ds (Sort.super s0) b ty tm (qSort s0)) s0). cbn [qlift] in IH. exact IH.
    - specialize (IH (qProd na ρ ds s0 ty tm) (Sort.sort_of_product ds s0)). cbn [qlift] in IH. exact IH. }
  exact (f_equal fst (H t s)).
Qed.

Lemma qsubst_qit_mkProd_or_LetIn sub k Δ s t :
  qsubst sub k (qit_mkProd_or_LetIn Δ s t) =
  qit_mkProd_or_LetIn (qsubst_ctx sub k Δ) s (qsubst sub (#|Δ| + k) t).
Proof.
  unfold qit_mkProd_or_LetIn.
  assert (H : forall tm s0,
    (qsubst sub k (fst (List.fold_left
                          (fun a d => (qmkProd_or_LetIn d (snd a) (fst a),
                                       qsort_of_prod_or_LetIn d (snd a)))
                          Δ (tm, s0))),
     snd (List.fold_left
            (fun a d => (qmkProd_or_LetIn d (snd a) (fst a),
                         qsort_of_prod_or_LetIn d (snd a)))
            Δ (tm, s0))) =
    List.fold_left
      (fun a d => (qmkProd_or_LetIn d (snd a) (fst a),
                   qsort_of_prod_or_LetIn d (snd a)))
      (qsubst_ctx sub k Δ) (qsubst sub (#|Δ| + k) tm, s0)).
  { induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros tm s0; cbn [qsubst_ctx List.fold_left length].
    - reflexivity.
    - specialize (IH (qLetIn na ρ ds (Sort.super s0) b ty tm (qSort s0)) s0). cbn [qsubst] in IH. exact IH.
    - specialize (IH (qProd na ρ ds s0 ty tm) (Sort.sort_of_product ds s0)). cbn [qsubst] in IH. exact IH. }
  exact (f_equal fst (H t s)).
Qed.

Lemma qlift_qit_mkLambda_or_LetIn n k Δ T s t :
  qlift n k (qit_mkLambda_or_LetIn Δ T s t) =
  qit_mkLambda_or_LetIn (qlift_ctx n k Δ) (qlift n (#|Δ| + k) T) s (qlift n (#|Δ| + k) t).
Proof.
  unfold qit_mkLambda_or_LetIn.
  assert (H : forall tm ty0 s0,
    (qlift n k (fst (List.fold_left
                       (fun a d => (qmkLambda_or_LetIn d (fst (snd a)) (snd (snd a)) (fst a),
                                    qtype_of_lambda_or_LetIn d (snd a)))
                       Δ (tm, (ty0, s0)))),
     (qlift n k (fst (snd (List.fold_left
                             (fun a d => (qmkLambda_or_LetIn d (fst (snd a)) (snd (snd a)) (fst a),
                                          qtype_of_lambda_or_LetIn d (snd a)))
                             Δ (tm, (ty0, s0))))),
      snd (snd (List.fold_left
                  (fun a d => (qmkLambda_or_LetIn d (fst (snd a)) (snd (snd a)) (fst a),
                               qtype_of_lambda_or_LetIn d (snd a)))
                  Δ (tm, (ty0, s0)))))) =
    List.fold_left
      (fun a d => (qmkLambda_or_LetIn d (fst (snd a)) (snd (snd a)) (fst a),
                   qtype_of_lambda_or_LetIn d (snd a)))
      (qlift_ctx n k Δ) (qlift n (#|Δ| + k) tm, (qlift n (#|Δ| + k) ty0, s0))).
  { induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros tm ty0 s0; cbn [qlift_ctx List.fold_left length].
    - reflexivity.
    - specialize (IH (qLetIn na ρ ds s0 b ty tm ty0) (qsubst [b] 0 ty0) s0).
      cbn [qlift qmkLambda_or_LetIn qtype_of_lambda_or_LetIn qlift_decl qd_name qd_mult qd_sort qd_body qd_type fst snd] in IH |- *.
      change (qsubst [b] 0 ty0) with (qsubst1 b 0 ty0) in IH.
      rewrite qlift_qsubst1 in IH. exact IH.
    - specialize (IH (qLambda na ρ ds s0 ty ty0 tm) (qProd na ρ ds s0 ty ty0) (Sort.sort_of_product ds s0)).
      cbn [qlift qmkLambda_or_LetIn qtype_of_lambda_or_LetIn qlift_decl qd_name qd_mult qd_sort qd_body qd_type fst snd] in IH |- *.
      exact IH. }
  exact (f_equal fst (H t T s)).
Qed.

Lemma qsubst_qit_mkLambda_or_LetIn sub k Δ T s t :
  qsubst sub k (qit_mkLambda_or_LetIn Δ T s t) =
  qit_mkLambda_or_LetIn (qsubst_ctx sub k Δ) (qsubst sub (#|Δ| + k) T) s (qsubst sub (#|Δ| + k) t).
Proof.
  unfold qit_mkLambda_or_LetIn.
  assert (H : forall tm ty0 s0,
    (qsubst sub k (fst (List.fold_left
                          (fun a d => (qmkLambda_or_LetIn d (fst (snd a)) (snd (snd a)) (fst a),
                                       qtype_of_lambda_or_LetIn d (snd a)))
                          Δ (tm, (ty0, s0)))),
     (qsubst sub k (fst (snd (List.fold_left
                               (fun a d => (qmkLambda_or_LetIn d (fst (snd a)) (snd (snd a)) (fst a),
                                            qtype_of_lambda_or_LetIn d (snd a)))
                               Δ (tm, (ty0, s0))))),
      snd (snd (List.fold_left
                  (fun a d => (qmkLambda_or_LetIn d (fst (snd a)) (snd (snd a)) (fst a),
                               qtype_of_lambda_or_LetIn d (snd a)))
                  Δ (tm, (ty0, s0)))))) =
    List.fold_left
      (fun a d => (qmkLambda_or_LetIn d (fst (snd a)) (snd (snd a)) (fst a),
                   qtype_of_lambda_or_LetIn d (snd a)))
      (qsubst_ctx sub k Δ) (qsubst sub (#|Δ| + k) tm, (qsubst sub (#|Δ| + k) ty0, s0))).
  { induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros tm ty0 s0; cbn [qsubst_ctx List.fold_left length].
    - reflexivity.
    - specialize (IH (qLetIn na ρ ds s0 b ty tm ty0) (qsubst [b] 0 ty0) s0).
      cbn [qsubst qmkLambda_or_LetIn qtype_of_lambda_or_LetIn qsubst_decl qd_name qd_mult qd_sort qd_body qd_type fst snd] in IH |- *.
      change (qsubst [b] 0 ty0) with (qsubst1 b 0 ty0) in IH.
      rewrite qsubst_qsubst1 in IH. exact IH.
    - specialize (IH (qLambda na ρ ds s0 ty ty0 tm) (qProd na ρ ds s0 ty ty0) (Sort.sort_of_product ds s0)).
      cbn [qsubst qmkLambda_or_LetIn qtype_of_lambda_or_LetIn qsubst_decl qd_name qd_mult qd_sort qd_body qd_type fst snd] in IH |- *.
      exact IH. }
  exact (f_equal fst (H t T s)).
Qed.

Lemma qlift_qapp_spine_tel n k Δt s T σ args :
  List.map (qlift_app_annot n k) (qapp_spine_tel Δt s T σ args) =
  qapp_spine_tel (qlift_telescope n (#|σ| + k) Δt) s
    (qlift n (#|Δt| + #|σ| + k) T) (List.map (qlift n k) σ) (List.map (qlift n k) args).
Proof.
  revert σ args.
  induction Δt as [| [na ρ ds [b|] ty] Δt' IH]; intros σ args.
  - reflexivity.
  - rewrite qlift_telescope_cons. cbn [qapp_spine_tel qlift_decl qd_body option_map length].
    specialize (IH (qsubst σ 0 b :: σ) args).
    cbn [List.map length] in IH.
    rewrite IH. f_equal.
    + f_equal; lia.
    + f_equal.
      change (qsubst σ 0 b) with (qsubst0 σ b).
      rewrite qdistr_lift_subst. reflexivity.
  - rewrite qlift_telescope_cons.
    destruct args as [| a args']; [reflexivity |].
    cbn [qapp_spine_tel qlift_decl qd_body option_map qd_name qd_mult qd_sort qd_type List.map length].
    f_equal.
    + unfold qlift_app_annot; cbn.
      f_equal.
      * rewrite rev_qlift_telescope, qlift_qit_sort_of_prod. reflexivity.
      * change (qsubst σ 0 ty) with (qsubst0 σ ty).
        rewrite qdistr_lift_subst. reflexivity.
      * pose proof (qdistr_lift_subst_rec (qit_mkProd_or_LetIn (List.rev Δt') s T) σ n 1 k) as Hd.
        cbn in Hd. rewrite Hd.
        rewrite qlift_qit_mkProd_or_LetIn, List.length_rev, rev_qlift_telescope.
        f_equal; f_equal; f_equal; lia.
    + specialize (IH (a :: σ) args'). cbn [List.map length] in IH.
      rewrite IH. f_equal; f_equal; lia.
Qed.

Lemma qlift_qapp_spine n k Δ s T args :
  List.map (qlift_app_annot n k) (qapp_spine Δ s T args) =
  qapp_spine (qlift_ctx n k Δ) s (qlift n (#|Δ| + k) T) (List.map (qlift n k) args).
Proof.
  unfold qapp_spine.
  rewrite qlift_ctx_rev.
  pose proof (qlift_qapp_spine_tel n k (List.rev Δ) s T [] args) as H.
  cbn [length List.map] in H.
  rewrite List.length_rev, Nat.add_0_r in H. exact H.
Qed.

Lemma qsubst_qapp_spine_tel sub k Δt s T σ args :
  List.map (qsubst_app_annot sub k) (qapp_spine_tel Δt s T σ args) =
  qapp_spine_tel (qsubst_telescope sub (#|σ| + k) Δt) s
    (qsubst sub (#|Δt| + #|σ| + k) T) (List.map (qsubst sub k) σ) (List.map (qsubst sub k) args).
Proof.
  revert σ args.
  induction Δt as [| [na ρ ds [b|] ty] Δt' IH]; intros σ args.
  - reflexivity.
  - rewrite qsubst_telescope_cons. cbn [qapp_spine_tel qsubst_decl qd_body option_map length].
    specialize (IH (qsubst σ 0 b :: σ) args).
    cbn [List.map length] in IH.
    rewrite IH. f_equal.
    + f_equal; lia.
    + f_equal.
      change (qsubst σ 0 b) with (qsubst0 σ b).
      rewrite qdistr_subst. reflexivity.
  - rewrite qsubst_telescope_cons.
    destruct args as [| a args']; [reflexivity |].
    cbn [qapp_spine_tel qsubst_decl qd_body option_map qd_name qd_mult qd_sort qd_type List.map length].
    f_equal.
    + unfold qsubst_app_annot; cbn.
      f_equal.
      * rewrite rev_qsubst_telescope, qsubst_qit_sort_of_prod. reflexivity.
      * change (qsubst σ 0 ty) with (qsubst0 σ ty).
        rewrite qdistr_subst. reflexivity.
      * pose proof (qdistr_subst_rec (qit_mkProd_or_LetIn (List.rev Δt') s T) σ sub k 1) as Hd.
        cbn in Hd. rewrite Hd.
        rewrite qsubst_qit_mkProd_or_LetIn, List.length_rev, rev_qsubst_telescope.
        f_equal; f_equal; f_equal; lia.
    + specialize (IH (a :: σ) args'). cbn [List.map length] in IH.
      rewrite IH. f_equal; f_equal; lia.
Qed.

Lemma qsubst_qapp_spine sub k Δ s T args :
  List.map (qsubst_app_annot sub k) (qapp_spine Δ s T args) =
  qapp_spine (qsubst_ctx sub k Δ) s (qsubst sub (#|Δ| + k) T) (List.map (qsubst sub k) args).
Proof.
  unfold qapp_spine.
  rewrite qsubst_ctx_rev.
  pose proof (qsubst_qapp_spine_tel sub k (List.rev Δ) s T [] args) as H.
  cbn [length List.map] in H.
  rewrite List.length_rev, Nat.add_0_r in H. exact H.
Qed.

Lemma qlift_qextended_subst n k Δ m :
  List.map (qlift n (qcontext_assumptions Δ + m + k)) (qextended_subst Δ m) =
  qextended_subst (qlift_ctx n k Δ) m.
Proof.
  revert m. induction Δ as [| [na ρ ds [b|] ty] vs IH]; intros m;
    cbn [qextended_subst qlift_ctx List.map qcontext_assumptions qd_body qlift_decl option_map].
  - reflexivity.
  - rewrite <- (IH m). f_equal.
    change (qsubst (qextended_subst vs m) 0) with (qsubst0 (qextended_subst vs m)).
    rewrite qdistr_lift_subst, length_map, !qextended_subst_length, qlift_ctx_assumptions.
    unfold qsubst0. f_equal.
    rewrite (qlift_qlift b n (#|vs| + k) (qcontext_assumptions vs + m) #|vs|); [| lia].
    f_equal; lia.
  - f_equal.
    + apply qlift_rel_lt; lia.
    + replace (S (qcontext_assumptions vs) + m + k)
        with (qcontext_assumptions vs + S m + k) by lia.
      apply IH.
Qed.

Lemma qsubst_qextended_subst sub k Δ m :
  List.map (qsubst sub (qcontext_assumptions Δ + m + k)) (qextended_subst Δ m) =
  qextended_subst (qsubst_ctx sub k Δ) m.
Proof.
  revert m. induction Δ as [| [na ρ ds [b|] ty] vs IH]; intros m;
    cbn [qextended_subst qsubst_ctx List.map qcontext_assumptions qd_body qsubst_decl option_map].
  - reflexivity.
  - rewrite <- (IH m). f_equal.
    change (qsubst (qextended_subst vs m) 0) with (qsubst0 (qextended_subst vs m)).
    rewrite qdistr_subst, length_map, !qextended_subst_length, qsubst_ctx_assumptions.
    unfold qsubst0. f_equal.
    rewrite (qcommut_lift_subst_rec b sub (qcontext_assumptions vs + m) (#|vs| + k) #|vs|); [| lia].
    f_equal; lia.
  - f_equal.
    + apply qsubst_rel_lt; lia.
    + replace (S (qcontext_assumptions vs) + m + k)
        with (qcontext_assumptions vs + S m + k) by lia.
      apply IH.
Qed.

Lemma qlift_qexpand_lets n k Δ t :
  qlift n (qcontext_assumptions Δ + k) (qexpand_lets Δ t) =
  qexpand_lets (qlift_ctx n k Δ) (qlift n (#|Δ| + k) t).
Proof.
  unfold qexpand_lets, qexpand_lets_k.
  change (qsubst (qextended_subst Δ 0) 0) with (qsubst0 (qextended_subst Δ 0)).
  rewrite qdistr_lift_subst, qextended_subst_length, qlift_ctx_assumptions, qlift_ctx_length.
  rewrite <- (Nat.add_0_r (qcontext_assumptions Δ)) at 1.
  rewrite qlift_qextended_subst.
  unfold qsubst0. f_equal. rewrite !Nat.add_0_l.
  rewrite (qlift_qlift t n (#|Δ| + k) (qcontext_assumptions Δ) #|Δ|); [| lia].
  f_equal; lia.
Qed.

Lemma qsubst_qexpand_lets sub k Δ t :
  qsubst sub (qcontext_assumptions Δ + k) (qexpand_lets Δ t) =
  qexpand_lets (qsubst_ctx sub k Δ) (qsubst sub (#|Δ| + k) t).
Proof.
  unfold qexpand_lets, qexpand_lets_k.
  change (qsubst (qextended_subst Δ 0) 0) with (qsubst0 (qextended_subst Δ 0)).
  rewrite qdistr_subst, qextended_subst_length, qsubst_ctx_assumptions, qsubst_ctx_length.
  rewrite <- (Nat.add_0_r (qcontext_assumptions Δ)) at 1.
  rewrite qsubst_qextended_subst.
  unfold qsubst0. f_equal. rewrite !Nat.add_0_l.
  rewrite (qcommut_lift_subst_rec t sub (qcontext_assumptions Δ) (#|Δ| + k) #|Δ|); [| lia].
  f_equal; lia.
Qed.

Lemma qlift_qreln n k l p Γ :
  (forall x, In x l -> qlift n k x = x) ->
  p + #|Γ| <= k ->
  List.map (qlift n k) (qreln l p Γ) = qreln l p Γ.
Proof.
  revert l p. induction Γ as [| [na ρ ds [b|] ty] Γ' IH]; intros l p Hl Hle; cbn in *.
  - induction l as [| x xs IHl]; cbn; [reflexivity |].
    f_equal; [apply Hl; left; reflexivity | apply IHl; intros y Hy; apply Hl; right; exact Hy].
  - apply IH; [exact Hl | lia].
  - apply IH; [| lia].
    intros x [<- | Hin]; [apply qlift_rel_lt; lia | apply Hl; exact Hin].
Qed.

Lemma qsubst_qreln sub k l p Γ :
  (forall x, In x l -> qsubst sub k x = x) ->
  p + #|Γ| <= k ->
  List.map (qsubst sub k) (qreln l p Γ) = qreln l p Γ.
Proof.
  revert l p. induction Γ as [| [na ρ ds [b|] ty] Γ' IH]; intros l p Hl Hle; cbn in *.
  - induction l as [| x xs IHl]; cbn; [reflexivity |].
    f_equal; [apply Hl; left; reflexivity | apply IHl; intros y Hy; apply Hl; right; exact Hy].
  - apply IH; [exact Hl | lia].
  - apply IH; [| lia].
    intros x [<- | Hin]; [apply qsubst_rel_lt; lia | apply Hl; exact Hin].
Qed.

Lemma qlift_qto_extended_list n k Γ :
  #|Γ| <= k ->
  List.map (qlift n k) (qto_extended_list Γ) = qto_extended_list Γ.
Proof.
  intros H. unfold qto_extended_list, qto_extended_list_k.
  apply qlift_qreln; [intros ? [] | lia].
Qed.

Lemma qsubst_qto_extended_list sub k Γ :
  #|Γ| <= k ->
  List.map (qsubst sub k) (qto_extended_list Γ) = qto_extended_list Γ.
Proof.
  intros H. unfold qto_extended_list, qto_extended_list_k.
  apply qsubst_qreln; [intros ? [] | lia].
Qed.

(** Commutation of [qlift] and [qsubst] with [qinst_case_context],
    [qcase_predicate_context], [qcase_branch_context], [qcase_motive],
    [qcase_type], [qcase_branch_type], [qcstr_node_type], and [qiota_red]. *)

Lemma qlift_qinst_case_context n k params puinst pctx :
  closedn_ctx #|params| (forget_ctx pctx) = true ->
  qlift_ctx n k (qinst_case_context params puinst pctx) =
  qinst_case_context (List.map (qlift n k) params) puinst pctx.
Proof.
  intros Hcl. unfold qinst_case_context.
  rewrite qdistr_lift_subst_ctx, List.map_rev, List.length_rev.
  f_equal. apply qlift_ctx_closed.
  rewrite forget_qsubst_instance_ctx, closedn_subst_instance_context.
  eapply closedn_ctx_upwards; [exact Hcl | lia].
Qed.

Lemma qsubst_qinst_case_context sub k params puinst pctx :
  closedn_ctx #|params| (forget_ctx pctx) = true ->
  qsubst_ctx sub k (qinst_case_context params puinst pctx) =
  qinst_case_context (List.map (qsubst sub k) params) puinst pctx.
Proof.
  intros Hcl. unfold qinst_case_context.
  rewrite qdistr_subst_ctx, List.map_rev, List.length_rev.
  f_equal. apply qsubst_ctx_closed.
  rewrite forget_qsubst_instance_ctx, closedn_subst_instance_context.
  eapply closedn_ctx_upwards; [exact Hcl | lia].
Qed.

Lemma qlift_qinst_case_predicate_context n k p :
  closedn_ctx #|p.(qpparams)| (forget_ctx p.(qpcontext)) = true ->
  qlift_ctx n k (qinst_case_predicate_context p) =
  qinst_case_predicate_context (qmap_predicate_k id (qlift n) k p).
Proof.
  apply qlift_qinst_case_context.
Qed.

Lemma qsubst_qinst_case_predicate_context sub k p :
  closedn_ctx #|p.(qpparams)| (forget_ctx p.(qpcontext)) = true ->
  qsubst_ctx sub k (qinst_case_predicate_context p) =
  qinst_case_predicate_context (qmap_predicate_k id (qsubst sub) k p).
Proof.
  apply qsubst_qinst_case_context.
Qed.

Lemma qlift_qinst_case_branch_context n k p br :
  closedn_ctx #|p.(qpparams)| (forget_ctx br.(qb_ctx)) = true ->
  qlift_ctx n k (qinst_case_branch_context p br) =
  qinst_case_branch_context (qmap_predicate_k id (qlift n) k p) (qlift_branch (qlift n) k br).
Proof.
  apply qlift_qinst_case_context.
Qed.

Lemma qsubst_qinst_case_branch_context sub k p br :
  closedn_ctx #|p.(qpparams)| (forget_ctx br.(qb_ctx)) = true ->
  qsubst_ctx sub k (qinst_case_branch_context p br) =
  qinst_case_branch_context (qmap_predicate_k id (qsubst sub) k p) (qlift_branch (qsubst sub) k br).
Proof.
  apply qsubst_qinst_case_context.
Qed.

Lemma qlift_qcase_predicate_context n k ind mdecl idecl qmdecl qidecl p :
  #|p.(qpcontext)| = #|qind_predicate_context ind mdecl idecl qmdecl qidecl| ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qind_predicate_context ind mdecl idecl qmdecl qidecl)) = true ->
  qlift_ctx n k (qcase_predicate_context ind mdecl idecl qmdecl qidecl p) =
  qcase_predicate_context ind mdecl idecl qmdecl qidecl (qmap_predicate_k id (qlift n) k p).
Proof.
  intros Hlen Hcl.
  unfold qcase_predicate_context, qcase_predicate_context_gen, qpre_case_predicate_context_gen.
  cbn [qpparams qpuinst qpcontext id].
  rewrite map2_qset_binder_name_qlift_ctx.
  - f_equal. apply qlift_qinst_case_context. exact Hcl.
  - unfold qforget_types, qinst_case_context.
    rewrite length_map, qsubst_ctx_length, qsubst_instance_ctx_length. exact Hlen.
Qed.

Lemma qsubst_qcase_predicate_context sub k ind mdecl idecl qmdecl qidecl p :
  #|p.(qpcontext)| = #|qind_predicate_context ind mdecl idecl qmdecl qidecl| ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qind_predicate_context ind mdecl idecl qmdecl qidecl)) = true ->
  qsubst_ctx sub k (qcase_predicate_context ind mdecl idecl qmdecl qidecl p) =
  qcase_predicate_context ind mdecl idecl qmdecl qidecl (qmap_predicate_k id (qsubst sub) k p).
Proof.
  intros Hlen Hcl.
  unfold qcase_predicate_context, qcase_predicate_context_gen, qpre_case_predicate_context_gen.
  cbn [qpparams qpuinst qpcontext id].
  rewrite map2_qset_binder_name_qsubst_ctx.
  - f_equal. apply qsubst_qinst_case_context. exact Hcl.
  - unfold qforget_types, qinst_case_context.
    rewrite length_map, qsubst_ctx_length, qsubst_instance_ctx_length. exact Hlen.
Qed.

Lemma qlift_qcase_branch_context n k ind qmdecl qcdecl p bctx :
  #|bctx| = #|qcstr_branch_context ind qmdecl qcdecl| ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qcstr_branch_context ind qmdecl qcdecl)) = true ->
  qlift_ctx n k (qcase_branch_context ind qmdecl p bctx qcdecl) =
  qcase_branch_context ind qmdecl (qmap_predicate_k id (qlift n) k p) bctx qcdecl.
Proof.
  intros Hlen Hcl.
  unfold qcase_branch_context, qcase_branch_context_gen, qpre_case_branch_context_gen.
  cbn [qpparams qpuinst id].
  rewrite map2_qset_binder_name_qlift_ctx.
  - f_equal. apply qlift_qinst_case_context. exact Hcl.
  - unfold qinst_case_context.
    rewrite qsubst_ctx_length, qsubst_instance_ctx_length. exact Hlen.
Qed.

Lemma qsubst_qcase_branch_context sub k ind qmdecl qcdecl p bctx :
  #|bctx| = #|qcstr_branch_context ind qmdecl qcdecl| ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qcstr_branch_context ind qmdecl qcdecl)) = true ->
  qsubst_ctx sub k (qcase_branch_context ind qmdecl p bctx qcdecl) =
  qcase_branch_context ind qmdecl (qmap_predicate_k id (qsubst sub) k p) bctx qcdecl.
Proof.
  intros Hlen Hcl.
  unfold qcase_branch_context, qcase_branch_context_gen, qpre_case_branch_context_gen.
  cbn [qpparams qpuinst id].
  rewrite map2_qset_binder_name_qsubst_ctx.
  - f_equal. apply qsubst_qinst_case_context. exact Hcl.
  - unfold qinst_case_context.
    rewrite qsubst_ctx_length, qsubst_instance_ctx_length. exact Hlen.
Qed.

Lemma qcase_predicate_context_length ind mdecl idecl qmdecl qidecl p :
  #|p.(qpcontext)| = #|qind_predicate_context ind mdecl idecl qmdecl qidecl| ->
  #|qcase_predicate_context ind mdecl idecl qmdecl qidecl p| = #|p.(qpcontext)|.
Proof.
  intros Hlen.
  unfold qcase_predicate_context, qcase_predicate_context_gen, qpre_case_predicate_context_gen,
         qforget_types, qinst_case_context.
  rewrite map2_length; [rewrite length_map; reflexivity |].
  rewrite length_map, qsubst_ctx_length, qsubst_instance_ctx_length. exact Hlen.
Qed.

Lemma qlift_qcase_motive n k ind mdecl idecl qmdecl qidecl p :
  #|p.(qpcontext)| = #|qind_predicate_context ind mdecl idecl qmdecl qidecl| ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qind_predicate_context ind mdecl idecl qmdecl qidecl)) = true ->
  qlift n k (qcase_motive (qcase_predicate_context ind mdecl idecl qmdecl qidecl p) p) =
  qcase_motive
    (qcase_predicate_context ind mdecl idecl qmdecl qidecl (qmap_predicate_k id (qlift n) k p))
    (qmap_predicate_k id (qlift n) k p).
Proof.
  intros Hlen Hcl.
  unfold qcase_motive.
  rewrite qlift_qit_mkLambda_or_LetIn,
          (qlift_qcase_predicate_context n k ind mdecl idecl qmdecl qidecl p Hlen Hcl),
          (qcase_predicate_context_length ind mdecl idecl qmdecl qidecl p Hlen).
  reflexivity.
Qed.

Lemma qsubst_qcase_motive sub k ind mdecl idecl qmdecl qidecl p :
  #|p.(qpcontext)| = #|qind_predicate_context ind mdecl idecl qmdecl qidecl| ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qind_predicate_context ind mdecl idecl qmdecl qidecl)) = true ->
  qsubst sub k (qcase_motive (qcase_predicate_context ind mdecl idecl qmdecl qidecl p) p) =
  qcase_motive
    (qcase_predicate_context ind mdecl idecl qmdecl qidecl (qmap_predicate_k id (qsubst sub) k p))
    (qmap_predicate_k id (qsubst sub) k p).
Proof.
  intros Hlen Hcl.
  unfold qcase_motive.
  rewrite qsubst_qit_mkLambda_or_LetIn,
          (qsubst_qcase_predicate_context sub k ind mdecl idecl qmdecl qidecl p Hlen Hcl),
          (qcase_predicate_context_length ind mdecl idecl qmdecl qidecl p Hlen).
  reflexivity.
Qed.

Lemma qlift_qcase_type n k ind mdecl idecl qmdecl qidecl p indices c :
  #|p.(qpcontext)| = #|qind_predicate_context ind mdecl idecl qmdecl qidecl| ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qind_predicate_context ind mdecl idecl qmdecl qidecl)) = true ->
  qlift n k (qcase_type (qcase_predicate_context ind mdecl idecl qmdecl qidecl p) p indices c) =
  qcase_type
    (qcase_predicate_context ind mdecl idecl qmdecl qidecl (qmap_predicate_k id (qlift n) k p))
    (qmap_predicate_k id (qlift n) k p) (List.map (qlift n k) indices) (qlift n k c).
Proof.
  intros Hlen Hcl.
  unfold qcase_type.
  rewrite qlift_qmkApps, qlift_qapp_spine, map_app. cbn [List.map qlift qpsort qmap_predicate_k].
  rewrite (qlift_qcase_motive n k ind mdecl idecl qmdecl qidecl p Hlen Hcl),
          (qlift_qcase_predicate_context n k ind mdecl idecl qmdecl qidecl p Hlen Hcl).
  reflexivity.
Qed.

Lemma qsubst_qcase_type sub k ind mdecl idecl qmdecl qidecl p indices c :
  #|p.(qpcontext)| = #|qind_predicate_context ind mdecl idecl qmdecl qidecl| ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qind_predicate_context ind mdecl idecl qmdecl qidecl)) = true ->
  qsubst sub k (qcase_type (qcase_predicate_context ind mdecl idecl qmdecl qidecl p) p indices c) =
  qcase_type
    (qcase_predicate_context ind mdecl idecl qmdecl qidecl (qmap_predicate_k id (qsubst sub) k p))
    (qmap_predicate_k id (qsubst sub) k p) (List.map (qsubst sub k) indices) (qsubst sub k c).
Proof.
  intros Hlen Hcl.
  unfold qcase_type.
  rewrite qsubst_qmkApps, qsubst_qapp_spine, map_app. cbn [List.map qsubst qpsort qmap_predicate_k].
  rewrite (qsubst_qcase_motive sub k ind mdecl idecl qmdecl qidecl p Hlen Hcl),
          (qsubst_qcase_predicate_context sub k ind mdecl idecl qmdecl qidecl p Hlen Hcl).
  reflexivity.
Qed.

Lemma qlift_qcase_branch_type n k ind mdecl idecl qmdecl qidecl p br i qcdecl :
  let qpredctx := qcase_predicate_context ind mdecl idecl qmdecl qidecl p in
  let qptm := qcase_motive qpredctx p in
  let p' := qmap_predicate_k id (qlift n) k p in
  let qpredctx' := qcase_predicate_context ind mdecl idecl qmdecl qidecl p' in
  let qptm' := qcase_motive qpredctx' p' in
  #|p.(qpcontext)| = #|qind_predicate_context ind mdecl idecl qmdecl qidecl| ->
  #|br.(qb_ctx)| = #|qcstr_branch_context ind qmdecl qcdecl| ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qind_predicate_context ind mdecl idecl qmdecl qidecl)) = true ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qcstr_branch_context ind qmdecl qcdecl)) = true ->
  forallb (fun t => closedn (#|qcdecl.(qcstr_args)| + #|p.(qpparams)|)
    (forget (qexpand_lets_k (qsubst_instance_ctx p.(qpuinst) qmdecl.(qind_params)) #|qcdecl.(qcstr_args)|
               (qsubst_instance p.(qpuinst) t)))) qcdecl.(qcstr_indices) = true ->
  let brctxty := qcase_branch_type ind mdecl idecl qmdecl qidecl p br qptm i qcdecl in
  (qlift_ctx n k brctxty.1, qlift n (#|qcdecl.(qcstr_args)| + k) brctxty.2) =
  qcase_branch_type ind mdecl idecl qmdecl qidecl p' (qlift_branch (qlift n) k br) qptm' i qcdecl.
Proof.
  intros qpredctx qptm p' qpredctx' qptm' Hplen Hblen Hpcl Hbcl Hicl brctxty.
  unfold brctxty, qcase_branch_type, qcase_branch_type_gen. cbn [fst snd].
  f_equal.
  - apply qlift_qcase_branch_context; [unfold qforget_types; rewrite length_map; exact Hblen | exact Hbcl].
  - rewrite qlift_qmkApps, qlift_qapp_spine, map_app. unfold p'. cbn [List.map qlift qmap_predicate_k qpparams qpuinst qpsort qpcontext id].
    f_equal.
    + unfold qlift0.
      replace (#|qcstr_args qcdecl| + k) with (k + #|qcstr_args qcdecl|) by lia.
      rewrite <- (qlift_qlift qptm n k #|qcstr_args qcdecl| 0); [| lia].
      f_equal. unfold qptm, qptm', qpredctx, qpredctx', p'.
      apply qlift_qcase_motive; assumption.
    + f_equal.
      * replace (#|qcstr_args qcdecl| + k) with (k + #|qcstr_args qcdecl|) by lia.
        rewrite <- qlift_ctx_qlift_ctx; [| lia].
        f_equal.
        change (qcase_predicate_context_gen ind mdecl idecl qmdecl qidecl p.(qpparams) p.(qpuinst) (qforget_types p.(qpcontext)))
          with (qcase_predicate_context ind mdecl idecl qmdecl qidecl p).
        rewrite (qlift_qcase_predicate_context n k ind mdecl idecl qmdecl qidecl p Hplen Hpcl).
        reflexivity.
      * f_equal.
        -- rewrite !map_map.
           eapply forallb_All in Hicl.
           clear -Hicl. induction Hicl as [| x xs Hx Hrest IH]; cbn; [reflexivity |].
           f_equal; [| exact IH].
           rewrite (qdistr_lift_subst_rec _ (List.rev p.(qpparams)) n #|qcstr_args qcdecl| k).
           rewrite List.map_rev, List.length_rev. f_equal.
           apply qlift_closed. eapply closed_upwards; [exact Hx | lia].
        -- f_equal. f_equal. rewrite map_app. f_equal.
           ++ rewrite !map_map. apply map_ext. intro x.
              unfold qlift0.
              replace (#|qcstr_args qcdecl| + k) with (k + #|qcstr_args qcdecl|) by lia.
              rewrite <- (qlift_qlift x n k #|qcstr_args qcdecl| 0); [| lia].
              reflexivity.
           ++ apply qlift_qto_extended_list. lia.
Qed.

Lemma qsubst_qcase_branch_type sub k ind mdecl idecl qmdecl qidecl p br i qcdecl :
  let qpredctx := qcase_predicate_context ind mdecl idecl qmdecl qidecl p in
  let qptm := qcase_motive qpredctx p in
  let p' := qmap_predicate_k id (qsubst sub) k p in
  let qpredctx' := qcase_predicate_context ind mdecl idecl qmdecl qidecl p' in
  let qptm' := qcase_motive qpredctx' p' in
  #|p.(qpcontext)| = #|qind_predicate_context ind mdecl idecl qmdecl qidecl| ->
  #|br.(qb_ctx)| = #|qcstr_branch_context ind qmdecl qcdecl| ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qind_predicate_context ind mdecl idecl qmdecl qidecl)) = true ->
  closedn_ctx #|p.(qpparams)| (forget_ctx (qcstr_branch_context ind qmdecl qcdecl)) = true ->
  forallb (fun t => closedn (#|qcdecl.(qcstr_args)| + #|p.(qpparams)|)
    (forget (qexpand_lets_k (qsubst_instance_ctx p.(qpuinst) qmdecl.(qind_params)) #|qcdecl.(qcstr_args)|
               (qsubst_instance p.(qpuinst) t)))) qcdecl.(qcstr_indices) = true ->
  let brctxty := qcase_branch_type ind mdecl idecl qmdecl qidecl p br qptm i qcdecl in
  (qsubst_ctx sub k brctxty.1, qsubst sub (#|qcdecl.(qcstr_args)| + k) brctxty.2) =
  qcase_branch_type ind mdecl idecl qmdecl qidecl p' (qlift_branch (qsubst sub) k br) qptm' i qcdecl.
Proof.
  intros qpredctx qptm p' qpredctx' qptm' Hplen Hblen Hpcl Hbcl Hicl brctxty.
  unfold brctxty, qcase_branch_type, qcase_branch_type_gen. cbn [fst snd].
  f_equal.
  - apply qsubst_qcase_branch_context; [unfold qforget_types; rewrite length_map; exact Hblen | exact Hbcl].
  - rewrite qsubst_qmkApps, qsubst_qapp_spine, map_app. unfold p'. cbn [List.map qsubst qmap_predicate_k qpparams qpuinst qpsort qpcontext id].
    f_equal.
    + unfold qlift0.
      replace (#|qcstr_args qcdecl| + k) with (k + #|qcstr_args qcdecl|) by lia.
      rewrite <- (qcommut_lift_subst_rec qptm sub #|qcstr_args qcdecl| k 0); [| lia].
      f_equal. unfold qptm, qptm', qpredctx, qpredctx', p'.
      apply qsubst_qcase_motive; assumption.
    + f_equal.
      * replace (#|qcstr_args qcdecl| + k) with (k + #|qcstr_args qcdecl|) by lia.
        rewrite <- qcommut_lift_subst_ctx; [| lia].
        f_equal.
        change (qcase_predicate_context_gen ind mdecl idecl qmdecl qidecl p.(qpparams) p.(qpuinst) (qforget_types p.(qpcontext)))
          with (qcase_predicate_context ind mdecl idecl qmdecl qidecl p).
        rewrite (qsubst_qcase_predicate_context sub k ind mdecl idecl qmdecl qidecl p Hplen Hpcl).
        reflexivity.
      * f_equal.
        -- rewrite !map_map.
           eapply forallb_All in Hicl.
           clear -Hicl. induction Hicl as [| x xs Hx Hrest IH]; cbn; [reflexivity |].
           f_equal; [| exact IH].
           rewrite (qdistr_subst_rec _ (List.rev p.(qpparams)) sub k #|qcstr_args qcdecl|).
           rewrite List.map_rev, List.length_rev. f_equal.
           apply qsubst_closed. eapply closed_upwards; [exact Hx | lia].
        -- f_equal. f_equal. rewrite map_app. f_equal.
           ++ rewrite !map_map. apply map_ext. intro x.
              unfold qlift0.
              replace (#|qcstr_args qcdecl| + k) with (k + #|qcstr_args qcdecl|) by lia.
              rewrite <- (qcommut_lift_subst_rec x sub #|qcstr_args qcdecl| k 0); [| lia].
              reflexivity.
           ++ apply qsubst_qto_extended_list. lia.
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

Lemma qlift_qiota_red n k npar p args br :
  closedn_ctx #|p.(qpparams)| (forget_ctx br.(qb_ctx)) = true ->
  #|args| = (npar + qcontext_assumptions br.(qb_ctx))%nat ->
  qlift n k (qiota_red npar p args br) =
  qiota_red npar (qmap_predicate_k id (qlift n) k p) (List.map (qlift n k) args) (qlift_branch (qlift n) k br).
Proof.
  intros Hcl Hlen.
  unfold qiota_red, qlift_branch; cbn.
  rewrite qdistr_lift_subst, List.length_rev, length_skipn, Hlen.
  replace (npar + qcontext_assumptions br.(qb_ctx) - npar)
    with (qcontext_assumptions (qinst_case_branch_context p br)).
  - rewrite qlift_qexpand_lets, (qlift_qinst_case_branch_context n k p br Hcl).
    unfold qinst_case_branch_context, qinst_case_context.
    rewrite qsubst_ctx_length, qsubst_instance_ctx_length, List.map_rev, skipn_map.
    reflexivity.
  - unfold qinst_case_branch_context, qinst_case_context.
    rewrite qsubst_ctx_assumptions, qsubst_instance_ctx_assumptions. lia.
Qed.

Lemma qsubst_qiota_red sub k npar p args br :
  closedn_ctx #|p.(qpparams)| (forget_ctx br.(qb_ctx)) = true ->
  #|args| = (npar + qcontext_assumptions br.(qb_ctx))%nat ->
  qsubst sub k (qiota_red npar p args br) =
  qiota_red npar (qmap_predicate_k id (qsubst sub) k p) (List.map (qsubst sub k) args) (qlift_branch (qsubst sub) k br).
Proof.
  intros Hcl Hlen.
  unfold qiota_red, qlift_branch; cbn.
  rewrite qdistr_subst, List.length_rev, length_skipn, Hlen.
  replace (npar + qcontext_assumptions br.(qb_ctx) - npar)
    with (qcontext_assumptions (qinst_case_branch_context p br)).
  - rewrite qsubst_qexpand_lets, (qsubst_qinst_case_branch_context sub k p br Hcl).
    unfold qinst_case_branch_context, qinst_case_context.
    rewrite qsubst_ctx_length, qsubst_instance_ctx_length, List.map_rev, skipn_map.
    reflexivity.
  - unfold qinst_case_branch_context, qinst_case_context.
    rewrite qsubst_ctx_assumptions, qsubst_instance_ctx_assumptions. lia.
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
  unfold forget_decl, forget_decl_gen. congruence.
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

Lemma qctx_inst_ctx_mono {P : mult -> qcontext -> qterm -> qterm -> Type} {Γ Γ' σ args Δ} :
  qctx_inst P Γ σ args Δ ->
  (forall m x T, P m Γ x T -> P m Γ' x T) ->
  qctx_inst P Γ' σ args Δ.
Proof.
  intros H Himpl.
  induction H as [| na ρ s t i inst Δ Hi Hrest IH | na ρ s b t inst Δ Hrest IH].
  - constructor.
  - apply qctx_inst_ass; [exact (Himpl _ _ _ Hi) | exact IH].
  - apply qctx_inst_def; exact IH.
Defined.

Lemma qconv_ctx_inst_ctx_mono {R : qcontext -> qterm -> qterm -> qterm -> Type} {Γ Γ' args args' Δ} :
  qconv_ctx_inst R Γ args args' Δ ->
  (forall x y T, R Γ x y T -> R Γ' x y T) ->
  qconv_ctx_inst R Γ' args args' Δ.
Proof.
  intros H Himpl.
  induction H as [| na ρ s t i i' inst inst' Δ Hi Hrest IH | na ρ s b t inst inst' Δ Hrest IH].
  - constructor.
  - apply qconv_ctx_inst_ass; [exact (Himpl _ _ _ Hi) | exact IH].
  - apply qconv_ctx_inst_def; exact IH.
Defined.

Section CtxMono.
  Context `{cf : checker_flags} {gc : GuardChecker}.
  Local Abbreviation qconv := (qconv0 qtyping).

  Lemma qcase_side_conditions_ctx_mono {Σ Μ Γ Γ' ci p ps mdecl idecl qmdecl qidecl indices qpredctx}
    (IHty : forall Γ0 σ0 t0 T0, qtyping Σ Μ Γ0 σ0 t0 T0 -> forall Γ0', qctx_mult_le Γ0 Γ0' -> qtyping Σ Μ Γ0' σ0 t0 T0) :
    qctx_mult_le Γ Γ' ->
    qcase_side_conditions qtyping Σ Μ Γ ci p ps mdecl idecl qmdecl qidecl indices qpredctx ->
    qcase_side_conditions qtyping Σ Μ Γ' ci p ps mdecl idecl qmdecl qidecl indices qpredctx.
  Proof.
    intros Hle [Hnpars [Hwfpred [Hcons [Hwfpctx [Hconvpctx [Halim [Hrel [Hindinst [Hncof [Hnoeta [Hindeq Hsorteq]]]]]]]]]]].
    pose proof (Hfg := qctx_mult_le_forget _ _ Hle).
    repeat (split; try assumption).
    - rewrite forget_ctx_app, <- Hfg, <- forget_ctx_app. exact Hwfpctx.
    - eapply qctx_inst_ctx_mono; [exact Hindinst |].
      intros m x T Hx. exact (IHty _ _ _ _ Hx _ Hle).
  Defined.

  Lemma qcase_branch_typing_ctx_mono {Σ Μ Γ Γ' σ_br ci p ps mdecl idecl qmdecl qidecl qptm brs}
    (IHty : forall Γ0 σ0 t0 T0, qtyping Σ Μ Γ0 σ0 t0 T0 -> forall Γ0', qctx_mult_le Γ0 Γ0' -> qtyping Σ Μ Γ0' σ0 t0 T0) :
    qctx_mult_le Γ Γ' ->
    qcase_branch_typing qtyping Σ Μ Γ σ_br ci p ps mdecl idecl qmdecl qidecl qptm brs ->
    qcase_branch_typing qtyping Σ Μ Γ' σ_br ci p ps mdecl idecl qmdecl qidecl qptm brs.
  Proof.
    intros Hle [Hwfbrs Hbrs].
    pose proof (Hfg := qctx_mult_le_forget _ _ Hle).
    split; [exact Hwfbrs |].
    clear -IHty Hle Hfg Hbrs.
    induction Hbrs as [| i qcd br qcds brs' [Heq [Hwf_b [Hbody Hty_b]]] Hrest IH];
      constructor; [| exact IH].
    split; [exact Heq |].
    split; [rewrite forget_ctx_app, <- Hfg, <- forget_ctx_app; exact Hwf_b |].
    split.
    - exact (IHty _ _ _ _ Hbody _ (qctx_mult_le_app _ _ _ _ (qctx_mult_le_refl _) Hle)).
    - exact (IHty _ _ _ _ Hty_b _ (qctx_mult_le_app _ _ _ _ (qctx_mult_le_refl _) Hle)).
  Defined.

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
    | i u u' args args' mdecl idecl qmdecl qidecl Hwf Hdi Hu Hu' Hcmp Hargs
    | i k u u' args args' mdecl idecl cdecl qmdecl qidecl qcdecl Hwf Hdc Hu Hu' Hcmp Hargs
    | na na' ρ a a' b b' s1 s1' s2 s2' Hna Hs1 Hwfs1 Hs2 Hwfs2 Ha Hrel Hca Hcb
    | na na' ρ ty ty' codom codom' s s' s2 s2' t t' Hna Hs Hwfs Hs2 Hwfs2 Hty Hrel Hcty Hcc Hct
    | na na' ρ t t' ty ty' codom codom' s s' s2 s2' u u' Hna Hs Hwfs Hs2 Hwfs2 Ht Hty Hrel Hct Hcty Hcc Hcu
    | na na' ρ t t' u u' A A' B B' sA sA' sB sB' Hna HsA HwfsA HsB HwfsB HA Hrel HcA HcB Hct Hcu
    | ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl qmdecl qidecl
        qpredctx qptm qpredctx' qptm'
        Hdi Hps Hpret Hside Hbrty Hres Hpret' Hside' Hbrty' Htel Hcmp Hpctx Hcret Hcc Hcbrs Hright
    | p c c' u u' mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args args' fm s s'
        Hdp Hfm Hs Hwfs Hcmp Hu Hu' Hlen Hsty Hpars Hcc Heqs
    | na ρ A t a B sA sB na' A' B' sA' sB' HA Hrel HB Ht Ha Hlam
    | na ρ A t a B sA sB Ha HA Hrel Ht HB
    | i body decl Hwf Hnth Hbody
    | c decl body qbody qT u Hdecl Hcst Hft Hbd Hqbd Hfb
    | ci mdecl idecl cdecl qmdecl qidecl qcdecl c u args p ps brs br indices qpredctx qptm
        Hdc Hcmp Hrel Hc Hirr Hargs Hnode Hpret Hside Hbrs Hcty Hbr Hlen
    | p u pars fm s mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args u' arg T
        Hp Harg Hnth Hdp Hargs Hnode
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
        intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy _ Hle).
    - eapply qconv_Construct; try eassumption.
      + rewrite <- Hfg; exact Hwf.
      + eapply qconv_ctx_inst_ctx_mono; [exact Hargs |].
        intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy _ Hle).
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
    - (* qconv_Case *)
      eapply qconv_Case with (typs := typs); try eassumption.
      + exact (IHty _ _ _ _ Hpret _ (qctx_mult_le_app _ _ _ _ (qctx_mult_le_refl _) Hle)).
      + exact (qcase_side_conditions_ctx_mono IHty Hle Hside).
      + exact (qcase_branch_typing_ctx_mono IHty Hle Hbrty).
      + exact (IHty _ _ _ _ Hres _ Hle).
      + exact (IHty _ _ _ _ Hpret' _ (qctx_mult_le_app _ _ _ _ (qctx_mult_le_refl _) Hle)).
      + exact (qcase_side_conditions_ctx_mono IHty Hle Hside').
      + exact (qcase_branch_typing_ctx_mono IHty Hle Hbrty').
      + eapply qconv_ctx_inst_ctx_mono; [exact Htel |].
        intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy _ Hle).
      + exact (IHc _ _ _ _ Hcret _ (qctx_mult_le_app _ _ _ _ (qctx_mult_le_refl _) Hle)).
      + exact (IHc _ _ _ _ Hcc _ Hle).
      + clear -IHc Hle Hcbrs.
        induction Hcbrs as [| br br' ty brs0 brs0' typs0 [Hbctx Hbbod] Hrest IH];
          constructor; [| exact IH].
        split; [exact Hbctx |].
        exact (IHc _ _ _ _ Hbbod _ (qctx_mult_le_app _ _ _ _ (qctx_mult_le_refl _) Hle)).
      + exact (IHty _ _ _ _ Hright _ Hle).
    - (* qconv_Proj *)
      eapply qconv_Proj; try eassumption.
      + exact (IHty _ _ _ _ Hsty _ Hle).
      + eapply qconv_ctx_inst_ctx_mono; [exact Hpars |].
        intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy _ Hle).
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
    - (* qconv_Iota *)
      eapply qconv_Iota; try eassumption.
      + exact (IHty _ _ _ _ Hc _ Hle).
      + rewrite <- Hfg; exact Hirr.
      + eapply qctx_inst_ctx_mono; [exact Hargs |].
        intros m x T Hx. exact (IHty _ _ _ _ Hx _ Hle).
      + exact (IHty _ _ _ _ Hpret _ (qctx_mult_le_app _ _ _ _ (qctx_mult_le_refl _) Hle)).
      + exact (qcase_side_conditions_ctx_mono IHty Hle Hside).
      + exact (qcase_branch_typing_ctx_mono IHty Hle Hbrs).
      + exact (IHty _ _ _ _ Hcty _ Hle).
    - (* qconv_Proj_red *)
      eapply qconv_Proj_red; try eassumption.
      + exact (IHty _ _ _ _ Hp _ Hle).
      + exact (IHty _ _ _ _ Harg _ Hle).
      + eapply qctx_inst_ctx_mono; [exact Hargs |].
        intros m x T0 Hx. exact (IHty _ _ _ _ Hx _ Hle).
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
    | Γ σ ind u args mdecl idecl qmdecl qidecl Hwf Hdi Hinst Hargs
    | Γ σ ind i u args mdecl idecl cdecl qmdecl qidecl qcdecl Hwf Hdc Hinst ind_sort_u Hargs
    | Γ σ ci p c brs indices ps mdecl idecl qmdecl qidecl qpredctx qptm ind_sort_u
        Hdi Hpret Hc Hside Hbrs Hcty
    | Γ σ p c u mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args fm s
        Hdp Hinst Hfm Hml Hc Hlen Hpars Hsty Heqs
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
        intros m x T Hx. exact (IH _ _ _ _ Hx _ Hle).
    - eapply qtype_Construct; try eassumption.
      + rewrite <- Hfg; exact Hwf.
      + eapply qctx_inst_ctx_mono; [exact Hargs |].
        intros m x T Hx. exact (IH _ _ _ _ Hx _ Hle).
    - eapply qtype_Case; try eassumption.
      + exact (IH _ _ _ _ Hpret _ (qctx_mult_le_app _ _ _ _ (qctx_mult_le_refl _) Hle)).
      + exact (IH _ _ _ _ Hc _ Hle).
      + exact (qcase_side_conditions_ctx_mono IH Hle Hside).
      + exact (qcase_branch_typing_ctx_mono IH Hle Hbrs).
      + exact (IH _ _ _ _ Hcty _ Hle).
    - eapply qtype_Proj; try eassumption.
      + exact (IH _ _ _ _ Hc _ Hle).
      + eapply qctx_inst_ctx_mono; [exact Hpars |].
        intros m x T Hx. exact (IH _ _ _ _ Hx _ Hle).
      + exact (IH _ _ _ _ Hsty _ Hle).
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
(** * Section 3: Closedness Helpers & QTT Weakening                          *)
(* ========================================================================= *)

Lemma qctx_inst_length {P : mult -> qcontext -> qterm -> qterm -> Type} {Γ σ args Δ} :
  qctx_inst P Γ σ args Δ ->
  #|args| = qcontext_assumptions Δ.
Proof.
  induction 1 as [| na ρ s t i inst Δ Hi Hrest IH | na ρ s b t inst Δ Hrest IH]; cbn.
  - reflexivity.
  - rewrite qcontext_assumptions_qsubst_telescope in IH. f_equal. exact IH.
  - rewrite qcontext_assumptions_qsubst_telescope in IH. exact IH.
Qed.

Lemma qconv_ctx_inst_length {R : qcontext -> qterm -> qterm -> qterm -> Type} {Γ args args' Δ} :
  qconv_ctx_inst R Γ args args' Δ ->
  #|args| = qcontext_assumptions Δ /\ #|args'| = qcontext_assumptions Δ.
Proof.
  induction 1 as [| na ρ s t i i' inst inst' Δ Hi Hrest [IH1 IH2] | na ρ s b t inst inst' Δ Hrest [IH1 IH2]]; cbn.
  - split; reflexivity.
  - rewrite qcontext_assumptions_qsubst_telescope in IH1, IH2. split; f_equal; assumption.
  - rewrite qcontext_assumptions_qsubst_telescope in IH1, IH2. split; assumption.
Qed.

Lemma qctx_inst_qlift {P Q : mult -> qcontext -> qterm -> qterm -> Type} {Γ Γ' σ n k args Δ} :
  qctx_inst P Γ σ args Δ ->
  (forall m x T, P m Γ x T -> Q m Γ' (qlift n k x) (qlift n k T)) ->
  qctx_inst Q Γ' σ (List.map (qlift n k) args) (qlift_telescope n k Δ).
Proof.
  intros H Himpl.
  induction H as [| na ρ s t i inst Δ Hi Hrest IH | na ρ s b t inst Δ Hrest IH].
  - cbn. constructor.
  - rewrite qlift_telescope_cons. cbn [List.map qlift_decl qvass qd_name qd_mult qd_sort qd_body qd_type option_map].
    apply qctx_inst_ass.
    + exact (Himpl _ _ _ Hi).
    + rewrite <- qlift_subst_telescope. exact IH.
  - rewrite qlift_telescope_cons. cbn [qlift_decl qvdef qd_name qd_mult qd_sort qd_body qd_type option_map].
    apply qctx_inst_def.
    rewrite <- qlift_subst_telescope. exact IH.
Defined.

Lemma qconv_ctx_inst_qlift {R S : qcontext -> qterm -> qterm -> qterm -> Type} {Γ Γ' n k args args' Δ} :
  qconv_ctx_inst R Γ args args' Δ ->
  (forall x y T, R Γ x y T -> S Γ' (qlift n k x) (qlift n k y) (qlift n k T)) ->
  qconv_ctx_inst S Γ' (List.map (qlift n k) args) (List.map (qlift n k) args') (qlift_telescope n k Δ).
Proof.
  intros H Himpl.
  induction H as [| na ρ s t i i' inst inst' Δ Hi Hrest IH | na ρ s b t inst inst' Δ Hrest IH].
  - cbn. constructor.
  - rewrite qlift_telescope_cons. cbn [List.map qlift_decl qvass qd_name qd_mult qd_sort qd_body qd_type option_map].
    apply qconv_ctx_inst_ass.
    + exact (Himpl _ _ _ Hi).
    + rewrite <- qlift_subst_telescope. exact IH.
  - rewrite qlift_telescope_cons. cbn [qlift_decl qvdef qd_name qd_mult qd_sort qd_body qd_type option_map].
    apply qconv_ctx_inst_def.
    rewrite <- qlift_subst_telescope. exact IH.
Defined.

Lemma qctx_inst_qsubst {P Q : mult -> qcontext -> qterm -> qterm -> Type} {Γ Γ' σ sub k args Δ} :
  qctx_inst P Γ σ args Δ ->
  (forall m x T, P m Γ x T -> Q m Γ' (qsubst sub k x) (qsubst sub k T)) ->
  qctx_inst Q Γ' σ (List.map (qsubst sub k) args) (qsubst_telescope sub k Δ).
Proof.
  intros H Himpl.
  induction H as [| na ρ s t i inst Δ Hi Hrest IH | na ρ s b t inst Δ Hrest IH].
  - cbn. constructor.
  - rewrite qsubst_telescope_cons. cbn [List.map qsubst_decl qvass qd_name qd_mult qd_sort qd_body qd_type option_map].
    apply qctx_inst_ass.
    + exact (Himpl _ _ _ Hi).
    + rewrite <- qsubst_subst_telescope. exact IH.
  - rewrite qsubst_telescope_cons. cbn [qsubst_decl qvdef qd_name qd_mult qd_sort qd_body qd_type option_map].
    apply qctx_inst_def.
    rewrite <- qsubst_subst_telescope. exact IH.
Defined.

Lemma qconv_ctx_inst_qsubst {R S : qcontext -> qterm -> qterm -> qterm -> Type} {Γ Γ' sub k args args' Δ} :
  qconv_ctx_inst R Γ args args' Δ ->
  (forall x y T, R Γ x y T -> S Γ' (qsubst sub k x) (qsubst sub k y) (qsubst sub k T)) ->
  qconv_ctx_inst S Γ' (List.map (qsubst sub k) args) (List.map (qsubst sub k) args') (qsubst_telescope sub k Δ).
Proof.
  intros H Himpl.
  induction H as [| na ρ s t i i' inst inst' Δ Hi Hrest IH | na ρ s b t inst inst' Δ Hrest IH].
  - cbn. constructor.
  - rewrite qsubst_telescope_cons. cbn [List.map qsubst_decl qvass qd_name qd_mult qd_sort qd_body qd_type option_map].
    apply qconv_ctx_inst_ass.
    + exact (Himpl _ _ _ Hi).
    + rewrite <- qsubst_subst_telescope. exact IH.
  - rewrite qsubst_telescope_cons. cbn [qsubst_decl qvdef qd_name qd_mult qd_sort qd_body qd_type option_map].
    apply qconv_ctx_inst_def.
    rewrite <- qsubst_subst_telescope. exact IH.
Defined.

Lemma qeq_context_upto_names_closedn_ctx {Γ Δ k} :
  qeq_context_upto_names Γ Δ ->
  closedn_ctx k (forget_ctx Γ) = closedn_ctx k (forget_ctx Δ).
Proof.
  induction 1 as [| d1 d2 Γ' Δ' Hd Hrest IH]; [reflexivity |].
  rewrite !forget_ctx_cons. cbn [closedn_ctx].
  rewrite IH, !forget_ctx_length, (qeq_context_upto_names_length Hrest).
  f_equal. destruct Hd; reflexivity.
Qed.

Lemma qdeclared_inductive_nth_qctor {Σ Μ ind mdecl idecl qmdecl qidecl i qcdecl} :
  qdeclared_inductive Σ Μ ind mdecl idecl qmdecl qidecl ->
  nth_error qidecl.(qind_ctors) i = Some qcdecl ->
  { cdecl & qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl }.
Proof.
  intros Hdi Hnth.
  destruct (All2_nth_error_Some _ _ Hdi.(qdi_ctors_forget) Hnth) as [cdecl [Hcdecl [Hargs Hind]]].
  exists cdecl.
  exact (Build_qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl
           Hdi Hcdecl Hnth Hargs Hind).
Qed.

Section QClosedness.
  Context `{cf : checker_flags} {gc : GuardChecker} {positivity_criterion : PositivityCriterion}.

  Lemma qind_params_closed {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ ind mdecl idecl qmdecl qidecl u} :
    qdeclared_inductive Σ Μ ind mdecl idecl qmdecl qidecl ->
    closed_ctx (forget_ctx (qsubst_instance_ctx u qmdecl.(qind_params))) = true.
  Proof.
    intros Hdi.
    rewrite forget_qsubst_instance_ctx, closedn_subst_instance_context, Hdi.(qdi_params_forget).
    exact (declared_inductive_closed_params Hdi.(qdi_pcuic)).
  Qed.

  Lemma qind_telescope_closed {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ ind mdecl idecl qmdecl qidecl u} :
    qdeclared_inductive Σ Μ ind mdecl idecl qmdecl qidecl ->
    closed_ctx (forget_ctx (qind_telescope qmdecl qidecl u)) = true.
  Proof.
    intros Hdi.
    rewrite (forget_qind_telescope _ _ _ _ _ Hdi.(qdi_params_forget) Hdi.(qdi_indices_forget)).
    unfold ind_telescope. rewrite closedn_subst_instance_context.
    exact (declared_inductive_closed_pars_indices Hdi.(qdi_pcuic)).
  Qed.

  Lemma qcstr_telescope_closed {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ ind i mdecl idecl cdecl qmdecl qidecl qcdecl u} :
    qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    closed_ctx (forget_ctx (qcstr_telescope ind qmdecl qcdecl u)) = true.
  Proof.
    intros Hdc.
    unfold qcstr_telescope.
    rewrite forget_ctx_app, !forget_qsubst_instance_ctx,
            Hdc.(qdc_args_forget), Hdc.(qdc_ind).(qdi_params_forget).
    change (cdecl.(cstr_args)@[u] ++ mdecl.(ind_params)@[u])
      with (mdecl.(ind_params)@[u] ,,, cdecl.(cstr_args)@[u]).
    rewrite closedn_ctx_app, !closedn_subst_instance_context.
    apply andb_and. split.
    - exact (declared_inductive_closed_params Hdc.(qdc_ind).(qdi_pcuic)).
    - rewrite Nat.add_0_l. len.
      exact (declared_constructor_closed_args (qdeclared_constructor_pcuic Hdc)).
  Qed.

  Lemma qind_predicate_context_closed {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ ind mdecl idecl qmdecl qidecl} :
    qdeclared_inductive Σ Μ ind mdecl idecl qmdecl qidecl ->
    closedn_ctx mdecl.(ind_npars)
      (forget_ctx (qind_predicate_context ind mdecl idecl qmdecl qidecl)) = true.
  Proof.
    intros Hdi.
    rewrite (forget_qind_predicate_context _ _ _ _ _ Hdi.(qdi_params_forget) Hdi.(qdi_indices_forget)).
    rewrite (declared_minductive_ind_npars (proj1 Hdi.(qdi_pcuic))).
    eapply PCUICClosed.closed_ind_predicate_context; [exact Hdi.(qdi_pcuic) |].
    eapply (declared_minductive_closed (wfΣ := wfΣ)); exact (proj1 Hdi.(qdi_pcuic)).
  Qed.

  Lemma qcstr_branch_context_closed {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ ind i mdecl idecl cdecl qmdecl qidecl qcdecl} :
    qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    closedn_ctx mdecl.(ind_npars)
      (forget_ctx (qcstr_branch_context ind qmdecl qcdecl)) = true.
  Proof.
    intros Hdc.
    rewrite (forget_qcstr_branch_context _ _ _ _ _
               Hdc.(qdc_ind).(qdi_params_forget) Hdc.(qdc_args_forget)).
    exact (closed_cstr_branch_context_npars (qdeclared_constructor_pcuic Hdc)).
  Qed.

  Lemma qcstr_indices_expand_closed {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ ind i mdecl idecl cdecl qmdecl qidecl qcdecl u} :
    qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    forallb (fun t =>
      closedn (#|qcdecl.(qcstr_args)| + mdecl.(ind_npars))
        (forget (qexpand_lets_k (qsubst_instance_ctx u qmdecl.(qind_params)) #|qcdecl.(qcstr_args)|
                   (qsubst_instance u t)))) qcdecl.(qcstr_indices) = true.
  Proof.
    intros Hdc.
    pose proof (declared_constructor_closed_indices (qdeclared_constructor_pcuic Hdc)) as Hci.
    pose proof (declared_inductive_closed_params Hdc.(qdc_ind).(qdi_pcuic)) as Hcp.
    pose proof (declared_minductive_ind_npars (proj1 Hdc.(qdc_ind).(qdi_pcuic))) as Hnp.
    rewrite <- Hdc.(qdc_indices_forget), forallb_map in Hci.
    eapply All_forallb. eapply All_impl; [eapply forallb_All; exact Hci |].
    intros x Hx.
    rewrite forget_qexpand_lets_k, forget_qsubst_instance_ctx, forget_qsubst_instance,
            Hdc.(qdc_ind).(qdi_params_forget).
    pose proof (forget_ctx_length qcdecl.(qcstr_args)) as Hlen.
    rewrite Hdc.(qdc_args_forget) in Hlen.
    assert (Hca : context_assumptions mdecl.(ind_params)@[u] = mdecl.(ind_npars)).
    { rewrite <- Hdc.(qdc_ind).(qdi_params_forget), <- forget_qsubst_instance_ctx,
              forget_qcontext_assumptions, qsubst_instance_ctx_assumptions,
              <- forget_qcontext_assumptions, Hdc.(qdc_ind).(qdi_params_forget).
      symmetry; exact Hnp. }
    assert (Hcl_p : closedn_ctx 0 mdecl.(ind_params)@[u] = true).
    { rewrite closedn_subst_instance_context. exact Hcp. }
    pose proof (closedn_expand_lets_eq 0 mdecl.(ind_params)@[u] #|qcdecl.(qcstr_args)| (forget x)@[u] Hcl_p) as Heq.
    rewrite Nat.add_0_l, Hca in Heq.
    change (subst_instance_constr u (forget x)) with (forget x)@[u].
    rewrite Heq, closedn_subst_instance. len.
    eapply closed_upwards; [exact Hx | lia].
  Qed.

  Lemma qcstr_node_indices_expand_closed {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ ind i mdecl idecl cdecl qmdecl qidecl qcdecl u} :
    qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    forallb (fun t =>
      closedn (qcontext_assumptions (qcstr_telescope ind qmdecl qcdecl u))
        (forget (qexpand_lets (qcstr_telescope ind qmdecl qcdecl u) (qsubst_instance u t))))
      qcdecl.(qcstr_indices) = true.
  Proof.
    intros Hdc.
    pose proof (declared_constructor_closed_indices (qdeclared_constructor_pcuic Hdc)) as Hci.
    pose proof (qcstr_telescope_closed (u := u) Hdc) as Hct.
    rewrite <- Hdc.(qdc_indices_forget), forallb_map in Hci.
    eapply All_forallb. eapply All_impl; [eapply forallb_All; exact Hci |].
    intros x Hx.
    rewrite forget_qexpand_lets, forget_qsubst_instance, <- forget_qcontext_assumptions.
    unfold expand_lets.
    pose proof (closedn_expand_lets_eq 0 (forget_ctx (qcstr_telescope ind qmdecl qcdecl u)) 0 (forget x)@[u] Hct) as Heq.
    cbn [Nat.add] in Heq.
    change (subst_instance_constr u (forget x)) with (forget x)@[u].
    rewrite Heq.
    rewrite forget_ctx_length.
    unfold qcstr_telescope.
    rewrite length_app, !qsubst_instance_ctx_length.
    pose proof (forget_ctx_length qmdecl.(qind_params)) as Hlp.
    pose proof (forget_ctx_length qcdecl.(qcstr_args)) as Hla.
    rewrite Hdc.(qdc_ind).(qdi_params_forget) in Hlp.
    rewrite Hdc.(qdc_args_forget) in Hla.
    rewrite closedn_subst_instance.
    eapply closed_upwards; [exact Hx | lia].
  Qed.

  Lemma qlift_qcstr_node_type {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ ind i mdecl idecl cdecl qmdecl qidecl qcdecl u args n k} :
    qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    #|args| = qcontext_assumptions (qcstr_telescope ind qmdecl qcdecl u) ->
    qlift n k (qcstr_node_type ind qmdecl qcdecl u args) =
    qcstr_node_type ind qmdecl qcdecl u (List.map (qlift n k) args).
  Proof.
    intros Hdc Hlen.
    unfold qcstr_node_type, qcstr_node_indices. cbn [qlift].
    f_equal. rewrite map_app, firstn_map. f_equal.
    rewrite !map_map.
    pose proof (qcstr_node_indices_expand_closed (u := u) Hdc) as Hcl.
    eapply forallb_All in Hcl.
    clear -Hcl Hlen.
    induction Hcl as [| x xs Hx Hrest IH]; cbn; [reflexivity |].
    f_equal; [| exact IH].
    rewrite qdistr_lift_subst, List.map_rev, List.length_rev, Hlen.
    f_equal. apply qlift_closed.
    eapply closed_upwards; [exact Hx | lia].
  Qed.

  Lemma qsubst_qcstr_node_type {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ ind i mdecl idecl cdecl qmdecl qidecl qcdecl u args sub k} :
    qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    #|args| = qcontext_assumptions (qcstr_telescope ind qmdecl qcdecl u) ->
    qsubst sub k (qcstr_node_type ind qmdecl qcdecl u args) =
    qcstr_node_type ind qmdecl qcdecl u (List.map (qsubst sub k) args).
  Proof.
    intros Hdc Hlen.
    unfold qcstr_node_type, qcstr_node_indices. cbn [qsubst].
    f_equal. rewrite map_app, firstn_map. f_equal.
    rewrite !map_map.
    pose proof (qcstr_node_indices_expand_closed (u := u) Hdc) as Hcl.
    eapply forallb_All in Hcl.
    clear -Hcl Hlen.
    induction Hcl as [| x xs Hx Hrest IH]; cbn; [reflexivity |].
    f_equal; [| exact IH].
    rewrite qdistr_subst, List.map_rev, List.length_rev, Hlen.
    f_equal. apply qsubst_closed.
    eapply closed_upwards; [exact Hx | lia].
  Qed.

  Lemma qproj_type_closed {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl u} :
    qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
    closedn (S (ind_npars mdecl)) (forget (qsubst_instance u qpdecl.(qproj_type))) = true.
  Proof.
    intros Hdp.
    rewrite forget_qsubst_instance, closedn_subst_instance, Hdp.(qdp_type_forget).
    exact (declared_projection_closed_type (qdeclared_projection_pcuic Hdp)).
  Qed.

  Lemma qlift_qproj_type {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl u c args n k} :
    qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
    #|args| = ind_npars mdecl ->
    qlift n k (qsubst0 (c :: List.rev args) (qsubst_instance u qpdecl.(qproj_type))) =
    qsubst0 (qlift n k c :: List.rev (List.map (qlift n k) args))
      (qsubst_instance u qpdecl.(qproj_type)).
  Proof.
    intros Hdp Hlen.
    rewrite qdistr_lift_subst. cbn [List.map length].
    rewrite List.map_rev, List.length_rev, Hlen.
    f_equal. apply qlift_closed.
    eapply closed_upwards; [exact (qproj_type_closed (u := u) Hdp) | lia].
  Qed.

  Lemma qsubst_qproj_type {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl u c args sub k} :
    qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
    #|args| = ind_npars mdecl ->
    qsubst sub k (qsubst0 (c :: List.rev args) (qsubst_instance u qpdecl.(qproj_type))) =
    qsubst0 (qsubst sub k c :: List.rev (List.map (qsubst sub k) args))
      (qsubst_instance u qpdecl.(qproj_type)).
  Proof.
    intros Hdp Hlen.
    rewrite qdistr_subst. cbn [List.map length].
    rewrite List.map_rev, List.length_rev, Hlen.
    f_equal. apply qsubst_closed.
    eapply closed_upwards; [exact (qproj_type_closed (u := u) Hdp) | lia].
  Qed.

End QClosedness.

Lemma wf_predicate_qmap_predicate_k mdecl idecl f k p :
  wf_predicate mdecl idecl (forget_predicate p) ->
  wf_predicate mdecl idecl (forget_predicate (qmap_predicate_k id f k p)).
Proof.
  unfold wf_predicate, wf_predicate_gen, forget_predicate, forget_predicate_gen, qmap_predicate_k.
  cbn. intros [H1 H2]. split; [rewrite length_map in H1; rewrite !length_map; exact H1 | exact H2].
Qed.

Lemma wf_branches_qlift_branch idecl f k brs :
  wf_branches idecl (List.map (forget_branch forget) brs) ->
  wf_branches idecl (List.map (forget_branch forget) (List.map (qlift_branch f k) brs)).
Proof.
  unfold wf_branches, wf_branches_gen.
  generalize idecl.(ind_ctors) as cs. intros cs. revert brs.
  induction cs as [| c cs IH]; intros [| br brs] H; inversion H; subst; constructor; [| apply IH; assumption].
  destruct br; assumption.
Qed.

Lemma qinst_case_context_length params puinst pctx :
  #|qinst_case_context params puinst pctx| = #|pctx|.
Proof. unfold qinst_case_context. rewrite qsubst_ctx_length, qsubst_instance_ctx_length. reflexivity. Qed.

Lemma qlift_ctx_app0 n Γ1 Γ2 :
  qlift_ctx n 0 (Γ1 ++ Γ2) = qlift_ctx n #|Γ2| Γ1 ++ qlift_ctx n 0 Γ2.
Proof. rewrite qlift_ctx_app, Nat.add_0_r. reflexivity. Qed.

Lemma qsubst_ctx_app0 s Γ1 Γ2 :
  qsubst_ctx s 0 (Γ1 ++ Γ2) = qsubst_ctx s #|Γ2| Γ1 ++ qsubst_ctx s 0 Γ2.
Proof. rewrite qsubst_ctx_app, Nat.add_0_r. reflexivity. Qed.

Lemma qwf_local_vass `{cf : checker_flags} {gc : GuardChecker} {Σ Μ Γ σ na ρ s A} :
  wf_local Σ (forget_ctx Γ) ->
  qtyping Σ Μ Γ σ A (qSort s) ->
  Box (isSortRel s na.(binder_relevance)) ->
  wf_local Σ (forget_ctx (qvass na ρ s A :: Γ)).
Proof.
  intros Hwf HA Hrel.
  rewrite forget_ctx_cons. constructor; [exact Hwf |].
  unfold lift_typing0; cbn. split; [exact tt |].
  exists s. split; [exact (forget_typing HA) |].
  destruct Hrel as [Hrel]. constructor. split; [reflexivity | exact Hrel].
Qed.

Lemma qwf_local_vdef `{cf : checker_flags} {gc : GuardChecker} {Σ Μ Γ σ1 σ2 na ρ s b B} :
  wf_local Σ (forget_ctx Γ) ->
  qtyping Σ Μ Γ σ1 b B ->
  qtyping Σ Μ Γ σ2 B (qSort s) ->
  Box (isSortRel s na.(binder_relevance)) ->
  wf_local Σ (forget_ctx (qvdef na ρ s b B :: Γ)).
Proof.
  intros Hwf Hb HB Hrel.
  rewrite forget_ctx_cons. constructor; [exact Hwf |].
  unfold lift_typing0; cbn. split; [exact (forget_typing Hb) |].
  exists s. split; [exact (forget_typing HB) |].
  destruct Hrel as [Hrel]. constructor. split; [reflexivity | exact Hrel].
Qed.

Section QWeakening.
  Context `{cf : checker_flags} {gc : GuardChecker}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
          {positivity_criterion : PositivityCriterion}
          {positivity_stable : PositivityStable}.
  Local Abbreviation qconv := (qconv0 qtyping).

  Let lift_ren (k n : nat) : nat -> nat := lift_renaming n k.

  Lemma qweakening_renaming {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Δ Γ' : qcontext} :
    wf_local Σ (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)) ->
    renaming (shiftnP #|forget_ctx (Γ' ++ Γ)| (fun _ => true)) Σ
      (forget_ctx (Γ' ++ Γ))
      (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ))
      (lift_renaming #|Δ| #|Γ'|).
  Proof.
    intros Hwf.
    rewrite !forget_ctx_app, forget_qlift_ctx in Hwf.
    rewrite !forget_ctx_app, forget_qlift_ctx.
    split; [exact Hwf |].
    pose proof (weakening_renaming_P (fun _ => true) (forget_ctx Γ) (forget_ctx Γ') (forget_ctx Δ)) as Hren.
    rewrite !forget_ctx_length in Hren.
    eapply urenaming_impl; [| exact Hren].
    intros ? _; reflexivity.
  Qed.

  Lemma qweakening_wf_local {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Δ Γ' : qcontext} :
    wf_local Σ (forget_ctx (Γ' ++ Γ)) ->
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    wf_local Σ (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)).
  Proof.
    intros H1 H2.
    rewrite !forget_ctx_app, forget_qlift_ctx.
    rewrite !forget_ctx_app in H1, H2.
    rewrite <- (forget_ctx_length Δ).
    exact (weakening_wf_local (Γ := forget_ctx Γ) (Γ' := forget_ctx Γ') (Γ'' := forget_ctx Δ) H1 H2).
  Qed.

  Lemma pcuic_is_relevant_rename {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Δ f T} :
    renaming (shiftnP #|Γ| (fun _ => true)) Σ Γ Δ f ->
    is_relevant typing Σ Γ T ->
    is_relevant typing Σ Δ (rename f T).
  Proof.
    intros Hren [s [Ht Hr]].
    exists s. split; [| exact Hr].
    change (tSort s) with (rename f (tSort s)).
    eapply typing_rename_P; [exact Hren | exact Ht].
  Qed.

  Lemma pcuic_is_irrelevant_rename {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Δ f T} :
    renaming (shiftnP #|Γ| (fun _ => true)) Σ Γ Δ f ->
    is_irrelevant typing Σ Γ T ->
    is_irrelevant typing Σ Δ (rename f T).
  Proof.
    intros Hren [s [Ht Hr]].
    exists s. split; [| exact Hr].
    change (tSort s) with (rename f (tSort s)).
    eapply typing_rename_P; [exact Hren | exact Ht].
  Qed.

  Lemma pcuic_fix_obligations_rename {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Δ f mfix} :
    renaming (shiftnP #|Γ| (fun _ => true)) Σ Γ Δ f ->
    fix_guard Σ Γ mfix ->
    All (fun ob => on_obligation (typing Σ) Γ ob) (guard_obligations Σ mfix) ->
    All (fun ob => on_obligation (typing Σ) Δ ob) (guard_obligations Σ (rename_mfix mfix f)).
  Proof.
    intros Hren Hguard Hobs.
    eapply (fix_obligations_All_rename (pc := positivity_criterion) Σ wfΣ Γ mfix f
              (P := fun ob => on_obligation (typing Σ) Γ ob)
              (Q := fun ob => on_obligation (typing Σ) Δ ob) Hguard Hobs).
    - intros ob [H1 H2]. split.
      + rewrite ob_lambda_rename, ob_pi_rename.
        eapply typing_rename_P; [exact Hren | exact H1].
      + rewrite ob_pi_rename, ob_pi_sort_inst.
        change (tSort (ob_pi_sort ob)) with (rename f (tSort (ob_pi_sort ob))).
        eapply typing_rename_P; [exact Hren | exact H2].
    - intros ob Hob; exact Hob.
  Qed.

  Lemma qcase_side_conditions_lift {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ Γ' ci p ps mdecl idecl qmdecl qidecl indices}
    (IHty : forall Γ1 σ t T, qtyping Σ Μ (Γ1 ++ Γ) σ t T ->
              qtyping Σ Μ (qlift_ctx #|Δ| 0 Γ1 ++ Δ ++ Γ) σ (qlift #|Δ| #|Γ1| t) (qlift #|Δ| #|Γ1| T))
    (HwfΔ : wf_local Σ (forget_ctx (Δ ++ Γ)))
    (Hdi : qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl) :
    let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
    let p' := qmap_predicate_k id (qlift #|Δ|) #|Γ'| p in
    let qpredctx' := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p' in
    qcase_side_conditions qtyping Σ Μ (Γ' ++ Γ) ci p ps mdecl idecl qmdecl qidecl indices qpredctx ->
    qcase_side_conditions qtyping Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) ci p' ps mdecl idecl qmdecl qidecl
      (List.map (qlift #|Δ| #|Γ'|) indices) qpredctx'.
  Proof.
    intros qpredctx p' qpredctx'
      [Hnpars [Hwfpred [Hcons [Hwfpctx [Hconvpctx [Halim [Hrel [Hindinst [Hncof [Hnoeta [Hindeq Hsorteq]]]]]]]]]]].
    pose proof (qeq_context_upto_names_length Hconvpctx) as Hplen.
    pose proof (wf_predicate_length_pars Hwfpred) as Hparlen.
    unfold forget_predicate, forget_predicate_gen in Hparlen; cbn in Hparlen.
    rewrite length_map in Hparlen.
    pose proof (qind_predicate_context_closed Hdi) as Hpcl.
    rewrite <- Hparlen in Hpcl.
    split; [exact Hnpars |].
    split; [exact (wf_predicate_qmap_predicate_k _ _ _ _ _ Hwfpred) |].
    split; [exact Hcons |].
    split.
    - unfold qpredctx', p'.
      rewrite <- (qlift_qcase_predicate_context #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p Hplen Hpcl).
      rewrite app_assoc, <- qlift_ctx_app0.
      eapply qweakening_wf_local; [rewrite <- app_assoc; exact Hwfpctx | exact HwfΔ].
    - split; [exact Hconvpctx |].
      split; [exact Halim |].
      split; [exact Hrel |].
      split.
      + unfold p', qmap_predicate_k; cbn [qpparams qpuinst]. unfold id.
        rewrite <- map_app.
        rewrite <- (qlift_telescope_closed #|Δ| #|Γ'| (qind_telescope qmdecl qidecl p.(qpuinst))
                      (closedn_ctx_upwards 0 #|Γ'| _ (qind_telescope_closed (u := p.(qpuinst)) Hdi) (Nat.le_0_l _))).
        eapply qctx_inst_qlift; [exact Hindinst |].
        intros m x T Hx. exact (IHty Γ' m x T Hx).
      + split; [exact Hncof |].
        split; [exact Hnoeta |].
        split; [unfold p'; cbn; rewrite Hindeq; reflexivity | exact Hsorteq].
  Defined.

  Lemma qcase_branch_typing_lift {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ Γ' σ_br ci p ps mdecl idecl qmdecl qidecl brs}
    (IHty : forall Γ1 σ t T, qtyping Σ Μ (Γ1 ++ Γ) σ t T ->
              qtyping Σ Μ (qlift_ctx #|Δ| 0 Γ1 ++ Δ ++ Γ) σ (qlift #|Δ| #|Γ1| t) (qlift #|Δ| #|Γ1| T))
    (HwfΔ : wf_local Σ (forget_ctx (Δ ++ Γ)))
    (Hdi : qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl)
    (Hplen : #|p.(qpcontext)| = #|qind_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl|)
    (Hparlen : #|p.(qpparams)| = mdecl.(ind_npars)) :
    let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
    let qptm := qcase_motive qpredctx p in
    let p' := qmap_predicate_k id (qlift #|Δ|) #|Γ'| p in
    let qpredctx' := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p' in
    let qptm' := qcase_motive qpredctx' p' in
    qcase_branch_typing qtyping Σ Μ (Γ' ++ Γ) σ_br ci p ps mdecl idecl qmdecl qidecl qptm brs ->
    qcase_branch_typing qtyping Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) σ_br ci p' ps mdecl idecl qmdecl qidecl qptm'
      (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs).
  Proof.
    intros qpredctx qptm p' qpredctx' qptm' [Hwfbrs Hbrs].
    pose proof (qind_predicate_context_closed Hdi) as Hpcl.
    rewrite <- Hparlen in Hpcl.
    split.
    - apply wf_branches_qlift_branch. exact Hwfbrs.
    - refine ((fix IHbr idx0 qcds0 brs0
        (Hsub : forall j qcd, nth_error qcds0 j = Some qcd -> nth_error qidecl.(qind_ctors) (idx0 + j) = Some qcd)
        (Hb : All2i (fun i qcdecl (br : qbranch qterm) =>
          qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl) ×
          let qbrctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm i qcdecl in
          wf_local Σ (forget_ctx (qbrctxty.1 ++ Γ' ++ Γ)) ×
          qtyping Σ Μ (qbrctxty.1 ++ Γ' ++ Γ) σ_br br.(qb_body) qbrctxty.2 ×
          qtyping Σ Μ (qbrctxty.1 ++ Γ' ++ Γ) MZero qbrctxty.2 (qSort ps)) idx0 qcds0 brs0)
        {struct Hb} :
        All2i (fun i qcdecl (br : qbranch qterm) =>
          qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl) ×
          let qbrctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p' br qptm' i qcdecl in
          wf_local Σ (forget_ctx (qbrctxty.1 ++ qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)) ×
          qtyping Σ Μ (qbrctxty.1 ++ qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) σ_br br.(qb_body) qbrctxty.2 ×
          qtyping Σ Μ (qbrctxty.1 ++ qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) MZero qbrctxty.2 (qSort ps))
          idx0 qcds0 (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs0) :=
        match Hb in All2i _ _ qcds1 brs1 return
          (forall j qcd, nth_error qcds1 j = Some qcd -> nth_error qidecl.(qind_ctors) (idx0 + j) = Some qcd) ->
          All2i _ idx0 qcds1 (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs1)
        with
        | All2i_nil => fun _ => All2i_nil
        | All2i_cons qcd br qcds1 brs1 (Hbeq, (Hwf_b, (Hbody, Hty_b))) Hrest => fun Hsub0 =>
            let Hnth0 : nth_error qidecl.(qind_ctors) idx0 = Some qcd :=
              eq_rect (idx0 + 0) (fun k => nth_error qidecl.(qind_ctors) k = Some qcd)
                (Hsub0 0 qcd eq_refl) idx0 (Nat.add_0_r idx0) in
            let Hdc := projT2 (qdeclared_inductive_nth_qctor Hdi Hnth0) in
            _
        end Hsub) 0 qidecl.(qind_ctors) brs (fun j qcd H => H) Hbrs).
      constructor.
      + pose proof (qeq_context_upto_names_length Hbeq) as Hblen.
        pose proof (qcstr_branch_context_closed Hdc) as Hbcl.
        rewrite <- Hparlen in Hbcl.
        pose proof (qcstr_indices_expand_closed (u := p.(qpuinst)) Hdc) as Hicl.
        rewrite <- Hparlen in Hicl.
        pose proof (qlift_qcase_branch_type #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p br idx0 qcd
                      Hplen Hblen Hpcl Hbcl Hicl) as Hbr_eq.
        set (brctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm idx0 qcd) in *.
        set (brctxty' := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p' (qlift_branch (qlift #|Δ|) #|Γ'| br) qptm' idx0 qcd) in *.
        assert (Hbr1 : brctxty'.1 = qlift_ctx #|Δ| #|Γ'| brctxty.1) by exact (f_equal fst (eq_sym Hbr_eq)).
        assert (Hbr2 : brctxty'.2 = qlift #|Δ| (#|qcd.(qcstr_args)| + #|Γ'|) brctxty.2) by exact (f_equal snd (eq_sym Hbr_eq)).
        assert (Hbr1_len : #|brctxty.1| = #|br.(qb_ctx)|).
        { unfold brctxty, qcase_branch_type, qcase_branch_type_gen; cbn [fst].
          unfold qcase_branch_context, qcase_branch_context_gen, qpre_case_branch_context_gen,
                 qforget_types, qinst_case_context.
          rewrite map2_length; [rewrite length_map; reflexivity |].
          rewrite length_map, qsubst_ctx_length, qsubst_instance_ctx_length. exact Hblen. }
        assert (Hblen_args : #|br.(qb_ctx)| = #|qcd.(qcstr_args)|).
        { rewrite Hblen. unfold qcstr_branch_context. rewrite qexpand_lets_ctx_length. reflexivity. }
        split; [exact Hbeq |].
        split.
        * rewrite Hbr1, app_assoc, <- qlift_ctx_app0.
          eapply qweakening_wf_local; [rewrite <- app_assoc; exact Hwf_b | exact HwfΔ].
        * split.
          -- cbn [qb_body qlift_branch].
             rewrite Hbr1, Hbr2, <- Hblen_args, <- Hbr1_len, <- length_app, app_assoc, <- qlift_ctx_app0.
             exact (IHty (brctxty.1 ++ Γ') σ_br br.(qb_body) brctxty.2 (eq_rect _ (fun G => qtyping Σ Μ G _ _ _) Hbody _ (app_assoc _ _ _))).
          -- rewrite Hbr1, Hbr2, <- Hblen_args, <- Hbr1_len, <- length_app, app_assoc, <- qlift_ctx_app0.
             exact (IHty (brctxty.1 ++ Γ') MZero brctxty.2 (qSort ps) (eq_rect _ (fun G => qtyping Σ Μ G _ _ _) Hty_b _ (app_assoc _ _ _))).
      + apply (IHbr (S idx0) qcds1 brs1 (fun j qcd Hj =>
          eq_rect (idx0 + S j) (fun k => nth_error qidecl.(qind_ctors) k = Some qcd)
            (Hsub0 (S j) qcd Hj) (S idx0 + j) (eq_sym (Nat.add_succ_comm idx0 j))) Hrest).
  Defined.

  Theorem qlift_qconv_gen {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ}
    (HwfΔ : wf_local Σ (forget_ctx (Δ ++ Γ)))
    (IHty : forall Γ' σ t T, qtyping Σ Μ (Γ' ++ Γ) σ t T ->
              qtyping Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) σ (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| T)) :
    forall Γ0 t u T,
      qconv Σ Μ Γ0 t u T ->
      forall Γ',
        Γ0 = Γ' ++ Γ ->
        wf_local Σ (forget_ctx (Γ' ++ Γ)) ->
        qconv Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| u) (qlift #|Δ| #|Γ'| T).
  Proof.
    fix IHc 5.
    intros Γ0 t u T H Γ' Heq Hwf_src.
    pose proof (Hwf_dst := qweakening_wf_local Hwf_src HwfΔ).
    pose proof (Hren := qweakening_renaming Hwf_dst).
    revert Γ' Heq Hwf_src Hwf_dst Hren.
    destruct H as [
      t u v A Hcl H1 H2
    | t u A H1
    | t A Ht
    | t u A B s Htu HB HAB
    | s s' Hwf Hs Hs' Heq_s
    | c decl u u' qT Hwf Hdecl Hu Hu' Hcmp Hqt Hft
    | i u u' args args' mdecl idecl qmdecl qidecl Hwf Hdi Hu Hu' Hcmp Hargs
    | i k u u' args args' mdecl idecl cdecl qmdecl qidecl qcdecl Hwf Hdc Hu Hu' Hcmp Hargs
    | na na' ρ a a' b b' s1 s1' s2 s2' Hna Hs1 Hwfs1 Hs2 Hwfs2 Ha Hrel Hca Hcb
    | na na' ρ ty ty' codom codom' s s' s2 s2' t t' Hna Hs Hwfs Hs2 Hwfs2 Hty Hrel Hcty Hcc Hct
    | na na' ρ t t' ty ty' codom codom' s s' s2 s2' u u' Hna Hs Hwfs Hs2 Hwfs2 Ht Hty Hrel Hct Hcty Hcc Hcu
    | na na' ρ t t' u u' A A' B B' sA sA' sB sB' Hna HsA HwfsA HsB HwfsB HA Hrel HcA HcB Hct Hcu
    | ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl qmdecl qidecl
        qpredctx qptm qpredctx' qptm'
        Hdi Hps Hpret Hside Hbrty Hres Hpret' Hside' Hbrty' Htel Hcmp Hpctx Hcret Hcc Hcbrs Hright
    | p c c' u u' mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args args' fm s s'
        Hdp Hfm Hs Hwfs Hcmp Hu Hu' Hlen Hsty Hpars Hcc Heqs
    | na ρ A t a B sA sB na' A' B' sA' sB' HA Hrel HB Ht Ha Hlam
    | na ρ A t a B sA sB Ha HA Hrel Ht HB
    | i body decl Hwf Hnth Hbody
    | c decl body qbody qT u Hdecl Hcst Hft Hbd Hqbd Hfb
    | ci mdecl idecl cdecl qmdecl qidecl qcdecl c u args p ps brs br indices qpredctx qptm
        Hdc Hcmp Hrel Hc Hirr Hargs Hnode Hpret Hside Hbrs Hcty Hbr Hlen
    | p u pars fm s mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args u' arg T
        Hp Harg Hnth Hdp Hargs Hnode
    | mfix idx args narg fn arg Targ T Hfix Hunf Hctor Hnth Harg Hrel
    | t u A Ht Hu Hirr
    | na ρ t u A B sA sB HA Hrel HB Ht Hu Heta
    | t u A s s' Htu HA Hs' Hleq
    | t u A s s' Htu HA Hs' Hleq
    | A A' s s' t t' Hs Hs' Ht Ht' Hst Hs't' Hleq1 Hleq2 HAA'
    | A s s' HA Hs' Heq_s
    | A s s' s'' HA Hs' Hs'' Hleq1 Hleq2
    ]; intros Γ' Heq Hwf_src Hwf_dst Hren; subst Γ0.
    - (* qconv_Trans *)
      eapply qconv_Trans.
      + exact (wf_local_closed_context Hwf_dst).
      + exact (IHc _ _ _ _ H1 Γ' eq_refl Hwf_src).
      + exact (IHc _ _ _ _ H2 Γ' eq_refl Hwf_src).
    - (* qconv_Sym *)
      apply qconv_Sym. exact (IHc _ _ _ _ H1 Γ' eq_refl Hwf_src).
    - (* qconv_Refl *)
      apply qconv_Refl. exact (IHty Γ' MZero t A Ht).
    - (* qconv_Conv *)
      eapply qconv_Conv.
      + exact (IHc _ _ _ _ Htu Γ' eq_refl Hwf_src).
      + exact (IHty Γ' MZero B (qSort s) HB).
      + exact (IHc _ _ _ _ HAB Γ' eq_refl Hwf_src).
    - (* qconv_Sort *)
      cbn. apply qconv_Sort; assumption.
    - (* qconv_Const *)
      cbn.
      pose proof (declared_constant_closed_type Hdecl) as Hcl.
      rewrite <- Hft in Hcl.
      rewrite qlift_closed; [| rewrite forget_qsubst_instance, closedn_subst_instance; eapply closed_upwards; [exact Hcl | lia]].
      eapply qconv_Const; try eassumption.
    - (* qconv_Ind *)
      cbn. eapply qconv_Ind; try eassumption.
      rewrite <- (qlift_telescope_closed #|Δ| #|Γ'| (qind_telescope qmdecl qidecl u)
                    (closedn_ctx_upwards 0 #|Γ'| _ (qind_telescope_closed (u := u) Hdi) (Nat.le_0_l _))).
      eapply qconv_ctx_inst_qlift; [exact Hargs |].
      intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy Γ' eq_refl Hwf_src).
    - (* qconv_Construct *)
      cbn [qlift].
      pose proof (qconv_ctx_inst_length Hargs) as [Hlen _].
      rewrite qcontext_assumptions_rev in Hlen.
      rewrite (qlift_qcstr_node_type Hdc Hlen).
      eapply qconv_Construct; try eassumption.
      rewrite <- (qlift_telescope_closed #|Δ| #|Γ'| (qcstr_telescope i qmdecl qcdecl u)
                    (closedn_ctx_upwards 0 #|Γ'| _ (qcstr_telescope_closed (u := u) Hdc) (Nat.le_0_l _))).
      eapply qconv_ctx_inst_qlift; [exact Hargs |].
      intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy Γ' eq_refl Hwf_src).
    - (* qconv_Prod *)
      cbn. eapply qconv_Prod; try eassumption.
      + exact (IHty Γ' MZero a (qSort s1) Ha).
      + exact (IHc _ _ _ _ Hca Γ' eq_refl Hwf_src).
      + pose proof (IHc _ _ _ _ Hcb (qvass na ρ s1 a :: Γ') eq_refl (qwf_local_vass Hwf_src Ha Hrel)) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qconv_Lambda *)
      cbn. eapply qconv_Lambda; try eassumption.
      + exact (IHty Γ' MZero ty (qSort s) Hty).
      + exact (IHc _ _ _ _ Hcty Γ' eq_refl Hwf_src).
      + pose proof (IHc _ _ _ _ Hcc (qvass na ρ s ty :: Γ') eq_refl (qwf_local_vass Hwf_src Hty Hrel)) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IHc _ _ _ _ Hct (qvass na ρ s ty :: Γ') eq_refl (qwf_local_vass Hwf_src Hty Hrel)) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qconv_LetIn *)
      cbn [qlift]. rewrite qlift_qsubst1.
      pose proof (Hwf_ext := qwf_local_vdef (ρ := ρ) Hwf_src Ht Hty Hrel).
      eapply qconv_LetIn; try eassumption.
      + exact (IHty Γ' MZero t ty Ht).
      + exact (IHty Γ' MZero ty (qSort s) Hty).
      + exact (IHc _ _ _ _ Hct Γ' eq_refl Hwf_src).
      + exact (IHc _ _ _ _ Hcty Γ' eq_refl Hwf_src).
      + pose proof (IHc _ _ _ _ Hcc (qvdef na ρ s t ty :: Γ') eq_refl Hwf_ext) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IHc _ _ _ _ Hcu (qvdef na ρ s t ty :: Γ') eq_refl Hwf_ext) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qconv_App *)
      cbn [qlift]. rewrite qlift_qsubst1.
      pose proof (Hwf_ext := qwf_local_vass (ρ := ρ) Hwf_src HA Hrel).
      eapply qconv_App; try eassumption.
      + exact (IHty Γ' MZero A (qSort sA) HA).
      + exact (IHc _ _ _ _ HcA Γ' eq_refl Hwf_src).
      + pose proof (IHc _ _ _ _ HcB (qvass na ρ sA A :: Γ') eq_refl Hwf_ext) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + exact (IHc _ _ _ _ Hct Γ' eq_refl Hwf_src).
      + exact (IHc _ _ _ _ Hcu Γ' eq_refl Hwf_src).
    - (* qconv_Case *)
      cbn [qlift].
      pose proof Hside as [_ [Hwfpred [_ [Hwfpctx [Hconvpctx [_ [_ [_ [_ [_ [Hindeq _]]]]]]]]]]].
      pose proof Hside' as [_ [Hwfpred' [_ [_ [Hconvpctx' _]]]]].
      pose proof (qeq_context_upto_names_length Hconvpctx) as Hplen.
      pose proof (qeq_context_upto_names_length Hconvpctx') as Hplen'.
      pose proof (wf_predicate_length_pars Hwfpred) as Hparlen.
      unfold forget_predicate, forget_predicate_gen in Hparlen; cbn in Hparlen.
      rewrite length_map in Hparlen.
      pose proof (wf_predicate_length_pars Hwfpred') as Hparlen'.
      unfold forget_predicate, forget_predicate_gen in Hparlen'; cbn in Hparlen'.
      rewrite length_map in Hparlen'.
      pose proof (qind_predicate_context_closed Hdi) as Hpcl0.
      pose proof Hpcl0 as Hpcl. rewrite <- Hparlen in Hpcl.
      pose proof Hpcl0 as Hpcl'. rewrite <- Hparlen' in Hpcl'.
      set (p_l := qmap_predicate_k id (qlift #|Δ|) #|Γ'| p).
      set (p'_l := qmap_predicate_k id (qlift #|Δ|) #|Γ'| p').
      unfold qpredctx at 1.
      rewrite (qlift_qcase_type #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices c Hplen Hpcl).
      assert (Hbr3_sig :
        { typs' : list qterm &
          All3 (fun br br' ty =>
            qeq_context_upto_names br.(qb_ctx) br'.(qb_ctx) ×
            qconv Σ Μ (qinst_case_branch_context p_l br ++ qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)
              br.(qb_body) br'.(qb_body) ty)
            (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs)
            (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs')
            typs' }).
      { destruct Hbrty as [_ Hbrty_all].
        refine ((fix IHbr3 idx0 qcds0 brs0 brs0' typs0
          (Hsub : forall j qcd, nth_error qcds0 j = Some qcd -> nth_error qidecl.(qind_ctors) (idx0 + j) = Some qcd)
          (Hb : All2i (fun i qcdecl (br : qbranch qterm) =>
            qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl) ×
            let qbrctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm i qcdecl in
            wf_local Σ (forget_ctx (qbrctxty.1 ++ Γ' ++ Γ)) ×
            qtyping Σ Μ (qbrctxty.1 ++ Γ' ++ Γ) MZero br.(qb_body) qbrctxty.2 ×
            qtyping Σ Μ (qbrctxty.1 ++ Γ' ++ Γ) MZero qbrctxty.2 (qSort ps)) idx0 qcds0 brs0)
          (Hc : All3 (fun br br' ty =>
            qeq_context_upto_names br.(qb_ctx) br'.(qb_ctx) ×
            qconv Σ Μ (qinst_case_branch_context p br ++ Γ' ++ Γ) br.(qb_body) br'.(qb_body) ty)
            brs0 brs0' typs0)
          {struct Hc} :
          { typs' : list qterm &
            All3 (fun br br' ty =>
              qeq_context_upto_names br.(qb_ctx) br'.(qb_ctx) ×
              qconv Σ Μ (qinst_case_branch_context p_l br ++ qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)
                br.(qb_body) br'.(qb_body) ty)
              (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs0)
              (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs0')
              typs' } :=
          match Hc in All3 _ brs1 brs1' typs1 return
            All2i _ idx0 qcds0 brs1 ->
            { typs' : list qterm &
              All3 _ (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs1)
                     (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) brs1')
                     typs' }
          with
          | All3_nil => fun _ => existT _ [] All3_nil
          | All3_cons br br' ty brs1 brs1' typs1 (Hbctx, Hbbod) Hrest => fun Hb1 =>
              match Hb1 in All2i _ _ qcds2 brs2 return
                brs2 = br :: brs1 ->
                (forall j qcd, nth_error qcds2 j = Some qcd -> nth_error qidecl.(qind_ctors) (idx0 + j) = Some qcd) ->
                { typs' : list qterm &
                  All3 _ (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) (br :: brs1))
                         (List.map (qlift_branch (qlift #|Δ|) #|Γ'|) (br' :: brs1'))
                         typs' }
              with
              | All2i_nil => fun Heq2 _ =>
                  False_rect _ (match Heq2 in _ = l return match l with [] => True | _ :: _ => False end with eq_refl => I end)
              | All2i_cons qcd br0 qcds2 brs2 (Hbeq, (Hwf_b, _)) Hb_rest => fun Heq2 Hsub2 =>
                  let '(Hbr_eq, Hbrs_eq) :=
                    (f_equal (hd br) Heq2, f_equal (@tl _) Heq2) in
                  _
              end eq_refl Hsub
          end Hb) 0 qidecl.(qind_ctors) brs brs' typs (fun j qcd H => H) Hbrty_all Hcbrs).
        cbn in Hbr_eq, Hbrs_eq. subst br0 brs2.
        pose proof (Hnth0 := eq_rect (idx0 + 0) (fun k => nth_error qidecl.(qind_ctors) k = Some qcd)
                               (Hsub2 0 qcd eq_refl) idx0 (Nat.add_0_r idx0)).
        pose proof (Hdc := projT2 (qdeclared_inductive_nth_qctor Hdi Hnth0)).
        pose proof (qcstr_branch_context_closed Hdc) as Hbcl.
        rewrite <- Hparlen, <- (qeq_context_upto_names_closedn_ctx Hbeq) in Hbcl.
        assert (Hwf_inst : wf_local Σ (forget_ctx ((qinst_case_branch_context p br ++ Γ') ++ Γ))).
        { rewrite <- app_assoc.
          rewrite <- (qcase_branch_context_eq ci.(ci_ind) qmdecl qcd p br Hbeq).
          exact Hwf_b. }
        pose proof (IHc _ _ _ _ Hbbod (qinst_case_branch_context p br ++ Γ') (app_assoc _ _ _) Hwf_inst) as Hbbod'.
        rewrite qlift_ctx_app0, length_app,
                (qlift_qinst_case_branch_context #|Δ| #|Γ'| p br Hbcl) in Hbbod'.
        change #|qinst_case_branch_context p br| with #|qinst_case_context p.(qpparams) p.(qpuinst) br.(qb_ctx)| in Hbbod'.
        rewrite qinst_case_context_length in Hbbod'.
        destruct (IHbr3 (S idx0) qcds2 brs1 brs1' typs1
                    (fun j qcd0 Hj =>
                      eq_rect (idx0 + S j) (fun k => nth_error qidecl.(qind_ctors) k = Some qcd0)
                        (Hsub2 (S j) qcd0 Hj) (S idx0 + j) (eq_sym (Nat.add_succ_comm idx0 j)))
                    Hb_rest Hrest) as [typs1' Hrest'].
        exists (qlift #|Δ| (#|br.(qb_ctx)| + #|Γ'|) ty :: typs1').
        cbn [List.map]. constructor; [| exact Hrest'].
        split; [exact Hbctx |].
        cbn [qb_body qlift_branch]. rewrite <- (qeq_context_upto_names_length Hbctx).
        rewrite <- app_assoc in Hbbod'. exact Hbbod'. }
      destruct Hbr3_sig as [typs' Hcbrs'].
      eapply qconv_Case with (typs := typs'); try eassumption.
      + unfold p_l; cbn [qmap_predicate_k qpreturn].
        rewrite <- (qlift_qcase_predicate_context #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p Hplen Hpcl),
                <- (qcase_predicate_context_length _ _ _ _ _ _ Hplen),
                <- length_app, app_assoc, <- qlift_ctx_app0.
        exact (IHty (qpredctx ++ Γ') MZero p.(qpreturn) (qSort ps)
                 (eq_rect _ (fun G => qtyping Σ Μ G _ _ _) Hpret _ (app_assoc _ _ _))).
      + exact (qcase_side_conditions_lift IHty HwfΔ Hdi Hside).
      + exact (qcase_branch_typing_lift IHty HwfΔ Hdi Hplen Hparlen Hbrty).
      + rewrite <- (qlift_qcase_type #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices c Hplen Hpcl).
        exact (IHty Γ' MZero (qcase_type qpredctx p indices c) (qSort ps) Hres).
      + unfold p'_l; cbn [qmap_predicate_k qpreturn].
        rewrite <- (qlift_qcase_predicate_context #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p' Hplen' Hpcl'),
                <- (qcase_predicate_context_length _ _ _ _ _ _ Hplen'),
                <- length_app, app_assoc, <- qlift_ctx_app0.
        exact (IHty (qpredctx' ++ Γ') MZero p'.(qpreturn) (qSort ps')
                 (eq_rect _ (fun G => qtyping Σ Μ G _ _ _) Hpret' _ (app_assoc _ _ _))).
      + exact (qcase_side_conditions_lift IHty HwfΔ Hdi Hside').
      + exact (qcase_branch_typing_lift IHty HwfΔ Hdi Hplen' Hparlen' Hbrty').
      + unfold p_l, p'_l, qmap_predicate_k; cbn [qpparams qpindices qpuinst]. unfold id.
        rewrite <- !map_app.
        rewrite <- (qlift_telescope_closed #|Δ| #|Γ'| (qind_telescope qmdecl qidecl p.(qpuinst))
                      (closedn_ctx_upwards 0 #|Γ'| _ (qind_telescope_closed (u := p.(qpuinst)) Hdi) (Nat.le_0_l _))).
        eapply qconv_ctx_inst_qlift; [exact Htel |].
        intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy Γ' eq_refl Hwf_src).
      + unfold p_l, p'_l; cbn [qmap_predicate_k qpreturn].
        pose proof (Hpcl_inst := Hpcl).
        rewrite <- (qeq_context_upto_names_closedn_ctx Hconvpctx) in Hpcl_inst.
        assert (Hwf_inst : wf_local Σ (forget_ctx ((qinst_case_predicate_context p ++ Γ') ++ Γ))).
        { rewrite <- app_assoc, <- (qcase_predicate_context_eq _ _ _ _ _ _ Hconvpctx). exact Hwfpctx. }
        pose proof (IHc _ _ _ _ Hcret (qinst_case_predicate_context p ++ Γ') (app_assoc _ _ _) Hwf_inst) as Hcret'.
        rewrite qlift_ctx_app0, length_app,
                (qlift_qinst_case_predicate_context #|Δ| #|Γ'| p Hpcl_inst) in Hcret'.
        change #|qinst_case_predicate_context p| with #|qinst_case_context p.(qpparams) p.(qpuinst) p.(qpcontext)| in Hcret'.
        rewrite qinst_case_context_length, <- app_assoc in Hcret'.
        rewrite <- (qeq_context_upto_names_length Hpctx).
        exact Hcret'.
      + unfold p_l, qmap_predicate_k; cbn [qpparams qpuinst]. unfold id.
        rewrite <- map_app.
        exact (IHc _ _ _ _ Hcc Γ' eq_refl Hwf_src).
      + rewrite <- (qlift_qcase_type #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices c Hplen Hpcl).
        exact (IHty Γ' MZero (qCase ci p' c' brs') (qcase_type qpredctx p indices c) Hright).
    - (* qconv_Proj *)
      cbn [qlift].
      rewrite (qlift_qproj_type Hdp Hlen).
      eapply qconv_Proj; try eassumption.
      + rewrite length_map. exact Hlen.
      + rewrite <- (qlift_qproj_type Hdp Hlen).
        exact (IHty Γ' MZero _ (qSort s) Hsty).
      + rewrite <- (qlift_telescope_closed #|Δ| #|Γ'| (qsubst_instance_ctx u qmdecl.(qind_params))
                      (closedn_ctx_upwards 0 #|Γ'| _ (qind_params_closed (u := u) Hdp.(qdp_ctor).(qdc_ind)) (Nat.le_0_l _))).
        eapply qconv_ctx_inst_qlift; [exact Hpars |].
        intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy Γ' eq_refl Hwf_src).
      + exact (IHc _ _ _ _ Hcc Γ' eq_refl Hwf_src).
    - (* qconv_Beta *)
      cbn [qlift]. rewrite !qlift_qsubst1.
      eapply qconv_Beta; try eassumption.
      + exact (IHty Γ' MZero A (qSort sA) HA).
      + pose proof (IHty (qvass na ρ sA A :: Γ') MZero B (qSort sB) HB) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IHty (qvass na ρ sA A :: Γ') MZero t B Ht) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + exact (IHty Γ' MZero a A Ha).
      + exact (IHty Γ' MZero (qLambda na' ρ sA' sB' A' B' t) (qProd na ρ sA sB A B) Hlam).
    - (* qconv_Zeta *)
      cbn [qlift]. rewrite !qlift_qsubst1.
      eapply qconv_Zeta; try eassumption.
      + exact (IHty Γ' MZero a A Ha).
      + exact (IHty Γ' MZero A (qSort sA) HA).
      + pose proof (IHty (qvdef na ρ sA a A :: Γ') MZero t B Ht) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IHty (qvdef na ρ sA a A :: Γ') MZero B (qSort sB) HB) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qconv_Rel *)
      cbn [qlift].
      destruct (Nat.leb #|Γ'| i) eqn:Hleb; [apply Nat.leb_le in Hleb | apply Nat.leb_gt in Hleb].
      + (* i >= #|Γ'|: variable from Γ *)
        rewrite nth_error_app_ge in Hnth; [| exact Hleb].
        assert (Hnth' : nth_error (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) (#|Δ| + i) = Some decl).
        { rewrite nth_error_app_ge; [| rewrite qlift_ctx_length; lia].
          rewrite qlift_ctx_length, nth_error_app_ge; [| lia].
          replace (#|Δ| + i - #|Γ'| - #|Δ|) with (i - #|Γ'|) by lia. exact Hnth. }
        unfold qlift0.
        rewrite (qsimpl_lift body (S i) 0 #|Δ| #|Γ'|); [| lia | lia].
        rewrite (qsimpl_lift decl.(qd_type) (S i) 0 #|Δ| #|Γ'|); [| lia | lia].
        replace (#|Δ| + S i) with (S (#|Δ| + i)) by lia.
        eapply qconv_Rel; [exact Hwf_dst | exact Hnth' | exact Hbody].
      + (* i < #|Γ'|: variable from Γ' *)
        rewrite nth_error_app_lt in Hnth; [| exact Hleb].
        assert (Hnth' : nth_error (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) i =
                        Some (qlift_decl #|Δ| (#|Γ'| - S i) decl)).
        { rewrite nth_error_app_lt; [| rewrite qlift_ctx_length; exact Hleb].
          rewrite nth_error_qlift_ctx, Hnth, Nat.add_0_r. reflexivity. }
        unfold qlift0.
        pose proof (qlift_qlift body #|Δ| (#|Γ'| - S i) (S i) 0 (Nat.le_0_l _)) as Hlb.
        pose proof (qlift_qlift decl.(qd_type) #|Δ| (#|Γ'| - S i) (S i) 0 (Nat.le_0_l _)) as Hlt.
        replace (#|Γ'| - S i + S i) with #|Γ'| in Hlb, Hlt by lia.
        rewrite <- Hlb, <- Hlt.
        eapply qconv_Rel with (decl := qlift_decl #|Δ| (#|Γ'| - S i) decl); [exact Hwf_dst | exact Hnth' |].
        cbn [qlift_decl qd_body]. rewrite Hbody. reflexivity.
    - (* qconv_Delta *)
      cbn [qlift].
      pose proof (declared_constant_closed_type Hdecl) as HclT.
      pose proof (declared_constant_closed_body _ _ _ _ wfΣ Hdecl Hbd) as Hclb.
      rewrite <- Hft in HclT. rewrite <- Hfb in Hclb.
      rewrite (qlift_closed (qsubst_instance u qbody) #|Δ| #|Γ'|);
        [| rewrite forget_qsubst_instance, closedn_subst_instance; eapply closed_upwards; [exact Hclb | lia]].
      rewrite (qlift_closed (qsubst_instance u qT) #|Δ| #|Γ'|);
        [| rewrite forget_qsubst_instance, closedn_subst_instance; eapply closed_upwards; [exact HclT | lia]].
      eapply qconv_Delta; try eassumption.
      pose proof (IHty Γ' MZero (qConst c u) (qsubst_instance u qT) Hcst) as Hcst'.
      cbn [qlift] in Hcst'.
      rewrite (qlift_closed (qsubst_instance u qT) #|Δ| #|Γ'|) in Hcst';
        [exact Hcst' | rewrite forget_qsubst_instance, closedn_subst_instance; eapply closed_upwards; [exact HclT | lia]].
    - (* qconv_Iota *)
      cbn [qlift].
      pose proof Hside as [_ [Hwfpred [_ [_ [Hconvpctx _]]]]].
      pose proof (qeq_context_upto_names_length Hconvpctx) as Hplen.
      pose proof (wf_predicate_length_pars Hwfpred) as Hparlen.
      unfold forget_predicate, forget_predicate_gen in Hparlen; cbn in Hparlen.
      rewrite length_map in Hparlen.
      pose proof (qind_predicate_context_closed Hdc.(qdc_ind)) as Hpcl.
      rewrite <- Hparlen in Hpcl.
      pose proof (Hbrs_all := Hbrs.2).
      pose proof Hdc.(qdc_qcdecl) as Hqcd0. cbn in Hqcd0.
      eapply All2i_nth_error in Hbrs_all as [Hbeq' _]; [| exact Hqcd0 | exact Hbr].
      pose proof (qcstr_branch_context_closed Hdc) as Hbcl.
      rewrite <- Hparlen, <- (qeq_context_upto_names_closedn_ctx Hbeq') in Hbcl.
      rewrite (qlift_qiota_red #|Δ| #|Γ'| ci.(ci_npar) p args br Hbcl Hlen).
      unfold qpredctx at 1.
      rewrite (qlift_qcase_type #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices (qConstruct ci.(ci_ind) c u args) Hplen Hpcl).
      eapply qconv_Iota; try eassumption.
      + unfold qmap_predicate_k; cbn [qpparams qpuinst]. unfold id. rewrite <- map_app.
        exact (IHty Γ' MZero (qConstruct ci.(ci_ind) c u args)
                 (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices)) Hc).
      + unfold qmap_predicate_k; cbn [qpparams qpuinst]. unfold id. rewrite <- map_app.
        pose proof (pcuic_is_relevant_rename Hren Hirr) as Hirr'.
        rewrite <- lift_rename, <- forget_qlift in Hirr'. exact Hirr'.
      + unfold qmap_predicate_k; cbn [qpuinst]. unfold id.
        rewrite <- (qlift_telescope_closed #|Δ| #|Γ'| (qcstr_telescope ci.(ci_ind) qmdecl qcdecl p.(qpuinst))
                      (closedn_ctx_upwards 0 #|Γ'| _ (qcstr_telescope_closed (u := p.(qpuinst)) Hdc) (Nat.le_0_l _))).
        eapply qctx_inst_qlift; [exact Hargs |].
        intros m x T0 Hx. exact (IHty Γ' m x T0 Hx).
      + unfold qmap_predicate_k; cbn [qpparams qpuinst]. unfold id. rewrite <- map_app.
        pose proof (qctx_inst_length Hargs) as Hlen_args.
        rewrite qcontext_assumptions_rev in Hlen_args.
        rewrite <- (qlift_qcstr_node_type Hdc Hlen_args), Hnode.
        cbn [qlift]. rewrite map_app. reflexivity.
      + cbn [qmap_predicate_k qpreturn].
        rewrite <- (qlift_qcase_predicate_context #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p Hplen Hpcl),
                <- (qcase_predicate_context_length _ _ _ _ _ _ Hplen),
                <- length_app, app_assoc, <- qlift_ctx_app0.
        exact (IHty (qpredctx ++ Γ') MZero p.(qpreturn) (qSort ps)
                 (eq_rect _ (fun G => qtyping Σ Μ G _ _ _) Hpret _ (app_assoc _ _ _))).
      + exact (qcase_side_conditions_lift IHty HwfΔ Hdc.(qdc_ind) Hside).
      + exact (qcase_branch_typing_lift IHty HwfΔ Hdc.(qdc_ind) Hplen Hparlen Hbrs).
      + change (qConstruct ci.(ci_ind) c u (List.map (qlift #|Δ| #|Γ'|) args))
          with (qlift #|Δ| #|Γ'| (qConstruct ci.(ci_ind) c u args)).
        rewrite <- (qlift_qcase_type #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices (qConstruct ci.(ci_ind) c u args) Hplen Hpcl).
        exact (IHty Γ' MZero (qcase_type qpredctx p indices (qConstruct ci.(ci_ind) c u args)) (qSort ps) Hcty).
      + rewrite nth_error_map, Hbr. reflexivity.
      + rewrite length_map. exact Hlen.
    - (* qconv_Proj_red *)
      cbn [qlift].
      eapply qconv_Proj_red; try eassumption.
      + exact (IHty Γ' MZero (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u' args)) T Hp).
      + exact (IHty Γ' MZero arg T Harg).
      + rewrite nth_error_map, Hnth. reflexivity.
      + rewrite <- (qlift_telescope_closed #|Δ| #|Γ'| (qcstr_telescope p.(proj_ind) qmdecl qcdecl u)
                      (closedn_ctx_upwards 0 #|Γ'| _ (qcstr_telescope_closed (u := u) Hdp.(qdp_ctor)) (Nat.le_0_l _))).
        eapply qctx_inst_qlift; [exact Hargs |].
        intros m x T0 Hx. exact (IHty Γ' m x T0 Hx).
      + pose proof (qctx_inst_length Hargs) as Hlen_args.
        rewrite qcontext_assumptions_rev in Hlen_args.
        rewrite <- (qlift_qcstr_node_type Hdp.(qdp_ctor) Hlen_args), Hnode.
        reflexivity.
    - (* qconv_Fix_red *)
      rewrite !qlift_qmkApps. cbn [qlift].
      eapply qconv_Fix_red.
      + change (qFix (List.map (qlift_def (qlift #|Δ|) #|Γ'| (#|mfix| + #|Γ'|)) mfix) idx)
          with (qlift #|Δ| #|Γ'| (qFix mfix idx)).
        rewrite <- qlift_qmkApps. exact (IHty Γ' MZero (qmkApps (qFix mfix idx) args) T Hfix).
      + exact (qlift_qunfold_fix #|Δ| #|Γ'| mfix idx narg fn Hunf).
      + rewrite map_map.
        assert (Hext : List.map (fun x => qaa_arg (qlift_app_annot #|Δ| #|Γ'| x)) args =
                       List.map (qlift #|Δ| #|Γ'|) (List.map qaa_arg args))
          by (rewrite map_map; reflexivity).
        rewrite Hext. apply qlift_is_qconstructor. exact Hctor.
      + rewrite nth_error_map, Hnth. reflexivity.
      + cbn [qlift_app_annot qaa_arg]. exact (IHty Γ' MZero arg.(qaa_arg) Targ Harg).
      + pose proof (pcuic_is_relevant_rename Hren Hrel) as Hrel'.
        rewrite <- lift_rename, <- forget_qlift in Hrel'. exact Hrel'.
    - (* qconv_PI *)
      eapply qconv_PI.
      + exact (IHty Γ' MZero t A Ht).
      + exact (IHty Γ' MZero u A Hu).
      + pose proof (pcuic_is_irrelevant_rename Hren Hirr) as Hirr'.
        rewrite <- lift_rename, <- forget_qlift in Hirr'. exact Hirr'.
    - (* qconv_Eta_fun *)
      cbn [qlift].
      pose proof (Hwf_ext := qwf_local_vass (ρ := ρ) Hwf_src HA Hrel).
      eapply qconv_Eta_fun; try eassumption.
      + exact (IHty Γ' MZero A (qSort sA) HA).
      + pose proof (IHty (qvass na ρ sA A :: Γ') MZero B (qSort sB) HB) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + exact (IHty Γ' MZero t (qProd na ρ sA sB A B) Ht).
      + exact (IHty Γ' MZero u (qProd na ρ sA sB A B) Hu).
      + pose proof (IHc _ _ _ _ Heta (qvass na ρ sA A :: Γ') eq_refl Hwf_ext) as Heta'.
        cbn [qlift qlift_ctx length] in Heta'. rewrite Nat.add_0_r in Heta'.
        unfold qlift0 in *.
        rewrite (qlift_qlift A #|Δ| #|Γ'| 1 0); [| lia].
        rewrite (qlift_qlift t #|Δ| #|Γ'| 1 0); [| lia].
        rewrite (qlift_qlift u #|Δ| #|Γ'| 1 0); [| lia].
        rewrite (qlift_qlift B #|Δ| (S #|Γ'|) 1 1); [| lia].
        replace (#|Γ'| + 1) with (S #|Γ'|) by lia.
        replace (S #|Γ'| + 1) with (S (S #|Γ'|)) by lia.
        exact Heta'.
    - (* qconv_Raise *)
      cbn [qlift].
      eapply qconv_Raise; [exact (IHc _ _ _ _ Htu Γ' eq_refl Hwf_src) | exact (IHty Γ' MZero A (qSort s) HA) | exact Hs' | exact Hleq].
    - (* qconv_Lower *)
      eapply qconv_Lower; [exact (IHc _ _ _ _ Htu Γ' eq_refl Hwf_src) | exact (IHty Γ' MZero A (qSort s) HA) | exact Hs' | exact Hleq].
    - (* qconv_Up *)
      cbn [qlift].
      eapply qconv_Up; try eassumption. exact (IHc _ _ _ _ HAA' Γ' eq_refl Hwf_src).
    - (* qconv_Up_refl *)
      cbn [qlift].
      eapply qconv_Up_refl; [exact (IHty Γ' MZero A (qSort s) HA) | exact Hs' | exact Heq_s].
    - (* qconv_Up_up *)
      cbn [qlift].
      eapply qconv_Up_up; [exact (IHty Γ' MZero A (qSort s) HA) | exact Hs' | exact Hs'' | exact Hleq1 | exact Hleq2].
  Defined.

  Theorem qlift_typing {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ Γ' σ t T} :
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    qtyping Σ Μ (Γ' ++ Γ) σ t T ->
    qtyping Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) σ (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| T).
  Proof.
    intros HwfΔ H.
    remember (Γ' ++ Γ) as Γ0 eqn:Heq.
    revert Γ' Heq. revert Γ0 σ t T H.
    fix IH 5.
    intros Γ0 σ0 t0 T0 H Γ' Heq.
    assert (Hwf_src : wf_local Σ (forget_ctx (Γ' ++ Γ))).
    { rewrite <- Heq. exact (typing_wf_local (forget_typing H)). }
    pose proof (Hwf_dst := qweakening_wf_local Hwf_src HwfΔ).
    pose proof (Hren := qweakening_renaming Hwf_dst).
    revert Γ' Heq Hwf_src Hwf_dst Hren.
    destruct H as [
      Γ1 σ n decl Hwf Hnth Hml
    | Γ1 σ s Hwf Hs
    | Γ1 σ na ρ A B s1 s2 HA Hrel HB
    | Γ1 σ na ρ A t B s1 s2 HA Hrel HB Ht
    | Γ1 σ na ρ b B t A s sA HB Hrel Hb HA Ht
    | Γ1 σ t na ρ A B sA sB u HA Hrel HB Ht Hu
    | Γ1 σ cst u decl qT Hwf Hdecl Hinst Hqt Hft Hml
    | Γ1 σ ind u args mdecl idecl qmdecl qidecl Hwf Hdi Hinst Hargs
    | Γ1 σ ind i u args mdecl idecl cdecl qmdecl qidecl qcdecl Hwf Hdc Hinst ind_sort_u Hargs
    | Γ1 σ ci p c brs indices ps mdecl idecl qmdecl qidecl qpredctx qptm ind_sort_u
        Hdi Hpret Hc Hside Hbrs Hcty
    | Γ1 σ p c u mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args fm s
        Hdp Hinst Hfm Hml Hc Hlen Hpars Hsty Heqs
    | Γ1 σ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
    | Γ1 σ t A B s Ht HB Hconv
    | Γ1 σ A s s' HA Hs' Hleq
    | Γ1 σ t A s s' Ht HA Hs' Hleq
    | Γ1 σ t A s s' Ht HA Hs' Hleq
    ]; intros Γ' Heq Hwf_src Hwf_dst Hren; subst Γ1.
    - (* qtype_Rel *)
      cbn [qlift].
      destruct (Nat.leb #|Γ'| n) eqn:Hleb; [apply Nat.leb_le in Hleb | apply Nat.leb_gt in Hleb].
      + rewrite nth_error_app_ge in Hnth; [| exact Hleb].
        assert (Hnth' : nth_error (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) (#|Δ| + n) = Some decl).
        { rewrite nth_error_app_ge; [| rewrite qlift_ctx_length; lia].
          rewrite qlift_ctx_length, nth_error_app_ge; [| lia].
          replace (#|Δ| + n - #|Γ'| - #|Δ|) with (n - #|Γ'|) by lia. exact Hnth. }
        unfold qlift0.
        rewrite (qsimpl_lift decl.(qd_type) (S n) 0 #|Δ| #|Γ'|); [| lia | lia].
        replace (#|Δ| + S n) with (S (#|Δ| + n)) by lia.
        eapply qtype_Rel; [exact Hwf_dst | exact Hnth' | exact Hml].
      + rewrite nth_error_app_lt in Hnth; [| exact Hleb].
        assert (Hnth' : nth_error (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) n =
                        Some (qlift_decl #|Δ| (#|Γ'| - S n) decl)).
        { rewrite nth_error_app_lt; [| rewrite qlift_ctx_length; exact Hleb].
          rewrite nth_error_qlift_ctx, Hnth, Nat.add_0_r. reflexivity. }
        unfold qlift0.
        pose proof (qlift_qlift decl.(qd_type) #|Δ| (#|Γ'| - S n) (S n) 0 (Nat.le_0_l _)) as Hlt.
        replace (#|Γ'| - S n + S n) with #|Γ'| in Hlt by lia.
        rewrite <- Hlt.
        eapply qtype_Rel with (decl := qlift_decl #|Δ| (#|Γ'| - S n) decl); [exact Hwf_dst | exact Hnth' | exact Hml].
    - (* qtype_Sort *)
      cbn. apply qtype_Sort; [exact Hwf_dst | exact Hs].
    - (* qtype_Prod *)
      cbn. eapply qtype_Prod; try eassumption.
      + exact (IH _ _ _ _ HA Γ' eq_refl).
      + pose proof (IH _ _ _ _ HB (qvass na ρ s1 A :: Γ') eq_refl) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qtype_Lambda *)
      cbn. eapply qtype_Lambda; try eassumption.
      + exact (IH _ _ _ _ HA Γ' eq_refl).
      + pose proof (IH _ _ _ _ HB (qvass na ρ s1 A :: Γ') eq_refl) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IH _ _ _ _ Ht (qvass na ρ s1 A :: Γ') eq_refl) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qtype_LetIn *)
      cbn [qlift]. rewrite qlift_qsubst1.
      eapply qtype_LetIn; try eassumption.
      + exact (IH _ _ _ _ HB Γ' eq_refl).
      + exact (IH _ _ _ _ Hb Γ' eq_refl).
      + pose proof (IH _ _ _ _ HA (qvdef na ρ s b B :: Γ') eq_refl) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IH _ _ _ _ Ht (qvdef na ρ s b B :: Γ') eq_refl) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qtype_App *)
      cbn [qlift]. rewrite qlift_qsubst1.
      eapply qtype_App; try eassumption.
      + exact (IH _ _ _ _ HA Γ' eq_refl).
      + pose proof (IH _ _ _ _ HB (qvass na ρ sA A :: Γ') eq_refl) as H'.
        cbn [qlift qlift_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + exact (IH _ _ _ _ Ht Γ' eq_refl).
      + exact (IH _ _ _ _ Hu Γ' eq_refl).
    - (* qtype_Const *)
      cbn.
      pose proof (declared_constant_closed_type Hdecl) as Hcl.
      rewrite <- Hft in Hcl.
      rewrite qlift_closed; [| rewrite forget_qsubst_instance, closedn_subst_instance; eapply closed_upwards; [exact Hcl | lia]].
      eapply qtype_Const; try eassumption.
    - (* qtype_Ind *)
      cbn. eapply qtype_Ind; try eassumption.
      rewrite <- (qlift_telescope_closed #|Δ| #|Γ'| (qind_telescope qmdecl qidecl u)
                    (closedn_ctx_upwards 0 #|Γ'| _ (qind_telescope_closed (u := u) Hdi) (Nat.le_0_l _))).
      eapply qctx_inst_qlift; [exact Hargs |].
      intros m x T0 Hx. exact (IH _ _ _ _ Hx Γ' eq_refl).
    - (* qtype_Construct *)
      cbn [qlift].
      pose proof (qctx_inst_length Hargs) as Hlen.
      rewrite qcontext_assumptions_rev in Hlen.
      rewrite (qlift_qcstr_node_type Hdc Hlen).
      eapply qtype_Construct; try eassumption.
      rewrite <- (qlift_telescope_closed #|Δ| #|Γ'| (qcstr_telescope ind qmdecl qcdecl u)
                    (closedn_ctx_upwards 0 #|Γ'| _ (qcstr_telescope_closed (u := u) Hdc) (Nat.le_0_l _))).
      eapply qctx_inst_qlift; [exact Hargs |].
      intros m x T0 Hx. exact (IH _ _ _ _ Hx Γ' eq_refl).
    - (* qtype_Case *)
      cbn [qlift].
      pose proof Hside as [_ [Hwfpred [_ [_ [Hconvpctx _]]]]].
      pose proof (qeq_context_upto_names_length Hconvpctx) as Hplen.
      pose proof (wf_predicate_length_pars Hwfpred) as Hparlen.
      unfold forget_predicate, forget_predicate_gen in Hparlen; cbn in Hparlen.
      rewrite length_map in Hparlen.
      pose proof (qind_predicate_context_closed Hdi) as Hpcl.
      rewrite <- Hparlen in Hpcl.
      unfold qpredctx at 1.
      rewrite (qlift_qcase_type #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices c Hplen Hpcl).
      eapply qtype_Case; try eassumption.
      + cbn [qmap_predicate_k qpreturn].
        rewrite <- (qlift_qcase_predicate_context #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p Hplen Hpcl),
                <- (qcase_predicate_context_length _ _ _ _ _ _ Hplen),
                <- length_app, app_assoc, <- qlift_ctx_app0.
        exact (IH _ _ _ _ Hpret (qpredctx ++ Γ') (app_assoc _ _ _)).
      + unfold qmap_predicate_k; cbn [qpparams qpuinst]. unfold id. rewrite <- map_app.
        exact (IH _ _ _ _ Hc Γ' eq_refl).
      + exact (qcase_side_conditions_lift (fun Γ1 σ1 t1 T1 H1 => IH _ _ _ _ H1 Γ1 eq_refl) HwfΔ Hdi Hside).
      + exact (qcase_branch_typing_lift (fun Γ1 σ1 t1 T1 H1 => IH _ _ _ _ H1 Γ1 eq_refl) HwfΔ Hdi Hplen Hparlen Hbrs).
      + rewrite <- (qlift_qcase_type #|Δ| #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices c Hplen Hpcl).
        exact (IH _ _ _ _ Hcty Γ' eq_refl).
    - (* qtype_Proj *)
      cbn [qlift].
      rewrite (qlift_qproj_type Hdp Hlen).
      eapply qtype_Proj; try eassumption.
      + exact (IH _ _ _ _ Hc Γ' eq_refl).
      + rewrite length_map. exact Hlen.
      + rewrite <- (qlift_telescope_closed #|Δ| #|Γ'| (qsubst_instance_ctx u qmdecl.(qind_params))
                      (closedn_ctx_upwards 0 #|Γ'| _ (qind_params_closed (u := u) Hdp.(qdp_ctor).(qdc_ind)) (Nat.le_0_l _))).
        eapply qctx_inst_qlift; [exact Hpars |].
        intros m x T0 Hx. exact (IH _ _ _ _ Hx Γ' eq_refl).
      + rewrite <- (qlift_qproj_type Hdp Hlen).
        exact (IH _ _ _ _ Hsty Γ' eq_refl).
    - (* qtype_Fix *)
      cbn [qlift].
      assert (Hfmfix : List.map (forget_def forget) (List.map (qlift_def (qlift #|Δ|) #|Γ'| (#|mfix| + #|Γ'|)) mfix) =
                       rename_mfix (List.map (forget_def forget) mfix) (lift_renaming #|Δ| #|Γ'|)).
      { unfold rename_mfix. rewrite !map_map. apply map_ext. intro d.
        destruct d; unfold forget_def, qlift_def, map_def; cbn.
        rewrite !forget_qlift, !lift_rename, length_map.
        f_equal. apply rename_ext. intro j. unfold shiftn, rshiftk, lift_renaming.
        destruct (Nat.ltb_spec j #|mfix|); destruct (Nat.leb_spec (#|mfix| + #|Γ'|) j);
          destruct (Nat.leb_spec #|Γ'| (j - #|mfix|)); lia. }
      eapply qtype_Fix with (decl := qlift_def (qlift #|Δ|) #|Γ'| (#|mfix| + #|Γ'|) decl).
      + exact Hwf_dst.
      + rewrite Hfmfix.
        eapply (guard_rename Fix (fun _ => true) Σ (wfΣ := wfΣ)); [| exact Hguard].
        eapply urenaming_impl; [| exact (snd Hren)].
        intros ? _. unfold shiftnP. destruct Nat.ltb; reflexivity.
      + rewrite nth_error_map, Hnth. reflexivity.
      + clear -IH Htypes. generalize (#|mfix| + #|Γ'|) as kk. intro kk.
        induction Htypes as [| d ds [Hd Hrel] Hrest IHt]; cbn; [constructor |].
        constructor; [| exact IHt].
        split; [exact (IH _ _ _ _ Hd Γ' eq_refl) | exact Hrel].
      + rewrite <- qlift_ctx_qfix_context, length_map.
        assert (Hfixlen : #|qfix_context mfix| = #|mfix|).
        { unfold qfix_context. rewrite List.length_rev, mapi_length. reflexivity. }
        revert Hfixlen Hbodies. generalize (qfix_context mfix) as fctx. generalize #|mfix| as m.
        intros m fctx Hfixlen Hbodies.
        clear -IH Hfixlen Hbodies.
        induction Hbodies as [| d ds [Hb [Ht Hrel]] Hrest IHb]; cbn; [constructor |].
        constructor; [| exact IHb].
        pose proof (IH _ _ _ _ Hb (fctx ++ Γ') (app_assoc _ _ _)) as Hb'.
        pose proof (IH _ _ _ _ Ht (fctx ++ Γ') (app_assoc _ _ _)) as Ht'.
        rewrite qlift_ctx_app0, length_app, Hfixlen, <- app_assoc in Hb', Ht'.
        unfold qlift0 in *.
        replace (m + #|Γ'|) with (#|Γ'| + m) in Hb', Ht' by lia.
        rewrite <- (qlift_qlift d.(qdef_type) #|Δ| #|Γ'| m 0 (Nat.le_0_l _)) in Hb', Ht'.
        replace (#|Γ'| + m) with (m + #|Γ'|) in Hb', Ht' by lia.
        split; [exact Hb' | split; [exact Ht' | exact Hrel]].
      + rewrite Hfmfix. apply rename_wf_fixpoint. exact Hwffix.
      + rewrite Hfmfix. exact (pcuic_fix_obligations_rename Hren Hguard Hobs).
    - (* qtype_Conv *)
      eapply qtype_Conv.
      + exact (IH _ _ _ _ Ht Γ' eq_refl).
      + exact (IH _ _ _ _ HB Γ' eq_refl).
      + exact (qlift_qconv_gen HwfΔ (fun Γ1 σ1 t1 T1 H1 => IH _ _ _ _ H1 Γ1 eq_refl)
                 _ _ _ _ Hconv Γ' eq_refl Hwf_src).
    - (* qtype_Up *)
      cbn [qlift]. eapply qtype_Up; [exact (IH _ _ _ _ HA Γ' eq_refl) | exact Hs' | exact Hleq].
    - (* qtype_Raise *)
      cbn [qlift]. eapply qtype_Raise; [exact (IH _ _ _ _ Ht Γ' eq_refl) | exact (IH _ _ _ _ HA Γ' eq_refl) | exact Hs' | exact Hleq].
    - (* qtype_Lower *)
      eapply qtype_Lower; [exact (IH _ _ _ _ Ht Γ' eq_refl) | exact (IH _ _ _ _ HA Γ' eq_refl) | exact Hs' | exact Hleq].
  Qed.

  Theorem qlift_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ Γ' t u T} :
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    wf_local Σ (forget_ctx (Γ' ++ Γ)) ->
    qconv Σ Μ (Γ' ++ Γ) t u T ->
    qconv Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| u) (qlift #|Δ| #|Γ'| T).
  Proof.
    intros HwfΔ Hwf_src H.
    exact (qlift_qconv_gen HwfΔ (fun Γ1 σ1 t1 T1 H1 => qlift_typing HwfΔ H1) _ _ _ _ H Γ' eq_refl Hwf_src).
  Qed.

  Corollary qlift_typing_wf_dst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ Γ' σ t T} :
    wf_local Σ (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)) ->
    qtyping Σ Μ (Γ' ++ Γ) σ t T ->
    qtyping Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) σ (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| T).
  Proof.
    intros Hwf Ht.
    apply qlift_typing; [| exact Ht].
    rewrite forget_ctx_app in Hwf.
    exact (fst (All_local_env_app_inv Hwf)).
  Qed.

  Corollary qlift_qconv_wf_dst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ Γ' t u T} :
    wf_local Σ (forget_ctx (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ)) ->
    wf_local Σ (forget_ctx (Γ' ++ Γ)) ->
    qconv Σ Μ (Γ' ++ Γ) t u T ->
    qconv Σ Μ (qlift_ctx #|Δ| 0 Γ' ++ Δ ++ Γ) (qlift #|Δ| #|Γ'| t) (qlift #|Δ| #|Γ'| u) (qlift #|Δ| #|Γ'| T).
  Proof.
    intros Hwf Hwf_src Hc.
    apply qlift_qconv; [| exact Hwf_src | exact Hc].
    rewrite forget_ctx_app in Hwf.
    exact (fst (All_local_env_app_inv Hwf)).
  Qed.

  Corollary qlift0_typing {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ σ t T} :
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    qtyping Σ Μ Γ σ t T ->
    qtyping Σ Μ (Δ ++ Γ) σ (qlift0 #|Δ| t) (qlift0 #|Δ| T).
  Proof.
    intros Hwf Ht. exact (qlift_typing (Γ' := []) Hwf Ht).
  Qed.

  Corollary qlift0_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ t u T} :
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    wf_local Σ (forget_ctx Γ) ->
    qconv Σ Μ Γ t u T ->
    qconv Σ Μ (Δ ++ Γ) (qlift0 #|Δ| t) (qlift0 #|Δ| u) (qlift0 #|Δ| T).
  Proof.
    intros Hwf Hwf_src Hc. exact (qlift_qconv (Γ' := []) Hwf Hwf_src Hc).
  Qed.

End QWeakening.


(* ========================================================================= *)
(** * Section 4: QTT Semiring Substitution                                   *)
(* ========================================================================= *)

(** Exact substitution mode for a variable of multiplicity [ρ] and sort [s]
    under ambient mode [σ]:
    - If [s] is propositional ([Sort.is_propositional s = true]), [qtype_Rel]
      can read a [0]-annotated variable at mode [MMany], so the substituted
      term must be available at mode [σ].
    - Otherwise ([Sort.is_propositional s = false]), [qtype_Rel] enforces
      [σ <= ρ], so [mult_mul σ ρ] suffices. *)
Definition qsubst_mode (σ ρ : mult) (s : sort) : mult :=
  if Sort.is_propositional s then σ else mult_mul σ ρ.

Lemma qsubst_mode_zero ρ s : qsubst_mode MZero ρ s = MZero.
Proof.
  unfold qsubst_mode. destruct (Sort.is_propositional s); [reflexivity | apply mult_mul_zero_l].
Qed.

Lemma qsubst_mode_nonprop σ ρ s :
  Sort.is_propositional s = false ->
  qsubst_mode σ ρ s = mult_mul σ ρ.
Proof.
  intros H. unfold qsubst_mode. rewrite H. reflexivity.
Qed.

Lemma qsubst_mode_mono σ' σ ρ s :
  mult_le σ' σ = true ->
  mult_le (qsubst_mode σ' ρ s) (qsubst_mode σ ρ s) = true.
Proof.
  intros H. unfold qsubst_mode. destruct (Sort.is_propositional s); [exact H |].
  destruct σ', σ, ρ; cbn in *; try reflexivity; discriminate.
Qed.

Lemma qsubst_mode_rel σ σ_env ρ s :
  mult_le σ σ_env = true ->
  mult_le (eff_mode σ s) ρ = true ->
  mult_le σ (qsubst_mode σ_env ρ s) = true.
Proof.
  intros Hle Hml.
  unfold qsubst_mode, eff_mode in *.
  destruct (Sort.is_propositional s); [exact Hle |].
  destruct σ, σ_env, ρ; cbn in *; try reflexivity; discriminate.
Qed.

Lemma eff_mode_le_self σ s : mult_le (eff_mode σ s) σ = true.
Proof.
  unfold eff_mode. destruct (Sort.is_propositional s); [destruct σ; reflexivity | apply mult_le_refl].
Qed.

Lemma mult_mul_le_l σ ρ : mult_le (mult_mul σ ρ) σ = true.
Proof.
  destruct σ, ρ; reflexivity.
Qed.

Lemma qsubst_app_qlift s1 s2 k t :
  qsubst (s1 ++ s2) k (qlift #|s1| k t) = qsubst s2 k t.
Proof.
  revert k. induction t using qterm_rect_all; intros k0;
    try (cbn; reflexivity);
    try (cbn; f_equal; auto; fail).
  - cbn [qlift qsubst].
    destruct (Nat.leb_spec k0 n).
    + destruct (Nat.leb_spec k0 (#|s1| + n)); [| lia].
      replace (#|s1| + n - k0) with (#|s1| + (n - k0)) by lia.
      rewrite nth_error_app_ge; [| lia].
      replace (#|s1| + (n - k0) - #|s1|) with (n - k0) by lia.
      destruct (nth_error s2 (n - k0)); [reflexivity |].
      rewrite length_app. f_equal; lia.
    + destruct (Nat.leb_spec k0 n); [lia | reflexivity].
  - cbn. f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn [qlift qsubst]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * apply IHt.
    + apply IHt0.
    + rewrite map_map. induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      unfold qlift_branch; cbn. f_equal. apply Hbd.
  - cbn. f_equal; [| apply IHt].
    rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite map_map, length_map.
    generalize (#|mfix| + k0) as kk. intro kk.
    induction X as [| x xs [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    unfold qlift_def; cbn. f_equal; [apply Ht | apply Hb].
Qed.

Lemma qsubst_qlift_between s k n t :
  k <= n -> n < k + #|s| ->
  qsubst s k (qlift0 (S n) t) = qlift0 k (qsubst0 (skipn (S (n - k)) s) t).
Proof.
  intros Hge Hlt.
  unfold qlift0, qsubst0.
  rewrite <- (firstn_skipn (S (n - k)) s) at 1.
  assert (Hlen : #|firstn (S (n - k)) s| = S (n - k)) by (rewrite length_firstn; lia).
  replace (S n) with (#|firstn (S (n - k)) s| + k) by lia.
  rewrite <- (qsimpl_lift t k 0 #|firstn (S (n - k)) s| k); [| lia | lia].
  rewrite qsubst_app_qlift.
  pose proof (qcommut_lift_subst_rec t (skipn (S (n - k)) s) k 0 0 (Nat.le_0_l _)) as Hc.
  rewrite Nat.add_0_l in Hc. symmetry; exact Hc.
Qed.

Lemma qsubst_qlift_above s k n t :
  k + #|s| <= n ->
  qsubst s k (qlift0 (S n) t) = qlift0 (S (n - #|s|)) t.
Proof.
  intros Hge. unfold qlift0.
  replace (S n) with (#|s| + S (n - #|s|)) by lia.
  rewrite <- (qsimpl_lift t (S (n - #|s|)) 0 #|s| k); [| lia | lia].
  rewrite <- (app_nil_r s) at 1.
  rewrite qsubst_app_qlift, qsubst_empty. reflexivity.
Qed.

Lemma qctx_inst_qsubst_le {P Q : mult -> qcontext -> qterm -> qterm -> Type} {Γ Γ' σ sub k args Δ} :
  qctx_inst P Γ σ args Δ ->
  (forall m x T, mult_le m σ = true -> P m Γ x T -> Q m Γ' (qsubst sub k x) (qsubst sub k T)) ->
  qctx_inst Q Γ' σ (List.map (qsubst sub k) args) (qsubst_telescope sub k Δ).
Proof.
  intros H Himpl.
  induction H as [| na ρ s t i inst Δ Hi Hrest IH | na ρ s b t inst Δ Hrest IH].
  - cbn. constructor.
  - rewrite qsubst_telescope_cons. cbn [List.map qsubst_decl qvass qd_name qd_mult qd_sort qd_body qd_type option_map].
    apply qctx_inst_ass.
    + apply Himpl; [eapply mult_le_trans; [apply eff_mode_le_self | apply mult_mul_le_l] | exact Hi].
    + rewrite <- qsubst_subst_telescope. exact IH.
  - rewrite qsubst_telescope_cons. cbn [qsubst_decl qvdef qd_name qd_mult qd_sort qd_body qd_type option_map].
    apply qctx_inst_def.
    rewrite <- qsubst_subst_telescope. exact IH.
Defined.

Section QSubstitution.
  Context `{cf : checker_flags} {gc : GuardChecker}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
          {positivity_criterion : PositivityCriterion}
          {positivity_stable : PositivityStable}.
  Local Abbreviation qconv := (qconv0 qtyping).

  (** Parallel QTT substitution telescope [qsubslet Σ Μ Γ σ s Δ]. *)
  Inductive qsubslet (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext) (σ : mult)
    : list qterm -> qcontext -> Type :=
  | qsubslet_nil : qsubslet Σ Μ Γ σ [] []
  | qsubslet_ass s Δ na ρ sA t T :
      qsubslet Σ Μ Γ σ s Δ ->
      qtyping Σ Μ Γ (qsubst_mode σ ρ sA) t (qsubst0 s T) ->
      qsubslet Σ Μ Γ σ (t :: s) (qvass na ρ sA T :: Δ)
  | qsubslet_def s Δ na ρ sA b T :
      qsubslet Σ Μ Γ σ s Δ ->
      qtyping Σ Μ Γ (qsubst_mode σ ρ sA) (qsubst0 s b) (qsubst0 s T) ->
      qsubslet Σ Μ Γ σ (qsubst0 s b :: s) (qvdef na ρ sA b T :: Δ).

  Lemma qsubslet_length {Σ Μ Γ σ s Δ} :
    qsubslet Σ Μ Γ σ s Δ -> #|s| = #|Δ|.
  Proof.
    induction 1; cbn; [reflexivity | f_equal; assumption | f_equal; assumption].
  Qed.

  Lemma qsubslet_mode_mono {Σ Μ Γ σ' σ s Δ} :
    mult_le σ' σ = true ->
    qsubslet Σ Μ Γ σ s Δ ->
    qsubslet Σ Μ Γ σ' s Δ.
  Proof.
    intros Hle H. induction H.
    - constructor.
    - apply qsubslet_ass; [exact IHqsubslet |].
      eapply qtyping_mode_mono; [apply qsubst_mode_mono; exact Hle | exact q].
    - apply qsubslet_def; [exact IHqsubslet |].
      eapply qtyping_mode_mono; [apply qsubst_mode_mono; exact Hle | exact q].
  Qed.

  Lemma qsubslet_forget {Σ Μ Γ σ s Δ} :
    qsubslet Σ Μ Γ σ s Δ ->
    subslet Σ (forget_ctx Γ) (List.map forget s) (forget_ctx Δ).
  Proof.
    induction 1 as [| s Δ na ρ sA t T Hs IH Ht | s Δ na ρ sA b T Hs IH Hb].
    - constructor.
    - cbn [List.map]. rewrite forget_ctx_cons.
      change (forget_decl (qvass na ρ sA T)) with (vass na sA (forget T)).
      constructor; [exact IH |].
      pose proof (forget_typing Ht) as Hty.
      rewrite forget_qsubst0 in Hty. exact Hty.
    - cbn [List.map]. rewrite forget_ctx_cons.
      change (forget_decl (qvdef na ρ sA b T)) with (vdef na sA (forget b) (forget T)).
      rewrite forget_qsubst0.
      constructor; [exact IH |].
      pose proof (forget_typing Hb) as Hty.
      rewrite !forget_qsubst0 in Hty. exact Hty.
  Qed.

  Lemma qsubslet_nth_error {Σ Μ Γ σ s Δ n decl} :
    qsubslet Σ Μ Γ σ s Δ ->
    nth_error Δ n = Some decl ->
    { u : qterm &
      (nth_error s n = Some u) *
      (qtyping Σ Μ Γ (qsubst_mode σ decl.(qd_mult) decl.(qd_sort)) u
         (qsubst0 (skipn (S n) s) decl.(qd_type))) *
      (forall b, decl.(qd_body) = Some b -> u = qsubst0 (skipn (S n) s) b) }%type.
  Proof.
    intros Hs. revert n decl.
    induction Hs as [| s Δ na ρ sA t T Hs IH Ht | s Δ na ρ sA b T Hs IH Hb]; intros [| n] decl Hnth; cbn in *; try discriminate.
    - injection Hnth as <-. cbn.
      exists t. repeat split; [exact Ht | intros b0 Hb0; discriminate].
    - exact (IH n decl Hnth).
    - injection Hnth as <-. cbn.
      exists (qsubst0 s b). repeat split; [exact Hb | intros b0 Hb0; injection Hb0 as <-; reflexivity].
    - exact (IH n decl Hnth).
  Qed.

  Lemma qsubslet_ass_tip {Σ Μ Γ σ na ρ sA t T} :
    qtyping Σ Μ Γ (qsubst_mode σ ρ sA) t T ->
    qsubslet Σ Μ Γ σ [t] [qvass na ρ sA T].
  Proof.
    intros Ht. apply qsubslet_ass; [constructor |].
    unfold qsubst0. rewrite qsubst_empty. exact Ht.
  Qed.

  Lemma qsubslet_def_tip {Σ Μ Γ σ na ρ sA b T} :
    qtyping Σ Μ Γ (qsubst_mode σ ρ sA) b T ->
    qsubslet Σ Μ Γ σ [b] [qvdef na ρ sA b T].
  Proof.
    intros Hb.
    rewrite <- (qsubst_empty 0 b) at 1.
    change (qsubst [] 0 b) with (qsubst0 [] b).
    apply qsubslet_def; [constructor |].
    unfold qsubst0. rewrite !qsubst_empty. exact Hb.
  Qed.

  Lemma qsubstitution_wf_local {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ Γ' σ s} :
    qsubslet Σ Μ Γ σ s Δ ->
    wf_local Σ (forget_ctx (Γ' ++ Δ ++ Γ)) ->
    wf_local Σ (forget_ctx (qsubst_ctx s 0 Γ' ++ Γ)).
  Proof.
    intros Hs Hwf.
    rewrite !forget_ctx_app, forget_qsubst_ctx.
    rewrite !forget_ctx_app in Hwf.
    exact (substitution_wf_local (Γ := forget_ctx Γ) (Γ' := forget_ctx Δ) (Δ := forget_ctx Γ')
             (qsubslet_forget Hs) Hwf).
  Qed.

  Lemma qsubstitution_well_subst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ Γ' σ s} :
    qsubslet Σ Μ Γ σ s Δ ->
    wf_local Σ (forget_ctx (qsubst_ctx s 0 Γ' ++ Γ)) ->
    well_subst Σ (forget_ctx (Γ' ++ Δ ++ Γ))
      (Upn #|Γ'| (List.map forget s ⋅n ids))
      (forget_ctx (qsubst_ctx s 0 Γ' ++ Γ)).
  Proof.
    intros Hs Hwf.
    rewrite !forget_ctx_app, forget_qsubst_ctx in Hwf.
    rewrite !forget_ctx_app, forget_qsubst_ctx.
    rewrite <- (forget_ctx_length Γ').
    exact (subslet_well_subst (Γ := forget_ctx Γ) (Γ' := forget_ctx Δ) (Δ := forget_ctx Γ')
             (qsubslet_forget Hs) Hwf).
  Qed.

  Lemma pcuic_is_relevant_inst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Δ σ T} :
    wf_local Σ Δ ->
    well_subst Σ Γ σ Δ ->
    is_relevant typing Σ Γ T ->
    is_relevant typing Σ Δ (inst σ T).
  Proof.
    intros Hwf Hws [s [Ht Hr]].
    exists s. split; [| exact Hr].
    change (tSort s) with (inst σ (tSort s)).
    eapply type_inst; [exact Hwf | exact Hws | exact Ht].
  Qed.

  Lemma pcuic_is_irrelevant_inst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Δ σ T} :
    wf_local Σ Δ ->
    well_subst Σ Γ σ Δ ->
    is_irrelevant typing Σ Γ T ->
    is_irrelevant typing Σ Δ (inst σ T).
  Proof.
    intros Hwf Hws [s [Ht Hr]].
    exists s. split; [| exact Hr].
    change (tSort s) with (inst σ (tSort s)).
    eapply type_inst; [exact Hwf | exact Hws | exact Ht].
  Qed.

  Lemma pcuic_fix_obligations_inst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ Δ σ mfix} :
    wf_local Σ Δ ->
    well_subst Σ Γ σ Δ ->
    fix_guard Σ Γ mfix ->
    All (fun ob => on_obligation (typing Σ) Γ ob) (guard_obligations Σ mfix) ->
    All (fun ob => on_obligation (typing Σ) Δ ob) (guard_obligations Σ (inst_mfix mfix σ)).
  Proof.
    intros Hwf Hws Hguard Hobs.
    eapply (fix_obligations_All_inst (pc := positivity_criterion) Σ wfΣ Γ mfix σ
              (P := fun ob => on_obligation (typing Σ) Γ ob)
              (Q := fun ob => on_obligation (typing Σ) Δ ob) Hguard Hobs).
    - intros ob [H1 H2]. split.
      + rewrite ob_lambda_inst, ob_pi_inst.
        eapply type_inst; [exact Hwf | exact Hws | exact H1].
      + rewrite ob_pi_inst, ob_pi_sort_inst.
        change (tSort (ob_pi_sort ob)) with (inst σ (tSort (ob_pi_sort ob))).
        eapply type_inst; [exact Hwf | exact Hws | exact H2].
    - intros ob Hob; exact Hob.
  Qed.

  Lemma qcase_side_conditions_subst {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ Δ Γ' σ_env s ci p ps mdecl idecl qmdecl qidecl indices}
    (Hs : qsubslet Σ Μ Γ σ_env s Δ)
    (IHty : forall Γ1 σ t T, mult_le σ σ_env = true -> qtyping Σ Μ (Γ1 ++ Δ ++ Γ) σ t T ->
              qtyping Σ Μ (qsubst_ctx s 0 Γ1 ++ Γ) σ (qsubst s #|Γ1| t) (qsubst s #|Γ1| T))
    (Hdi : qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl) :
    let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
    let p' := qmap_predicate_k id (qsubst s) #|Γ'| p in
    let qpredctx' := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p' in
    qcase_side_conditions qtyping Σ Μ (Γ' ++ Δ ++ Γ) ci p ps mdecl idecl qmdecl qidecl indices qpredctx ->
    qcase_side_conditions qtyping Σ Μ (qsubst_ctx s 0 Γ' ++ Γ) ci p' ps mdecl idecl qmdecl qidecl
      (List.map (qsubst s #|Γ'|) indices) qpredctx'.
  Proof.
    intros qpredctx p' qpredctx'
      [Hnpars [Hwfpred [Hcons [Hwfpctx [Hconvpctx [Halim [Hrel [Hindinst [Hncof [Hnoeta [Hindeq Hsorteq]]]]]]]]]]].
    pose proof (qeq_context_upto_names_length Hconvpctx) as Hplen.
    pose proof (wf_predicate_length_pars Hwfpred) as Hparlen.
    unfold forget_predicate, forget_predicate_gen in Hparlen; cbn in Hparlen.
    rewrite length_map in Hparlen.
    pose proof (qind_predicate_context_closed Hdi) as Hpcl.
    rewrite <- Hparlen in Hpcl.
    split; [exact Hnpars |].
    split; [exact (wf_predicate_qmap_predicate_k _ _ _ _ _ Hwfpred) |].
    split; [exact Hcons |].
    split.
    - unfold qpredctx', p'.
      rewrite <- (qsubst_qcase_predicate_context s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p Hplen Hpcl).
      rewrite app_assoc, <- qsubst_ctx_app0.
      eapply (qsubstitution_wf_local Hs). rewrite <- app_assoc. exact Hwfpctx.
    - split; [exact Hconvpctx |].
      split; [exact Halim |].
      split; [exact Hrel |].
      split.
      + unfold p', qmap_predicate_k; cbn [qpparams qpuinst]. unfold id.
        rewrite <- map_app.
        rewrite <- (qsubst_telescope_closed s #|Γ'| (qind_telescope qmdecl qidecl p.(qpuinst))
                      (closedn_ctx_upwards 0 #|Γ'| _ (qind_telescope_closed (u := p.(qpuinst)) Hdi) (Nat.le_0_l _))).
        eapply qctx_inst_qsubst_le; [exact Hindinst |].
        intros m x T Hm Hx.
        exact (IHty Γ' m x T (mult_le_trans _ _ _ Hm (mult_le_zero_l σ_env)) Hx).
      + split; [exact Hncof |].
        split; [exact Hnoeta |].
        split; [unfold p'; cbn; rewrite Hindeq; reflexivity | exact Hsorteq].
  Defined.

  Lemma qcase_branch_typing_subst {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ Δ Γ' σ_env σ_br s ci p ps mdecl idecl qmdecl qidecl brs}
    (Hs : qsubslet Σ Μ Γ σ_env s Δ)
    (Hle_br : mult_le σ_br σ_env = true)
    (IHty : forall Γ1 σ t T, mult_le σ σ_env = true -> qtyping Σ Μ (Γ1 ++ Δ ++ Γ) σ t T ->
              qtyping Σ Μ (qsubst_ctx s 0 Γ1 ++ Γ) σ (qsubst s #|Γ1| t) (qsubst s #|Γ1| T))
    (Hdi : qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl)
    (Hplen : #|p.(qpcontext)| = #|qind_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl|)
    (Hparlen : #|p.(qpparams)| = mdecl.(ind_npars)) :
    let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
    let qptm := qcase_motive qpredctx p in
    let p' := qmap_predicate_k id (qsubst s) #|Γ'| p in
    let qpredctx' := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p' in
    let qptm' := qcase_motive qpredctx' p' in
    qcase_branch_typing qtyping Σ Μ (Γ' ++ Δ ++ Γ) σ_br ci p ps mdecl idecl qmdecl qidecl qptm brs ->
    qcase_branch_typing qtyping Σ Μ (qsubst_ctx s 0 Γ' ++ Γ) σ_br ci p' ps mdecl idecl qmdecl qidecl qptm'
      (List.map (qlift_branch (qsubst s) #|Γ'|) brs).
  Proof.
    intros qpredctx qptm p' qpredctx' qptm' [Hwfbrs Hbrs].
    pose proof (qind_predicate_context_closed Hdi) as Hpcl.
    rewrite <- Hparlen in Hpcl.
    split; [apply wf_branches_qlift_branch; exact Hwfbrs |].
    refine ((fix IHbr idx0 qcds0 brs0
      (Hsub : forall j qcd, nth_error qcds0 j = Some qcd -> nth_error qidecl.(qind_ctors) (idx0 + j) = Some qcd)
      (Hb : All2i (fun i qcdecl (br : qbranch qterm) =>
        qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl) ×
        let qbrctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm i qcdecl in
        wf_local Σ (forget_ctx (qbrctxty.1 ++ Γ' ++ Δ ++ Γ)) ×
        qtyping Σ Μ (qbrctxty.1 ++ Γ' ++ Δ ++ Γ) σ_br br.(qb_body) qbrctxty.2 ×
        qtyping Σ Μ (qbrctxty.1 ++ Γ' ++ Δ ++ Γ) MZero qbrctxty.2 (qSort ps)) idx0 qcds0 brs0)
      {struct Hb} :
      All2i (fun i qcdecl (br : qbranch qterm) =>
        qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl) ×
        let qbrctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p' br qptm' i qcdecl in
        wf_local Σ (forget_ctx (qbrctxty.1 ++ qsubst_ctx s 0 Γ' ++ Γ)) ×
        qtyping Σ Μ (qbrctxty.1 ++ qsubst_ctx s 0 Γ' ++ Γ) σ_br br.(qb_body) qbrctxty.2 ×
        qtyping Σ Μ (qbrctxty.1 ++ qsubst_ctx s 0 Γ' ++ Γ) MZero qbrctxty.2 (qSort ps))
        idx0 qcds0 (List.map (qlift_branch (qsubst s) #|Γ'|) brs0) :=
      match Hb in All2i _ _ qcds1 brs1 return
        (forall j qcd, nth_error qcds1 j = Some qcd -> nth_error qidecl.(qind_ctors) (idx0 + j) = Some qcd) ->
        All2i _ idx0 qcds1 (List.map (qlift_branch (qsubst s) #|Γ'|) brs1)
      with
      | All2i_nil => fun _ => All2i_nil
      | All2i_cons qcd br qcds1 brs1 (Hbeq, (Hwf_b, (Hbody, Hty_b))) Hrest => fun Hsub0 =>
          let Hnth0 : nth_error qidecl.(qind_ctors) idx0 = Some qcd :=
            eq_rect (idx0 + 0) (fun k => nth_error qidecl.(qind_ctors) k = Some qcd)
              (Hsub0 0 qcd eq_refl) idx0 (Nat.add_0_r idx0) in
          let Hdc := projT2 (qdeclared_inductive_nth_qctor Hdi Hnth0) in
          _
      end Hsub) 0 qidecl.(qind_ctors) brs (fun j qcd H => H) Hbrs).
    constructor.
    - pose proof (qeq_context_upto_names_length Hbeq) as Hblen.
      pose proof (qcstr_branch_context_closed Hdc) as Hbcl.
      rewrite <- Hparlen in Hbcl.
      pose proof (qcstr_indices_expand_closed (u := p.(qpuinst)) Hdc) as Hicl.
      rewrite <- Hparlen in Hicl.
      pose proof (qsubst_qcase_branch_type s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p br idx0 qcd
                    Hplen Hblen Hpcl Hbcl Hicl) as Hbr_eq.
      set (brctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm idx0 qcd) in *.
      set (brctxty' := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p' (qlift_branch (qsubst s) #|Γ'| br) qptm' idx0 qcd) in *.
      assert (Hbr1 : brctxty'.1 = qsubst_ctx s #|Γ'| brctxty.1) by exact (f_equal fst (eq_sym Hbr_eq)).
      assert (Hbr2 : brctxty'.2 = qsubst s (#|qcd.(qcstr_args)| + #|Γ'|) brctxty.2) by exact (f_equal snd (eq_sym Hbr_eq)).
      assert (Hbr1_len : #|brctxty.1| = #|br.(qb_ctx)|).
      { unfold brctxty, qcase_branch_type, qcase_branch_type_gen; cbn [fst].
        unfold qcase_branch_context, qcase_branch_context_gen, qpre_case_branch_context_gen,
               qforget_types, qinst_case_context.
        rewrite map2_length; [rewrite length_map; reflexivity |].
        rewrite length_map, qsubst_ctx_length, qsubst_instance_ctx_length. exact Hblen. }
      assert (Hblen_args : #|br.(qb_ctx)| = #|qcd.(qcstr_args)|).
      { rewrite Hblen. unfold qcstr_branch_context. rewrite qexpand_lets_ctx_length. reflexivity. }
      split; [exact Hbeq |].
      split.
      + rewrite Hbr1, app_assoc, <- qsubst_ctx_app0.
        eapply (qsubstitution_wf_local Hs). rewrite <- app_assoc. exact Hwf_b.
      + split.
        * cbn [qb_body qlift_branch].
          rewrite Hbr1, Hbr2, <- Hblen_args, <- Hbr1_len, <- length_app, app_assoc, <- qsubst_ctx_app0.
          exact (IHty (brctxty.1 ++ Γ') σ_br br.(qb_body) brctxty.2 Hle_br
                   (eq_rect _ (fun G => qtyping Σ Μ G _ _ _) Hbody _ (app_assoc _ _ _))).
        * rewrite Hbr1, Hbr2, <- Hblen_args, <- Hbr1_len, <- length_app, app_assoc, <- qsubst_ctx_app0.
          exact (IHty (brctxty.1 ++ Γ') MZero brctxty.2 (qSort ps) (mult_le_zero_l _)
                   (eq_rect _ (fun G => qtyping Σ Μ G _ _ _) Hty_b _ (app_assoc _ _ _))).
    - apply (IHbr (S idx0) qcds1 brs1 (fun j qcd Hj =>
        eq_rect (idx0 + S j) (fun k => nth_error qidecl.(qind_ctors) k = Some qcd)
          (Hsub0 (S j) qcd Hj) (S idx0 + j) (eq_sym (Nat.add_succ_comm idx0 j))) Hrest).
  Defined.

  Theorem qsubst_qconv_gen {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ σ_env s}
    (Hs : qsubslet Σ Μ Γ σ_env s Δ)
    (IHty : forall Γ' σ t T, mult_le σ σ_env = true -> qtyping Σ Μ (Γ' ++ Δ ++ Γ) σ t T ->
              qtyping Σ Μ (qsubst_ctx s 0 Γ' ++ Γ) σ (qsubst s #|Γ'| t) (qsubst s #|Γ'| T)) :
    forall Γ0 t u T,
      qconv Σ Μ Γ0 t u T ->
      forall Γ',
        Γ0 = Γ' ++ Δ ++ Γ ->
        wf_local Σ (forget_ctx (Γ' ++ Δ ++ Γ)) ->
        qconv Σ Μ (qsubst_ctx s 0 Γ' ++ Γ) (qsubst s #|Γ'| t) (qsubst s #|Γ'| u) (qsubst s #|Γ'| T).
  Proof.
    fix IHc 5.
    intros Γ0 t u T H Γ' Heq Hwf_src.
    pose proof (Hwf_dst := qsubstitution_wf_local Hs Hwf_src).
    pose proof (Hws := qsubstitution_well_subst Hs Hwf_dst).
    pose proof (Hslen := qsubslet_length Hs).
    revert Γ' Heq Hwf_src Hwf_dst Hws.
    destruct H as [
      t u v A Hcl H1 H2
    | t u A H1
    | t A Ht
    | t u A B s0 Htu HB HAB
    | s0 s' Hwf Hs0 Hs' Heq_s
    | c decl u u' qT Hwf Hdecl Hu Hu' Hcmp Hqt Hft
    | i u u' args args' mdecl idecl qmdecl qidecl Hwf Hdi Hu Hu' Hcmp Hargs
    | i k u u' args args' mdecl idecl cdecl qmdecl qidecl qcdecl Hwf Hdc Hu Hu' Hcmp Hargs
    | na na' ρ a a' b b' s1 s1' s2 s2' Hna Hs1 Hwfs1 Hs2 Hwfs2 Ha Hrel Hca Hcb
    | na na' ρ ty ty' codom codom' s0 s' s2 s2' t t' Hna Hs0 Hwfs Hs2 Hwfs2 Hty Hrel Hcty Hcc Hct
    | na na' ρ t t' ty ty' codom codom' s0 s' s2 s2' u u' Hna Hs0 Hwfs Hs2 Hwfs2 Ht Hty Hrel Hct Hcty Hcc Hcu
    | na na' ρ t t' u u' A A' B B' sA sA' sB sB' Hna HsA HwfsA HsB HwfsB HA Hrel HcA HcB Hct Hcu
    | ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl qmdecl qidecl
        qpredctx qptm qpredctx' qptm'
        Hdi Hps Hpret Hside Hbrty Hres Hpret' Hside' Hbrty' Htel Hcmp Hpctx Hcret Hcc Hcbrs Hright
    | p c c' u u' mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args args' fm s0 s'
        Hdp Hfm Hs0 Hwfs Hcmp Hu Hu' Hlen Hsty Hpars Hcc Heqs
    | na ρ A t a B sA sB na' A' B' sA' sB' HA Hrel HB Ht Ha Hlam
    | na ρ A t a B sA sB Ha HA Hrel Ht HB
    | i body decl Hwf Hnth Hbody
    | c decl body qbody qT u Hdecl Hcst Hft Hbd Hqbd Hfb
    | ci mdecl idecl cdecl qmdecl qidecl qcdecl c u args p ps brs br indices qpredctx qptm
        Hdc Hcmp Hrel Hc Hirr Hargs Hnode Hpret Hside Hbrs Hcty Hbr Hlen
    | p u pars fm s0 mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args u' arg T
        Hp Harg Hnth Hdp Hargs Hnode
    | mfix idx args narg fn arg Targ T Hfix Hunf Hctor Hnth Harg Hrel
    | t u A Ht Hu Hirr
    | na ρ t u A B sA sB HA Hrel HB Ht Hu Heta
    | t u A s0 s' Htu HA Hs' Hleq
    | t u A s0 s' Htu HA Hs' Hleq
    | A A' s0 s' t t' Hs0 Hs' Ht Ht' Hst Hs't' Hleq1 Hleq2 HAA'
    | A s0 s' HA Hs' Heq_s
    | A s0 s' s'' HA Hs' Hs'' Hleq1 Hleq2
    ]; intros Γ' Heq Hwf_src Hwf_dst Hws; subst Γ0.
    - (* qconv_Trans *)
      eapply qconv_Trans.
      + exact (wf_local_closed_context Hwf_dst).
      + exact (IHc _ _ _ _ H1 Γ' eq_refl Hwf_src).
      + exact (IHc _ _ _ _ H2 Γ' eq_refl Hwf_src).
    - (* qconv_Sym *)
      apply qconv_Sym. exact (IHc _ _ _ _ H1 Γ' eq_refl Hwf_src).
    - (* qconv_Refl *)
      apply qconv_Refl. exact (IHty Γ' MZero t A (mult_le_zero_l _) Ht).
    - (* qconv_Conv *)
      eapply qconv_Conv.
      + exact (IHc _ _ _ _ Htu Γ' eq_refl Hwf_src).
      + exact (IHty Γ' MZero B (qSort s0) (mult_le_zero_l _) HB).
      + exact (IHc _ _ _ _ HAB Γ' eq_refl Hwf_src).
    - (* qconv_Sort *)
      cbn. apply qconv_Sort; assumption.
    - (* qconv_Const *)
      cbn.
      pose proof (declared_constant_closed_type Hdecl) as Hcl.
      rewrite <- Hft in Hcl.
      rewrite qsubst_closed; [| rewrite forget_qsubst_instance, closedn_subst_instance; eapply closed_upwards; [exact Hcl | lia]].
      eapply qconv_Const; try eassumption.
    - (* qconv_Ind *)
      cbn. eapply qconv_Ind; try eassumption.
      rewrite <- (qsubst_telescope_closed s #|Γ'| (qind_telescope qmdecl qidecl u)
                    (closedn_ctx_upwards 0 #|Γ'| _ (qind_telescope_closed (u := u) Hdi) (Nat.le_0_l _))).
      eapply qconv_ctx_inst_qsubst; [exact Hargs |].
      intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy Γ' eq_refl Hwf_src).
    - (* qconv_Construct *)
      cbn [qsubst].
      pose proof (qconv_ctx_inst_length Hargs) as [Hlen _].
      rewrite qcontext_assumptions_rev in Hlen.
      rewrite (qsubst_qcstr_node_type Hdc Hlen).
      eapply qconv_Construct; try eassumption.
      rewrite <- (qsubst_telescope_closed s #|Γ'| (qcstr_telescope i qmdecl qcdecl u)
                    (closedn_ctx_upwards 0 #|Γ'| _ (qcstr_telescope_closed (u := u) Hdc) (Nat.le_0_l _))).
      eapply qconv_ctx_inst_qsubst; [exact Hargs |].
      intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy Γ' eq_refl Hwf_src).
    - (* qconv_Prod *)
      cbn. eapply qconv_Prod; try eassumption.
      + exact (IHty Γ' MZero a (qSort s1) (mult_le_zero_l _) Ha).
      + exact (IHc _ _ _ _ Hca Γ' eq_refl Hwf_src).
      + pose proof (IHc _ _ _ _ Hcb (qvass na ρ s1 a :: Γ') eq_refl (qwf_local_vass Hwf_src Ha Hrel)) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qconv_Lambda *)
      cbn. eapply qconv_Lambda; try eassumption.
      + exact (IHty Γ' MZero ty (qSort s0) (mult_le_zero_l _) Hty).
      + exact (IHc _ _ _ _ Hcty Γ' eq_refl Hwf_src).
      + pose proof (IHc _ _ _ _ Hcc (qvass na ρ s0 ty :: Γ') eq_refl (qwf_local_vass Hwf_src Hty Hrel)) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IHc _ _ _ _ Hct (qvass na ρ s0 ty :: Γ') eq_refl (qwf_local_vass Hwf_src Hty Hrel)) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qconv_LetIn *)
      cbn [qsubst]. rewrite qsubst_qsubst1.
      pose proof (Hwf_ext := qwf_local_vdef (ρ := ρ) Hwf_src Ht Hty Hrel).
      eapply qconv_LetIn; try eassumption.
      + exact (IHty Γ' MZero t ty (mult_le_zero_l _) Ht).
      + exact (IHty Γ' MZero ty (qSort s0) (mult_le_zero_l _) Hty).
      + exact (IHc _ _ _ _ Hct Γ' eq_refl Hwf_src).
      + exact (IHc _ _ _ _ Hcty Γ' eq_refl Hwf_src).
      + pose proof (IHc _ _ _ _ Hcc (qvdef na ρ s0 t ty :: Γ') eq_refl Hwf_ext) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IHc _ _ _ _ Hcu (qvdef na ρ s0 t ty :: Γ') eq_refl Hwf_ext) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qconv_App *)
      cbn [qsubst]. rewrite qsubst_qsubst1.
      pose proof (Hwf_ext := qwf_local_vass (ρ := ρ) Hwf_src HA Hrel).
      eapply qconv_App; try eassumption.
      + exact (IHty Γ' MZero A (qSort sA) (mult_le_zero_l _) HA).
      + exact (IHc _ _ _ _ HcA Γ' eq_refl Hwf_src).
      + pose proof (IHc _ _ _ _ HcB (qvass na ρ sA A :: Γ') eq_refl Hwf_ext) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + exact (IHc _ _ _ _ Hct Γ' eq_refl Hwf_src).
      + exact (IHc _ _ _ _ Hcu Γ' eq_refl Hwf_src).
    - (* qconv_Case *)
      cbn [qsubst].
      pose proof Hside as [_ [Hwfpred [_ [Hwfpctx [Hconvpctx [_ [_ [_ [_ [_ [Hindeq _]]]]]]]]]]].
      pose proof Hside' as [_ [Hwfpred' [_ [_ [Hconvpctx' _]]]]].
      pose proof (qeq_context_upto_names_length Hconvpctx) as Hplen.
      pose proof (qeq_context_upto_names_length Hconvpctx') as Hplen'.
      pose proof (wf_predicate_length_pars Hwfpred) as Hparlen.
      unfold forget_predicate, forget_predicate_gen in Hparlen; cbn in Hparlen.
      rewrite length_map in Hparlen.
      pose proof (wf_predicate_length_pars Hwfpred') as Hparlen'.
      unfold forget_predicate, forget_predicate_gen in Hparlen'; cbn in Hparlen'.
      rewrite length_map in Hparlen'.
      pose proof (qind_predicate_context_closed Hdi) as Hpcl0.
      pose proof Hpcl0 as Hpcl. rewrite <- Hparlen in Hpcl.
      pose proof Hpcl0 as Hpcl'. rewrite <- Hparlen' in Hpcl'.
      set (p_s := qmap_predicate_k id (qsubst s) #|Γ'| p).
      set (p'_s := qmap_predicate_k id (qsubst s) #|Γ'| p').
      unfold qpredctx at 1.
      rewrite (qsubst_qcase_type s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices c Hplen Hpcl).
      assert (Hbr3_sig :
        { typs' : list qterm &
          All3 (fun br br' ty =>
            qeq_context_upto_names br.(qb_ctx) br'.(qb_ctx) ×
            qconv Σ Μ (qinst_case_branch_context p_s br ++ qsubst_ctx s 0 Γ' ++ Γ)
              br.(qb_body) br'.(qb_body) ty)
            (List.map (qlift_branch (qsubst s) #|Γ'|) brs)
            (List.map (qlift_branch (qsubst s) #|Γ'|) brs')
            typs' }).
      { destruct Hbrty as [_ Hbrty_all].
        refine ((fix IHbr3 idx0 qcds0 brs0 brs0' typs0
          (Hsub : forall j qcd, nth_error qcds0 j = Some qcd -> nth_error qidecl.(qind_ctors) (idx0 + j) = Some qcd)
          (Hb : All2i (fun i qcdecl (br : qbranch qterm) =>
            qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl) ×
            let qbrctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm i qcdecl in
            wf_local Σ (forget_ctx (qbrctxty.1 ++ Γ' ++ Δ ++ Γ)) ×
            qtyping Σ Μ (qbrctxty.1 ++ Γ' ++ Δ ++ Γ) MZero br.(qb_body) qbrctxty.2 ×
            qtyping Σ Μ (qbrctxty.1 ++ Γ' ++ Δ ++ Γ) MZero qbrctxty.2 (qSort ps)) idx0 qcds0 brs0)
          (Hc : All3 (fun br br' ty =>
            qeq_context_upto_names br.(qb_ctx) br'.(qb_ctx) ×
            qconv Σ Μ (qinst_case_branch_context p br ++ Γ' ++ Δ ++ Γ) br.(qb_body) br'.(qb_body) ty)
            brs0 brs0' typs0)
          {struct Hc} :
          { typs' : list qterm &
            All3 (fun br br' ty =>
              qeq_context_upto_names br.(qb_ctx) br'.(qb_ctx) ×
              qconv Σ Μ (qinst_case_branch_context p_s br ++ qsubst_ctx s 0 Γ' ++ Γ)
                br.(qb_body) br'.(qb_body) ty)
              (List.map (qlift_branch (qsubst s) #|Γ'|) brs0)
              (List.map (qlift_branch (qsubst s) #|Γ'|) brs0')
              typs' } :=
          match Hc in All3 _ brs1 brs1' typs1 return
            All2i _ idx0 qcds0 brs1 ->
            { typs' : list qterm &
              All3 _ (List.map (qlift_branch (qsubst s) #|Γ'|) brs1)
                     (List.map (qlift_branch (qsubst s) #|Γ'|) brs1')
                     typs' }
          with
          | All3_nil => fun _ => existT _ [] All3_nil
          | All3_cons br br' ty brs1 brs1' typs1 (Hbctx, Hbbod) Hrest => fun Hb1 =>
              match Hb1 in All2i _ _ qcds2 brs2 return
                brs2 = br :: brs1 ->
                (forall j qcd, nth_error qcds2 j = Some qcd -> nth_error qidecl.(qind_ctors) (idx0 + j) = Some qcd) ->
                { typs' : list qterm &
                  All3 _ (List.map (qlift_branch (qsubst s) #|Γ'|) (br :: brs1))
                         (List.map (qlift_branch (qsubst s) #|Γ'|) (br' :: brs1'))
                         typs' }
              with
              | All2i_nil => fun Heq2 _ =>
                  False_rect _ (match Heq2 in _ = l return match l with [] => True | _ :: _ => False end with eq_refl => I end)
              | All2i_cons qcd br0 qcds2 brs2 (Hbeq, (Hwf_b, _)) Hb_rest => fun Heq2 Hsub2 =>
                  let '(Hbr_eq, Hbrs_eq) :=
                    (f_equal (hd br) Heq2, f_equal (@tl _) Heq2) in
                  _
              end eq_refl Hsub
          end Hb) 0 qidecl.(qind_ctors) brs brs' typs (fun j qcd H => H) Hbrty_all Hcbrs).
        cbn in Hbr_eq, Hbrs_eq. subst br0 brs2.
        pose proof (Hnth0 := eq_rect (idx0 + 0) (fun k => nth_error qidecl.(qind_ctors) k = Some qcd)
                               (Hsub2 0 qcd eq_refl) idx0 (Nat.add_0_r idx0)).
        pose proof (Hdc := projT2 (qdeclared_inductive_nth_qctor Hdi Hnth0)).
        pose proof (qcstr_branch_context_closed Hdc) as Hbcl.
        rewrite <- Hparlen, <- (qeq_context_upto_names_closedn_ctx Hbeq) in Hbcl.
        assert (Hwf_inst : wf_local Σ (forget_ctx ((qinst_case_branch_context p br ++ Γ') ++ Δ ++ Γ))).
        { rewrite <- app_assoc.
          rewrite <- (qcase_branch_context_eq ci.(ci_ind) qmdecl qcd p br Hbeq).
          exact Hwf_b. }
        pose proof (IHc _ _ _ _ Hbbod (qinst_case_branch_context p br ++ Γ') (app_assoc _ _ _) Hwf_inst) as Hbbod'.
        rewrite qsubst_ctx_app0, length_app,
                (qsubst_qinst_case_branch_context s #|Γ'| p br Hbcl) in Hbbod'.
        change #|qinst_case_branch_context p br| with #|qinst_case_context p.(qpparams) p.(qpuinst) br.(qb_ctx)| in Hbbod'.
        rewrite qinst_case_context_length in Hbbod'.
        destruct (IHbr3 (S idx0) qcds2 brs1 brs1' typs1
                    (fun j qcd0 Hj =>
                      eq_rect (idx0 + S j) (fun k => nth_error qidecl.(qind_ctors) k = Some qcd0)
                        (Hsub2 (S j) qcd0 Hj) (S idx0 + j) (eq_sym (Nat.add_succ_comm idx0 j)))
                    Hb_rest Hrest) as [typs1' Hrest'].
        exists (qsubst s (#|br.(qb_ctx)| + #|Γ'|) ty :: typs1').
        cbn [List.map]. constructor; [| exact Hrest'].
        split; [exact Hbctx |].
        cbn [qb_body qlift_branch]. rewrite <- (qeq_context_upto_names_length Hbctx).
        rewrite <- app_assoc in Hbbod'. exact Hbbod'. }
      destruct Hbr3_sig as [typs' Hcbrs'].
      eapply qconv_Case with (typs := typs'); try eassumption.
      + unfold p_s; cbn [qmap_predicate_k qpreturn].
        rewrite <- (qsubst_qcase_predicate_context s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p Hplen Hpcl),
                <- (qcase_predicate_context_length _ _ _ _ _ _ Hplen),
                <- length_app, app_assoc, <- qsubst_ctx_app0.
        exact (IHty (qpredctx ++ Γ') MZero p.(qpreturn) (qSort ps) (mult_le_zero_l _)
                 (eq_rect _ (fun G => qtyping Σ Μ G _ _ _) Hpret _ (app_assoc _ _ _))).
      + exact (qcase_side_conditions_subst Hs IHty Hdi Hside).
      + exact (qcase_branch_typing_subst Hs (mult_le_zero_l _) IHty Hdi Hplen Hparlen Hbrty).
      + rewrite <- (qsubst_qcase_type s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices c Hplen Hpcl).
        exact (IHty Γ' MZero (qcase_type qpredctx p indices c) (qSort ps) (mult_le_zero_l _) Hres).
      + unfold p'_s; cbn [qmap_predicate_k qpreturn].
        rewrite <- (qsubst_qcase_predicate_context s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p' Hplen' Hpcl'),
                <- (qcase_predicate_context_length _ _ _ _ _ _ Hplen'),
                <- length_app, app_assoc, <- qsubst_ctx_app0.
        exact (IHty (qpredctx' ++ Γ') MZero p'.(qpreturn) (qSort ps') (mult_le_zero_l _)
                 (eq_rect _ (fun G => qtyping Σ Μ G _ _ _) Hpret' _ (app_assoc _ _ _))).
      + exact (qcase_side_conditions_subst Hs IHty Hdi Hside').
      + exact (qcase_branch_typing_subst Hs (mult_le_zero_l _) IHty Hdi Hplen' Hparlen' Hbrty').
      + unfold p_s, p'_s, qmap_predicate_k; cbn [qpparams qpindices qpuinst]. unfold id.
        rewrite <- !map_app.
        rewrite <- (qsubst_telescope_closed s #|Γ'| (qind_telescope qmdecl qidecl p.(qpuinst))
                      (closedn_ctx_upwards 0 #|Γ'| _ (qind_telescope_closed (u := p.(qpuinst)) Hdi) (Nat.le_0_l _))).
        eapply qconv_ctx_inst_qsubst; [exact Htel |].
        intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy Γ' eq_refl Hwf_src).
      + unfold p_s, p'_s; cbn [qmap_predicate_k qpreturn].
        pose proof (Hpcl_inst := Hpcl).
        rewrite <- (qeq_context_upto_names_closedn_ctx Hconvpctx) in Hpcl_inst.
        assert (Hwf_inst : wf_local Σ (forget_ctx ((qinst_case_predicate_context p ++ Γ') ++ Δ ++ Γ))).
        { rewrite <- app_assoc, <- (qcase_predicate_context_eq _ _ _ _ _ _ Hconvpctx). exact Hwfpctx. }
        pose proof (IHc _ _ _ _ Hcret (qinst_case_predicate_context p ++ Γ') (app_assoc _ _ _) Hwf_inst) as Hcret'.
        rewrite qsubst_ctx_app0, length_app,
                (qsubst_qinst_case_predicate_context s #|Γ'| p Hpcl_inst) in Hcret'.
        change #|qinst_case_predicate_context p| with #|qinst_case_context p.(qpparams) p.(qpuinst) p.(qpcontext)| in Hcret'.
        rewrite qinst_case_context_length, <- app_assoc in Hcret'.
        rewrite <- (qeq_context_upto_names_length Hpctx).
        exact Hcret'.
      + unfold p_s, qmap_predicate_k; cbn [qpparams qpuinst]. unfold id.
        rewrite <- map_app.
        exact (IHc _ _ _ _ Hcc Γ' eq_refl Hwf_src).
      + rewrite <- (qsubst_qcase_type s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices c Hplen Hpcl).
        exact (IHty Γ' MZero (qCase ci p' c' brs') (qcase_type qpredctx p indices c) (mult_le_zero_l _) Hright).
    - (* qconv_Proj *)
      cbn [qsubst].
      rewrite (qsubst_qproj_type Hdp Hlen).
      eapply qconv_Proj; try eassumption.
      + rewrite length_map. exact Hlen.
      + rewrite <- (qsubst_qproj_type Hdp Hlen).
        exact (IHty Γ' MZero _ (qSort s0) (mult_le_zero_l _) Hsty).
      + rewrite <- (qsubst_telescope_closed s #|Γ'| (qsubst_instance_ctx u qmdecl.(qind_params))
                      (closedn_ctx_upwards 0 #|Γ'| _ (qind_params_closed (u := u) Hdp.(qdp_ctor).(qdc_ind)) (Nat.le_0_l _))).
        eapply qconv_ctx_inst_qsubst; [exact Hpars |].
        intros x y T0 Hxy. exact (IHc _ _ _ _ Hxy Γ' eq_refl Hwf_src).
      + exact (IHc _ _ _ _ Hcc Γ' eq_refl Hwf_src).
    - (* qconv_Beta *)
      cbn [qsubst]. rewrite !qsubst_qsubst1.
      eapply qconv_Beta; try eassumption.
      + exact (IHty Γ' MZero A (qSort sA) (mult_le_zero_l _) HA).
      + pose proof (IHty (qvass na ρ sA A :: Γ') MZero B (qSort sB) (mult_le_zero_l _) HB) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IHty (qvass na ρ sA A :: Γ') MZero t B (mult_le_zero_l _) Ht) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + exact (IHty Γ' MZero a A (mult_le_zero_l _) Ha).
      + exact (IHty Γ' MZero (qLambda na' ρ sA' sB' A' B' t) (qProd na ρ sA sB A B) (mult_le_zero_l _) Hlam).
    - (* qconv_Zeta *)
      cbn [qsubst]. rewrite !qsubst_qsubst1.
      eapply qconv_Zeta; try eassumption.
      + exact (IHty Γ' MZero a A (mult_le_zero_l _) Ha).
      + exact (IHty Γ' MZero A (qSort sA) (mult_le_zero_l _) HA).
      + pose proof (IHty (qvdef na ρ sA a A :: Γ') MZero t B (mult_le_zero_l _) Ht) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IHty (qvdef na ρ sA a A :: Γ') MZero B (qSort sB) (mult_le_zero_l _) HB) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qconv_Rel *)
      cbn [qsubst].
      destruct (Nat.leb #|Γ'| i) eqn:Hleb; [apply Nat.leb_le in Hleb | apply Nat.leb_gt in Hleb].
      + rewrite nth_error_app_ge in Hnth; [| exact Hleb].
        destruct (Nat.ltb (i - #|Γ'|) #|Δ|) eqn:Hlt; [apply Nat.ltb_lt in Hlt | apply Nat.ltb_ge in Hlt].
        * (* Variable in Δ: substituted term equals substituted let-body! *)
          rewrite nth_error_app_lt in Hnth; [| exact Hlt].
          destruct (qsubslet_nth_error Hs Hnth) as [u [[Hnth_s Hu] Hdef]].
          rewrite Hnth_s.
          rewrite (qsubst_qlift_between s #|Γ'| i body Hleb ltac:(lia)).
          rewrite (qsubst_qlift_between s #|Γ'| i decl.(qd_type) Hleb ltac:(lia)).
          rewrite <- (Hdef body Hbody).
          apply qconv_Refl.
          pose proof (qlift0_typing (Δ := qsubst_ctx s 0 Γ') Hwf_dst
                        (qtyping_mode_mono (mult_le_zero_l _) Hu)) as Hu'.
          rewrite qsubst_ctx_length in Hu'. exact Hu'.
        * (* Variable in Γ: shifted down by #|s| *)
          rewrite nth_error_app_ge in Hnth; [| exact Hlt].
          assert (Hnone : nth_error s (i - #|Γ'|) = None) by (apply nth_error_None; lia).
          rewrite Hnone.
          rewrite (qsubst_qlift_above s #|Γ'| i body ltac:(lia)).
          rewrite (qsubst_qlift_above s #|Γ'| i decl.(qd_type) ltac:(lia)).
          assert (Hnth' : nth_error (qsubst_ctx s 0 Γ' ++ Γ) (i - #|s|) = Some decl).
          { rewrite nth_error_app_ge; [| rewrite qsubst_ctx_length; lia].
            rewrite qsubst_ctx_length.
            replace (i - #|s| - #|Γ'|) with (i - #|Γ'| - #|Δ|) by lia. exact Hnth. }
          eapply qconv_Rel; [exact Hwf_dst | exact Hnth' | exact Hbody].
      + (* Variable in Γ' *)
        rewrite nth_error_app_lt in Hnth; [| exact Hleb].
        assert (Hnth' : nth_error (qsubst_ctx s 0 Γ' ++ Γ) i =
                        Some (qsubst_decl s (#|Γ'| - S i) decl)).
        { rewrite nth_error_app_lt; [| rewrite qsubst_ctx_length; exact Hleb].
          rewrite nth_error_qsubst_ctx, Hnth, Nat.add_0_r. reflexivity. }
        unfold qlift0.
        pose proof (qcommut_lift_subst_rec body s (S i) (#|Γ'| - S i) 0 (Nat.le_0_l _)) as Hsb.
        pose proof (qcommut_lift_subst_rec decl.(qd_type) s (S i) (#|Γ'| - S i) 0 (Nat.le_0_l _)) as Hst.
        replace (#|Γ'| - S i + S i) with #|Γ'| in Hsb, Hst by lia.
        rewrite <- Hsb, <- Hst.
        eapply qconv_Rel with (decl := qsubst_decl s (#|Γ'| - S i) decl); [exact Hwf_dst | exact Hnth' |].
        cbn [qsubst_decl qd_body]. rewrite Hbody. reflexivity.
    - (* qconv_Delta *)
      cbn [qsubst].
      pose proof (declared_constant_closed_type Hdecl) as HclT.
      pose proof (declared_constant_closed_body _ _ _ _ wfΣ Hdecl Hbd) as Hclb.
      rewrite <- Hft in HclT. rewrite <- Hfb in Hclb.
      rewrite (qsubst_closed (qsubst_instance u qbody) s #|Γ'|);
        [| rewrite forget_qsubst_instance, closedn_subst_instance; eapply closed_upwards; [exact Hclb | lia]].
      rewrite (qsubst_closed (qsubst_instance u qT) s #|Γ'|);
        [| rewrite forget_qsubst_instance, closedn_subst_instance; eapply closed_upwards; [exact HclT | lia]].
      eapply qconv_Delta; try eassumption.
      pose proof (IHty Γ' MZero (qConst c u) (qsubst_instance u qT) (mult_le_zero_l _) Hcst) as Hcst'.
      cbn [qsubst] in Hcst'.
      rewrite (qsubst_closed (qsubst_instance u qT) s #|Γ'|) in Hcst';
        [exact Hcst' | rewrite forget_qsubst_instance, closedn_subst_instance; eapply closed_upwards; [exact HclT | lia]].
    - (* qconv_Iota *)
      cbn [qsubst].
      pose proof Hside as [_ [Hwfpred [_ [_ [Hconvpctx _]]]]].
      pose proof (qeq_context_upto_names_length Hconvpctx) as Hplen.
      pose proof (wf_predicate_length_pars Hwfpred) as Hparlen.
      unfold forget_predicate, forget_predicate_gen in Hparlen; cbn in Hparlen.
      rewrite length_map in Hparlen.
      pose proof (qind_predicate_context_closed Hdc.(qdc_ind)) as Hpcl.
      rewrite <- Hparlen in Hpcl.
      pose proof (Hbrs_all := Hbrs.2).
      pose proof Hdc.(qdc_qcdecl) as Hqcd0. cbn in Hqcd0.
      eapply All2i_nth_error in Hbrs_all as [Hbeq' _]; [| exact Hqcd0 | exact Hbr].
      pose proof (qcstr_branch_context_closed Hdc) as Hbcl.
      rewrite <- Hparlen, <- (qeq_context_upto_names_closedn_ctx Hbeq') in Hbcl.
      rewrite (qsubst_qiota_red s #|Γ'| ci.(ci_npar) p args br Hbcl Hlen).
      unfold qpredctx at 1.
      rewrite (qsubst_qcase_type s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices (qConstruct ci.(ci_ind) c u args) Hplen Hpcl).
      eapply qconv_Iota; try eassumption.
      + unfold qmap_predicate_k; cbn [qpparams qpuinst]. unfold id. rewrite <- map_app.
        exact (IHty Γ' MZero (qConstruct ci.(ci_ind) c u args)
                 (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices)) (mult_le_zero_l _) Hc).
      + unfold qmap_predicate_k; cbn [qpparams qpuinst]. unfold id. rewrite <- map_app.
        pose proof (pcuic_is_relevant_inst Hwf_dst Hws Hirr) as Hirr'.
        rewrite <- subst_inst, <- forget_qsubst in Hirr'. exact Hirr'.
      + unfold qmap_predicate_k; cbn [qpuinst]. unfold id.
        rewrite <- (qsubst_telescope_closed s #|Γ'| (qcstr_telescope ci.(ci_ind) qmdecl qcdecl p.(qpuinst))
                      (closedn_ctx_upwards 0 #|Γ'| _ (qcstr_telescope_closed (u := p.(qpuinst)) Hdc) (Nat.le_0_l _))).
        eapply qctx_inst_qsubst_le; [exact Hargs |].
        intros m x T0 Hm Hx. exact (IHty Γ' m x T0 (mult_le_trans _ _ _ Hm (mult_le_zero_l _)) Hx).
      + unfold qmap_predicate_k; cbn [qpparams qpuinst]. unfold id. rewrite <- map_app.
        pose proof (qctx_inst_length Hargs) as Hlen_args.
        rewrite qcontext_assumptions_rev in Hlen_args.
        rewrite <- (qsubst_qcstr_node_type Hdc Hlen_args), Hnode.
        cbn [qsubst]. rewrite map_app. reflexivity.
      + cbn [qmap_predicate_k qpreturn].
        rewrite <- (qsubst_qcase_predicate_context s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p Hplen Hpcl),
                <- (qcase_predicate_context_length _ _ _ _ _ _ Hplen),
                <- length_app, app_assoc, <- qsubst_ctx_app0.
        exact (IHty (qpredctx ++ Γ') MZero p.(qpreturn) (qSort ps) (mult_le_zero_l _)
                 (eq_rect _ (fun G => qtyping Σ Μ G _ _ _) Hpret _ (app_assoc _ _ _))).
      + exact (qcase_side_conditions_subst Hs IHty Hdc.(qdc_ind) Hside).
      + exact (qcase_branch_typing_subst Hs (mult_le_zero_l _) IHty Hdc.(qdc_ind) Hplen Hparlen Hbrs).
      + change (qConstruct ci.(ci_ind) c u (List.map (qsubst s #|Γ'|) args))
          with (qsubst s #|Γ'| (qConstruct ci.(ci_ind) c u args)).
        rewrite <- (qsubst_qcase_type s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices (qConstruct ci.(ci_ind) c u args) Hplen Hpcl).
        exact (IHty Γ' MZero (qcase_type qpredctx p indices (qConstruct ci.(ci_ind) c u args)) (qSort ps) (mult_le_zero_l _) Hcty).
      + rewrite nth_error_map, Hbr. reflexivity.
      + rewrite length_map. exact Hlen.
    - (* qconv_Proj_red *)
      cbn [qsubst].
      eapply qconv_Proj_red; try eassumption.
      + exact (IHty Γ' MZero (qProj p u pars fm s0 (qConstruct p.(proj_ind) 0 u' args)) T (mult_le_zero_l _) Hp).
      + exact (IHty Γ' MZero arg T (mult_le_zero_l _) Harg).
      + rewrite nth_error_map, Hnth. reflexivity.
      + rewrite <- (qsubst_telescope_closed s #|Γ'| (qcstr_telescope p.(proj_ind) qmdecl qcdecl u)
                      (closedn_ctx_upwards 0 #|Γ'| _ (qcstr_telescope_closed (u := u) Hdp.(qdp_ctor)) (Nat.le_0_l _))).
        eapply qctx_inst_qsubst_le; [exact Hargs |].
        intros m x T0 Hm Hx. exact (IHty Γ' m x T0 (mult_le_trans _ _ _ Hm (mult_le_zero_l _)) Hx).
      + pose proof (qctx_inst_length Hargs) as Hlen_args.
        rewrite qcontext_assumptions_rev in Hlen_args.
        rewrite <- (qsubst_qcstr_node_type Hdp.(qdp_ctor) Hlen_args), Hnode.
        reflexivity.
    - (* qconv_Fix_red *)
      rewrite !qsubst_qmkApps. cbn [qsubst].
      eapply qconv_Fix_red.
      + change (qFix (List.map (qlift_def (qsubst s) #|Γ'| (#|mfix| + #|Γ'|)) mfix) idx)
          with (qsubst s #|Γ'| (qFix mfix idx)).
        rewrite <- qsubst_qmkApps. exact (IHty Γ' MZero (qmkApps (qFix mfix idx) args) T (mult_le_zero_l _) Hfix).
      + exact (qsubst_qunfold_fix s #|Γ'| mfix idx narg fn Hunf).
      + rewrite map_map.
        assert (Hext : List.map (fun x => qaa_arg (qsubst_app_annot s #|Γ'| x)) args =
                       List.map (qsubst s #|Γ'|) (List.map qaa_arg args))
          by (rewrite map_map; reflexivity).
        rewrite Hext. apply qsubst_is_qconstructor. exact Hctor.
      + rewrite nth_error_map, Hnth. reflexivity.
      + cbn [qsubst_app_annot qaa_arg]. exact (IHty Γ' MZero arg.(qaa_arg) Targ (mult_le_zero_l _) Harg).
      + pose proof (pcuic_is_relevant_inst Hwf_dst Hws Hrel) as Hrel'.
        rewrite <- subst_inst, <- forget_qsubst in Hrel'. exact Hrel'.
    - (* qconv_PI *)
      eapply qconv_PI.
      + exact (IHty Γ' MZero t A (mult_le_zero_l _) Ht).
      + exact (IHty Γ' MZero u A (mult_le_zero_l _) Hu).
      + pose proof (pcuic_is_irrelevant_inst Hwf_dst Hws Hirr) as Hirr'.
        rewrite <- subst_inst, <- forget_qsubst in Hirr'. exact Hirr'.
    - (* qconv_Eta_fun *)
      cbn [qsubst].
      pose proof (Hwf_ext := qwf_local_vass (ρ := ρ) Hwf_src HA Hrel).
      eapply qconv_Eta_fun; try eassumption.
      + exact (IHty Γ' MZero A (qSort sA) (mult_le_zero_l _) HA).
      + pose proof (IHty (qvass na ρ sA A :: Γ') MZero B (qSort sB) (mult_le_zero_l _) HB) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + exact (IHty Γ' MZero t (qProd na ρ sA sB A B) (mult_le_zero_l _) Ht).
      + exact (IHty Γ' MZero u (qProd na ρ sA sB A B) (mult_le_zero_l _) Hu).
      + pose proof (IHc _ _ _ _ Heta (qvass na ρ sA A :: Γ') eq_refl Hwf_ext) as Heta'.
        cbn [qsubst qsubst_ctx length] in Heta'. rewrite Nat.add_0_r in Heta'.
        unfold qlift0 in *.
        rewrite (qcommut_lift_subst_rec A s 1 #|Γ'| 0 (Nat.le_0_l _)).
        rewrite (qcommut_lift_subst_rec t s 1 #|Γ'| 0 (Nat.le_0_l _)).
        rewrite (qcommut_lift_subst_rec u s 1 #|Γ'| 0 (Nat.le_0_l _)).
        rewrite (qcommut_lift_subst_rec B s 1 (S #|Γ'|) 1 ltac:(lia)).
        replace (#|Γ'| + 1) with (S #|Γ'|) by lia.
        replace (S #|Γ'| + 1) with (S (S #|Γ'|)) by lia.
        exact Heta'.
    - (* qconv_Raise *)
      cbn [qsubst].
      eapply qconv_Raise; [exact (IHc _ _ _ _ Htu Γ' eq_refl Hwf_src) | exact (IHty Γ' MZero A (qSort s0) (mult_le_zero_l _) HA) | exact Hs' | exact Hleq].
    - (* qconv_Lower *)
      eapply qconv_Lower; [exact (IHc _ _ _ _ Htu Γ' eq_refl Hwf_src) | exact (IHty Γ' MZero A (qSort s0) (mult_le_zero_l _) HA) | exact Hs' | exact Hleq].
    - (* qconv_Up *)
      cbn [qsubst].
      eapply qconv_Up; try eassumption. exact (IHc _ _ _ _ HAA' Γ' eq_refl Hwf_src).
    - (* qconv_Up_refl *)
      cbn [qsubst].
      eapply qconv_Up_refl; [exact (IHty Γ' MZero A (qSort s0) (mult_le_zero_l _) HA) | exact Hs' | exact Heq_s].
    - (* qconv_Up_up *)
      cbn [qsubst].
      eapply qconv_Up_up; [exact (IHty Γ' MZero A (qSort s0) (mult_le_zero_l _) HA) | exact Hs' | exact Hs'' | exact Hleq1 | exact Hleq2].
  Defined.

  Theorem qsubst_typing_gen {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ Γ' σ_env σ s t T} :
    qsubslet Σ Μ Γ σ_env s Δ ->
    mult_le σ σ_env = true ->
    qtyping Σ Μ (Γ' ++ Δ ++ Γ) σ t T ->
    qtyping Σ Μ (qsubst_ctx s 0 Γ' ++ Γ) σ (qsubst s #|Γ'| t) (qsubst s #|Γ'| T).
  Proof.
    intros Hs Hle H.
    remember (Γ' ++ Δ ++ Γ) as Γ0 eqn:Heq.
    revert Γ' Heq Hle. revert Γ0 σ t T H.
    fix IH 5.
    intros Γ0 σ0 t0 T0 H Γ' Heq Hle.
    assert (Hwf_src : wf_local Σ (forget_ctx (Γ' ++ Δ ++ Γ))).
    { rewrite <- Heq. exact (typing_wf_local (forget_typing H)). }
    pose proof (Hwf_dst := qsubstitution_wf_local Hs Hwf_src).
    pose proof (Hws := qsubstitution_well_subst Hs Hwf_dst).
    pose proof (Hslen := qsubslet_length Hs).
    revert Γ' Heq Hle Hwf_src Hwf_dst Hws.
    destruct H as [
      Γ1 σ n decl Hwf Hnth Hml
    | Γ1 σ s0 Hwf Hs0
    | Γ1 σ na ρ A B s1 s2 HA Hrel HB
    | Γ1 σ na ρ A t B s1 s2 HA Hrel HB Ht
    | Γ1 σ na ρ b B t A s0 sA HB Hrel Hb HA Ht
    | Γ1 σ t na ρ A B sA sB u HA Hrel HB Ht Hu
    | Γ1 σ cst u decl qT Hwf Hdecl Hinst Hqt Hft Hml
    | Γ1 σ ind u args mdecl idecl qmdecl qidecl Hwf Hdi Hinst Hargs
    | Γ1 σ ind i u args mdecl idecl cdecl qmdecl qidecl qcdecl Hwf Hdc Hinst ind_sort_u Hargs
    | Γ1 σ ci p c brs indices ps mdecl idecl qmdecl qidecl qpredctx qptm ind_sort_u
        Hdi Hpret Hc Hside Hbrs Hcty
    | Γ1 σ p c u mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args fm s0
        Hdp Hinst Hfm Hml Hc Hlen Hpars Hsty Heqs
    | Γ1 σ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
    | Γ1 σ t A B s0 Ht HB Hconv
    | Γ1 σ A s0 s' HA Hs' Hleq
    | Γ1 σ t A s0 s' Ht HA Hs' Hleq
    | Γ1 σ t A s0 s' Ht HA Hs' Hleq
    ]; intros Γ' Heq Hle Hwf_src Hwf_dst Hws; subst Γ1.
    - (* qtype_Rel *)
      cbn [qsubst].
      destruct (Nat.leb #|Γ'| n) eqn:Hleb; [apply Nat.leb_le in Hleb | apply Nat.leb_gt in Hleb].
      + rewrite nth_error_app_ge in Hnth; [| exact Hleb].
        destruct (Nat.ltb (n - #|Γ'|) #|Δ|) eqn:Hlt; [apply Nat.ltb_lt in Hlt | apply Nat.ltb_ge in Hlt].
        * (* Variable in Δ: substituted term *)
          rewrite nth_error_app_lt in Hnth; [| exact Hlt].
          destruct (qsubslet_nth_error Hs Hnth) as [u [[Hnth_s Hu] _]].
          rewrite Hnth_s.
          rewrite (qsubst_qlift_between s #|Γ'| n decl.(qd_type) Hleb ltac:(lia)).
          pose proof (qlift0_typing (Δ := qsubst_ctx s 0 Γ') Hwf_dst
                        (qtyping_mode_mono (qsubst_mode_rel _ _ _ _ Hle Hml) Hu)) as Hu'.
          rewrite qsubst_ctx_length in Hu'. exact Hu'.
        * (* Variable in Γ: shifted down by #|s| *)
          rewrite nth_error_app_ge in Hnth; [| exact Hlt].
          assert (Hnone : nth_error s (n - #|Γ'|) = None) by (apply nth_error_None; lia).
          rewrite Hnone.
          rewrite (qsubst_qlift_above s #|Γ'| n decl.(qd_type) ltac:(lia)).
          assert (Hnth' : nth_error (qsubst_ctx s 0 Γ' ++ Γ) (n - #|s|) = Some decl).
          { rewrite nth_error_app_ge; [| rewrite qsubst_ctx_length; lia].
            rewrite qsubst_ctx_length.
            replace (n - #|s| - #|Γ'|) with (n - #|Γ'| - #|Δ|) by lia. exact Hnth. }
          eapply qtype_Rel; [exact Hwf_dst | exact Hnth' | exact Hml].
      + (* Variable in Γ' *)
        rewrite nth_error_app_lt in Hnth; [| exact Hleb].
        assert (Hnth' : nth_error (qsubst_ctx s 0 Γ' ++ Γ) n =
                        Some (qsubst_decl s (#|Γ'| - S n) decl)).
        { rewrite nth_error_app_lt; [| rewrite qsubst_ctx_length; exact Hleb].
          rewrite nth_error_qsubst_ctx, Hnth, Nat.add_0_r. reflexivity. }
        unfold qlift0.
        pose proof (qcommut_lift_subst_rec decl.(qd_type) s (S n) (#|Γ'| - S n) 0 (Nat.le_0_l _)) as Hst.
        replace (#|Γ'| - S n + S n) with #|Γ'| in Hst by lia.
        rewrite <- Hst.
        eapply qtype_Rel with (decl := qsubst_decl s (#|Γ'| - S n) decl); [exact Hwf_dst | exact Hnth' | exact Hml].
    - (* qtype_Sort *)
      cbn. apply qtype_Sort; [exact Hwf_dst | exact Hs0].
    - (* qtype_Prod *)
      cbn. eapply qtype_Prod; try eassumption.
      + exact (IH _ _ _ _ HA Γ' eq_refl (mult_le_zero_l _)).
      + pose proof (IH _ _ _ _ HB (qvass na ρ s1 A :: Γ') eq_refl (mult_le_zero_l _)) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qtype_Lambda *)
      cbn. eapply qtype_Lambda; try eassumption.
      + exact (IH _ _ _ _ HA Γ' eq_refl (mult_le_zero_l _)).
      + pose proof (IH _ _ _ _ HB (qvass na ρ s1 A :: Γ') eq_refl (mult_le_zero_l _)) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IH _ _ _ _ Ht (qvass na ρ s1 A :: Γ') eq_refl (mult_le_trans _ _ _ (eff_mode_le_self _ _) Hle)) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qtype_LetIn *)
      cbn [qsubst]. rewrite qsubst_qsubst1.
      eapply qtype_LetIn; try eassumption.
      + exact (IH _ _ _ _ HB Γ' eq_refl (mult_le_zero_l _)).
      + exact (IH _ _ _ _ Hb Γ' eq_refl (mult_le_trans _ _ _ (eff_mode_le_self _ _) (mult_le_trans _ _ _ (mult_mul_le_l _ _) (mult_le_trans _ _ _ (eff_mode_le_self _ _) Hle)))).
      + pose proof (IH _ _ _ _ HA (qvdef na ρ s0 b B :: Γ') eq_refl (mult_le_zero_l _)) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + pose proof (IH _ _ _ _ Ht (qvdef na ρ s0 b B :: Γ') eq_refl (mult_le_trans _ _ _ (eff_mode_le_self _ _) Hle)) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
    - (* qtype_App *)
      cbn [qsubst]. rewrite qsubst_qsubst1.
      eapply qtype_App; try eassumption.
      + exact (IH _ _ _ _ HA Γ' eq_refl (mult_le_zero_l _)).
      + pose proof (IH _ _ _ _ HB (qvass na ρ sA A :: Γ') eq_refl (mult_le_zero_l _)) as H'.
        cbn [qsubst qsubst_ctx length] in H'. rewrite Nat.add_0_r in H'. exact H'.
      + exact (IH _ _ _ _ Ht Γ' eq_refl (mult_le_trans _ _ _ (eff_mode_le_self _ _) Hle)).
      + exact (IH _ _ _ _ Hu Γ' eq_refl (mult_le_trans _ _ _ (eff_mode_le_self _ _) (mult_le_trans _ _ _ (mult_mul_le_l _ _) (mult_le_trans _ _ _ (eff_mode_le_self _ _) Hle)))).
    - (* qtype_Const *)
      cbn.
      pose proof (declared_constant_closed_type Hdecl) as Hcl.
      rewrite <- Hft in Hcl.
      rewrite qsubst_closed; [| rewrite forget_qsubst_instance, closedn_subst_instance; eapply closed_upwards; [exact Hcl | lia]].
      eapply qtype_Const; try eassumption.
    - (* qtype_Ind *)
      cbn. eapply qtype_Ind; try eassumption.
      rewrite <- (qsubst_telescope_closed s #|Γ'| (qind_telescope qmdecl qidecl u)
                    (closedn_ctx_upwards 0 #|Γ'| _ (qind_telescope_closed (u := u) Hdi) (Nat.le_0_l _))).
      eapply qctx_inst_qsubst_le; [exact Hargs |].
      intros m x T0 Hm Hx. exact (IH _ _ _ _ Hx Γ' eq_refl (mult_le_trans _ _ _ Hm (mult_le_zero_l _))).
    - (* qtype_Construct *)
      cbn [qsubst].
      pose proof (qctx_inst_length Hargs) as Hlen.
      rewrite qcontext_assumptions_rev in Hlen.
      rewrite (qsubst_qcstr_node_type Hdc Hlen).
      eapply qtype_Construct; try eassumption.
      rewrite <- (qsubst_telescope_closed s #|Γ'| (qcstr_telescope ind qmdecl qcdecl u)
                    (closedn_ctx_upwards 0 #|Γ'| _ (qcstr_telescope_closed (u := u) Hdc) (Nat.le_0_l _))).
      eapply qctx_inst_qsubst_le; [exact Hargs |].
      intros m x T0 Hm Hx.
      exact (IH _ _ _ _ Hx Γ' eq_refl (mult_le_trans _ _ _ Hm (mult_le_trans _ _ _ (eff_mode_le_self _ _) Hle))).
    - (* qtype_Case *)
      cbn [qsubst].
      pose proof Hside as [_ [Hwfpred [_ [_ [Hconvpctx _]]]]].
      pose proof (qeq_context_upto_names_length Hconvpctx) as Hplen.
      pose proof (wf_predicate_length_pars Hwfpred) as Hparlen.
      unfold forget_predicate, forget_predicate_gen in Hparlen; cbn in Hparlen.
      rewrite length_map in Hparlen.
      pose proof (qind_predicate_context_closed Hdi) as Hpcl.
      rewrite <- Hparlen in Hpcl.
      unfold qpredctx at 1.
      rewrite (qsubst_qcase_type s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices c Hplen Hpcl).
      eapply qtype_Case; try eassumption.
      + cbn [qmap_predicate_k qpreturn].
        rewrite <- (qsubst_qcase_predicate_context s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p Hplen Hpcl),
                <- (qcase_predicate_context_length _ _ _ _ _ _ Hplen),
                <- length_app, app_assoc, <- qsubst_ctx_app0.
        exact (IH _ _ _ _ Hpret (qpredctx ++ Γ') (app_assoc _ _ _) (mult_le_zero_l _)).
      + unfold qmap_predicate_k; cbn [qpparams qpuinst]. unfold id. rewrite <- map_app.
        exact (IH _ _ _ _ Hc Γ' eq_refl (mult_le_trans _ _ _ (eff_mode_le_self _ _) (mult_le_trans _ _ _ (eff_mode_le_self _ _) Hle))).
      + exact (qcase_side_conditions_subst Hs (fun Γ1 σ1 t1 T1 Hle1 H1 => IH _ _ _ _ H1 Γ1 eq_refl Hle1) Hdi Hside).
      + exact (qcase_branch_typing_subst Hs (mult_le_trans _ _ _ (eff_mode_le_self _ _) Hle)
                 (fun Γ1 σ1 t1 T1 Hle1 H1 => IH _ _ _ _ H1 Γ1 eq_refl Hle1) Hdi Hplen Hparlen Hbrs).
      + rewrite <- (qsubst_qcase_type s #|Γ'| ci.(ci_ind) mdecl idecl qmdecl qidecl p indices c Hplen Hpcl).
        exact (IH _ _ _ _ Hcty Γ' eq_refl (mult_le_zero_l _)).
    - (* qtype_Proj *)
      cbn [qsubst].
      rewrite (qsubst_qproj_type Hdp Hlen).
      eapply qtype_Proj; try eassumption.
      + exact (IH _ _ _ _ Hc Γ' eq_refl (mult_le_trans _ _ _ (eff_mode_le_self _ _) Hle)).
      + rewrite length_map. exact Hlen.
      + rewrite <- (qsubst_telescope_closed s #|Γ'| (qsubst_instance_ctx u qmdecl.(qind_params))
                      (closedn_ctx_upwards 0 #|Γ'| _ (qind_params_closed (u := u) Hdp.(qdp_ctor).(qdc_ind)) (Nat.le_0_l _))).
        eapply qctx_inst_qsubst_le; [exact Hpars |].
        intros m x T0 Hm Hx. exact (IH _ _ _ _ Hx Γ' eq_refl (mult_le_trans _ _ _ Hm (mult_le_zero_l _))).
      + rewrite <- (qsubst_qproj_type Hdp Hlen).
        exact (IH _ _ _ _ Hsty Γ' eq_refl (mult_le_zero_l _)).
    - (* qtype_Fix *)
      cbn [qsubst].
      assert (Hfmfix : List.map (forget_def forget) (List.map (qlift_def (qsubst s) #|Γ'| (#|mfix| + #|Γ'|)) mfix) =
                       inst_mfix (List.map (forget_def forget) mfix) (Upn #|Γ'| (List.map forget s ⋅n ids))).
      { unfold inst_mfix. rewrite !map_map. apply map_ext. intro d.
        destruct d; unfold forget_def, qlift_def, map_def; cbn.
        rewrite !forget_qsubst, !subst_inst, length_map.
        f_equal. apply inst_ext. intro j. rewrite up_Upn, Upn_Upn. reflexivity. }
      eapply qtype_Fix with (decl := qlift_def (qsubst s) #|Γ'| (#|mfix| + #|Γ'|) decl).
      + exact Hwf_dst.
      + rewrite Hfmfix.
        eapply (guard_inst Fix Σ (wfΣ := wfΣ)); [exact Hws | exact Hguard].
      + rewrite nth_error_map, Hnth. reflexivity.
      + clear -IH Htypes. generalize (#|mfix| + #|Γ'|) as kk. intro kk.
        induction Htypes as [| d ds [Hd Hrel] Hrest IHt]; cbn; [constructor |].
        constructor; [| exact IHt].
        split; [exact (IH _ _ _ _ Hd Γ' eq_refl (mult_le_zero_l _)) | exact Hrel].
      + rewrite <- qsubst_ctx_qfix_context, length_map.
        assert (Hfixlen : #|qfix_context mfix| = #|mfix|).
        { unfold qfix_context. rewrite List.length_rev, mapi_length. reflexivity. }
        revert Hfixlen Hbodies. generalize (qfix_context mfix) as fctx. generalize #|mfix| as m.
        intros m fctx Hfixlen Hbodies.
        clear -IH Hle Hfixlen Hbodies.
        induction Hbodies as [| d ds [Hb [Ht Hrel]] Hrest IHb]; cbn; [constructor |].
        constructor; [| exact IHb].
        pose proof (IH _ _ _ _ Hb (fctx ++ Γ') (app_assoc _ _ _) (mult_le_trans _ _ _ (eff_mode_le_self _ _) (mult_le_trans _ _ _ (eff_mode_le_self _ _) Hle))) as Hb'.
        pose proof (IH _ _ _ _ Ht (fctx ++ Γ') (app_assoc _ _ _) (mult_le_zero_l _)) as Ht'.
        rewrite qsubst_ctx_app0, length_app, Hfixlen, <- app_assoc in Hb', Ht'.
        unfold qlift0 in *.
        replace (m + #|Γ'|) with (#|Γ'| + m) in Hb', Ht' by lia.
        rewrite <- (qcommut_lift_subst_rec d.(qdef_type) s m #|Γ'| 0 (Nat.le_0_l _)) in Hb', Ht'.
        replace (#|Γ'| + m) with (m + #|Γ'|) in Hb', Ht' by lia.
        split; [exact Hb' | split; [exact Ht' | exact Hrel]].
      + rewrite Hfmfix. apply inst_wf_fixpoint. exact Hwffix.
      + rewrite Hfmfix. exact (pcuic_fix_obligations_inst Hwf_dst Hws Hguard Hobs).
    - (* qtype_Conv *)
      eapply qtype_Conv.
      + exact (IH _ _ _ _ Ht Γ' eq_refl Hle).
      + exact (IH _ _ _ _ HB Γ' eq_refl (mult_le_zero_l _)).
      + exact (qsubst_qconv_gen Hs (fun Γ1 σ1 t1 T1 Hle1 H1 => IH _ _ _ _ H1 Γ1 eq_refl Hle1)
                 _ _ _ _ Hconv Γ' eq_refl Hwf_src).
    - (* qtype_Up *)
      cbn [qsubst]. eapply qtype_Up; [exact (IH _ _ _ _ HA Γ' eq_refl (mult_le_zero_l _)) | exact Hs' | exact Hleq].
    - (* qtype_Raise *)
      cbn [qsubst]. eapply qtype_Raise; [exact (IH _ _ _ _ Ht Γ' eq_refl Hle) | exact (IH _ _ _ _ HA Γ' eq_refl (mult_le_zero_l _)) | exact Hs' | exact Hleq].
    - (* qtype_Lower *)
      eapply qtype_Lower; [exact (IH _ _ _ _ Ht Γ' eq_refl Hle) | exact (IH _ _ _ _ HA Γ' eq_refl (mult_le_zero_l _)) | exact Hs' | exact Hleq].
  Qed.

  Theorem qsubst_typing {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ Γ' σ s t T} :
    qsubslet Σ Μ Γ σ s Δ ->
    qtyping Σ Μ (Γ' ++ Δ ++ Γ) σ t T ->
    qtyping Σ Μ (qsubst_ctx s 0 Γ' ++ Γ) σ (qsubst s #|Γ'| t) (qsubst s #|Γ'| T).
  Proof.
    intros Hs Ht.
    exact (qsubst_typing_gen Hs (mult_le_refl σ) Ht).
  Qed.

  Theorem qsubst_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ Γ' σ s t u T} :
    qsubslet Σ Μ Γ σ s Δ ->
    wf_local Σ (forget_ctx (Γ' ++ Δ ++ Γ)) ->
    qconv Σ Μ (Γ' ++ Δ ++ Γ) t u T ->
    qconv Σ Μ (qsubst_ctx s 0 Γ' ++ Γ) (qsubst s #|Γ'| t) (qsubst s #|Γ'| u) (qsubst s #|Γ'| T).
  Proof.
    intros Hs Hwf Hc.
    exact (qsubst_qconv_gen Hs (fun Γ1 σ1 t1 T1 Hle1 H1 => qsubst_typing_gen Hs Hle1 H1) _ _ _ _ Hc Γ' eq_refl Hwf).
  Qed.

  (** Single-variable substitution corollaries (for beta & zeta reduction). *)

  Corollary qsubst1_typing {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ σ na ρ sA A u t T} :
    qtyping Σ Μ Γ (qsubst_mode σ ρ sA) u A ->
    qtyping Σ Μ (qvass na ρ sA A :: Γ) σ t T ->
    qtyping Σ Μ Γ σ (qsubst1 u 0 t) (qsubst1 u 0 T).
  Proof.
    intros Hu Ht.
    exact (qsubst_typing (Γ' := []) (qsubslet_ass_tip Hu) Ht).
  Qed.

  Corollary qsubst1_typing_nonprop {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ σ na ρ sA A u t T} :
    Sort.is_propositional sA = false ->
    qtyping Σ Μ Γ (mult_mul σ ρ) u A ->
    qtyping Σ Μ (qvass na ρ sA A :: Γ) σ t T ->
    qtyping Σ Μ Γ σ (qsubst1 u 0 t) (qsubst1 u 0 T).
  Proof.
    intros Hnp Hu Ht.
    eapply qsubst1_typing; [rewrite qsubst_mode_nonprop; [exact Hu | exact Hnp] | exact Ht].
  Qed.

  Corollary qsubst1_typing_zero {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ na ρ sA A u t T} :
    qtyping Σ Μ Γ MZero u A ->
    qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero t T ->
    qtyping Σ Μ Γ MZero (qsubst1 u 0 t) (qsubst1 u 0 T).
  Proof.
    intros Hu Ht.
    eapply qsubst1_typing; [rewrite qsubst_mode_zero; exact Hu | exact Ht].
  Qed.

  Corollary qsubst1_let_typing {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ σ na ρ sA b A t T} :
    qtyping Σ Μ Γ (qsubst_mode σ ρ sA) b A ->
    qtyping Σ Μ (qvdef na ρ sA b A :: Γ) σ t T ->
    qtyping Σ Μ Γ σ (qsubst1 b 0 t) (qsubst1 b 0 T).
  Proof.
    intros Hb Ht.
    exact (qsubst_typing (Γ' := []) (qsubslet_def_tip Hb) Ht).
  Qed.

  Corollary qsubst1_let_typing_nonprop {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ σ na ρ sA b A t T} :
    Sort.is_propositional sA = false ->
    qtyping Σ Μ Γ (mult_mul σ ρ) b A ->
    qtyping Σ Μ (qvdef na ρ sA b A :: Γ) σ t T ->
    qtyping Σ Μ Γ σ (qsubst1 b 0 t) (qsubst1 b 0 T).
  Proof.
    intros Hnp Hb Ht.
    eapply qsubst1_let_typing; [rewrite qsubst_mode_nonprop; [exact Hb | exact Hnp] | exact Ht].
  Qed.

  Corollary qsubst1_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ na ρ sA A u t t' T} :
    qtyping Σ Μ Γ MZero u A ->
    wf_local Σ (forget_ctx (qvass na ρ sA A :: Γ)) ->
    qconv Σ Μ (qvass na ρ sA A :: Γ) t t' T ->
    qconv Σ Μ Γ (qsubst1 u 0 t) (qsubst1 u 0 t') (qsubst1 u 0 T).
  Proof.
    intros Hu Hwf Hc.
    eapply (qsubst_qconv (Γ' := []) (Δ := [qvass na ρ sA A]) (σ := MZero)); [| exact Hwf | exact Hc].
    apply qsubslet_ass_tip. rewrite qsubst_mode_zero. exact Hu.
  Qed.

  Corollary qsubst1_let_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ na ρ sA b A t t' T} :
    qtyping Σ Μ Γ MZero b A ->
    wf_local Σ (forget_ctx (qvdef na ρ sA b A :: Γ)) ->
    qconv Σ Μ (qvdef na ρ sA b A :: Γ) t t' T ->
    qconv Σ Μ Γ (qsubst1 b 0 t) (qsubst1 b 0 t') (qsubst1 b 0 T).
  Proof.
    intros Hb Hwf Hc.
    eapply (qsubst_qconv (Γ' := []) (Δ := [qvdef na ρ sA b A]) (σ := MZero)); [| exact Hwf | exact Hc].
    apply qsubslet_def_tip. rewrite qsubst_mode_zero. exact Hb.
  Qed.

End QSubstitution.


(* ========================================================================= *)
(** * Section 5: QTT Subtyping Chains, Typing Inversion, & Head-Type Chain   *)
(* ========================================================================= *)

Section QInversion.
  Context `{cf : checker_flags} {gc : GuardChecker}.
  Local Abbreviation qconv := (qconv0 qtyping).

  (** Chain of [qtype_Conv], [qtype_Raise], and [qtype_Lower] coercions
      connecting a term's deterministic head type [A] to any derived type [B]. *)
  Inductive qsubty_chain (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext)
    : qterm -> qterm -> Type :=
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
    intros Hc. induction Hc; intros Ht.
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
    intros Hc. induction Hc; intros Htu.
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
    intros Hle Hc. induction Hc.
    - apply qsubty_refl.
    - eapply qsubty_conv; [exact IHHc | exact (qtyping_ctx_mono Hle q) | exact (qconv_ctx_mono Hle q0)].
    - eapply qsubty_raise; [exact IHHc | exact (qtyping_ctx_mono Hle q) | exact w | exact l].
    - eapply qsubty_lower; [exact IHHc | exact (qtyping_ctx_mono Hle q) | exact w | exact l].
  Qed.

  (** ** All 13 Typing Inversion Lemmas (Inverting through Conv / Raise / Lower) *)

  Lemma qtype_Rel_inv_chain {Σ Μ Γ σ n T} :
    qtyping Σ Μ Γ σ (qRel n) T ->
    { decl : qcontext_decl &
      (wf_local Σ (forget_ctx Γ) ×
       (nth_error Γ n = Some decl) ×
       (mult_le (eff_mode σ decl.(qd_sort)) decl.(qd_mult) = true) ×
       qsubty_chain Σ Μ Γ (qlift0 (S n) decl.(qd_type)) T)%type }.
  Proof.
    intros H. remember (qRel n) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as ->. exists decl.
      repeat (assumption || split || apply qsubty_refl).
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hnth [Hml Hch]]]].
      exists decl. repeat (assumption || split).
      eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hnth [Hml Hch]]]].
      exists decl. repeat (assumption || split).
      eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hnth [Hml Hch]]]].
      exists decl. repeat (assumption || split).
      eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Sort_inv {Σ Μ Γ σ s T} :
    qtyping Σ Μ Γ σ (qSort s) T ->
    (wf_local Σ (forget_ctx Γ) ×
     wf_sort Σ s ×
     qsubty_chain Σ Μ Γ (qSort (Sort.super s)) T)%type.
  Proof.
    intros H. remember (qSort s) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as ->. repeat (assumption || split || apply qsubty_refl).
    - destruct (IH _ _ _ _ H Heq) as [Hwf [Hs Hch]].
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [Hwf [Hs Hch]].
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [Hwf [Hs Hch]].
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Prod_inv {Σ Μ Γ σ na ρ s1 s2 A B T} :
    qtyping Σ Μ Γ σ (qProd na ρ s1 s2 A B) T ->
    (qtyping Σ Μ Γ MZero A (qSort s1) ×
     Box (isSortRel s1 na.(binder_relevance)) ×
     qtyping Σ Μ (qvass na ρ s1 A :: Γ) MZero B (qSort s2) ×
     qsubty_chain Σ Μ Γ (qSort (Sort.sort_of_product s1 s2)) T)%type.
  Proof.
    intros H. remember (qProd na ρ s1 s2 A B) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> -> -> ->.
      repeat (assumption || split || apply qsubty_refl).
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB Hch]]].
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB Hch]]].
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB Hch]]].
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Lambda_inv {Σ Μ Γ σ na ρ s1 s2 A B t T} :
    qtyping Σ Μ Γ σ (qLambda na ρ s1 s2 A B t) T ->
    (qtyping Σ Μ Γ MZero A (qSort s1) ×
     Box (isSortRel s1 na.(binder_relevance)) ×
     qtyping Σ Μ (qvass na ρ s1 A :: Γ) MZero B (qSort s2) ×
     qtyping Σ Μ (qvass na ρ s1 A :: Γ) (eff_mode σ s2) t B ×
     qsubty_chain Σ Μ Γ (qProd na ρ s1 s2 A B) T)%type.
  Proof.
    intros H. remember (qLambda na ρ s1 s2 A B t) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> -> -> -> ->.
      repeat (assumption || split || apply qsubty_refl).
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB [Ht Hch]]]].
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB [Ht Hch]]]].
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hrel [HB [Ht Hch]]]].
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_LetIn_inv {Σ Μ Γ σ na ρ s sA b B t A T} :
    qtyping Σ Μ Γ σ (qLetIn na ρ s sA b B t A) T ->
    (qtyping Σ Μ Γ MZero B (qSort s) ×
     Box (isSortRel s na.(binder_relevance)) ×
     qtyping Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sA) ρ) s) b B ×
     qtyping Σ Μ (qvdef na ρ s b B :: Γ) MZero A (qSort sA) ×
     qtyping Σ Μ (qvdef na ρ s b B :: Γ) (eff_mode σ sA) t A ×
     qsubty_chain Σ Μ Γ (qsubst1 b 0 A) T)%type.
  Proof.
    intros H. remember (qLetIn na ρ s sA b B t A) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> -> -> -> -> ->.
      repeat (assumption || split || apply qsubty_refl).
    - destruct (IH _ _ _ _ H Heq) as [HB [Hrel [Hb [HA [Ht Hch]]]]].
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HB [Hrel [Hb [HA [Ht Hch]]]]].
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HB [Hrel [Hb [HA [Ht Hch]]]]].
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_App_inv {Σ Μ Γ σ na ρ sA sB A B t u T} :
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B t u) T ->
    (qtyping Σ Μ Γ MZero A (qSort sA) ×
     Box (isSortRel sA na.(binder_relevance)) ×
     qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero B (qSort sB) ×
     qtyping Σ Μ Γ (eff_mode σ sB) t (qProd na ρ sA sB A B) ×
     qtyping Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sB) ρ) sA) u A ×
     qsubty_chain Σ Μ Γ (qsubst1 u 0 B) T)%type.
  Proof.
    intros H. remember (qApp na ρ sA sB A B t u) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> -> -> -> -> ->.
      repeat (assumption || split || apply qsubty_refl).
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
      (wf_local Σ (forget_ctx Γ) ×
       declared_constant Σ cst decl ×
       consistent_instance_ext Σ decl.(cst_universes) u ×
       (qenv_const_type Μ cst = Some qT) ×
       (forget qT = decl.(cst_type)) ×
       (mult_le (eff_mode σ (subst_instance_sort u (qenv_const_sort Μ cst)))
                (qenv_const_mult Μ cst) = true) ×
       qsubty_chain Σ Μ Γ (qsubst_instance u qT) T)%type } }.
  Proof.
    intros H. remember (qConst cst u) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> ->. exists decl, qT.
      repeat (assumption || split || apply qsubty_refl).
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
    { qmdecl : qmutual_inductive_body & { qidecl : qone_inductive_body &
      (wf_local Σ (forget_ctx Γ) ×
       qdeclared_inductive Σ Μ ind mdecl idecl qmdecl qidecl ×
       consistent_instance_ext Σ mdecl.(ind_universes) u ×
       qctx_inst (fun m Γ' x T0 => qtyping Σ Μ Γ' m x T0)
         Γ MZero args (List.rev (qind_telescope qmdecl qidecl u)) ×
       qsubty_chain Σ Μ Γ (qSort (subst_instance_sort u idecl.(ind_sort))) T)%type } } } }.
  Proof.
    intros H. remember (qInd ind u args) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> ->. exists mdecl, idecl, qmdecl, qidecl.
      repeat (assumption || split || apply qsubty_refl).
    - destruct (IH _ _ _ _ H Heq) as [md [id [qmd [qid [Hwf [Hdi [Hinst [Hargs Hch]]]]]]]].
      exists md, id, qmd, qid. repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [md [id [qmd [qid [Hwf [Hdi [Hinst [Hargs Hch]]]]]]]].
      exists md, id, qmd, qid. repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [md [id [qmd [qid [Hwf [Hdi [Hinst [Hargs Hch]]]]]]]].
      exists md, id, qmd, qid. repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Construct_inv {Σ Μ Γ σ ind i u args T} :
    qtyping Σ Μ Γ σ (qConstruct ind i u args) T ->
    { mdecl : mutual_inductive_body & { idecl : one_inductive_body & { cdecl : constructor_body &
    { qmdecl : qmutual_inductive_body & { qidecl : qone_inductive_body & { qcdecl : qconstructor_body &
      (wf_local Σ (forget_ctx Γ) ×
       qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl ×
       consistent_instance_ext Σ mdecl.(ind_universes) u ×
       qctx_inst (fun m Γ' x T0 => qtyping Σ Μ Γ' m x T0)
         Γ (eff_mode σ (subst_instance_sort u idecl.(ind_sort))) args
         (List.rev (qcstr_telescope ind qmdecl qcdecl u)) ×
       qsubty_chain Σ Μ Γ (qcstr_node_type ind qmdecl qcdecl u args) T)%type } } } } } }.
  Proof.
    intros H. remember (qConstruct ind i u args) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> ->. exists mdecl, idecl, cdecl, qmdecl, qidecl, qcdecl.
      repeat (assumption || split || apply qsubty_refl).
    - destruct (IH _ _ _ _ H Heq) as [md [id [cd [qmd [qid [qcd [Hwf [Hdc [Hinst [Hargs Hch]]]]]]]]]].
      exists md, id, cd, qmd, qid, qcd. repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [md [id [cd [qmd [qid [qcd [Hwf [Hdc [Hinst [Hargs Hch]]]]]]]]]].
      exists md, id, cd, qmd, qid, qcd. repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [md [id [cd [qmd [qid [qcd [Hwf [Hdc [Hinst [Hargs Hch]]]]]]]]]].
      exists md, id, cd, qmd, qid, qcd. repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Case_inv {Σ Μ Γ σ ci p c brs T} :
    qtyping Σ Μ Γ σ (qCase ci p c brs) T ->
    { indices : list qterm & { ps : sort &
    { mdecl : mutual_inductive_body & { idecl : one_inductive_body &
    { qmdecl : qmutual_inductive_body & { qidecl : qone_inductive_body &
      let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
      let qptm := qcase_motive qpredctx p in
      let ind_sort_u := subst_instance_sort p.(qpuinst) idecl.(ind_sort) in
      (qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl ×
       qtyping Σ Μ (qpredctx ++ Γ) MZero p.(qpreturn) (qSort ps) ×
       qtyping Σ Μ Γ (eff_mode (eff_mode σ ps) ind_sort_u) c
         (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices)) ×
       qcase_side_conditions qtyping Σ Μ Γ ci p ps mdecl idecl qmdecl qidecl indices qpredctx ×
       qcase_branch_typing qtyping Σ Μ Γ (eff_mode σ ps) ci p ps mdecl idecl qmdecl qidecl qptm brs ×
       qtyping Σ Μ Γ MZero (qcase_type qpredctx p indices c) (qSort ps) ×
       qsubty_chain Σ Μ Γ (qcase_type qpredctx p indices c) T)%type } } } } } }.
  Proof.
    intros H. remember (qCase ci p c brs) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> ->.
      exists indices, ps, mdecl, idecl, qmdecl, qidecl.
      repeat (assumption || split || apply qsubty_refl).
    - destruct (IH _ _ _ _ H Heq) as [idx [ps [md [id [qmd [qid [Hdi [Hp [Hc [Hside [Hbrs [Hcty Hch]]]]]]]]]]]].
      exists idx, ps, md, id, qmd, qid. repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [idx [ps [md [id [qmd [qid [Hdi [Hp [Hc [Hside [Hbrs [Hcty Hch]]]]]]]]]]]].
      exists idx, ps, md, id, qmd, qid. repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [idx [ps [md [id [qmd [qid [Hdi [Hp [Hc [Hside [Hbrs [Hcty Hch]]]]]]]]]]]].
      exists idx, ps, md, id, qmd, qid. repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Proj_inv {Σ Μ Γ σ p u args fm s c T} :
    qtyping Σ Μ Γ σ (qProj p u args fm s c) T ->
    { mdecl : mutual_inductive_body & { idecl : one_inductive_body &
    { cdecl : constructor_body & { pdecl : projection_body &
    { qmdecl : qmutual_inductive_body & { qidecl : qone_inductive_body &
    { qcdecl : qconstructor_body & { qpdecl : qprojection_body &
      (qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ×
       consistent_instance_ext Σ mdecl.(ind_universes) u ×
       (fm = qpdecl.(qproj_mult)) ×
       (mult_le (eff_mode σ s) fm = true) ×
       qtyping Σ Μ Γ (eff_mode σ s) c (qInd p.(proj_ind) u args) ×
       (#|args| = ind_npars mdecl) ×
       qctx_inst (fun m Γ' x T0 => qtyping Σ Μ Γ' m x T0)
         Γ MZero args (List.rev (qsubst_instance_ctx u qmdecl.(qind_params))) ×
       qtyping Σ Μ Γ MZero (qsubst0 (c :: List.rev args) (qsubst_instance u qpdecl.(qproj_type))) (qSort s) ×
       eq_sort Σ (subst_instance_sort u pdecl.(proj_sort)) s ×
       qsubty_chain Σ Μ Γ (qsubst0 (c :: List.rev args) (qsubst_instance u qpdecl.(qproj_type))) T)%type } } } } } } } }.
  Proof.
    intros H. remember (qProj p u args fm s c) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> -> -> ->.
      exists mdecl, idecl, cdecl, pdecl, qmdecl, qidecl, qcdecl, qpdecl.
      repeat (assumption || split || apply qsubty_refl).
    - destruct (IH _ _ _ _ H Heq) as [md [id [cd [pd [qmd [qid [qcd [qpd [Hdp [Hi [Hfm [Hml [Hc [Hl [Hp [Hsty [Heqs Hch]]]]]]]]]]]]]]]]].
      exists md, id, cd, pd, qmd, qid, qcd, qpd. repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [md [id [cd [pd [qmd [qid [qcd [qpd [Hdp [Hi [Hfm [Hml [Hc [Hl [Hp [Hsty [Heqs Hch]]]]]]]]]]]]]]]]].
      exists md, id, cd, pd, qmd, qid, qcd, qpd. repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [md [id [cd [pd [qmd [qid [qcd [qpd [Hdp [Hi [Hfm [Hml [Hc [Hl [Hp [Hsty [Heqs Hch]]]]]]]]]]]]]]]]].
      exists md, id, cd, pd, qmd, qid, qcd, qpd. repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Fix_inv {Σ Μ Γ σ mfix n T} :
    qtyping Σ Μ Γ σ (qFix mfix n) T ->
    { decl : qdef qterm &
      (wf_local Σ (forget_ctx Γ) ×
       fix_guard Σ (forget_ctx Γ) (List.map (forget_def forget) mfix) ×
       (nth_error mfix n = Some decl) ×
       All (fun d =>
         qtyping Σ Μ Γ MZero d.(qdef_type) (qSort d.(qdef_sort)) ×
         Box (isSortRel d.(qdef_sort) d.(qdef_name).(binder_relevance))) mfix ×
       All (fun d =>
         qtyping Σ Μ (qfix_context mfix ++ Γ) (eff_mode (eff_mode σ decl.(qdef_sort)) d.(qdef_sort))
           d.(qdef_body) (qlift0 #|mfix| d.(qdef_type)) ×
         qtyping Σ Μ (qfix_context mfix ++ Γ) MZero
           (qlift0 #|mfix| d.(qdef_type)) (qSort d.(qdef_sort)) ×
         Box (isSortRel d.(qdef_sort) d.(qdef_name).(binder_relevance))) mfix ×
       wf_fixpoint Σ (List.map (forget_def forget) mfix) ×
       All (fun ob => on_obligation (typing Σ) (forget_ctx Γ) ob)
           (guard_obligations Σ (List.map (forget_def forget) mfix)) ×
       qsubty_chain Σ Μ Γ decl.(qdef_type) T)%type }.
  Proof.
    intros H. remember (qFix mfix n) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> ->. exists decl.
      repeat (assumption || split || apply qsubty_refl).
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hg [Hnth [Hty [Hbd [Hwff [Hobs Hch]]]]]]]].
      exists decl. repeat (assumption || split). eapply qsubty_conv; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hg [Hnth [Hty [Hbd [Hwff [Hobs Hch]]]]]]]].
      exists decl. repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [decl [Hwf [Hg [Hnth [Hty [Hbd [Hwff [Hobs Hch]]]]]]]].
      exists decl. repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  Lemma qtype_Up_inv {Σ Μ Γ σ s s' A T} :
    qtyping Σ Μ Γ σ (qUp s s' A) T ->
    (qtyping Σ Μ Γ MZero A (qSort s) ×
     wf_sort Σ s' ×
     leq_sort (global_ext_constraints Σ) s s' ×
     qsubty_chain Σ Μ Γ (qSort s') T)%type.
  Proof.
    intros H. remember (qUp s s' A) as tm eqn:Heq.
    revert Γ σ tm T H Heq. fix IH 5.
    intros Γ0 σ0 tm0 T0 H Heq. destruct H; try discriminate.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hs' [Hleq Hch]]].
      repeat (assumption || split). eapply qsubty_conv; eassumption.
    - injection Heq as -> -> ->.
      repeat (assumption || split || apply qsubty_refl).
    - destruct (IH _ _ _ _ H Heq) as [HA [Hs' [Hleq Hch]]].
      repeat (assumption || split). eapply qsubty_raise; eassumption.
    - destruct (IH _ _ _ _ H Heq) as [HA [Hs' [Hleq Hch]]].
      repeat (assumption || split). eapply qsubty_lower; eassumption.
  Qed.

  (** ** Deterministic Head-Type Decomposition ([qtyping_head_chain]) *)

  Theorem qtyping_head_chain {Σ Μ Γ σ t T} :
    qtyping Σ Μ Γ σ t T ->
    { A : qterm & (qhead_type Σ Μ Γ t A * qtyping Σ Μ Γ σ t A * qsubty_chain Σ Μ Γ A T)%type }.
  Proof.
    revert Γ σ t T. fix IH 5. intros Γ0 σ0 t0 T0 H.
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
        Hdi Hpret Hc Hside Hbrs Hcty
    | Γ σ p c u mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args fm s
        Hdp Hinst Hfm Hml Hc Hlen Hpars Hsty Heqs
    | Γ σ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
    | Γ σ t A B s Ht HB Hconv
    | Γ σ A s s' HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    ].
    - exists (qlift0 (S n) decl.(qd_type)).
      repeat split; [eapply qhead_Rel; exact Hnth | eapply qtype_Rel; eassumption | apply qsubty_refl].
    - exists (qSort (Sort.super s)).
      repeat split; [apply qhead_Sort | eapply qtype_Sort; eassumption | apply qsubty_refl].
    - exists (qSort (Sort.sort_of_product s1 s2)).
      repeat split; [apply qhead_Prod | eapply qtype_Prod; eassumption | apply qsubty_refl].
    - exists (qProd na ρ s1 s2 A B).
      repeat split; [apply qhead_Lambda | eapply qtype_Lambda; eassumption | apply qsubty_refl].
    - exists (qsubst1 b 0 A).
      repeat split; [apply qhead_LetIn | eapply qtype_LetIn; eassumption | apply qsubty_refl].
    - exists (qsubst1 u 0 B).
      repeat split; [apply qhead_App | eapply qtype_App; eassumption | apply qsubty_refl].
    - exists (qsubst_instance u qT).
      repeat split; [eapply qhead_Const; exact Hqt | eapply qtype_Const; eassumption | apply qsubty_refl].
    - exists (qSort (subst_instance_sort u idecl.(ind_sort))).
      repeat split; [eapply qhead_Ind; exact Hdi | eapply qtype_Ind; eassumption | apply qsubty_refl].
    - exists (qcstr_node_type ind qmdecl qcdecl u args).
      repeat split; [eapply qhead_Construct; exact Hdc | eapply qtype_Construct; eassumption | apply qsubty_refl].
    - exists (qcase_type qpredctx p indices c).
      pose proof Hside as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hindeq _]]]]]]]]]]].
      repeat split; [eapply qhead_Case; [exact Hdi | exact Hindeq] | eapply qtype_Case; eassumption | apply qsubty_refl].
    - exists (qsubst0 (c :: List.rev args) (qsubst_instance u qpdecl.(qproj_type))).
      repeat split; [eapply qhead_Proj; exact Hdp | eapply qtype_Proj; eassumption | apply qsubty_refl].
    - exists decl.(qdef_type).
      repeat split; [eapply qhead_Fix; exact Hnth | eapply qtype_Fix; eassumption | apply qsubty_refl].
    - destruct (IH _ _ _ _ Ht) as [A0 [[Hh Ht0] Hch]].
      exists A0. repeat split; [exact Hh | exact Ht0 | eapply qsubty_conv; eassumption].
    - exists (qSort s').
      repeat split; [apply qhead_Up | eapply qtype_Up; eassumption | apply qsubty_refl].
    - destruct (IH _ _ _ _ Ht) as [A0 [[Hh Ht0] Hch]].
      exists A0. repeat split; [exact Hh | exact Ht0 | eapply qsubty_raise; eassumption].
    - destruct (IH _ _ _ _ Ht) as [A0 [[Hh Ht0] Hch]].
      exists A0. repeat split; [exact Hh | exact Ht0 | eapply qsubty_lower; eassumption].
  Qed.

  Corollary qtyping_unique_chain {Σ Μ Γ σ1 σ2 t T1 T2} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qtyping Σ Μ Γ σ1 t T1 ->
    qtyping Σ Μ Γ σ2 t T2 ->
    { A : qterm & (qhead_type Σ Μ Γ t A * qsubty_chain Σ Μ Γ A T1 * qsubty_chain Σ Μ Γ A T2)%type }.
  Proof.
    intros Hnd H1 H2.
    destruct (qtyping_head_chain H1) as [A1 [[Hh1 _] Hch1]].
    destruct (qtyping_head_chain H2) as [A2 [[Hh2 _] Hch2]].
    pose proof (qhead_type_unique Hnd Hh1 Hh2) as <-.
    exists A1. repeat split; assumption.
  Qed.

End QInversion.

(* ========================================================================= *)
(** * Section 6: QTT Branch Instantiation Lemmas                             *)
(* ========================================================================= *)

Lemma qcontext_no_lets_assumptions Δ :
  qcontext_no_lets Δ = true ->
  qcontext_assumptions Δ = #|Δ|.
Proof.
  unfold qcontext_no_lets.
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; cbn; intro H; [reflexivity | discriminate | f_equal; exact (IH H)].
Qed.

Lemma qcontext_no_lets_app Δ1 Δ2 :
  qcontext_no_lets (Δ1 ++ Δ2) = qcontext_no_lets Δ1 && qcontext_no_lets Δ2.
Proof.
  unfold qcontext_no_lets. apply forallb_app.
Qed.

Lemma qcontext_no_lets_qlift_ctx n k Δ :
  qcontext_no_lets (qlift_ctx n k Δ) = qcontext_no_lets Δ.
Proof.
  unfold qcontext_no_lets.
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; cbn; [reflexivity | reflexivity | exact IH].
Qed.

Lemma qcontext_no_lets_qsubst_ctx s k Δ :
  qcontext_no_lets (qsubst_ctx s k Δ) = qcontext_no_lets Δ.
Proof.
  unfold qcontext_no_lets.
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; cbn; [reflexivity | reflexivity | exact IH].
Qed.

Lemma qcontext_no_lets_qsubst_instance_ctx u Δ :
  qcontext_no_lets (qsubst_instance_ctx u Δ) = qcontext_no_lets Δ.
Proof.
  unfold qcontext_no_lets, qsubst_instance_ctx.
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; cbn; [reflexivity | reflexivity | exact IH].
Qed.

Lemma qcontext_no_lets_qexpand_lets_ctx Γ Δ :
  qcontext_no_lets (qexpand_lets_ctx Γ Δ) = qcontext_no_lets Δ.
Proof.
  unfold qexpand_lets_ctx, qexpand_lets_k_ctx.
  rewrite qcontext_no_lets_qsubst_ctx, qcontext_no_lets_qlift_ctx. reflexivity.
Qed.

Lemma qextended_subst_no_lets_nth Δ m j :
  qcontext_no_lets Δ = true ->
  j < #|Δ| ->
  nth_error (qextended_subst Δ m) j = Some (qRel (m + j)).
Proof.
  unfold qcontext_no_lets.
  revert m j.
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros m j Hnl Hlt; cbn in *; [lia | discriminate |].
  destruct j as [| j']; cbn.
  - f_equal. f_equal; lia.
  - rewrite (IH (S m) j' Hnl ltac:(lia)). f_equal. f_equal; lia.
Qed.

Lemma qexpand_lets_k_no_lets Δ k t :
  qcontext_no_lets Δ = true ->
  qexpand_lets_k Δ k t = t.
Proof.
  intros Hnl. unfold qexpand_lets_k.
  rewrite (qcontext_no_lets_assumptions Δ Hnl).
  revert k. induction t using qterm_rect_all; intros k0;
    try (cbn; reflexivity);
    try (cbn; f_equal; auto; fail).
  - cbn [qlift qsubst].
    destruct (Nat.leb_spec (k0 + #|Δ|) n).
    + destruct (Nat.leb_spec k0 (#|Δ| + n)); [| lia].
      assert (Hnone : nth_error (qextended_subst Δ 0) (#|Δ| + n - k0) = None).
      { apply nth_error_None. rewrite qextended_subst_length. lia. }
      rewrite Hnone, qextended_subst_length. f_equal; lia.
    + destruct (Nat.leb_spec k0 n).
      * rewrite (qextended_subst_no_lets_nth Δ 0 (n - k0) Hnl ltac:(lia)).
        cbn [qlift0 qlift Nat.leb]. f_equal; lia.
      * reflexivity.
  - cbn. f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn [qlift qsubst]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * rewrite Nat.add_assoc. apply IHt.
    + apply IHt0.
    + rewrite map_map. induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      destruct br; unfold qlift_branch; cbn. f_equal.
      rewrite Nat.add_assoc. apply Hbd.
  - cbn. f_equal; [| apply IHt].
    rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite map_map, length_map.
    rewrite Nat.add_assoc.
    generalize (#|mfix| + k0) as kk. intro kk.
    induction X as [| x xs [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    destruct x; unfold qlift_def; cbn. f_equal; [apply Ht | apply Hb].
Qed.

Lemma qexpand_lets_no_lets Δ t :
  qcontext_no_lets Δ = true ->
  qexpand_lets Δ t = t.
Proof.
  apply qexpand_lets_k_no_lets.
Qed.

Lemma qexpand_lets_ctx_no_lets Γ Δ :
  qcontext_no_lets Γ = true ->
  qexpand_lets_ctx Γ Δ = Δ.
Proof.
  intros Hnl. unfold qexpand_lets_ctx, qexpand_lets_k_ctx. cbn [Nat.add].
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; cbn; [reflexivity | |].
  - rewrite IH, qlift_ctx_length. f_equal.
    unfold qsubst_decl, qlift_decl; cbn. f_equal.
    + f_equal. rewrite Nat.add_0_r.
      exact (qexpand_lets_k_no_lets Γ #|Δ'| b Hnl).
    + rewrite Nat.add_0_r.
      exact (qexpand_lets_k_no_lets Γ #|Δ'| ty Hnl).
  - rewrite IH, qlift_ctx_length. f_equal.
    unfold qsubst_decl, qlift_decl; cbn. f_equal.
    rewrite Nat.add_0_r.
    exact (qexpand_lets_k_no_lets Γ #|Δ'| ty Hnl).
Qed.

Lemma qsubst0_qreln_no_lets s l p Δ :
  qcontext_no_lets Δ = true ->
  p + #|Δ| <= #|s| ->
  List.map (qsubst0 s) (qreln l p Δ) =
  List.rev (firstn #|Δ| (skipn p s)) ++ List.map (qsubst0 s) l.
Proof.
  unfold qcontext_no_lets.
  revert l p.
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros l p Hnl Hle; cbn in *; [reflexivity | discriminate |].
  rewrite (IH (qRel p :: l) (p + 1) Hnl ltac:(lia)).
  cbn [List.map].
  assert (Hnth : exists x, nth_error s p = Some x).
  { destruct (nth_error s p) as [x|] eqn:H; [exists x; reflexivity |].
    apply nth_error_None in H. lia. }
  destruct Hnth as [x Hx].
  assert (Hskip : skipn p s = x :: skipn (p + 1) s).
  { replace (p + 1) with (S p) by lia.
    clear -Hx. revert p Hx. induction s as [| a s' IHs]; intros [| p'] Hx; cbn in *; try discriminate.
    - injection Hx as ->. reflexivity.
    - exact (IHs p' Hx). }
  rewrite Hskip. cbn [firstn List.rev].
  rewrite <- app_assoc. f_equal. cbn.
  unfold qsubst0; cbn [qsubst]. rewrite Nat.sub_0_r, Hx, qlift0_0. reflexivity.
Qed.

Lemma qsubst0_qto_extended_list_no_lets l Δ :
  qcontext_no_lets Δ = true ->
  #|l| = #|Δ| ->
  List.map (qsubst0 (List.rev l)) (qto_extended_list Δ) = l.
Proof.
  intros Hnl Hlen.
  unfold qto_extended_list, qto_extended_list_k.
  rewrite (qsubst0_qreln_no_lets (List.rev l) [] 0 Δ Hnl); [| rewrite List.length_rev; lia].
  cbn [skipn List.map]. rewrite app_nil_r, <- Hlen, <- List.length_rev, firstn_all, List.rev_involutive.
  reflexivity.
Qed.

Lemma qcstr_node_type_parameters {ind qmdecl qcdecl u args pars indices} :
  #|pars| = qcontext_assumptions qmdecl.(qind_params) ->
  #|args| = qcontext_assumptions (qcstr_telescope ind qmdecl qcdecl u) ->
  qcstr_node_type ind qmdecl qcdecl u args = qInd ind u (pars ++ indices) ->
  firstn (qcontext_assumptions qmdecl.(qind_params)) args = pars /\
  qcstr_node_indices ind qmdecl qcdecl u args = indices.
Proof.
  intros Hpars Hargs Hnode.
  unfold qcstr_telescope in Hargs.
  rewrite qcontext_assumptions_app, !qsubst_instance_ctx_assumptions in Hargs.
  assert (Hpre : #|firstn (qcontext_assumptions qmdecl.(qind_params)) args| = #|pars|).
  { rewrite length_firstn. lia. }
  unfold qcstr_node_type in Hnode. injection Hnode as Hnode.
  pose proof (f_equal (firstn #|pars|) Hnode) as Hfirst.
  rewrite firstn_app_left in Hfirst; [| symmetry; exact Hpre].
  rewrite firstn_app_left in Hfirst; [| reflexivity].
  split; [exact Hfirst |].
  rewrite Hfirst in Hnode. eapply app_inv_head; exact Hnode.
Qed.

Lemma qiota_red_no_lets npar p args br :
  qcontext_no_lets br.(qb_ctx) = true ->
  qiota_red npar p args br =
  qsubst0 (List.rev (List.skipn npar args)) br.(qb_body).
Proof.
  intros Hnl.
  unfold qiota_red.
  rewrite qexpand_lets_no_lets; [reflexivity |].
  unfold qinst_case_branch_context, qinst_case_context.
  rewrite qcontext_no_lets_qsubst_ctx, qcontext_no_lets_qsubst_instance_ctx.
  exact Hnl.
Qed.

Lemma qcase_branch_type_subst_no_lets
  {ci mdecl idecl qmdecl qidecl qcdecl p br args indices i} :
  let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
  let qptm := qcase_motive qpredctx p in
  let sb := List.rev (List.skipn (qcontext_assumptions qmdecl.(qind_params)) args) in
  qcontext_no_lets qmdecl.(qind_params) = true ->
  qcontext_no_lets qcdecl.(qcstr_args) = true ->
  #|p.(qpparams)| = qcontext_assumptions qmdecl.(qind_params) ->
  #|args| = qcontext_assumptions (qcstr_telescope ci.(ci_ind) qmdecl qcdecl p.(qpuinst)) ->
  qcstr_node_type ci.(ci_ind) qmdecl qcdecl p.(qpuinst) args =
    qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices) ->
  qsubst0 sb (qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm i qcdecl).2 =
    qcase_type qpredctx p indices (qConstruct ci.(ci_ind) i p.(qpuinst) args).
Proof.
  intros qpredctx qptm sb Hnl_p Hnl_a Hparlen Harglen Hnode.
  pose proof (qcstr_node_type_parameters Hparlen Harglen Hnode) as [Hfirst Hidx].
  assert (Hsblen : #|sb| = #|qcdecl.(qcstr_args)|).
  { unfold sb. rewrite List.length_rev, length_skipn, Harglen.
    unfold qcstr_telescope.
    rewrite qcontext_assumptions_app, !qsubst_instance_ctx_assumptions,
            (qcontext_no_lets_assumptions _ Hnl_a).
    lia. }
  assert (Hskiplen : #|List.skipn (qcontext_assumptions qmdecl.(qind_params)) args| = #|qcdecl.(qcstr_args)|).
  { rewrite <- List.length_rev. exact Hsblen. }
  assert (Hcstr :
    qsubst0 sb (qConstruct ci.(ci_ind) i p.(qpuinst)
      (List.map (qlift0 #|qcdecl.(qcstr_args)|) p.(qpparams) ++ qto_extended_list qcdecl.(qcstr_args))) =
    qConstruct ci.(ci_ind) i p.(qpuinst) args).
  { cbn [qsubst0 qsubst]. f_equal. rewrite map_app.
    assert (Hmp : List.map (qsubst0 sb) (List.map (qlift0 #|qcdecl.(qcstr_args)|) p.(qpparams)) = p.(qpparams)).
    { rewrite map_map. rewrite <- (map_id p.(qpparams)) at 2.
      apply map_ext. intro x. unfold qsubst0, qlift0.
      apply qsimpl_subst_k. symmetry; exact Hsblen. }
    change (List.map (qsubst sb 0)) with (List.map (qsubst0 sb)).
    rewrite Hmp. unfold sb.
    rewrite (qsubst0_qto_extended_list_no_lets _ _ Hnl_a Hskiplen), <- Hfirst.
    apply firstn_skipn. }
  assert (Hidxs :
    List.map (qsubst0 sb)
      (List.map (qsubst (List.rev p.(qpparams)) #|qcdecl.(qcstr_args)|)
        (List.map (qexpand_lets_k (qsubst_instance_ctx p.(qpuinst) qmdecl.(qind_params)) #|qcdecl.(qcstr_args)|)
          (List.map (qsubst_instance p.(qpuinst)) qcdecl.(qcstr_indices)))) = indices).
  { rewrite <- Hidx. unfold qcstr_node_indices. rewrite !map_map.
    apply map_ext. intro x.
    rewrite qexpand_lets_k_no_lets; [| rewrite qcontext_no_lets_qsubst_instance_ctx; exact Hnl_p].
    rewrite qexpand_lets_no_lets;
      [| unfold qcstr_telescope; rewrite qcontext_no_lets_app, !qcontext_no_lets_qsubst_instance_ctx, Hnl_a, Hnl_p; reflexivity].
    unfold qsubst0.
    rewrite <- Hsblen, <- (Nat.add_0_l #|sb|) at 1.
    rewrite <- (qsubst_app_simpl (qsubst_instance p.(qpuinst) x) sb (List.rev p.(qpparams)) 0).
    f_equal. unfold sb.
    rewrite <- List.rev_app_distr, <- Hfirst, firstn_skipn. reflexivity. }
  unfold qcase_branch_type, qcase_branch_type_gen; cbn [snd].
  unfold qcase_type, qsubst0.
  rewrite qsubst_qmkApps, qsubst_qapp_spine, map_app.
  cbn [List.map].
  change (qcase_predicate_context_gen ci.(ci_ind) mdecl idecl qmdecl qidecl p.(qpparams) p.(qpuinst) (qforget_types p.(qpcontext)))
    with qpredctx.
  change (qsubst sb (#|qlift_ctx #|qcdecl.(qcstr_args)| 0 qpredctx| + 0) (qSort p.(qpsort)))
    with (qSort p.(qpsort)).
  change (qlift0 #|qcdecl.(qcstr_args)| qptm) with (qlift #|qcdecl.(qcstr_args)| 0 qptm).
  rewrite (qsimpl_subst_k sb qptm 0 #|qcdecl.(qcstr_args)| (eq_sym Hsblen)).
  rewrite (qsubst_ctx_qlift_ctx_cancel sb 0 #|qcdecl.(qcstr_args)| qpredctx (eq_sym Hsblen)).
  change (qsubst sb 0) with (qsubst0 sb).
  rewrite Hidxs, Hcstr. reflexivity.
Qed.

(** Helpers for splitting [qctx_inst] along a constructor telescope and
    converting [qctx_inst] to [qsubslet] for let-free constructor fields. *)

Lemma qsubst_telescope_length s k Δ :
  #|qsubst_telescope s k Δ| = #|Δ|.
Proof. unfold qsubst_telescope. apply mapi_length. Qed.

Lemma qsubst_telescope_app s k Δ1 Δ2 :
  qsubst_telescope s k (Δ1 ++ Δ2) =
  qsubst_telescope s k Δ1 ++ qsubst_telescope s (#|Δ1| + k) Δ2.
Proof.
  unfold qsubst_telescope. rewrite mapi_app. f_equal.
  apply mapi_ext. intros i d. f_equal; lia.
Qed.

Lemma qcontext_no_lets_qsubst_telescope s k Δ :
  qcontext_no_lets (qsubst_telescope s k Δ) = qcontext_no_lets Δ.
Proof.
  unfold qcontext_no_lets, qsubst_telescope, mapi. generalize 0 as i.
  induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros i; cbn; [reflexivity | reflexivity | apply IH].
Qed.

Lemma qctx_inst_app_inv_no_lets {P : mult -> qcontext -> qterm -> qterm -> Type} {Γ σ args Δ1 Δ2} :
  qcontext_no_lets Δ1 = true ->
  qctx_inst P Γ σ args (Δ1 ++ Δ2) ->
  qctx_inst P Γ σ (firstn #|Δ1| args) Δ1 ×
  qctx_inst P Γ σ (skipn #|Δ1| args) (qsubst_telescope (List.rev (firstn #|Δ1| args)) 0 Δ2).
Proof.
  remember #|Δ1| as n eqn:Hn.
  revert Δ1 args Δ2 Hn.
  induction n as [| n' IH]; intros [| [na ρ ds [b|] ty] Δ1'] args Δ2 Hn Hnl Hci; cbn in *; try discriminate.
  - split; [constructor |].
    unfold qsubst_telescope, mapi.
    assert (Heq : mapi_rec (fun i d => qsubst_decl [] (i + 0) d) Δ2 0 = Δ2).
    { clear Hci. generalize 0 at 2 as k. induction Δ2 as [| [na' ρ' ds' [b'|] ty'] Δ2' IH2]; intros k; cbn; [reflexivity | |].
      - f_equal; [unfold qsubst_decl; cbn; rewrite !qsubst_empty; reflexivity | apply IH2].
      - f_equal; [unfold qsubst_decl; cbn; rewrite qsubst_empty; reflexivity | apply IH2]. }
    rewrite Heq. exact Hci.
  - inversion Hci as [| na0 ρ0 s0 t0 a args' Δ0 Ha Hrest |]; subst.
    injection Hn as Hn'. subst n'.
    rewrite qsubst_telescope_app, Nat.add_0_r in Hrest.
    assert (Hnl' : qcontext_no_lets (qsubst_telescope [a] 0 Δ1') = true)
      by (rewrite qcontext_no_lets_qsubst_telescope; exact Hnl).
    assert (Hlen' : #|Δ1'| = #|qsubst_telescope [a] 0 Δ1'|) by (rewrite qsubst_telescope_length; reflexivity).
    destruct (IH (qsubst_telescope [a] 0 Δ1') args' (qsubst_telescope [a] #|Δ1'| Δ2) Hlen' Hnl' Hrest) as [H1 H2].
    split.
    + apply qctx_inst_ass; [exact Ha | exact H1].
    + assert (Hcomp :
        qsubst_telescope (List.rev (firstn #|Δ1'| args')) 0 (qsubst_telescope [a] #|Δ1'| Δ2) =
        qsubst_telescope (List.rev (firstn #|Δ1'| args') ++ [a]) 0 Δ2).
      { unfold qsubst_telescope. rewrite mapi_mapi. apply mapi_ext. intros j d.
        unfold qsubst_decl; cbn. f_equal.
        - destruct d.(qd_body) as [bd|]; cbn; [| reflexivity].
          f_equal. rewrite !Nat.add_0_r.
          assert (Hlen_f : #|List.rev (firstn #|Δ1'| args')| = #|Δ1'|).
          { rewrite List.length_rev, length_firstn.
            pose proof (qctx_inst_length Hrest) as Hl.
            rewrite qcontext_assumptions_app, qcontext_assumptions_qsubst_telescope,
                    (qcontext_no_lets_assumptions _ Hnl) in Hl. lia. }
          rewrite (qsubst_app_simpl bd (List.rev (firstn #|Δ1'| args')) [a] j).
          rewrite Hlen_f. f_equal; f_equal; lia.
        - rewrite !Nat.add_0_r.
          assert (Hlen_f : #|List.rev (firstn #|Δ1'| args')| = #|Δ1'|).
          { rewrite List.length_rev, length_firstn.
            pose proof (qctx_inst_length Hrest) as Hl.
            rewrite qcontext_assumptions_app, qcontext_assumptions_qsubst_telescope,
                    (qcontext_no_lets_assumptions _ Hnl) in Hl. lia. }
          rewrite (qsubst_app_simpl d.(qd_type) (List.rev (firstn #|Δ1'| args')) [a] j).
          rewrite Hlen_f. f_equal; f_equal; lia. }
      cbn [firstn skipn List.rev]. rewrite <- Hcomp. exact H2.
Qed.

Lemma qctx_inst_alpha {P : mult -> qcontext -> qterm -> qterm -> Type} {Γ σ args Δ Δ'} :
  qeq_context_upto_names Δ Δ' ->
  qctx_inst P Γ σ args Δ ->
  qctx_inst P Γ σ args Δ'.
Proof.
  intros Hα Hci. revert Δ' Hα.
  induction Hci as [| na ρ s t i inst Δ Hi Hrest IH | na ρ s b t inst Δ Hrest IH];
    intros Δ' Hα; inversion Hα as [| d1 d2 l1 l2 Hd Htl]; subst.
  - constructor.
  - inversion Hd; subst. apply qctx_inst_ass; [exact Hi |].
    apply IH.
    clear -Htl. unfold qsubst_telescope, mapi.
    assert (Hgen : forall k,
      qeq_context_upto_names
        (mapi_rec (fun k' d => qsubst_decl [i] (k' + 0) d) Δ k)
        (mapi_rec (fun k' d => qsubst_decl [i] (k' + 0) d) l2 k)).
    { induction Htl as [| x y xs ys Hxy Hrest IH]; intros k; cbn; [constructor |].
      constructor; [destruct Hxy; cbn; constructor; exact e | apply IH]. }
    exact (Hgen 0).
  - inversion Hd; subst. apply qctx_inst_def.
    apply IH.
    clear -Htl. unfold qsubst_telescope, mapi.
    assert (Hgen : forall k,
      qeq_context_upto_names
        (mapi_rec (fun k' d => qsubst_decl [b] (k' + 0) d) Δ k)
        (mapi_rec (fun k' d => qsubst_decl [b] (k' + 0) d) l2 k)).
    { induction Htl as [| x y xs ys Hxy Hrest IH]; intros k; cbn; [constructor |].
      constructor; [destruct Hxy; cbn; constructor; exact e | apply IH]. }
    exact (Hgen 0).
Qed.

Lemma qcase_branch_qctx_inst_no_lets
  {P : mult -> qcontext -> qterm -> qterm -> Type}
  {Γ σ ind qmdecl qcdecl p br args indices} :
  qcontext_no_lets qmdecl.(qind_params) = true ->
  #|p.(qpparams)| = qcontext_assumptions qmdecl.(qind_params) ->
  qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ind qmdecl qcdecl) ->
  qctx_inst P Γ σ args (List.rev (qcstr_telescope ind qmdecl qcdecl p.(qpuinst))) ->
  qcstr_node_type ind qmdecl qcdecl p.(qpuinst) args =
    qInd ind p.(qpuinst) (p.(qpparams) ++ indices) ->
  qctx_inst P Γ σ (List.skipn (qcontext_assumptions qmdecl.(qind_params)) args)
    (List.rev (qcase_branch_context ind qmdecl p (qforget_types br.(qb_ctx)) qcdecl)).
Proof.
  intros Hnl_p Hparlen Hα Hci Hnode.
  pose proof (qctx_inst_length Hci) as Harglen.
  rewrite qcontext_assumptions_rev in Harglen.
  pose proof (qcstr_node_type_parameters Hparlen Harglen Hnode) as [Hfirst _].
  unfold qcstr_telescope in Hci.
  rewrite List.rev_app_distr in Hci.
  assert (Hnl_rev : qcontext_no_lets (List.rev (qsubst_instance_ctx p.(qpuinst) qmdecl.(qind_params))) = true).
  { unfold qcontext_no_lets. rewrite forallb_rev.
    change (qcontext_no_lets (qsubst_instance_ctx p.(qpuinst) qmdecl.(qind_params)) = true).
    rewrite qcontext_no_lets_qsubst_instance_ctx. exact Hnl_p. }
  destruct (qctx_inst_app_inv_no_lets Hnl_rev Hci) as [_ Hb].
  rewrite List.length_rev, qsubst_instance_ctx_length, <- (qcontext_no_lets_assumptions _ Hnl_p) in Hb.
  rewrite Hfirst, <- qsubst_ctx_rev in Hb.
  rewrite (qcase_branch_context_eq ind qmdecl qcdecl p br Hα).
  eapply qctx_inst_alpha; [| exact Hb].
  apply All2_rev.
  unfold qinst_case_branch_context, qinst_case_context.
  assert (Hsub :
    qsubst_ctx (List.rev p.(qpparams)) 0 (qsubst_instance_ctx p.(qpuinst) qcdecl.(qcstr_args)) =
    qsubst_ctx (List.rev p.(qpparams)) 0 (qsubst_instance_ctx p.(qpuinst) (qcstr_branch_context ind qmdecl qcdecl))).
  { unfold qcstr_branch_context. rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p). reflexivity. }
  rewrite Hsub.
  assert (Hinst_α : forall Γ1 Γ2, qeq_context_upto_names Γ1 Γ2 ->
    qeq_context_upto_names (qinst_case_context p.(qpparams) p.(qpuinst) Γ1)
                           (qinst_case_context p.(qpparams) p.(qpuinst) Γ2)).
  { intros Γ1 Γ2 H12. unfold qinst_case_context.
    induction H12 as [| d1 d2 l1 l2 Hd Htl IH]; cbn; [constructor |].
    constructor; [| exact IH].
    rewrite !length_map, (qeq_context_upto_names_length Htl).
    destruct Hd; cbn; constructor; exact e. }
  apply Hinst_α. apply qeq_context_upto_names_sym. exact Hα.
Qed.

Section QBranchSubslet.
  Context `{cf : checker_flags} {gc : GuardChecker}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
          {positivity_criterion : PositivityCriterion}
          {positivity_stable : PositivityStable}.

  Lemma qctx_inst_to_qsubslet_no_lets {Σ Μ Γ σ args Δ} :
    qcontext_no_lets Δ = true ->
    (forall d, In d Δ -> mult_le (qsubst_mode σ d.(qd_mult) d.(qd_sort))
                                 (eff_mode (mult_mul σ d.(qd_mult)) d.(qd_sort)) = true) ->
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ σ args (List.rev Δ) ->
    qsubslet Σ Μ Γ σ (List.rev args) Δ.
  Proof.
    intros Hnl Hmode Hci.
    revert args Hci.
    induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros args Hci.
    - cbn in Hci. inversion Hci; subst. constructor.
    - cbn in Hnl. discriminate.
    - cbn [qcontext_no_lets forallb] in Hnl.
      cbn [List.rev] in Hci.
      assert (Hnl_rev : qcontext_no_lets (List.rev Δ') = true).
      { unfold qcontext_no_lets. rewrite forallb_rev. exact Hnl. }
      destruct (qctx_inst_app_inv_no_lets Hnl_rev Hci) as [Hpre Hlast].
      rewrite List.length_rev in Hpre, Hlast.
      pose proof (qctx_inst_length Hci) as Hlen.
      rewrite qcontext_assumptions_app, qcontext_assumptions_rev,
              (qcontext_no_lets_assumptions _ Hnl) in Hlen. cbn in Hlen.
      assert (Hskip_len : #|skipn #|Δ'| args| = 1) by (rewrite length_skipn; lia).
      destruct (skipn #|Δ'| args) as [| a [| a2 rest]] eqn:Hskip; cbn in Hskip_len; try lia.
      cbn [qsubst_telescope mapi mapi_rec qsubst_decl qd_name qd_mult qd_sort qd_body qd_type] in Hlast.
      inversion Hlast as [| ? ? ? ? ? ? ? Ha _ |]; subst.
      assert (Hargs_eq : args = firstn #|Δ'| args ++ [a]).
      { rewrite <- Hskip. symmetry. apply firstn_skipn. }
      rewrite Hargs_eq, List.rev_app_distr. cbn [List.rev app].
      apply qsubslet_ass.
      + apply IH; [exact Hnl | intros d Hd; apply Hmode; right; exact Hd | exact Hpre].
      + eapply qtyping_mode_mono.
        * apply (Hmode (qvass na ρ ds ty)). left; reflexivity.
        * unfold qsubst0. exact Ha.
  Qed.

  Corollary qctx_inst_to_qsubslet_zero_no_lets {Σ Μ Γ args Δ} :
    qcontext_no_lets Δ = true ->
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ MZero args (List.rev Δ) ->
    qsubslet Σ Μ Γ MZero (List.rev args) Δ.
  Proof.
    intros Hnl Hci.
    apply (qctx_inst_to_qsubslet_no_lets Hnl); [| exact Hci].
    intros d _. rewrite qsubst_mode_zero. apply mult_le_zero_l.
  Qed.

End QBranchSubslet.


(* ========================================================================= *)
(** * Section 7: Propositional Mode Drop & Application-Matched Substitution  *)
(* ========================================================================= *)

Definition qlookup_ind_sort (Σ : global_env) (ind : inductive) : option sort :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl => Some idecl.(ind_sort)
      | None => None
      end
  | _ => None
  end.

Lemma qlookup_ind_sort_declared {Σ : global_env} {u : universes_decl} {ind mdecl idecl} :
  NoDup (List.map fst Σ.(declarations)) ->
  declared_inductive ((Σ, u) : global_env_ext) ind mdecl idecl ->
  qlookup_ind_sort Σ ind = Some idecl.(ind_sort).
Proof.
  intros Hnd [Hmind Hbody].
  unfold qlookup_ind_sort.
  rewrite (lookup_env_In_nodup Σ ind.(inductive_mind) (InductiveDecl mdecl) Hnd Hmind).
  rewrite Hbody. reflexivity.
Qed.

Lemma qlookup_ind_sort_declared_ext {Σ : global_env_ext} {ind mdecl idecl} :
  NoDup (List.map fst Σ.1.(declarations)) ->
  declared_inductive Σ ind mdecl idecl ->
  qlookup_ind_sort Σ.1 ind = Some idecl.(ind_sort).
Proof.
  destruct Σ as [Σg uΣ]. apply qlookup_ind_sort_declared.
Qed.
Definition qterm_is_prop (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext) (t : qterm) : bool :=
  match t with
  | qRel n =>
      match nth_error Γ n with
      | Some decl => Sort.is_propositional decl.(qd_sort)
      | None => false
      end
  | qSort _ => false
  | qUp _ _ _ => false
  | qProd _ _ _ _ _ _ => false
  | qLambda _ _ _ sB _ _ _ => Sort.is_propositional sB
  | qLetIn _ _ _ sT _ _ _ _ => Sort.is_propositional sT
  | qApp _ _ _ sB _ _ _ _ => Sort.is_propositional sB
  | qConst c u => Sort.is_propositional (subst_instance_sort u (qenv_const_sort Μ c))
  | qInd _ _ _ => false
  | qConstruct ind _ u _ =>
      match qlookup_ind_sort Σ.1 ind with
      | Some s => Sort.is_propositional (subst_instance_sort u s)
      | None => false
      end
  | qCase _ p _ _ => Sort.is_propositional p.(qpsort)
  | qProj _ _ _ _ s _ => Sort.is_propositional s
  | qFix mfix idx =>
      match nth_error mfix idx with
      | Some d => Sort.is_propositional d.(qdef_sort)
      | None => false
      end
  end.

Lemma eff_mode_prop_eq σ σ' s :
  Sort.is_propositional s = true ->
  eff_mode σ s = eff_mode σ' s.
Proof.
  intros H. unfold eff_mode. rewrite H. reflexivity.
Qed.

Lemma leq_sort_is_propositional {φ s s'} :
  leq_sort φ s s' ->
  Sort.is_propositional s = Sort.is_propositional s'.
Proof.
  destruct s, s'; cbn; try reflexivity; intros [].
Qed.

Lemma sort_of_product_is_propositional s1 s2 :
  Sort.is_propositional (Sort.sort_of_product s1 s2) = Sort.is_propositional s2.
Proof.
  destruct s1, s2; reflexivity.
Qed.

Lemma sort_super_is_propositional s :
  Sort.is_propositional (Sort.super s) = false.
Proof.
  destruct s; reflexivity.
Qed.

(** Every well-typed term at mode [MZero] whose syntactic head sort is
    propositional can be lifted to ANY mode [σ] — purely structurally,
    without [wf Σ] or normalization. *)
Theorem qtyping_is_prop_mode_lift `{cf : checker_flags} {gc : GuardChecker}
  {Σ : global_env_ext} {Μ Γ σ p P} :
  NoDup (List.map fst Σ.1.(declarations)) ->
  qterm_is_prop Σ Μ Γ p = true ->
  qtyping Σ Μ Γ MZero p P ->
  qtyping Σ Μ Γ σ p P.
Proof.
  intros Hnd Hprop Hty.
  remember MZero as σ0 eqn:Hσ0.
  revert σ Hprop Hσ0. revert Γ σ0 p P Hty.
  fix IH 5.
  intros Γ0 σ0 p0 P0 Hty σ1 Hprop Hσ0.
  destruct Hty as [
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
      Hdi Hpret Hc Hside Hbrs Hcty
  | Γ σ p c u mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args fm s
      Hdp Hinst Hfm Hml Hc Hlen Hpars Hsty Heqs
  | Γ σ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
  | Γ σ t A B s Ht HB Hconv
  | Γ σ A s s' HA Hs' Hleq
  | Γ σ t A s s' Ht HA Hs' Hleq
  | Γ σ t A s s' Ht HA Hs' Hleq
  ]; [
    (* qtype_Rel *)
    subst σ; cbn [qterm_is_prop] in Hprop; rewrite Hnth in Hprop;
    eapply qtype_Rel; [exact Hwf | exact Hnth | rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Hml]
  | (* qtype_Sort *)
    cbn in Hprop; discriminate
  | (* qtype_Prod *)
    cbn in Hprop; discriminate
  | (* qtype_Lambda *)
    subst σ; cbn [qterm_is_prop] in Hprop;
    eapply qtype_Lambda; try eassumption;
    rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Ht
  | (* qtype_LetIn *)
    subst σ; cbn [qterm_is_prop] in Hprop;
    eapply qtype_LetIn; try eassumption;
    [rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Hb
    | rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Ht]
  | (* qtype_App *)
    subst σ; cbn [qterm_is_prop] in Hprop;
    eapply qtype_App; try eassumption;
    [rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Ht
    | rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Hu]
  | (* qtype_Const *)
    subst σ; cbn [qterm_is_prop] in Hprop;
    eapply qtype_Const; try eassumption;
    rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Hml
  | (* qtype_Ind *)
    cbn in Hprop; discriminate
  | (* qtype_Construct *)
    subst σ; cbn [qterm_is_prop] in Hprop;
    pose proof (Hdi := Hdc.(qdc_ind).(qdi_pcuic)); cbn in Hdi;
    rewrite (qlookup_ind_sort_declared_ext Hnd Hdi) in Hprop;
    eapply qtype_Construct; try eassumption;
    unfold ind_sort_u in Hargs |- *;
    rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Hargs
  | (* qtype_Case *)
    subst σ; cbn [qterm_is_prop] in Hprop;
    pose proof Hside as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hsorteq]]]]]]]]]]];
    rewrite Hsorteq in Hprop;
    eapply qtype_Case; try eassumption;
    [rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Hc
    | rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Hbrs]
  | (* qtype_Proj *)
    subst σ; cbn [qterm_is_prop] in Hprop;
    eapply qtype_Proj; try eassumption;
    [rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Hml
    | rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Hc]
  | (* qtype_Fix *)
    subst σ; cbn [qterm_is_prop] in Hprop; rewrite Hnth in Hprop;
    eapply qtype_Fix; try eassumption;
    rewrite (eff_mode_prop_eq σ1 MZero _ Hprop); exact Hbodies
  | (* qtype_Conv *)
    eapply qtype_Conv; [exact (IH _ _ _ _ Ht σ1 Hprop Hσ0) | exact HB | exact Hconv]
  | (* qtype_Up *)
    cbn in Hprop; discriminate
  | (* qtype_Raise *)
    eapply qtype_Raise; [exact (IH _ _ _ _ Ht σ1 Hprop Hσ0) | exact HA | exact Hs' | exact Hleq]
  | (* qtype_Lower *)
    eapply qtype_Lower; [exact (IH _ _ _ _ Ht σ1 Hprop Hσ0) | exact HA | exact Hs' | exact Hleq]
  ].
Qed.

(** Uniqueness of propositionality of sorts of a PCUIC type in [Σ]. *)
Definition SortPropUnique {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Prop :=
  forall Γ A s1 s2,
    typing Σ Γ A (tSort s1) ->
    typing Σ Γ A (tSort s2) ->
    Sort.is_propositional s1 = Sort.is_propositional s2.

Lemma wf_declarations_NoDup `{cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {Σ : global_env} :
  wf Σ -> NoDup (List.map fst Σ.(declarations)).
Proof.
  intros [_ Hdecls].
  induction Hdecls as [| decls kn d Hrest IH Hdata]; cbn; [constructor |].
  constructor; [| exact IH].
  destruct Hdata. apply fresh_global_iff_not_In; assumption.
Qed.

Section QPropModeLift.
  Context `{cf : checker_flags} {gc : GuardChecker}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
          {positivity_criterion : PositivityCriterion}
          {positivity_stable : PositivityStable}.

  Lemma qtyping_prop_has_prop_head {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ p P sP} :
    wf_qenv Σ Μ ->
    SortPropUnique Σ ->
    qtyping Σ Μ Γ MZero p P ->
    typing Σ (forget_ctx Γ) (forget P) (tSort sP) ->
    Sort.is_propositional sP = true ->
    qterm_is_prop Σ Μ Γ p = true.
  Proof.
    intros HwfM Hspu Hty Hp HsP.
    pose proof (Hnd := wf_declarations_NoDup wfΣ).
    remember MZero as σ0 eqn:Hσ0.
    revert sP Hp HsP Hσ0. revert Γ σ0 p P Hty.
    fix IH 5.
    intros Γ0 σ0 p0 P0 Hty sP Hp HsP Hσ0.
    destruct Hty as [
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
        Hdi Hpret Hc Hside Hbrs Hcty
    | Γ σ p c u mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args fm s
        Hdp Hinst Hfm Hml Hc Hlen Hpars Hsty Heqs
    | Γ σ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
    | Γ σ t A B s Ht HB Hconv
    | Γ σ A s s' HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    ]; [
      (* qtype_Rel *)
      cbn [qterm_is_prop]; rewrite Hnth;
      assert (Hnth_f : nth_error (forget_ctx Γ) n = Some (forget_decl decl))
        by (unfold forget_ctx; rewrite nth_error_map, Hnth; reflexivity);
      pose proof (All_local_env_nth_error_weaken wfΣ Hwf Hnth_f) as [_ [s0 [Hs0 [[Heq_s _]]]]];
      cbn in Hs0, Heq_s; subst s0;
      rewrite forget_qlift0 in Hp;
      rewrite (Hspu _ _ _ _ Hs0 Hp); exact HsP
    | (* qtype_Sort *)
      assert (Hs1 : typing Σ (forget_ctx Γ) (tSort (Sort.super s)) (tSort (Sort.super (Sort.super s))))
        by (apply type_Sort; [exact Hwf | apply wf_sort_super'; exact Hs]);
      cbn [forget] in Hp;
      pose proof (Hspu _ _ _ _ Hs1 Hp) as Heq;
      rewrite sort_super_is_propositional, HsP in Heq; discriminate
    | (* qtype_Prod *)
      assert (Hs1 : typing Σ (forget_ctx Γ) (tSort (Sort.sort_of_product s1 s2))
                      (tSort (Sort.super (Sort.sort_of_product s1 s2))))
        by (apply type_Sort; [exact (typing_wf_local (forget_typing HA)) |
            apply wf_sort_product; [exact (typing_wf_sort wfΣ (forget_typing HA)) | exact (typing_wf_sort wfΣ (forget_typing HB))]]);
      cbn [forget] in Hp;
      pose proof (Hspu _ _ _ _ Hs1 Hp) as Heq;
      rewrite sort_super_is_propositional, HsP in Heq; discriminate
    | (* qtype_Lambda *)
      cbn [qterm_is_prop];
      pose proof (forget_typing (qtype_Prod Σ Μ Γ MZero na ρ A B s1 s2 HA Hrel HB)) as Hprod;
      cbn [forget] in Hprod;
      pose proof (Hspu _ _ _ _ Hprod Hp) as Heq;
      rewrite sort_of_product_is_propositional, HsP in Heq; exact Heq
    | (* qtype_LetIn *)
      cbn [qterm_is_prop];
      assert (Hsub : qtyping Σ Μ Γ MZero (qsubst1 b 0 A) (qSort sA))
        by (change (qSort sA) with (qsubst1 b 0 (qSort sA));
            apply (qsubst1_let_typing (σ := MZero) (na := na) (ρ := ρ) (sA := s) (A := B) (b := b));
            [rewrite qsubst_mode_zero; eapply qtyping_mode_mono; [apply mult_le_zero_l | exact Hb] | exact HA]);
      pose proof (forget_typing Hsub) as Hsub_f; cbn [forget] in Hsub_f;
      rewrite (Hspu _ _ _ _ Hsub_f Hp); exact HsP
    | (* qtype_App *)
      cbn [qterm_is_prop];
      assert (Hsub : qtyping Σ Μ Γ MZero (qsubst1 u 0 B) (qSort sB))
        by (change (qSort sB) with (qsubst1 u 0 (qSort sB));
            apply (qsubst1_typing_zero (na := na) (ρ := ρ) (sA := sA) (A := A) (u := u));
            [eapply qtyping_mode_mono; [apply mult_le_zero_l | exact Hu] | exact HB]);
      pose proof (forget_typing Hsub) as Hsub_f; cbn [forget] in Hsub_f;
      rewrite (Hspu _ _ _ _ Hsub_f Hp); exact HsP
    | (* qtype_Const *)
      cbn [qterm_is_prop];
      destruct (HwfM cst decl Hdecl) as [qT' [[[Hqt' _] Hty_qT] _]];
      rewrite Hqt in Hqt'; injection Hqt' as ->;
      pose proof (forget_typing (Hty_qT u Γ Hwf Hinst)) as Hty_f;
      cbn [forget] in Hty_f;
      rewrite (Hspu _ _ _ _ Hty_f Hp); exact HsP
    | (* qtype_Ind *)
      destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) Hwf Hdi.(qdi_pcuic) Hinst) as [_ Hws];
      assert (Hs1 : typing Σ (forget_ctx Γ) (tSort (subst_instance_sort u idecl.(ind_sort)))
                      (tSort (Sort.super (subst_instance_sort u idecl.(ind_sort)))))
        by (apply type_Sort; [exact Hwf | exact Hws]);
      cbn [forget] in Hp;
      pose proof (Hspu _ _ _ _ Hs1 Hp) as Heq;
      rewrite sort_super_is_propositional, HsP in Heq; discriminate
    | (* qtype_Construct *)
      cbn [qterm_is_prop];
      pose proof (Hdc_p := qdeclared_constructor_pcuic Hdc);
      pose proof (Hdi_p := proj1 Hdc_p); cbn in Hdi_p;
      rewrite (qlookup_ind_sort_declared_ext Hnd Hdi_p);
      assert (Hci_f : ctx_inst (typing Σ) (forget_ctx Γ) (List.map forget args)
                        (List.rev (cstr_telescope ind mdecl cdecl u)))
        by (rewrite <- (forget_qcstr_telescope ind mdecl cdecl qmdecl qcdecl u
                          Hdc.(qdc_ind).(qdi_params_forget) Hdc.(qdc_args_forget));
            rewrite <- forget_ctx_rev;
            eapply qctx_inst_forget; [exact Hargs | intros m x T Hx; exact (forget_typing Hx)]);
      pose proof (conv_boundary_cstr_type_sorting (wfΣ := wfΣ) Hwf Hdc_p Hinst Hci_f) as Hcs;
      rewrite <- (forget_qcstr_node_type ind mdecl cdecl qmdecl qcdecl u args
                    Hdc.(qdc_ind).(qdi_params_forget) Hdc.(qdc_args_forget) Hdc.(qdc_indices_forget)) in Hcs;
      change (subst_instance_sort u (ind_sort idecl)) with (ind_sort idecl)@[u];
      rewrite (Hspu _ _ _ _ Hcs Hp); exact HsP
    | (* qtype_Case *)
      cbn [qterm_is_prop];
      pose proof Hside as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hsorteq]]]]]]]]]]];
      rewrite Hsorteq;
      pose proof (forget_typing Hcty) as Hcty_f; cbn [forget] in Hcty_f;
      rewrite (Hspu _ _ _ _ Hcty_f Hp); exact HsP
    | (* qtype_Proj *)
      cbn [qterm_is_prop];
      pose proof (forget_typing Hsty) as Hsty_f; cbn [forget] in Hsty_f;
      rewrite (Hspu _ _ _ _ Hsty_f Hp); exact HsP
    | (* qtype_Fix *)
      cbn [qterm_is_prop]; rewrite Hnth;
      destruct (nth_error_all Hnth Htypes) as [Hdty _];
      pose proof (forget_typing Hdty) as Hdty_f; cbn [forget] in Hdty_f;
      rewrite (Hspu _ _ _ _ Hdty_f Hp); exact HsP
    | (* qtype_Conv *)
      pose proof (conv_typing (Σ := Σ) wfΣ _ _ _ _ (forget_qconv Hconv)) as [HfA HfB];
      cbn [forget] in HfA, HfB;
      pose proof (Hspu _ _ _ _ HfB Hp) as Heq;
      rewrite HsP in Heq;
      exact (IH _ _ _ _ Ht s HfA Heq Hσ0)
    | (* qtype_Up *)
      assert (Hs1 : typing Σ (forget_ctx Γ) (tSort s') (tSort (Sort.super s')))
        by (apply type_Sort; [exact (typing_wf_local (forget_typing HA)) | exact Hs']);
      cbn [forget] in Hp;
      pose proof (Hspu _ _ _ _ Hs1 Hp) as Heq;
      rewrite sort_super_is_propositional, HsP in Heq; discriminate
    | (* qtype_Raise *)
      assert (Hup : typing Σ (forget_ctx Γ) (tUp s s' (forget A)) (tSort s'))
        by (apply type_Up; [exact (forget_typing HA) | exact Hs' | exact Hleq]);
      cbn [forget] in Hp;
      pose proof (Hspu _ _ _ _ Hup Hp) as Heq;
      rewrite HsP in Heq;
      rewrite <- (leq_sort_is_propositional Hleq) in Heq;
      exact (IH _ _ _ _ Ht s (forget_typing HA) Heq Hσ0)
    | (* qtype_Lower *)
      pose proof (forget_typing HA) as HAf; cbn [forget] in HAf;
      pose proof (Hspu _ _ _ _ HAf Hp) as Heq;
      rewrite HsP in Heq;
      rewrite (leq_sort_is_propositional Hleq) in Heq;
      assert (Hup : typing Σ (forget_ctx Γ) (forget (qUp s s' A)) (tSort s'))
        by (cbn [forget]; apply type_Up; [exact HAf | exact Hs' | exact Hleq]);
      exact (IH _ _ _ _ Ht s' Hup Heq Hσ0)
    ].
  Qed.

  Theorem qtyping_prop_mode_lift {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ σ p P sP} :
    wf_qenv Σ Μ ->
    SortPropUnique Σ ->
    qtyping Σ Μ Γ MZero p P ->
    typing Σ (forget_ctx Γ) (forget P) (tSort sP) ->
    Sort.is_propositional sP = true ->
    qtyping Σ Μ Γ σ p P.
  Proof.
    intros HwfM Hspu Hty Hp HsP.
    eapply qtyping_is_prop_mode_lift; [exact (wf_declarations_NoDup wfΣ) | | exact Hty].
    exact (qtyping_prop_has_prop_head HwfM Hspu Hty Hp HsP).
  Qed.

  (** Unconditional [NoDup]-only application-matched substitution when the
      argument is either non-propositional or syntactically prop-headed. *)
  Theorem qsubst1_typing_app_is_prop {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ na ρ sA A u t B} :
    (Sort.is_propositional sA = false \/ qterm_is_prop Σ Μ Γ u = true) ->
    qtyping Σ Μ (qvass na ρ sA A :: Γ) σ t B ->
    qtyping Σ Μ Γ (eff_mode (mult_mul σ ρ) sA) u A ->
    qtyping Σ Μ Γ σ (qsubst1 u 0 t) (qsubst1 u 0 B).
  Proof.
    intros Hdisj Ht Hu.
    apply (qsubst1_typing (na := na) (ρ := ρ) (sA := sA) (A := A)); [| exact Ht].
    destruct (Sort.is_propositional sA) eqn:HsA.
    - assert (Hprop : qterm_is_prop Σ Μ Γ u = true)
        by (destruct Hdisj as [Habs | Hprop]; [congruence | exact Hprop]).
      unfold qsubst_mode, eff_mode in *. rewrite HsA in Hu |- *.
      eapply qtyping_is_prop_mode_lift; [exact (wf_declarations_NoDup wfΣ) | exact Hprop | exact Hu].
    - unfold qsubst_mode, eff_mode in *. rewrite HsA in Hu |- *. exact Hu.
  Qed.

  Theorem qsubst1_let_typing_app_is_prop {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ na ρ sA b A t B} :
    (Sort.is_propositional sA = false \/ qterm_is_prop Σ Μ Γ b = true) ->
    qtyping Σ Μ (qvdef na ρ sA b A :: Γ) σ t B ->
    qtyping Σ Μ Γ (eff_mode (mult_mul σ ρ) sA) b A ->
    qtyping Σ Μ Γ σ (qsubst1 b 0 t) (qsubst1 b 0 B).
  Proof.
    intros Hdisj Ht Hb.
    apply (qsubst1_let_typing (na := na) (ρ := ρ) (sA := sA) (A := A)); [| exact Ht].
    destruct (Sort.is_propositional sA) eqn:HsA.
    - assert (Hprop : qterm_is_prop Σ Μ Γ b = true)
        by (destruct Hdisj as [Habs | Hprop]; [congruence | exact Hprop]).
      unfold qsubst_mode, eff_mode in *. rewrite HsA in Hb |- *.
      eapply qtyping_is_prop_mode_lift; [exact (wf_declarations_NoDup wfΣ) | exact Hprop | exact Hb].
    - unfold qsubst_mode, eff_mode in *. rewrite HsA in Hb |- *. exact Hb.
  Qed.

  (** Full application-matched substitution for ALL sorts [sA] (both
      propositional and non-propositional), directly matching the exact
      premises of [qtype_App] and [qtype_LetIn]. *)
  Theorem qsubst1_typing_app {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ na ρ sA A u t B} :
    wf_qenv Σ Μ ->
    SortPropUnique Σ ->
    qtyping Σ Μ Γ MZero A (qSort sA) ->
    qtyping Σ Μ (qvass na ρ sA A :: Γ) σ t B ->
    qtyping Σ Μ Γ (eff_mode (mult_mul σ ρ) sA) u A ->
    qtyping Σ Μ Γ σ (qsubst1 u 0 t) (qsubst1 u 0 B).
  Proof.
    intros HwfM Hspu HA Ht Hu.
    apply (qsubst1_typing (na := na) (ρ := ρ) (sA := sA) (A := A)); [| exact Ht].
    destruct (Sort.is_propositional sA) eqn:HsA.
    - unfold qsubst_mode, eff_mode in *. rewrite HsA in Hu |- *.
      eapply qtyping_prop_mode_lift; [exact HwfM | exact Hspu | exact Hu | exact (forget_typing HA) | exact HsA].
    - unfold qsubst_mode, eff_mode in *. rewrite HsA in Hu |- *. exact Hu.
  Qed.

  Theorem qsubst1_let_typing_app {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ na ρ sA b A t B} :
    wf_qenv Σ Μ ->
    SortPropUnique Σ ->
    qtyping Σ Μ Γ MZero A (qSort sA) ->
    qtyping Σ Μ (qvdef na ρ sA b A :: Γ) σ t B ->
    qtyping Σ Μ Γ (eff_mode (mult_mul σ ρ) sA) b A ->
    qtyping Σ Μ Γ σ (qsubst1 b 0 t) (qsubst1 b 0 B).
  Proof.
    intros HwfM Hspu HA Ht Hb.
    apply (qsubst1_let_typing (na := na) (ρ := ρ) (sA := sA) (A := A)); [| exact Ht].
    destruct (Sort.is_propositional sA) eqn:HsA.
    - unfold qsubst_mode, eff_mode in *. rewrite HsA in Hb |- *.
      eapply qtyping_prop_mode_lift; [exact HwfM | exact Hspu | exact Hb | exact (forget_typing HA) | exact HsA].
    - unfold qsubst_mode, eff_mode in *. rewrite HsA in Hb |- *. exact Hb.
  Qed.

End QPropModeLift.

(* ========================================================================= *)
(** * Section 8: Dependent Record Projection Instantiation                   *)
(* ========================================================================= *)

Fixpoint qrecord_projections (ind : inductive) (npars : nat) (u : Instance.t)
  (pars : list qterm) (mults : list mult) (sorts : list sort) (c : qterm) (k : nat) : list qterm :=
  match k with
  | 0 => []
  | S k' =>
      let fm := match nth_error mults k' with Some m => m | None => MMany end in
      let s := match nth_error sorts k' with Some s => s | None => Sort.type0 end in
      qProj (mkProjection ind npars k') u pars fm s c ::
      qrecord_projections ind npars u pars mults sorts c k'
  end.

Lemma qrecord_projections_length ind npars u pars mults sorts c k :
  #|qrecord_projections ind npars u pars mults sorts c k| = k.
Proof.
  induction k; cbn; congruence.
Qed.

Lemma qsubst_instance_qlift u n k t :
  qsubst_instance u (qlift n k t) = qlift n k (qsubst_instance u t).
Proof.
  revert k.
  induction t using qterm_rect_all; intros k0;
    try (cbn; reflexivity);
    try (cbn; f_equal; auto; fail).
  - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn [qlift qsubst_instance]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite !map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * apply IHt.
    + apply IHt0.
    + rewrite !map_map. induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      destruct br; unfold qlift_branch; cbn. f_equal. apply Hbd.
  - cbn. f_equal; [| apply IHt].
    rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite !map_map, length_map.
    generalize (#|mfix| + k0) as kk. intro kk.
    induction X as [| d ds [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    destruct d; unfold qlift_def; cbn. f_equal; [apply Ht | apply Hb].
Qed.

Lemma qsubst_instance_qsubst u s k t :
  qsubst_instance u (qsubst s k t) = qsubst (List.map (qsubst_instance u) s) k (qsubst_instance u t).
Proof.
  revert k.
  induction t using qterm_rect_all; intros k0;
    try (cbn; reflexivity);
    try (cbn; f_equal; auto; fail).
  - cbn [qsubst qsubst_instance].
    destruct (Nat.leb_spec k0 n); [| reflexivity].
    rewrite nth_error_map. destruct (nth_error s (n - k0)) as [b|]; cbn.
    + unfold qlift0. apply qsubst_instance_qlift.
    + rewrite length_map. reflexivity.
  - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn [qsubst qsubst_instance]. f_equal.
    + destruct p; unfold qmap_predicate_k; cbn in *.
      f_equal.
      * rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
      * rewrite !map_map. induction X0; cbn; [reflexivity | f_equal; auto].
      * apply IHt.
    + apply IHt0.
    + rewrite !map_map. induction X2 as [| br bs [_ Hbd] X' IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX].
      destruct br; unfold qlift_branch; cbn. f_equal. apply Hbd.
  - cbn. f_equal; [| apply IHt].
    rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - cbn. f_equal. rewrite !map_map, length_map.
    generalize (#|mfix| + k0) as kk. intro kk.
    induction X as [| d ds [Ht Hb] X' IHX]; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    destruct d; unfold qlift_def; cbn. f_equal; [apply Ht | apply Hb].
Qed.

Lemma qsubst_instance_qreln u l p Γ :
  List.map (qsubst_instance u) (qreln l p Γ) =
  qreln (List.map (qsubst_instance u) l) p Γ.
Proof.
  revert l p. induction Γ as [| [na ρ ds [b|] ty] Γ' IH]; intros l p; cbn; [reflexivity | apply IH |].
  change (qRel p :: List.map (qsubst_instance u) l) with (List.map (qsubst_instance u) (qRel p :: l)).
  apply IH.
Qed.

Lemma qsubst_instance_qto_extended_list_k u Γ k :
  List.map (qsubst_instance u) (qto_extended_list_k Γ k) = qto_extended_list_k Γ k.
Proof.
  unfold qto_extended_list_k. rewrite qsubst_instance_qreln. reflexivity.
Qed.

Lemma qreln_qlift n l l' p Γ :
  l = List.map (qlift n 0) l' ->
  qreln l (n + p) Γ = List.map (qlift n 0) (qreln l' p Γ).
Proof.
  revert l l' p.
  induction Γ as [| [na ρ ds [b|] ty] Γ' IH]; intros l l' p Hl; cbn; [exact Hl | |].
  - replace (n + p + 1) with (n + (p + 1)) by lia. apply IH. exact Hl.
  - replace (n + p + 1) with (n + (p + 1)) by lia. apply IH.
    cbn. f_equal. exact Hl.
Qed.

Lemma qto_extended_list_k_lift n k Γ :
  qto_extended_list_k Γ (n + k) = List.map (qlift n 0) (qto_extended_list_k Γ k).
Proof.
  unfold qto_extended_list_k. apply qreln_qlift. reflexivity.
Qed.

Lemma qsmash_context_no_lets Γ1 Γ2 :
  qcontext_no_lets Γ1 = true ->
  qcontext_no_lets (qsmash_context Γ1 Γ2) = true.
Proof.
  revert Γ1.
  induction Γ2 as [| [na ρ ds [b|] ty] Γ2' IH]; intros Γ1 H1; cbn; [exact H1 | |].
  - apply IH. rewrite qcontext_no_lets_qsubst_ctx. exact H1.
  - apply IH. rewrite qcontext_no_lets_app. cbn. rewrite H1. reflexivity.
Qed.

Lemma qsmash_context_length Γ1 Γ2 :
  #|qsmash_context Γ1 Γ2| = (#|Γ1| + qcontext_assumptions Γ2)%nat.
Proof.
  revert Γ1.
  induction Γ2 as [| [na ρ ds [b|] ty] Γ2' IH]; intros Γ1; cbn; [lia | |].
  - rewrite IH, qsubst_ctx_length. reflexivity.
  - rewrite IH, length_app. cbn. lia.
Qed.

Lemma qprojection_parameter_substitution P pars c :
  qcontext_no_lets P = true ->
  #|P| = #|pars| ->
  List.map (qsubst0 (c :: List.rev pars)) (qto_extended_list_k P 1) = pars.
Proof.
  intros Hnl Hlen.
  change 1 with (1 + 0).
  rewrite (qto_extended_list_k_lift 1 0 P), map_map.
  assert (Hext : List.map (fun x => qsubst0 (c :: List.rev pars) (qlift 1 0 x)) (qto_extended_list_k P 0) =
                 List.map (qsubst0 (List.rev pars)) (qto_extended_list P)).
  { apply map_ext. intro t. unfold qsubst0.
    exact (qsubst_app_qlift [c] (List.rev pars) 0 t). }
  rewrite Hext.
  apply qsubst0_qto_extended_list_no_lets; [exact Hnl | symmetry; exact Hlen].
Qed.

Lemma qinstantiate_projection_list ind npars u v pars P mults sorts c k :
  subst_instance_instance u v = u ->
  qcontext_no_lets P = true ->
  #|P| = #|pars| ->
  k <= #|mults| ->
  k <= #|sorts| ->
  List.map (fun t => qsubst0 (c :: List.rev pars) (qsubst_instance u t))
    (qprojs ind npars v (qto_extended_list_k P 1) mults sorts k) =
  qrecord_projections ind npars u pars mults (List.map (subst_instance_sort u) sorts) c k.
Proof.
  intros Huv Hnl Hlen Hkm Hks.
  induction k as [| k' IH]; [reflexivity |].
  cbn [qprojs qrecord_projections List.map].
  destruct (nth_error mults k') as [fm|] eqn:Hfm; [| apply nth_error_None in Hfm; lia].
  destruct (nth_error sorts k') as [s|] eqn:Hs; [| apply nth_error_None in Hs; lia].
  rewrite nth_error_map, Hs. cbn [option_map].
  f_equal; [| apply IH; lia].
  cbn [qsubst_instance qsubst0 qsubst].
  rewrite Huv, qsubst_instance_qto_extended_list_k.
  change (List.map (qsubst (c :: List.rev pars) 0)) with (List.map (qsubst0 (c :: List.rev pars))).
  rewrite (qprojection_parameter_substitution P pars c Hnl Hlen).
  f_equal. apply qlift0_0.
Qed.

Lemma qinstantiate_projection_type {ind mdecl idecl qmdecl qidecl k qp qdecl u pars c} :
  qon_proj mdecl idecl qmdecl qidecl ind k qp qdecl ->
  subst_instance_instance u (abstract_ind_instance mdecl) = u ->
  #|pars| = qcontext_assumptions qmdecl.(qind_params) ->
  k <= #|qidecl.(qind_projs)| ->
  k <= #|idecl.(ind_projs)| ->
  qsubst0 (c :: List.rev pars) (qsubst_instance u qp.(qproj_type)) =
  qsubst0 (qrecord_projections ind mdecl.(ind_npars) u pars
             (List.map qproj_mult qidecl.(qind_projs))
             (List.map (fun pd => subst_instance_sort u pd.(proj_sort)) idecl.(ind_projs)) c k
           ++ List.rev pars)
    (qsubst_instance u qdecl.(qd_type)).
Proof.
  intros Hqp Hu Hnp Hkq Hki.
  rewrite Hqp.(qon_proj_type).
  rewrite qsubst_instance_qsubst, qsubst_instance_qlift.
  change (qsubst (List.map (qsubst_instance u) _) 0)
    with (qsubst0 (List.map (qsubst_instance u)
           (qprojs ind mdecl.(ind_npars) (abstract_ind_instance mdecl)
              (qto_extended_list_k (qsmash_context [] qmdecl.(qind_params)) 1)
              (List.map qproj_mult qidecl.(qind_projs))
              (List.map proj_sort idecl.(ind_projs)) k))).
  unfold qsubst0 at 1.
  rewrite qdistr_subst, length_map, qprojs_length, map_map.
  unfold qsubst0.
  change (List.map (fun x => qsubst (c :: List.rev pars) 0 (qsubst_instance u x)))
    with (List.map (fun x => qsubst0 (c :: List.rev pars) (qsubst_instance u x))).
  rewrite (qinstantiate_projection_list ind mdecl.(ind_npars) u (abstract_ind_instance mdecl)
             pars (qsmash_context [] qmdecl.(qind_params))
             (List.map qproj_mult qidecl.(qind_projs))
             (List.map proj_sort idecl.(ind_projs)) c k
             Hu (qsmash_context_no_lets [] _ eq_refl)
             ltac:(rewrite qsmash_context_length; cbn; lia)
             ltac:(rewrite length_map; exact Hkq)
             ltac:(rewrite length_map; exact Hki)).
  rewrite map_map.
  rewrite Nat.add_0_r.
  pose proof (qsubst_app_qlift [c] (List.rev pars) k (qsubst_instance u qdecl.(qd_type))) as Hins.
  cbn [app length] in Hins. rewrite Hins.
  rewrite (qsubst_app_simpl (qsubst_instance u qdecl.(qd_type))
             (qrecord_projections ind mdecl.(ind_npars) u pars
                (List.map qproj_mult qidecl.(qind_projs))
                (List.map (fun x => subst_instance_sort u (proj_sort x)) idecl.(ind_projs)) c k)
             (List.rev pars) 0).
  rewrite Nat.add_0_l, qrecord_projections_length. reflexivity.
Qed.
