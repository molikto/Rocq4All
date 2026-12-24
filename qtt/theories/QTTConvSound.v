(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Deep Multiplicity Soundness & Disjointness of [qconv]

    Proves deep multiplicity preservation and disjointness for the full 28-rule
    inductive typed QTT conversion relation [qconv0 qtyping] in [QTTTyping.v]
    (including [qconv_Case]), closing the gap where shallow head-only checks
    missed nested types such as [List ((@0 x : Nat) -> Nat)] vs
    [List ((x : Nat) -> Nat)] and proving anti-laundering across [qCase].

    Proof architecture (zero [Admitted], zero extra axioms):
    1. Multiplicity-preserving, SProp-erasing untyped language [mterm] with
       parallel renaming [mren] and parallel substitution [msubst_fn].
    2. Orthogonal parallel computation [mpar_comp] (β, βS, δ, ι, π, fix) proved
       confluent via Takahashi's complete development [mdev], combined with
       η/ηS reduction [eta1] via the Hindley-Rosen lemma -> [mred_confluent].
    3. Erasure [merase] from [qterm] to [mterm] preserving [qProd] multiplicities
       and [qInd] argument telescopes at arbitrary nesting depth, proved sound
       for all 28 constructors of [qconv0] (including [qconv_Case], [qconv_PI],
       and [qconv_Eta_fun]).
    4. Main theorems:
       - [qconv_prod_mult_eq], [pi_mult_nonconvertible],
         [ind_arg_pi_mult_nonconvertible], [no_case_mult_laundering]
         (general for any [checker_flags] under [SortRelevanceUnique Σ]).
       - [qconv_prod_mult_eq_prop], [pi_mult_nonconvertible_prop],
         [ind_arg_pi_mult_nonconvertible_prop], [no_case_mult_laundering_prop]
         (unconditional under [prop_checker_flags], discharging [SortRelevanceUnique Σ]
         directly from [wf Σ]).
       - [qconv_prod_mult_eq_sprop], [pi_mult_nonconvertible_sprop],
         [ind_arg_pi_mult_nonconvertible_sprop], [no_case_mult_laundering_sprop]
         (under [sprop_checker_flags] via [PCUICNormalComplete.sort_is_prop_unique]). *)

From Stdlib Require Import List Bool Lia Relations.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICClosed PCUICOnFreeVars PCUICEquality PCUICCumulativitySpec PCUICTyping
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICConversionBoundary
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICWeakeningTyp PCUICWeakeningEnvTyp
  PCUICIrrelevantFields PCUICContextSubst PCUICSubslet PCUICCtxInst PCUICBranchInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComplete.
From MetaRocq.QTT Require Export QTTMult QTTSyntax QTTTyping.

Set Default Goal Selector "!".

(** ** Part 1: Multiplicity-Preserving Untyped Language ([mterm]) *)

Local Unset Elimination Schemes.
Inductive mterm : Type :=
| mBox
| mRel (n : nat)
| mSort (fam : Sort.family)
| mProd (ρ : mult) (dom_sprop cod_sprop : bool) (A B : mterm)
| mLam (ρ : mult) (t : mterm)
| mLamS (ρ : mult) (t : mterm)
| mApp (ρ : mult) (f u : mterm)
| mAppS (ρ : mult) (f : mterm)
| mConst (c : kername)
| mInd (ind : inductive) (args : list mterm)
| mConstruct (ind : inductive) (k : nat) (args : list mterm)
| mCase (ind : inductive) (npar : nat) (c : mterm) (brs : list (nat * mterm))
| mProj (p : projection) (c : mterm)
| mFix (bodies : list mterm) (idx : nat).
Local Set Elimination Schemes.

Section MTermInd.
  Variable P : mterm -> Prop.
  Hypothesis HBox : P mBox.
  Hypothesis HRel : forall n, P (mRel n).
  Hypothesis HSort : forall b, P (mSort b).
  Hypothesis HProd : forall ρ d c A B, P A -> P B -> P (mProd ρ d c A B).
  Hypothesis HLam : forall ρ t, P t -> P (mLam ρ t).
  Hypothesis HLamS : forall ρ t, P t -> P (mLamS ρ t).
  Hypothesis HApp : forall ρ f u, P f -> P u -> P (mApp ρ f u).
  Hypothesis HAppS : forall ρ f, P f -> P (mAppS ρ f).
  Hypothesis HConst : forall c, P (mConst c).
  Hypothesis HInd : forall ind args, Forall P args -> P (mInd ind args).
  Hypothesis HConstruct : forall ind ctor args, Forall P args -> P (mConstruct ind ctor args).
  Hypothesis HCase : forall ind npar c brs,
    P c -> Forall (fun br => P (snd br)) brs -> P (mCase ind npar c brs).
  Hypothesis HProj : forall p c, P c -> P (mProj p c).
  Hypothesis HFix : forall bodies idx, Forall P bodies -> P (mFix bodies idx).

  Fixpoint mterm_ind_all (e : mterm) : P e :=
    match e with
    | mBox => HBox
    | mRel n => HRel n
    | mSort b => HSort b
    | mProd ρ d c A B => HProd ρ d c A B (mterm_ind_all A) (mterm_ind_all B)
    | mLam ρ t => HLam ρ t (mterm_ind_all t)
    | mLamS ρ t => HLamS ρ t (mterm_ind_all t)
    | mApp ρ f u => HApp ρ f u (mterm_ind_all f) (mterm_ind_all u)
    | mAppS ρ f => HAppS ρ f (mterm_ind_all f)
    | mConst c => HConst c
    | mInd ind args =>
        HInd ind args
          ((fix go l : Forall P l := match l with [] => Forall_nil _ | x :: xs => Forall_cons x (mterm_ind_all x) (go xs) end) args)
    | mConstruct ind k args =>
        HConstruct ind k args
          ((fix go l : Forall P l := match l with [] => Forall_nil _ | x :: xs => Forall_cons x (mterm_ind_all x) (go xs) end) args)
    | mCase ind npar c brs =>
        HCase ind npar c brs (mterm_ind_all c)
          ((fix go l : Forall (fun br => P (snd br)) l :=
              match l with [] => Forall_nil _ | br :: bs => Forall_cons br (mterm_ind_all (snd br)) (go bs) end) brs)
    | mProj p c => HProj p c (mterm_ind_all c)
    | mFix bodies idx =>
        HFix bodies idx
          ((fix go l : Forall P l := match l with [] => Forall_nil _ | b :: bs => Forall_cons b (mterm_ind_all b) (go bs) end) bodies)
    end.
End MTermInd.

(** ** Parallel Renaming and Parallel Substitution on [mterm] *)

Definition upren (ξ : nat -> nat) : nat -> nat :=
  fun n => match n with 0 => 0 | S n' => S (ξ n') end.

Definition upren_k (k : nat) (ξ : nat -> nat) : nat -> nat :=
  fun n => if Nat.ltb n k then n else k + ξ (n - k).

Lemma upren_k_0 ξ n : upren_k 0 ξ n = ξ n.
Proof. unfold upren_k. cbn. now rewrite Nat.sub_0_r. Qed.

Lemma upren_k_S k ξ n : upren_k (S k) ξ n = upren (upren_k k ξ) n.
Proof.
  unfold upren, upren_k. destruct n as [| n']; [reflexivity |].
  destruct (Nat.ltb (S n') (S k)) eqn:H1, (Nat.ltb n' k) eqn:H2;
    try reflexivity;
    try (apply Nat.ltb_lt in H1; apply Nat.ltb_ge in H2; lia);
    try (apply Nat.ltb_ge in H1; apply Nat.ltb_lt in H2; lia).
Qed.

Lemma upren_k_ext k ξ1 ξ2 :
  (forall n, ξ1 n = ξ2 n) ->
  forall n, upren_k k ξ1 n = upren_k k ξ2 n.
Proof.
  intros H n. unfold upren_k. destruct (Nat.ltb n k); [reflexivity | now rewrite H].
Qed.

Lemma upren_k_id k n : upren_k k (fun x => x) n = n.
Proof.
  unfold upren_k. destruct (Nat.ltb n k) eqn:H; [reflexivity |].
  apply Nat.ltb_ge in H. lia.
Qed.

Lemma upren_k_comp k ξ1 ξ2 n :
  upren_k k (fun x => ξ2 (ξ1 x)) n = upren_k k ξ2 (upren_k k ξ1 n).
Proof.
  unfold upren_k. destruct (Nat.ltb n k) eqn:H.
  - rewrite H. reflexivity.
  - assert (Hk : Nat.ltb (k + ξ1 (n - k)) k = false).
    { apply Nat.ltb_ge. lia. }
    rewrite Hk. f_equal. f_equal. lia.
Qed.

Fixpoint mren (ξ : nat -> nat) (e : mterm) : mterm :=
  match e with
  | mBox => mBox
  | mRel n => mRel (ξ n)
  | mSort b => mSort b
  | mProd ρ d c A B => mProd ρ d c (mren ξ A) (mren (upren ξ) B)
  | mLam ρ t => mLam ρ (mren (upren ξ) t)
  | mLamS ρ t => mLamS ρ (mren ξ t)
  | mApp ρ f u => mApp ρ (mren ξ f) (mren ξ u)
  | mAppS ρ f => mAppS ρ (mren ξ f)
  | mConst c => mConst c
  | mInd ind args => mInd ind (List.map (mren ξ) args)
  | mConstruct ind k args => mConstruct ind k (List.map (mren ξ) args)
  | mCase ind npar c brs =>
      mCase ind npar (mren ξ c) (List.map (fun br => (fst br, mren (upren_k (fst br) ξ) (snd br))) brs)
  | mProj p c => mProj p (mren ξ c)
  | mFix bodies idx =>
      mFix (List.map (mren (upren_k #|bodies| ξ)) bodies) idx
  end.

Lemma mren_ext ξ1 ξ2 e :
  (forall n, ξ1 n = ξ2 n) ->
  mren ξ1 e = mren ξ2 e.
Proof.
  revert ξ1 ξ2.
  induction e using mterm_ind_all; intros ξ1 ξ2 Hext; cbn; try reflexivity;
    try (f_equal; auto using upren_k_ext; fail).
  - f_equal; [auto |]. apply IHe2. intros [| n]; cbn; [reflexivity | now rewrite Hext].
  - f_equal. apply IHe. intros [| n]; cbn; [reflexivity | now rewrite Hext].
  - f_equal. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal; [auto |].
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall]. f_equal. apply H. apply upren_k_ext, Hext.
  - f_equal. generalize #|bodies| as k. intros k.
    induction H; cbn; [reflexivity | f_equal; [apply H, upren_k_ext, Hext | exact IHForall]].
Qed.

Lemma mren_id e : mren (fun x => x) e = e.
Proof.
  induction e using mterm_ind_all; cbn; try reflexivity;
    try (f_equal; auto; fail).
  - f_equal; [exact IHe1 |].
    erewrite mren_ext; [exact IHe2 | intros [| n]; reflexivity].
  - f_equal.
    erewrite mren_ext; [exact IHe | intros [| n]; reflexivity].
  - f_equal. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal; [exact IHe |].
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall]. destruct x as [k b]; cbn in *.
    f_equal. erewrite mren_ext; [exact H | apply upren_k_id].
  - f_equal. generalize #|bodies| as k. intros k.
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall].
    erewrite mren_ext; [exact H | apply upren_k_id].
Qed.

Lemma mren_comp ξ1 ξ2 e :
  mren ξ2 (mren ξ1 e) = mren (fun x => ξ2 (ξ1 x)) e.
Proof.
  revert ξ1 ξ2.
  induction e using mterm_ind_all; intros ξ1 ξ2; cbn; try reflexivity;
    try (f_equal; auto; fail).
  - f_equal; [auto |].
    rewrite IHe2. apply mren_ext. intros [| n]; reflexivity.
  - f_equal. rewrite IHe. apply mren_ext. intros [| n]; reflexivity.
  - f_equal. rewrite map_map. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal. rewrite map_map. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal; [auto |]. rewrite map_map.
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall]. f_equal.
    rewrite H. apply mren_ext. intros n. symmetry. apply upren_k_comp.
  - f_equal. rewrite map_map, length_map.
    generalize #|bodies| as k. intros k.
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall].
    rewrite H. apply mren_ext. intros n. symmetry. apply upren_k_comp.
Qed.

(** Parallel substitution on [mterm]. *)

Definition mids : nat -> mterm := fun n => mRel n.

Definition up_sub (σ : nat -> mterm) : nat -> mterm :=
  fun n => match n with 0 => mRel 0 | S n' => mren S (σ n') end.

Definition up_sub_k (k : nat) (σ : nat -> mterm) : nat -> mterm :=
  fun n => if Nat.ltb n k then mRel n else mren (fun x => k + x) (σ (n - k)).

Lemma up_sub_k_0 σ n : up_sub_k 0 σ n = σ n.
Proof.
  unfold up_sub_k. cbn. rewrite Nat.sub_0_r. apply mren_id.
Qed.

Lemma up_sub_k_S k σ n : up_sub_k (S k) σ n = up_sub (up_sub_k k σ) n.
Proof.
  unfold up_sub, up_sub_k. destruct n as [| n']; [reflexivity |].
  destruct (Nat.ltb (S n') (S k)) eqn:H1, (Nat.ltb n' k) eqn:H2;
    try reflexivity;
    try (apply Nat.ltb_lt in H1; apply Nat.ltb_ge in H2; lia);
    try (apply Nat.ltb_ge in H1; apply Nat.ltb_lt in H2; lia).
  cbn. rewrite mren_comp. apply mren_ext. intros x. lia.
Qed.

Lemma up_sub_k_ext k σ1 σ2 :
  (forall n, σ1 n = σ2 n) ->
  forall n, up_sub_k k σ1 n = up_sub_k k σ2 n.
Proof.
  intros H n. unfold up_sub_k. destruct (Nat.ltb n k); [reflexivity | now rewrite H].
Qed.

Lemma up_sub_k_ids k n : up_sub_k k mids n = mids n.
Proof.
  unfold up_sub_k, mids. destruct (Nat.ltb n k) eqn:H; [reflexivity |].
  cbn. f_equal. apply Nat.ltb_ge in H. lia.
Qed.

Fixpoint msubst_fn (σ : nat -> mterm) (e : mterm) : mterm :=
  match e with
  | mBox => mBox
  | mRel n => σ n
  | mSort b => mSort b
  | mProd ρ d c A B => mProd ρ d c (msubst_fn σ A) (msubst_fn (up_sub σ) B)
  | mLam ρ t => mLam ρ (msubst_fn (up_sub σ) t)
  | mLamS ρ t => mLamS ρ (msubst_fn σ t)
  | mApp ρ f u => mApp ρ (msubst_fn σ f) (msubst_fn σ u)
  | mAppS ρ f => mAppS ρ (msubst_fn σ f)
  | mConst c => mConst c
  | mInd ind args => mInd ind (List.map (msubst_fn σ) args)
  | mConstruct ind k args => mConstruct ind k (List.map (msubst_fn σ) args)
  | mCase ind npar c brs =>
      mCase ind npar (msubst_fn σ c)
        (List.map (fun br => (fst br, msubst_fn (up_sub_k (fst br) σ) (snd br))) brs)
  | mProj p c => mProj p (msubst_fn σ c)
  | mFix bodies idx =>
      mFix (List.map (msubst_fn (up_sub_k #|bodies| σ)) bodies) idx
  end.

Lemma msubst_ext σ1 σ2 e :
  (forall n, σ1 n = σ2 n) ->
  msubst_fn σ1 e = msubst_fn σ2 e.
Proof.
  revert σ1 σ2.
  induction e using mterm_ind_all; intros σ1 σ2 Hext; cbn; try reflexivity;
    try (f_equal; auto; fail).
  - f_equal; [auto |]. apply IHe2. intros [| n]; cbn; [reflexivity | now rewrite Hext].
  - f_equal. apply IHe. intros [| n]; cbn; [reflexivity | now rewrite Hext].
  - f_equal. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal; [auto |].
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall]. f_equal. apply H, up_sub_k_ext, Hext.
  - f_equal. generalize #|bodies| as k. intros k.
    induction H; cbn; [reflexivity | f_equal; [apply H, up_sub_k_ext, Hext | exact IHForall]].
Qed.

Lemma msubst_ids e : msubst_fn mids e = e.
Proof.
  induction e using mterm_ind_all; cbn; try reflexivity;
    try (f_equal; auto; fail).
  - f_equal; [exact IHe1 |].
    erewrite msubst_ext; [exact IHe2 | intros [| n]; reflexivity].
  - f_equal.
    erewrite msubst_ext; [exact IHe | intros [| n]; reflexivity].
  - f_equal. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal; [exact IHe |].
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall]. destruct x as [k b]; cbn in *.
    f_equal. erewrite msubst_ext; [exact H | apply up_sub_k_ids].
  - f_equal. generalize #|bodies| as k. intros k.
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall].
    erewrite msubst_ext; [exact H | apply up_sub_k_ids].
Qed.

Lemma mren_as_msubst ξ e :
  mren ξ e = msubst_fn (fun n => mRel (ξ n)) e.
Proof.
  revert ξ.
  induction e using mterm_ind_all; intros ξ; cbn; try reflexivity;
    try (f_equal; auto; fail).
  - f_equal; [auto |]. rewrite IHe2. apply msubst_ext. intros [| n]; reflexivity.
  - f_equal. rewrite IHe. apply msubst_ext. intros [| n]; reflexivity.
  - f_equal. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal; [auto |].
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall]. f_equal.
    rewrite H. apply msubst_ext. intros n.
    unfold upren_k, up_sub_k. destruct (Nat.ltb n (fst x)); reflexivity.
  - f_equal. generalize #|bodies| as k. intros k.
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall].
    rewrite H. apply msubst_ext. intros n.
    unfold upren_k, up_sub_k. destruct (Nat.ltb n k); reflexivity.
Qed.

Lemma msubst_mren ξ σ e :
  msubst_fn σ (mren ξ e) = msubst_fn (fun n => σ (ξ n)) e.
Proof.
  revert ξ σ.
  induction e using mterm_ind_all; intros ξ σ; cbn; try reflexivity;
    try (f_equal; auto; fail).
  - f_equal; [auto |]. rewrite IHe2. apply msubst_ext. intros [| n]; reflexivity.
  - f_equal. rewrite IHe. apply msubst_ext. intros [| n]; reflexivity.
  - f_equal. rewrite map_map. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal. rewrite map_map. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal; [auto |]. rewrite map_map.
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall]. f_equal.
    rewrite H. apply msubst_ext. intros n.
    unfold upren_k, up_sub_k.
    destruct (Nat.ltb n (fst x)) eqn:Hlt.
    + rewrite Hlt. reflexivity.
    + assert (Hge : Nat.ltb (fst x + ξ (n - fst x)) (fst x) = false).
      { apply Nat.ltb_ge. lia. }
      rewrite Hge. f_equal. f_equal. lia.
  - f_equal. rewrite map_map, length_map. generalize #|bodies| as k. intros k.
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall].
    rewrite H. apply msubst_ext. intros n.
    unfold upren_k, up_sub_k.
    destruct (Nat.ltb n k) eqn:Hlt.
    + rewrite Hlt. reflexivity.
    + assert (Hge : Nat.ltb (k + ξ (n - k)) k = false).
      { apply Nat.ltb_ge. lia. }
      rewrite Hge. f_equal. f_equal. lia.
Qed.

Lemma mren_msubst σ ξ e :
  mren ξ (msubst_fn σ e) = msubst_fn (fun n => mren ξ (σ n)) e.
Proof.
  revert σ ξ.
  induction e using mterm_ind_all; intros σ ξ; cbn; try reflexivity;
    try (f_equal; auto; fail).
  - f_equal; [auto |]. rewrite IHe2. apply msubst_ext.
    intros [| n]; [reflexivity |]. cbn. rewrite !mren_comp. reflexivity.
  - f_equal. rewrite IHe. apply msubst_ext.
    intros [| n]; [reflexivity |]. cbn. rewrite !mren_comp. reflexivity.
  - f_equal. rewrite map_map. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal. rewrite map_map. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal; [auto |]. rewrite map_map.
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall]. f_equal.
    rewrite H. apply msubst_ext. intros n.
    unfold up_sub_k, upren_k. destruct (Nat.ltb n (fst x)) eqn:Hlt.
    + cbn. rewrite Hlt. reflexivity.
    + rewrite !mren_comp. apply mren_ext. intros y.
      assert (Hge : Nat.ltb (fst x + y) (fst x) = false) by (apply Nat.ltb_ge; lia).
      rewrite Hge. f_equal. f_equal. lia.
  - f_equal. rewrite map_map, length_map. generalize #|bodies| as k. intros k.
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall].
    rewrite H. apply msubst_ext. intros n.
    unfold up_sub_k, upren_k. destruct (Nat.ltb n k) eqn:Hlt.
    + cbn. rewrite Hlt. reflexivity.
    + rewrite !mren_comp. apply mren_ext. intros y.
      assert (Hge : Nat.ltb (k + y) k = false) by (apply Nat.ltb_ge; lia).
      rewrite Hge. f_equal. f_equal. lia.
Qed.

Lemma msubst_comp σ1 σ2 e :
  msubst_fn σ2 (msubst_fn σ1 e) = msubst_fn (fun n => msubst_fn σ2 (σ1 n)) e.
Proof.
  revert σ1 σ2.
  induction e using mterm_ind_all; intros σ1 σ2; cbn; try reflexivity;
    try (f_equal; auto; fail).
  - f_equal; [auto |]. rewrite IHe2. apply msubst_ext.
    intros [| n]; [reflexivity |]. cbn.
    rewrite msubst_mren, mren_msubst. reflexivity.
  - f_equal. rewrite IHe. apply msubst_ext.
    intros [| n]; [reflexivity |]. cbn.
    rewrite msubst_mren, mren_msubst. reflexivity.
  - f_equal. rewrite map_map. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal. rewrite map_map. induction H; cbn; [reflexivity | f_equal; auto].
  - f_equal; [auto |]. rewrite map_map.
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall]. f_equal.
    rewrite H. apply msubst_ext. intros n.
    unfold up_sub_k. destruct (Nat.ltb n (fst x)) eqn:Hlt.
    + cbn. rewrite Hlt. reflexivity.
    + rewrite msubst_mren, mren_msubst. apply msubst_ext. intros y.
      assert (Hge : Nat.ltb (fst x + y) (fst x) = false) by (apply Nat.ltb_ge; lia).
      rewrite Hge. f_equal. f_equal. lia.
  - f_equal. rewrite map_map, length_map. generalize #|bodies| as k. intros k.
    induction H; cbn; [reflexivity |].
    f_equal; [| exact IHForall].
    rewrite H. apply msubst_ext. intros n.
    unfold up_sub_k. destruct (Nat.ltb n k) eqn:Hlt.
    + cbn. rewrite Hlt. reflexivity.
    + rewrite msubst_mren, mren_msubst. apply msubst_ext. intros y.
      assert (Hge : Nat.ltb (k + y) k = false) by (apply Nat.ltb_ge; lia).
      rewrite Hge. f_equal. f_equal. lia.
Qed.

(** Convenience substitution combinators. *)

Definition mscons (v : mterm) (σ : nat -> mterm) : nat -> mterm :=
  fun n => match n with 0 => v | S n' => σ n' end.

Definition mscons_list (l : list mterm) (σ : nat -> mterm) : nat -> mterm :=
  fun n => match nth_error l n with Some v => v | None => σ (n - #|l|) end.

Definition msubst1 (u : mterm) (t : mterm) : mterm :=
  msubst_fn (mscons u mids) t.

Definition msubst0 (l : list mterm) (t : mterm) : mterm :=
  msubst_fn (mscons_list l mids) t.

Definition mfix_subst (bodies : list mterm) : list mterm :=
  let fix aux n :=
    match n with
    | 0 => []
    | S n => mFix bodies n :: aux n
    end
  in aux #|bodies|.

Lemma mfix_subst_length bodies : #|mfix_subst bodies| = #|bodies|.
Proof.
  unfold mfix_subst. generalize #|bodies| as n. induction n; cbn; [reflexivity | f_equal; exact IHn].
Qed.

Lemma mren_mfix_subst ξ bodies :
  List.map (mren ξ) (mfix_subst bodies) =
  mfix_subst (List.map (mren (upren_k #|bodies| ξ)) bodies).
Proof.
  unfold mfix_subst. rewrite length_map.
  generalize #|bodies| at 1 3 as n. induction n; cbn; [reflexivity | f_equal; exact IHn].
Qed.

Lemma msubst_mfix_subst σ bodies :
  List.map (msubst_fn σ) (mfix_subst bodies) =
  mfix_subst (List.map (msubst_fn (up_sub_k #|bodies| σ)) bodies).
Proof.
  unfold mfix_subst. rewrite length_map.
  generalize #|bodies| at 1 3 as n. induction n; cbn; [reflexivity | f_equal; exact IHn].
Qed.

Lemma msubst1_mren_S u t : msubst1 u (mren S t) = t.
Proof.
  unfold msubst1. rewrite msubst_mren.
  erewrite msubst_ext; [apply msubst_ids | intros n; reflexivity].
Qed.

Lemma msubst1_rel0_up t : msubst1 (mRel 0) (mren (upren S) t) = t.
Proof.
  unfold msubst1. rewrite msubst_mren.
  erewrite msubst_ext; [apply msubst_ids | intros [| n]; reflexivity].
Qed.

Lemma mren_msubst1 ξ u t :
  mren ξ (msubst1 u t) = msubst1 (mren ξ u) (mren (upren ξ) t).
Proof.
  unfold msubst1. rewrite mren_msubst, msubst_mren.
  apply msubst_ext. intros [| n]; reflexivity.
Qed.

Lemma msubst_msubst1 σ u t :
  msubst_fn σ (msubst1 u t) = msubst1 (msubst_fn σ u) (msubst_fn (up_sub σ) t).
Proof.
  unfold msubst1. rewrite !msubst_comp.
  apply msubst_ext. intros [| n]; [reflexivity |].
  cbn. symmetry. apply msubst1_mren_S.
Qed.

Lemma mren_msubst0 ξ l t :
  mren ξ (msubst0 l t) = msubst0 (List.map (mren ξ) l) (mren (upren_k #|l| ξ) t).
Proof.
  unfold msubst0. rewrite mren_msubst, msubst_mren.
  apply msubst_ext. intros n.
  unfold mscons_list, upren_k, mids.
  rewrite nth_error_map, length_map.
  destruct (Nat.ltb n #|l|) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt.
    destruct (nth_error l n) as [v|] eqn:Hn; [reflexivity |].
    apply nth_error_None in Hn. lia.
  - apply Nat.ltb_ge in Hlt.
    destruct (nth_error l n) as [v|] eqn:Hn.
    + exfalso. assert (n < #|l|) by (apply nth_error_Some; congruence). lia.
    + cbn.
      destruct (nth_error l (#|l| + ξ (n - #|l|))) eqn:Hn2.
      * exfalso. assert (#|l| + ξ (n - #|l|) < #|l|) by (apply nth_error_Some; congruence). lia.
      * cbn. f_equal. lia.
Qed.

Lemma msubst_msubst0 σ l t :
  msubst_fn σ (msubst0 l t) = msubst0 (List.map (msubst_fn σ) l) (msubst_fn (up_sub_k #|l| σ) t).
Proof.
  unfold msubst0. rewrite !msubst_comp.
  apply msubst_ext. intros n.
  unfold mscons_list, up_sub_k, mids.
  destruct (Nat.ltb n #|l|) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt. cbn. rewrite nth_error_map.
    destruct (nth_error l n) as [v|] eqn:Hn; [reflexivity |].
    apply nth_error_None in Hn. lia.
  - apply Nat.ltb_ge in Hlt.
    destruct (nth_error l n) as [v|] eqn:Hn.
    + exfalso. assert (n < #|l|) by (apply nth_error_Some; congruence). lia.
    + cbn. rewrite msubst_mren.
      symmetry.
      erewrite msubst_ext; [apply msubst_ids |].
      intros y. unfold mscons_list, mids. rewrite nth_error_map, length_map.
      destruct (nth_error l (#|l| + y)) eqn:Hy;
        [exfalso; assert (#|l| + y < #|l|) by (apply nth_error_Some; congruence); lia | cbn; f_equal; lia].
Qed.

(** Closedness & free-variable occurrence predicate on [mterm]. *)

Fixpoint mclosedn (k : nat) (e : mterm) : bool :=
  match e with
  | mBox => true
  | mRel n => Nat.ltb n k
  | mSort _ => true
  | mProd _ _ _ A B => mclosedn k A && mclosedn (S k) B
  | mLam _ t => mclosedn (S k) t
  | mLamS _ t => mclosedn k t
  | mApp _ f u => mclosedn k f && mclosedn k u
  | mAppS _ f => mclosedn k f
  | mConst _ => true
  | mInd _ args => forallb (mclosedn k) args
  | mConstruct _ _ args => forallb (mclosedn k) args
  | mCase _ _ c brs => mclosedn k c && forallb (fun br => mclosedn (fst br + k) (snd br)) brs
  | mProj _ c => mclosedn k c
  | mFix bodies _ => forallb (mclosedn (#|bodies| + k)) bodies
  end.

Definition mclosed (e : mterm) : bool := mclosedn 0 e.

Lemma mclosedn_ren_agree k ξ1 ξ2 e :
  mclosedn k e = true ->
  (forall n, n < k -> ξ1 n = ξ2 n) ->
  mren ξ1 e = mren ξ2 e.
Proof.
  revert k ξ1 ξ2.
  induction e using mterm_ind_all; intros k ξ1 ξ2 Hcl Hext; cbn in *; try reflexivity.
  - f_equal. apply Hext. now apply Nat.ltb_lt.
  - apply andb_true_iff in Hcl as [H1 H2]. f_equal.
    + eapply IHe1; eauto.
    + eapply IHe2; [exact H2 |]. intros [| n] Hlt; [reflexivity | cbn; f_equal; apply Hext; lia].
  - f_equal. eapply IHe; [exact Hcl |].
    intros [| n] Hlt; [reflexivity | cbn; f_equal; apply Hext; lia].
  - f_equal. eapply IHe; eauto.
  - apply andb_true_iff in Hcl as [H1 H2]. f_equal; [eapply IHe1 | eapply IHe2]; eauto.
  - f_equal. eapply IHe; eauto.
  - f_equal. induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. f_equal; [eapply H | apply IHForall]; eauto.
  - f_equal. induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. f_equal; [eapply H | apply IHForall]; eauto.
  - apply andb_true_iff in Hcl as [Hc Hbrs]. f_equal; [eapply IHe; eauto |].
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hbrs as [Hx Hxs]. f_equal; [| exact (IHForall Hxs)].
    f_equal. eapply H; [exact Hx |].
    intros n Hlt. unfold upren_k. destruct (Nat.ltb n (fst x)) eqn:Hn; [reflexivity |].
    apply Nat.ltb_ge in Hn. f_equal. apply Hext. lia.
  - f_equal. eapply IHe; eauto.
  - f_equal. revert Hcl. generalize #|bodies| as m. intros m Hcl.
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. f_equal; [| exact (IHForall Hxs)].
    eapply H; [exact Hx |].
    intros n Hlt. unfold upren_k. destruct (Nat.ltb n m) eqn:Hn; [reflexivity |].
    apply Nat.ltb_ge in Hn. f_equal. apply Hext. lia.
Qed.

Lemma mclosed_ren ξ e : mclosed e = true -> mren ξ e = e.
Proof.
  intros Hcl.
  erewrite (mclosedn_ren_agree 0); [apply mren_id | exact Hcl | intros n Hlt; lia].
Qed.

Lemma mclosedn_subst_agree k σ1 σ2 e :
  mclosedn k e = true ->
  (forall n, n < k -> σ1 n = σ2 n) ->
  msubst_fn σ1 e = msubst_fn σ2 e.
Proof.
  revert k σ1 σ2.
  induction e using mterm_ind_all; intros k σ1 σ2 Hcl Hext; cbn in *; try reflexivity.
  - apply Hext. now apply Nat.ltb_lt.
  - apply andb_true_iff in Hcl as [H1 H2]. f_equal.
    + eapply IHe1; eauto.
    + eapply IHe2; [exact H2 |]. intros [| n] Hlt; [reflexivity | cbn; f_equal; apply Hext; lia].
  - f_equal. eapply IHe; [exact Hcl |].
    intros [| n] Hlt; [reflexivity | cbn; f_equal; apply Hext; lia].
  - f_equal. eapply IHe; eauto.
  - apply andb_true_iff in Hcl as [H1 H2]. f_equal; [eapply IHe1 | eapply IHe2]; eauto.
  - f_equal. eapply IHe; eauto.
  - f_equal. induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. f_equal; [eapply H | apply IHForall]; eauto.
  - f_equal. induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. f_equal; [eapply H | apply IHForall]; eauto.
  - apply andb_true_iff in Hcl as [Hc Hbrs]. f_equal; [eapply IHe; eauto |].
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hbrs as [Hx Hxs]. f_equal; [| exact (IHForall Hxs)].
    f_equal. eapply H; [exact Hx |].
    intros n Hlt. unfold up_sub_k. destruct (Nat.ltb n (fst x)) eqn:Hn; [reflexivity |].
    apply Nat.ltb_ge in Hn. f_equal. apply Hext. lia.
  - f_equal. eapply IHe; eauto.
  - f_equal. revert Hcl. generalize #|bodies| as m. intros m Hcl.
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. f_equal; [| exact (IHForall Hxs)].
    eapply H; [exact Hx |].
    intros n Hlt. unfold up_sub_k. destruct (Nat.ltb n m) eqn:Hn; [reflexivity |].
    apply Nat.ltb_ge in Hn. f_equal. apply Hext. lia.
Qed.

Lemma mclosed_subst σ e : mclosed e = true -> msubst_fn σ e = e.
Proof.
  intros Hcl.
  erewrite (mclosedn_subst_agree 0); [apply msubst_ids | exact Hcl | intros n Hlt; lia].
Qed.

(** Free variable avoidance (needed for η-commutation with [mpar_comp]). *)

Fixpoint mno_fv (k : nat) (e : mterm) : bool :=
  match e with
  | mBox => true
  | mRel n => negb (Nat.eqb n k)
  | mSort _ => true
  | mProd _ _ _ A B => mno_fv k A && mno_fv (S k) B
  | mLam _ t => mno_fv (S k) t
  | mLamS _ t => mno_fv k t
  | mApp _ f u => mno_fv k f && mno_fv k u
  | mAppS _ f => mno_fv k f
  | mConst _ => true
  | mInd _ args => forallb (mno_fv k) args
  | mConstruct _ _ args => forallb (mno_fv k) args
  | mCase _ _ c brs => mno_fv k c && forallb (fun br => mno_fv (fst br + k) (snd br)) brs
  | mProj _ c => mno_fv k c
  | mFix bodies _ => forallb (mno_fv (#|bodies| + k)) bodies
  end.

Lemma mclosedn_no_fv k m e :
  mclosedn m e = true -> m <= k -> mno_fv k e = true.
Proof.
  revert k m.
  induction e using mterm_ind_all; intros k m Hcl Hle; cbn in *; try reflexivity.
  - apply Nat.ltb_lt in Hcl. apply negb_true_iff, Nat.eqb_neq. lia.
  - apply andb_true_iff in Hcl as [H1 H2]. apply andb_true_iff; split; [eapply IHe1 | eapply IHe2]; eauto; lia.
  - eapply IHe; eauto; lia.
  - eapply IHe; eauto.
  - apply andb_true_iff in Hcl as [H1 H2]. apply andb_true_iff; split; [eapply IHe1 | eapply IHe2]; eauto.
  - eapply IHe; eauto.
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. apply andb_true_iff; split; [eapply H | apply IHForall]; eauto.
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. apply andb_true_iff; split; [eapply H | apply IHForall]; eauto.
  - apply andb_true_iff in Hcl as [Hc Hbrs]. apply andb_true_iff; split; [eapply IHe; eauto |].
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hbrs as [Hx Hxs]. apply andb_true_iff; split; [eapply H; [exact Hx | lia] | exact (IHForall Hxs)].
  - eapply IHe; eauto.
  - revert Hcl. generalize #|bodies| as b. intros b Hcl.
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. apply andb_true_iff; split; [eapply H; [exact Hx | lia] | exact (IHForall Hxs)].
Qed.

Definition shift_down (k : nat) (n : nat) : nat :=
  if Nat.ltb n k then n else n - 1.

Definition shift_up (k : nat) (n : nat) : nat :=
  if Nat.ltb n k then n else S n.

Lemma shift_up_0 n : shift_up 0 n = S n.
Proof. reflexivity. Qed.

Lemma shift_up_S k n : shift_up (S k) n = upren (shift_up k) n.
Proof.
  unfold shift_up, upren. destruct n as [| n']; [reflexivity |].
  destruct (Nat.ltb (S n') (S k)) eqn:H1, (Nat.ltb n' k) eqn:H2;
    try reflexivity;
    try (apply Nat.ltb_lt in H1; apply Nat.ltb_ge in H2; lia);
    try (apply Nat.ltb_ge in H1; apply Nat.ltb_lt in H2; lia).
Qed.

Lemma mno_fv_ren_id k ξ e :
  mno_fv k e = true ->
  (forall n, n <> k -> ξ n = n) ->
  mren ξ e = e.
Proof.
  revert k ξ.
  induction e using mterm_ind_all; intros k ξ Hno Hξ; cbn in *; try reflexivity.
  - f_equal. apply Hξ. now apply negb_true_iff, Nat.eqb_neq in Hno.
  - apply andb_true_iff in Hno as [H1 H2]. f_equal; [eapply IHe1; eauto |].
    eapply IHe2; [exact H2 |]. intros [| n] Hne; unfold upren; [reflexivity | f_equal; apply Hξ; lia].
  - f_equal. eapply IHe; [exact Hno |].
    intros [| n] Hne; unfold upren; [reflexivity | f_equal; apply Hξ; lia].
  - f_equal. eapply IHe; eauto.
  - apply andb_true_iff in Hno as [H1 H2]. f_equal; [eapply IHe1 | eapply IHe2]; eauto.
  - f_equal. eapply IHe; eauto.
  - f_equal. induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. f_equal; [eapply H | apply IHForall]; eauto.
  - f_equal. induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. f_equal; [eapply H | apply IHForall]; eauto.
  - apply andb_true_iff in Hno as [Hc Hbrs]. f_equal; [eapply IHe; eauto |].
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hbrs as [Hx Hxs]. f_equal; [| exact (IHForall Hxs)].
    destruct x as [m b]; cbn in *. f_equal.
    eapply H; [exact Hx |]. intros n Hne. unfold upren_k.
    destruct (Nat.ltb n m) eqn:Hlt; [reflexivity |].
    apply Nat.ltb_ge in Hlt. rewrite Hξ; lia.
  - f_equal. eapply IHe; eauto.
  - f_equal. revert Hno. generalize #|bodies| as m. intros m Hno.
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. f_equal; [| exact (IHForall Hxs)].
    eapply H; [exact Hx |]. intros n Hne. unfold upren_k.
    destruct (Nat.ltb n m) eqn:Hlt; [reflexivity |].
    apply Nat.ltb_ge in Hlt. rewrite Hξ; lia.
Qed.

Lemma mren_shift_up_down k e :
  mno_fv k e = true ->
  mren (shift_up k) (mren (shift_down k) e) = e.
Proof.
  intros Hno. rewrite mren_comp.
  eapply mno_fv_ren_id; [exact Hno |].
  intros n Hne. unfold shift_up, shift_down.
  destruct (Nat.ltb n k) eqn:H1.
  - rewrite H1. reflexivity.
  - apply Nat.ltb_ge in H1.
    destruct (Nat.ltb (n - 1) k) eqn:H2; [apply Nat.ltb_lt in H2; lia | lia].
Qed.

Lemma mren_shift_down_up k e :
  mren (shift_down k) (mren (shift_up k) e) = e.
Proof.
  rewrite mren_comp.
  erewrite mren_ext; [apply mren_id |].
  intros n. unfold shift_down, shift_up.
  destruct (Nat.ltb n k) eqn:H1.
  - rewrite H1. reflexivity.
  - apply Nat.ltb_ge in H1.
    destruct (Nat.ltb (S n) k) eqn:H2; [apply Nat.ltb_lt in H2; lia | lia].
Qed.

Lemma mno_fv_ren_gen k1 k2 ξ e :
  (forall n, n <> k1 -> ξ n <> k2) ->
  mno_fv k1 e = true ->
  mno_fv k2 (mren ξ e) = true.
Proof.
  revert k1 k2 ξ.
  induction e using mterm_ind_all; intros k1 k2 ξ Hξ Hno; cbn in *; try reflexivity.
  - apply negb_true_iff, Nat.eqb_neq in Hno.
    apply negb_true_iff, Nat.eqb_neq. apply Hξ, Hno.
  - apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff; split.
    + eapply IHe1; eauto.
    + eapply IHe2; [| exact H2]. intros [| n] Hne; unfold upren; [lia |].
      assert (Hne' : n <> k1) by lia. pose proof (Hξ n Hne'). lia.
  - eapply IHe; [| exact Hno]. intros [| n] Hne; unfold upren; [lia |].
    assert (Hne' : n <> k1) by lia. pose proof (Hξ n Hne'). lia.
  - eapply IHe; eauto.
  - apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff; split; [eapply IHe1 | eapply IHe2]; eauto.
  - eapply IHe; eauto.
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. apply andb_true_iff; split; [eapply H | apply IHForall]; eauto.
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. apply andb_true_iff; split; [eapply H | apply IHForall]; eauto.
  - apply andb_true_iff in Hno as [Hc Hbrs]. apply andb_true_iff; split; [eapply IHe; eauto |].
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hbrs as [Hx Hxs]. apply andb_true_iff; split; [| exact (IHForall Hxs)].
    eapply H; [| exact Hx]. intros n Hne. unfold upren_k.
    destruct (Nat.ltb n (fst x)) eqn:Hlt; [apply Nat.ltb_lt in Hlt; lia |].
    apply Nat.ltb_ge in Hlt.
    assert (Hne' : n - fst x <> k1) by lia.
    pose proof (Hξ _ Hne'). lia.
  - eapply IHe; eauto.
  - rewrite length_map. revert Hno. generalize #|bodies| as m. intros m Hno.
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. apply andb_true_iff; split; [| exact (IHForall Hxs)].
    eapply H; [| exact Hx]. intros n Hne. unfold upren_k.
    destruct (Nat.ltb n m) eqn:Hlt; [apply Nat.ltb_lt in Hlt; lia |].
    apply Nat.ltb_ge in Hlt.
    assert (Hne' : n - m <> k1) by lia.
    pose proof (Hξ _ Hne'). lia.
Qed.

Lemma mno_fv_subst_gen k1 k2 σ e :
  (forall n, n <> k1 -> mno_fv k2 (σ n) = true) ->
  mno_fv k1 e = true ->
  mno_fv k2 (msubst_fn σ e) = true.
Proof.
  revert k1 k2 σ.
  induction e using mterm_ind_all; intros k1 k2 σ Hσ Hno; cbn in *; try reflexivity.
  - apply negb_true_iff, Nat.eqb_neq in Hno. apply Hσ, Hno.
  - apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff; split.
    + eapply IHe1; eauto.
    + eapply IHe2; [| exact H2]. intros [| n] Hne; cbn; [reflexivity |].
      eapply (mno_fv_ren_gen k2); [intros y Hy; lia | apply Hσ; lia].
  - eapply IHe; [| exact Hno]. intros [| n] Hne; cbn; [reflexivity |].
    eapply (mno_fv_ren_gen k2); [intros y Hy; lia | apply Hσ; lia].
  - eapply IHe; eauto.
  - apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff; split; [eapply IHe1 | eapply IHe2]; eauto.
  - eapply IHe; eauto.
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. apply andb_true_iff; split; [eapply H | apply IHForall]; eauto.
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. apply andb_true_iff; split; [eapply H | apply IHForall]; eauto.
  - apply andb_true_iff in Hno as [Hc Hbrs]. apply andb_true_iff; split; [eapply IHe; eauto |].
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hbrs as [Hx Hxs]. apply andb_true_iff; split; [| exact (IHForall Hxs)].
    eapply H; [| exact Hx]. intros n Hne. unfold up_sub_k.
    destruct (Nat.ltb n (fst x)) eqn:Hlt.
    + apply Nat.ltb_lt in Hlt. cbn. apply negb_true_iff, Nat.eqb_neq. lia.
    + apply Nat.ltb_ge in Hlt.
      eapply (mno_fv_ren_gen k2); [intros y Hy; lia | apply Hσ; lia].
  - eapply IHe; eauto.
  - rewrite length_map. revert Hno. generalize #|bodies| as m. intros m Hno.
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. apply andb_true_iff; split; [| exact (IHForall Hxs)].
    eapply H; [| exact Hx]. intros n Hne. unfold up_sub_k.
    destruct (Nat.ltb n m) eqn:Hlt.
    + apply Nat.ltb_lt in Hlt. cbn. apply negb_true_iff, Nat.eqb_neq. lia.
    + apply Nat.ltb_ge in Hlt.
      eapply (mno_fv_ren_gen k2); [intros y Hy; lia | apply Hσ; lia].
Qed.

Lemma mno_fv_msubst1 k u t :
  mno_fv k u = true ->
  mno_fv (S k) t = true ->
  mno_fv k (msubst1 u t) = true.
Proof.
  intros Hu Ht. unfold msubst1.
  eapply mno_fv_subst_gen; [| exact Ht].
  intros [| n] Hne; cbn; [exact Hu |].
  apply negb_true_iff, Nat.eqb_neq. lia.
Qed.

Lemma mno_fv_msubst0 k l t :
  Forall (fun u => mno_fv k u = true) l ->
  mno_fv (#|l| + k) t = true ->
  mno_fv k (msubst0 l t) = true.
Proof.
  intros Hl Ht. unfold msubst0.
  eapply mno_fv_subst_gen; [| exact Ht].
  intros n Hne. unfold mscons_list, mids.
  destruct (nth_error l n) as [v|] eqn:Hn.
  - apply nth_error_In in Hn. rewrite Forall_forall in Hl. exact (Hl v Hn).
  - apply nth_error_None in Hn. cbn. apply negb_true_iff, Nat.eqb_neq. lia.
Qed.

(** ** Part 2: Confluent Parallel Reduction ([mpar_comp] + [eta1]) via Hindley-Rosen *)

Definition delta_env := kername -> option mterm.

Definition delta_closed (δ : delta_env) : Prop :=
  forall c b, δ c = Some b -> mclosed b = true.

(** Parallel computation reduction: β, βS, δ, ι, π, fix (orthogonal, zero critical pairs). *)

Local Unset Elimination Schemes.
Inductive mpar_comp (δ : delta_env) : mterm -> mterm -> Prop :=
| mpc_box : mpar_comp δ mBox mBox
| mpc_rel n : mpar_comp δ (mRel n) (mRel n)
| mpc_sort b : mpar_comp δ (mSort b) (mSort b)
| mpc_prod ρ d c A A' B B' :
    mpar_comp δ A A' -> mpar_comp δ B B' ->
    mpar_comp δ (mProd ρ d c A B) (mProd ρ d c A' B')
| mpc_lam ρ t t' :
    mpar_comp δ t t' ->
    mpar_comp δ (mLam ρ t) (mLam ρ t')
| mpc_lamS ρ t t' :
    mpar_comp δ t t' ->
    mpar_comp δ (mLamS ρ t) (mLamS ρ t')
| mpc_app ρ f f' u u' :
    mpar_comp δ f f' -> mpar_comp δ u u' ->
    mpar_comp δ (mApp ρ f u) (mApp ρ f' u')
| mpc_appS ρ f f' :
    mpar_comp δ f f' ->
    mpar_comp δ (mAppS ρ f) (mAppS ρ f')
| mpc_const c : mpar_comp δ (mConst c) (mConst c)
| mpc_ind ind args args' :
    Forall2 (mpar_comp δ) args args' ->
    mpar_comp δ (mInd ind args) (mInd ind args')
| mpc_construct ind k args args' :
    Forall2 (mpar_comp δ) args args' ->
    mpar_comp δ (mConstruct ind k args) (mConstruct ind k args')
| mpc_case ind npar c c' brs brs' :
    mpar_comp δ c c' ->
    Forall2 (fun br br' => fst br = fst br' /\ mpar_comp δ (snd br) (snd br')) brs brs' ->
    mpar_comp δ (mCase ind npar c brs) (mCase ind npar c' brs')
| mpc_proj p c c' :
    mpar_comp δ c c' ->
    mpar_comp δ (mProj p c) (mProj p c')
| mpc_fix bodies bodies' idx :
    Forall2 (mpar_comp δ) bodies bodies' ->
    mpar_comp δ (mFix bodies idx) (mFix bodies' idx)
| mpc_beta ρ t t' u u' :
    mpar_comp δ t t' -> mpar_comp δ u u' ->
    mpar_comp δ (mApp ρ (mLam ρ t) u) (msubst1 u' t')
| mpc_betaS ρ t t' :
    mpar_comp δ t t' ->
    mpar_comp δ (mAppS ρ (mLamS ρ t)) t'
| mpc_delta c body :
    δ c = Some body ->
    mpar_comp δ (mConst c) body
| mpc_iota ind npar k args args' brs brs' br' :
    Forall2 (mpar_comp δ) args args' ->
    Forall2 (fun b b' => fst b = fst b' /\ mpar_comp δ (snd b) (snd b')) brs brs' ->
    nth_error brs' k = Some br' ->
    #|args'| = npar + fst br' ->
    mpar_comp δ (mCase ind npar (mConstruct ind k args) brs)
                (msubst0 (List.rev (skipn npar args')) (snd br'))
| mpc_proj_red p args args' arg' :
    Forall2 (mpar_comp δ) args args' ->
    nth_error args' (p.(proj_npars) + p.(proj_arg)) = Some arg' ->
    mpar_comp δ (mProj p (mConstruct p.(proj_ind) 0 args)) arg'
| mpc_fix_red bodies bodies' idx b' :
    Forall2 (mpar_comp δ) bodies bodies' ->
    nth_error bodies' idx = Some b' ->
    mpar_comp δ (mFix bodies idx) (msubst0 (mfix_subst bodies') b').
Local Set Elimination Schemes.

Section MParCompInd.
  Variable δ : delta_env.
  Variable P : mterm -> mterm -> Prop.
  Hypothesis Hbox : P mBox mBox.
  Hypothesis Hrel : forall n, P (mRel n) (mRel n).
  Hypothesis Hsort : forall b, P (mSort b) (mSort b).
  Hypothesis Hprod : forall ρ d c A A' B B',
    mpar_comp δ A A' -> P A A' -> mpar_comp δ B B' -> P B B' ->
    P (mProd ρ d c A B) (mProd ρ d c A' B').
  Hypothesis Hlam : forall ρ t t', mpar_comp δ t t' -> P t t' -> P (mLam ρ t) (mLam ρ t').
  Hypothesis HlamS : forall ρ t t', mpar_comp δ t t' -> P t t' -> P (mLamS ρ t) (mLamS ρ t').
  Hypothesis Happ : forall ρ f f' u u',
    mpar_comp δ f f' -> P f f' -> mpar_comp δ u u' -> P u u' ->
    P (mApp ρ f u) (mApp ρ f' u').
  Hypothesis HappS : forall ρ f f', mpar_comp δ f f' -> P f f' -> P (mAppS ρ f) (mAppS ρ f').
  Hypothesis Hconst : forall c, P (mConst c) (mConst c).
  Hypothesis Hind : forall ind args args',
    Forall2 (fun x y => mpar_comp δ x y /\ P x y) args args' ->
    P (mInd ind args) (mInd ind args').
  Hypothesis Hconstruct : forall ind k args args',
    Forall2 (fun x y => mpar_comp δ x y /\ P x y) args args' ->
    P (mConstruct ind k args) (mConstruct ind k args').
  Hypothesis Hcase : forall ind npar c c' brs brs',
    mpar_comp δ c c' -> P c c' ->
    Forall2 (fun br br' => fst br = fst br' /\ (mpar_comp δ (snd br) (snd br') /\ P (snd br) (snd br'))) brs brs' ->
    P (mCase ind npar c brs) (mCase ind npar c' brs').
  Hypothesis Hproj : forall p c c', mpar_comp δ c c' -> P c c' -> P (mProj p c) (mProj p c').
  Hypothesis Hfix : forall bodies bodies' idx,
    Forall2 (fun x y => mpar_comp δ x y /\ P x y) bodies bodies' ->
    P (mFix bodies idx) (mFix bodies' idx).
  Hypothesis Hbeta : forall ρ t t' u u',
    mpar_comp δ t t' -> P t t' -> mpar_comp δ u u' -> P u u' ->
    P (mApp ρ (mLam ρ t) u) (msubst1 u' t').
  Hypothesis HbetaS : forall ρ t t',
    mpar_comp δ t t' -> P t t' -> P (mAppS ρ (mLamS ρ t)) t'.
  Hypothesis Hdelta : forall c body, δ c = Some body -> P (mConst c) body.
  Hypothesis Hiota : forall ind npar k args args' brs brs' br',
    Forall2 (fun x y => mpar_comp δ x y /\ P x y) args args' ->
    Forall2 (fun b b' => fst b = fst b' /\ (mpar_comp δ (snd b) (snd b') /\ P (snd b) (snd b'))) brs brs' ->
    nth_error brs' k = Some br' ->
    #|args'| = npar + fst br' ->
    P (mCase ind npar (mConstruct ind k args) brs)
      (msubst0 (List.rev (skipn npar args')) (snd br')).
  Hypothesis Hproj_red : forall p args args' arg',
    Forall2 (fun x y => mpar_comp δ x y /\ P x y) args args' ->
    nth_error args' (p.(proj_npars) + p.(proj_arg)) = Some arg' ->
    P (mProj p (mConstruct p.(proj_ind) 0 args)) arg'.
  Hypothesis Hfix_red : forall bodies bodies' idx b',
    Forall2 (fun x y => mpar_comp δ x y /\ P x y) bodies bodies' ->
    nth_error bodies' idx = Some b' ->
    P (mFix bodies idx) (msubst0 (mfix_subst bodies') b').

  Fixpoint mpar_comp_ind_all t u (H : mpar_comp δ t u) : P t u :=
    let fix go_l l1 l2 (Hl : Forall2 (mpar_comp δ) l1 l2) : Forall2 (fun x y => mpar_comp δ x y /\ P x y) l1 l2 :=
      match Hl with
      | Forall2_nil => Forall2_nil _
      | Forall2_cons x y l1' l2' h rest => Forall2_cons x y (conj h (mpar_comp_ind_all _ _ h)) (go_l _ _ rest)
      end in
    let fix go_b l1 l2 (Hl : Forall2 (fun br br' => fst br = fst br' /\ mpar_comp δ (snd br) (snd br')) l1 l2)
        : Forall2 (fun br br' => fst br = fst br' /\ (mpar_comp δ (snd br) (snd br') /\ P (snd br) (snd br'))) l1 l2 :=
      match Hl with
      | Forall2_nil => Forall2_nil _
      | Forall2_cons x y l1' l2' (conj hf hb) rest =>
          Forall2_cons x y (conj hf (conj hb (mpar_comp_ind_all _ _ hb))) (go_b _ _ rest)
      end in
    match H with
    | mpc_box => Hbox
    | mpc_rel n => Hrel n
    | mpc_sort b => Hsort b
    | mpc_prod ρ d c A A' B B' hA hB => Hprod ρ d c A A' B B' hA (mpar_comp_ind_all _ _ hA) hB (mpar_comp_ind_all _ _ hB)
    | mpc_lam ρ t t' ht => Hlam ρ t t' ht (mpar_comp_ind_all _ _ ht)
    | mpc_lamS ρ t t' ht => HlamS ρ t t' ht (mpar_comp_ind_all _ _ ht)
    | mpc_app ρ f f' u u' hf hu => Happ ρ f f' u u' hf (mpar_comp_ind_all _ _ hf) hu (mpar_comp_ind_all _ _ hu)
    | mpc_appS ρ f f' hf => HappS ρ f f' hf (mpar_comp_ind_all _ _ hf)
    | mpc_const c => Hconst c
    | mpc_ind ind args args' hargs => Hind ind args args' (go_l _ _ hargs)
    | mpc_construct ind k args args' hargs => Hconstruct ind k args args' (go_l _ _ hargs)
    | mpc_case ind npar c c' brs brs' hc hbrs => Hcase ind npar c c' brs brs' hc (mpar_comp_ind_all _ _ hc) (go_b _ _ hbrs)
    | mpc_proj p c c' hc => Hproj p c c' hc (mpar_comp_ind_all _ _ hc)
    | mpc_fix bodies bodies' idx hb => Hfix bodies bodies' idx (go_l _ _ hb)
    | mpc_beta ρ t t' u u' ht hu => Hbeta ρ t t' u u' ht (mpar_comp_ind_all _ _ ht) hu (mpar_comp_ind_all _ _ hu)
    | mpc_betaS ρ t t' ht => HbetaS ρ t t' ht (mpar_comp_ind_all _ _ ht)
    | mpc_delta c body hd => Hdelta c body hd
    | mpc_iota ind npar k args args' brs brs' br' ha hb hn hl =>
        Hiota ind npar k args args' brs brs' br' (go_l _ _ ha) (go_b _ _ hb) hn hl
    | mpc_proj_red p args args' arg' ha hn => Hproj_red p args args' arg' (go_l _ _ ha) hn
    | mpc_fix_red bodies bodies' idx b' hb hn => Hfix_red bodies bodies' idx b' (go_l _ _ hb) hn
    end.
End MParCompInd.

(** Helper lemmas on [Forall2]. *)

Lemma Forall2_length_eq {A B} {R : A -> B -> Prop} {l1 l2} :
  Forall2 R l1 l2 -> #|l1| = #|l2|.
Proof. induction 1; cbn; [reflexivity | f_equal; exact IHForall2]. Qed.

Lemma Forall2_map_l {A B C} {R : B -> C -> Prop} (f : A -> B) l1 l2 :
  Forall2 (fun x y => R (f x) y) l1 l2 ->
  Forall2 R (List.map f l1) l2.
Proof. induction 1; cbn; constructor; auto. Qed.

Lemma Forall2_map_lr {A B C D} {R : B -> D -> Prop} (f : A -> B) (g : C -> D) l1 l2 :
  Forall2 (fun x y => R (f x) (g y)) l1 l2 ->
  Forall2 R (List.map f l1) (List.map g l2).
Proof. induction 1; cbn; constructor; auto. Qed.

Lemma Forall2_impl_gen {A B} {R S : A -> B -> Prop} {l1 l2} :
  Forall2 R l1 l2 ->
  (forall x y, R x y -> S x y) ->
  Forall2 S l1 l2.
Proof. induction 1; constructor; auto. Qed.

Lemma Forall2_nth_error_r {A B} {R : A -> B -> Prop} {l1 l2 n y} :
  Forall2 R l1 l2 ->
  nth_error l2 n = Some y ->
  exists x, nth_error l1 n = Some x /\ R x y.
Proof.
  intros H. revert n y. induction H; intros [| n] y' Hn; cbn in *; try discriminate.
  - injection Hn as <-. exists x. split; [reflexivity | exact H].
  - exact (IHForall2 n y' Hn).
Qed.

Lemma Forall2_nth_error_l {A B} {R : A -> B -> Prop} {l1 l2 n x} :
  Forall2 R l1 l2 ->
  nth_error l1 n = Some x ->
  exists y, nth_error l2 n = Some y /\ R x y.
Proof.
  intros H. revert n x. induction H; intros [| n] x' Hn; cbn in *; try discriminate.
  - injection Hn as <-. exists y. split; [reflexivity | exact H].
  - exact (IHForall2 n x' Hn).
Qed.

Lemma Forall2_skipn {A B} {R : A -> B -> Prop} n {l1 l2} :
  Forall2 R l1 l2 -> Forall2 R (skipn n l1) (skipn n l2).
Proof.
  revert l1 l2. induction n as [| n IH]; intros l1 l2 H; cbn; [exact H |].
  destruct H; cbn; [constructor | apply IH; exact H0].
Qed.

Lemma Forall2_rev {A B} {R : A -> B -> Prop} {l1 l2} :
  Forall2 R l1 l2 -> Forall2 R (List.rev l1) (List.rev l2).
Proof.
  induction 1; cbn; [constructor | apply Forall2_app; [exact IHForall2 | constructor; auto]].
Qed.

Lemma Forall2_refl_gen {A} {R : A -> A -> Prop} {l} :
  Forall (fun x => R x x) l -> Forall2 R l l.
Proof. induction 1; constructor; auto. Qed.

Lemma mpar_comp_refl δ e : mpar_comp δ e e.
Proof.
  induction e using mterm_ind_all; try (constructor; auto; fail).
  - constructor. apply Forall2_refl_gen. exact H.
  - constructor. apply Forall2_refl_gen. exact H.
  - constructor; [exact IHe |]. induction H; constructor; auto.
  - constructor. apply Forall2_refl_gen. exact H.
Qed.

Lemma mpar_comp_mfix_subst δ bodies bodies' :
  Forall2 (mpar_comp δ) bodies bodies' ->
  Forall2 (mpar_comp δ) (mfix_subst bodies) (mfix_subst bodies').
Proof.
  intros H. unfold mfix_subst.
  rewrite (Forall2_length_eq H).
  generalize #|bodies'| as n. induction n; cbn; constructor; [constructor; exact H | exact IHn].
Qed.

Lemma mpar_comp_ren δ (Hdc : delta_closed δ) ξ t t' :
  mpar_comp δ t t' ->
  mpar_comp δ (mren ξ t) (mren ξ t').
Proof.
  intros H. revert ξ.
  induction H using mpar_comp_ind_all; intros ξ; cbn; try (constructor; auto; fail).
  - constructor. apply Forall2_map_lr. eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; exact (IH ξ)].
  - constructor. apply Forall2_map_lr. eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; exact (IH ξ)].
  - constructor; [auto |]. apply Forall2_map_lr.
    eapply Forall2_impl_gen; [exact H0 | intros [k1 b1] [k2 b2] [Hk [_ IH]]; cbn in *; subst k2; split; [reflexivity | exact (IH _)]].
  - constructor. rewrite (Forall2_length_eq H). apply Forall2_map_lr.
    eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; exact (IH _)].
  - rewrite mren_msubst1. constructor; auto.
  - rewrite mclosed_ren; [constructor; exact H | eapply Hdc; exact H].
  - rewrite mren_msubst0.
    rewrite List.length_rev, length_skipn, H2.
    assert (Hsub : npar + fst br' - npar = fst br') by lia. rewrite Hsub.
    rewrite List.map_rev, <- skipn_map.
    eapply mpc_iota with
      (args' := List.map (mren ξ) args')
      (brs' := List.map (fun br => (fst br, mren (upren_k (fst br) ξ) (snd br))) brs')
      (br' := (fst br', mren (upren_k (fst br') ξ) (snd br'))).
    + apply Forall2_map_lr. eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; exact (IH ξ)].
    + apply Forall2_map_lr.
      eapply Forall2_impl_gen; [exact H0 | intros [k1 b1] [k2 b2] [Hk [_ IH]]; cbn in *; subst k2; split; [reflexivity | exact (IH _)]].
    + rewrite nth_error_map, H1. reflexivity.
    + rewrite length_map. exact H2.
  - eapply mpc_proj_red with (args' := List.map (mren ξ) args').
    + apply Forall2_map_lr. eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; exact (IH ξ)].
    + rewrite nth_error_map, H0. reflexivity.
  - rewrite mren_msubst0, mfix_subst_length, mren_mfix_subst.
    eapply mpc_fix_red with (bodies' := List.map (mren (upren_k #|bodies'| ξ)) bodies').
    + rewrite (Forall2_length_eq H). apply Forall2_map_lr.
      eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; exact (IH _)].
    + rewrite nth_error_map, H0. reflexivity.
Qed.

Lemma mpar_comp_subst δ (Hdc : delta_closed δ) σ1 σ2 t t' :
  (forall n, mpar_comp δ (σ1 n) (σ2 n)) ->
  mpar_comp δ t t' ->
  mpar_comp δ (msubst_fn σ1 t) (msubst_fn σ2 t').
Proof.
  intros Hσ H. revert σ1 σ2 Hσ.
  induction H using mpar_comp_ind_all; intros σ1 σ2 Hσ; cbn; try (constructor; auto; fail).
  - apply Hσ.
  - constructor; [auto |]. apply IHmpar_comp2.
    intros [| n]; cbn; [constructor | apply mpar_comp_ren; auto].
  - constructor. apply IHmpar_comp.
    intros [| n]; cbn; [constructor | apply mpar_comp_ren; auto].
  - constructor. apply Forall2_map_lr. eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; exact (IH _ _ Hσ)].
  - constructor. apply Forall2_map_lr. eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; exact (IH _ _ Hσ)].
  - constructor; [auto |]. apply Forall2_map_lr.
    eapply Forall2_impl_gen; [exact H0 | intros [k1 b1] [k2 b2] [Hk [_ IH]]; cbn in *; subst k2; split; [reflexivity |]].
    apply IH. intros n. unfold up_sub_k. destruct (Nat.ltb n k1); [constructor | apply mpar_comp_ren; auto].
  - constructor. rewrite (Forall2_length_eq H). apply Forall2_map_lr.
    eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; apply IH].
    intros n. unfold up_sub_k. destruct (Nat.ltb n #|bodies'|); [constructor | apply mpar_comp_ren; auto].
  - rewrite msubst_msubst1. constructor; [| auto].
    apply IHmpar_comp1. intros [| n]; cbn; [constructor | apply mpar_comp_ren; auto].
  - rewrite mclosed_subst; [constructor; exact H | eapply Hdc; exact H].
  - rewrite msubst_msubst0.
    rewrite List.length_rev, length_skipn, H2.
    assert (Hsub : npar + fst br' - npar = fst br') by lia. rewrite Hsub.
    rewrite List.map_rev, <- skipn_map.
    eapply mpc_iota with
      (args' := List.map (msubst_fn σ2) args')
      (brs' := List.map (fun br => (fst br, msubst_fn (up_sub_k (fst br) σ2) (snd br))) brs')
      (br' := (fst br', msubst_fn (up_sub_k (fst br') σ2) (snd br'))).
    + apply Forall2_map_lr. eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; exact (IH _ _ Hσ)].
    + apply Forall2_map_lr.
      eapply Forall2_impl_gen; [exact H0 | intros [k1 b1] [k2 b2] [Hk [_ IH]]; cbn in *; subst k2; split; [reflexivity |]].
      apply IH. intros n. unfold up_sub_k. destruct (Nat.ltb n k1); [constructor | apply mpar_comp_ren; auto].
    + rewrite nth_error_map, H1. reflexivity.
    + rewrite length_map. exact H2.
  - eapply mpc_proj_red with (args' := List.map (msubst_fn σ2) args').
    + apply Forall2_map_lr. eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; exact (IH _ _ Hσ)].
    + rewrite nth_error_map, H0. reflexivity.
  - rewrite msubst_msubst0, mfix_subst_length, msubst_mfix_subst.
    eapply mpc_fix_red with (bodies' := List.map (msubst_fn (up_sub_k #|bodies'| σ2)) bodies').
    + rewrite (Forall2_length_eq H). apply Forall2_map_lr.
      eapply Forall2_impl_gen; [exact H | intros ? ? [_ IH]; apply IH].
      intros n. unfold up_sub_k. destruct (Nat.ltb n #|bodies'|); [constructor | apply mpar_comp_ren; auto].
    + rewrite nth_error_map, H0. cbn. reflexivity.
Qed.

Lemma mpar_comp_msubst1 δ (Hdc : delta_closed δ) u u' t t' :
  mpar_comp δ u u' ->
  mpar_comp δ t t' ->
  mpar_comp δ (msubst1 u t) (msubst1 u' t').
Proof.
  intros Hu Ht. unfold msubst1.
  apply mpar_comp_subst; [exact Hdc | | exact Ht].
  intros [| n]; cbn; [exact Hu | constructor].
Qed.

Lemma mpar_comp_msubst0 δ (Hdc : delta_closed δ) l l' t t' :
  Forall2 (mpar_comp δ) l l' ->
  mpar_comp δ t t' ->
  mpar_comp δ (msubst0 l t) (msubst0 l' t').
Proof.
  intros Hl Ht. unfold msubst0.
  apply mpar_comp_subst; [exact Hdc | | exact Ht].
  intros n. unfold mscons_list, mids.
  rewrite (Forall2_length_eq Hl).
  destruct (nth_error l n) as [x|] eqn:Hn.
  - destruct (Forall2_nth_error_l Hl Hn) as [y [Hn' Hxy]].
    rewrite Hn'. exact Hxy.
  - destruct (nth_error l' n) as [y|] eqn:Hn'.
    + exfalso. destruct (Forall2_nth_error_r Hl Hn') as [x [Hx _]]. congruence.
    + constructor.
Qed.

(** [mpar_comp] preserves free-variable avoidance [mno_fv]. *)

Lemma mpar_comp_no_fv δ (Hdc : delta_closed δ) k t t' :
  mno_fv k t = true ->
  mpar_comp δ t t' ->
  mno_fv k t' = true.
Proof.
  intros Hno H. revert k Hno.
  induction H using mpar_comp_ind_all; intros k0 Hno; cbn in *; try reflexivity; try assumption.
  - apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff; split; auto.
  - auto.
  - auto.
  - apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff; split; auto.
  - auto.
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. apply andb_true_iff; split; [apply H; exact Hx | auto].
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. apply andb_true_iff; split; [apply H; exact Hx | auto].
  - apply andb_true_iff in Hno as [Hc Hbrs]. apply andb_true_iff; split; [auto |].
    induction H0 as [| [m1 b1] [m2 b2] l1 l2 [Hm [_ Hb]] Hrest IH]; cbn in *; [reflexivity |].
    apply andb_true_iff in Hbrs as [Hx Hxs]. apply andb_true_iff; split; [subst m2; auto | auto].
  - auto.
  - rewrite <- (Forall2_length_eq H).
    revert Hno. generalize #|bodies| as m. intros m Hno.
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hno as [Hx Hxs]. apply andb_true_iff; split; [apply H; exact Hx | auto].
  - apply andb_true_iff in Hno as [H1 H2].
    apply mno_fv_msubst1; auto.
  - auto.
  - eapply mclosedn_no_fv; [eapply Hdc; exact H | lia].
  - apply andb_true_iff in Hno as [Hargs Hbrs].
    apply mno_fv_msubst0.
    + assert (Ha' : Forall (fun u => mno_fv k0 u = true) args').
      { clear -H Hargs. induction H; cbn in *; [constructor |].
        apply andb_true_iff in Hargs as [Hx Hxs]. constructor; [apply H; exact Hx | auto]. }
      apply Forall_rev.
      assert (Hsk : forall n l, Forall (fun u => mno_fv k0 u = true) l -> Forall (fun u => mno_fv k0 u = true) (skipn n l)).
      { intros n. induction n; intros l Hl; cbn; [exact Hl |].
        destruct l; cbn; [constructor | apply IHn; inversion Hl; auto]. }
      apply Hsk, Ha'.
    + rewrite List.length_rev, length_skipn, H2.
      assert (Hsub : npar + fst br' - npar = fst br') by lia. rewrite Hsub.
      assert (Hb' : Forall (fun br => mno_fv (fst br + k0) (snd br) = true) brs').
      { clear -H0 Hbrs. induction H0 as [| [m1 b1] [m2 b2] l1 l2 [Hm [_ Hb]] Hrest IH]; cbn in *; [constructor |].
        apply andb_true_iff in Hbrs as [Hx Hxs]. constructor; [cbn; subst m2; auto | auto]. }
      apply nth_error_In in H1. rewrite Forall_forall in Hb'. exact (Hb' br' H1).
  - assert (Ha' : Forall (fun u => mno_fv k0 u = true) args').
    { clear -H Hno. induction H; cbn in *; [constructor |].
      apply andb_true_iff in Hno as [Hx Hxs]. constructor; [apply H; exact Hx | auto]. }
    apply nth_error_In in H0. rewrite Forall_forall in Ha'. exact (Ha' arg' H0).
  - apply mno_fv_msubst0.
    + assert (Hbf : forallb (mno_fv (#|bodies'| + k0)) bodies' = true).
      { rewrite <- (Forall2_length_eq H).
        clear -H Hno. revert Hno. generalize #|bodies| as m. intros m Hno.
        induction H; cbn in *; [reflexivity |].
        apply andb_true_iff in Hno as [Hx Hxs]. apply andb_true_iff; split; [apply H; exact Hx | auto]. }
      unfold mfix_subst. generalize #|bodies'| as m.
      induction m; cbn; [constructor | constructor; [exact Hbf | exact IHm]].
    + rewrite mfix_subst_length.
      assert (Hbf : Forall (fun b => mno_fv (#|bodies'| + k0) b = true) bodies').
      { rewrite <- (Forall2_length_eq H).
        clear -H Hno. revert Hno. generalize #|bodies| as m. intros m Hno.
        induction H; cbn in *; [constructor |].
        apply andb_true_iff in Hno as [Hx Hxs]. constructor; [apply H; exact Hx | auto]. }
      apply nth_error_In in H0. rewrite Forall_forall in Hbf. exact (Hbf b' H0).
Qed.

Lemma mno_fv_ren_avoid k ξ e :
  (forall n, ξ n <> k) ->
  mno_fv k (mren ξ e) = true.
Proof.
  revert k ξ.
  induction e using mterm_ind_all; intros k ξ Hξ; cbn; try reflexivity.
  - apply negb_true_iff, Nat.eqb_neq, Hξ.
  - apply andb_true_iff; split; [apply IHe1; exact Hξ |].
    apply IHe2. intros [| n]; unfold upren; [lia | pose proof (Hξ n); lia].
  - apply IHe. intros [| n]; unfold upren; [lia | pose proof (Hξ n); lia].
  - apply IHe, Hξ.
  - apply andb_true_iff; split; [apply IHe1 | apply IHe2]; exact Hξ.
  - apply IHe, Hξ.
  - induction H; cbn; [reflexivity | apply andb_true_iff; split; auto].
  - induction H; cbn; [reflexivity | apply andb_true_iff; split; auto].
  - apply andb_true_iff; split; [apply IHe; exact Hξ |].
    induction H; cbn; [reflexivity |].
    apply andb_true_iff; split; [| exact IHForall].
    apply H. intros n. unfold upren_k.
    destruct (Nat.ltb n (fst x)) eqn:Hlt; [apply Nat.ltb_lt in Hlt; lia |].
    pose proof (Hξ (n - fst x)). lia.
  - apply IHe, Hξ.
  - rewrite length_map. generalize #|bodies| as m. intros m.
    induction H; cbn; [reflexivity |].
    apply andb_true_iff; split; [| exact IHForall].
    apply H. intros n. unfold upren_k.
    destruct (Nat.ltb n m) eqn:Hlt; [apply Nat.ltb_lt in Hlt; lia |].
    pose proof (Hξ (n - m)). lia.
Qed.

Lemma mpar_comp_shift_up_inv δ (Hdc : delta_closed δ) k f f1' :
  mpar_comp δ (mren (shift_up k) f) f1' ->
  exists f', f1' = mren (shift_up k) f' /\ mpar_comp δ f f'.
Proof.
  intros H.
  assert (Hno_src : mno_fv k (mren (shift_up k) f) = true).
  { apply mno_fv_ren_avoid. intros n. unfold shift_up.
    destruct (Nat.ltb n k) eqn:Hlt; [apply Nat.ltb_lt in Hlt; lia | apply Nat.ltb_ge in Hlt; lia]. }
  pose proof (mpar_comp_no_fv δ Hdc k _ _ Hno_src H) as Hno'.
  exists (mren (shift_down k) f1'). split.
  - symmetry. apply mren_shift_up_down, Hno'.
  - pose proof (mpar_comp_ren δ Hdc (shift_down k) _ _ H) as H'.
    rewrite mren_shift_down_up in H'. exact H'.
Qed.

(** ** Takahashi's Complete Development ([mdev]) and Diamond Property for [mpar_comp] *)

Fixpoint mdev (δ : delta_env) (e : mterm) : mterm :=
  match e with
  | mBox => mBox
  | mRel n => mRel n
  | mSort b => mSort b
  | mProd ρ d c A B => mProd ρ d c (mdev δ A) (mdev δ B)
  | mLam ρ t => mLam ρ (mdev δ t)
  | mLamS ρ t => mLamS ρ (mdev δ t)
  | mApp ρ f u =>
      match f with
      | mLam ρ' t =>
          if mult_eqb ρ ρ' then msubst1 (mdev δ u) (mdev δ t)
          else mApp ρ (mdev δ f) (mdev δ u)
      | _ => mApp ρ (mdev δ f) (mdev δ u)
      end
  | mAppS ρ f =>
      match f with
      | mLamS ρ' t =>
          if mult_eqb ρ ρ' then mdev δ t
          else mAppS ρ (mdev δ f)
      | _ => mAppS ρ (mdev δ f)
      end
  | mConst c =>
      match δ c with
      | Some b => b
      | None => mConst c
      end
  | mInd ind args => mInd ind (List.map (mdev δ) args)
  | mConstruct ind k args => mConstruct ind k (List.map (mdev δ) args)
  | mCase ind npar c brs =>
      let brs' := List.map (fun br => (fst br, mdev δ (snd br))) brs in
      match c with
      | mConstruct ind' k args =>
          if eqb ind ind' then
            match nth_error brs' k with
            | Some br' =>
                if Nat.eqb #|args| (npar + fst br')
                then msubst0 (List.rev (skipn npar (List.map (mdev δ) args))) (snd br')
                else mCase ind npar (mConstruct ind' k (List.map (mdev δ) args)) brs'
            | None => mCase ind npar (mConstruct ind' k (List.map (mdev δ) args)) brs'
            end
          else mCase ind npar (mConstruct ind' k (List.map (mdev δ) args)) brs'
      | _ => mCase ind npar (mdev δ c) brs'
      end
  | mProj p c =>
      match c with
      | mConstruct ind' 0 args =>
          if eqb p.(proj_ind) ind' then
            match nth_error (List.map (mdev δ) args) (p.(proj_npars) + p.(proj_arg)) with
            | Some arg' => arg'
            | None => mProj p (mConstruct ind' 0 (List.map (mdev δ) args))
            end
          else mProj p (mConstruct ind' 0 (List.map (mdev δ) args))
      | _ => mProj p (mdev δ c)
      end
  | mFix bodies idx =>
      let bodies' := List.map (mdev δ) bodies in
      match nth_error bodies' idx with
      | Some b' => msubst0 (mfix_subst bodies') b'
      | None => mFix bodies' idx
      end
  end.

Lemma mpar_comp_triangle δ (Hdc : delta_closed δ) t t' :
  mpar_comp δ t t' ->
  mpar_comp δ t' (mdev δ t).
Proof.
  intros H.
  induction H using mpar_comp_ind_all; cbn; try (constructor; auto; fail).
  - (* mpc_app *)
    destruct f; cbn in *; try (constructor; auto; fail).
    destruct (mult_eqb ρ ρ0) eqn:Hmeq.
    + destruct (mult_eqb_spec ρ ρ0); [subst ρ0 | discriminate].
      inversion H; subst.
      inversion IHmpar_comp1; subst.
      apply mpc_beta; auto.
    + constructor; auto.
  - (* mpc_appS *)
    destruct f; cbn in *; try (constructor; auto; fail).
    destruct (mult_eqb ρ ρ0) eqn:Hmeq.
    + destruct (mult_eqb_spec ρ ρ0); [subst ρ0 | discriminate].
      inversion H; subst.
      inversion IHmpar_comp; subst.
      apply mpc_betaS; auto.
    + constructor; auto.
  - (* mpc_const *)
    destruct (δ c) as [b|] eqn:Hd; [apply mpc_delta; exact Hd | constructor].
  - (* mpc_ind *)
    constructor. induction H; cbn; [constructor | constructor; [apply H | exact IHForall2]].
  - (* mpc_construct *)
    constructor. induction H; cbn; [constructor | constructor; [apply H | exact IHForall2]].
  - (* mpc_case *)
    assert (Hbrs' : Forall2 (fun br br' => fst br = fst br' /\ mpar_comp δ (snd br) (snd br'))
                      brs' (List.map (fun br => (fst br, mdev δ (snd br))) brs)).
    { clear -H0. induction H0 as [| [m1 b1] [m2 b2] l1 l2 [Hm [Hb IH]] Hrest IHr]; cbn in *;
        [constructor | constructor; [split; [symmetry; exact Hm | exact IH] | exact IHr]]. }
    destruct c; cbn in *; try (constructor; auto; fail).
    destruct (eqb_spec ind ind0) as [<- | Hne]; [| constructor; auto].
    inversion H; subst.
    assert (Hargs' : Forall2 (mpar_comp δ) args' (List.map (mdev δ) args)).
    { inversion IHmpar_comp; subst; assumption. }
    destruct (nth_error (List.map (fun br => (fst br, mdev δ (snd br))) brs) k) as [br_dev|] eqn:Hbr;
      [| constructor; [constructor; exact Hargs' | exact Hbrs']].
    destruct (Nat.eqb #|args| (npar + fst br_dev)) eqn:Hlen;
      [| constructor; [constructor; exact Hargs' | exact Hbrs']].
    apply Nat.eqb_eq in Hlen.
    eapply mpc_iota; [exact Hargs' | exact Hbrs' | exact Hbr | rewrite length_map; exact Hlen].
  - (* mpc_proj *)
    destruct c; cbn in *; try (constructor; auto; fail).
    destruct k; [| constructor; auto].
    destruct (eqb_spec p.(proj_ind) ind) as [<- | Hne]; [| constructor; auto].
    inversion H; subst.
    assert (Hargs' : Forall2 (mpar_comp δ) args' (List.map (mdev δ) args)).
    { inversion IHmpar_comp; subst; assumption. }
    destruct (nth_error (List.map (mdev δ) args) (p.(proj_npars) + p.(proj_arg))) as [arg_dev|] eqn:Harg;
      [| constructor; constructor; exact Hargs'].
    eapply mpc_proj_red; [exact Hargs' | exact Harg].
  - (* mpc_fix *)
    assert (Hb' : Forall2 (mpar_comp δ) bodies' (List.map (mdev δ) bodies)).
    { clear -H. induction H; cbn; [constructor | constructor; [apply H | exact IHForall2]]. }
    destruct (nth_error (List.map (mdev δ) bodies) idx) as [b_dev|] eqn:Hb;
      [| constructor; exact Hb'].
    eapply mpc_fix_red; [exact Hb' | exact Hb].
  - (* mpc_beta *)
    destruct (mult_eqb_spec ρ ρ); [| congruence].
    apply mpar_comp_msubst1; auto.
  - (* mpc_betaS *)
    destruct (mult_eqb_spec ρ ρ); [| congruence]. auto.
  - (* mpc_delta *)
    rewrite H. apply mpar_comp_refl.
  - (* mpc_iota *)
    assert (Hbrs' : Forall2 (fun br br' => fst br = fst br' /\ mpar_comp δ (snd br) (snd br'))
                      brs' (List.map (fun br => (fst br, mdev δ (snd br))) brs)).
    { clear -H0. induction H0 as [| [m1 b1] [m2 b2] l1 l2 [Hm [Hb IH]] Hrest IHr]; cbn in *;
        [constructor | constructor; [split; [symmetry; exact Hm | exact IH] | exact IHr]]. }
    assert (Hargs' : Forall2 (mpar_comp δ) args' (List.map (mdev δ) args)).
    { clear -H. induction H; cbn; [constructor | constructor; [apply H | exact IHForall2]]. }
    destruct (eqb_spec ind ind); [| congruence].
    destruct (Forall2_nth_error_l Hbrs' H1) as [br_dev [Hbr_dev [Hfst Hb_dev]]].
    rewrite Hbr_dev.
    assert (Hlen : #|args| = npar + fst br_dev).
    { rewrite (Forall2_length_eq H), H2, Hfst. reflexivity. }
    rewrite (proj2 (Nat.eqb_eq _ _) Hlen).
    apply mpar_comp_msubst0; [exact Hdc | | exact Hb_dev].
    apply Forall2_rev, Forall2_skipn, Hargs'.
  - (* mpc_proj_red *)
    assert (Hargs' : Forall2 (mpar_comp δ) args' (List.map (mdev δ) args)).
    { clear -H. induction H; cbn; [constructor | constructor; [apply H | exact IHForall2]]. }
    destruct (eqb_spec p.(proj_ind) p.(proj_ind)); [| congruence].
    destruct (Forall2_nth_error_l Hargs' H0) as [arg_dev [Harg_dev Hpar]].
    rewrite Harg_dev. exact Hpar.
  - (* mpc_fix_red *)
    assert (Hb' : Forall2 (mpar_comp δ) bodies' (List.map (mdev δ) bodies)).
    { clear -H. induction H; cbn; [constructor | constructor; [apply H | exact IHForall2]]. }
    destruct (Forall2_nth_error_l Hb' H0) as [b_dev [Hb_dev Hpar]].
    rewrite Hb_dev.
    apply mpar_comp_msubst0; [exact Hdc | apply mpar_comp_mfix_subst, Hb' | exact Hpar].
Qed.

Lemma mpar_comp_diamond δ (Hdc : delta_closed δ) t t1 t2 :
  mpar_comp δ t t1 ->
  mpar_comp δ t t2 ->
  exists t3, mpar_comp δ t1 t3 /\ mpar_comp δ t2 t3.
Proof.
  intros H1 H2. exists (mdev δ t). split; apply mpar_comp_triangle; assumption.
Qed.

(** ** Single-Step and Parallel η/ηS Reduction ([eta1], [eta_par]) *)

Inductive eta1 : mterm -> mterm -> Prop :=
| eta1_root ρ f :
    eta1 (mLam ρ (mApp ρ (mren S f) (mRel 0))) f
| eta1_rootS ρ f :
    eta1 (mLamS ρ (mAppS ρ f)) f
| eta1_prod_l ρ d c A A' B :
    eta1 A A' -> eta1 (mProd ρ d c A B) (mProd ρ d c A' B)
| eta1_prod_r ρ d c A B B' :
    eta1 B B' -> eta1 (mProd ρ d c A B) (mProd ρ d c A B')
| eta1_lam ρ t t' :
    eta1 t t' -> eta1 (mLam ρ t) (mLam ρ t')
| eta1_lamS ρ t t' :
    eta1 t t' -> eta1 (mLamS ρ t) (mLamS ρ t')
| eta1_app_l ρ f f' u :
    eta1 f f' -> eta1 (mApp ρ f u) (mApp ρ f' u)
| eta1_app_r ρ f u u' :
    eta1 u u' -> eta1 (mApp ρ f u) (mApp ρ f u')
| eta1_appS ρ f f' :
    eta1 f f' -> eta1 (mAppS ρ f) (mAppS ρ f')
| eta1_ind_arg ind l1 x x' l2 :
    eta1 x x' -> eta1 (mInd ind (l1 ++ x :: l2)) (mInd ind (l1 ++ x' :: l2))
| eta1_construct ind k l1 x x' l2 :
    eta1 x x' -> eta1 (mConstruct ind k (l1 ++ x :: l2)) (mConstruct ind k (l1 ++ x' :: l2))
| eta1_case_c ind npar c c' brs :
    eta1 c c' -> eta1 (mCase ind npar c brs) (mCase ind npar c' brs)
| eta1_case_br ind npar c l1 k b b' l2 :
    eta1 b b' ->
    eta1 (mCase ind npar c (l1 ++ (k, b) :: l2)) (mCase ind npar c (l1 ++ (k, b') :: l2))
| eta1_proj p c c' :
    eta1 c c' -> eta1 (mProj p c) (mProj p c')
| eta1_fix l1 b b' l2 idx :
    eta1 b b' -> eta1 (mFix (l1 ++ b :: l2) idx) (mFix (l1 ++ b' :: l2) idx).

Definition eta_star := clos_refl_trans_1n mterm eta1.

Lemma eta_star_refl t : eta_star t t.
Proof. constructor. Qed.

Lemma eta_star_step t u : eta1 t u -> eta_star t u.
Proof. intros H. econstructor; [exact H | constructor]. Qed.

Lemma eta_star_trans t u v : eta_star t u -> eta_star u v -> eta_star t v.
Proof.
  intros H1 H2. induction H1; [exact H2 | econstructor; [eassumption | apply IHclos_refl_trans_1n; exact H2]].
Qed.

Lemma eta1_ren ξ t t' :
  eta1 t t' -> eta1 (mren ξ t) (mren ξ t').
Proof.
  intros H. revert ξ. induction H; intros ξ; cbn; try (constructor; auto; fail).
  - rewrite mren_comp.
    assert (Heq : mren (fun x => upren ξ (S x)) f = mren S (mren ξ f)).
    { rewrite mren_comp. reflexivity. }
    rewrite Heq. constructor.
  - rewrite !map_app; cbn. apply eta1_ind_arg; auto.
  - rewrite !map_app; cbn. apply eta1_construct; auto.
  - rewrite !map_app; cbn. apply eta1_case_br; auto.
  - rewrite !map_app; cbn.
    replace #|l1 ++ b :: l2| with #|l1 ++ b' :: l2| by (rewrite !length_app; cbn; lia).
    apply eta1_fix; auto.
Qed.

Lemma eta_star_ren ξ t t' :
  eta_star t t' -> eta_star (mren ξ t) (mren ξ t').
Proof.
  induction 1; [constructor | econstructor; [apply eta1_ren; eassumption | exact IHclos_refl_trans_1n]].
Qed.

Lemma eta_star_prod ρ d c A A' B B' :
  eta_star A A' -> eta_star B B' ->
  eta_star (mProd ρ d c A B) (mProd ρ d c A' B').
Proof.
  intros HA HB.
  eapply eta_star_trans.
  - induction HA; [constructor | econstructor; [apply eta1_prod_l; eassumption | exact IHHA]].
  - induction HB; [constructor | econstructor; [apply eta1_prod_r; eassumption | exact IHHB]].
Qed.

Lemma eta_star_lam ρ t t' : eta_star t t' -> eta_star (mLam ρ t) (mLam ρ t').
Proof. induction 1; [constructor | econstructor; [apply eta1_lam; eassumption | exact IHclos_refl_trans_1n]]. Qed.

Lemma eta_star_lamS ρ t t' : eta_star t t' -> eta_star (mLamS ρ t) (mLamS ρ t').
Proof. induction 1; [constructor | econstructor; [apply eta1_lamS; eassumption | exact IHclos_refl_trans_1n]]. Qed.

Lemma eta_star_app ρ f f' u u' :
  eta_star f f' -> eta_star u u' ->
  eta_star (mApp ρ f u) (mApp ρ f' u').
Proof.
  intros Hf Hu. eapply eta_star_trans.
  - induction Hf; [constructor | econstructor; [apply eta1_app_l; eassumption | exact IHHf]].
  - induction Hu; [constructor | econstructor; [apply eta1_app_r; eassumption | exact IHHu]].
Qed.

Lemma eta_star_appS ρ f f' : eta_star f f' -> eta_star (mAppS ρ f) (mAppS ρ f').
Proof. induction 1; [constructor | econstructor; [apply eta1_appS; eassumption | exact IHclos_refl_trans_1n]]. Qed.

Lemma eta_star_ind ind args args' :
  Forall2 eta_star args args' ->
  eta_star (mInd ind args) (mInd ind args').
Proof.
  intros H.
  assert (Hgen : forall l1, eta_star (mInd ind (l1 ++ args)) (mInd ind (l1 ++ args'))).
  { induction H; intros l1; [constructor |].
    eapply eta_star_trans.
    - induction H; [constructor | econstructor; [apply eta1_ind_arg; eassumption | exact IHclos_refl_trans_1n]].
    - replace (l1 ++ y :: l) with ((l1 ++ [y]) ++ l) by (rewrite <- app_assoc; reflexivity).
      replace (l1 ++ y :: l') with ((l1 ++ [y]) ++ l') by (rewrite <- app_assoc; reflexivity).
      apply IHForall2. }
  exact (Hgen []).
Qed.

Lemma eta_star_construct ind k args args' :
  Forall2 eta_star args args' ->
  eta_star (mConstruct ind k args) (mConstruct ind k args').
Proof.
  intros H.
  assert (Hgen : forall l1, eta_star (mConstruct ind k (l1 ++ args)) (mConstruct ind k (l1 ++ args'))).
  { induction H; intros l1; [constructor |].
    eapply eta_star_trans.
    - induction H; [constructor | econstructor; [apply eta1_construct; eassumption | exact IHclos_refl_trans_1n]].
    - replace (l1 ++ y :: l) with ((l1 ++ [y]) ++ l) by (rewrite <- app_assoc; reflexivity).
      replace (l1 ++ y :: l') with ((l1 ++ [y]) ++ l') by (rewrite <- app_assoc; reflexivity).
      apply IHForall2. }
  exact (Hgen []).
Qed.

Lemma eta_star_case ind npar c c' brs brs' :
  eta_star c c' ->
  Forall2 (fun b b' => fst b = fst b' /\ eta_star (snd b) (snd b')) brs brs' ->
  eta_star (mCase ind npar c brs) (mCase ind npar c' brs').
Proof.
  intros Hc Hbrs. eapply eta_star_trans.
  - induction Hc; [constructor | econstructor; [apply eta1_case_c; eassumption | exact IHHc]].
  - assert (Hgen : forall l1, eta_star (mCase ind npar c' (l1 ++ brs)) (mCase ind npar c' (l1 ++ brs'))).
    { induction Hbrs as [| [k1 b1] [k2 b2] l l' [Hk Hb] Hrest IH]; intros l1; cbn in *; [constructor |].
      subst k2. eapply eta_star_trans.
      - induction Hb; [constructor | econstructor; [apply eta1_case_br; eassumption | exact IHHb]].
      - replace (l1 ++ (k1, b2) :: l) with ((l1 ++ [(k1, b2)]) ++ l) by (rewrite <- app_assoc; reflexivity).
        replace (l1 ++ (k1, b2) :: l') with ((l1 ++ [(k1, b2)]) ++ l') by (rewrite <- app_assoc; reflexivity).
        apply IH. }
    exact (Hgen []).
Qed.

Lemma eta_star_proj p c c' : eta_star c c' -> eta_star (mProj p c) (mProj p c').
Proof. induction 1; [constructor | econstructor; [apply eta1_proj; eassumption | exact IHclos_refl_trans_1n]]. Qed.

Lemma eta_star_fix bodies bodies' idx :
  Forall2 eta_star bodies bodies' ->
  eta_star (mFix bodies idx) (mFix bodies' idx).
Proof.
  intros H.
  assert (Hgen : forall l1, eta_star (mFix (l1 ++ bodies) idx) (mFix (l1 ++ bodies') idx)).
  { induction H; intros l1; [constructor |].
    eapply eta_star_trans.
    - induction H; [constructor | econstructor; [apply eta1_fix; eassumption | exact IHclos_refl_trans_1n]].
    - replace (l1 ++ y :: l) with ((l1 ++ [y]) ++ l) by (rewrite <- app_assoc; reflexivity).
      replace (l1 ++ y :: l') with ((l1 ++ [y]) ++ l') by (rewrite <- app_assoc; reflexivity).
      apply IHForall2. }
  exact (Hgen []).
Qed.

Lemma eta1_subst_r σ t t' :
  eta1 t t' -> eta1 (msubst_fn σ t) (msubst_fn σ t').
Proof.
  intros H. revert σ. induction H; intros σ; cbn; try (constructor; auto; fail).
  - rewrite msubst_mren.
    assert (Heq : msubst_fn (fun n => up_sub σ (S n)) f = mren S (msubst_fn σ f)).
    { rewrite mren_msubst. reflexivity. }
    rewrite Heq. constructor.
  - rewrite !map_app; cbn. apply eta1_ind_arg; auto.
  - rewrite !map_app; cbn. apply eta1_construct; auto.
  - rewrite !map_app; cbn. apply eta1_case_br; auto.
  - rewrite !map_app; cbn.
    replace #|l1 ++ b :: l2| with #|l1 ++ b' :: l2| by (rewrite !length_app; cbn; lia).
    apply eta1_fix; auto.
Qed.

Lemma eta_star_subst σ1 σ2 t t' :
  (forall n, eta_star (σ1 n) (σ2 n)) ->
  eta_star t t' ->
  eta_star (msubst_fn σ1 t) (msubst_fn σ2 t').
Proof.
  intros Hσ H.
  eapply eta_star_trans with (u := msubst_fn σ2 t).
  - clear H t'. revert σ1 σ2 Hσ.
    induction t using mterm_ind_all; intros σ1 σ2 Hσ; cbn; try constructor.
    + apply Hσ.
    + apply eta_star_prod; [auto | apply IHt2; intros [| n]; [constructor | apply eta_star_ren; auto]].
    + apply eta_star_lam, IHt. intros [| n]; [constructor | apply eta_star_ren; auto].
    + apply eta_star_lamS; auto.
    + apply eta_star_app; auto.
    + apply eta_star_appS; auto.
    + apply eta_star_ind. induction H; cbn; constructor; auto.
    + apply eta_star_construct. induction H; cbn; constructor; auto.
    + apply eta_star_case; [auto |].
      induction H; cbn; constructor; [| exact IHForall].
      split; [reflexivity |]. apply H.
      intros n. unfold up_sub_k. destruct (Nat.ltb n (fst x)); [constructor | apply eta_star_ren; auto].
    + apply eta_star_proj; auto.
    + apply eta_star_fix. generalize #|bodies| as k. intros k.
      induction H; cbn; constructor; [| exact IHForall].
      apply H. intros n. unfold up_sub_k. destruct (Nat.ltb n k); [constructor | apply eta_star_ren; auto].
  - induction H; [constructor | econstructor; [apply eta1_subst_r; eassumption | exact IHclos_refl_trans_1n]].
Qed.

Lemma eta_star_msubst1 u u' t t' :
  eta_star u u' -> eta_star t t' -> eta_star (msubst1 u t) (msubst1 u' t').
Proof.
  intros Hu Ht. unfold msubst1.
  apply eta_star_subst; [intros [| n]; cbn; [exact Hu | constructor] | exact Ht].
Qed.

Lemma eta_star_msubst0 l l' t t' :
  Forall2 eta_star l l' -> eta_star t t' -> eta_star (msubst0 l t) (msubst0 l' t').
Proof.
  intros Hl Ht. unfold msubst0.
  apply eta_star_subst; [| exact Ht].
  intros n. unfold mscons_list, mids. rewrite (Forall2_length_eq Hl).
  destruct (nth_error l n) as [x|] eqn:Hn.
  - destruct (Forall2_nth_error_l Hl Hn) as [y [Hn' Hxy]]. rewrite Hn'. exact Hxy.
  - destruct (nth_error l' n) as [y|] eqn:Hn'.
    + exfalso. destruct (Forall2_nth_error_r Hl Hn') as [x [Hx _]]. congruence.
    + constructor.
Qed.

Lemma eta_star_mfix_subst bodies bodies' :
  Forall2 eta_star bodies bodies' ->
  Forall2 eta_star (mfix_subst bodies) (mfix_subst bodies').
Proof.
  intros H. unfold mfix_subst. rewrite (Forall2_length_eq H).
  generalize #|bodies'| as n. induction n; cbn; constructor; [apply eta_star_fix; exact H | exact IHn].
Qed.

Lemma eta1_no_fv k t t' :
  mno_fv k t = true ->
  eta1 t t' ->
  mno_fv k t' = true.
Proof.
  intros Hno H. revert k Hno.
  induction H; intros k0 Hno; cbn in *; try assumption.
  - apply andb_true_iff in Hno as [Hf _].
    set (ξ := fun n => match n with 0 => S k0 | S m => m end).
    assert (Heq : mren ξ (mren S f) = f).
    { rewrite mren_comp. apply mren_id. }
    rewrite <- Heq.
    eapply (mno_fv_ren_gen (S k0) k0 ξ); [| exact Hf].
    intros [| n] Hne; unfold ξ; lia.
  - apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff; split; auto.
  - apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff; split; auto.
  - auto.
  - auto.
  - apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff; split; auto.
  - apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff; split; auto.
  - auto.
  - rewrite forallb_app in Hno |- *. cbn in *.
    apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff in H2 as [Hx H3].
    apply andb_true_iff; split; [exact H1 | apply andb_true_iff; split; auto].
  - rewrite forallb_app in Hno |- *. cbn in *.
    apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff in H2 as [Hx H3].
    apply andb_true_iff; split; [exact H1 | apply andb_true_iff; split; auto].
  - apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff; split; auto.
  - apply andb_true_iff in Hno as [Hc Hbrs]. apply andb_true_iff; split; [exact Hc |].
    rewrite forallb_app in Hbrs |- *. cbn in *.
    apply andb_true_iff in Hbrs as [H1 H2]. apply andb_true_iff in H2 as [Hx H3].
    apply andb_true_iff; split; [exact H1 | apply andb_true_iff; split; auto].
  - auto.
  - replace #|l1 ++ b' :: l2| with #|l1 ++ b :: l2| by (rewrite !length_app; cbn; lia).
    rewrite forallb_app in Hno |- *. cbn in *.
    apply andb_true_iff in Hno as [H1 H2]. apply andb_true_iff in H2 as [Hx H3].
    apply andb_true_iff; split; [exact H1 | apply andb_true_iff; split; auto].
Qed.

Lemma eta1_shift_up_inv k f f1' :
  eta1 (mren (shift_up k) f) f1' ->
  exists f', f1' = mren (shift_up k) f' /\ eta1 f f'.
Proof.
  intros H.
  assert (Hno_src : mno_fv k (mren (shift_up k) f) = true).
  { apply mno_fv_ren_avoid. intros n. unfold shift_up.
    destruct (Nat.ltb n k) eqn:Hlt; [apply Nat.ltb_lt in Hlt; lia | apply Nat.ltb_ge in Hlt; lia]. }
  pose proof (eta1_no_fv k _ _ Hno_src H) as Hno'.
  exists (mren (shift_down k) f1'). split.
  - symmetry. apply mren_shift_up_down, Hno'.
  - pose proof (eta1_ren (shift_down k) _ _ H) as H'.
    rewrite mren_shift_down_up in H'. exact H'.
Qed.

(** Confluence of [eta1] via the sub-diamond property. *)

Lemma mren_S_inj f1 f2 : mren S f1 = mren S f2 -> f1 = f2.
Proof.
  intros H. apply (f_equal (mren (shift_down 0))) in H.
  change S with (shift_up 0) in H.
  rewrite !mren_shift_down_up in H. exact H.
Qed.

Lemma list_split_overlap {A : Type} (a1 : list A) b1 c1 a2 b2 c2 :
  a1 ++ b1 :: c1 = a2 ++ b2 :: c2 ->
  (a1 = a2 /\ b1 = b2 /\ c1 = c2) \/
  (exists m, a2 = a1 ++ b1 :: m /\ c1 = m ++ b2 :: c2) \/
  (exists m, a1 = a2 ++ b2 :: m /\ c2 = m ++ b1 :: c1).
Proof.
  revert b1 c1 a2 b2 c2.
  induction a1 as [| h1 t1 IH]; intros b1 c1 [| h2 t2] b2 c2 Heq; cbn in *.
  - injection Heq as Heq1 Heq2; subst. left. auto.
  - injection Heq as Heq1 Heq2; subst. right. left. exists t2. auto.
  - injection Heq as Heq1 Heq2; subst. right. right. exists t1. auto.
  - injection Heq as Heq1 Heq2; subst. destruct (IH _ _ _ _ _ Heq2) as [[Ha [Hb Hc]] | [[m [Ha Hc]] | [m [Ha Hc]]]]; subst.
    + left. auto.
    + right. left. exists m. auto.
    + right. right. exists m. auto.
Qed.

Lemma eta1_sub_diamond t t1 t2 :
  eta1 t t1 -> eta1 t t2 ->
  exists t3, (t1 = t3 \/ eta1 t1 t3) /\ (t2 = t3 \/ eta1 t2 t3).
Proof.
  intros H1. revert t2.
  induction H1; intros t2 H2.
  - (* eta1_root *)
    inversion H2 as [ρ' f' Heq1 Heq2 | | | | ρ' t0 t0' Hsub Heq1 Heq2 | | | | | | | | | |]; subst.
    + match goal with H : mren S _ = mren S _ |- _ => apply mren_S_inj in H; subst end.
      eexists. split; left; reflexivity.
    + inversion Hsub as [| | | | | | ρ'' f1 f1' u1 Hfeq | ρ'' f1 u1 u1' Hueq | | | | | | |]; subst.
      * destruct (eta1_shift_up_inv 0 f f1' Hfeq) as [f0 [-> Hf0]].
        exists f0. split; [right; exact Hf0 | right; constructor].
      * inversion Hueq.
  - (* eta1_rootS *)
    inversion H2 as [| ρ' f' Heq1 Heq2 | | | | ρ' t0 t0' Hsub Heq1 Heq2 | | | | | | | | |]; subst.
    + eexists. split; left; reflexivity.
    + inversion Hsub as [| | | | | | | | ρ'' f1 f1' Hfeq | | | | | |]; subst.
      exists f1'. split; [right; exact Hfeq | right; constructor].
  - (* eta1_prod_l *)
    inversion H2 as [| | ρ' d' c' A0 A0' B0 HA0 | ρ' d' c' A0 B0 B0' HB0 | | | | | | | | | | |]; subst.
    + destruct (IHeta1 _ HA0) as [A3 [HA1 HA2]].
      exists (mProd ρ d c A3 B). split;
        [destruct HA1 as [<- | ?]; [left; reflexivity | right; apply eta1_prod_l; assumption]
        |destruct HA2 as [<- | ?]; [left; reflexivity | right; apply eta1_prod_l; assumption]].
    + exists (mProd ρ d c A' B0'). split; right; [apply eta1_prod_r | apply eta1_prod_l]; assumption.
  - (* eta1_prod_r *)
    inversion H2 as [| | ρ' d' c' A0 A0' B0 HA0 | ρ' d' c' A0 B0 B0' HB0 | | | | | | | | | | |]; subst.
    + exists (mProd ρ d c A0' B'). split; right; [apply eta1_prod_l | apply eta1_prod_r]; assumption.
    + destruct (IHeta1 _ HB0) as [B3 [HB1 HB2]].
      exists (mProd ρ d c A B3). split;
        [destruct HB1 as [<- | ?]; [left; reflexivity | right; apply eta1_prod_r; assumption]
        |destruct HB2 as [<- | ?]; [left; reflexivity | right; apply eta1_prod_r; assumption]].
  - (* eta1_lam *)
    inversion H2 as [ρ' f' Heq1 | | | | ρ' t0 t0' Ht0 | | | | | | | | | |]; subst.
    + inversion H1 as [| | | | | | ρ'' f1 f1' u1 Hfeq | ρ'' f1 u1 u1' Hueq | | | | | | |]; subst.
      * destruct (eta1_shift_up_inv 0 _ _ Hfeq) as [f0 [-> Hf0]].
        exists f0. split; [right; constructor | right; exact Hf0].
      * inversion Hueq.
    + destruct (IHeta1 _ Ht0) as [t3 [Ht1 Ht2]].
      exists (mLam ρ t3). split;
        [destruct Ht1 as [<- | ?]; [left; reflexivity | right; apply eta1_lam; assumption]
        |destruct Ht2 as [<- | ?]; [left; reflexivity | right; apply eta1_lam; assumption]].
  - (* eta1_lamS *)
    inversion H2 as [| ρ' f' Heq1 | | | | ρ' t0 t0' Ht0 | | | | | | | | |]; subst.
    + inversion H1 as [| | | | | | | | ρ'' f1 f1' Hfeq | | | | | |]; subst.
      exists f1'. split; [right; constructor | right; exact Hfeq].
    + destruct (IHeta1 _ Ht0) as [t3 [Ht1 Ht2]].
      exists (mLamS ρ t3). split;
        [destruct Ht1 as [<- | ?]; [left; reflexivity | right; apply eta1_lamS; assumption]
        |destruct Ht2 as [<- | ?]; [left; reflexivity | right; apply eta1_lamS; assumption]].
  - (* eta1_app_l *)
    inversion H2 as [| | | | | | ρ' f0 f0' u0 Hf0 | ρ' f0 u0 u0' Hu0 | | | | | | |]; subst.
    + destruct (IHeta1 _ Hf0) as [f3 [Hf1 Hf2]].
      exists (mApp ρ f3 u). split;
        [destruct Hf1 as [<- | ?]; [left; reflexivity | right; apply eta1_app_l; assumption]
        |destruct Hf2 as [<- | ?]; [left; reflexivity | right; apply eta1_app_l; assumption]].
    + exists (mApp ρ f' u0'). split; right; [apply eta1_app_r | apply eta1_app_l]; assumption.
  - (* eta1_app_r *)
    inversion H2 as [| | | | | | ρ' f0 f0' u0 Hf0 | ρ' f0 u0 u0' Hu0 | | | | | | |]; subst.
    + exists (mApp ρ f0' u'). split; right; [apply eta1_app_l | apply eta1_app_r]; assumption.
    + destruct (IHeta1 _ Hu0) as [u3 [Hu1 Hu2]].
      exists (mApp ρ f u3). split;
        [destruct Hu1 as [<- | ?]; [left; reflexivity | right; apply eta1_app_r; assumption]
        |destruct Hu2 as [<- | ?]; [left; reflexivity | right; apply eta1_app_r; assumption]].
  - (* eta1_appS *)
    inversion H2 as [| | | | | | | | ρ' f0 f0' Hf0 | | | | | |]; subst.
    destruct (IHeta1 _ Hf0) as [f3 [Hf1 Hf2]].
    exists (mAppS ρ f3). split;
      [destruct Hf1 as [<- | ?]; [left; reflexivity | right; apply eta1_appS; assumption]
      |destruct Hf2 as [<- | ?]; [left; reflexivity | right; apply eta1_appS; assumption]].
  - (* eta1_ind_arg *)
    inversion H2 as [| | | | | | | | | ind' l0 x0 x0' l3 Hx0 | | | | |]; subst.
    match goal with Heq : l0 ++ x0 :: l3 = l1 ++ x :: l2 |- _ =>
      symmetry in Heq;
      destruct (list_split_overlap _ _ _ _ _ _ Heq) as [[Heqa [Heqb Heqc]] | [[m [-> ->]] | [m [-> ->]]]] end.
    + subst l0 x0 l3. destruct (IHeta1 _ Hx0) as [x3 [Hx1 Hx2]].
      exists (mInd ind (l1 ++ x3 :: l2)). split;
        [destruct Hx1 as [<- | ?]; [left; reflexivity | right; apply eta1_ind_arg; assumption]
        |destruct Hx2 as [<- | ?]; [left; reflexivity | right; apply eta1_ind_arg; assumption]].
    + exists (mInd ind (l1 ++ x' :: m ++ x0' :: l3)). split; right.
      * replace (l1 ++ x' :: m ++ x0 :: l3) with ((l1 ++ [x'] ++ m) ++ x0 :: l3) by (rewrite <- !app_assoc; reflexivity).
        replace (l1 ++ x' :: m ++ x0' :: l3) with ((l1 ++ [x'] ++ m) ++ x0' :: l3) by (rewrite <- !app_assoc; reflexivity).
        apply eta1_ind_arg; exact Hx0.
      * rewrite <- !app_assoc. cbn. apply eta1_ind_arg; exact H1.
    + exists (mInd ind (l0 ++ x0' :: m ++ x' :: l2)). split; right.
      * rewrite <- !app_assoc. cbn. apply eta1_ind_arg; exact Hx0.
      * replace (l0 ++ x0' :: m ++ x :: l2) with ((l0 ++ [x0'] ++ m) ++ x :: l2) by (rewrite <- !app_assoc; reflexivity).
        replace (l0 ++ x0' :: m ++ x' :: l2) with ((l0 ++ [x0'] ++ m) ++ x' :: l2) by (rewrite <- !app_assoc; reflexivity).
        apply eta1_ind_arg; exact H1.
  - (* eta1_construct *)
    inversion H2 as [| | | | | | | | | | ind' k' l0 x0 x0' l3 Hx0 | | | |]; subst.
    match goal with Heq : l0 ++ x0 :: l3 = l1 ++ x :: l2 |- _ =>
      symmetry in Heq;
      destruct (list_split_overlap _ _ _ _ _ _ Heq) as [[Heqa [Heqb Heqc]] | [[m [-> ->]] | [m [-> ->]]]] end.
    + subst l0 x0 l3. destruct (IHeta1 _ Hx0) as [x3 [Hx1 Hx2]].
      exists (mConstruct ind k (l1 ++ x3 :: l2)). split;
        [destruct Hx1 as [<- | ?]; [left; reflexivity | right; apply eta1_construct; assumption]
        |destruct Hx2 as [<- | ?]; [left; reflexivity | right; apply eta1_construct; assumption]].
    + exists (mConstruct ind k (l1 ++ x' :: m ++ x0' :: l3)). split; right.
      * replace (l1 ++ x' :: m ++ x0 :: l3) with ((l1 ++ [x'] ++ m) ++ x0 :: l3) by (rewrite <- !app_assoc; reflexivity).
        replace (l1 ++ x' :: m ++ x0' :: l3) with ((l1 ++ [x'] ++ m) ++ x0' :: l3) by (rewrite <- !app_assoc; reflexivity).
        apply eta1_construct; exact Hx0.
      * rewrite <- !app_assoc. cbn. apply eta1_construct; exact H1.
    + exists (mConstruct ind k (l0 ++ x0' :: m ++ x' :: l2)). split; right.
      * rewrite <- !app_assoc. cbn. apply eta1_construct; exact Hx0.
      * replace (l0 ++ x0' :: m ++ x :: l2) with ((l0 ++ [x0'] ++ m) ++ x :: l2) by (rewrite <- !app_assoc; reflexivity).
        replace (l0 ++ x0' :: m ++ x' :: l2) with ((l0 ++ [x0'] ++ m) ++ x' :: l2) by (rewrite <- !app_assoc; reflexivity).
        apply eta1_construct; exact H1.
  - (* eta1_case_c *)
    inversion H2 as [| | | | | | | | | | | ind' npar' c0 c0' brs' Hc0 | ind' npar' c0 l1 k b b' l2 Hb | |]; subst.
    + destruct (IHeta1 _ Hc0) as [c3 [Hc1 Hc2]].
      exists (mCase ind npar c3 brs). split;
        [destruct Hc1 as [<- | ?]; [left; reflexivity | right; apply eta1_case_c; assumption]
        |destruct Hc2 as [<- | ?]; [left; reflexivity | right; apply eta1_case_c; assumption]].
    + exists (mCase ind npar c' (l1 ++ (k, b') :: l2)). split; right; [apply eta1_case_br | apply eta1_case_c]; assumption.
  - (* eta1_case_br *)
    inversion H2 as [| | | | | | | | | | | ind' npar' c0 c0' brs' Hc0 | ind' npar' c0 l0 k0 b0 b0' l3 Hb0 | |]; subst.
    + exists (mCase ind npar c0' (l1 ++ (k, b') :: l2)). split; right; [apply eta1_case_c | apply eta1_case_br]; assumption.
    + match goal with Heq : l0 ++ (k0, b0) :: l3 = l1 ++ (k, b) :: l2 |- _ =>
        symmetry in Heq;
        destruct (list_split_overlap _ _ _ _ _ _ Heq) as [[Heqa [Hpair Heqc]] | [[m [-> ->]] | [m [-> ->]]]] end.
      * injection Hpair as Heqk Heqb; subst l0 k0 b0 l3.
        destruct (IHeta1 _ Hb0) as [b3 [Hb1 Hb2]].
        exists (mCase ind npar c (l1 ++ (k, b3) :: l2)). split;
          [destruct Hb1 as [<- | ?]; [left; reflexivity | right; apply eta1_case_br; assumption]
          |destruct Hb2 as [<- | ?]; [left; reflexivity | right; apply eta1_case_br; assumption]].
      * exists (mCase ind npar c (l1 ++ (k, b') :: m ++ (k0, b0') :: l3)). split; right.
        -- replace (l1 ++ (k, b') :: m ++ (k0, b0) :: l3) with ((l1 ++ [(k, b')] ++ m) ++ (k0, b0) :: l3) by (rewrite <- !app_assoc; reflexivity).
           replace (l1 ++ (k, b') :: m ++ (k0, b0') :: l3) with ((l1 ++ [(k, b')] ++ m) ++ (k0, b0') :: l3) by (rewrite <- !app_assoc; reflexivity).
           apply eta1_case_br; exact Hb0.
        -- rewrite <- !app_assoc. cbn. apply eta1_case_br; exact H1.
      * exists (mCase ind npar c (l0 ++ (k0, b0') :: m ++ (k, b') :: l2)). split; right.
        -- rewrite <- !app_assoc. cbn. apply eta1_case_br; exact Hb0.
        -- replace (l0 ++ (k0, b0') :: m ++ (k, b) :: l2) with ((l0 ++ [(k0, b0')] ++ m) ++ (k, b) :: l2) by (rewrite <- !app_assoc; reflexivity).
           replace (l0 ++ (k0, b0') :: m ++ (k, b') :: l2) with ((l0 ++ [(k0, b0')] ++ m) ++ (k, b') :: l2) by (rewrite <- !app_assoc; reflexivity).
           apply eta1_case_br; exact H1.
  - (* eta1_proj *)
    inversion H2 as [| | | | | | | | | | | | | p' c0 c0' Hc0 |]; subst.
    destruct (IHeta1 _ Hc0) as [c3 [Hc1 Hc2]].
    exists (mProj p c3). split;
      [destruct Hc1 as [<- | ?]; [left; reflexivity | right; apply eta1_proj; assumption]
      |destruct Hc2 as [<- | ?]; [left; reflexivity | right; apply eta1_proj; assumption]].
  - (* eta1_fix *)
    inversion H2 as [| | | | | | | | | | | | | | l0 b0 b0' l3 idx' Hb0]; subst.
    match goal with Heq : l0 ++ b0 :: l3 = l1 ++ b :: l2 |- _ =>
      symmetry in Heq;
      destruct (list_split_overlap _ _ _ _ _ _ Heq) as [[Heqa [Heqb Heqc]] | [[m [-> ->]] | [m [-> ->]]]] end.
    + subst l0 b0 l3. destruct (IHeta1 _ Hb0) as [b3 [Hb1 Hb2]].
      exists (mFix (l1 ++ b3 :: l2) idx). split;
        [destruct Hb1 as [<- | ?]; [left; reflexivity | right; apply eta1_fix; assumption]
        |destruct Hb2 as [<- | ?]; [left; reflexivity | right; apply eta1_fix; assumption]].
    + exists (mFix (l1 ++ b' :: m ++ b0' :: l3) idx). split; right.
      * replace (l1 ++ b' :: m ++ b0 :: l3) with ((l1 ++ [b'] ++ m) ++ b0 :: l3) by (rewrite <- !app_assoc; reflexivity).
        replace (l1 ++ b' :: m ++ b0' :: l3) with ((l1 ++ [b'] ++ m) ++ b0' :: l3) by (rewrite <- !app_assoc; reflexivity).
        apply eta1_fix; exact Hb0.
      * rewrite <- !app_assoc. cbn. apply eta1_fix; exact H1.
    + exists (mFix (l0 ++ b0' :: m ++ b' :: l2) idx). split; right.
      * rewrite <- !app_assoc. cbn. apply eta1_fix; exact Hb0.
      * replace (l0 ++ b0' :: m ++ b :: l2) with ((l0 ++ [b0'] ++ m) ++ b :: l2) by (rewrite <- !app_assoc; reflexivity).
        replace (l0 ++ b0' :: m ++ b' :: l2) with ((l0 ++ [b0'] ++ m) ++ b' :: l2) by (rewrite <- !app_assoc; reflexivity).
        apply eta1_fix; exact H1.
Qed.

(** ** Commutation of [mpar_comp] and [eta1] *)

Lemma Forall2_app_inv_l_split {A B} {R : A -> B -> Prop} {l1 x l2 ys} :
  Forall2 R (l1 ++ x :: l2) ys ->
  exists y1 y y2, ys = y1 ++ y :: y2 /\ Forall2 R l1 y1 /\ R x y /\ Forall2 R l2 y2.
Proof.
  intros H. apply Forall2_app_inv_l in H as [y1 [y23 [H1 [H23 ->]]]].
  inversion H23; subst. exists y1, y, l'. auto.
Qed.

Lemma mpar_comp_eta1_commute δ (Hdc : delta_closed δ) t t1 t2 :
  mpar_comp δ t t1 ->
  eta1 t t2 ->
  exists t3, eta_star t1 t3 /\ mpar_comp δ t2 t3.
Proof.
  intros Hc. revert t2.
  induction Hc using mpar_comp_ind_all; intros t2 He.
  - (* mpc_box *) inversion He.
  - (* mpc_rel *) inversion He.
  - (* mpc_sort *) inversion He.
  - (* mpc_prod *)
    inversion He as [| | ρ' d' c' A0 A0' B0 HA0 | ρ' d' c' A0 B0 B0' HB0 | | | | | | | | | | |]; subst.
    + destruct (IHHc1 _ HA0) as [A3 [HeA HcA]].
      exists (mProd ρ d c A3 B'). split; [apply eta_star_prod; [exact HeA | constructor] | constructor; assumption].
    + destruct (IHHc2 _ HB0) as [B3 [HeB HcB]].
      exists (mProd ρ d c A' B3). split; [apply eta_star_prod; [constructor | exact HeB] | constructor; assumption].
  - (* mpc_lam *)
    inversion He as [ρ' f' Heq1 | | | | ρ' t0 t0' Ht0 | | | | | | | | | |]; subst.
    + (* Overlap 1: eta1_root on mLam ρ (mApp ρ (mren S f') (mRel 0)) *)
      inversion Hc as [| | | | | | ρ'' f1 f1' u1 u1' Hcf Hcu | | | | | | | | ρ'' b1 b1' u1 u1' Hcb Hcu | | | | |]; subst.
      * (* mpc_app *)
        inversion Hcu; subst.
        destruct (mpar_comp_shift_up_inv δ Hdc 0 _ _ Hcf) as [f0 [-> Hf0]].
        exists f0. split; [apply eta_star_step; constructor | exact Hf0].
      * (* mpc_beta: mren S t2 = mLam ρ b1 *)
        match goal with
        | Hlam : mLam _ _ = mren S ?x |- _ =>
            destruct x; cbn in Hlam; try discriminate; injection Hlam as Hρ Hb; subst
        | Hlam : mren S ?x = mLam _ _ |- _ =>
            destruct x; cbn in Hlam; try discriminate; injection Hlam as Hρ Hb; subst
        end.
        inversion Hcu; subst.
        match goal with Hcb0 : mpar_comp δ (mren (upren S) ?x) b1' |- _ =>
          assert (Hcb' : mpar_comp δ (mren (shift_up 1) x) b1')
            by (rewrite (mren_ext (shift_up 1) (upren S) x (shift_up_S 0)); exact Hcb0);
          destruct (mpar_comp_shift_up_inv δ Hdc 1 x b1' Hcb') as [b0 [-> Hb0]]
        end.
        rewrite (mren_ext (shift_up 1) (upren S) b0 (shift_up_S 0)).
        rewrite msubst1_rel0_up.
        eexists. split; [constructor | constructor; exact Hb0].
    + destruct (IHHc _ Ht0) as [t3 [Het Hct]].
      exists (mLam ρ t3). split; [apply eta_star_lam; exact Het | constructor; exact Hct].
  - (* mpc_lamS *)
    inversion He as [| ρ' f' Heq1 | | | | ρ' t0 t0' Ht0 | | | | | | | | |]; subst.
    + (* Overlap 2: eta1_rootS on mLamS ρ (mAppS ρ f') *)
      inversion Hc as [| | | | | | | ρ'' f1 f1' Hcf | | | | | | | | ρ'' b1 b1' Hcb | | | |]; subst.
      * exists f1'. split; [apply eta_star_step; constructor | exact Hcf].
      * eexists. split; [constructor | constructor; exact Hcb].
    + destruct (IHHc _ Ht0) as [t3 [Het Hct]].
      exists (mLamS ρ t3). split; [apply eta_star_lamS; exact Het | constructor; exact Hct].
  - (* mpc_app *)
    inversion He as [| | | | | | ρ' f0 f0' u0 Hf0 | ρ' f0 u0 u0' Hu0 | | | | | | |]; subst.
    + destruct (IHHc1 _ Hf0) as [f3 [Hef Hcf]].
      exists (mApp ρ f3 u'). split; [apply eta_star_app; [exact Hef | constructor] | constructor; assumption].
    + destruct (IHHc2 _ Hu0) as [u3 [Heu Hcu]].
      exists (mApp ρ f' u3). split; [apply eta_star_app; [constructor | exact Heu] | constructor; assumption].
  - (* mpc_appS *)
    inversion He as [| | | | | | | | ρ' f0 f0' Hf0 | | | | | |]; subst.
    destruct (IHHc _ Hf0) as [f3 [Hef Hcf]].
    exists (mAppS ρ f3). split; [apply eta_star_appS; exact Hef | constructor; exact Hcf].
  - (* mpc_const *) inversion He.
  - (* mpc_ind *)
    inversion He as [| | | | | | | | | ind' l1 x x' l2 Hx | | | | |]; subst.
    destruct (Forall2_app_inv_l_split H) as [y1 [y [y2 [-> [Hy1 [[Hxy IHxy] Hy2]]]]]].
    destruct (IHxy _ Hx) as [y3 [Hey Hcy]].
    exists (mInd ind (y1 ++ y3 :: y2)). split.
    + apply eta_star_ind, Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; constructor |].
      constructor; [exact Hey | apply Forall2_refl_gen, Forall_forall; intros; constructor].
    + constructor. apply Forall2_app; [eapply Forall2_impl_gen; [exact Hy1 | intros ? ? [? _]; assumption] |].
      constructor; [exact Hcy | eapply Forall2_impl_gen; [exact Hy2 | intros ? ? [? _]; assumption]].
  - (* mpc_construct *)
    inversion He as [| | | | | | | | | | ind' k' l1 x x' l2 Hx | | | |]; subst.
    destruct (Forall2_app_inv_l_split H) as [y1 [y [y2 [-> [Hy1 [[Hxy IHxy] Hy2]]]]]].
    destruct (IHxy _ Hx) as [y3 [Hey Hcy]].
    exists (mConstruct ind k (y1 ++ y3 :: y2)). split.
    + apply eta_star_construct, Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; constructor |].
      constructor; [exact Hey | apply Forall2_refl_gen, Forall_forall; intros; constructor].
    + constructor. apply Forall2_app; [eapply Forall2_impl_gen; [exact Hy1 | intros ? ? [? _]; assumption] |].
      constructor; [exact Hcy | eapply Forall2_impl_gen; [exact Hy2 | intros ? ? [? _]; assumption]].
  - (* mpc_case *)
    inversion He as [| | | | | | | | | | | ind' npar' c0 c0' brs0 Hc0 | ind' npar' c0 l1 k b b' l2 Hb | |]; subst.
    + destruct (IHHc _ Hc0) as [c3 [Hec Hcc]].
      exists (mCase ind npar c3 brs'). split.
      * apply eta_star_case; [exact Hec |].
        apply Forall2_refl_gen, Forall_forall; intros; split; [reflexivity | constructor].
      * constructor; [exact Hcc | eapply Forall2_impl_gen; [exact H | intros ? ? [? [? _]]; auto]].
    + destruct (Forall2_app_inv_l_split H) as [y1 [[k' y] [y2 [-> [Hy1 [[Hk [Hxy IHxy]] Hy2]]]]]].
      cbn in Hk, Hxy, IHxy. subst k'.
      destruct (IHxy _ Hb) as [y3 [Hey Hcy]].
      exists (mCase ind npar c' (y1 ++ (k, y3) :: y2)). split.
      * apply eta_star_case; [constructor |].
        apply Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; split; [reflexivity | constructor] |].
        constructor; [split; [reflexivity | exact Hey] | apply Forall2_refl_gen, Forall_forall; intros; split; [reflexivity | constructor]].
      * constructor; [exact Hc |].
        apply Forall2_app; [eapply Forall2_impl_gen; [exact Hy1 | intros ? ? [? [? _]]; auto] |].
        constructor; [split; [reflexivity | exact Hcy] | eapply Forall2_impl_gen; [exact Hy2 | intros ? ? [? [? _]]; auto]].
  - (* mpc_proj *)
    inversion He as [| | | | | | | | | | | | | p' c0 c0' Hc0 |]; subst.
    destruct (IHHc _ Hc0) as [c3 [Hec Hcc]].
    exists (mProj p c3). split; [apply eta_star_proj; exact Hec | constructor; exact Hcc].
  - (* mpc_fix *)
    inversion He as [| | | | | | | | | | | | | | l1 b b' l2 idx' Hb]; subst.
    destruct (Forall2_app_inv_l_split H) as [y1 [y [y2 [-> [Hy1 [[Hxy IHxy] Hy2]]]]]].
    destruct (IHxy _ Hb) as [y3 [Hey Hcy]].
    exists (mFix (y1 ++ y3 :: y2) idx). split.
    + apply eta_star_fix, Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; constructor |].
      constructor; [exact Hey | apply Forall2_refl_gen, Forall_forall; intros; constructor].
    + constructor. apply Forall2_app; [eapply Forall2_impl_gen; [exact Hy1 | intros ? ? [? _]; assumption] |].
      constructor; [exact Hcy | eapply Forall2_impl_gen; [exact Hy2 | intros ? ? [? _]; assumption]].
  - (* mpc_beta *)
    inversion He as [| | | | | | ρ' f0 f0' u0 Hf0 | ρ' f0 u0 u0' Hu0 | | | | | | |]; subst.
    + inversion Hf0 as [ρ'' f1 Heq1 | | | | ρ'' t0 t0' Ht0 | | | | | | | | | |]; subst.
      * (* Overlap 3: eta1_root on left of mpc_beta *)
        inversion Hc1 as [| | | | | | ρ3 f2 f2' u2 u2' Hcf Hcu | | | | | | | | ρ3 b2 b2' u2 u2' Hcb Hcu | | | | |]; subst.
        -- inversion Hcu; subst.
           destruct (mpar_comp_shift_up_inv δ Hdc 0 _ _ Hcf) as [f3 [-> Hf3]].
           rewrite (mren_ext (shift_up 0) S f3 shift_up_0).
           change (msubst1 u' (mApp ρ (mren S f3) (mRel 0))) with (mApp ρ (msubst1 u' (mren S f3)) u').
           rewrite msubst1_mren_S.
           exists (mApp ρ f3 u'). split; [constructor | constructor; assumption].
        -- match goal with
           | Hlam : mLam _ _ = mren S ?x |- _ =>
               destruct x; cbn in Hlam; try discriminate; injection Hlam as Hρ Hb; subst
           | Hlam : mren S ?x = mLam _ _ |- _ =>
               destruct x; cbn in Hlam; try discriminate; injection Hlam as Hρ Hb; subst
           end.
           inversion Hcu; subst.
           match goal with Hcb0 : mpar_comp δ (mren (upren S) ?x) b2' |- _ =>
             assert (Hcb' : mpar_comp δ (mren (shift_up 1) x) b2')
               by (rewrite (mren_ext (shift_up 1) (upren S) x (shift_up_S 0)); exact Hcb0);
             destruct (mpar_comp_shift_up_inv δ Hdc 1 x b2' Hcb') as [b0 [-> Hb0]]
           end.
           rewrite (mren_ext (shift_up 1) (upren S) b0 (shift_up_S 0)).
           rewrite msubst1_rel0_up.
           exists (msubst1 u' b0). split; [constructor | apply mpc_beta; assumption].
      * destruct (IHHc1 _ Ht0) as [t3 [Het Hct]].
        exists (msubst1 u' t3). split; [apply eta_star_msubst1; [constructor | exact Het] | apply mpc_beta; assumption].
    + destruct (IHHc2 _ Hu0) as [u3 [Heu Hcu]].
      exists (msubst1 u3 t'). split; [apply eta_star_msubst1; [exact Heu | constructor] | apply mpc_beta; assumption].
  - (* mpc_betaS *)
    inversion He as [| | | | | | | | ρ' f0 f0' Hf0 | | | | | |]; subst.
    inversion Hf0 as [| ρ'' f1 | | | | ρ'' t0 t0' Ht0 | | | | | | | | |]; subst.
    + (* Overlap 4: eta1_rootS on left of mpc_betaS *)
      inversion Hc as [| | | | | | | ρ3 f2 f2' Hcf | | | | | | | | ρ3 b2 b2' Hcb | | | |]; subst.
      * exists (mAppS ρ f2'). split; [constructor | constructor; exact Hcf].
      * eexists. split; [constructor | apply mpc_betaS; exact Hcb].
    + destruct (IHHc _ Ht0) as [t3 [Het Hct]].
      exists t3. split; [exact Het | apply mpc_betaS; exact Hct].
  - (* mpc_delta *) inversion He.
  - (* mpc_iota *)
    inversion He as [| | | | | | | | | | | ind' npar' c0 c0' brs0 Hc0 | ind' npar' c0 l1 k0 b b' l2 Hb | |]; subst.
    + inversion Hc0 as [| | | | | | | | | | ind'' k'' l1 x x' l2 Hx | | | |]; subst.
      destruct (Forall2_app_inv_l_split H) as [y1 [y [y2 [-> [Hy1 [[Hxy IHxy] Hy2]]]]]].
      destruct (IHxy _ Hx) as [y3 [Hey Hcy]].
      assert (Hargs_eta : Forall2 eta_star (y1 ++ y :: y2) (y1 ++ y3 :: y2)).
      { apply Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; constructor |].
        constructor; [exact Hey | apply Forall2_refl_gen, Forall_forall; intros; constructor]. }
      exists (msubst0 (List.rev (skipn npar (y1 ++ y3 :: y2))) (snd br')). split.
      * apply eta_star_msubst0; [apply Forall2_rev, Forall2_skipn, Hargs_eta | constructor].
      * eapply mpc_iota; [| eapply Forall2_impl_gen; [exact H0 | intros ? ? [? [? _]]; auto] | exact H1 |].
        -- apply Forall2_app; [eapply Forall2_impl_gen; [exact Hy1 | intros ? ? [? _]; assumption] |].
           constructor; [exact Hcy | eapply Forall2_impl_gen; [exact Hy2 | intros ? ? [? _]; assumption]].
        -- rewrite !length_app in H2 |- *; cbn in *; exact H2.
    + destruct (Forall2_app_inv_l_split H0) as [y1 [[k' y] [y2 [-> [Hy1 [[Hk [Hxy IHxy]] Hy2]]]]]].
      cbn in Hk, Hxy, IHxy. subst k'.
      destruct (IHxy _ Hb) as [y3 [Hey Hcy]].
      assert (Hbrs_eta : Forall2 (fun b1 b2 => fst b1 = fst b2 /\ eta_star (snd b1) (snd b2))
                           (y1 ++ (k0, y) :: y2) (y1 ++ (k0, y3) :: y2)).
      { apply Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; split; [reflexivity | constructor] |].
        constructor; [split; [reflexivity | exact Hey] | apply Forall2_refl_gen, Forall_forall; intros; split; [reflexivity | constructor]]. }
      destruct (Forall2_nth_error_l Hbrs_eta H1) as [br'' [Hbr'' [Hfst Hbe]]].
      exists (msubst0 (List.rev (skipn npar args')) (snd br'')). split.
      * apply eta_star_msubst0; [apply Forall2_refl_gen, Forall_forall; intros; constructor | exact Hbe].
      * eapply mpc_iota; [eapply Forall2_impl_gen; [exact H | intros ? ? [? _]; assumption] | | exact Hbr'' | rewrite <- Hfst; exact H2].
        apply Forall2_app; [eapply Forall2_impl_gen; [exact Hy1 | intros ? ? [? [? _]]; auto] |].
        constructor; [split; [reflexivity | exact Hcy] | eapply Forall2_impl_gen; [exact Hy2 | intros ? ? [? [? _]]; auto]].
  - (* mpc_proj_red *)
    inversion He as [| | | | | | | | | | | | | p' c0 c0' Hc0 |]; subst.
    inversion Hc0 as [| | | | | | | | | | ind' k' l1 x x' l2 Hx | | | |]; subst.
    destruct (Forall2_app_inv_l_split H) as [y1 [y [y2 [-> [Hy1 [[Hxy IHxy] Hy2]]]]]].
    destruct (IHxy _ Hx) as [y3 [Hey Hcy]].
    assert (Hargs_eta : Forall2 eta_star (y1 ++ y :: y2) (y1 ++ y3 :: y2)).
    { apply Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; constructor |].
      constructor; [exact Hey | apply Forall2_refl_gen, Forall_forall; intros; constructor]. }
    destruct (Forall2_nth_error_l Hargs_eta H0) as [arg'' [Harg'' Hae]].
    exists arg''. split; [exact Hae |].
    eapply mpc_proj_red; [| exact Harg''].
    apply Forall2_app; [eapply Forall2_impl_gen; [exact Hy1 | intros ? ? [? _]; assumption] |].
    constructor; [exact Hcy | eapply Forall2_impl_gen; [exact Hy2 | intros ? ? [? _]; assumption]].
  - (* mpc_fix_red *)
    inversion He as [| | | | | | | | | | | | | | l1 b0 b0' l2 idx' Hb]; subst.
    destruct (Forall2_app_inv_l_split H) as [y1 [y [y2 [-> [Hy1 [[Hxy IHxy] Hy2]]]]]].
    destruct (IHxy _ Hb) as [y3 [Hey Hcy]].
    assert (Hb_eta : Forall2 eta_star (y1 ++ y :: y2) (y1 ++ y3 :: y2)).
    { apply Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; constructor |].
      constructor; [exact Hey | apply Forall2_refl_gen, Forall_forall; intros; constructor]. }
    destruct (Forall2_nth_error_l Hb_eta H0) as [b'' [Hb'' Hbe]].
    exists (msubst0 (mfix_subst (y1 ++ y3 :: y2)) b''). split.
    + apply eta_star_msubst0; [apply eta_star_mfix_subst, Hb_eta | exact Hbe].
    + eapply mpc_fix_red; [| exact Hb''].
      apply Forall2_app; [eapply Forall2_impl_gen; [exact Hy1 | intros ? ? [? _]; assumption] |].
      constructor; [exact Hcy | eapply Forall2_impl_gen; [exact Hy2 | intros ? ? [? _]; assumption]].
Qed.

(** ** Abstract Hindley-Rosen Confluence Machinery *)

Section AbstractConfluence.
  Context {A : Type}.

  Definition star (R : A -> A -> Prop) := clos_refl_trans_1n A R.

  Lemma star_refl R x : star R x x.
  Proof. constructor. Qed.

  Lemma star_step R x y : R x y -> star R x y.
  Proof. intros H. econstructor; [exact H | constructor]. Qed.

  Lemma star_trans R x y z : star R x y -> star R y z -> star R x z.
  Proof. intros H1 H2. induction H1; [exact H2 | econstructor; [eassumption | apply IHclos_refl_trans_1n; exact H2]]. Qed.

  Definition diamond (R : A -> A -> Prop) : Prop :=
    forall x y z, R x y -> R x z -> exists w, R y w /\ R z w.

  Definition confluent (R : A -> A -> Prop) : Prop := diamond (star R).

  Definition commute (R S : A -> A -> Prop) : Prop :=
    forall x y z, R x y -> S x z -> exists w, S y w /\ R z w.

  Lemma commute_star_r R S :
    commute R S -> commute R (star S).
  Proof.
    intros Hc x y z Hxy Hxz. revert y Hxy.
    induction Hxz as [x | x x1 z Hx1 Hx1z IH]; intros y Hxy.
    - exists y. split; [constructor | exact Hxy].
    - destruct (Hc _ _ _ Hxy Hx1) as [w1 [Hyw1 Hx1w1]].
      destruct (IH _ Hx1w1) as [w [Hw1w Hzw]].
      exists w. split; [econstructor; eassumption | exact Hzw].
  Qed.

  Lemma commute_star_l R S :
    commute R S -> commute (star R) S.
  Proof.
    intros Hc x y z Hxy Hxz. revert z Hxz.
    induction Hxy as [x | x x1 y Hx1 Hx1y IH]; intros z Hxz.
    - exists z. split; [exact Hxz | constructor].
    - destruct (Hc _ _ _ Hx1 Hxz) as [w1 [Hx1w1 Hzw1]].
      destruct (IH _ Hx1w1) as [w [Hyw Hw1w]].
      exists w. split; [exact Hyw | econstructor; eassumption].
  Qed.

  Lemma diamond_confluent R : diamond R -> confluent R.
  Proof.
    intros Hd. apply commute_star_l, commute_star_r. exact Hd.
  Qed.

  Lemma sub_diamond_confluent R :
    (forall x y z, R x y -> R x z -> exists w, (y = w \/ R y w) /\ (z = w \/ R z w)) ->
    confluent R.
  Proof.
    intros Hsd.
    set (R0 := fun x y => x = y \/ R x y).
    assert (Hd : diamond R0).
    { intros x y z [<- | Hxy] [<- | Hxz].
      - exists x; split; left; reflexivity.
      - exists z; split; [right; exact Hxz | left; reflexivity].
      - exists y; split; [left; reflexivity | right; exact Hxy].
      - exact (Hsd _ _ _ Hxy Hxz). }
    assert (H1 : forall x y, star R x y -> star R0 x y).
    { induction 1; [constructor | econstructor; [right; eassumption | exact IHclos_refl_trans_1n]]. }
    assert (H2 : forall x y, star R0 x y -> star R x y).
    { induction 1 as [x | x y z [<- | Hxy] Hyz IH]; [constructor | exact IH | econstructor; eassumption]. }
    intros x y z Hxy Hxz.
    destruct (diamond_confluent R0 Hd _ _ _ (H1 _ _ Hxy) (H1 _ _ Hxz)) as [w [Hyw Hzw]].
    exists w; split; apply H2; assumption.
  Qed.

  Definition runion (R S : A -> A -> Prop) : A -> A -> Prop := fun x y => R x y \/ S x y.

  Lemma hindley_rosen R S :
    confluent R ->
    confluent S ->
    commute (star R) (star S) ->
    confluent (runion R S).
  Proof.
    intros HR HS Hcom.
    set (U := runion (star R) (star S)).
    assert (Hd : diamond U).
    { intros x y z [Hxy | Hxy] [Hxz | Hxz].
      - destruct (HR _ _ _ Hxy Hxz) as [w [? ?]]. exists w; split; left; assumption.
      - destruct (Hcom _ _ _ Hxy Hxz) as [w [? ?]]. exists w; split; [right | left]; assumption.
      - destruct (Hcom _ _ _ Hxz Hxy) as [w [? ?]]. exists w; split; [left | right]; assumption.
      - destruct (HS _ _ _ Hxy Hxz) as [w [? ?]]. exists w; split; right; assumption. }
    assert (H1 : forall x y, star (runion R S) x y -> star U x y).
    { induction 1 as [x | x y z [Hxy | Hxy] Hyz IH]; [constructor | |];
        econstructor; [left; apply star_step; exact Hxy | exact IH | right; apply star_step; exact Hxy | exact IH]. }
    assert (H2 : forall x y, star U x y -> star (runion R S) x y).
    { induction 1 as [x | x y z [Hxy | Hxy] Hyz IH]; [constructor | |];
        eapply star_trans; [| exact IH | | exact IH].
      - clear IH Hyz. induction Hxy; [constructor | econstructor; [left; eassumption | exact IHHxy]].
      - clear IH Hyz. induction Hxy; [constructor | econstructor; [right; eassumption | exact IHHxy]]. }
    intros x y z Hxy Hxz.
    destruct (diamond_confluent U Hd _ _ _ (H1 _ _ Hxy) (H1 _ _ Hxz)) as [w [Hyw Hzw]].
    exists w; split; apply H2; assumption.
  Qed.

End AbstractConfluence.

(** ** Full Multiplicity-Preserving Reduction ([mred]) & Joinability ([mjoin]) *)

Definition mstep (δ : delta_env) : mterm -> mterm -> Prop :=
  runion (mpar_comp δ) eta1.

Definition mred (δ : delta_env) : mterm -> mterm -> Prop :=
  star (mstep δ).

Definition mjoin (δ : delta_env) (t u : mterm) : Prop :=
  exists w, mred δ t w /\ mred δ u w.

Lemma mpar_comp_confluent δ (Hdc : delta_closed δ) : confluent (mpar_comp δ).
Proof. apply diamond_confluent. exact (mpar_comp_diamond δ Hdc). Qed.

Lemma eta1_confluent : confluent eta1.
Proof. apply sub_diamond_confluent. exact eta1_sub_diamond. Qed.

Lemma mpar_comp_eta_star_commute δ (Hdc : delta_closed δ) :
  commute (star (mpar_comp δ)) (star eta1).
Proof.
  assert (H1 : commute (mpar_comp δ) (star eta1)).
  { intros x y z Hxy Hxz. revert y Hxy.
    induction Hxz as [x | x x1 z Hx1 Hx1z IH]; intros y Hxy.
    - exists y. split; [constructor | exact Hxy].
    - destruct (mpar_comp_eta1_commute δ Hdc _ _ _ Hxy Hx1) as [w1 [Hyw1 Hx1w1]].
      destruct (IH _ Hx1w1) as [w [Hw1w Hzw]].
      exists w. split; [eapply star_trans; eassumption | exact Hzw]. }
  apply commute_star_l. exact H1.
Qed.

Theorem mred_confluent δ (Hdc : delta_closed δ) : confluent (mstep δ).
Proof.
  apply hindley_rosen.
  - exact (mpar_comp_confluent δ Hdc).
  - exact eta1_confluent.
  - exact (mpar_comp_eta_star_commute δ Hdc).
Qed.

Lemma mred_refl δ t : mred δ t t.
Proof. constructor. Qed.

Lemma mred_trans δ t u v : mred δ t u -> mred δ u v -> mred δ t v.
Proof. apply star_trans. Qed.

Lemma mred_of_mpar_comp δ t u : mpar_comp δ t u -> mred δ t u.
Proof. intros H. apply star_step; left; exact H. Qed.

Lemma mred_of_eta1 δ t u : eta1 t u -> mred δ t u.
Proof. intros H. apply star_step; right; exact H. Qed.

Lemma mred_ren δ (Hdc : delta_closed δ) ξ t u :
  mred δ t u -> mred δ (mren ξ t) (mren ξ u).
Proof.
  induction 1 as [t | t t1 u [H | H] Ht1u IH]; [constructor | |].
  - econstructor; [left; exact (mpar_comp_ren δ Hdc ξ _ _ H) | exact IH].
  - econstructor; [right; exact (eta1_ren ξ _ _ H) | exact IH].
Qed.

Lemma mred_prod δ ρ d c A A' B B' :
  mred δ A A' -> mred δ B B' ->
  mred δ (mProd ρ d c A B) (mProd ρ d c A' B').
Proof.
  intros HA HB. eapply mred_trans.
  - induction HA as [A | A A1 A' [H | H] _ IH]; [constructor | |].
    + econstructor; [left; constructor; [exact H | apply mpar_comp_refl] | exact IH].
    + econstructor; [right; apply eta1_prod_l; exact H | exact IH].
  - induction HB as [B | B B1 B' [H | H] _ IH]; [constructor | |].
    + econstructor; [left; constructor; [apply mpar_comp_refl | exact H] | exact IH].
    + econstructor; [right; apply eta1_prod_r; exact H | exact IH].
Qed.

Lemma mred_lam δ ρ t t' : mred δ t t' -> mred δ (mLam ρ t) (mLam ρ t').
Proof.
  induction 1 as [t | t t1 t' [H | H] _ IH]; [constructor | |].
  - econstructor; [left; constructor; exact H | exact IH].
  - econstructor; [right; apply eta1_lam; exact H | exact IH].
Qed.

Lemma mred_lamS δ ρ t t' : mred δ t t' -> mred δ (mLamS ρ t) (mLamS ρ t').
Proof.
  induction 1 as [t | t t1 t' [H | H] _ IH]; [constructor | |].
  - econstructor; [left; constructor; exact H | exact IH].
  - econstructor; [right; apply eta1_lamS; exact H | exact IH].
Qed.

Lemma mred_app δ ρ f f' u u' :
  mred δ f f' -> mred δ u u' ->
  mred δ (mApp ρ f u) (mApp ρ f' u').
Proof.
  intros Hf Hu. eapply mred_trans.
  - induction Hf as [f | f f1 f' [H | H] _ IH]; [constructor | |].
    + econstructor; [left; constructor; [exact H | apply mpar_comp_refl] | exact IH].
    + econstructor; [right; apply eta1_app_l; exact H | exact IH].
  - induction Hu as [u | u u1 u' [H | H] _ IH]; [constructor | |].
    + econstructor; [left; constructor; [apply mpar_comp_refl | exact H] | exact IH].
    + econstructor; [right; apply eta1_app_r; exact H | exact IH].
Qed.

Lemma mred_appS δ ρ f f' : mred δ f f' -> mred δ (mAppS ρ f) (mAppS ρ f').
Proof.
  induction 1 as [f | f f1 f' [H | H] _ IH]; [constructor | |].
  - econstructor; [left; constructor; exact H | exact IH].
  - econstructor; [right; apply eta1_appS; exact H | exact IH].
Qed.

Lemma mred_ind δ ind args args' :
  Forall2 (mred δ) args args' ->
  mred δ (mInd ind args) (mInd ind args').
Proof.
  intros H.
  assert (Hgen : forall l1, mred δ (mInd ind (l1 ++ args)) (mInd ind (l1 ++ args'))).
  { induction H; intros l1; [constructor |].
    eapply mred_trans.
    - induction H as [x | x x1 y [H | H] _ IH]; [constructor | |].
      + econstructor; [left; constructor | exact IH].
        apply Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; apply mpar_comp_refl |].
        constructor; [exact H | apply Forall2_refl_gen, Forall_forall; intros; apply mpar_comp_refl].
      + econstructor; [right; apply eta1_ind_arg; exact H | exact IH].
    - replace (l1 ++ y :: l) with ((l1 ++ [y]) ++ l) by (rewrite <- app_assoc; reflexivity).
      replace (l1 ++ y :: l') with ((l1 ++ [y]) ++ l') by (rewrite <- app_assoc; reflexivity).
      apply IHForall2. }
  exact (Hgen []).
Qed.

Lemma mred_construct δ ind k args args' :
  Forall2 (mred δ) args args' ->
  mred δ (mConstruct ind k args) (mConstruct ind k args').
Proof.
  intros H.
  assert (Hgen : forall l1, mred δ (mConstruct ind k (l1 ++ args)) (mConstruct ind k (l1 ++ args'))).
  { induction H; intros l1; [constructor |].
    eapply mred_trans.
    - induction H as [x | x x1 y [H | H] _ IH]; [constructor | |].
      + econstructor; [left; constructor | exact IH].
        apply Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; apply mpar_comp_refl |].
        constructor; [exact H | apply Forall2_refl_gen, Forall_forall; intros; apply mpar_comp_refl].
      + econstructor; [right; apply eta1_construct; exact H | exact IH].
    - replace (l1 ++ y :: l) with ((l1 ++ [y]) ++ l) by (rewrite <- app_assoc; reflexivity).
      replace (l1 ++ y :: l') with ((l1 ++ [y]) ++ l') by (rewrite <- app_assoc; reflexivity).
      apply IHForall2. }
  exact (Hgen []).
Qed.

Lemma mred_case δ ind npar c c' brs brs' :
  mred δ c c' ->
  Forall2 (fun b b' => fst b = fst b' /\ mred δ (snd b) (snd b')) brs brs' ->
  mred δ (mCase ind npar c brs) (mCase ind npar c' brs').
Proof.
  intros Hc Hbrs. eapply mred_trans.
  - induction Hc as [c | c c1 c' [H | H] _ IH]; [constructor | |].
    + econstructor; [left; constructor; [exact H | apply Forall2_refl_gen, Forall_forall; intros; split; [reflexivity | apply mpar_comp_refl]] | exact IH].
    + econstructor; [right; apply eta1_case_c; exact H | exact IH].
  - assert (Hgen : forall l1, mred δ (mCase ind npar c' (l1 ++ brs)) (mCase ind npar c' (l1 ++ brs'))).
    { induction Hbrs as [| [k1 b1] [k2 b2] l l' [Hk Hb] Hrest IH]; intros l1; cbn in *; [constructor |].
      subst k2. eapply mred_trans.
      - induction Hb as [b | b b1' b2 [H | H] _ IHb]; [constructor | |].
        + econstructor; [left; constructor; [apply mpar_comp_refl |] | exact IHb].
          apply Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; split; [reflexivity | apply mpar_comp_refl] |].
          constructor; [split; [reflexivity | exact H] | apply Forall2_refl_gen, Forall_forall; intros; split; [reflexivity | apply mpar_comp_refl]].
        + econstructor; [right; apply eta1_case_br; exact H | exact IHb].
      - replace (l1 ++ (k1, b2) :: l) with ((l1 ++ [(k1, b2)]) ++ l) by (rewrite <- app_assoc; reflexivity).
        replace (l1 ++ (k1, b2) :: l') with ((l1 ++ [(k1, b2)]) ++ l') by (rewrite <- app_assoc; reflexivity).
        apply IH. }
    exact (Hgen []).
Qed.

Lemma mred_proj δ p c c' : mred δ c c' -> mred δ (mProj p c) (mProj p c').
Proof.
  induction 1 as [c | c c1 c' [H | H] _ IH]; [constructor | |].
  - econstructor; [left; constructor; exact H | exact IH].
  - econstructor; [right; apply eta1_proj; exact H | exact IH].
Qed.

Lemma mred_fix δ bodies bodies' idx :
  Forall2 (mred δ) bodies bodies' ->
  mred δ (mFix bodies idx) (mFix bodies' idx).
Proof.
  intros H.
  assert (Hgen : forall l1, mred δ (mFix (l1 ++ bodies) idx) (mFix (l1 ++ bodies') idx)).
  { induction H; intros l1; [constructor |].
    eapply mred_trans.
    - induction H as [x | x x1 y [H | H] _ IH]; [constructor | |].
      + econstructor; [left; constructor | exact IH].
        apply Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; apply mpar_comp_refl |].
        constructor; [exact H | apply Forall2_refl_gen, Forall_forall; intros; apply mpar_comp_refl].
      + econstructor; [right; apply eta1_fix; exact H | exact IH].
    - replace (l1 ++ y :: l) with ((l1 ++ [y]) ++ l) by (rewrite <- app_assoc; reflexivity).
      replace (l1 ++ y :: l') with ((l1 ++ [y]) ++ l') by (rewrite <- app_assoc; reflexivity).
      apply IHForall2. }
  exact (Hgen []).
Qed.

Lemma mred_subst δ (Hdc : delta_closed δ) σ1 σ2 t t' :
  (forall n, mred δ (σ1 n) (σ2 n)) ->
  mred δ t t' ->
  mred δ (msubst_fn σ1 t) (msubst_fn σ2 t').
Proof.
  intros Hσ H. eapply mred_trans with (u := msubst_fn σ2 t).
  - clear H t'. revert σ1 σ2 Hσ.
    induction t using mterm_ind_all; intros σ1 σ2 Hσ; cbn; try constructor.
    + apply Hσ.
    + apply mred_prod; [auto | apply IHt2; intros [| n]; [constructor | apply mred_ren; auto]].
    + apply mred_lam, IHt; intros [| n]; [constructor | apply mred_ren; auto].
    + apply mred_lamS; auto.
    + apply mred_app; auto.
    + apply mred_appS; auto.
    + apply mred_ind. induction H; cbn; constructor; auto.
    + apply mred_construct. induction H; cbn; constructor; auto.
    + apply mred_case; [auto |].
      induction H; cbn; constructor; [| exact IHForall].
      split; [reflexivity |]. apply H.
      intros n. unfold up_sub_k. destruct (Nat.ltb n (fst x)); [constructor | apply mred_ren; auto].
    + apply mred_proj; auto.
    + apply mred_fix. generalize #|bodies| as k. intros k.
      induction H; cbn; constructor; [| exact IHForall].
      apply H. intros n. unfold up_sub_k. destruct (Nat.ltb n k); [constructor | apply mred_ren; auto].
  - induction H as [t | t t1 t' [H | H] _ IH]; [constructor | |].
    + econstructor; [left; apply mpar_comp_subst; [exact Hdc | intros; apply mpar_comp_refl | exact H] | exact IH].
    + econstructor; [right; apply eta1_subst_r; exact H | exact IH].
Qed.

(** Equivalence & congruence properties of [mjoin]. *)

Lemma mjoin_refl δ t : mjoin δ t t.
Proof. exists t; split; constructor. Qed.

Lemma mjoin_sym δ t u : mjoin δ t u -> mjoin δ u t.
Proof. intros [w [H1 H2]]; exists w; split; assumption. Qed.

Lemma mjoin_trans δ (Hdc : delta_closed δ) t u v :
  mjoin δ t u -> mjoin δ u v -> mjoin δ t v.
Proof.
  intros [w1 [H1 H2]] [w2 [H3 H4]].
  destruct (mred_confluent δ Hdc _ _ _ H2 H3) as [w [Hw1 Hw2]].
  exists w; split; eapply mred_trans; eassumption.
Qed.

Lemma mjoin_of_mred δ t u : mred δ t u -> mjoin δ t u.
Proof. intros H; exists u; split; [exact H | constructor]. Qed.

Lemma mjoin_prod δ ρ d c A A' B B' :
  mjoin δ A A' -> mjoin δ B B' ->
  mjoin δ (mProd ρ d c A B) (mProd ρ d c A' B').
Proof.
  intros [wA [HA1 HA2]] [wB [HB1 HB2]].
  exists (mProd ρ d c wA wB); split; apply mred_prod; assumption.
Qed.

Lemma mjoin_lam δ ρ t t' : mjoin δ t t' -> mjoin δ (mLam ρ t) (mLam ρ t').
Proof. intros [w [H1 H2]]; exists (mLam ρ w); split; apply mred_lam; assumption. Qed.

Lemma mjoin_lamS δ ρ t t' : mjoin δ t t' -> mjoin δ (mLamS ρ t) (mLamS ρ t').
Proof. intros [w [H1 H2]]; exists (mLamS ρ w); split; apply mred_lamS; assumption. Qed.

Lemma mjoin_app δ ρ f f' u u' :
  mjoin δ f f' -> mjoin δ u u' ->
  mjoin δ (mApp ρ f u) (mApp ρ f' u').
Proof.
  intros [wf [Hf1 Hf2]] [wu [Hu1 Hu2]].
  exists (mApp ρ wf wu); split; apply mred_app; assumption.
Qed.

Lemma mjoin_appS δ ρ f f' : mjoin δ f f' -> mjoin δ (mAppS ρ f) (mAppS ρ f').
Proof. intros [wf [Hf1 Hf2]]; exists (mAppS ρ wf); split; apply mred_appS; assumption. Qed.

Lemma mjoin_ind δ ind args args' :
  Forall2 (mjoin δ) args args' ->
  mjoin δ (mInd ind args) (mInd ind args').
Proof.
  intros H.
  assert (Hex : exists ws, Forall2 (mred δ) args ws /\ Forall2 (mred δ) args' ws).
  { induction H as [| x y l l' [w [Hx Hy]] _ [ws [Hl Hl']]].
    - exists []; split; constructor.
    - exists (w :: ws); split; constructor; assumption. }
  destruct Hex as [ws [H1 H2]].
  exists (mInd ind ws); split; apply mred_ind; assumption.
Qed.

Lemma mjoin_construct δ ind k args args' :
  Forall2 (mjoin δ) args args' ->
  mjoin δ (mConstruct ind k args) (mConstruct ind k args').
Proof.
  intros H.
  assert (Hex : exists ws, Forall2 (mred δ) args ws /\ Forall2 (mred δ) args' ws).
  { induction H as [| x y l l' [w [Hx Hy]] _ [ws [Hl Hl']]].
    - exists []; split; constructor.
    - exists (w :: ws); split; constructor; assumption. }
  destruct Hex as [ws [H1 H2]].
  exists (mConstruct ind k ws); split; apply mred_construct; assumption.
Qed.

Lemma mjoin_proj δ p c c' : mjoin δ c c' -> mjoin δ (mProj p c) (mProj p c').
Proof. intros [w [H1 H2]]; exists (mProj p w); split; apply mred_proj; assumption. Qed.

Lemma mjoin_case δ ind npar c c' brs brs' :
  mjoin δ c c' ->
  Forall2 (fun b1 b2 => fst b1 = fst b2 /\ mjoin δ (snd b1) (snd b2)) brs brs' ->
  mjoin δ (mCase ind npar c brs) (mCase ind npar c' brs').
Proof.
  intros [wc [Hc1 Hc2]] Hbrs.
  assert (Hex : exists wbrs,
    Forall2 (fun b1 b2 => fst b1 = fst b2 /\ mred δ (snd b1) (snd b2)) brs wbrs /\
    Forall2 (fun b1 b2 => fst b1 = fst b2 /\ mred δ (snd b1) (snd b2)) brs' wbrs).
  { induction Hbrs as [| [k1 b1] [k2 b2] l1 l2 [Hk [wb [Hb1 Hb2]]] _ [ws [Hl1 Hl2]]]; cbn in *.
    - exists []; split; constructor.
    - subst k2. exists ((k1, wb) :: ws); split; constructor; auto. }
  destruct Hex as [wbrs [Hb1 Hb2]].
  exists (mCase ind npar wc wbrs); split; apply mred_case; assumption.
Qed.

(** ** Head Stability & Deep Injectivity for [mProd] and [mInd] *)

Lemma mstep_mSort_inv δ f w :
  mstep δ (mSort f) w -> w = mSort f.
Proof.
  intros [H | H]; inversion H; reflexivity.
Qed.

Lemma mred_mSort_inv δ f w :
  mred δ (mSort f) w -> w = mSort f.
Proof.
  intros H. remember (mSort f) as t eqn:Heq.
  induction H as [t | t t1 w Hstep Hrest IH]; subst.
  - reflexivity.
  - pose proof (mstep_mSort_inv δ f t1 Hstep) as ->.
    exact (IH eq_refl).
Qed.

Lemma mjoin_mSort_inv δ f1 f2 :
  mjoin δ (mSort f1) (mSort f2) ->
  f1 = f2.
Proof.
  intros [w [H1 H2]].
  pose proof (mred_mSort_inv δ _ _ H1) as Heq1.
  pose proof (mred_mSort_inv δ _ _ H2) as Heq2.
  rewrite Heq1 in Heq2. injection Heq2 as ->. reflexivity.
Qed.

Lemma mstep_mProd_inv δ ρ d c A B w :
  mstep δ (mProd ρ d c A B) w ->
  exists A' B', w = mProd ρ d c A' B' /\ mred δ A A' /\ mred δ B B'.
Proof.
  intros [H | H]; inversion H; subst.
  - exists A', B'; repeat split; apply mred_of_mpar_comp; assumption.
  - exists A', B; repeat split; [apply mred_of_eta1; assumption | constructor].
  - exists A, B'; repeat split; [constructor | apply mred_of_eta1; assumption].
Qed.

Lemma mred_mProd_inv δ ρ d c A B w :
  mred δ (mProd ρ d c A B) w ->
  exists A' B', w = mProd ρ d c A' B' /\ mred δ A A' /\ mred δ B B'.
Proof.
  intros H. remember (mProd ρ d c A B) as t eqn:Heq.
  revert A B Heq.
  induction H as [t | t t1 w Hstep Hrest IH]; intros A B ->.
  - exists A, B; repeat split; constructor.
  - destruct (mstep_mProd_inv δ ρ d c A B t1 Hstep) as [A1 [B1 [-> [HA1 HB1]]]].
    destruct (IH A1 B1 eq_refl) as [A' [B' [-> [HA' HB']]]].
    exists A', B'; repeat split; eapply mred_trans; eassumption.
Qed.

Lemma mstep_mInd_inv δ ind args w :
  mstep δ (mInd ind args) w ->
  exists args', w = mInd ind args' /\ Forall2 (mred δ) args args'.
Proof.
  intros [H | H]; inversion H; subst.
  - exists args'; split; [reflexivity | eapply Forall2_impl_gen; [eassumption | intros; apply mred_of_mpar_comp; assumption]].
  - exists (l1 ++ x' :: l2); split; [reflexivity |].
    apply Forall2_app; [apply Forall2_refl_gen, Forall_forall; intros; constructor |].
    constructor; [apply mred_of_eta1; assumption | apply Forall2_refl_gen, Forall_forall; intros; constructor].
Qed.

Lemma Forall2_mred_trans δ l1 l2 l3 :
  Forall2 (mred δ) l1 l2 -> Forall2 (mred δ) l2 l3 -> Forall2 (mred δ) l1 l3.
Proof.
  intros H1. revert l3. induction H1; intros l3 H2; inversion H2; subst; constructor; [eapply mred_trans; eassumption | auto].
Qed.

Lemma mred_mInd_inv δ ind args w :
  mred δ (mInd ind args) w ->
  exists args', w = mInd ind args' /\ Forall2 (mred δ) args args'.
Proof.
  intros H. remember (mInd ind args) as t eqn:Heq.
  revert args Heq.
  induction H as [t | t t1 w Hstep Hrest IH]; intros args ->.
  - exists args; split; [reflexivity | apply Forall2_refl_gen, Forall_forall; intros; constructor].
  - destruct (mstep_mInd_inv δ ind args t1 Hstep) as [args1 [-> Hargs1]].
    destruct (IH args1 eq_refl) as [args' [-> Hargs']].
    exists args'; split; [reflexivity | eapply Forall2_mred_trans; eassumption].
Qed.

Lemma mjoin_mProd_inv δ ρ1 d1 c1 A1 B1 ρ2 d2 c2 A2 B2 :
  mjoin δ (mProd ρ1 d1 c1 A1 B1) (mProd ρ2 d2 c2 A2 B2) ->
  ρ1 = ρ2 /\ d1 = d2 /\ c1 = c2.
Proof.
  intros [w [H1 H2]].
  destruct (mred_mProd_inv δ _ _ _ _ _ _ H1) as [A1' [B1' [Heq1 _]]].
  destruct (mred_mProd_inv δ _ _ _ _ _ _ H2) as [A2' [B2' [Heq2 _]]].
  rewrite Heq1 in Heq2. injection Heq2 as -> -> -> _ _. auto.
Qed.

Lemma mjoin_mInd_inv δ ind1 args1 ind2 args2 :
  mjoin δ (mInd ind1 args1) (mInd ind2 args2) ->
  ind1 = ind2 /\ Forall2 (mjoin δ) args1 args2.
Proof.
  intros [w [H1 H2]].
  destruct (mred_mInd_inv δ _ _ _ H1) as [args1' [Heq1 Hr1]].
  destruct (mred_mInd_inv δ _ _ _ H2) as [args2' [Heq2 Hr2]].
  rewrite Heq1 in Heq2. injection Heq2 as -> ->.
  split; [reflexivity |].
  clear Heq1 H1 H2. revert args2 Hr2.
  induction Hr1; intros args2 Hr2; inversion Hr2; subst; constructor; [exists y; split; assumption | auto].
Qed.



(** ** Part 3: Multiplicity-Preserving, SProp-Erasing Translation ([merase]) & Soundness of [qconv0] *)

Definition is_sprop_ind (Σ : global_env_ext) (ind : inductive) : bool :=
  match lookup_env Σ.1 ind.(inductive_mind) with
  | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl => Sort.is_sprop idecl.(ind_sort)
      | None => false
      end
  | _ => false
  end.

Lemma is_sprop_ind_declared {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {ps : PositivityStable}
    {Σ : global_env_ext} {ind mdecl idecl} :
  wf Σ ->
  declared_inductive Σ ind mdecl idecl ->
  is_sprop_ind Σ ind = Sort.is_sprop idecl.(ind_sort).
Proof.
  intros wfΣ Hdecl.
  unfold is_sprop_ind.
  destruct Hdecl as [Hmind Hbody].
  assert (Hgen : lookup_env Σ.1 ind.(inductive_mind) = Some (InductiveDecl mdecl)).
  { unshelve eapply declared_minductive_to_gen in Hmind; tea. }
  rewrite Hgen, Hbody. reflexivity.
Qed.

(** Branch-context let-expansion and SProp erasure for [qCase]:
    given erased parameter terms [params] (in forward parameter order), a branch
    context [bctx] (in de Bruijn head-first order), and starting assumption
    index [n], produces the [#|bctx|]-element substitution list mapping:
    - SProp assumptions and SProp let-bindings to [mBox],
    - non-SProp assumptions to [mRel n], [mRel (S n)], ...,
    - non-SProp let-bindings to their let-expanded erased body with parameter
      references shifted by [qcontext_assumptions bctx + n] and out-of-scope
      variables defaulted to [mBox] (never reached on closed branch contexts). *)
Fixpoint mbranch_subst_list_gen (f : qterm -> mterm)
  (params : list mterm) (bctx : qcontext) (n : nat) : list mterm :=
  match bctx with
  | [] => []
  | d :: vs =>
      match d.(qd_body) with
      | Some b =>
          let s := mbranch_subst_list_gen f params vs n in
          let k_total := qcontext_assumptions vs + n in
          let b' :=
            if Sort.is_sprop d.(qd_sort) then mBox
            else msubst_fn
                   (mscons_list s
                     (mscons_list (List.map (mren (Nat.add k_total)) (List.rev params))
                       (fun _ => mBox)))
                   (f b) in
          b' :: s
      | None =>
          let v := if Sort.is_sprop d.(qd_sort) then mBox else mRel n in
          v :: mbranch_subst_list_gen f params vs (S n)
      end
  end.

Lemma mbranch_subst_list_length f params bctx n :
  #|mbranch_subst_list_gen f params bctx n| = #|bctx|.
Proof.
  revert n. induction bctx as [| [na ρ s [b|] ty] vs IH]; intros n; cbn; [reflexivity | f_equal; apply IH | f_equal; apply IH].
Qed.

Lemma mbranch_subst_list_ren f params bctx n ξ :
  List.map (mren (upren_k (qcontext_assumptions bctx + n) ξ))
    (mbranch_subst_list_gen f params bctx n) =
  mbranch_subst_list_gen f (List.map (mren ξ) params) bctx n.
Proof.
  revert n.
  induction bctx as [| [na ρ ds [b|] ty] vs IH]; intros n; cbn [qcontext_assumptions mbranch_subst_list_gen List.map qd_body qd_sort].
  - reflexivity.
  - f_equal; [| apply IH].
    destruct (Sort.is_sprop ds); [reflexivity |].
    rewrite mren_msubst. apply msubst_ext. intros i.
    set (s := mbranch_subst_list_gen f params vs n).
    set (k := qcontext_assumptions vs + n).
    unfold mscons_list. rewrite <- IH.
    change (mbranch_subst_list_gen f params vs n) with s.
    change (qcontext_assumptions vs + n) with k.
    rewrite !nth_error_map, !length_map.
    destruct (nth_error s i) as [v|] eqn:Hi; cbn [option_map]; [reflexivity |].
    rewrite <- List.map_rev, !nth_error_map.
    destruct (nth_error (List.rev params) (i - #|s|)) as [p|] eqn:Hp; cbn [option_map]; [| reflexivity].
    rewrite !mren_comp. apply mren_ext. intros x.
    unfold upren_k.
    destruct (Nat.ltb (k + x) k) eqn:Hlt; [apply Nat.ltb_lt in Hlt; lia |].
    f_equal. f_equal. lia.
  - replace (S (qcontext_assumptions vs) + n) with (qcontext_assumptions vs + S n) by lia.
    f_equal; [| apply IH].
    destruct (Sort.is_sprop ds); [reflexivity |].
    cbn [mren]. f_equal. unfold upren_k.
    destruct (Nat.ltb n (qcontext_assumptions vs + S n)) eqn:Hlt; [reflexivity |].
    apply Nat.ltb_ge in Hlt. lia.
Qed.

Lemma mbranch_subst_list_subst f params bctx n σ :
  List.map (msubst_fn (up_sub_k (qcontext_assumptions bctx + n) σ))
    (mbranch_subst_list_gen f params bctx n) =
  mbranch_subst_list_gen f (List.map (msubst_fn σ) params) bctx n.
Proof.
  revert n.
  induction bctx as [| [na ρ ds [b|] ty] vs IH]; intros n; cbn [qcontext_assumptions mbranch_subst_list_gen List.map qd_body qd_sort].
  - reflexivity.
  - f_equal; [| apply IH].
    destruct (Sort.is_sprop ds); [reflexivity |].
    rewrite msubst_comp. apply msubst_ext. intros i.
    set (s := mbranch_subst_list_gen f params vs n).
    set (k := qcontext_assumptions vs + n).
    unfold mscons_list. rewrite <- IH.
    change (mbranch_subst_list_gen f params vs n) with s.
    change (qcontext_assumptions vs + n) with k.
    rewrite !nth_error_map, !length_map.
    destruct (nth_error s i) as [v|] eqn:Hi; cbn [option_map]; [reflexivity |].
    rewrite <- List.map_rev, !nth_error_map.
    destruct (nth_error (List.rev params) (i - #|s|)) as [p|] eqn:Hp; cbn [option_map]; [| reflexivity].
    rewrite msubst_mren, mren_msubst. apply msubst_ext. intros x.
    unfold up_sub_k.
    destruct (Nat.ltb (k + x) k) eqn:Hlt; [apply Nat.ltb_lt in Hlt; lia |].
    replace (k + x - k) with x by lia. reflexivity.
  - replace (S (qcontext_assumptions vs) + n) with (qcontext_assumptions vs + S n) by lia.
    f_equal; [| apply IH].
    destruct (Sort.is_sprop ds); [reflexivity |].
    cbn [msubst_fn]. unfold up_sub_k.
    destruct (Nat.ltb n (qcontext_assumptions vs + S n)) eqn:Hlt; [reflexivity |].
    apply Nat.ltb_ge in Hlt. lia.
Qed.

Lemma mbranch_subst_list_alpha f params bctx1 bctx2 n :
  qeq_context_upto_names bctx1 bctx2 ->
  mbranch_subst_list_gen f params bctx1 n =
  mbranch_subst_list_gen f params bctx2 n.
Proof.
  intros H. revert n.
  induction H as [| d1 d2 vs1 vs2 Hd Hrest IH]; intros n; [reflexivity |].
  pose proof (qeq_context_upto_names_assumptions Hrest) as Hass.
  destruct Hd; cbn [mbranch_subst_list_gen qd_body qd_sort].
  - rewrite (IH (S n)). reflexivity.
  - rewrite (IH n), Hass. reflexivity.
Qed.

Fixpoint merase0 (Σ : global_env_ext) (Μ : qenv) (t : qterm) : mterm :=
  match t with
  | qRel n => mRel n
  | qSort s => mSort (Sort.to_family s)
  | qUp _ _ A => merase0 Σ Μ A
  | qProd _ ρ sA sB A B =>
      mProd ρ (Sort.is_sprop sA) (Sort.is_sprop sB)
        (merase0 Σ Μ A)
        (if Sort.is_sprop sA
         then msubst_fn (mscons mBox (fun n => mRel (S n))) (merase0 Σ Μ B)
         else merase0 Σ Μ B)
  | qLambda _ ρ sA sB _ _ body =>
      if Sort.is_sprop sB then mBox
      else if Sort.is_sprop sA then mLamS ρ (msubst1 mBox (merase0 Σ Μ body))
      else mLam ρ (merase0 Σ Μ body)
  | qLetIn _ _ sB _ b _ body _ =>
      msubst1 (if Sort.is_sprop sB then mBox else merase0 Σ Μ b) (merase0 Σ Μ body)
  | qApp _ ρ sA sB _ _ f u =>
      if Sort.is_sprop sB then mBox
      else if Sort.is_sprop sA then mAppS ρ (merase0 Σ Μ f)
      else mApp ρ (merase0 Σ Μ f) (merase0 Σ Μ u)
  | qConst c _ =>
      if Sort.is_sprop (qenv_const_sort Μ c) then mBox else mConst c
  | qInd ind _ args =>
      mInd ind (List.map (merase0 Σ Μ) args)
  | qConstruct ind k _ args =>
      if is_sprop_ind Σ ind then mBox else mConstruct ind k (List.map (merase0 Σ Μ) args)
  | qCase ci p c brs =>
      if Sort.is_sprop p.(qpsort) then mBox
      else
        let params := List.map (merase0 Σ Μ) p.(qpparams) in
        mCase ci.(ci_ind) ci.(ci_npar) (merase0 Σ Μ c)
          (List.map (fun br =>
            let k := qcontext_assumptions br.(qb_ctx) in
            let s :=
              (fix go (bctx : qcontext) (n : nat) : list mterm :=
                 match bctx with
                 | [] => []
                 | d :: vs =>
                     match d.(qd_body) with
                     | Some b =>
                         let sv := go vs n in
                         let k_total := qcontext_assumptions vs + n in
                         let b' :=
                           if Sort.is_sprop d.(qd_sort) then mBox
                           else msubst_fn
                                  (mscons_list sv
                                    (mscons_list (List.map (mren (Nat.add k_total)) (List.rev params))
                                      (fun _ => mBox)))
                                  (merase0 Σ Μ b) in
                         b' :: sv
                     | None =>
                         let v := if Sort.is_sprop d.(qd_sort) then mBox else mRel n in
                         v :: go vs (S n)
                     end
                 end) br.(qb_ctx) 0 in
            (k, msubst_fn (mscons_list s (fun j => mRel (k + j))) (merase0 Σ Μ br.(qb_body)))) brs)
  | qProj p _ _ _ s c =>
      if Sort.is_sprop s then mBox else mProj p (merase0 Σ Μ c)
  | qFix mfix idx =>
      match nth_error mfix idx with
      | Some d =>
          if Sort.is_sprop d.(qdef_sort) then mBox
          else mFix (List.map (fun d' =>
                 if Sort.is_sprop d'.(qdef_sort) then mBox else merase0 Σ Μ d'.(qdef_body)) mfix) idx
      | None => mBox
      end
  end.

Lemma merase0_qCase_eq Σ Μ ci p c brs :
  merase0 Σ Μ (qCase ci p c brs) =
  if Sort.is_sprop p.(qpsort) then mBox
  else
    let params := List.map (merase0 Σ Μ) p.(qpparams) in
    mCase ci.(ci_ind) ci.(ci_npar) (merase0 Σ Μ c)
      (List.map (fun br =>
        let k := qcontext_assumptions br.(qb_ctx) in
        let s := mbranch_subst_list_gen (merase0 Σ Μ) params br.(qb_ctx) 0 in
        (k, msubst_fn (mscons_list s (fun j => mRel (k + j))) (merase0 Σ Μ br.(qb_body)))) brs).
Proof.
  cbn [merase0].
  destruct (Sort.is_sprop p.(qpsort)); [reflexivity |].
  f_equal. apply map_ext. intros br.
  f_equal. f_equal. f_equal.
  generalize 0 as n.
  induction br.(qb_ctx) as [| [na ρ ds [b|] ty] vs IH]; intros n; cbn;
    [reflexivity | rewrite IH; reflexivity | rewrite IH; reflexivity].
Qed.

Definition merase (Σ : global_env_ext) (Μ : qenv) (σ : nat -> mterm) (t : qterm) : mterm :=
  msubst_fn σ (merase0 Σ Μ t).

Definition qdelta (Σ : global_env_ext) (Μ : qenv) : delta_env :=
  fun c =>
    if Sort.is_sprop (qenv_const_sort Μ c) then None
    else match lookup_env Σ.1 c with
         | Some (ConstantDecl decl) =>
             match decl.(cst_body), qenv_const_body Μ c with
             | Some _, Some qbody => Some (merase0 Σ Μ qbody)
             | _, _ => None
             end
         | _ => None
         end.

Fixpoint env_of_ctx (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext) : nat -> mterm :=
  match Γ with
  | [] => mids
  | d :: Γ' =>
      match d.(qd_body) with
      | Some b =>
          mscons (if Sort.is_sprop d.(qd_sort) then mBox else merase Σ Μ (env_of_ctx Σ Μ Γ') b)
                 (env_of_ctx Σ Μ Γ')
      | None =>
          if Sort.is_sprop d.(qd_sort)
          then mscons mBox (env_of_ctx Σ Μ Γ')
          else up_sub (env_of_ctx Σ Μ Γ')
      end
  end.

(** ** Commutation of [merase0] with [qsubst_instance], [qlift], [qsubst], and Closedness *)

Lemma is_sprop_subst_instance u s :
  Sort.is_sprop (subst_instance_sort u s) = Sort.is_sprop s.
Proof. destruct s; reflexivity. Qed.

Lemma to_family_subst_instance u s :
  Sort.to_family (subst_instance_sort u s) = Sort.to_family s.
Proof. destruct s; reflexivity. Qed.

Lemma merase0_qsubst_instance Σ Μ u t :
  merase0 Σ Μ (qsubst_instance u t) = merase0 Σ Μ t.
Proof.
  induction t using qterm_rect_all;
    match goal with
    | |- context[qCase] => idtac
    | _ => cbn; rewrite ?is_sprop_subst_instance, ?to_family_subst_instance; try reflexivity
    end.
  - (* qUp *) exact IHt.
  - (* qProd *)
    f_equal; [exact IHt1 |].
    destruct (Sort.is_sprop sA); [f_equal; exact IHt2 | exact IHt2].
  - (* qLambda *)
    destruct (Sort.is_sprop sB); [reflexivity |].
    destruct (Sort.is_sprop sA); [f_equal; f_equal; exact IHt3 | f_equal; exact IHt3].
  - (* qLetIn *)
    f_equal; [destruct (Sort.is_sprop sB); [reflexivity | exact IHt1] | exact IHt3].
  - (* qApp *)
    destruct (Sort.is_sprop sB); [reflexivity |].
    destruct (Sort.is_sprop sA); [f_equal; exact IHt3 | f_equal; [exact IHt3 | exact IHt4]].
  - (* qInd *)
    f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qConstruct *)
    destruct (is_sprop_ind Σ ind); [reflexivity |].
    f_equal. rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qCase *)
    cbn [qsubst_instance]. rewrite !merase0_qCase_eq.
    cbn [qpsort qpparams]. rewrite is_sprop_subst_instance.
    destruct (Sort.is_sprop p.(qpsort)); [reflexivity |].
    assert (Hpars : List.map (merase0 Σ Μ) (List.map (qsubst_instance u) p.(qpparams)) = List.map (merase0 Σ Μ) p.(qpparams)).
    { rewrite map_map. induction X; cbn; [reflexivity | f_equal; auto]. }
    rewrite Hpars.
    f_equal; [exact IHt0 |].
    rewrite map_map.
    induction X2 as [| br brs' [_ Hbod] Hrest IH]; cbn; [reflexivity |].
    f_equal; [| exact IH].
    f_equal. f_equal. exact Hbod.
  - (* qProj *)
    destruct (Sort.is_sprop s); [reflexivity | f_equal; exact IHt].
  - (* qFix *)
    rewrite nth_error_map.
    destruct (nth_error mfix idx) as [d|] eqn:Hnth; [| reflexivity].
    cbn. rewrite is_sprop_subst_instance.
    destruct (Sort.is_sprop d.(qdef_sort)); [reflexivity |].
    f_equal. rewrite map_map. clear Hnth.
    induction X; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    rewrite is_sprop_subst_instance.
    destruct (Sort.is_sprop x.(qdef_sort)); [reflexivity | exact (snd p)].
Qed.

Definition qlift_ren (n k : nat) : nat -> nat :=
  fun i => if Nat.leb k i then n + i else i.

Lemma qlift_ren_S n k i : qlift_ren n (S k) i = upren (qlift_ren n k) i.
Proof.
  unfold qlift_ren, upren. destruct i as [| i']; [reflexivity |].
  cbn. destruct (Nat.leb k i'); lia.
Qed.

Lemma qlift_ren_add n m k i : qlift_ren n (m + k) i = upren_k m (qlift_ren n k) i.
Proof.
  unfold qlift_ren, upren_k.
  destruct (Nat.ltb i m) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt.
    destruct (Nat.leb (m + k) i) eqn:Hle; [apply Nat.leb_le in Hle; lia | reflexivity].
  - apply Nat.ltb_ge in Hlt.
    destruct (Nat.leb (m + k) i) eqn:Hle1, (Nat.leb k (i - m)) eqn:Hle2;
      try (apply Nat.leb_le in Hle1; apply Nat.leb_gt in Hle2; lia);
      try (apply Nat.leb_gt in Hle1; apply Nat.leb_le in Hle2; lia); lia.
Qed.

Lemma merase0_qlift Σ Μ n k t :
  merase0 Σ Μ (qlift n k t) = mren (qlift_ren n k) (merase0 Σ Μ t).
Proof.
  revert n k.
  induction t using qterm_rect_all; intros n0 k0;
    match goal with
    | |- context[qCase] => idtac
    | _ => cbn [qlift merase0 mren]; try reflexivity
    end.
  - (* qUp *) apply IHt.
  - (* qProd *)
    f_equal; [apply IHt1 |].
    destruct (Sort.is_sprop sA).
    + rewrite IHt2, mren_msubst, msubst_mren.
      apply msubst_ext. intros [| i]; [reflexivity |].
      rewrite qlift_ren_S. reflexivity.
    + rewrite IHt2. apply mren_ext, qlift_ren_S.
  - (* qLambda *)
    destruct (Sort.is_sprop sB); [reflexivity |].
    destruct (Sort.is_sprop sA); cbn [mren].
    + f_equal. rewrite IHt3, mren_msubst1. cbn [mren].
      f_equal. apply mren_ext, qlift_ren_S.
    + f_equal. rewrite IHt3. apply mren_ext, qlift_ren_S.
  - (* qLetIn *)
    rewrite IHt3, mren_msubst1.
    f_equal; [destruct (Sort.is_sprop sB); [reflexivity | apply IHt1] | apply mren_ext, qlift_ren_S].
  - (* qApp *)
    destruct (Sort.is_sprop sB); [reflexivity |].
    destruct (Sort.is_sprop sA); cbn [mren]; [f_equal; apply IHt3 | f_equal; [apply IHt3 | apply IHt4]].
  - (* qConst *)
    destruct (Sort.is_sprop (qenv_const_sort Μ k)); reflexivity.
  - (* qInd *)
    f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qConstruct *)
    destruct (is_sprop_ind Σ ind); [reflexivity |].
    cbn [mren]. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qCase *)
    cbn [qlift]. rewrite !merase0_qCase_eq.
    unfold qmap_predicate_k; cbn [qpsort qpparams].
    destruct (Sort.is_sprop p.(qpsort)); [reflexivity |].
    cbn [mren].
    assert (Hpars : List.map (merase0 Σ Μ) (List.map (qlift n0 k0) p.(qpparams)) =
                    List.map (mren (qlift_ren n0 k0)) (List.map (merase0 Σ Μ) p.(qpparams))).
    { rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto]. }
    f_equal; [apply IHt0 |].
    rewrite (map_map _ _ brs), (map_map _ _ brs). rewrite Hpars.
    induction X2 as [| br brs' [_ Hbod] Hrest IH]; cbn; [reflexivity |].
    f_equal; [| exact IH].
    unfold qlift_branch; cbn [qb_ctx qb_body fst snd].
    f_equal.
    rewrite Hbod, mren_msubst, msubst_mren.
    set (k := qcontext_assumptions br.(qb_ctx)).
    set (params := List.map (merase0 Σ Μ) p.(qpparams)).
    set (s := mbranch_subst_list_gen (merase0 Σ Μ) params br.(qb_ctx) 0).
    pose proof (mbranch_subst_list_ren (merase0 Σ Μ) params br.(qb_ctx) 0 (qlift_ren n0 k0)) as Hren.
    rewrite Nat.add_0_r in Hren.
    rewrite <- Hren.
    change (mbranch_subst_list_gen (merase0 Σ Μ) params br.(qb_ctx) 0) with s.
    assert (Hs_len : #|s| = #|br.(qb_ctx)|) by apply mbranch_subst_list_length.
    apply msubst_ext. intros i.
    unfold mscons_list. rewrite nth_error_map, length_map, Hs_len.
    destruct (Nat.ltb i #|br.(qb_ctx)|) eqn:Hlt.
    + apply Nat.ltb_lt in Hlt.
      unfold qlift_ren.
      destruct (Nat.leb (#|br.(qb_ctx)| + k0) i) eqn:Hle; [apply Nat.leb_le in Hle; lia |].
      destruct (nth_error s i) as [v|] eqn:Hi; [reflexivity |].
      exfalso. apply nth_error_None in Hi. rewrite Hs_len in Hi. lia.
    + apply Nat.ltb_ge in Hlt.
      destruct (nth_error s i) as [v|] eqn:Hi.
      * exfalso. assert (i < #|s|) by (apply nth_error_Some; congruence). rewrite Hs_len in H. lia.
      * destruct (nth_error s (qlift_ren n0 (#|br.(qb_ctx)| + k0) i)) as [v|] eqn:Hi'.
        -- exfalso. assert (qlift_ren n0 (#|br.(qb_ctx)| + k0) i < #|s|) by (apply nth_error_Some; congruence).
           rewrite Hs_len in H. unfold qlift_ren in H.
           destruct (Nat.leb (#|br.(qb_ctx)| + k0) i); lia.
        -- cbn [option_map mren]. f_equal.
           unfold upren_k, qlift_ren.
           destruct (Nat.ltb (k + (i - #|br.(qb_ctx)|)) k) eqn:Hk; [apply Nat.ltb_lt in Hk; lia |].
           destruct (Nat.leb (#|br.(qb_ctx)| + k0) i) eqn:Hle1, (Nat.leb k0 (k + (i - #|br.(qb_ctx)|) - k)) eqn:Hle2;
             try (apply Nat.leb_le in Hle1; apply Nat.leb_gt in Hle2; lia);
             try (apply Nat.leb_gt in Hle1; apply Nat.leb_le in Hle2; lia); lia.
  - (* qProj *)
    destruct (Sort.is_sprop s); [reflexivity | cbn [mren]; f_equal; apply IHt].
  - (* qFix *)
    rewrite nth_error_map.
    destruct (nth_error mfix idx) as [d|] eqn:Hnth; [| reflexivity].
    cbn. destruct (Sort.is_sprop d.(qdef_sort)); [reflexivity |].
    cbn [mren]. f_equal. rewrite !map_map, length_map. clear Hnth.
    generalize #|mfix| as m. intros m.
    induction X; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    destruct (Sort.is_sprop x.(qdef_sort)); [reflexivity |].
    rewrite (snd p). apply mren_ext, qlift_ren_add.
Qed.

Definition qsubst_sub (Σ : global_env_ext) (Μ : qenv) (s : list qterm) (k : nat) : nat -> mterm :=
  fun i =>
    if Nat.leb k i then
      match nth_error s (i - k) with
      | Some b => mren (fun x => k + x) (merase0 Σ Μ b)
      | None => mRel (i - #|s|)
      end
    else mRel i.

Lemma qsubst_sub_S Σ Μ s k i :
  qsubst_sub Σ Μ s (S k) i = up_sub (qsubst_sub Σ Μ s k) i.
Proof.
  unfold qsubst_sub, up_sub. destruct i as [| i']; [reflexivity |].
  cbn. destruct (Nat.leb k i') eqn:Hle; [| reflexivity].
  replace (S i' - S k) with (i' - k) by lia.
  destruct (nth_error s (i' - k)) as [b|] eqn:Hn.
  - rewrite mren_comp. reflexivity.
  - cbn. f_equal. apply nth_error_None in Hn. apply Nat.leb_le in Hle. lia.
Qed.

Lemma qsubst_sub_add Σ Μ s m k i :
  qsubst_sub Σ Μ s (m + k) i = up_sub_k m (qsubst_sub Σ Μ s k) i.
Proof.
  unfold qsubst_sub, up_sub_k.
  destruct (Nat.ltb i m) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt.
    destruct (Nat.leb (m + k) i) eqn:Hle; [apply Nat.leb_le in Hle; lia | reflexivity].
  - apply Nat.ltb_ge in Hlt.
    destruct (Nat.leb (m + k) i) eqn:Hle1, (Nat.leb k (i - m)) eqn:Hle2;
      try (apply Nat.leb_le in Hle1; apply Nat.leb_gt in Hle2; lia);
      try (apply Nat.leb_gt in Hle1; apply Nat.leb_le in Hle2; lia).
    + replace (i - (m + k)) with (i - m - k) by lia.
      destruct (nth_error s (i - m - k)) as [b|] eqn:Hn.
      * rewrite mren_comp. apply mren_ext. intros x. lia.
      * cbn. f_equal. apply nth_error_None in Hn. apply Nat.leb_le in Hle1. lia.
    + cbn. f_equal. lia.
Qed.

Lemma merase0_qsubst Σ Μ s k t :
  merase0 Σ Μ (qsubst s k t) = msubst_fn (qsubst_sub Σ Μ s k) (merase0 Σ Μ t).
Proof.
  revert s k.
  induction t using qterm_rect_all; intros s0 k0;
    match goal with
    | |- context[qCase] => idtac
    | _ => cbn [qsubst merase0 msubst_fn]; try reflexivity
    end.
  - (* qRel *)
    unfold qsubst_sub. destruct (Nat.leb k0 n); [| reflexivity].
    destruct (nth_error s0 (n - k0)) as [b|]; [| reflexivity].
    unfold qlift0. rewrite merase0_qlift. apply mren_ext. intros x. unfold qlift_ren; reflexivity.
  - (* qUp *) apply IHt.
  - (* qProd *)
    f_equal; [apply IHt1 |].
    destruct (Sort.is_sprop sA).
    + rewrite IHt2, !msubst_comp.
      apply msubst_ext. intros [| i]; [reflexivity |].
      rewrite qsubst_sub_S. cbn.
      rewrite msubst_mren. symmetry. apply mren_as_msubst.
    + rewrite IHt2. apply msubst_ext, qsubst_sub_S.
  - (* qLambda *)
    destruct (Sort.is_sprop sB); [reflexivity |].
    destruct (Sort.is_sprop sA); cbn [msubst_fn].
    + f_equal. rewrite IHt3, msubst_msubst1. cbn [msubst_fn].
      f_equal. apply msubst_ext, qsubst_sub_S.
    + f_equal. rewrite IHt3. apply msubst_ext, qsubst_sub_S.
  - (* qLetIn *)
    rewrite IHt3, msubst_msubst1.
    f_equal; [destruct (Sort.is_sprop sB); [reflexivity | apply IHt1] | apply msubst_ext, qsubst_sub_S].
  - (* qApp *)
    destruct (Sort.is_sprop sB); [reflexivity |].
    destruct (Sort.is_sprop sA); cbn [msubst_fn]; [f_equal; apply IHt3 | f_equal; [apply IHt3 | apply IHt4]].
  - (* qConst *)
    destruct (Sort.is_sprop (qenv_const_sort Μ k)); reflexivity.
  - (* qInd *)
    f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qConstruct *)
    destruct (is_sprop_ind Σ ind); [reflexivity |].
    cbn [msubst_fn]. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
  - (* qCase *)
    cbn [qsubst]. rewrite !merase0_qCase_eq.
    unfold qmap_predicate_k; cbn [qpsort qpparams].
    destruct (Sort.is_sprop p.(qpsort)); [reflexivity |].
    cbn [msubst_fn].
    assert (Hpars : List.map (merase0 Σ Μ) (List.map (qsubst s0 k0) p.(qpparams)) =
                    List.map (msubst_fn (qsubst_sub Σ Μ s0 k0)) (List.map (merase0 Σ Μ) p.(qpparams))).
    { rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto]. }
    f_equal; [apply IHt0 |].
    rewrite (map_map _ _ brs), (map_map _ _ brs). rewrite Hpars.
    induction X2 as [| br brs' [_ Hbod] Hrest IH]; cbn; [reflexivity |].
    f_equal; [| exact IH].
    unfold qlift_branch; cbn [qb_ctx qb_body fst snd].
    f_equal.
    rewrite Hbod, !msubst_comp.
    set (k := qcontext_assumptions br.(qb_ctx)).
    set (params := List.map (merase0 Σ Μ) p.(qpparams)).
    set (s := mbranch_subst_list_gen (merase0 Σ Μ) params br.(qb_ctx) 0).
    pose proof (mbranch_subst_list_subst (merase0 Σ Μ) params br.(qb_ctx) 0 (qsubst_sub Σ Μ s0 k0)) as Hsub.
    rewrite Nat.add_0_r in Hsub.
    rewrite <- Hsub.
    change (mbranch_subst_list_gen (merase0 Σ Μ) params br.(qb_ctx) 0) with s.
    assert (Hs_len : #|s| = #|br.(qb_ctx)|) by apply mbranch_subst_list_length.
    apply msubst_ext. intros i.
    unfold mscons_list. rewrite Hs_len.
    destruct (Nat.ltb i #|br.(qb_ctx)|) eqn:Hlt.
    + apply Nat.ltb_lt in Hlt.
      unfold qsubst_sub.
      destruct (Nat.leb (#|br.(qb_ctx)| + k0) i) eqn:Hle; [apply Nat.leb_le in Hle; lia |].
      cbn [msubst_fn]. unfold mscons_list. rewrite nth_error_map, length_map, Hs_len.
      destruct (nth_error s i) as [v|] eqn:Hi; [reflexivity |].
      exfalso. apply nth_error_None in Hi. rewrite Hs_len in Hi. lia.
    + apply Nat.ltb_ge in Hlt.
      destruct (nth_error s i) as [v|] eqn:Hi.
      * exfalso. assert (i < #|s|) by (apply nth_error_Some; congruence). rewrite Hs_len in H. lia.
      * cbn [option_map msubst_fn].
        unfold qsubst_sub, up_sub_k.
        destruct (Nat.ltb (k + (i - #|br.(qb_ctx)|)) k) eqn:Hk; [apply Nat.ltb_lt in Hk; lia |].
        replace (k + (i - #|br.(qb_ctx)|) - k) with (i - #|br.(qb_ctx)|) by lia.
        destruct (Nat.leb (#|br.(qb_ctx)| + k0) i) eqn:Hle1, (Nat.leb k0 (i - #|br.(qb_ctx)|)) eqn:Hle2;
          try (apply Nat.leb_le in Hle1; apply Nat.leb_gt in Hle2; lia);
          try (apply Nat.leb_gt in Hle1; apply Nat.leb_le in Hle2; lia).
        -- replace (i - (#|br.(qb_ctx)| + k0)) with (i - #|br.(qb_ctx)| - k0) by lia.
           destruct (nth_error s0 (i - #|br.(qb_ctx)| - k0)) as [b|] eqn:Hb.
           ++ rewrite msubst_mren, mren_comp. symmetry.
              erewrite mren_as_msubst. apply msubst_ext. intros x.
              unfold mscons_list. rewrite nth_error_map, length_map, Hs_len.
              destruct (nth_error s (#|br.(qb_ctx)| + k0 + x)) as [v|] eqn:Hx.
              ** exfalso. assert (#|br.(qb_ctx)| + k0 + x < #|s|) by (apply nth_error_Some; congruence).
                 rewrite Hs_len in H. lia.
              ** cbn [option_map]. f_equal. lia.
           ++ cbn [msubst_fn]. unfold mscons_list. rewrite nth_error_map, length_map, Hs_len.
              apply nth_error_None in Hb. apply Nat.leb_le in Hle1.
              destruct (nth_error s (i - #|s0|)) as [v|] eqn:Hx.
              ** exfalso. assert (i - #|s0| < #|s|) by (apply nth_error_Some; congruence).
                 rewrite Hs_len in H. lia.
              ** cbn [option_map mren]. f_equal. lia.
        -- cbn [msubst_fn]. unfold mscons_list. rewrite nth_error_map, length_map, Hs_len.
           rewrite Hi. cbn [option_map mren]. reflexivity.
  - (* qProj *)
    destruct (Sort.is_sprop s); [reflexivity | cbn [msubst_fn]; f_equal; apply IHt].
  - (* qFix *)
    rewrite nth_error_map.
    destruct (nth_error mfix idx) as [d|] eqn:Hnth; [| reflexivity].
    cbn. destruct (Sort.is_sprop d.(qdef_sort)); [reflexivity |].
    cbn [msubst_fn]. f_equal. rewrite !map_map, length_map. clear Hnth.
    generalize #|mfix| as m. intros m.
    induction X; cbn; [reflexivity |].
    f_equal; [| exact IHX].
    destruct (Sort.is_sprop x.(qdef_sort)); [reflexivity |].
    rewrite (snd p). apply msubst_ext, qsubst_sub_add.
Qed.

Lemma merase_qsubst1 Σ Μ σ a t :
  merase Σ Μ σ (qsubst1 a 0 t) = merase Σ Μ (mscons (merase Σ Μ σ a) σ) t.
Proof.
  unfold merase, qsubst1. rewrite merase0_qsubst, msubst_comp.
  apply msubst_ext. intros [| i]; unfold qsubst_sub, mscons; rewrite Nat.sub_0_r; cbn [Nat.leb nth_error length].
  - rewrite msubst_mren. apply msubst_ext. intros x. reflexivity.
  - destruct i; cbn [nth_error msubst_fn]; f_equal; lia.
Qed.

Lemma merase_qsubst0 Σ Μ σ l t :
  merase Σ Μ σ (qsubst0 l t) = merase Σ Μ (mscons_list (List.map (merase Σ Μ σ) l) σ) t.
Proof.
  unfold merase, qsubst0. rewrite merase0_qsubst, msubst_comp.
  apply msubst_ext. intros i.
  unfold qsubst_sub, mscons_list. rewrite Nat.sub_0_r, nth_error_map, length_map.
  cbn [Nat.leb].
  destruct (nth_error l i) as [b|]; cbn [option_map].
  - rewrite msubst_mren. apply msubst_ext. intros x. reflexivity.
  - reflexivity.
Qed.

Lemma merase_qlift0 Σ Μ σ n t :
  merase Σ Μ σ (qlift0 n t) = merase Σ Μ (fun i => σ (n + i)) t.
Proof.
  unfold merase, qlift0. rewrite merase0_qlift, msubst_mren.
  apply msubst_ext. intros i. unfold qlift_ren; reflexivity.
Qed.

(** ** Closedness Preservation ([closedn (forget t) -> mclosedn (merase0 t)]) & [delta_closed] *)

Lemma mclosedn_ren k1 k2 ξ e :
  (forall n, n < k1 -> ξ n < k2) ->
  mclosedn k1 e = true ->
  mclosedn k2 (mren ξ e) = true.
Proof.
  revert k1 k2 ξ.
  induction e using mterm_ind_all; intros k1 k2 ξ Hξ Hcl; cbn in *; try reflexivity.
  - apply Nat.ltb_lt in Hcl. apply Nat.ltb_lt, Hξ, Hcl.
  - apply andb_true_iff in Hcl as [H1 H2]. apply andb_true_iff; split; [eapply IHe1; eauto |].
    eapply IHe2; [| exact H2]. intros [| n] Hlt; unfold upren; [lia | assert (Hlt' : n < k1) by lia; pose proof (Hξ _ Hlt'); lia].
  - eapply IHe; [| exact Hcl]. intros [| n] Hlt; unfold upren; [lia | assert (Hlt' : n < k1) by lia; pose proof (Hξ _ Hlt'); lia].
  - eapply IHe; eauto.
  - apply andb_true_iff in Hcl as [H1 H2]. apply andb_true_iff; split; [eapply IHe1 | eapply IHe2]; eauto.
  - eapply IHe; eauto.
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. apply andb_true_iff; split; [eapply H | apply IHForall]; eauto.
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. apply andb_true_iff; split; [eapply H | apply IHForall]; eauto.
  - apply andb_true_iff in Hcl as [Hc Hbrs]. apply andb_true_iff; split; [eapply IHe; eauto |].
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hbrs as [Hx Hxs]. apply andb_true_iff; split; [| exact (IHForall Hxs)].
    eapply H; [| exact Hx]. intros n Hlt. unfold upren_k.
    destruct (Nat.ltb n (fst x)) eqn:Hn; [apply Nat.ltb_lt in Hn; lia |].
    apply Nat.ltb_ge in Hn. assert (Hlt' : n - fst x < k1) by lia. pose proof (Hξ _ Hlt'). lia.
  - eapply IHe; eauto.
  - rewrite length_map. revert Hcl. generalize #|bodies| as m. intros m Hcl.
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. apply andb_true_iff; split; [| exact (IHForall Hxs)].
    eapply H; [| exact Hx]. intros n Hlt. unfold upren_k.
    destruct (Nat.ltb n m) eqn:Hn; [apply Nat.ltb_lt in Hn; lia |].
    apply Nat.ltb_ge in Hn. assert (Hlt' : n - m < k1) by lia. pose proof (Hξ _ Hlt'). lia.
Qed.

Lemma mclosedn_subst k1 k2 σ e :
  (forall n, n < k1 -> mclosedn k2 (σ n) = true) ->
  mclosedn k1 e = true ->
  mclosedn k2 (msubst_fn σ e) = true.
Proof.
  revert k1 k2 σ.
  induction e using mterm_ind_all; intros k1 k2 σ Hσ Hcl; cbn in *; try reflexivity.
  - apply Nat.ltb_lt in Hcl. apply Hσ, Hcl.
  - apply andb_true_iff in Hcl as [H1 H2]. apply andb_true_iff; split; [eapply IHe1; eauto |].
    eapply IHe2; [| exact H2]. intros [| n] Hlt; cbn; [apply Nat.ltb_lt; lia |].
    eapply (mclosedn_ren k2); [intros y Hy; lia | apply Hσ; lia].
  - eapply IHe; [| exact Hcl]. intros [| n] Hlt; cbn; [apply Nat.ltb_lt; lia |].
    eapply (mclosedn_ren k2); [intros y Hy; lia | apply Hσ; lia].
  - eapply IHe; eauto.
  - apply andb_true_iff in Hcl as [H1 H2]. apply andb_true_iff; split; [eapply IHe1 | eapply IHe2]; eauto.
  - eapply IHe; eauto.
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. apply andb_true_iff; split; [eapply H | apply IHForall]; eauto.
  - induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. apply andb_true_iff; split; [eapply H | apply IHForall]; eauto.
  - apply andb_true_iff in Hcl as [Hc Hbrs]. apply andb_true_iff; split; [eapply IHe; eauto |].
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hbrs as [Hx Hxs]. apply andb_true_iff; split; [| exact (IHForall Hxs)].
    eapply H; [| exact Hx]. intros n Hlt. unfold up_sub_k.
    destruct (Nat.ltb n (fst x)) eqn:Hn; [cbn; apply Nat.ltb_lt in Hn; apply Nat.ltb_lt; lia |].
    apply Nat.ltb_ge in Hn. eapply (mclosedn_ren k2); [intros y Hy; lia | apply Hσ; lia].
  - eapply IHe; eauto.
  - rewrite length_map. revert Hcl. generalize #|bodies| as m. intros m Hcl.
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. apply andb_true_iff; split; [| exact (IHForall Hxs)].
    eapply H; [| exact Hx]. intros n Hlt. unfold up_sub_k.
    destruct (Nat.ltb n m) eqn:Hn; [cbn; apply Nat.ltb_lt in Hn; apply Nat.ltb_lt; lia |].
    apply Nat.ltb_ge in Hn. eapply (mclosedn_ren k2); [intros y Hy; lia | apply Hσ; lia].
Qed.

Lemma mclosedn_msubst1 k u t :
  mclosedn k u = true ->
  mclosedn (S k) t = true ->
  mclosedn k (msubst1 u t) = true.
Proof.
  intros Hu Ht. unfold msubst1.
  eapply mclosedn_subst; [| exact Ht].
  intros [| n] Hlt; cbn; [exact Hu | apply Nat.ltb_lt; lia].
Qed.

Lemma msubst_ext_closedn k σ1 σ2 e :
  (forall n, n < k -> σ1 n = σ2 n) ->
  mclosedn k e = true ->
  msubst_fn σ1 e = msubst_fn σ2 e.
Proof.
  revert k σ1 σ2.
  induction e using mterm_ind_all; intros k σ1 σ2 Heq Hcl; cbn in *; try reflexivity.
  - apply Nat.ltb_lt in Hcl. exact (Heq n Hcl).
  - apply andb_true_iff in Hcl as [H1 H2].
    f_equal; [eapply IHe1; eauto |].
    eapply IHe2; [| exact H2].
    intros [| n] Hlt; cbn; [reflexivity | f_equal; apply Heq; lia].
  - f_equal. eapply IHe; [| exact Hcl].
    intros [| n] Hlt; cbn; [reflexivity | f_equal; apply Heq; lia].
  - f_equal. eapply IHe; eauto.
  - apply andb_true_iff in Hcl as [H1 H2]. f_equal; [eapply IHe1 | eapply IHe2]; eauto.
  - f_equal. eapply IHe; eauto.
  - f_equal. induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. f_equal; [eapply H; eauto | exact (IHForall Hxs)].
  - f_equal. induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. f_equal; [eapply H; eauto | exact (IHForall Hxs)].
  - apply andb_true_iff in Hcl as [Hc Hbrs].
    f_equal; [eapply IHe; eauto |].
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hbrs as [Hx Hxs].
    f_equal; [| exact (IHForall Hxs)].
    f_equal. eapply H; [| exact Hx].
    intros n Hlt. unfold up_sub_k.
    destruct (Nat.ltb n (fst x)) eqn:Hn; [reflexivity |].
    apply Nat.ltb_ge in Hn. f_equal. apply Heq. lia.
  - f_equal. eapply IHe; eauto.
  - f_equal. revert Hcl. generalize #|bodies| as m. intros m Hcl.
    induction H; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs].
    f_equal; [| exact (IHForall Hxs)].
    eapply H; [| exact Hx].
    intros n Hlt. unfold up_sub_k.
    destruct (Nat.ltb n m) eqn:Hn; [reflexivity |].
    apply Nat.ltb_ge in Hn. f_equal. apply Heq. lia.
Qed.

Lemma mclosedn_subst_all k σ e :
  (forall n, mclosedn k (σ n) = true) ->
  mclosedn k (msubst_fn σ e) = true.
Proof.
  revert k σ.
  induction e using mterm_ind_all; intros k σ Hσ; cbn in *; try reflexivity.
  - apply Hσ.
  - apply andb_true_iff; split; [apply IHe1; exact Hσ |].
    apply IHe2. intros [| n]; cbn; [apply Nat.ltb_lt; lia |].
    eapply (mclosedn_ren k); [intros y Hy; lia | apply Hσ].
  - apply IHe. intros [| n]; cbn; [apply Nat.ltb_lt; lia |].
    eapply (mclosedn_ren k); [intros y Hy; lia | apply Hσ].
  - apply IHe; exact Hσ.
  - apply andb_true_iff; split; [apply IHe1 | apply IHe2]; exact Hσ.
  - apply IHe; exact Hσ.
  - induction H; cbn; [reflexivity | apply andb_true_iff; split; [apply H; exact Hσ | exact IHForall]].
  - induction H; cbn; [reflexivity | apply andb_true_iff; split; [apply H; exact Hσ | exact IHForall]].
  - apply andb_true_iff; split; [apply IHe; exact Hσ |].
    induction H; cbn; [reflexivity | apply andb_true_iff; split; [| exact IHForall]].
    apply H. intros n. unfold up_sub_k.
    destruct (Nat.ltb n (fst x)) eqn:Hn; [cbn; apply Nat.ltb_lt in Hn; apply Nat.ltb_lt; lia |].
    eapply (mclosedn_ren k); [intros y Hy; lia | apply Hσ].
  - apply IHe; exact Hσ.
  - rewrite length_map. generalize #|bodies| as m. intros m.
    induction H; cbn; [reflexivity | apply andb_true_iff; split; [| exact IHForall]].
    apply H. intros n. unfold up_sub_k.
    destruct (Nat.ltb n m) eqn:Hn; [cbn; apply Nat.ltb_lt in Hn; apply Nat.ltb_lt; lia |].
    eapply (mclosedn_ren k); [intros y Hy; lia | apply Hσ].
Qed.

Lemma mbranch_subst_list_closedn f d params bctx n :
  Forall (mclosedn d) params ->
  Forall (mclosedn (qcontext_assumptions bctx + n + d)) (mbranch_subst_list_gen f params bctx n).
Proof.
  intros Hpars. revert n.
  induction bctx as [| [na ρ ds [b|] ty] vs IH]; intros n; cbn [qcontext_assumptions mbranch_subst_list_gen qd_body qd_sort].
  - constructor.
  - constructor; [| apply IH].
    destruct (Sort.is_sprop ds); [reflexivity |].
    apply mclosedn_subst_all. intros i.
    unfold mscons_list.
    destruct (nth_error (mbranch_subst_list_gen f params vs n) i) as [v|] eqn:Hi.
    + pose proof (IH n) as Hih. rewrite Forall_forall in Hih. exact (Hih _ (nth_error_In _ _ Hi)).
    + rewrite nth_error_map.
      destruct (nth_error (List.rev params) (i - #|mbranch_subst_list_gen f params vs n|)) as [p|] eqn:Hp; cbn [option_map]; [| reflexivity].
      eapply (mclosedn_ren d); [intros y Hy; lia |].
      rewrite Forall_forall in Hpars. apply Hpars. apply in_rev. exact (nth_error_In _ _ Hp).
  - replace (S (qcontext_assumptions vs) + n + d) with (qcontext_assumptions vs + S n + d) by lia.
    constructor; [| apply IH].
    destruct (Sort.is_sprop ds); [reflexivity |].
    cbn. apply Nat.ltb_lt. lia.
Qed.

Lemma merase0_mclosedn Σ Μ k t :
  closedn k (forget t) = true ->
  mclosedn k (merase0 Σ Μ t) = true.
Proof.
  revert k.
  induction t using qterm_rect_all; intros k0 Hcl;
    match goal with
    | |- context[qCase] => idtac
    | _ => cbn in *; try reflexivity
    end.
  - (* qRel *) exact Hcl.
  - (* qUp *) apply IHt, Hcl.
  - (* qProd *)
    apply andb_true_iff in Hcl as [H1 H2].
    apply andb_true_iff; split; [apply IHt1, H1 |].
    destruct (Sort.is_sprop sA); [| apply IHt2, H2].
    eapply mclosedn_subst; [| apply IHt2, H2].
    intros [| n] Hlt; cbn; [reflexivity | apply Nat.ltb_lt; lia].
  - (* qLambda *)
    apply andb_true_iff in Hcl as [H1 H3].
    apply andb_true_iff in H1 as [H1 H2].
    destruct (Sort.is_sprop sB); [reflexivity |].
    destruct (Sort.is_sprop sA); [apply mclosedn_msubst1; [reflexivity | apply IHt3, H3] | apply IHt3, H3].
  - (* qLetIn *)
    apply andb_true_iff in Hcl as [H1 H4].
    apply andb_true_iff in H1 as [H1 H3].
    apply andb_true_iff in H1 as [H1 H2].
    apply mclosedn_msubst1; [destruct (Sort.is_sprop sB); [reflexivity | apply IHt1, H1] | apply IHt3, H3].
  - (* qApp *)
    apply andb_true_iff in Hcl as [H1 H4].
    apply andb_true_iff in H1 as [H1 H3].
    apply andb_true_iff in H1 as [H1 H2].
    destruct (Sort.is_sprop sB); [reflexivity |].
    destruct (Sort.is_sprop sA); [apply IHt3, H3 | apply andb_true_iff; split; [apply IHt3, H3 | apply IHt4, H4]].
  - (* qConst *)
    destruct (Sort.is_sprop (qenv_const_sort Μ k)); reflexivity.
  - (* qInd *)
    rewrite forallb_map in Hcl.
    induction X; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. apply andb_true_iff; split; [apply p, Hx | exact (IHX Hxs)].
  - (* qConstruct *)
    destruct (is_sprop_ind Σ ind); [reflexivity |].
    rewrite forallb_map in Hcl.
    induction X; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs]. apply andb_true_iff; split; [apply p, Hx | exact (IHX Hxs)].
  - (* qCase *)
    rewrite forget_qCase_eq in Hcl. cbn [closedn] in Hcl.
    rewrite merase0_qCase_eq.
    destruct (Sort.is_sprop p.(qpsort)); [reflexivity |].
    apply andb_true_iff in Hcl as [H1 Hbrs].
    apply andb_true_iff in H1 as [Hpred Hc].
    unfold test_predicate_k in Hpred; cbn in Hpred.
    apply andb_true_iff in Hpred as [Hpred _].
    apply andb_true_iff in Hpred as [Hpred _].
    apply andb_true_iff in Hpred as [Hpars _].
    rewrite forallb_map in Hpars.
    assert (Hpars_cl : Forall (mclosedn k0) (List.map (merase0 Σ Μ) p.(qpparams))).
    { clear -X Hpars. induction X; cbn in *; [constructor |].
      apply andb_true_iff in Hpars as [Hx Hxs]. constructor; [apply p0, Hx | exact (IHX Hxs)]. }
    cbn [mclosedn]. apply andb_true_iff; split; [apply IHt0, Hc |].
    unfold test_branches_k in Hbrs.
    induction X2 as [| br brs' [_ Hbod] Hrest IH]; cbn in *; [reflexivity |].
    apply andb_true_iff in Hbrs as [Hx Hxs].
    unfold test_branch_k in Hx; cbn in Hx.
    apply andb_true_iff in Hx as [_ Hxb].
    rewrite length_map in Hxb.
    apply andb_true_iff; split; [| exact (IH Hxs)].
    eapply mclosedn_subst; [| apply Hbod, Hxb].
    intros n Hlt. unfold mscons_list.
    set (s := mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase0 Σ Μ) p.(qpparams)) br.(qb_ctx) 0).
    assert (Hs_len : #|s| = #|br.(qb_ctx)|) by apply mbranch_subst_list_length.
    destruct (nth_error s n) as [v|] eqn:Hn.
    + pose proof (mbranch_subst_list_closedn (merase0 Σ Μ) k0 _ br.(qb_ctx) 0 Hpars_cl) as Hscl.
      rewrite Nat.add_0_r in Hscl. rewrite Forall_forall in Hscl.
      exact (Hscl _ (nth_error_In _ _ Hn)).
    + rewrite Hs_len. cbn. apply Nat.ltb_lt.
      apply nth_error_None in Hn. rewrite Hs_len in Hn. lia.
  - (* qProj *)
    destruct (Sort.is_sprop s); [reflexivity |].
    apply andb_true_iff in Hcl as [_ Hc]. apply IHt, Hc.
  - (* qFix *)
    destruct (nth_error mfix idx) as [d|]; [| reflexivity].
    destruct (Sort.is_sprop d.(qdef_sort)); [reflexivity |].
    cbn [mclosedn]. rewrite ?length_map, ?forallb_map in Hcl |- *.
    revert Hcl. generalize #|mfix| as m. intros m Hcl.
    induction X; cbn in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hx Hxs].
    unfold test_def, forget_def in Hx; cbn in Hx.
    apply andb_true_iff in Hx as [_ Hxb].
    apply andb_true_iff; split; [| exact (IHX Hxs)].
    destruct (Sort.is_sprop x.(qdef_sort)); [reflexivity | apply (snd p), Hxb].
Qed.

Lemma delta_closed_qdelta {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {ps : PositivityStable}
    {Σ : global_env_ext} {Μ : qenv} :
  wf Σ -> wf_qenv Σ Μ -> delta_closed (qdelta Σ Μ).
Proof.
  intros wfΣ wfM c b Hq.
  unfold qdelta in Hq.
  destruct (Sort.is_sprop (qenv_const_sort Μ c)); [discriminate |].
  destruct (lookup_env Σ.1 c) as [[decl|]|] eqn:Hlk; try discriminate.
  destruct (decl.(cst_body)) as [body|] eqn:Hbd; try discriminate.
  destruct (qenv_const_body Μ c) as [qbody|] eqn:Hqbd; try discriminate.
  injection Hq as <-.
  assert (Hdecl : declared_constant Σ c decl).
  { apply declared_constant_from_gen. exact Hlk. }
  destruct (wfM c decl Hdecl) as [qT [[[_ _] _] Hbfn]].
  destruct (Hbfn body Hbd) as [qbody' [[Hqbd' Hfq] _]].
  rewrite Hqbd in Hqbd'. injection Hqbd' as <-.
  pose proof (declared_constant_closed_body Σ.1 c decl body wfΣ Hdecl Hbd) as Hcl.
  rewrite <- Hfq in Hcl.
  apply merase0_mclosedn, Hcl.
Qed.

(** ** Sort Relevance Uniqueness Interface & SProp Projection / Irrelevance Erasure *)

Definition SortRelevanceUnique {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Prop :=
  forall Γ A s1 s2,
    typing Σ Γ A (tSort s1) ->
    typing Σ Γ A (tSort s2) ->
    Sort.is_sprop s1 = Sort.is_sprop s2.

Lemma isSortRel_irrel_sprop (s : sort) :
  isSortRel s Irrelevant -> s = sSProp.
Proof. destruct s; cbn; try reflexivity; discriminate. Qed.

Lemma eq_sort_to_family {Σ : global_env_ext} {s1 s2 : sort} :
  eq_sort Σ s1 s2 -> Sort.to_family s1 = Sort.to_family s2.
Proof. destruct s1, s2; cbn; try reflexivity; intro H; exfalso; inversion H. Qed.

Lemma eq_sort_is_sprop {Σ : global_env_ext} {s1 s2 : sort} :
  eq_sort Σ s1 s2 -> Sort.is_sprop s1 = Sort.is_sprop s2.
Proof. destruct s1, s2; cbn; try reflexivity; intro H; exfalso; inversion H. Qed.

Lemma leq_sort_is_sprop {φ} {s1 s2 : sort} :
  leq_sort φ s1 s2 -> Sort.is_sprop s1 = Sort.is_sprop s2.
Proof. destruct s1, s2; cbn; try reflexivity; intro H; exfalso; inversion H. Qed.

Lemma sort_of_product_is_sprop (s1 s2 : sort) :
  Sort.is_sprop (Sort.sort_of_product s1 s2) = Sort.is_sprop s2.
Proof. destruct s1, s2; reflexivity. Qed.

Definition env_sprop_ok (Σ : global_env_ext) (Μ : qenv) (Γ : context) (σ : nat -> mterm) : Prop :=
  forall n decl,
    nth_error Γ n = Some decl ->
    Sort.is_sprop decl.(decl_sort) = true ->
    mred (qdelta Σ Μ) (σ n) mBox.

Section QConvSoundness.
  Context {cf : checker_flags} {gc : GuardChecker}
          {positivity_criterion : PositivityCriterion}
          {positivity_stable : PositivityStable}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
  Context {Σ : global_env_ext} {Μ : qenv}.
  Context (wfΣ : wf Σ) (wfM : wf_qenv Σ Μ) (Hsr : SortRelevanceUnique Σ).

  Local Abbreviation qδ := (qdelta Σ Μ).

  Lemma Hdc : delta_closed qδ.
  Proof. exact (delta_closed_qdelta wfΣ wfM). Qed.

  Lemma chain_sprop_agree {Γ A B s1 s2} :
    Chain Σ Γ A B ->
    typing Σ Γ A (tSort s1) ->
    typing Σ Γ B (tSort s2) ->
    Sort.is_sprop s1 = Sort.is_sprop s2.
  Proof.
    intros ch. revert s1 s2.
    induction ch as [A | A X B [r st] ch IH | A s0 s1' B h w l ch IH | A s0 s1' B h w l ch IH];
      intros s1 s2 hA hB.
    - exact (Hsr _ _ _ _ hA hB).
    - destruct (conv_typing wfΣ Γ _ _ _ st) as [hAr hXr].
      rewrite (Hsr _ _ _ _ hA hAr). exact (IH _ _ hXr hB).
    - pose proof (type_Up _ _ _ _ _ h w l) as hU.
      rewrite (Hsr _ _ _ _ hA h), (leq_sort_is_sprop l).
      exact (IH _ _ hU hB).
    - pose proof (type_Up _ _ _ _ _ h w l) as hU.
      rewrite (Hsr _ _ _ _ hA hU), <- (leq_sort_is_sprop l).
      exact (IH _ _ h hB).
  Qed.

  (** Every [qterm] whose forgotten PCUIC image has an irrelevant type reduces to [mBox]. *)
  Lemma irrel_merase_box :
    forall (Γ : context) (σ : nat -> mterm) (t : qterm) (A : term),
      env_sprop_ok Σ Μ Γ σ ->
      typing Σ Γ (forget t) A ->
      is_irrelevant typing Σ Γ A ->
      mred qδ (merase Σ Μ σ t) mBox.
  Proof.
    intros Γ σ t A Hok Hty [s_irr [HA [Hrel]]].
    apply isSortRel_irrel_sprop in Hrel. subst s_irr.
    remember (forget t) as e eqn:He.
    revert wfΣ wfM Hsr t σ He Hok HA.
    induction Hty; intros wfΣ wfM Hsr qt σ He Hok HA;
      try (destruct qt; cbn in He; discriminate).
    - (* type_Rel *)
      destruct qt; cbn in He; try discriminate. injection He as <-.
      match goal with hw : All_local_env_c _ _, he : nth_error _ _ = Some _ |- _ =>
        pose proof (hj := All_local_env_nth_error_weaken wfΣ (wf_local_of_wf_local_c hw) he) end.
      destruct hj as [_ [s0 [hs0 [[Heqs _]]]]].
      cbn in Heqs. subst s0.
      pose proof (Hsr _ _ _ _ hs0 HA) as Hsp. cbn in Hsp.
      exact (Hok _ _ e Hsp).
    - (* type_Sort *)
      destruct qt; cbn in He; try discriminate. injection He as <-.
      assert (Hsup : typing Σ Γ (tSort (Sort.super s)) (tSort (Sort.super (Sort.super s)))).
      { apply type_Sort; [assumption | now apply wf_sort_super']. }
      pose proof (Hsr _ _ _ _ Hsup HA) as Hsp.
      destruct s; cbn in Hsp; discriminate.
    - (* type_Prod *)
      destruct qt; cbn in He; try discriminate. injection He as <- <- <- -> ->.
      assert (Hsup : typing Σ Γ (tSort (Sort.sort_of_product s1 s2)) (tSort (Sort.super (Sort.sort_of_product s1 s2)))).
      { apply type_Sort; [exact (typing_wf_local (unlift_TypUniv l)) |].
        apply wf_sort_product; [exact (typing_wf_sort wfΣ (unlift_TypUniv l)) | exact (typing_wf_sort wfΣ Hty)]. }
      pose proof (Hsr _ _ _ _ Hsup HA) as Hsp.
      destruct (Sort.sort_of_product s1 s2); cbn in Hsp; discriminate.
    - (* type_Lambda *)
      destruct qt; cbn in He; try discriminate. injection He as <- <- <- -> -> ->.
      assert (Hprod : typing Σ Γ (tProd na s1 s2 (forget qt1) (forget qt2)) (tSort (Sort.sort_of_product s1 s2))).
      { eapply type_Prod; eassumption. }
      pose proof (Hsr _ _ _ _ Hprod HA) as Hsp.
      rewrite sort_of_product_is_sprop in Hsp. cbn in Hsp.
      unfold merase; cbn. rewrite Hsp. constructor.
    - (* type_LetIn *)
      destruct qt; cbn in He; try discriminate. injection He as <- <- -> -> -> ->.
      pose proof (substitution_let Hty1) as Hsubst.
      pose proof (Hsr _ _ _ _ Hsubst HA) as Hsp. cbn in Hsp.
      assert (HsA : sA = sSProp) by (destruct sA; cbn in Hsp; try reflexivity; discriminate).
      subst sA.
      unfold merase; cbn. rewrite msubst_msubst1.
      unfold msubst1. rewrite msubst_comp.
      assert (Henv : env_sprop_ok Σ Μ (Γ ,, vdef na s (forget qt1) (forget qt2))
                       (mscons (if Sort.is_sprop s then mBox else merase Σ Μ σ qt1) σ)).
      { intros [| n] decl' Hnth Hsp'; cbn in *.
        - injection Hnth as <-. cbn in Hsp'. rewrite Hsp'. constructor.
        - exact (Hok _ _ Hnth Hsp'). }
      pose proof (IHHty2 wfΣ wfM Hsr qt3 (mscons (if Sort.is_sprop s then mBox else merase Σ Μ σ qt1) σ) eq_refl Henv Hty1) as Hbody.
      unfold merase in Hbody.
      erewrite msubst_ext; [exact Hbody |].
      intros [| n]; cbn; [destruct (Sort.is_sprop s); reflexivity | rewrite msubst_mren; apply msubst_ids].
    - (* type_App *)
      destruct qt; cbn in He; try discriminate. injection He as <- <- <- -> -> -> ->.
      pose proof (substitution0 Hty1 Hty3) as Hsubst.
      pose proof (Hsr _ _ _ _ Hsubst HA) as Hsp. cbn in Hsp.
      unfold merase; cbn. rewrite Hsp. constructor.
    - (* type_Const *)
      destruct qt; cbn in He; try discriminate. injection He as <- <-.
      destruct (wfM cst decl d) as [qT [[[Hqt Hft] Hqsort] _]].
      pose proof (forget_typing (Hqsort u [] localenv_nil c)) as HqT.
      cbn in HqT. rewrite forget_qsubst_instance, Hft in HqT.
      pose proof (weaken_ctx (wfΣ := wfΣ) Γ (wf_local_of_wf_local_c a) HqT) as HtyT.
      cbn in HtyT.
      pose proof (Hsr _ _ _ _ HtyT HA) as Hsp.
      rewrite is_sprop_subst_instance in Hsp. cbn in Hsp.
      unfold merase; cbn. rewrite Hsp. constructor.
    - (* type_Ind *)
      destruct qt; cbn in He; try discriminate. injection He as <- <- _.
      match goal with hw : All_local_env_c _ _ |- _ =>
        destruct (conv_boundary_ind_telescope (wf_local_of_wf_local_c hw) d c) as [_ hs] end.
      assert (Hsup : typing Σ Γ (tSort idecl.(ind_sort)@[u]) (tSort (Sort.super idecl.(ind_sort)@[u]))).
      { apply type_Sort; [assumption | exact hs]. }
      pose proof (Hsr _ _ _ _ Hsup HA) as Hsp.
      destruct (idecl.(ind_sort)@[u]); cbn in Hsp; discriminate.
    - (* type_Construct *)
      destruct qt; cbn in He; try discriminate. injection He as <- <- <- _.
      pose proof (conv_boundary_cstr_type_sorting (wfΣ := wfΣ) (wf_local_of_wf_local_c a) d c c0) as Hs.
      pose proof (Hsr _ _ _ _ Hs HA) as Hsp.
      rewrite is_sprop_subst_instance in Hsp. cbn in Hsp.
      unfold merase; cbn.
      pose proof (is_sprop_ind_declared wfΣ (proj1 d)) as Hsi; cbn in Hsi.
      rewrite Hsi, Hsp. constructor.
    - (* type_Case *)
      destruct qt; try (cbn in He; discriminate).
      rewrite forget_qCase_eq in He. injection He as <- -> -> _.
      match goal with Hs : _ |- _ =>
        pose proof (case_side_conditions_of_c Hs) as [_ _ _ _ _ _ _ _ _ _ _ Hps_eq] end.
      match goal with Ht : typing Σ Γ (case_type _ _ _ _) (tSort ps) |- _ =>
        pose proof (Hsr _ _ _ _ Ht HA) as Hsp end.
      cbn in Hsp, Hps_eq. unfold merase. rewrite merase0_qCase_eq.
      rewrite Hps_eq, Hsp. constructor.
    - (* type_Proj *)
      destruct qt; cbn in He; try discriminate. injection He as <- <- _ <- ->.
      pose proof (Hsr _ _ _ _ Hty2 HA) as Hsp. cbn in Hsp.
      unfold merase; cbn. rewrite Hsp. constructor.
    - (* type_Fix *)
      destruct qt; cbn in He; try discriminate. injection He as Hmap <-.
      assert (Hnth' : exists d', nth_error mfix0 n = Some d' /\ forget_def forget d' = decl).
      { pose proof e as e'. rewrite Hmap, nth_error_map in e'.
        destruct (nth_error mfix0 n) as [d'|] eqn:Hn; [| discriminate].
        cbn in e'. injection e' as <-. exists d'; auto. }
      destruct Hnth' as [d' [Hn' <-]].
      pose proof (conv_boundary_dtype_sorting (All_def_type_of_c a0) e) as Hs.
      pose proof (Hsr _ _ _ _ Hs HA) as Hsp. cbn in Hsp.
      unfold merase; cbn. rewrite Hn', Hsp. constructor.
    - (* type_Conv *)
      pose proof (Hsr _ _ _ _ Hty2 HA) as Hsp. cbn in Hsp.
      assert (Hs : s = sSProp) by (destruct s; cbn in Hsp; try reflexivity; discriminate).
      subst s.
      destruct (conv_typing wfΣ Γ _ _ _ c) as [HA0 _].
      exact (IHHty1 wfΣ wfM Hsr qt σ He Hok HA0).
    - (* type_Up *)
      destruct qt; cbn in He; try discriminate. injection He as <- <- ->.
      assert (Hsup : typing Σ Γ (tSort s') (tSort (Sort.super s'))).
      { apply type_Sort; [exact (typing_wf_local Hty) | exact w]. }
      pose proof (Hsr _ _ _ _ Hsup HA) as Hsp.
      destruct s'; cbn in Hsp; discriminate.
    - (* type_Raise *)
      pose proof (type_Up _ _ _ _ _ Hty2 w l) as Hup.
      pose proof (Hsr _ _ _ _ Hup HA) as Hsp. cbn in Hsp.
      rewrite <- (leq_sort_is_sprop l) in Hsp.
      assert (Hs : s = sSProp) by (destruct s; cbn in Hsp; try reflexivity; discriminate).
      subst s.
      exact (IHHty1 wfΣ wfM Hsr qt σ He Hok Hty2).
    - (* type_Lower *)
      pose proof (Hsr _ _ _ _ Hty2 HA) as Hsp. cbn in Hsp.
      rewrite (leq_sort_is_sprop l) in Hsp.
      assert (Hs' : s' = sSProp) by (destruct s'; cbn in Hsp; try reflexivity; discriminate).
      subst s'.
      exact (IHHty1 wfΣ wfM Hsr qt σ He Hok (type_Up _ _ _ _ _ Hty2 w l)).
  Qed.

  (** ** Context Environment Agreement and Local Let-Unfolding *)

  Lemma env_of_ctx_sprop_ok Γ :
    env_sprop_ok Σ Μ (forget_ctx Γ) (env_of_ctx Σ Μ Γ).
  Proof.
    induction Γ as [| d Γ' IH]; intros [| n] decl Hnth Hsp; cbn in *; try discriminate.
    - injection Hnth as <-. cbn in Hsp.
      destruct d.(qd_body); rewrite Hsp; constructor.
    - destruct d.(qd_body) as [b|]; [exact (IH _ _ Hnth Hsp) |].
      destruct (Sort.is_sprop d.(qd_sort)); [exact (IH _ _ Hnth Hsp) |].
      change mBox with (mren S mBox).
      apply mred_ren; [exact Hdc | exact (IH _ _ Hnth Hsp)].
  Qed.

  Lemma mjoin_ren ξ t u :
    mjoin qδ t u -> mjoin qδ (mren ξ t) (mren ξ u).
  Proof.
    intros [w [H1 H2]]. exists (mren ξ w); split; apply mred_ren; [exact Hdc | exact H1 | exact Hdc | exact H2].
  Qed.

  Lemma mjoin_subst1 v1 v2 t1 t2 :
    mjoin qδ v1 v2 ->
    mjoin qδ t1 t2 ->
    mjoin qδ (msubst1 v1 t1) (msubst1 v2 t2).
  Proof.
    intros [wv [Hv1 Hv2]] [wt [Ht1 Ht2]].
    exists (msubst1 wv wt). split; unfold msubst1; apply mred_subst; try exact Hdc;
      try assumption; intros [| n]; cbn; [exact Hv1 | constructor | exact Hv2 | constructor].
  Qed.

  Lemma env_of_ctx_rel_join Γ i decl body :
    wf_local Σ (forget_ctx Γ) ->
    nth_error Γ i = Some decl ->
    decl.(qd_body) = Some body ->
    mjoin qδ (env_of_ctx Σ Μ Γ i) (merase Σ Μ (env_of_ctx Σ Μ Γ) (qlift0 (S i) body)).
  Proof.
    revert i decl body.
    induction Γ as [| d Γ' IH]; intros [| i] decl body Hwf Hnth Hbody; cbn in *; try discriminate.
    - injection Hnth as <-. rewrite Hbody.
      rewrite merase_qlift0.
      replace (merase Σ Μ (fun j => mscons (if Sort.is_sprop d.(qd_sort) then mBox else merase Σ Μ (env_of_ctx Σ Μ Γ') body) (env_of_ctx Σ Μ Γ') (S j)) body)
        with (merase Σ Μ (env_of_ctx Σ Μ Γ') body) by reflexivity.
      destruct (Sort.is_sprop d.(qd_sort)) eqn:Hsp; [| apply mjoin_refl].
      unfold forget_decl, forget_decl_gen in Hwf. rewrite Hbody in Hwf. cbn in Hwf.
      inversion Hwf as [| | ? ? ? ? ? Hwf' Hdef]; subst.
      destruct Hdef as [Hbd [s0 [Hty [[Heqs _]]]]]. cbn in Hbd, Hty, Heqs.
      subst s0.
      assert (Hsd : d.(qd_sort) = sSProp) by (destruct d.(qd_sort); cbn in Hsp; try reflexivity; discriminate).
      rewrite Hsd in Hty.
      apply mjoin_sym, mjoin_of_mred.
      eapply irrel_merase_box; [apply env_of_ctx_sprop_ok | exact Hbd |].
      exists sSProp. split; [exact Hty | constructor; reflexivity].
    - assert (Hwf' : wf_local Σ (forget_ctx Γ')) by (inversion Hwf; assumption).
      pose proof (IH i decl body Hwf' Hnth Hbody) as Hih.
      rewrite merase_qlift0 in Hih |- *.
      destruct d.(qd_body) as [b0|].
      + exact Hih.
      + destruct (Sort.is_sprop d.(qd_sort)).
        * exact Hih.
        * unfold up_sub. cbn [Nat.add].
          replace (merase Σ Μ (fun j => mren S (env_of_ctx Σ Μ Γ' (S (i + j)))) body)
            with (mren S (merase Σ Μ (fun j => env_of_ctx Σ Μ Γ' (S i + j)) body)).
          -- apply mjoin_ren, Hih.
          -- unfold merase. rewrite mren_msubst. apply msubst_ext. intros j; reflexivity.
  Qed.

  (** ** SProp Record Projections Have SProp Field Sorts *)

  Lemma smash_context_prefix_base (Δ2 acc : context) m k d :
    m <= #|acc| ->
    (forall j d', j < m -> nth_error acc j = Some d' -> d'.(decl_body) = None -> d'.(decl_sort) = sSProp) ->
    k < m ->
    nth_error (smash_context acc Δ2) k = Some d ->
    d.(decl_body) = None ->
    d.(decl_sort) = sSProp.
  Proof.
    revert acc m k d.
    induction Δ2 as [| [na [b|] ty s] Δ2 IH]; intros acc m k d Hm Hacc Hlt Hnth Hbd; cbn in *.
    - exact (Hacc k d Hlt Hnth Hbd).
    - refine (IH _ m k d _ _ Hlt Hnth Hbd).
      + rewrite subst_context_length. exact Hm.
      + intros j d' Hj Hn Hb.
        assert (Hsc : forall (l : context) s0 k0 j0 d',
          nth_error (subst_context s0 k0 l) j0 = Some d' ->
          exists d0, nth_error l j0 = Some d0 /\ (d'.(decl_body) = None -> d0.(decl_body) = None) /\ d'.(decl_sort) = d0.(decl_sort)).
        { induction l as [| d1 l1 IHl]; intros s0 k0 [| j0] d0 Hn0; cbn in *; try discriminate.
          - rewrite subst_context_snoc in Hn0; cbn in Hn0.
            injection Hn0 as <-. exists d1. repeat split; cbn; try reflexivity.
            unfold subst_decl, map_decl; cbn. destruct d1.(decl_body); cbn; congruence.
          - rewrite subst_context_snoc in Hn0; cbn in Hn0.
            exact (IHl s0 k0 j0 d0 Hn0). }
        destruct (Hsc _ _ _ _ _ Hn) as [d0 [H0 [Hb_eq Hs_eq]]].
        exact (eq_trans Hs_eq (Hacc j d0 Hj H0 (Hb_eq Hb))).
    - refine (IH _ m k d _ _ Hlt Hnth Hbd).
      + rewrite length_app. eapply Nat.le_trans; [exact Hm | apply Nat.le_add_r].
      + intros j d' Hj Hn Hb.
        rewrite nth_error_app1 in Hn; [| eapply Nat.lt_le_trans; [exact Hj | exact Hm]].
        exact (Hacc j d' Hj Hn Hb).
  Qed.

  Lemma smash_context_prefix_assumptions_prop (Δ1 Δ2 acc : context) k d :
    assumptions_prop Δ1 ->
    assumptions_prop acc ->
    k < context_assumptions Δ1 + #|acc| ->
    nth_error (smash_context acc (Δ1 ++ Δ2)) k = Some d ->
    d.(decl_body) = None ->
    d.(decl_sort) = sSProp.
  Proof.
    revert Δ2 acc k d.
    induction Δ1 as [| [na [b|] ty s] Δ1 IH]; intros Δ2 acc k d HΔ1 Hacc Hlt Hnth Hbd; cbn in *.
    - eapply (smash_context_prefix_base Δ2 acc #|acc| k d (le_n _)); [| exact Hlt | exact Hnth | exact Hbd].
      intros j d' _ Hn Hb. unfold assumptions_prop in Hacc. rewrite Forall_forall in Hacc.
      exact (Hacc d' (nth_error_In _ _ Hn) Hb).
    - refine (IH Δ2 _ k d (Forall_inv_tail HΔ1) _ _ Hnth Hbd).
      + unfold subst_context, fold_context_k. apply assumptions_prop_fold. exact Hacc.
      + rewrite subst_context_length. exact Hlt.
    - refine (IH Δ2 _ k d (Forall_inv_tail HΔ1) _ _ Hnth Hbd).
      + unfold assumptions_prop in *. apply List.Forall_app. split; [exact Hacc | constructor; [intros _; exact (Forall_inv HΔ1 eq_refl) | constructor]].
      + rewrite length_app. cbn [Datatypes.length].
        replace (context_assumptions Δ1 + (#|acc| + 1)) with (S (context_assumptions Δ1 + #|acc|)) by lia.
        exact Hlt.
  Qed.

  Lemma sprop_proj_ind_sort {p mdecl idecl cdecl pdecl} :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    Sort.is_sprop idecl.(ind_sort) = true ->
    Sort.is_sprop pdecl.(proj_sort) = true.
  Proof.
    intros Hdecl Hsp.
    destruct (on_declared_projection (wfΣ := wfΣ) Hdecl) as [[Hctors _] [Honp [Hlt [_ Hprojs]]]].
    destruct Hprojs as [_ Hnoidx Helim _ _ _].
    assert (Hrel : idecl.(ind_relevance) = Irrelevant).
    { pose proof (ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) (proj1 (proj1 Hdecl))).2) as Hr.
      destruct idecl.(ind_sort); cbn in Hsp, Hr; try discriminate. symmetry. exact Hr. }
    assert (Hkelim : forall s, is_allowed_ind_elimination idecl.(ind_kelim) s).
    { intros s. rewrite Helim. reflexivity. }
    assert (Hidx : idecl.(ind_indices) = []).
    { destruct idecl.(ind_indices); cbn in Hnoidx; [reflexivity | lia]. }
    assert (Hctor0 : nth_error idecl.(ind_ctors) 0 = Some cdecl) by (rewrite Hctors; reflexivity).
    pose proof (irrelevant_constructor_fields_no_indices (wfΣ := wfΣ) (proj1 (proj1 Hdecl)) Hrel Hkelim Hctor0 Hidx) as Hfields.
    unfold on_projection in Honp.
    destruct (nth_error (smash_context [] (cdecl.(cstr_args) ++ mdecl.(ind_params)))
                (context_assumptions cdecl.(cstr_args) - S p.(proj_arg))) as [decl|] eqn:Hnth; [| contradiction].
    destruct Honp as [_ _ Hpsort _].
    assert (Hbd : decl.(decl_body) = None).
    { assert (Hall : forall (Γ2 Γ1 : context),
        Forall (fun x => x.(decl_body) = None) Γ1 ->
        Forall (fun x => x.(decl_body) = None) (smash_context Γ1 Γ2)).
      { induction Γ2 as [| [na [b|] ty s] Γ2 IH]; intros Γ1 H1; cbn; [exact H1 | |].
        - apply IH.
          induction Γ1 as [| d1 Γ1' IH1]; cbn; [constructor |].
          rewrite subst_context_snoc. constructor; [| exact (IH1 (Forall_inv_tail H1))].
          unfold subst_decl, map_decl; cbn. rewrite (Forall_inv H1). reflexivity.
        - apply IH. apply List.Forall_app. split; [exact H1 | constructor; [reflexivity | constructor]]. }
      pose proof (Hall (cdecl.(cstr_args) ++ mdecl.(ind_params)) [] (Forall_nil _)) as Hall'.
      rewrite Forall_forall in Hall'. exact (Hall' decl (nth_error_In _ _ Hnth)). }
    pose proof (smash_context_prefix_assumptions_prop cdecl.(cstr_args) mdecl.(ind_params) []
                  (context_assumptions cdecl.(cstr_args) - S p.(proj_arg)) decl Hfields (Forall_nil _) ltac:(lia) Hnth Hbd) as Hsdecl.
    rewrite Hpsort, Hsdecl. reflexivity.
  Qed.

  (** ** Helper Lemmas for [qconv_Fix_red] and [qconv_Beta] *)

  Lemma merase_qmkApps_mjoin σ f1 f2 args :
    mjoin qδ (merase Σ Μ σ f1) (merase Σ Μ σ f2) ->
    mjoin qδ (merase Σ Μ σ (qmkApps f1 args)) (merase Σ Μ σ (qmkApps f2 args)).
  Proof.
    revert f1 f2.
    induction args as [| a args' IH]; intros f1 f2 Hf; cbn; [exact Hf |].
    apply IH.
    unfold merase; cbn.
    destruct (Sort.is_sprop a.(qaa_scod)); [apply mjoin_refl |].
    destruct (Sort.is_sprop a.(qaa_sdom)); cbn [msubst_fn].
    - apply mjoin_appS, Hf.
    - apply mjoin_app; [exact Hf | apply mjoin_refl].
  Qed.

  Lemma typing_qmkApps_head_app Γ f a args T :
    typing Σ Γ (forget (qmkApps f (a :: args))) T ->
    typing Σ Γ (forget f) (tProd a.(qaa_name) a.(qaa_sdom) a.(qaa_scod) (forget a.(qaa_dom)) (forget a.(qaa_cod))) *
    typing Σ Γ (tProd a.(qaa_name) a.(qaa_sdom) a.(qaa_scod) (forget a.(qaa_dom)) (forget a.(qaa_cod)))
               (tSort (Sort.sort_of_product a.(qaa_sdom) a.(qaa_scod))).
  Proof.
    revert f a args T.
    assert (Hstep : forall t args T,
      typing Σ Γ (forget (qmkApps t args)) T ->
      { T1 & typing Σ Γ (forget t) T1 }).
    { intros t args0. revert t.
      induction args0 as [| b bs IH]; intros t T0 H; cbn in H.
      - exists T0. exact H.
      - destruct (IH _ _ H) as [T1 Ht1].
        remember (forget (qApp b.(qaa_name) b.(qaa_mult) b.(qaa_sdom) b.(qaa_scod) b.(qaa_dom) b.(qaa_cod) t b.(qaa_arg))) as e eqn:He.
        clear IH H wfΣ wfM Hsr.
        induction Ht1; cbn in He; try discriminate.
        + injection He as _ _ _ _ _ Hft _. rewrite <- Hft. eexists; exact Ht1_2.
        + exact (IHHt1_1 He).
        + exact (IHHt1_1 He).
        + exact (IHHt1_1 He). }
    intros f a args T H.
    cbn in H.
    destruct (Hstep _ args T H) as [T0 Ht0].
    remember (forget (qApp a.(qaa_name) a.(qaa_mult) a.(qaa_sdom) a.(qaa_scod) a.(qaa_dom) a.(qaa_cod) f a.(qaa_arg))) as e eqn:He.
    clear Hstep H wfΣ wfM Hsr.
    induction Ht0; cbn in He; try discriminate.
    - injection He as -> -> -> -> -> -> ->.
      split; [exact Ht0_2 | eapply type_Prod; eassumption].
    - exact (IHHt0_1 He).
    - exact (IHHt0_1 He).
    - exact (IHHt0_1 He).
  Qed.

  Lemma qtype_Proj_eq_sort Γ σ p u pars fm s c T mdecl idecl cdecl pdecl :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    qtyping Σ Μ Γ σ (qProj p u pars fm s c) T ->
    eq_sort Σ (subst_instance_sort u pdecl.(proj_sort)) s.
  Proof.
    intros Hdecl Hty.
    remember (qProj p u pars fm s c) as t eqn:Heq.
    revert Γ σ t T Hty Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 Hty Heq. destruct Hty; try discriminate.
    - clear IH. injection Heq as <- <- <- <- <- <-.
      assert (Hp_eq : pdecl0 = pdecl).
      { pose proof (qdeclared_projection_pcuic q) as Hdecl0.
        unshelve eapply declared_projection_to_gen in Hdecl; tea.
        unshelve eapply declared_projection_to_gen in Hdecl0; tea.
        destruct (declared_projection_inj Hdecl0 Hdecl) as [_ [_ [_ ->]]]. reflexivity. }
      subst pdecl0. exact e2.
    - exact (IH _ _ _ _ Hty1 Heq).
    - exact (IH _ _ _ _ Hty1 Heq).
    - exact (IH _ _ _ _ Hty1 Heq).
  Qed.

  Lemma mpar_comp_qfix_subst σ mfix bodies :
    bodies = List.map (fun d' => if Sort.is_sprop d'.(qdef_sort) then mBox
                                 else msubst_fn (up_sub_k #|mfix| σ) (merase0 Σ Μ d'.(qdef_body))) mfix ->
    Forall2 (mpar_comp qδ) (mfix_subst bodies) (List.map (merase Σ Μ σ) (qfix_subst mfix)).
  Proof.
    intros ->.
    unfold mfix_subst, qfix_subst. rewrite length_map.
    set (bodies := List.map (fun d' => if Sort.is_sprop d'.(qdef_sort) then mBox
                                       else msubst_fn (up_sub_k #|mfix| σ) (merase0 Σ Μ d'.(qdef_body))) mfix).
    assert (Hlen : forall n, n <= #|mfix| ->
      Forall2 (mpar_comp qδ)
        ((fix aux m := match m with 0 => [] | S m => mFix bodies m :: aux m end) n)
        (List.map (merase Σ Μ σ) ((fix aux m := match m with 0 => [] | S m => qFix mfix m :: aux m end) n))).
    { induction n as [| n IH]; intros Hle; cbn; [constructor |].
      constructor; [| apply IH; lia].
      unfold merase; cbn.
      destruct (nth_error mfix n) as [dj|] eqn:Hnj.
      - destruct (Sort.is_sprop dj.(qdef_sort)) eqn:Hsp.
        + cbn [msubst_fn]. change mBox with (msubst0 (mfix_subst bodies) mBox).
          eapply mpc_fix_red; [apply Forall2_refl_gen, Forall_forall; intros; apply mpar_comp_refl |].
          unfold bodies. rewrite nth_error_map, Hnj. cbn. rewrite Hsp. reflexivity.
        + cbn [msubst_fn]. rewrite map_map, length_map.
          replace (List.map (fun x => msubst_fn (up_sub_k #|mfix| σ)
                     (if Sort.is_sprop x.(qdef_sort) then mBox else merase0 Σ Μ x.(qdef_body))) mfix)
            with bodies.
          * apply mpar_comp_refl.
          * unfold bodies. apply map_ext. intros d'. destruct (Sort.is_sprop d'.(qdef_sort)); reflexivity.
      - exfalso. apply nth_error_None in Hnj. lia. }
    exact (Hlen #|mfix| (le_n _)).
  Qed.

  (** ** Helper Lemmas for [qconv_Case] and [qconv_Iota] *)

  Lemma mjoin_subst_list l1 l2 σ t1 t2 :
    Forall2 (mjoin qδ) l1 l2 ->
    mjoin qδ t1 t2 ->
    mjoin qδ (msubst_fn (mscons_list l1 σ) t1) (msubst_fn (mscons_list l2 σ) t2).
  Proof.
    intros Hl [wt [Ht1 Ht2]].
    assert (Hex : exists lw, Forall2 (mred qδ) l1 lw /\ Forall2 (mred qδ) l2 lw).
    { induction Hl as [| x y xs ys [w [Hx Hy]] _ [ws [H1 H2]]].
      - exists []; split; constructor.
      - exists (w :: ws); split; constructor; assumption. }
    destruct Hex as [lw [H1 H2]].
    exists (msubst_fn (mscons_list lw σ) wt).
    split; apply mred_subst; try exact Hdc; try assumption; intros i; unfold mscons_list.
    - rewrite (Forall2_length_eq H1).
      destruct (nth_error l1 i) as [v|] eqn:Hi.
      + destruct (Forall2_nth_error_l H1 Hi) as [w [Hw Hvw]]. rewrite Hw. exact Hvw.
      + destruct (nth_error lw i) as [w|] eqn:Hw.
        * exfalso. destruct (Forall2_nth_error_r H1 Hw) as [v [Hv _]]. congruence.
        * constructor.
    - rewrite (Forall2_length_eq H2).
      destruct (nth_error l2 i) as [v|] eqn:Hi.
      + destruct (Forall2_nth_error_l H2 Hi) as [w [Hw Hvw]]. rewrite Hw. exact Hvw.
      + destruct (nth_error lw i) as [w|] eqn:Hw.
        * exfalso. destruct (Forall2_nth_error_r H2 Hw) as [v [Hv _]]. congruence.
        * constructor.
  Qed.

  Lemma mbranch_subst_list_mjoin f params1 params2 bctx n :
    Forall2 (mjoin qδ) params1 params2 ->
    Forall2 (mjoin qδ)
      (mbranch_subst_list_gen f params1 bctx n)
      (mbranch_subst_list_gen f params2 bctx n).
  Proof.
    intros Hpars. revert n.
    induction bctx as [| [na ρ ds [b|] ty] vs IH]; intros n;
      cbn [mbranch_subst_list_gen qd_body qd_sort].
    - constructor.
    - constructor; [| apply IH].
      destruct (Sort.is_sprop ds); [apply mjoin_refl |].
      set (k := qcontext_assumptions vs + n).
      assert (Hrpars : Forall2 (mjoin qδ)
        (List.map (mren (Nat.add k)) (List.rev params1))
        (List.map (mren (Nat.add k)) (List.rev params2))).
      { apply Forall2_map, Forall2_rev.
        eapply Forall2_impl_gen; [exact Hpars | intros x y Hxy; apply mjoin_ren, Hxy]. }
      assert (Happ : Forall2 (mjoin qδ)
        (mbranch_subst_list_gen f params1 vs n ++ List.map (mren (Nat.add k)) (List.rev params1))
        (mbranch_subst_list_gen f params2 vs n ++ List.map (mren (Nat.add k)) (List.rev params2))).
      { apply Forall2_app; [apply IH | exact Hrpars]. }
      assert (Hms : forall l1 l2 x,
        mscons_list l1 (mscons_list l2 (fun _ => mBox)) x =
        mscons_list (l1 ++ l2) (fun _ => mBox) x).
      { intros l1 l2 x. unfold mscons_list.
        destruct (Nat.ltb x #|l1|) eqn:Hlt.
        - apply Nat.ltb_lt in Hlt. rewrite nth_error_app1; [| exact Hlt].
          destruct (nth_error l1 x) eqn:Hx; [reflexivity | exfalso; apply nth_error_None in Hx; lia].
        - apply Nat.ltb_ge in Hlt. rewrite nth_error_app2; [| exact Hlt].
          destruct (nth_error l1 x) eqn:Hx.
          + exfalso. assert (x < #|l1|) by (apply nth_error_Some; congruence). lia.
          + destruct (nth_error l2 (x - #|l1|)); reflexivity. }
      rewrite (msubst_ext _ _ _ (Hms _ _)), (msubst_ext _ _ _ (Hms _ _)).
      apply mjoin_subst_list; [exact Happ | apply mjoin_refl].
    - constructor; [apply mjoin_refl | apply IH].
  Qed.

  Fixpoint qctx_rel_ren (Δ : qcontext) (n : nat) (i : nat) : nat :=
    match Δ with
    | [] => n + i
    | d :: vs =>
        match d.(qd_body) with
        | Some _ => qctx_rel_ren vs n i
        | None =>
            if Sort.is_sprop d.(qd_sort) then qctx_rel_ren vs (S n) i
            else match i with
                 | 0 => n
                 | S i' => qctx_rel_ren vs (S n) i'
                 end
        end
    end.

  Lemma env_of_ctx_inst_case_ren params u bctx Γ n :
    closedn_ctx #|params| (forget_ctx bctx) = true ->
    forall i,
      mren (qctx_rel_ren bctx n)
        (env_of_ctx Σ Μ (qinst_case_context params u bctx ++ Γ) i) =
      mscons_list
        (mbranch_subst_list_gen (merase0 Σ Μ)
           (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) params) bctx n)
        (fun j => mren (Nat.add (qcontext_assumptions bctx + n)) (env_of_ctx Σ Μ Γ j)) i.
  Proof.
    revert n.
    induction bctx as [| [na ρ ds [b|] ty] vs IH]; intros n Hcl i.
    - cbn [qinst_case_context qsubst_instance_ctx qsubst_ctx List.map app
           qctx_rel_ren qcontext_assumptions mbranch_subst_list_gen].
      unfold mscons_list. destruct i; cbn [nth_error length]; rewrite ?Nat.sub_0_r;
        apply mren_ext; intros x; reflexivity.
    - cbn [forget_ctx List.map test_context_k] in Hcl.
      apply andb_true_iff in Hcl as [Hcl_vs Hcl_d].
      unfold forget_decl, forget_decl_gen, test_decl in Hcl_d; cbn in Hcl_d.
      apply andb_true_iff in Hcl_d as [Hcl_b _].
      rewrite forget_ctx_length in Hcl_b.
      cbn [qinst_case_context qsubst_instance_ctx qsubst_ctx List.map app
           qsubst_instance_decl qsubst_decl qd_body qd_sort qd_name qd_mult qd_type
           option_map env_of_ctx qctx_rel_ren qcontext_assumptions mbranch_subst_list_gen].
      rewrite length_map, Nat.add_0_r, is_sprop_subst_instance.
      change (qsubst_ctx (List.rev params) 0 (List.map (qsubst_instance_decl u) vs)) with (qinst_case_context params u vs).
      destruct i as [| i']; cbn [mscons mscons_list nth_error].
      + destruct (Sort.is_sprop ds); [reflexivity |].
        set (k := qcontext_assumptions vs + n).
        set (s := mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) params) vs n).
        assert (Hs_len : #|s| = #|vs|) by apply mbranch_subst_list_length.
        unfold merase. rewrite merase0_qsubst, merase0_qsubst_instance, mren_msubst, msubst_comp.
        eapply msubst_ext_closedn; [| apply merase0_mclosedn, Hcl_b].
        intros m Hmlt.
        unfold qsubst_sub, mscons_list. rewrite Hs_len.
        destruct (Nat.leb #|vs| m) eqn:Hle.
        * apply Nat.leb_le in Hle.
          destruct (nth_error s m) as [v|] eqn:Hm.
          { exfalso. assert (m < #|s|) by (apply nth_error_Some; congruence). rewrite Hs_len in H. lia. }
          rewrite <- List.map_rev, !nth_error_map.
          destruct (nth_error (List.rev params) (m - #|vs|)) as [par|] eqn:Hpar; cbn [option_map].
          -- unfold merase. rewrite msubst_mren, !mren_msubst. apply msubst_ext. intros x. cbn beta.
             specialize (IH n Hcl_vs (#|vs| + x)).
             etransitivity; [exact IH |]. unfold mscons_list.
             change (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) params) vs n) with s.
             destruct (nth_error s (#|vs| + x)) as [v|] eqn:Hx.
             ++ exfalso. assert (#|vs| + x < #|s|) by (apply nth_error_Some; congruence).
                rewrite Hs_len in H. lia.
             ++ rewrite Hs_len. replace (#|vs| + x - #|vs|) with x by lia. reflexivity.
          -- exfalso. apply nth_error_None in Hpar. rewrite List.length_rev in Hpar. lia.
        * apply Nat.leb_gt in Hle.
          specialize (IH n Hcl_vs m).
          etransitivity; [exact IH |]. unfold mscons_list.
          change (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) params) vs n) with s.
          destruct (nth_error s m) as [v|] eqn:Hm; [reflexivity |].
          exfalso. apply nth_error_None in Hm. rewrite Hs_len in Hm. lia.
      + specialize (IH n Hcl_vs i'). etransitivity; [exact IH |].
        unfold mscons_list. cbn [nth_error length].
        destruct (nth_error (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) params) vs n) i');
          reflexivity.
    - cbn [forget_ctx List.map test_context_k] in Hcl.
      apply andb_true_iff in Hcl as [Hcl_vs _].
      cbn [qinst_case_context qsubst_instance_ctx qsubst_ctx List.map app
           qsubst_instance_decl qsubst_decl qd_body qd_sort qd_name qd_mult qd_type
           option_map env_of_ctx qctx_rel_ren qcontext_assumptions mbranch_subst_list_gen].
      rewrite is_sprop_subst_instance.
      change (qsubst_ctx (List.rev params) 0 (List.map (qsubst_instance_decl u) vs)) with (qinst_case_context params u vs).
      replace (S (qcontext_assumptions vs) + n) with (qcontext_assumptions vs + S n) by lia.
      destruct (Sort.is_sprop ds).
      + destruct i as [| i']; [reflexivity |].
        specialize (IH (S n) Hcl_vs i'). etransitivity; [exact IH |].
        unfold mscons_list. cbn [nth_error length].
        destruct (nth_error (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) params) vs (S n)) i');
          reflexivity.
      + destruct i as [| i']; [reflexivity |].
        cbn [up_sub]. rewrite mren_comp.
        change (fun x => qctx_rel_ren vs (S n) x) with (qctx_rel_ren vs (S n)).
        specialize (IH (S n) Hcl_vs i'). etransitivity; [exact IH |].
        unfold mscons_list. cbn [nth_error length].
        destruct (nth_error (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) params) vs (S n)) i');
          reflexivity.
  Qed.

  Lemma subslet_sprop_mred Γ Δ ts :
    wf_local Σ (forget_ctx Γ ,,, forget_ctx Δ) ->
    subslet Σ (forget_ctx Γ) (List.map forget ts) (forget_ctx Δ) ->
    Forall2 (fun t d => Sort.is_sprop d.(qd_sort) = true ->
                        mred qδ (merase Σ Μ (env_of_ctx Σ Μ Γ) t) mBox) ts Δ.
  Proof.
    revert ts.
    induction Δ as [| [na ρ ds [b|] ty] vs IH]; intros [| t ts'] Hwf Hsub;
      cbn [forget_ctx List.map app_context] in Hwf, Hsub;
      try (inversion Hsub; fail).
    - constructor.
    - inversion Hwf as [| | ? ? ? ? ? Hwf_vs Hdef]; subst.
      inversion Hsub as [| | ? ? ? ? ? ? Hsub_vs Hty_t]; subst.
      constructor; [| exact (IH ts' Hwf_vs Hsub_vs)].
      intros Hsp. cbn in Hsp.
      assert (Hds : ds = sSProp) by (destruct ds; cbn in Hsp; try reflexivity; discriminate).
      subst ds.
      destruct Hdef as [_ [s0 [Hty_ty [[Heqs _]]]]]. cbn in Hty_ty, Heqs. subst s0.
      pose proof (substitution (wfΣ := wfΣ) (Δ := []) Hsub_vs Hty_ty) as Hsub_ty.
      cbn in Hsub_ty. rewrite H in Hty_t.
      eapply irrel_merase_box; [apply env_of_ctx_sprop_ok | exact Hty_t |].
      exists sSProp; split; [exact Hsub_ty | constructor; reflexivity].
    - inversion Hwf as [| ? ? ? ? Hwf_vs Hty_decl |]; subst.
      inversion Hsub as [| ? ? ? ? ? ? Hsub_vs Hty_t |]; subst.
      constructor; [| exact (IH ts' Hwf_vs Hsub_vs)].
      intros Hsp. cbn in Hsp.
      assert (Hds : ds = sSProp) by (destruct ds; cbn in Hsp; try reflexivity; discriminate).
      subst ds.
      destruct Hty_decl as [_ [s0 [Hty_ty [[Heqs _]]]]]. cbn in Hty_ty, Heqs. subst s0.
      pose proof (substitution (wfΣ := wfΣ) (Δ := []) Hsub_vs Hty_ty) as Hsub_ty.
      cbn in Hsub_ty.
      eapply irrel_merase_box; [apply env_of_ctx_sprop_ok | exact Hty_t |].
      exists sSProp; split; [exact Hsub_ty | constructor; reflexivity].
  Qed.

  Lemma mbranch_iota_mred Γ params u bctx cargs n :
    let σ := env_of_ctx Σ Μ Γ in
    let Δ := qinst_case_context params u bctx in
    #|cargs| = qcontext_assumptions bctx + n ->
    closedn_ctx #|params| (forget_ctx bctx) = true ->
    Forall2 (fun t d => Sort.is_sprop d.(qd_sort) = true -> mred qδ (merase Σ Μ σ t) mBox)
      (List.map (qsubst0 cargs) (qextended_subst Δ n)) Δ ->
    Forall2 (mred qδ)
      (List.map (fun e => merase Σ Μ σ (qsubst0 cargs e)) (qextended_subst Δ n))
      (List.map (msubst0 (List.map (merase Σ Μ σ) cargs))
        (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ σ) params) bctx n)).
  Proof.
    intros σ Δ. subst σ Δ. revert n.
    induction bctx as [| [na ρ ds [b|] ty] vs IH]; intros n Hlen Hcl Hsprop.
    - constructor.
    - cbn [forget_ctx List.map test_context_k] in Hcl.
      apply andb_true_iff in Hcl as [Hcl_vs Hcl_d].
      unfold forget_decl, forget_decl_gen, test_decl in Hcl_d; cbn in Hcl_d.
      apply andb_true_iff in Hcl_d as [Hcl_b _].
      rewrite forget_ctx_length in Hcl_b.
      cbn [qinst_case_context qsubst_instance_ctx qsubst_ctx List.map
           qsubst_instance_decl qsubst_decl qd_body qd_sort qd_name qd_mult qd_type
           option_map qextended_subst qcontext_assumptions mbranch_subst_list_gen] in Hlen, Hsprop |- *.
      change (qsubst_ctx (List.rev params) 0 (List.map (qsubst_instance_decl u) vs)) with (qinst_case_context params u vs) in Hsprop |- *.
      inversion Hsprop as [| ? ? ? ? Hhd Htl]; subst.
      rewrite length_map, Nat.add_0_r in Hhd |- *.
      assert (Hass_Δ : qcontext_assumptions (qinst_case_context params u vs) = qcontext_assumptions vs).
      { clear. unfold qinst_case_context.
        induction vs as [| [? ? ? [?|] ?] vs' IHv]; cbn; [reflexivity | exact IHv | f_equal; exact IHv]. }
      constructor; [| exact (IH n Hlen Hcl_vs Htl)].
      destruct (Sort.is_sprop ds) eqn:Hsp.
      + cbn [msubst0 msubst_fn]. apply Hhd. cbn. rewrite is_sprop_subst_instance. exact Hsp.
      + set (σ := env_of_ctx Σ Μ Γ).
        set (k := qcontext_assumptions vs + n).
        set (Δ_vs := qinst_case_context params u vs).
        set (R_vs := List.map (fun e => merase Σ Μ σ (qsubst0 cargs e)) (qextended_subst Δ_vs n)).
        set (L_vs := List.map (msubst0 (List.map (merase Σ Μ σ) cargs))
                       (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ σ) params) vs n)).
        assert (Hvs_len : #|qextended_subst Δ_vs n| = #|vs|).
        { rewrite qextended_subst_length. unfold Δ_vs, qinst_case_context.
          rewrite qsubst_ctx_length, qsubst_instance_ctx_length. reflexivity. }
        assert (HR_eq :
          merase Σ Μ σ (qsubst0 cargs (qsubst (qextended_subst Δ_vs n) 0
            (qlift (qcontext_assumptions Δ_vs + n) #|qextended_subst Δ_vs n|
              (qsubst (List.rev params) #|vs| (qsubst_instance u b))))) =
          msubst_fn (mscons_list R_vs (mscons_list (List.map (merase Σ Μ σ) (List.rev params)) (fun _ => mBox)))
            (merase0 Σ Μ b)).
        { rewrite merase_qsubst0. unfold merase.
          change (merase Σ Μ (mscons_list (List.map (merase Σ Μ σ) cargs) σ) _)
            with (msubst_fn (mscons_list (List.map (merase Σ Μ σ) cargs) σ)
                   (merase0 Σ Μ (qsubst (qextended_subst Δ_vs n) 0
                     (qlift (qcontext_assumptions Δ_vs + n) #|qextended_subst Δ_vs n|
                       (qsubst (List.rev params) #|vs| (qsubst_instance u b)))))).
          rewrite merase0_qsubst, merase0_qlift, merase0_qsubst, merase0_qsubst_instance.
          rewrite !msubst_comp, msubst_mren, msubst_comp.
          eapply msubst_ext_closedn; [| apply merase0_mclosedn, Hcl_b].
          intros m Hmlt.
          unfold qsubst_sub.
          change (qinst_case_context params u vs) with Δ_vs in Hass_Δ.
          rewrite Hass_Δ, Hvs_len.
          destruct (Nat.leb #|vs| m) eqn:Hle.
          - apply Nat.leb_le in Hle.
            unfold mscons_list.
            destruct (nth_error R_vs m) as [v|] eqn:Hm.
            { exfalso. assert (m < #|R_vs|) by (apply nth_error_Some; congruence).
              unfold R_vs in H. rewrite length_map, Hvs_len in H. lia. }
            replace #|R_vs| with #|vs| by (unfold R_vs; rewrite length_map, Hvs_len; reflexivity).
            rewrite nth_error_map.
            destruct (nth_error (List.rev params) (m - #|vs|)) as [par|] eqn:Hpar; cbn [option_map].
            + rewrite !msubst_mren.
              unfold merase. apply msubst_ext. intros x.
              unfold qlift_ren.
              destruct (Nat.leb #|vs| (#|vs| + x)) eqn:Hle1; [| apply Nat.leb_gt in Hle1; lia].
              cbn [Nat.leb]. rewrite Nat.sub_0_r.
              change (qcontext_assumptions vs + n) with k.
              destruct (nth_error (qextended_subst Δ_vs n) (k + (#|vs| + x))) as [e|] eqn:He.
              { exfalso. assert (k + (#|vs| + x) < #|qextended_subst Δ_vs n|) by (apply nth_error_Some; congruence).
                rewrite Hvs_len in H. lia. }
              cbn [msubst_fn]. unfold mscons_list.
              change (fun t => msubst_fn σ (merase0 Σ Μ t)) with (merase Σ Μ σ).
              destruct (nth_error (List.map (merase Σ Μ σ) cargs) (k + (#|vs| + x) - #|vs|)) as [v|] eqn:Hv.
              { exfalso. assert (k + (#|vs| + x) - #|vs| < #|List.map (merase Σ Μ σ) cargs|) by (apply nth_error_Some; congruence).
                rewrite length_map in H. subst k. lia. }
              rewrite length_map. f_equal. subst k. lia.
            + exfalso. apply nth_error_None in Hpar. rewrite List.length_rev in Hpar. lia.
          - apply Nat.leb_gt in Hle.
            cbn [msubst_fn mren]. unfold qlift_ren.
            destruct (Nat.leb #|vs| m) eqn:Hle1; [apply Nat.leb_le in Hle1; lia |].
            cbn [Nat.leb]. rewrite Nat.sub_0_r.
            unfold mscons_list, R_vs. rewrite nth_error_map.
            destruct (nth_error (qextended_subst Δ_vs n) m) as [e|] eqn:He; cbn [option_map].
            + rewrite merase_qsubst0. unfold merase. rewrite msubst_mren.
              apply msubst_ext. intros x. reflexivity.
            + exfalso. apply nth_error_None in He. rewrite Hvs_len in He. lia. }
        assert (HL_eq :
          msubst0 (List.map (merase Σ Μ σ) cargs)
            (msubst_fn (mscons_list (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ σ) params) vs n)
              (mscons_list (List.map (mren (Nat.add k)) (List.rev (List.map (merase Σ Μ σ) params))) (fun _ => mBox)))
              (merase0 Σ Μ b)) =
          msubst_fn (mscons_list L_vs (mscons_list (List.map (merase Σ Μ σ) (List.rev params)) (fun _ => mBox)))
            (merase0 Σ Μ b)).
        { unfold msubst0. rewrite msubst_comp.
          apply msubst_ext. intros m.
          unfold mscons_list, L_vs. rewrite !nth_error_map, !length_map, mbranch_subst_list_length.
          destruct (nth_error (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ σ) params) vs n) m) as [v|] eqn:Hm;
            cbn [option_map]; [unfold msubst0, mscons_list; rewrite length_map; reflexivity |].
          rewrite <- List.map_rev, !nth_error_map.
          destruct (nth_error (List.rev params) (m - #|vs|)) as [par|] eqn:Hpar; cbn [option_map]; [| reflexivity].
          rewrite msubst_mren.
          erewrite msubst_ext; [apply msubst_ids |].
          intros x. unfold mscons_list.
          destruct (nth_error (List.map (merase Σ Μ σ) cargs) (k + x)) as [v|] eqn:Hx.
          - exfalso. assert (k + x < #|List.map (merase Σ Μ σ) cargs|) by (apply nth_error_Some; congruence).
            rewrite length_map in H. subst k. lia.
          - unfold mids. f_equal. subst k. lia. }
        rewrite HR_eq, HL_eq.
        pose proof (IH n Hlen Hcl_vs Htl) as Hih.
        change (Forall2 (mred qδ) R_vs L_vs) in Hih.
        apply mred_subst; [exact Hdc | | constructor].
        intros m. unfold mscons_list.
        rewrite (Forall2_length_eq Hih).
        destruct (nth_error R_vs m) as [v|] eqn:Hm.
        * destruct (Forall2_nth_error_l Hih Hm) as [w [Hw Hvw]]. rewrite Hw. exact Hvw.
        * destruct (nth_error L_vs m) as [w|] eqn:Hw.
          -- exfalso. destruct (Forall2_nth_error_r Hih Hw) as [v [Hv _]]. congruence.
          -- constructor.
    - cbn [forget_ctx List.map test_context_k] in Hcl.
      apply andb_true_iff in Hcl as [Hcl_vs _].
      cbn [qinst_case_context qsubst_instance_ctx qsubst_ctx List.map
           qsubst_instance_decl qsubst_decl qd_body qd_sort qd_name qd_mult qd_type
           option_map qextended_subst qcontext_assumptions mbranch_subst_list_gen] in Hlen, Hsprop |- *.
      change (qsubst_ctx (List.rev params) 0 (List.map (qsubst_instance_decl u) vs)) with (qinst_case_context params u vs) in Hsprop |- *.
      inversion Hsprop as [| ? ? ? ? Hhd Htl]; subst.
      assert (Hlen' : #|cargs| = qcontext_assumptions vs + S n) by lia.
      constructor; [| exact (IH (S n) Hlen' Hcl_vs Htl)].
      destruct (Sort.is_sprop ds) eqn:Hsp.
      + cbn [msubst0 msubst_fn]. apply Hhd. cbn. rewrite is_sprop_subst_instance. exact Hsp.
      + unfold merase, msubst0, qsubst0. rewrite merase0_qsubst. cbn [merase0 msubst_fn].
        unfold qsubst_sub, mscons_list. rewrite Nat.sub_0_r, nth_error_map.
        cbn [Nat.leb].
        destruct (nth_error cargs n) as [arg|] eqn:Hn; cbn [option_map].
        * rewrite msubst_mren. erewrite msubst_ext; [constructor | intros x; reflexivity].
        * exfalso. apply nth_error_None in Hn. lia.
  Qed.

  Lemma closedn_ctx_alpha k Γ1 Γ2 :
    eq_context_upto_names Γ1 Γ2 ->
    closedn_ctx k Γ1 = closedn_ctx k Γ2.
  Proof.
    induction 1 as [| d1 d2 l1 l2 Hd Hrest IH]; cbn; [reflexivity |].
    rewrite IH, (All2_length Hrest).
    destruct Hd; cbn; reflexivity.
  Qed.

  Lemma qconv_Case_branches_sound {Γ ci p p' ps mdecl idecl qmdecl qidecl brs brs'} :
    let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
    let qptm := qcase_motive qpredctx p in
    qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl ->
    wf_predicate mdecl idecl (forget_predicate p) ->
    wf_predicate mdecl idecl (forget_predicate p') ->
    Forall2 (mjoin qδ)
      (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) (p.(qpparams) ++ p.(qpindices)))
      (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) (p'.(qpparams) ++ p'.(qpindices))) ->
    qcase_branch_typing qtyping Σ Μ Γ MZero ci p ps mdecl idecl qmdecl qidecl qptm brs ->
    All2 (fun br br' =>
      qeq_context_upto_names br.(qb_ctx) br'.(qb_ctx) ×
      Box (mjoin qδ (merase Σ Μ (env_of_ctx Σ Μ (qinst_case_branch_context p br ++ Γ)) br.(qb_body))
                    (merase Σ Μ (env_of_ctx Σ Μ (qinst_case_branch_context p br ++ Γ)) br'.(qb_body))))
      brs brs' ->
    Forall2 (fun b1 b2 => fst b1 = fst b2 /\ mjoin qδ (snd b1) (snd b2))
      (List.map (fun br =>
        (qcontext_assumptions br.(qb_ctx),
         msubst_fn (up_sub_k (qcontext_assumptions br.(qb_ctx)) (env_of_ctx Σ Μ Γ))
           (msubst_fn (mscons_list (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase0 Σ Μ) p.(qpparams)) br.(qb_ctx) 0)
                        (fun j => mRel (qcontext_assumptions br.(qb_ctx) + j)))
             (merase0 Σ Μ br.(qb_body))))) brs)
      (List.map (fun br =>
        (qcontext_assumptions br.(qb_ctx),
         msubst_fn (up_sub_k (qcontext_assumptions br.(qb_ctx)) (env_of_ctx Σ Μ Γ))
           (msubst_fn (mscons_list (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase0 Σ Μ) p'.(qpparams)) br.(qb_ctx) 0)
                        (fun j => mRel (qcontext_assumptions br.(qb_ctx) + j)))
             (merase0 Σ Μ br.(qb_body))))) brs').
  Proof.
    intros qpredctx qptm Hdi Hwfpred Hwfpred' Htel_join [_ Hbrty_all] Hcbrs.
    assert (Hpars_len : #|p.(qpparams)| = mdecl.(ind_npars)).
    { destruct Hwfpred as [Hnp _]. cbn in Hnp. rewrite length_map in Hnp. exact Hnp. }
    assert (Hpars'_len : #|p'.(qpparams)| = mdecl.(ind_npars)).
    { destruct Hwfpred' as [Hnp _]. cbn in Hnp. rewrite length_map in Hnp. exact Hnp. }
    assert (Hpars_join : Forall2 (mjoin qδ)
      (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) p.(qpparams))
      (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) p'.(qpparams))).
    { rewrite !map_app in Htel_join.
      apply Forall2_app_inv_l in Htel_join as [l1 [l2 [H1 [H2 Heq]]]].
      assert (Hl1 : #|l1| = #|List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) p'.(qpparams)|).
      { rewrite <- (Forall2_length_eq H1), !length_map, Hpars_len, Hpars'_len. reflexivity. }
      pose proof (f_equal (firstn #|l1|) Heq) as Hf.
      rewrite firstn_app_left in Hf; [| exact Hl1].
      rewrite firstn_app_left in Hf; [| reflexivity].
      rewrite <- Hf in H1. exact H1. }
    pose proof Hdi.(qdi_ctors_forget) as Hctors_f.
    assert (Hgo : forall k qcds cds bs bs',
      All2 (fun qcd cd =>
        (forget_ctx qcd.(qcstr_args) = cd.(cstr_args)) *
        (List.map forget qcd.(qcstr_indices) = cd.(cstr_indices)))%type qcds cds ->
      (forall j cd, nth_error cds j = Some cd -> nth_error idecl.(ind_ctors) (k + j) = Some cd) ->
      All2i (fun i qcdecl br =>
        qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl) ×
        let qbrctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm i qcdecl in
        wf_local Σ (forget_ctx (qbrctxty.1 ++ Γ)) ×
        qtyping Σ Μ (qbrctxty.1 ++ Γ) MZero br.(qb_body) qbrctxty.2 ×
        qtyping Σ Μ (qbrctxty.1 ++ Γ) MZero qbrctxty.2 (qSort ps))
        k qcds bs ->
      All2 (fun br br' =>
        qeq_context_upto_names br.(qb_ctx) br'.(qb_ctx) ×
        Box (mjoin qδ (merase Σ Μ (env_of_ctx Σ Μ (qinst_case_branch_context p br ++ Γ)) br.(qb_body))
                      (merase Σ Μ (env_of_ctx Σ Μ (qinst_case_branch_context p br ++ Γ)) br'.(qb_body))))
        bs bs' ->
      Forall2 (fun b1 b2 => fst b1 = fst b2 /\ mjoin qδ (snd b1) (snd b2))
        (List.map (fun br =>
          (qcontext_assumptions br.(qb_ctx),
           msubst_fn (up_sub_k (qcontext_assumptions br.(qb_ctx)) (env_of_ctx Σ Μ Γ))
             (msubst_fn (mscons_list (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase0 Σ Μ) p.(qpparams)) br.(qb_ctx) 0)
                          (fun j => mRel (qcontext_assumptions br.(qb_ctx) + j)))
               (merase0 Σ Μ br.(qb_body))))) bs)
        (List.map (fun br =>
          (qcontext_assumptions br.(qb_ctx),
           msubst_fn (up_sub_k (qcontext_assumptions br.(qb_ctx)) (env_of_ctx Σ Μ Γ))
             (msubst_fn (mscons_list (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase0 Σ Μ) p'.(qpparams)) br.(qb_ctx) 0)
                          (fun j => mRel (qcontext_assumptions br.(qb_ctx) + j)))
               (merase0 Σ Μ br.(qb_body))))) bs')).
    { intros k0 qcds cds bs bs' Hall Hnth_c Hbr_all Hc_all.
      revert k0 Hnth_c bs bs' Hbr_all Hc_all.
      induction Hall as [| qcd cd qcds' cds' [Hcargs Hcidx] Hall_rest IHall];
        intros k0 Hnth_c [| br bs0] [| br' bs0'] Hbr_all Hc_all;
        inversion Hbr_all as [| ? ? ? ? [Hbr_eq _] Hbr_rest]; subst;
        inversion Hc_all as [| ? ? ? ? [Hbctx [Hbbod]] Hc_rest]; subst; cbn [List.map].
      - constructor.
      - constructor.
        + pose proof (qeq_context_upto_names_assumptions Hbctx) as Hass_eq.
          split; [exact Hass_eq |].
          set (σ := env_of_ctx Σ Μ Γ).
          set (k := qcontext_assumptions br.(qb_ctx)).
          assert (Hcl_bctx : closedn_ctx #|p.(qpparams)| (forget_ctx br.(qb_ctx)) = true).
          { rewrite Hpars_len.
            assert (Hdc_k : declared_constructor Σ (ci.(ci_ind), k0) mdecl idecl cd).
            { split; [exact Hdi.(qdi_pcuic) | pose proof (Hnth_c 0 cd eq_refl) as H0; rewrite Nat.add_0_r in H0; exact H0]. }
            pose proof (closed_cstr_branch_context_npars (wfΣ := wfΣ) Hdc_k) as Hcl0.
            pose proof (forget_qeq_context_upto_names Hbr_eq) as Hfeq.
            rewrite (forget_qcstr_branch_context ci.(ci_ind) mdecl cd qmdecl qcd Hdi.(qdi_params_forget) Hcargs) in Hfeq.
            rewrite (closedn_ctx_alpha _ _ _ Hfeq). exact Hcl0. }
          assert (Hsimp : forall (params0 : list qterm) (bctx0 : qcontext) (body0 : qterm),
            let k0 := qcontext_assumptions bctx0 in
            msubst_fn (up_sub_k k0 σ)
              (msubst_fn (mscons_list (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase0 Σ Μ) params0) bctx0 0)
                           (fun j => mRel (k0 + j)))
                (merase0 Σ Μ body0)) =
            msubst_fn (mscons_list (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ σ) params0) bctx0 0)
                        (fun j => mren (Nat.add k0) (σ j)))
              (merase0 Σ Μ body0)).
          { intros params0 bctx0 body0 k1.
            rewrite msubst_comp.
            pose proof (mbranch_subst_list_subst (merase0 Σ Μ) (List.map (merase0 Σ Μ) params0) bctx0 0 σ) as Hsub.
            rewrite Nat.add_0_r, map_map in Hsub.
            apply msubst_ext. intros m.
            unfold mscons_list, merase. rewrite <- Hsub, nth_error_map, length_map.
            destruct (nth_error (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase0 Σ Μ) params0) bctx0 0) m) as [v|] eqn:Hm;
              cbn [option_map]; [reflexivity |].
            cbn [msubst_fn]. unfold up_sub_k.
            destruct (Nat.ltb (k1 + (m - #|mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase0 Σ Μ) params0) bctx0 0|)) k1) eqn:Hlt;
              [apply Nat.ltb_lt in Hlt; lia |].
            f_equal. f_equal. lia. }
          cbn [fst snd]. unfold k.
          rewrite (Hsimp p.(qpparams) br.(qb_ctx) br.(qb_body)),
                  (Hsimp p'.(qpparams) br'.(qb_ctx) br'.(qb_body)).
          rewrite <- Hass_eq.
          rewrite <- (mbranch_subst_list_alpha (merase0 Σ Μ) (List.map (merase Σ Μ σ) p'.(qpparams)) br.(qb_ctx) br'.(qb_ctx) 0 Hbctx).
          assert (Hstep1 : mjoin qδ
            (msubst_fn (mscons_list (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ σ) p.(qpparams)) br.(qb_ctx) 0)
                         (fun j => mren (Nat.add k) (σ j)))
              (merase0 Σ Μ br.(qb_body)))
            (msubst_fn (mscons_list (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ σ) p.(qpparams)) br.(qb_ctx) 0)
                         (fun j => mren (Nat.add k) (σ j)))
              (merase0 Σ Μ br'.(qb_body)))).
          { pose proof (mjoin_ren (qctx_rel_ren br.(qb_ctx) 0) _ _ Hbbod) as Hjren.
            unfold merase in Hjren. rewrite !mren_msubst in Hjren.
            pose proof (env_of_ctx_inst_case_ren p.(qpparams) p.(qpuinst) br.(qb_ctx) Γ 0 Hcl_bctx) as Henv.
            rewrite Nat.add_0_r in Henv.
            unfold qinst_case_branch_context in Hjren.
            rewrite (msubst_ext _ _ _ Henv) in Hjren.
            rewrite (msubst_ext _ _ _ Henv) in Hjren.
            exact Hjren. }
          eapply mjoin_trans; [exact Hdc | exact Hstep1 |].
          apply mjoin_subst_list; [| apply mjoin_refl].
          apply mbranch_subst_list_mjoin, Hpars_join.
        + eapply (IHall (S k0)); [| exact Hbr_rest | exact Hc_rest].
          intros j cd0 Hj. replace (S k0 + j) with (k0 + S j) by lia. exact (Hnth_c (S j) cd0 Hj). }
    eapply (Hgo 0 qidecl.(qind_ctors) idecl.(ind_ctors) brs brs' Hctors_f);
      [intros j cd Hj; exact Hj | exact Hbrty_all | exact Hcbrs].
  Qed.

  Lemma qconv_Iota_sound {Γ ci mdecl idecl cdecl qmdecl qidecl qcdecl c u args p ps brs br indices} :
    let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
    let qptm := qcase_motive qpredctx p in
    qdeclared_constructor Σ Μ (ci.(ci_ind), c) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    cmp_universe_instance (eq_universe Σ) u p.(qpuinst) ->
    idecl.(ind_relevance) = Relevant ->
    qtyping Σ Μ Γ MZero (qConstruct ci.(ci_ind) c u args)
      (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices)) ->
    is_relevant typing Σ (forget_ctx Γ)
      (forget (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices))) ->
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ MZero args
      (List.rev (qcstr_telescope ci.(ci_ind) qmdecl qcdecl p.(qpuinst))) ->
    qcstr_node_type ci.(ci_ind) qmdecl qcdecl p.(qpuinst) args
      = qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices) ->
    qtyping Σ Μ (qpredctx ++ Γ) MZero p.(qpreturn) (qSort ps) ->
    qcase_side_conditions qtyping Σ Μ Γ ci p ps mdecl idecl qmdecl qidecl indices qpredctx ->
    qcase_branch_typing qtyping Σ Μ Γ MZero ci p ps mdecl idecl qmdecl qidecl qptm brs ->
    qtyping Σ Μ Γ MZero (qcase_type qpredctx p indices (qConstruct ci.(ci_ind) c u args)) (qSort ps) ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + qcontext_assumptions br.(qb_ctx))%nat ->
    mjoin qδ
      (merase Σ Μ (env_of_ctx Σ Μ Γ) (qCase ci p (qConstruct ci.(ci_ind) c u args) brs))
      (merase Σ Μ (env_of_ctx Σ Μ Γ) (qiota_red ci.(ci_npar) p args br)).
  Proof.
    intros qpredctx qptm Hdc_c Hcmp Hrel Hc Hirr Hargs Hnode Hpret Hside Hbrs Hcty Hbr Hlen.
    assert (Hconv_pc : convSpec0 typing Σ (forget_ctx Γ)
              (forget (qCase ci p (qConstruct ci.(ci_ind) c u args) brs))
              (forget (qiota_red ci.(ci_npar) p args br))
              (forget (qcase_type qpredctx p indices (qConstruct ci.(ci_ind) c u args)))).
    { apply (forget_qconv (Μ := Μ)). eapply qconv_Iota; eassumption. }
    destruct Hside as [Hnpars_eq [Hwfpred [_ [_ [_ [_ [_ [_ [_ [_ [_ Hps_eq]]]]]]]]]]].
    destruct (Sort.is_sprop p.(qpsort)) eqn:Hsp.
    - unfold merase. rewrite merase0_qCase_eq, Hsp. cbn [msubst_fn].
      apply mjoin_sym, mjoin_of_mred.
      destruct (conv_typing wfΣ (forget_ctx Γ) _ _ _ Hconv_pc) as [_ Hred_ty].
      assert (Hps_s : ps = sSProp).
      { rewrite Hps_eq in Hsp. destruct ps; cbn in Hsp; try reflexivity; discriminate. }
      subst ps.
      pose proof (forget_typing Hcty) as Hfcty. cbn in Hfcty. rewrite Hps_s in Hfcty.
      eapply irrel_merase_box; [apply env_of_ctx_sprop_ok | exact Hred_ty |].
      exists sSProp; split; [exact Hfcty | constructor; reflexivity].
    - unfold merase. rewrite merase0_qCase_eq, Hsp.
      pose proof Hdc_c.(qdc_ind) as Hdi.
      assert (Hsi : is_sprop_ind Σ ci.(ci_ind) = false).
      { pose proof (is_sprop_ind_declared wfΣ Hdi.(qdi_pcuic)) as Hsi0.
        cbn in Hsi0. rewrite Hsi0.
        pose proof (ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) Hdi.(qdi_pcuic)).2) as Hr.
        rewrite Hrel in Hr. destruct idecl.(ind_sort); cbn in *; try reflexivity; discriminate. }
      cbn [merase0]. rewrite Hsi. cbn [msubst_fn].
      rewrite !map_map.
      set (σ := env_of_ctx Σ Μ Γ).
      set (k := qcontext_assumptions br.(qb_ctx)).
      set (cargs := List.rev (skipn ci.(ci_npar) args)).
      set (s0 := mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase0 Σ Μ) p.(qpparams)) br.(qb_ctx) 0).
      set (br_body_m := msubst_fn (up_sub_k k σ) (msubst_fn (mscons_list s0 (fun j => mRel (k + j))) (merase0 Σ Μ br.(qb_body)))).
      set (target := msubst0 (List.rev (skipn ci.(ci_npar) (List.map (fun x => msubst_fn σ (merase0 Σ Μ x)) args))) br_body_m).
      exists target. split.
      + apply mred_of_mpar_comp.
        eapply mpc_iota with (br' := (k, br_body_m)).
        * apply Forall2_refl_gen, Forall_forall; intros; apply mpar_comp_refl.
        * apply Forall2_refl_gen, Forall_forall; intros; split; [reflexivity | apply mpar_comp_refl].
        * rewrite nth_error_map, Hbr. reflexivity.
        * rewrite length_map. exact Hlen.
      + destruct Hbrs as [_ Hbrs_all].
        assert (Hbr_info :
          qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl) ×
          wf_local Σ (forget_ctx ((qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm c qcdecl).1 ++ Γ))).
        { pose proof Hdc_c.(qdc_qcdecl) as Hqc_nth. cbn in Hqc_nth.
          clear -Hbrs_all Hqc_nth Hbr.
          assert (Haux : forall n0 l1 l2,
            All2i (fun i qcdecl0 br0 =>
              qeq_context_upto_names br0.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl0) ×
              let qbrctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br0 qptm i qcdecl0 in
              wf_local Σ (forget_ctx (qbrctxty.1 ++ Γ)) ×
              qtyping Σ Μ (qbrctxty.1 ++ Γ) MZero br0.(qb_body) qbrctxty.2 ×
              qtyping Σ Μ (qbrctxty.1 ++ Γ) MZero qbrctxty.2 (qSort ps))
              n0 l1 l2 ->
            forall j, nth_error l1 j = Some qcdecl -> nth_error l2 j = Some br ->
              qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl) ×
              wf_local Σ (forget_ctx ((qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm (n0 + j) qcdecl).1 ++ Γ))).
          { intros n0 l1 l2 Hall. induction Hall; intros [| j] H1 H2; cbn in H1, H2; try discriminate.
            - injection H1 as ->; injection H2 as ->. rewrite Nat.add_0_r. exact (fst r0, fst (snd r0)).
            - replace (n + S j) with (S n + j) by lia. exact (IHHall j H1 H2). }
          exact (Haux 0 _ _ Hbrs_all c Hqc_nth Hbr). }
        destruct Hbr_info as [Hbr_eq Hwf_br].
        assert (Hnpars_ass : context_assumptions mdecl.(ind_params) = mdecl.(ind_npars)).
        { exact (onNpars (on_declared_inductive (wfΣ := wfΣ) Hdi.(qdi_pcuic)).1). }
        assert (Hpars_len : #|(forget_predicate p).(pparams)| = context_assumptions mdecl.(ind_params)).
        { rewrite Hnpars_ass. exact (proj1 Hwfpred). }
        assert (Hbr_feq : eq_context_upto_names (forget_branch forget br).(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)).
        { pose proof (forget_qeq_context_upto_names Hbr_eq) as Hfeq.
          rewrite (forget_qcstr_branch_context ci.(ci_ind) mdecl cdecl qmdecl qcdecl Hdi.(qdi_params_forget) Hdc_c.(qdc_args_forget)) in Hfeq.
          exact Hfeq. }
        assert (Hargs_f : ctx_inst (typing Σ) (forget_ctx Γ) (List.map forget args)
                            (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(qpuinst)))).
        { pose proof (qctx_inst_forget Hargs (fun _ _ _ h => forget_typing h)) as Hf.
          rewrite forget_ctx_rev, (forget_qcstr_telescope ci.(ci_ind) mdecl cdecl qmdecl qcdecl p.(qpuinst) Hdi.(qdi_params_forget) Hdc_c.(qdc_args_forget)) in Hf.
          exact Hf. }
        assert (Hnode_f : cstr_node_type ci.(ci_ind) mdecl cdecl p.(qpuinst) (List.map forget args) =
                          tInd ci.(ci_ind) p.(qpuinst) ((forget_predicate p).(pparams) ++ List.map forget indices)).
        { pose proof (f_equal forget Hnode) as Hf.
          rewrite (forget_qcstr_node_type ci.(ci_ind) mdecl cdecl qmdecl qcdecl p.(qpuinst) args
                     Hdi.(qdi_params_forget) Hdc_c.(qdc_args_forget) Hdc_c.(qdc_indices_forget)) in Hf.
          cbn [forget] in Hf. rewrite map_app in Hf. exact Hf. }
        assert (HΔ_eq : (qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm c qcdecl).1 =
                        qinst_case_branch_context p br).
        { unfold qcase_branch_type, qcase_branch_type_gen; cbn [fst].
          exact (qcase_branch_context_eq ci.(ci_ind) qmdecl qcdecl p br Hbr_eq). }
        rewrite HΔ_eq, forget_ctx_app in Hwf_br.
        assert (Hcbc_eq :
          case_branch_context ci.(ci_ind) mdecl (forget_predicate p)
            (forget_types (forget_branch forget br).(bcontext)) cdecl =
          forget_ctx (qinst_case_branch_context p br)).
        { unfold forget_branch; cbn [bcontext].
          rewrite forget_types_map_forget_decl_gen.
          rewrite <- (forget_qcase_branch_context ci.(ci_ind) mdecl cdecl qmdecl qcdecl p (qforget_types br.(qb_ctx))
                        Hdi.(qdi_params_forget) Hdc_c.(qdc_args_forget)).
          rewrite (qcase_branch_context_eq ci.(ci_ind) qmdecl qcdecl p br Hbr_eq). reflexivity. }
        assert (Hwf_br' : wf_local Σ (forget_ctx Γ ,,, case_branch_context ci.(ci_ind) mdecl (forget_predicate p) (forget_types (forget_branch forget br).(bcontext)) cdecl)).
        { rewrite Hcbc_eq. exact Hwf_br. }
        destruct (case_branch_substitution (wfΣ := wfΣ) Hpars_len Hbr_feq Hargs_f Hnode_f Hwf_br')
          as [sb [sp [_ [_ [Hcs_sb Hsub_sb]]]]].
        rewrite Hcbc_eq in Hcs_sb, Hsub_sb.
        pose proof (context_subst_subst_extended_subst _ _ _ Hcs_sb) as Hsb_eq.
        rewrite Hnpars_ass, Hnpars_eq in Hsb_eq.
        assert (Hsb_map : List.map forget (List.map (qsubst0 cargs) (qextended_subst (qinst_case_branch_context p br) 0)) = sb).
        { rewrite Hsb_eq, map_map, <- forget_qextended_subst, map_map.
          apply map_ext. intros e.
          rewrite forget_qsubst0. unfold cargs. rewrite List.map_rev, skipn_map. reflexivity. }
        rewrite <- Hsb_map in Hsub_sb.
        pose proof (subslet_sprop_mred Γ (qinst_case_branch_context p br) _ Hwf_br Hsub_sb) as Hsprop_all.
        assert (Hcl_bctx : closedn_ctx #|p.(qpparams)| (forget_ctx br.(qb_ctx)) = true).
        { cbn [forget_predicate forget_predicate_gen pparams] in Hpars_len.
          rewrite length_map in Hpars_len. rewrite Hpars_len, Hnpars_ass.
          pose proof (closed_cstr_branch_context_npars (wfΣ := wfΣ) (qdeclared_constructor_pcuic Hdc_c)) as Hcl0.
          rewrite (closedn_ctx_alpha _ _ _ Hbr_feq). exact Hcl0. }
        assert (Hcargs_len : #|cargs| = k + 0).
        { unfold cargs, k. rewrite List.length_rev, length_skipn, Hlen. lia. }
        pose proof (mbranch_iota_mred Γ p.(qpparams) p.(qpuinst) br.(qb_ctx) cargs 0 Hcargs_len Hcl_bctx Hsprop_all) as Hred_list.
        set (R_list := List.map (fun e => merase Σ Μ σ (qsubst0 cargs e)) (qextended_subst (qinst_case_branch_context p br) 0)).
        set (L_list := List.map (msubst0 (List.map (merase Σ Μ σ) cargs))
                         (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase Σ Μ σ) p.(qpparams)) br.(qb_ctx) 0)).
        assert (HRHS_eq :
          msubst_fn σ (merase0 Σ Μ (qiota_red ci.(ci_npar) p args br)) =
          msubst_fn (mscons_list R_list σ) (merase0 Σ Μ br.(qb_body))).
        { unfold qiota_red, qexpand_lets, qexpand_lets_k.
          change (msubst_fn σ (merase0 Σ Μ _)) with (merase Σ Μ σ (qsubst0 cargs (qsubst (qextended_subst (qinst_case_branch_context p br) 0) 0 (qlift (qcontext_assumptions (qinst_case_branch_context p br)) (0 + #|qinst_case_branch_context p br|) br.(qb_body))))).
          rewrite merase_qsubst0. unfold merase.
          rewrite merase0_qsubst, merase0_qlift, msubst_comp, msubst_mren.
          assert (Hass_Δ : qcontext_assumptions (qinst_case_branch_context p br) = k).
          { clear. unfold qinst_case_branch_context, qinst_case_context, k.
            induction br.(qb_ctx) as [| [? ? ? [?|] ?] vs' IHv]; cbn; [reflexivity | exact IHv | f_equal; exact IHv]. }
          assert (Hlen_Δ : #|qinst_case_branch_context p br| = #|br.(qb_ctx)|).
          { unfold qinst_case_branch_context, qinst_case_context. rewrite qsubst_ctx_length, qsubst_instance_ctx_length. reflexivity. }
          apply msubst_ext. intros m.
          unfold qlift_ren, qsubst_sub, mscons_list.
          rewrite Nat.add_0_l, Hass_Δ, Hlen_Δ, qextended_subst_length, Hlen_Δ.
          destruct (Nat.leb #|br.(qb_ctx)| m) eqn:Hle.
          - apply Nat.leb_le in Hle. cbn [Nat.leb].
            destruct (nth_error (qextended_subst (qinst_case_branch_context p br) 0) (k + m - 0)) as [e|] eqn:He.
            { exfalso. assert (k + m - 0 < #|qextended_subst (qinst_case_branch_context p br) 0|) by (apply nth_error_Some; congruence).
              rewrite qextended_subst_length, Hlen_Δ in H. lia. }
            destruct (nth_error R_list m) as [v|] eqn:Hm.
            { exfalso. assert (m < #|R_list|) by (apply nth_error_Some; congruence).
              unfold R_list in H. rewrite length_map, qextended_subst_length, Hlen_Δ in H. lia. }
            cbn [msubst_fn]. unfold mscons_list.
            change (fun t => msubst_fn σ (merase0 Σ Μ t)) with (merase Σ Μ σ).
            destruct (nth_error (List.map (merase Σ Μ σ) cargs) (k + m - #|br.(qb_ctx)|)) as [v|] eqn:Hv.
            { exfalso. assert (k + m - #|br.(qb_ctx)| < #|List.map (merase Σ Μ σ) cargs|) by (apply nth_error_Some; congruence).
              rewrite length_map in H. lia. }
            unfold R_list. rewrite !length_map, qextended_subst_length, Hlen_Δ.
            f_equal. lia.
          - apply Nat.leb_gt in Hle. cbn [Nat.leb]. rewrite Nat.sub_0_r.
            unfold R_list. rewrite nth_error_map.
            destruct (nth_error (qextended_subst (qinst_case_branch_context p br) 0) m) as [e|] eqn:He; cbn [option_map].
            + rewrite merase_qsubst0. unfold merase. rewrite msubst_mren.
              apply msubst_ext. intros x. reflexivity.
            + exfalso. apply nth_error_None in He. rewrite qextended_subst_length, Hlen_Δ in He. lia. }
        assert (HT_eq : target = msubst_fn (mscons_list L_list σ) (merase0 Σ Μ br.(qb_body))).
        { unfold target, br_body_m, msubst0.
          rewrite !msubst_comp.
          pose proof (mbranch_subst_list_subst (merase0 Σ Μ) (List.map (merase0 Σ Μ) p.(qpparams)) br.(qb_ctx) 0 σ) as Hsub.
          rewrite Nat.add_0_r, map_map in Hsub.
          assert (Hcargs_eq : List.rev (skipn ci.(ci_npar) (List.map (fun x => msubst_fn σ (merase0 Σ Μ x)) args)) =
                              List.map (merase Σ Μ σ) cargs).
          { unfold cargs, merase. rewrite List.map_rev, <- skipn_map. reflexivity. }
          rewrite Hcargs_eq.
          apply msubst_ext. intros m.
          unfold mscons_list, L_list, merase. rewrite <- Hsub.
          change (mbranch_subst_list_gen (merase0 Σ Μ) (List.map (merase0 Σ Μ) p.(qpparams)) br.(qb_ctx) 0) with s0.
          rewrite !nth_error_map, !length_map.
          destruct (nth_error s0 m) as [v|] eqn:Hm; cbn [option_map].
          - unfold msubst0, mscons_list, merase. rewrite length_map, msubst_comp. reflexivity.
          - cbn [msubst_fn]. unfold up_sub_k.
            destruct (Nat.ltb (k + (m - #|s0|)) k) eqn:Hlt; [apply Nat.ltb_lt in Hlt; lia |].
            rewrite msubst_mren.
            replace (k + (m - #|s0|) - k) with (m - #|s0|) by lia.
            erewrite msubst_ext; [apply msubst_ids |].
            intros x. unfold mscons_list.
            change (fun t => msubst_fn σ (merase0 Σ Μ t)) with (merase Σ Μ σ).
            destruct (nth_error (List.map (merase Σ Μ σ) cargs) (k + x)) as [v|] eqn:Hx.
            + exfalso. assert (k + x < #|List.map (merase Σ Μ σ) cargs|) by (apply nth_error_Some; congruence).
              rewrite length_map in H. lia.
            + unfold mids. f_equal. lia. }
        rewrite HRHS_eq, HT_eq.
        change (Forall2 (mred qδ) R_list L_list) in Hred_list.
        apply mred_subst; [exact Hdc | | constructor].
        intros m. unfold mscons_list.
        rewrite (Forall2_length_eq Hred_list).
        destruct (nth_error R_list m) as [v|] eqn:Hm.
        * destruct (Forall2_nth_error_l Hred_list Hm) as [w [Hw Hvw]]. rewrite Hw. exact Hvw.
        * destruct (nth_error L_list m) as [w|] eqn:Hw.
          -- exfalso. destruct (Forall2_nth_error_r Hred_list Hw) as [v [Hv _]]. congruence.
          -- constructor.
  Qed.

  (** ** Simultaneous Soundness Theorem for ALL 28 Constructors of [qconv0] *)

  Theorem qconv_sound_gen
    (IHty : forall Γ σ na' ρ sA' sB' A' B' body T,
              qtyping Σ Μ Γ σ (qLambda na' ρ sA' sB' A' B' body) T ->
              mjoin qδ (merase Σ Μ (env_of_ctx Σ Μ Γ) (qProd na' ρ sA' sB' A' B'))
                       (merase Σ Μ (env_of_ctx Σ Μ Γ) T)) :
    forall Γ t u T,
      qconv0 qtyping Σ Μ Γ t u T ->
      mjoin qδ (merase Σ Μ (env_of_ctx Σ Μ Γ) t) (merase Σ Μ (env_of_ctx Σ Μ Γ) u).
  Proof.
    fix IHc 5.
    intros Γ t u T H.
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
    - (* 1. qconv_Trans *)
      eapply mjoin_trans; [exact Hdc | exact (IHc _ _ _ _ H1) | exact (IHc _ _ _ _ H2)].
    - (* 2. qconv_Sym *)
      apply mjoin_sym, (IHc _ _ _ _ H1).
    - (* 3. qconv_Refl *)
      apply mjoin_refl.
    - (* 4. qconv_Conv *)
      exact (IHc _ _ _ _ Htu).
    - (* 5. qconv_Sort *)
      unfold merase; cbn. rewrite (eq_sort_to_family Heq). apply mjoin_refl.
    - (* 6. qconv_Const *)
      unfold merase; cbn. apply mjoin_refl.
    - (* 7. qconv_Ind *)
      unfold merase; cbn. apply mjoin_ind.
      clear -IHc Hargs.
      induction Hargs as [| na ρ s0 t0 x y xs ys Δ0 Hxy _ IHargs | na ρ s0 b0 t0 xs ys Δ0 _ IHargs]; cbn; [constructor | | exact IHargs].
      constructor; [exact (IHc _ _ _ _ Hxy) | exact IHargs].
    - (* 8. qconv_Construct *)
      unfold merase; cbn.
      destruct (is_sprop_ind Σ i); [apply mjoin_refl |].
      cbn [msubst_fn]. apply mjoin_construct.
      clear -IHc Hargs.
      induction Hargs as [| na ρ s0 t0 x y xs ys Δ0 Hxy _ IHargs | na ρ s0 b0 t0 xs ys Δ0 _ IHargs]; cbn; [constructor | | exact IHargs].
      constructor; [exact (IHc _ _ _ _ Hxy) | exact IHargs].
    - (* 9. qconv_Prod *)
      pose proof (IHc _ _ _ _ Hca) as Hja.
      pose proof (IHc _ _ _ _ Hcb) as Hjb.
      unfold merase; cbn.
      rewrite (eq_sort_is_sprop Hs1), (eq_sort_is_sprop Hs2).
      apply mjoin_prod; [exact Hja |].
      cbn in Hjb.
      destruct (Sort.is_sprop s1') eqn:Hsp1.
      + rewrite !msubst_comp.
        assert (Hrew : forall x,
          msubst_fn (fun n => msubst_fn (up_sub (env_of_ctx Σ Μ Γ)) (mscons mBox (fun k => mRel (S k)) n)) (merase0 Σ Μ x) =
          mren S (merase Σ Μ (mscons mBox (env_of_ctx Σ Μ Γ)) x)).
        { intros x. unfold merase. rewrite mren_msubst. apply msubst_ext. intros [| n]; reflexivity. }
        rewrite !Hrew. apply mjoin_ren.
        rewrite <- (eq_sort_is_sprop Hs1) in Hsp1. rewrite Hsp1 in Hjb. exact Hjb.
      + rewrite <- (eq_sort_is_sprop Hs1) in Hsp1. rewrite Hsp1 in Hjb. exact Hjb.
    - (* 10. qconv_Lambda *)
      pose proof (IHc _ _ _ _ Hct) as Hjt.
      unfold merase; cbn.
      rewrite (eq_sort_is_sprop Hs), (eq_sort_is_sprop Hs2).
      destruct (Sort.is_sprop s2') eqn:Hsp2; [apply mjoin_refl |].
      cbn in Hjt.
      destruct (Sort.is_sprop s') eqn:Hsp1; cbn [msubst_fn].
      + apply mjoin_lamS.
        rewrite !msubst_msubst1. cbn [msubst_fn].
        assert (Hrew : forall x,
          msubst1 mBox (msubst_fn (up_sub (env_of_ctx Σ Μ Γ)) (merase0 Σ Μ x)) =
          merase Σ Μ (mscons mBox (env_of_ctx Σ Μ Γ)) x).
        { intros x. unfold msubst1, merase. rewrite msubst_comp.
          apply msubst_ext. intros [| n]; [reflexivity | cbn; rewrite msubst_mren; apply msubst_ids]. }
        rewrite !Hrew.
        rewrite <- (eq_sort_is_sprop Hs) in Hsp1. rewrite Hsp1 in Hjt. exact Hjt.
      + apply mjoin_lam.
        rewrite <- (eq_sort_is_sprop Hs) in Hsp1. rewrite Hsp1 in Hjt. exact Hjt.
    - (* 11. qconv_LetIn *)
      pose proof (IHc _ _ _ _ Hct) as Hjt.
      pose proof (IHc _ _ _ _ Hcu) as Hju.
      unfold merase; cbn.
      rewrite (eq_sort_is_sprop Hs).
      rewrite !msubst_msubst1.
      cbn in Hju.
      assert (Hrew : forall v x,
        msubst1 v (msubst_fn (up_sub (env_of_ctx Σ Μ Γ)) (merase0 Σ Μ x)) =
        merase Σ Μ (mscons v (env_of_ctx Σ Μ Γ)) x).
      { intros v x. unfold msubst1, merase. rewrite msubst_comp.
        apply msubst_ext. intros [| n]; [reflexivity | cbn; rewrite msubst_mren; apply msubst_ids]. }
      destruct (Sort.is_sprop s') eqn:Hsp; cbn [msubst_fn].
      + rewrite !Hrew. rewrite <- (eq_sort_is_sprop Hs) in Hsp. rewrite Hsp in Hju. exact Hju.
      + eapply mjoin_trans; [exact Hdc | | apply mjoin_subst1; [exact Hjt | apply mjoin_refl]].
        rewrite !Hrew. rewrite <- (eq_sort_is_sprop Hs) in Hsp. rewrite Hsp in Hju. exact Hju.
    - (* 12. qconv_App *)
      pose proof (IHc _ _ _ _ Hct) as Hjt.
      pose proof (IHc _ _ _ _ Hcu) as Hju.
      unfold merase; cbn.
      rewrite (eq_sort_is_sprop HsA), (eq_sort_is_sprop HsB).
      destruct (Sort.is_sprop sB'); [apply mjoin_refl |].
      destruct (Sort.is_sprop sA'); cbn [msubst_fn].
      + apply mjoin_appS, Hjt.
      + apply mjoin_app; [exact Hjt | exact Hju].
    - (* 13. qconv_Case *)
      destruct Hside as [_ [Hwfpred [_ [_ [_ [_ [_ [_ [_ [_ [_ Hps_eq]]]]]]]]]]].
      destruct Hside' as [_ [Hwfpred' [_ [_ [_ [_ [_ [_ [_ [_ [_ Hps'_eq]]]]]]]]]]].
      unfold merase. rewrite !merase0_qCase_eq.
      rewrite Hps_eq, Hps'_eq, (eq_sort_is_sprop Hps).
      destruct (Sort.is_sprop ps') eqn:Hsp; [apply mjoin_refl |].
      cbn [msubst_fn].
      apply mjoin_case; [exact (IHc _ _ _ _ Hcc) |].
      rewrite !map_map.
      eapply (qconv_Case_branches_sound Hdi Hwfpred Hwfpred' _ Hbrty).
      Unshelve.
      + clear -IHc Hcbrs.
        induction Hcbrs as [| br br' ty bs bs' ts [Hbctx Hbbod] Hrest IH]; constructor; [| exact IH].
        split; [exact Hbctx | constructor; exact (IHc _ _ _ _ Hbbod)].
      + clear -IHc Htel.
        induction Htel as [| na ρ s0 t0 x y xs ys Δ0 Hxy _ IHtel | na ρ s0 b0 t0 xs ys Δ0 _ IHtel]; cbn; [constructor | | exact IHtel].
        constructor; [exact (IHc _ _ _ _ Hxy) | exact IHtel].
    - (* 14. qconv_Proj *)
      pose proof (IHc _ _ _ _ Hcc) as Hjc.
      unfold merase; cbn.
      rewrite (eq_sort_is_sprop Hs).
      destruct (Sort.is_sprop s'); [apply mjoin_refl |].
      cbn [msubst_fn]. apply mjoin_proj, Hjc.
    - (* 15. qconv_Beta *)
      pose proof (IHty _ _ _ _ _ _ _ _ _ _ Hlam) as Hprod_join.
      unfold merase in Hprod_join; cbn in Hprod_join.
      destruct (mjoin_mProd_inv _ _ _ _ _ _ _ _ _ _ _ Hprod_join) as [_ [HsA_eq HsB_eq]].
      destruct (Sort.is_sprop sB) eqn:HspB.
      + unfold merase; cbn. rewrite HspB. cbn [msubst_fn].
        apply mjoin_sym, mjoin_of_mred.
        assert (HsB_eq_s : sB = sSProp) by (destruct sB; cbn in HspB; try reflexivity; discriminate).
        subst sB.
        pose proof (forget_typing Ht) as Hft.
        pose proof (forget_typing Ha) as Hfa.
        pose proof (forget_typing HB) as HfB.
        cbn in Hft, HfB.
        pose proof (substitution0 (wfΣ := wfΣ) Hft Hfa) as Hsub_t.
        pose proof (substitution0 (wfΣ := wfΣ) HfB Hfa) as Hsub_B.
        unfold subst10, subst1 in Hsub_t, Hsub_B.
        rewrite <- (forget_qsubst1 a 0 t) in Hsub_t.
        change (subst0 [forget a] (tSort sSProp)) with (tSort sSProp) in Hsub_B.
        eapply irrel_merase_box; [apply env_of_ctx_sprop_ok | exact Hsub_t |].
        exists sSProp; split; [exact Hsub_B | constructor; reflexivity].
      + unfold merase; cbn. rewrite HspB, HsB_eq, HsA_eq.
        destruct (Sort.is_sprop sA) eqn:HspA; cbn [msubst_fn].
        * eapply mjoin_trans; [exact Hdc | |].
          -- apply mjoin_of_mred, mred_of_mpar_comp, mpc_betaS, mpar_comp_refl.
          -- rewrite msubst_msubst1. cbn [msubst_fn].
             assert (Hlhs : msubst1 mBox (msubst_fn (up_sub (env_of_ctx Σ Μ Γ)) (merase0 Σ Μ t)) =
                            merase Σ Μ (mscons mBox (env_of_ctx Σ Μ Γ)) t).
             { unfold msubst1, merase. rewrite msubst_comp.
               apply msubst_ext. intros [| n]; [reflexivity | cbn; rewrite msubst_mren; apply msubst_ids]. }
             rewrite Hlhs.
             change (msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ (qsubst1 a 0 t)))
               with (merase Σ Μ (env_of_ctx Σ Μ Γ) (qsubst1 a 0 t)).
             rewrite merase_qsubst1.
             assert (HsA_s : sA = sSProp) by (destruct sA; cbn in HspA; try reflexivity; discriminate).
             subst sA.
             assert (Ha_box : mred qδ (merase Σ Μ (env_of_ctx Σ Μ Γ) a) mBox).
             { eapply irrel_merase_box; [apply env_of_ctx_sprop_ok | exact (forget_typing Ha) |].
               exists sSProp; split; [exact (forget_typing HA) | constructor; reflexivity]. }
             apply mjoin_sym, mjoin_of_mred.
             unfold merase. apply mred_subst; [exact Hdc | | constructor].
             intros [| n]; cbn; [exact Ha_box | constructor].
        * apply mjoin_of_mred.
          eapply mred_trans; [apply mred_of_mpar_comp, mpc_beta; apply mpar_comp_refl |].
          change (msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ (qsubst1 a 0 t)))
            with (merase Σ Μ (env_of_ctx Σ Μ Γ) (qsubst1 a 0 t)).
          rewrite merase_qsubst1.
          unfold msubst1, merase. rewrite msubst_comp.
          erewrite msubst_ext; [constructor |].
          intros [| n]; [reflexivity | cbn; rewrite msubst_mren; apply msubst_ids].
    - (* 16. qconv_Zeta *)
      unfold merase; cbn. rewrite msubst_msubst1.
      change (msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ (qsubst1 a 0 t)))
        with (merase Σ Μ (env_of_ctx Σ Μ Γ) (qsubst1 a 0 t)).
      rewrite merase_qsubst1.
      assert (Hrew : forall v,
        msubst1 v (msubst_fn (up_sub (env_of_ctx Σ Μ Γ)) (merase0 Σ Μ t)) =
        merase Σ Μ (mscons v (env_of_ctx Σ Μ Γ)) t).
      { intros v. unfold msubst1, merase. rewrite msubst_comp.
        apply msubst_ext. intros [| n]; [reflexivity | cbn; rewrite msubst_mren; apply msubst_ids]. }
      destruct (Sort.is_sprop sA) eqn:HspA; cbn [msubst_fn].
      + rewrite Hrew.
        assert (HsA_s : sA = sSProp) by (destruct sA; cbn in HspA; try reflexivity; discriminate).
        subst sA.
        assert (Ha_box : mred qδ (merase Σ Μ (env_of_ctx Σ Μ Γ) a) mBox).
        { eapply irrel_merase_box; [apply env_of_ctx_sprop_ok | exact (forget_typing Ha) |].
          exists sSProp; split; [exact (forget_typing HA) | constructor; reflexivity]. }
        apply mjoin_sym, mjoin_of_mred.
        unfold merase. apply mred_subst; [exact Hdc | | constructor].
        intros [| n]; cbn; [exact Ha_box | constructor].
      + rewrite Hrew. apply mjoin_refl.
    - (* 17. qconv_Rel *)
      exact (env_of_ctx_rel_join Γ i decl body Hwf Hnth Hbody).
    - (* 18. qconv_Delta *)
      unfold merase; cbn.
      rewrite merase0_qsubst_instance.
      destruct (Sort.is_sprop (qenv_const_sort Μ c)) eqn:Hsp; cbn [msubst_fn].
      + apply mjoin_sym, mjoin_of_mred.
        destruct (wfM c decl Hdecl) as [qT' [[[Hqt' Hft'] Hqsort] Hbfn]].
        destruct (Hbfn body Hbd) as [qbody' [[Hqbd' Hfb'] Hqbody]].
        rewrite Hqbd in Hqbd'. injection Hqbd' as <-.
        pose proof (forget_typing Hcst) as Hfcst. cbn in Hfcst.
        pose proof (typing_wf_local Hfcst) as HwfΓ.
        assert (Hinst : consistent_instance_ext Σ decl.(cst_universes) u).
        { clear -Hfcst Hdecl wfΣ.
          remember (tConst c u) as e eqn:He.
          induction Hfcst; try discriminate.
          - injection He as <- <-.
            unshelve eapply declared_constant_to_gen in d; tea.
            unshelve eapply declared_constant_to_gen in Hdecl; tea.
            unfold PCUICLookup.declared_constant_gen in d, Hdecl.
            rewrite d in Hdecl. injection Hdecl as <-. exact c0.
          - exact (IHHfcst1 wfΣ Hdecl He).
          - exact (IHHfcst1 wfΣ Hdecl He).
          - exact (IHHfcst1 wfΣ Hdecl He). }
        pose proof (forget_typing (Hqbody u Γ HwfΓ Hinst)) as Hfb_Γ.
        pose proof (forget_typing (Hqsort u Γ HwfΓ Hinst)) as Hft_Γ.
        cbn in Hfb_Γ, Hft_Γ.
        assert (Hsp_u : subst_instance_sort u (qenv_const_sort Μ c) = sSProp).
        { rewrite <- (is_sprop_subst_instance u) in Hsp.
          destruct (subst_instance_sort u (qenv_const_sort Μ c)); cbn in Hsp; try reflexivity; discriminate. }
        rewrite Hsp_u in Hft_Γ.
        pose proof (irrel_merase_box (forget_ctx Γ) (env_of_ctx Σ Μ Γ) (qsubst_instance u qbody) (forget (qsubst_instance u qT'))
                      (env_of_ctx_sprop_ok Γ) Hfb_Γ (sSProp; (Hft_Γ, box eq_refl))) as Hbox.
        unfold merase in Hbox. rewrite merase0_qsubst_instance in Hbox. exact Hbox.
      + apply mjoin_of_mred, mred_of_mpar_comp.
        assert (Hqd : qδ c = Some (merase0 Σ Μ qbody)).
        { unfold qδ, qdelta. rewrite Hsp.
          assert (Hgen : lookup_env Σ.1 c = Some (ConstantDecl decl)).
          { unshelve eapply declared_constant_to_gen in Hdecl; tea. }
          rewrite Hgen, Hbd, Hqbd. reflexivity. }
        pose proof (Hdc c (merase0 Σ Μ qbody) Hqd) as Hcl.
        rewrite (mclosed_subst _ _ Hcl).
        apply mpc_delta. exact Hqd.
    - (* 19. qconv_Iota *)
      eapply qconv_Iota_sound; eassumption.
    - (* 20. qconv_Proj_red *)
      pose proof (qdeclared_projection_pcuic Hdp) as Hdecl.
      destruct (Sort.is_sprop s) eqn:Hsp.
      + unfold merase; cbn. rewrite Hsp. cbn [msubst_fn].
        apply mjoin_sym, mjoin_of_mred.
        pose proof (forget_typing Hp) as Hfp.
        pose proof (forget_typing Harg) as Hfarg.
        assert (Hirr_T : is_irrelevant typing Σ (forget_ctx Γ) (forget T)).
        { destruct (annotated_typing_boundary (wfΣ := wfΣ) Hfp) as [sT HsT].
          assert (Hproj_chain : { A0 & typing Σ (forget_ctx Γ) A0 (tSort s) * Chain Σ (forget_ctx Γ) A0 (forget T) }).
          { clear -Hfp.
            remember (forget (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u' args))) as e eqn:He.
            induction Hfp; cbn in He; try discriminate.
            - injection He as <- <- _ <- ->.
              eexists; split; [exact Hfp2 | apply chain_nil].
            - destruct (IHHfp1 He) as [A0 [Hs0 Hch]].
              exists A0; split; [exact Hs0 | eapply chain_snoc; [exact Hch | exists s0; exact c]].
            - destruct (IHHfp1 He) as [A0 [Hs0 Hch]].
              exists A0; split; [exact Hs0 | eapply chain_trans; [exact Hch | eapply chain_raise; [exact Hfp2 | exact w | exact l | apply chain_nil]]].
            - destruct (IHHfp1 He) as [A0 [Hs0 Hch]].
              exists A0; split; [exact Hs0 | eapply chain_trans; [exact Hch | eapply chain_lower; [exact Hfp2 | exact w | exact l | apply chain_nil]]]. }
          destruct Hproj_chain as [A0 [Hsort0 Hch]].
          pose proof (chain_sprop_agree Hch Hsort0 HsT) as Hs_eq.
          rewrite Hsp in Hs_eq.
          assert (HsT_s : sT = sSProp) by (destruct sT; cbn in Hs_eq; try reflexivity; discriminate).
          subst sT. exists sSProp; split; [exact HsT | constructor; reflexivity]. }
        eapply irrel_merase_box; [apply env_of_ctx_sprop_ok | exact Hfarg | exact Hirr_T].
      + unfold merase; cbn. rewrite Hsp.
        assert (Hsi : is_sprop_ind Σ p.(proj_ind) = false).
        { pose proof (is_sprop_ind_declared wfΣ (proj1 (proj1 Hdecl))) as Hsi0.
          cbn in Hsi0. rewrite Hsi0.
          destruct (Sort.is_sprop idecl.(ind_sort)) eqn:Hisp; [| reflexivity].
          exfalso.
          pose proof (sprop_proj_ind_sort Hdecl Hisp) as Hp_sp.
          pose proof (qtype_Proj_eq_sort _ _ _ _ _ _ _ _ _ _ _ _ _ Hdecl Hp) as Heqs.
          pose proof (eq_sort_is_sprop Heqs) as Heq_sp.
          rewrite is_sprop_subst_instance, Hp_sp, Hsp in Heq_sp. discriminate. }
        rewrite Hsi. cbn [msubst_fn]. rewrite map_map.
        apply mjoin_of_mred, mred_of_mpar_comp.
        eapply mpc_proj_red.
        * apply Forall2_refl_gen, Forall_forall; intros; apply mpar_comp_refl.
        * rewrite nth_error_map, Hnth. reflexivity.
    - (* 20. qconv_Fix_red *)
      unfold qunfold_fix in Hunf.
      destruct (nth_error mfix idx) as [d|] eqn:Hidx; [| discriminate].
      injection Hunf as <- <-.
      destruct (Sort.is_sprop d.(qdef_sort)) eqn:Hsp.
      + destruct args as [| a0 args']; [cbn in Hnth; destruct d.(qdef_rarg); discriminate |].
        pose proof (typing_qmkApps_head_app (forget_ctx Γ) (qFix mfix idx) a0 args' (forget T) (forget_typing Hfix))
          as [Hfix_prod Hprod_s].
        assert (Hscod_sp : Sort.is_sprop a0.(qaa_scod) = true).
        { assert (Hfix_chain : { A0 & typing Σ (forget_ctx Γ) A0 (tSort d.(qdef_sort)) *
                    Chain Σ (forget_ctx Γ) A0 (tProd a0.(qaa_name) a0.(qaa_sdom) a0.(qaa_scod) (forget a0.(qaa_dom)) (forget a0.(qaa_cod))) }).
          { clear -Hfix_prod Hidx.
            remember (forget (qFix mfix idx)) as e eqn:He.
            induction Hfix_prod; cbn in He; try discriminate.
            - injection He as Hmap <-.
              pose proof (conv_boundary_dtype_sorting (All_def_type_of_c a1) e) as Hs.
              rewrite Hmap, nth_error_map, Hidx in e; cbn in e; injection e as <-.
              exists (forget d.(qdef_type)); split; [exact Hs | apply chain_nil].
            - destruct (IHHfix_prod1 He) as [A0 [Hs0 Hch]].
              exists A0; split; [exact Hs0 | eapply chain_snoc; [exact Hch | exists s; exact c]].
            - destruct (IHHfix_prod1 He) as [A0 [Hs0 Hch]].
              exists A0; split; [exact Hs0 | eapply chain_trans; [exact Hch | eapply chain_raise; [exact Hfix_prod2 | exact w | exact l | apply chain_nil]]].
            - destruct (IHHfix_prod1 He) as [A0 [Hs0 Hch]].
              exists A0; split; [exact Hs0 | eapply chain_trans; [exact Hch | eapply chain_lower; [exact Hfix_prod2 | exact w | exact l | apply chain_nil]]]. }
          destruct Hfix_chain as [A0 [Hsort0 Hch]].
          pose proof (chain_sprop_agree Hch Hsort0 Hprod_s) as Heq_sp.
          rewrite sort_of_product_is_sprop, Hsp in Heq_sp. symmetry. exact Heq_sp. }
        (* Both sides have qApp with a0.(qaa_scod) = sSProp, so both erase to the same term! *)
        cbn. apply merase_qmkApps_mjoin.
        unfold merase; cbn. rewrite Hscod_sp. apply mjoin_refl.
      + apply merase_qmkApps_mjoin.
        apply mjoin_of_mred.
        unfold merase; cbn. rewrite Hidx, Hsp. cbn [msubst_fn].
        rewrite map_map, length_map.
        set (bodies := List.map (fun d' => if Sort.is_sprop d'.(qdef_sort) then mBox
                                           else msubst_fn (up_sub_k #|mfix| (env_of_ctx Σ Μ Γ)) (merase0 Σ Μ d'.(qdef_body))) mfix).
        replace (List.map (fun x => msubst_fn (up_sub_k #|mfix| (env_of_ctx Σ Μ Γ))
                   (if Sort.is_sprop x.(qdef_sort) then mBox else merase0 Σ Μ x.(qdef_body))) mfix)
          with bodies by (unfold bodies; apply map_ext; intros d'; destruct (Sort.is_sprop d'.(qdef_sort)); reflexivity).
        eapply mred_trans.
        * apply mred_of_mpar_comp.
          eapply mpc_fix_red; [apply Forall2_refl_gen, Forall_forall; intros; apply mpar_comp_refl |].
          unfold bodies. rewrite nth_error_map, Hidx. cbn. rewrite Hsp. reflexivity.
        * change (msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ (qsubst0 (qfix_subst mfix) d.(qdef_body))))
            with (merase Σ Μ (env_of_ctx Σ Μ Γ) (qsubst0 (qfix_subst mfix) d.(qdef_body))).
          rewrite merase_qsubst0.
          assert (Hrhs :
            merase Σ Μ (mscons_list (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) (qfix_subst mfix)) (env_of_ctx Σ Μ Γ)) d.(qdef_body) =
            msubst0 (List.map (merase Σ Μ (env_of_ctx Σ Μ Γ)) (qfix_subst mfix))
                    (msubst_fn (up_sub_k #|mfix| (env_of_ctx Σ Μ Γ)) (merase0 Σ Μ d.(qdef_body)))).
          { unfold merase, msubst0. rewrite msubst_comp.
            apply msubst_ext. intros n.
            unfold up_sub_k, mscons_list, mids. rewrite length_map, qfix_subst_length.
            destruct (Nat.ltb n #|mfix|) eqn:Hlt.
            - cbn. destruct (nth_error (List.map (fun t => msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ t)) (qfix_subst mfix)) n) eqn:Hn; [reflexivity |].
              exfalso. apply nth_error_None in Hn. rewrite length_map, qfix_subst_length in Hn. apply Nat.ltb_lt in Hlt. lia.
            - apply Nat.ltb_ge in Hlt.
              destruct (nth_error (List.map (fun t => msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ t)) (qfix_subst mfix)) n) eqn:Hn.
              + exfalso. assert (n < #|List.map (fun t => msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ t)) (qfix_subst mfix)|) by (apply nth_error_Some; congruence).
                rewrite length_map, qfix_subst_length in H. lia.
              + rewrite msubst_mren. symmetry.
                erewrite msubst_ext; [apply msubst_ids |].
                intros y.
                destruct (nth_error (List.map (fun t => msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ t)) (qfix_subst mfix)) (#|mfix| + y)) eqn:Hy.
                * exfalso. assert (#|mfix| + y < #|List.map (fun t => msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ t)) (qfix_subst mfix)|) by (apply nth_error_Some; congruence).
                  rewrite length_map, qfix_subst_length in H. lia.
                * unfold mids. f_equal. lia. }
          rewrite Hrhs.
          apply mred_of_mpar_comp, mpar_comp_msubst0; [exact Hdc | | apply mpar_comp_refl].
          apply mpar_comp_qfix_subst. reflexivity.
    - (* 21. qconv_PI *)
      pose proof (irrel_merase_box (forget_ctx Γ) (env_of_ctx Σ Μ Γ) t (forget A) (env_of_ctx_sprop_ok Γ) (forget_typing Ht) Hirr) as H1.
      pose proof (irrel_merase_box (forget_ctx Γ) (env_of_ctx Σ Μ Γ) u (forget A) (env_of_ctx_sprop_ok Γ) (forget_typing Hu) Hirr) as H2.
      exists mBox; split; assumption.
    - (* 22. qconv_Eta_fun *)
      destruct (Sort.is_sprop sB) eqn:HspB.
      + assert (HsB_s : sB = sSProp) by (destruct sB; cbn in HspB; try reflexivity; discriminate).
        subst sB.
        assert (Hirr_prod : is_irrelevant typing Σ (forget_ctx Γ) (forget (qProd na ρ sA sSProp A B))).
        { exists sSProp. split.
          - change sSProp with (Sort.sort_of_product sA sSProp).
            cbn. eapply type_Prod.
            + split; [exact tt | exists sA; split; [exact (forget_typing HA) | exact (box_map (conj eq_refl) Hrel)]].
            + exact (forget_typing HB).
          - constructor; reflexivity. }
        pose proof (irrel_merase_box (forget_ctx Γ) (env_of_ctx Σ Μ Γ) t _ (env_of_ctx_sprop_ok Γ) (forget_typing Ht) Hirr_prod) as H1.
        pose proof (irrel_merase_box (forget_ctx Γ) (env_of_ctx Σ Μ Γ) u _ (env_of_ctx_sprop_ok Γ) (forget_typing Hu) Hirr_prod) as H2.
        exists mBox; split; assumption.
      + pose proof (IHc _ _ _ _ Heta) as Hje.
        cbn [env_of_ctx qvass qd_body qd_sort] in Hje.
        unfold merase in Hje; cbn [merase0] in Hje.
        rewrite HspB in Hje.
        destruct (Sort.is_sprop sA) eqn:HspA; cbn [msubst_fn] in Hje.
        * assert (Hrew : forall x,
            msubst_fn (mscons mBox (env_of_ctx Σ Μ Γ)) (merase0 Σ Μ (qlift0 1 x)) =
            merase Σ Μ (env_of_ctx Σ Μ Γ) x).
          { intros x. change (merase Σ Μ (mscons mBox (env_of_ctx Σ Μ Γ)) (qlift0 1 x) = merase Σ Μ (env_of_ctx Σ Μ Γ) x).
            rewrite merase_qlift0. reflexivity. }
          rewrite !Hrew in Hje.
          pose proof (mjoin_lamS _ ρ _ _ Hje) as Hlam.
          eapply mjoin_trans; [exact Hdc | apply mjoin_sym, mjoin_of_mred, mred_of_eta1; apply eta1_rootS |].
          eapply mjoin_trans; [exact Hdc | exact Hlam | apply mjoin_of_mred, mred_of_eta1; apply eta1_rootS].
        * assert (Hrew : forall x,
            msubst_fn (up_sub (env_of_ctx Σ Μ Γ)) (merase0 Σ Μ (qlift0 1 x)) =
            mren S (merase Σ Μ (env_of_ctx Σ Μ Γ) x)).
          { intros x. change (merase Σ Μ (up_sub (env_of_ctx Σ Μ Γ)) (qlift0 1 x) = mren S (merase Σ Μ (env_of_ctx Σ Μ Γ) x)).
            rewrite merase_qlift0. unfold merase. rewrite mren_msubst. reflexivity. }
          rewrite !Hrew in Hje.
          pose proof (mjoin_lam _ ρ _ _ Hje) as Hlam.
          eapply mjoin_trans; [exact Hdc | apply mjoin_sym, mjoin_of_mred, mred_of_eta1; apply eta1_root |].
          eapply mjoin_trans; [exact Hdc | exact Hlam | apply mjoin_of_mred, mred_of_eta1; apply eta1_root].
    - (* 23. qconv_Raise *) exact (IHc _ _ _ _ Htu).
    - (* 24. qconv_Lower *) exact (IHc _ _ _ _ Htu).
    - (* 25. qconv_Up *) unfold merase; cbn. exact (IHc _ _ _ _ HAA').
    - (* 26. qconv_Up_refl *) unfold merase; cbn. apply mjoin_refl.
    - (* 27. qconv_Up_up *) unfold merase; cbn. apply mjoin_refl.
  Defined.

  Theorem qconv_sound_mutual :
    (forall Γ σ na' ρ sA' sB' A' B' body T,
       qtyping Σ Μ Γ σ (qLambda na' ρ sA' sB' A' B' body) T ->
       mjoin qδ (merase Σ Μ (env_of_ctx Σ Μ Γ) (qProd na' ρ sA' sB' A' B'))
                (merase Σ Μ (env_of_ctx Σ Μ Γ) T)) /\
    (forall Γ t u T,
       qconv0 qtyping Σ Μ Γ t u T ->
       mjoin qδ (merase Σ Μ (env_of_ctx Σ Μ Γ) t) (merase Σ Μ (env_of_ctx Σ Μ Γ) u)).
  Proof.
    assert (Hty : forall Γ σ t T,
      qtyping Σ Μ Γ σ t T ->
      forall na' ρ sA' sB' A' B' body,
        t = qLambda na' ρ sA' sB' A' B' body ->
        mjoin qδ (merase Σ Μ (env_of_ctx Σ Μ Γ) (qProd na' ρ sA' sB' A' B'))
                 (merase Σ Μ (env_of_ctx Σ Μ Γ) T)).
    { fix IHt 5.
      intros Γ σ t T H na' ρ sA' sB' A' B' body Heq.
      destruct H; try discriminate.
      - clear IHt. injection Heq as <- <- <- <- <- <- <-. apply mjoin_refl.
      - eapply mjoin_trans; [exact Hdc | exact (IHt _ _ _ _ H _ _ _ _ _ _ _ Heq) |].
        eapply qconv_sound_gen; [| exact q].
        intros Γ0 σ0 na0 ρ0 sA0 sB0 A0 B0 bd0 T0 Hlam0.
        exact (IHt _ _ _ _ Hlam0 _ _ _ _ _ _ _ eq_refl).
      - unfold merase; cbn. exact (IHt _ _ _ _ H _ _ _ _ _ _ _ Heq).
      - pose proof (IHt _ _ _ _ H _ _ _ _ _ _ _ Heq) as H1'.
        unfold merase in H1'; cbn in H1'. exact H1'. }
    split.
    - intros Γ σ na' ρ sA' sB' A' B' body T H. exact (Hty _ _ _ _ H _ _ _ _ _ _ _ eq_refl).
    - apply qconv_sound_gen.
      intros Γ σ na' ρ sA' sB' A' B' body T H. exact (Hty _ _ _ _ H _ _ _ _ _ _ _ eq_refl).
  Qed.

  Theorem qconv_sound {Γ t u T} :
    qconv0 qtyping Σ Μ Γ t u T ->
    mjoin qδ (merase Σ Μ (env_of_ctx Σ Μ Γ) t) (merase Σ Μ (env_of_ctx Σ Μ Γ) u).
  Proof. exact (proj2 qconv_sound_mutual Γ t u T). Qed.

  (** ** Part 4: Main Deep Multiplicity & Sort Disjointness Theorems *)

  (** Sort family preservation: any two convertible sorts have the same sort family
      ([fSProp], [fProp], or [fType]), hence agree on [Sort.is_propositional]. *)
  Theorem qconv_sort_family_eq {Γ s1 s2 T} :
    qconv0 qtyping Σ Μ Γ (qSort s1) (qSort s2) T ->
    Sort.to_family s1 = Sort.to_family s2.
  Proof.
    intros Hconv.
    pose proof (qconv_sound Hconv) as Hj.
    unfold merase in Hj; cbn in Hj.
    exact (mjoin_mSort_inv _ _ _ Hj).
  Qed.

  Theorem qconv_sort_is_prop_eq {Γ s1 s2 T} :
    qconv0 qtyping Σ Μ Γ (qSort s1) (qSort s2) T ->
    Sort.is_propositional s1 = Sort.is_propositional s2.
  Proof.
    intros Hconv.
    pose proof (qconv_sort_family_eq Hconv) as Hfam.
    destruct s1, s2; cbn in *; try reflexivity; discriminate.
  Qed.

  (** Theorem 1: Any two convertible [qProd] types MUST have identical domain multiplicity [ρ1 = ρ2]. *)
  Theorem qconv_prod_mult_eq {Γ na na' ρ1 ρ2 sA1 sB1 sA2 sB2 A1 B1 A2 B2 T} :
    qconv0 qtyping Σ Μ Γ (qProd na ρ1 sA1 sB1 A1 B1) (qProd na' ρ2 sA2 sB2 A2 B2) T ->
    ρ1 = ρ2.
  Proof.
    intros Hconv.
    pose proof (qconv_sound Hconv) as Hj.
    unfold merase in Hj; cbn in Hj.
    destruct (mjoin_mProd_inv _ _ _ _ _ _ _ _ _ _ _ Hj) as [Hρ _].
    exact Hρ.
  Qed.

  (** Theorem 2: [@0] and [@ω] Pi types are provably non-convertible under ALL 27 rules of [qconv0]. *)
  Theorem pi_mult_nonconvertible {Γ na na' sA sB sA' sB' A B A' B' T} :
    qconv0 qtyping Σ Μ Γ (qProd na MZero sA sB A B) (qProd na' MMany sA' sB' A' B') T ->
    False.
  Proof.
    intros Hconv.
    pose proof (qconv_prod_mult_eq Hconv) as Heq.
    discriminate.
  Qed.

  (** Theorem 3: Deep inductive-argument multiplicity disjointness — e.g.,
      [List ((@0 x : Nat) -> Nat)] and [List ((x : Nat) -> Nat)] are provably
      non-convertible even through arbitrary chains of [qconv_Trans], [qconv_Sym],
      [qconv_Beta], [qconv_Zeta], [qconv_Delta], [qconv_Iota], [qconv_Proj_red],
      [qconv_Fix_red], [qconv_PI], [qconv_Eta_fun], [qconv_Up], [qconv_Conv]. *)
  Theorem ind_arg_pi_mult_nonconvertible
    {Γ ind u u' l1 l2 l1' l2' na na' sA sB sA' sB' A B A' B' T} :
    #|l1| = #|l1'| ->
    qconv0 qtyping Σ Μ Γ
      (qInd ind u (l1 ++ qProd na MZero sA sB A B :: l2))
      (qInd ind u' (l1' ++ qProd na' MMany sA' sB' A' B' :: l2')) T ->
    False.
  Proof.
    intros Hlen Hconv.
    pose proof (qconv_sound Hconv) as Hj.
    unfold merase in Hj; cbn in Hj.
    destruct (mjoin_mInd_inv _ _ _ _ _ Hj) as [_ Hargs].
    rewrite !map_app in Hargs. cbn in Hargs.
    assert (Hmid : mjoin qδ
      (msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ (qProd na MZero sA sB A B)))
      (msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ (qProd na' MMany sA' sB' A' B')))).
    { assert (Hnth_l :
        nth_error (List.map (msubst_fn (env_of_ctx Σ Μ Γ)) (List.map (merase0 Σ Μ) l1) ++
          msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ (qProd na MZero sA sB A B)) ::
          List.map (msubst_fn (env_of_ctx Σ Μ Γ)) (List.map (merase0 Σ Μ) l2)) #|l1| =
        Some (msubst_fn (env_of_ctx Σ Μ Γ) (merase0 Σ Μ (qProd na MZero sA sB A B)))).
      { rewrite nth_error_app2; [| rewrite !length_map; lia].
        rewrite !length_map, Nat.sub_diag. reflexivity. }
      destruct (Forall2_nth_error_l Hargs Hnth_l) as [y [Hy Hjy]].
      rewrite nth_error_app2 in Hy; [| rewrite !length_map; lia].
      rewrite !length_map, <- Hlen, Nat.sub_diag in Hy. cbn in Hy.
      injection Hy as <-. exact Hjy. }
    cbn in Hmid.
    destruct (mjoin_mProd_inv _ _ _ _ _ _ _ _ _ _ _ Hmid) as [Hρ _].
    discriminate.
  Qed.

  (** ** Theorem 4: Anti-Laundering Regression — [no_case_mult_laundering]
      Proves that a 0-field constructor match (such as
      [match true with | true => id_ω | false => ... end]) whose branch 0 has
      an [@ω]-lambda body can NEVER be typed at an [@0] Pi type
      [(@0 x : A') -> B']. *)

  Lemma qlift_0 t : forall k, qlift 0 k t = t.
  Proof.
    induction t using qterm_rect_all; intros k0; cbn;
      try (f_equal; auto; fail).
    - destruct (Nat.leb k0 n); reflexivity.
    - f_equal. induction X; cbn; [reflexivity | f_equal; auto].
    - f_equal. induction X; cbn; [reflexivity | f_equal; auto].
    - f_equal; [| apply IHt0 |].
      + destruct p; unfold qmap_predicate_k; cbn in *.
        f_equal.
        * induction X; cbn; [reflexivity | f_equal; auto].
        * induction X0; cbn; [reflexivity | f_equal; auto].
        * apply IHt.
      + induction X2 as [| [bctx bbd] bs [_ Hbd] _ IH]; cbn in *; [reflexivity |].
        f_equal; [| exact IH]. unfold qlift_branch; cbn. f_equal. apply Hbd.
    - f_equal; [| apply IHt].
      induction X; cbn; [reflexivity | f_equal; auto].
    - f_equal. generalize (#|mfix| + k0) as kk. intros kk.
      induction X as [| [dna dty dbd drarg dsort] ds [Hty Hbd] _ IH]; cbn in *; [reflexivity |].
      f_equal; [| exact IH]. unfold qlift_def; cbn. f_equal; [apply Hty | apply Hbd].
  Qed.

  Lemma qlift_ctx_0 Δ : forall k, qlift_ctx 0 k Δ = Δ.
  Proof.
    induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros k; cbn; [reflexivity | |].
    - f_equal; [| apply IH]. unfold qlift_decl; cbn. f_equal; [f_equal; apply qlift_0 | apply qlift_0].
    - f_equal; [| apply IH]. unfold qlift_decl; cbn. f_equal; apply qlift_0.
  Qed.

  Lemma qtyping_qCase_mjoin {Γ σ ci p c brs T} :
    qtyping Σ Μ Γ σ (qCase ci p c brs) T ->
    { mdecl & { idecl & { qmdecl & { qidecl & { indices & { ps &
      let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
      let qptm := qcase_motive qpredctx p in
      qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl ×
      qcase_side_conditions qtyping Σ Μ Γ ci p ps mdecl idecl qmdecl qidecl indices qpredctx ×
      qcase_branch_typing qtyping Σ Μ Γ (eff_mode σ ps) ci p ps mdecl idecl qmdecl qidecl qptm brs ×
      Box (mjoin qδ (merase Σ Μ (env_of_ctx Σ Μ Γ) (qcase_type qpredctx p indices c))
                    (merase Σ Μ (env_of_ctx Σ Μ Γ) T)) } } } } } }.
  Proof.
    intros H. remember (qCase ci p c brs) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - clear IH. injection Heq as <- <- <- <-.
      exists mdecl, idecl, qmdecl, qidecl, indices, ps.
      split; [assumption | split; [assumption | split; [assumption | constructor; apply mjoin_refl]]].
    - destruct (IH _ _ _ _ H Heq) as [md [id [qmd [qid [inds [ps0 [Hdi [Hside [Hbrs [Hj]]]]]]]]]].
      exists md, id, qmd, qid, inds, ps0.
      split; [exact Hdi | split; [exact Hside | split; [exact Hbrs | constructor; eapply mjoin_trans; [exact Hdc | exact Hj | exact (qconv_sound q)]]]].
    - destruct (IH _ _ _ _ H Heq) as [md [id [qmd [qid [inds [ps0 [Hdi [Hside [Hbrs [Hj]]]]]]]]]].
      exists md, id, qmd, qid, inds, ps0.
      split; [exact Hdi | split; [exact Hside | split; [exact Hbrs | constructor; unfold merase; cbn; exact Hj]]].
    - destruct (IH _ _ _ _ H Heq) as [md [id [qmd [qid [inds [ps0 [Hdi [Hside [Hbrs [Hj]]]]]]]]]].
      exists md, id, qmd, qid, inds, ps0.
      split; [exact Hdi | split; [exact Hside | split; [exact Hbrs | constructor; unfold merase in Hj; cbn in Hj; exact Hj]]].
  Qed.

  Theorem no_case_mult_laundering
    {Γ σ ci p brs br0 mdecl idecl qmdecl qidecl qcdecl na na' sA sB sA' sB' A B A' B' body} :
    qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl ->
    qmdecl.(qind_params) = [] ->
    qidecl.(qind_indices) = [] ->
    nth_error qidecl.(qind_ctors) 0 = Some qcdecl ->
    qcdecl.(qcstr_args) = [] ->
    qcdecl.(qcstr_indices) = [] ->
    nth_error brs 0 = Some br0 ->
    br0.(qb_body) = qLambda na MMany sA sB A B body ->
    qtyping Σ Μ Γ σ (qCase ci p (qConstruct ci.(ci_ind) 0 p.(qpuinst) []) brs)
      (qProd na' MZero sA' sB' A' B') ->
    False.
  Proof.
    intros Hdi Hparams Hindices Hctor0 Hcargs Hcidx Hbr0 Hbody0 Hty.
    destruct (qtyping_qCase_mjoin Hty) as [md' [id' [qmd' [qid' [inds [ps [Hdi' [Hside [Hbrs [Hcase_j]]]]]]]]]].
    (* Uniqueness of inductive declaration under wf Σ *)
    assert (Heq_ind : md' = mdecl /\ id' = idecl /\ qmd' = qmdecl /\ qid' = qidecl).
    { pose proof Hdi.(qdi_pcuic) as Hpc1. pose proof Hdi'.(qdi_pcuic) as Hpc2.
      unshelve eapply declared_inductive_to_gen in Hpc1; tea.
      unshelve eapply declared_inductive_to_gen in Hpc2; tea.
      destruct (declared_inductive_inj Hpc2 Hpc1) as [<- <-].
      pose proof Hdi.(qdi_mind) as Hm1. rewrite Hdi'.(qdi_mind) in Hm1. injection Hm1 as <-.
      pose proof Hdi.(qdi_body) as Hb1. rewrite Hdi'.(qdi_body) in Hb1. injection Hb1 as <-.
      repeat split. }
    destruct Heq_ind as [-> [-> [-> ->]]].
    (* Empty params and indices force p.(qpparams) = [] and inds = [] *)
    destruct Hside as [_ [_ [_ [_ [_ [_ [_ [Htel _]]]]]]]].
    unfold qind_telescope in Htel. rewrite Hparams, Hindices in Htel. cbn in Htel.
    inversion Htel as [Heq_pi | |].
    symmetry in Heq_pi. apply app_eq_nil in Heq_pi as [Hppars Hinds]. subst inds.
    (* Extract branch 0 typing *)
    destruct Hbrs as [_ Hbrs_all].
    destruct qidecl.(qind_ctors) as [| qcd0 qcds]; cbn in Hctor0; [discriminate |].
    injection Hctor0 as ->.
    destruct brs as [| b0 bs]; cbn in Hbr0; [discriminate |].
    injection Hbr0 as ->.
    inversion Hbrs_all as [| ? ? ? ? [_ [_ [Hty_br0 _]]] _]; subst.
    (* Compute qcase_branch_type for 0-param, 0-index, 0-arg constructor 0 *)
    assert (Hbrctx_eq :
      qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br0
        (qcase_motive (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p) 0 qcdecl =
      ([], qcase_type (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p []
             (qConstruct ci.(ci_ind) 0 p.(qpuinst) []))).
    { unfold qcase_branch_type, qcase_branch_type_gen, qcase_type.
      rewrite Hcargs, Hcidx, Hppars. cbn [Datatypes.length List.map app].
      f_equal.
      - unfold qcase_branch_context_gen, qpre_case_branch_context_gen, qcstr_branch_context,
               qinst_case_context, qexpand_lets_ctx, qexpand_lets_k_ctx.
        rewrite Hcargs. cbn. destruct (qforget_types br0.(qb_ctx)); reflexivity.
      - unfold qlift0. rewrite qlift_0, qlift_ctx_0.
        unfold qcase_predicate_context. rewrite Hppars. reflexivity. }
    rewrite Hbrctx_eq in Hty_br0. cbn [fst snd app] in Hty_br0.
    rewrite Hbody0 in Hty_br0.
    (* By lambda type inversion, mProd MMany joins with merase(qcase_type), which joins with mProd MZero *)
    pose proof (proj1 qconv_sound_mutual _ _ _ _ _ _ _ _ _ _ Hty_br0) as Hlam_j.
    pose proof (mjoin_trans _ Hdc _ _ _ Hlam_j Hcase_j) as Hprod_j.
    unfold merase in Hprod_j; cbn in Hprod_j.
    destruct (mjoin_mProd_inv _ _ _ _ _ _ _ _ _ _ _ Hprod_j) as [Hρ _].
    discriminate.
  Qed.

End QConvSoundness.

(** ** Unconditional Instantiation under [prop_checker_flags] (ZERO Extra Hypotheses!) *)

Section PropFlagsUnconditional.
  Local Existing Instance prop_checker_flags.
  Context {gc : GuardChecker}
          {positivity_criterion : PositivityCriterion}
          {positivity_stable : PositivityStable}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

  Lemma sort_relevance_unique_prop (Σ : global_env_ext) :
    wf Σ ->
    SortRelevanceUnique Σ.
  Proof.
    intros wfΣ Γ A s1 s2 H1 H2.
    pose proof (typing_wf_sort wfΣ H1) as Hw1.
    pose proof (typing_wf_sort wfΣ H2) as Hw2.
    destruct s1, s2; cbn in Hw1, Hw2 |- *; try reflexivity; discriminate.
  Qed.

  Theorem qconv_sort_family_eq_prop {Σ : global_env_ext} {Μ Γ s1 s2 T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    qconv0 qtyping Σ Μ Γ (qSort s1) (qSort s2) T ->
    Sort.to_family s1 = Sort.to_family s2.
  Proof.
    intros wfΣ wfM.
    exact (qconv_sort_family_eq wfΣ wfM (sort_relevance_unique_prop Σ wfΣ)).
  Qed.

  Theorem qconv_sort_is_prop_eq_prop {Σ : global_env_ext} {Μ Γ s1 s2 T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    qconv0 qtyping Σ Μ Γ (qSort s1) (qSort s2) T ->
    Sort.is_propositional s1 = Sort.is_propositional s2.
  Proof.
    intros wfΣ wfM.
    exact (qconv_sort_is_prop_eq wfΣ wfM (sort_relevance_unique_prop Σ wfΣ)).
  Qed.

  Theorem qconv_prod_mult_eq_prop {Σ : global_env_ext} {Μ Γ na na' ρ1 ρ2 sA1 sB1 sA2 sB2 A1 B1 A2 B2 T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    qconv0 qtyping Σ Μ Γ
      (qProd na ρ1 sA1 sB1 A1 B1) (qProd na' ρ2 sA2 sB2 A2 B2) T ->
    ρ1 = ρ2.
  Proof.
    intros wfΣ wfM.
    exact (qconv_prod_mult_eq wfΣ wfM (sort_relevance_unique_prop Σ wfΣ)).
  Qed.

  Theorem pi_mult_nonconvertible_prop {Σ : global_env_ext} {Μ Γ na na' sA sB sA' sB' A B A' B' T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    qconv0 qtyping Σ Μ Γ
      (qProd na MZero sA sB A B) (qProd na' MMany sA' sB' A' B') T ->
    False.
  Proof.
    intros wfΣ wfM.
    exact (pi_mult_nonconvertible wfΣ wfM (sort_relevance_unique_prop Σ wfΣ)).
  Qed.

  Theorem ind_arg_pi_mult_nonconvertible_prop
    {Σ : global_env_ext} {Μ Γ ind u u' l1 l2 l1' l2' na na' sA sB sA' sB' A B A' B' T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    #|l1| = #|l1'| ->
    qconv0 qtyping Σ Μ Γ
      (qInd ind u (l1 ++ qProd na MZero sA sB A B :: l2))
      (qInd ind u' (l1' ++ qProd na' MMany sA' sB' A' B' :: l2')) T ->
    False.
  Proof.
    intros wfΣ wfM.
    exact (ind_arg_pi_mult_nonconvertible wfΣ wfM (sort_relevance_unique_prop Σ wfΣ)).
  Qed.

  Theorem no_case_mult_laundering_prop
    {Σ : global_env_ext} {Μ Γ σ ci p brs br0 mdecl idecl qmdecl qidecl qcdecl na na' sA sB sA' sB' A B A' B' body} :
    wf Σ ->
    wf_qenv Σ Μ ->
    qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl ->
    qmdecl.(qind_params) = [] ->
    qidecl.(qind_indices) = [] ->
    nth_error qidecl.(qind_ctors) 0 = Some qcdecl ->
    qcdecl.(qcstr_args) = [] ->
    qcdecl.(qcstr_indices) = [] ->
    nth_error brs 0 = Some br0 ->
    br0.(qb_body) = qLambda na MMany sA sB A B body ->
    qtyping Σ Μ Γ σ (qCase ci p (qConstruct ci.(ci_ind) 0 p.(qpuinst) []) brs)
      (qProd na' MZero sA' sB' A' B') ->
    False.
  Proof.
    intros wfΣ wfM.
    exact (no_case_mult_laundering wfΣ wfM (sort_relevance_unique_prop Σ wfΣ)).
  Qed.

End PropFlagsUnconditional.

(** ** Instantiation for Arbitrary [checker_flags] (including [sprop_checker_flags])
       via Rocq4All's [PCUICNormalComplete.sort_is_prop_unique] *)

Section SPropFlagsNormal.
  Context {cf : checker_flags} {gc : GuardChecker}
          {positivity_criterion : PositivityCriterion}
          {positivity_stable : PositivityStable}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

  Lemma sort_relevance_unique_of_normal (Σ : global_env_ext)
    (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hInj : DeepTypeCtorInjStatement Σ) :
    SortRelevanceUnique Σ.
  Proof.
    intros Γ A s1 s2 H1 H2.
    exact (sort_is_prop_unique wfΣ hNorm hInj H1 H2).
  Qed.

  Lemma sort_is_propositional_unique_of_normal (Σ : global_env_ext)
    (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hInj : DeepTypeCtorInjStatement Σ) :
    forall Γ A s1 s2,
      typing Σ Γ A (tSort s1) ->
      typing Σ Γ A (tSort s2) ->
      Sort.is_propositional s1 = Sort.is_propositional s2.
  Proof.
    intros Γ A s1 s2 H1 H2.
    pose proof (eq_sort_to_family (PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj H1 H2)) as Hfam.
    destruct s1, s2; cbn in *; try reflexivity; discriminate.
  Qed.

  Theorem qconv_sort_family_eq_sprop {Σ : global_env_ext} {Μ Γ s1 s2 T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    TypingCertificates.DeepNormalizationIn Σ ->
    DeepTypeCtorInjStatement Σ ->
    qconv0 qtyping Σ Μ Γ (qSort s1) (qSort s2) T ->
    Sort.to_family s1 = Sort.to_family s2.
  Proof.
    intros wfΣ wfM hNorm hInj.
    exact (qconv_sort_family_eq wfΣ wfM (sort_relevance_unique_of_normal Σ wfΣ hNorm hInj)).
  Qed.

  Theorem qconv_sort_is_prop_eq_sprop {Σ : global_env_ext} {Μ Γ s1 s2 T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    TypingCertificates.DeepNormalizationIn Σ ->
    DeepTypeCtorInjStatement Σ ->
    qconv0 qtyping Σ Μ Γ (qSort s1) (qSort s2) T ->
    Sort.is_propositional s1 = Sort.is_propositional s2.
  Proof.
    intros wfΣ wfM hNorm hInj.
    exact (qconv_sort_is_prop_eq wfΣ wfM (sort_relevance_unique_of_normal Σ wfΣ hNorm hInj)).
  Qed.

  Theorem qconv_prod_mult_eq_sprop {Σ : global_env_ext} {Μ Γ na na' ρ1 ρ2 sA1 sB1 sA2 sB2 A1 B1 A2 B2 T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    TypingCertificates.DeepNormalizationIn Σ ->
    DeepTypeCtorInjStatement Σ ->
    qconv0 qtyping Σ Μ Γ (qProd na ρ1 sA1 sB1 A1 B1) (qProd na' ρ2 sA2 sB2 A2 B2) T ->
    ρ1 = ρ2.
  Proof.
    intros wfΣ wfM hNorm hInj.
    exact (qconv_prod_mult_eq wfΣ wfM (sort_relevance_unique_of_normal Σ wfΣ hNorm hInj)).
  Qed.

  Theorem pi_mult_nonconvertible_sprop {Σ : global_env_ext} {Μ Γ na na' sA sB sA' sB' A B A' B' T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    TypingCertificates.DeepNormalizationIn Σ ->
    DeepTypeCtorInjStatement Σ ->
    qconv0 qtyping Σ Μ Γ (qProd na MZero sA sB A B) (qProd na' MMany sA' sB' A' B') T ->
    False.
  Proof.
    intros wfΣ wfM hNorm hInj.
    exact (pi_mult_nonconvertible wfΣ wfM (sort_relevance_unique_of_normal Σ wfΣ hNorm hInj)).
  Qed.

  Theorem ind_arg_pi_mult_nonconvertible_sprop
    {Σ : global_env_ext} {Μ Γ ind u u' l1 l2 l1' l2' na na' sA sB sA' sB' A B A' B' T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    TypingCertificates.DeepNormalizationIn Σ ->
    DeepTypeCtorInjStatement Σ ->
    #|l1| = #|l1'| ->
    qconv0 qtyping Σ Μ Γ
      (qInd ind u (l1 ++ qProd na MZero sA sB A B :: l2))
      (qInd ind u' (l1' ++ qProd na' MMany sA' sB' A' B' :: l2')) T ->
    False.
  Proof.
    intros wfΣ wfM hNorm hInj.
    exact (ind_arg_pi_mult_nonconvertible wfΣ wfM (sort_relevance_unique_of_normal Σ wfΣ hNorm hInj)).
  Qed.

  Theorem no_case_mult_laundering_sprop
    {Σ : global_env_ext} {Μ Γ σ ci p brs br0 mdecl idecl qmdecl qidecl qcdecl na na' sA sB sA' sB' A B A' B' body} :
    wf Σ ->
    wf_qenv Σ Μ ->
    TypingCertificates.DeepNormalizationIn Σ ->
    DeepTypeCtorInjStatement Σ ->
    qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl ->
    qmdecl.(qind_params) = [] ->
    qidecl.(qind_indices) = [] ->
    nth_error qidecl.(qind_ctors) 0 = Some qcdecl ->
    qcdecl.(qcstr_args) = [] ->
    qcdecl.(qcstr_indices) = [] ->
    nth_error brs 0 = Some br0 ->
    br0.(qb_body) = qLambda na MMany sA sB A B body ->
    qtyping Σ Μ Γ σ (qCase ci p (qConstruct ci.(ci_ind) 0 p.(qpuinst) []) brs)
      (qProd na' MZero sA' sB' A' B') ->
    False.
  Proof.
    intros wfΣ wfM hNorm hInj.
    exact (no_case_mult_laundering wfΣ wfM (sort_relevance_unique_of_normal Σ wfΣ hNorm hInj)).
  Qed.

End SPropFlagsNormal.

