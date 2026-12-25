(* Distributed under the terms of the MIT license. *)
(** A universe raise into a function returning data can be checked by
    conversion alone. This is useful for higher-order runtime inputs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary
  PCUICConversionChain PCUICAlphaAdmissible PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICChainCollapse PCUICArityRaise PCUICResultClassification.
From MetaRocq.SafeChecker Require Import PCUICRaiseLift.

Fixpoint returns_data (A : term) : bool :=
  match A with
  | tInd _ _ _ => true
  | tProd _ _ _ _ B => returns_data B
  | _ => false
  end.

Section Domains.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (norm : TypingCertificates.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ)
    (cmp : DeclarativeComparisonInjectivity Σ).

Lemma data_not_arity A : forall Γ r P s b,
  returns_data A = true -> Σ ⨾ Γ ⊢ A : tSort r ->
  arity_concl P = Some s -> Chain Σ Γ A (arity_up P b) -> False.
Proof.
  induction A; intros Γ r P z b data sorted ar ch; try discriminate data;
    destruct P; cbn [arity_concl] in ar; try discriminate ar; cbn [arity_up] in ch.
  - exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ norm inj sorted ch).
  - destruct (inversion_tProd sorted) as [_ cod].
    exact (IHA2 _ _ _ _ _ data cod ar (chain_product_codomains wfΣ norm inj sorted ch)).
  - destruct (chain_target_sorted_any wfΣ ch _ sorted) as [sz hu].
    destruct (sort_agreement (chain_ctor_agree wfΣ norm inj sorted hu
      (TypingCertificates.dn_whnf_ind _ _ _ _ _) (TypingCertificates.dn_whnf_sort _ _ _)
      eq_refl eq_refl ch)) as [? impossible]. discriminate.
  - exact (chain_ind_prod_absurd wfΣ norm inj sorted ch).
Qed.

Lemma raise_data_chain {Γ X A r s} :
  Σ ⨾ Γ ⊢ X : tSort r -> Σ ⨾ Γ ⊢ A : tSort s ->
  returns_data A = true -> Raise Σ Γ X A -> Chain Σ Γ X A.
Proof.
  intros hx ha data lift.
  destruct (raise_lift_form wfΣ norm inj cmp lift _ _ hx ha)
    as [ch|[P [a [b [sp [ar [_ [_ [_ [_ [_ last]]]]]]]]]]].
  - exact ch.
  - exact (False_rect _ (data_not_arity _ _ _ _ _ _ data ha ar (chain_sym last))).
Qed.
End Domains.

From MetaRocq.PCUIC Require Import PCUICComputationalNormalSound PCUICFixArgumentRelevance
  PCUICSubstitution PCUICAnnotatedSpine PCUICGlobalEnv PCUICUsageReduction PCUICAnnotatedTypingUnique.
Import ComputationalSoundness.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** Recover a type from annotations when a constructor telescope or branch
    does not expose its expected type in the term being traversed. *)
Definition annotated_input_type t :=
  match t with
  | tLambda na sa sb A B _ => Some (tProd na sa sb A B)
  | tApp _ _ _ _ B _ a => Some (B {0 := a})
  | tLetIn _ _ b _ _ B => Some (B {0 := b})
  | tFix ds n | tCoFix ds n => option_map dtype (nth_error ds n)
  | _ => None
  end.

Definition proof_input t :=
  match t with
  | tLambda _ _ s _ _ _ | tApp _ _ s _ _ _ _ | tProj _ _ _ s _ => Sort.is_sprop s
  | tCase _ p _ _ => Sort.is_sprop p.(psort)
  | _ => false
  end.

Section Inputs.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma annotated_input_typed {Γ t A B} (ht : Σ ⨾ Γ ⊢ t : A)
    (known : annotated_input_type t = Some B) : Σ ⨾ Γ ⊢ t : B.
Proof.
  destruct t; cbn [annotated_input_type] in known; try discriminate;
    try (injection known as <-).
  - exact (annotated_lambda_principal_typing ht).
  - destruct (inversion_tLetIn ht) as [s [b [cod body]]].
    exact (type_LetIn Σ Γ _ _ _ _ _ _ _ b cod body).
  - destruct (annotated_app_inversion ht) as [dom [cod [hf ha]]].
    exact (type_App Σ Γ _ _ _ _ _ _ _ dom cod hf ha).
  - destruct (inversion_tFix (wfΣ := wfΣ) ht)
      as [d [local [guarded [sel [types [bodies [wfblock obligations]]]]]]].
    rw sel in known. injection known as <-.
    exact (type_Fix Σ Γ _ _ d local guarded sel types bodies wfblock obligations).
  - destruct (inversion_tCoFix (wfΣ := wfΣ) ht)
      as [d [local [guarded [sel [types [bodies wfblock]]]]]].
    rw sel in known. injection known as <-.
    exact (type_CoFix Σ Γ _ _ d local guarded sel types bodies wfblock).
Qed.

Lemma proof_input_typed {Γ t A} (ht : Σ ⨾ Γ ⊢ t : A)
    (proof : proof_input t = true) :
    ∑ B s, (Σ ⨾ Γ ⊢ t : B) × (Σ ⨾ Γ ⊢ B : tSort s) × (Sort.is_sprop s = true).
Proof.
  destruct t; cbn [proof_input] in proof; try discriminate.
  - destruct (annotated_lambda_parts ht) as [dom [cod _]].
    eexists _, _. split; [exact (annotated_lambda_principal_typing ht)|].
    split; [exact (type_Prod Σ Γ _ _ _ _ _ dom cod)|].
    destruct sA, sB; try discriminate; reflexivity.
  - destruct (annotated_app_inversion ht) as [dom [cod [hf ha]]].
    eexists _, _. split; [exact (type_App Σ Γ _ _ _ _ _ _ _ dom cod hf ha)|].
    exact (substitution0 (wfΣ := wfΣ) cod ha, proof).
  - destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    assert (same : p.(psort) = ps) by (destruct hs; assumption). subst ps.
    pose proof (sorted := case_type_sorting (wfΣ := wfΣ) (p := p) hd hp hs hc).
    eexists _, _. split; [|exact (sorted, proof)].
    exact (type_Case Σ Γ _ _ _ _ _ _ md id hd hp hc
      (case_side_conditions_c_of hs) (case_branch_typing_c_of hb) sorted).
  - destruct (inversion_tProj (wfΣ := wfΣ) ht)
      as [md [id [cd [pd [decl [inst [hc [count [pars [sorted eq]]]]]]]]]].
    eexists _, _. split; [|exact (sorted, proof)].
    exact (type_Proj Σ Γ _ _ _ md id cd pd _ _ decl inst hc count pars sorted eq).
Qed.
End Inputs.

From MetaRocq.PCUIC Require Import PCUICAstUtils PCUICNormalSyntax PCUICLiftSubst.
From Equations Require Import Equations.
From Stdlib Require Import Lia PeanoNat.

(** Track only the product binders just crossed. An outer variable
    might be a definition and could unfold to a sort. *)
Fixpoint bound_head (n : nat) (t : term) : bool :=
  match t with
  | tRel i => i <? n
  | tApp _ _ _ _ _ f _ => bound_head n f
  | _ => false
  end.

Fixpoint returns_bound (n : nat) (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => returns_bound (S n) B
  | _ => bound_head n t
  end.

Definition nonarity_domain A := returns_data A || returns_bound 0 A.

Lemma bound_head_lift k A : forall n, bound_head n (lift k n A) = bound_head n A.
Proof.
  induction A; intro cutoff; cbn; try reflexivity; try apply IHA3.
  destruct (cutoff <=? n) eqn:e; [|reflexivity].
  apply Nat.leb_le in e. transitivity false; [|symmetry]; apply Nat.ltb_ge; lia.
Qed.

Lemma nonarity_domain_lift k A :
  nonarity_domain (lift0 k A) = nonarity_domain A.
Proof.
  assert (data : forall n, returns_data (lift k n A) = returns_data A).
  { induction A; intros cutoff; cbn; try reflexivity; now apply IHA2. }
  assert (bound : forall n, returns_bound n (lift k n A) = returns_bound n A).
  { clear data. induction A; intros cutoff; cbn; try reflexivity; try apply IHA2; try apply bound_head_lift.
    destruct (cutoff <=? n) eqn:e; [|reflexivity]. apply Nat.leb_le in e.
    transitivity false; [|symmetry]; apply Nat.ltb_ge; lia. }
  unfold nonarity_domain, lift0. now rw data bound.
Qed.

Section Bound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (norm : TypingCertificates.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ)
    (cmp : DeclarativeComparisonInjectivity Σ).

Definition assumptions (Γ : context) n :=
  forall i, i < n -> option_map decl_body (nth_error Γ i) = Some None.

Lemma bound_head_neutral Γ n (vars : assumptions Γ n) A :
  bound_head n A = true ->
  TypingCertificates.whne Σ Γ A × (∑ i, head A = tRel i).
Proof.
  induction A; cbn [bound_head]; try discriminate.
  - intro e. apply Nat.ltb_lt in e. split; [apply TypingCertificates.dn_whne_rel; now apply vars|].
    eexists. reflexivity.
  - intro e. destruct (IHA3 e) as [neutral [i h]].
    split.
    + apply TypingCertificates.dn_whne_app; [exact neutral| |].
      * unfold isFixApp. now rw h.
      * unfold quot_eliminator_headb, head in *. destruct (decompose_app A3) as [f args].
        cbn in h. now subst f.
    + exists i. unfold head, decompose_app. cbn. now rw fst_decompose_app_rec.
Qed.

Lemma bound_not_arity A : forall Γ n r P s b,
  assumptions Γ n -> returns_bound n A = true -> Σ ⨾ Γ ⊢ A : tSort r ->
  PCUICAst.arity_concl P = Some s -> Chain Σ Γ A (PCUICAst.arity_up P b) -> False.
Proof.
  induction A; intros Γ depth r P z b vars data sorted ar ch; try discriminate data;
    destruct P; cbn [PCUICAst.arity_concl] in ar; try discriminate ar; cbn [PCUICAst.arity_up] in ch.
  3: exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ norm inj sorted ch).
  3: { destruct (inversion_tProd sorted) as [_ cod].
    refine (IHA2 _ (S depth) _ _ _ _ _ data cod ar (chain_product_codomains wfΣ norm inj sorted ch)).
    intros [|i] hi; [reflexivity|]. apply vars. lia. }
  all: match type of sorted with | _ ⨾ _ ⊢ ?X : _ =>
    pose proof (neutral := (bound_head_neutral Γ depth vars X data).1) end.
  1,3: destruct (chain_target_sorted_any wfΣ ch _ sorted) as [sz hu];
    destruct (sort_agreement (chain_ctor_agree wfΣ norm inj sorted hu
      (TypingCertificates.dn_whnf_ne _ _ _ neutral) (TypingCertificates.dn_whnf_sort _ _ _)
      eq_refl eq_refl ch)) as [? impossible]; discriminate.
  all: pose proof (la := chain_lagree wfΣ norm inj sorted (TypingCertificates.dn_whnf_ne _ _ _ neutral)
    (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) ch); depelim la; cbn in *; discriminate.
Qed.

Lemma raise_nonarity_chain {Γ X A r s} :
  Σ ⨾ Γ ⊢ X : tSort r -> Σ ⨾ Γ ⊢ A : tSort s ->
  nonarity_domain A = true -> Raise Σ Γ X A -> Chain Σ Γ X A.
Proof.
  intros hx ha data lift.
  unfold nonarity_domain in data. destruct (returns_data A) eqn:ind.
  - exact (raise_data_chain wfΣ norm inj cmp hx ha ind lift).
  - destruct (raise_lift_form wfΣ norm inj cmp lift _ _ hx ha)
      as [ch|[P [a [b [sp [ar [_ [_ [_ [_ [_ last]]]]]]]]]]].
    + exact ch.
    + exact (False_rect _ (bound_not_arity _ _ 0 _ _ _ _ ltac:(intros i hi; lia)
        data ha ar (chain_sym last))).
Qed.
End Bound.
