(* Distributed under the terms of the MIT license. *)
(** Classify every typed PCUIC result using upstream normalization. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICConversionChain PCUICConversionBoundary PCUICNormalInjectivity
  PCUICChainCollapse PCUICNormalSound PCUICUsageReduction PCUICGradedEval PCUICRuntimeObservation.

Section Results.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Lemma sort_agreement {Γ A s} :
  deep_type_ctor_agree Σ Γ A (tSort s) -> ∑ r, A = tSort r.
Proof.
  intro agree. depelim agree.
  - eexists. reflexivity.
  - exfalso. eapply certified_whne_not_sort; eassumption.
  - match goal with pair : lift_pair _ _ _ _ |- _ => inversion pair end.
Qed.

Lemma core_chain {Γ A s} :
  Σ ⨾ Γ ⊢ A : tSort s -> Chain Σ Γ A (lift_core A) ×
    (∑ r, Σ ⨾ Γ ⊢ lift_core A : tSort r).
Proof.
  intro ha. destruct A; try exact (chain_nil _ _ _, (s; ha)).
  destruct (inversion_tUp ha) as [body [wf le]].
  exact (chain_lower body wf le (chain_nil _ _ _), (_; body)).
Qed.

(** A type variable is included here. Neutral heads need no global
    definition or closed instantiation to be observable. *)
Lemma observable_normal {Γ A s} :
  Σ ⨾ Γ ⊢ A : tSort s -> Sort.is_sprop s = false ->
  Cert.whnf Σ Γ A -> lift_core A = A ->
  (forall r, A <> tSort r) -> observable (Σ := Σ) Γ A.
Proof.
  intros ha ns nf core other. exists s. split; [exact ha|]. split; [exact ns|].
  intros t r ht hs.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hs) as [q sq].
  pose proof (typing_unique wfΣ _ _ _ _ ht hs) as ch.
  destruct (sort_agreement (chain_ctor_agree wfΣ hNorm hInj ha sq nf
    (Cert.dn_whnf_sort Σ Γ _) core eq_refl ch)) as [k eq].
  exact (other k eq).
Qed.

Definition static_result Γ T :=
  ((∑ s, (Σ ⨾ Γ ⊢ T : tSort s) × (Sort.is_sprop s = true)) +
    (∑ r, Chain Σ Γ T (tSort r)))%type.

Theorem classify_type {Γ T s} :
  Σ ⨾ Γ ⊢ T : tSort s ->
  static_result Γ T + observable (Σ := Σ) Γ T.
Proof.
  intro ht. destruct (Sort.is_sprop s) eqn:ns.
  { left. left. now exists s. }
  destruct (whnf_at_sort wfΣ hNorm ht) as [W [[nf conv] _]].
  pose proof (conv_typing wfΣ Γ _ _ _ conv).2 as hw.
  destruct (core_chain hw) as [lower [r sorted]].
  pose proof (chain_cons (s; conv) lower) as ch.
  destruct (whnf_lift_core nf) as [normal bare].
  assert (core : lift_core (lift_core W) = lift_core W).
  { destruct (lift_core W); try reflexivity; discriminate. }
  assert (cases : (∑ k, lift_core W = tSort k) + (forall k, lift_core W <> tSort k)).
  { destruct (lift_core W); try solve [right; intro; discriminate].
    left. eexists. reflexivity. }
  destruct cases as [[k eq]|other].
  - left. right. exists k. now rewrite <- eq.
  - right. refine (observable_chain wfΣ hNorm hInj _ (chain_sym ch) ht).
    refine (observable_normal sorted _ normal core other).
    pose proof (chain_sort_relevance wfΣ hNorm hInj ch ht sorted) as rel.
    now rewrite <- (sprop_of_relevance _ _ rel).
Qed.

Corollary classify_result {Γ t T} :
  Σ ⨾ Γ ⊢ t : T -> static_result Γ T + observable (Σ := Σ) Γ T.
Proof.
  intro ht. destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s st].
  exact (classify_type st).
Qed.

Lemma static_not_observable {Γ t T} :
  Σ ⨾ Γ ⊢ t : T -> static_result Γ T -> observable (Σ := Σ) Γ T -> False.
Proof.
  intros ht [[r [sr proof]]|[r ch]] [s [ss [ns no]]].
  - pose proof (chain_sort_relevance wfΣ hNorm hInj (chain_nil Σ Γ T) sr ss) as rel.
    rewrite (sprop_of_relevance _ _ rel), ns in proof. discriminate.
  - exact (no t r ht (chain_retype wfΣ ch ht)).
Qed.
End Results.
