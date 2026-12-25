(* Distributed under the terms of the MIT license. *)
(** Connect the usage judgment to upstream conversion and its beta and
    zeta theorems. The application and lambda annotations are independent. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUsage PCUICUsageTyping
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICDeepNormal PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse
  PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require PCUICNormalCertificate.
Import ComputationalSoundness.

Lemma sprop_of_relevance (s s' : sort) :
  relevance_of_sort s = relevance_of_sort s' ->
  Sort.is_sprop s = Sort.is_sprop s'.
Proof. destruct s, s'; try reflexivity; discriminate. Qed.

Section GradedReduction.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma graded_zeta Γ σ na s a A b B T :
  graded_typing Σ Γ σ (tLetIn na s a A b B) T ->
  graded_typing Σ Γ σ (b {0 := a}) T.
Proof.
  intros [ht ut]. split.
  - exact (conv_typing wfΣ _ _ _ _ (let_step_comparison_sound wfΣ ht)).2.
  - destruct σ; [reflexivity|].
    cbn [usage at_grade runtime_usage runtime_usage_in] in ut. apply Bool.andb_true_iff in ut.
    destruct ut as [ua ub].
    exact (runtime_usage_subst b [] (context_grades Γ) (runtime_grade na s) a ua ub).
Qed.

Context (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Lemma conv_product_mult {Γ na sA sB A B na' sA' sB' A' B' s} :
  Σ ⨾ Γ ⊢ tProd na sA sB A B ≡ tProd na' sA' sB' A' B' : tSort s ->
  na.(binder_mult) = na'.(binder_mult).
Proof.
  intro h. destruct (conv_typing wfΣ _ _ _ _ h) as [hl hr].
  destruct (type_ctor_inj_product_injective hInj Γ na na' sA sA' sB sB'
    A A' B B' s s s hl hr h) as [hn _].
  exact (eq_binder_mult hn).
Qed.

(** Agreement is derived from the two actual typings of the head. A
    mismatched pair of binder grades is impossible even after conversions. *)
Lemma beta_binders {Γ na sA sB A B na' sA' sB' A' B' b a T} :
  Σ ⨾ Γ ⊢ tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a : T ->
  na.(binder_mult) = na'.(binder_mult) /\
  runtime_grade na sA = runtime_grade na' sA' /\
  Sort.is_sprop sB = Sort.is_sprop sB'.
Proof.
  intro ht. destruct (inversion_App_parts ht) as [hA [hB [hf ha]]].
  destruct (annotated_lambda_parts hf) as [hA' [hB' hb]].
  pose proof (typing_unique wfΣ _ _ _ _ hf (annotated_lambda_principal_typing hf)) as ch.
  pose proof (chain_ctor_agree wfΣ hNorm hInj
    (type_Prod Σ Γ na A B sA sB hA hB)
    (type_Prod Σ Γ na' A' B' sA' sB' hA' hB')
    ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_prod)
    ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_prod)
    eq_refl eq_refl ch) as ag.
  destruct (deep_product_agreement ag) as [hn [hd [_ [hc _]]]].
  split; [exact (eq_binder_mult hn)|]. split.
  - unfold runtime_grade. now rewrite (sprop_of_relevance _ _ hd), (eq_binder_mult hn).
  - exact (sprop_of_relevance _ _ hc).
Qed.

(** An application into SProp was checked statically. Its contractum is
    therefore also stated in the effective result mode. *)
Lemma graded_beta Γ σ na sA sB A B na' sA' sB' A' B' b a T :
  graded_typing Σ Γ σ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) T ->
  graded_typing Σ Γ (result_mode σ sB) (b {0 := a}) T.
Proof.
  intros [ht ut]. split.
  - exact (conv_typing wfΣ _ _ _ _ (beta_step_comparison_injective wfΣ hNorm hInj ht)).2.
  - destruct (beta_binders ht) as [_ [hd hc]].
    unfold result_mode. destruct σ; [destruct (Sort.is_sprop sB); reflexivity|].
    cbn [usage at_grade runtime_usage runtime_usage_in] in ut. rewrite <- hd, <- hc in ut.
    destruct (Sort.is_sprop sB); [reflexivity|].
    apply Bool.andb_true_iff in ut. destruct ut as [ub ua].
    exact (runtime_usage_subst b [] (context_grades Γ) (runtime_grade na sA) a ua ub).
Qed.
End GradedReduction.
