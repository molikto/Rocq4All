(* Distributed under the terms of the MIT license. *)
(** Connect the usage judgment to upstream conversion and its beta,
    zeta, delta and projection theorems. The application and lambda annotations are independent. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUsage PCUICUsageTyping
  PCUICGlobalUsage PCUICGlobalTyping PCUICLiftSubst PCUICNormalForms
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICDeepNormal PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse
  PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require PCUICNormalCertificate.
Import ComputationalSoundness.

Lemma sprop_of_relevance (s s' : sort) :
  relevance_of_sort s = relevance_of_sort s' ->
  Sort.is_sprop s = Sort.is_sprop s'.
Proof. destruct s, s'; try reflexivity; discriminate. Qed.

Lemma check_spine_nth (δ : list mult) (checks : list bool) i b :
  check_spine δ checks = true ->
  available δ i = true ->
  nth_error checks i = Some b -> b = true.
Proof.
  induction δ as [|ρ δ ih] in i, checks |- *; destruct checks as [|c checks];
    try discriminate.
  { destruct i; discriminate. }
  intros ok av e. apply Bool.andb_true_iff in ok as [head tail].
  destruct i.
  - cbn in e. inversion e; subst. destruct ρ; [discriminate|exact head].
  - exact (ih checks i tail av e).
Qed.

Lemma projected_argument_usage Σ γ σ p u pars s args u' a :
  usage Σ γ σ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) = true ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some a ->
  usage Σ γ σ a = true.
Proof.
  destruct σ; [reflexivity|].
  cbn [usage at_grade runtime_usage runtime_usage_in runtime_projection].
  unfold runtime_projection.
  destruct (runtime_constructor Σ p.(proj_ind) 0) as [δ|]; [|discriminate].
  intros ok e. apply Bool.andb_true_iff in ok as [av spine].
  eapply (check_spine_nth _ _ _ _ spine av). now rewrite List.nth_error_map, e.
Qed.

Section GradedReduction.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** Template forgets sort lifts. They neither grant nor consume
    permission to use a variable in the lifted code. *)
Lemma graded_up {Γ σ A s s'} :
  graded_typing Σ Γ σ A (tSort s) ->
  wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
  graded_typing Σ Γ σ (tUp s s' A) (tSort s').
Proof. intros [ht use] ws le. exact (type_Up Σ Γ A s s' ht ws le, use). Qed.

Lemma graded_up_refl {Γ σ s s' A T} :
  normal_sort_eqb Σ s s' = true ->
  graded_typing Σ Γ σ (tUp s s' A) T -> graded_typing Σ Γ σ A T.
Proof.
  intros eq [ht use].
  exact ((conv_typing wfΣ _ _ _ _ (up_refl_step_comparison_sound wfΣ eq ht)).2, use).
Qed.

Lemma graded_up_up {Γ σ s s' s'' A T} :
  graded_typing Σ Γ σ (tUp s' s'' (tUp s s' A)) T ->
  graded_typing Σ Γ σ (tUp s s'' A) T.
Proof.
  intros [ht use].
  exact ((conv_typing wfΣ _ _ _ _ (up_up_step_comparison_sound wfΣ ht)).2, use).
Qed.

Lemma graded_up_prod {Γ σ s s' na sA sB A B T} :
  normal_sort_eqb Σ s (Sort.sort_of_product sA sB) = true ->
  graded_typing Σ Γ σ (tUp s s' (tProd na sA sB A B)) T ->
  graded_typing Σ Γ σ (tProd na sA s' A (tUp sB s' B)) T.
Proof.
  intros eq [ht use].
  exact ((conv_typing wfΣ _ _ _ _ (up_prod_step_comparison_sound wfΣ eq ht)).2, use).
Qed.

Lemma graded_zeta Γ σ na s a A b B T :
  graded_typing Σ Γ σ (tLetIn na s a A b B) T ->
  graded_typing Σ Γ σ (b {0 := a}) T.
Proof.
  intros [ht ut]. split.
  - exact (conv_typing wfΣ _ _ _ _ (let_step_comparison_sound wfΣ ht)).2.
  - destruct σ; [reflexivity|].
    cbn [usage at_grade runtime_usage runtime_usage_in] in ut. apply Bool.andb_true_iff in ut.
    destruct ut as [ua ub].
    exact (runtime_usage_subst Σ b [] (context_grades Γ) (runtime_grade na s) a ua ub).
Qed.

Lemma graded_delta {Γ σ kn cd b u T} :
  check_globals Σ = true ->
  declared_constant Σ kn cd -> cd.(cst_body) = Some b ->
  graded_typing Σ Γ σ (tConst kn u) T ->
  graded_typing Σ Γ σ b@[u] T.
Proof.
  intros ok hd eb [ht ut]. split.
  - exact (conv_typing wfΣ _ _ _ _ (constant_step_comparison_sound wfΣ hd eb ht)).2.
  - destruct σ; [reflexivity|].
    change (runtime_constant Σ kn = true) in ut.
    rewrite (declared_runtime_constant wfΣ hd) in ut.
    pose proof (check_globals_decl _ _ _ ok hd) as valid.
    cbn [check_declaration_usage] in valid. rewrite eb, ut in valid.
    apply Bool.andb_true_iff in valid as [cl ub].
    rewrite usage_instance.
    pose proof (usage_lift Σ MMany b [] [] (context_grades Γ) ub) as h.
    rewrite (lift_closed _ 0 _ cl) in h. now rewrite List.app_nil_r in h.
Qed.

Context (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Lemma graded_proj {Γ σ p u pars s args u' a T} :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some a ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  graded_typing Σ Γ σ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
  graded_typing Σ Γ σ a T.
Proof.
  intros e eu [ht ut]. split.
  - exact (projected_field_retyping wfΣ hNorm hInj Γ p u pars s args u' a e eu T ht).
  - exact (projected_argument_usage Σ _ _ _ _ _ _ _ _ _ ut e).
Qed.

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
    exact (runtime_usage_subst Σ b [] (context_grades Γ) (runtime_grade na sA) a ua ub).
Qed.
End GradedReduction.

(** A closed runtime constant always has an unfoldable body. Both the
    original type and the runtime mode survive universe instantiation. *)
Theorem graded_program_delta
    {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ kn u T} :
  graded_program Σ (tConst kn u) T ->
  ∑ cd b, declared_constant Σ kn cd × (cd.(cst_body) = Some b)
    × graded_program Σ b@[u] T.
Proof.
  intros [hw hc].
  destruct (inversion_Const_parts hc.1) as [cd [hd hu]].
  assert (use : runtime_definition cd = true).
  { exact (eq_trans (eq_sym (declared_runtime_constant (Σ := (Σ, Monomorphic_ctx)) hw.1 hd)) hc.2). }
  destruct cd.(cst_body) as [b|] eqn:eb.
  - exists cd, b. split; [exact hd|]. split; [exact eb|]. split; [exact hw|].
    exact (graded_delta (Σ := (Σ, Monomorphic_ctx)) hw.1 hw.2 hd eb hc).
  - unfold runtime_definition in use. rewrite eb in use.
    destruct cd.(cst_mult), cd.(cst_relevance); discriminate.
Qed.
