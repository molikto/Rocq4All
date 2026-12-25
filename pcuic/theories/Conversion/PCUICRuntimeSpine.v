(* Distributed under the terms of the MIT license. *)
(** Recover the actual decreasing argument's usage grade from the
    declared telescope, even through conversions of partial applications. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICSubstitution PCUICAnnotatedSpine PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICNormalInjectivity PCUICChainCollapse PCUICFixArgumentRelevance
  PCUICUsage PCUICUsageReduction PCUICUsageFix PCUICGradedReduction PCUICRuntimeFix.
From MetaRocq.PCUIC Require PCUICNormalCertificate.

Section Spines.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ).

(** A spine producing computational data cannot pass through a proof
    at an intermediate application. *)
Lemma typed_spine_visible args : forall Γ f T s,
  Σ ⨾ Γ ⊢ mkApps f args : T -> Σ ⨾ Γ ⊢ T : tSort s ->
  Sort.is_sprop s = false -> visible args = true.
Proof.
  induction args as [|a args ih] using rev_ind; intros Γ f T s ht st ns; [reflexivity|].
  rewrite mkApps_app in ht. cbn [mkApps mkApp] in ht.
  destruct (annotated_app_inversion ht) as [dom [cod [hf ha]]].
  pose proof (type_App Σ Γ _ _ _ _ _ _ _ dom cod hf ha) as app.
  pose proof (substitution0 (wfΣ := wfΣ) cod ha) as sb.
  pose proof (chain_sort_relevance wfΣ hNorm hInj
    (typing_unique wfΣ Γ _ _ _ app ht) sb st) as rel.
  pose proof (sprop_of_relevance _ _ rel) as eq.
  assert (prod_ns : Sort.is_sprop (Sort.sort_of_product a.(aa_sdom) a.(aa_scod)) = false).
  { rewrite ns in eq. destruct (aa_sdom a), (aa_scod a); try discriminate; reflexivity. }
  specialize (ih _ _ _ _ hf (type_Prod Σ Γ _ _ _ _ _ dom cod) prod_ns).
  unfold visible in *. rewrite List.forallb_app, ih. cbn. now rewrite eq, ns.
Qed.

Lemma spine_retained args : forall Γ f U Q s k a T,
  Σ ⨾ Γ ⊢ mkApps f args : T -> Σ ⨾ Γ ⊢ f : U ->
  Σ ⨾ Γ ⊢ Q : tSort s -> Chain Σ Γ U Q ->
  retained_slot k Q = true -> nth_error args k = Some a -> retained_argument a = true.
Proof.
  induction args as [|b args ih]; intros Γ f U Q s k a T ht head sorted ch slot nth;
    [destruct k; discriminate|].
  destruct Q; try solve [destruct k; discriminate slot]. cbn [mkApps] in ht.
  destruct (annotated_mkApps_head ht) as [V node].
  destruct (annotated_app_inversion node) as [dom [cod [hf ha]]].
  pose proof (type_Prod Σ Γ _ _ _ _ _ dom cod) as prod.
  pose proof (chain_trans (typing_unique wfΣ Γ f _ _ hf head) ch) as link.
  destruct (chain_product_collapse wfΣ hNorm hInj prod link) as [domain body].
  destruct (annotated_prod_inversion sorted) as [domain' cod'].
  destruct k as [|k].
  - cbn in nth. injection nth as <-.
    pose proof (chain_product_mult wfΣ hNorm hInj prod link) as mult.
    destruct dom as [_ [sa [hd [[ed _]]]]]. cbn in ed. subst sa.
    destruct domain' as [_ [sa [hd' [[ed _]]]]]. cbn in ed. subst sa.
    pose proof (chain_sort_relevance wfΣ hNorm hInj domain hd hd') as rel.
    unfold retained_argument, runtime_grade. rewrite mult, (sprop_of_relevance _ _ rel).
    exact slot.
  - pose proof (substitution0 (wfΣ := wfΣ) cod' (chain_retype wfΣ domain ha)) as sorted'.
    eapply (ih Γ _ _ _ _ k a T ht); [|exact sorted'|exact (body _ ha)| |exact nth].
    + eapply type_App; eassumption.
    + now apply retained_slot_subst.
Qed.

Theorem fix_actual_retained {Γ m i args T d a} :
  Σ ⨾ Γ ⊢ mkApps (tFix m i) args : T ->
  runtime_usage Σ (tFix m i) (context_grades Γ) = true ->
  nth_error m i = Some d -> nth_error args d.(rarg) = Some a ->
  retained_argument a = true.
Proof.
  intros ht use hd nth.
  destruct (annotated_mkApps_head ht) as [U head].
  destruct (annotated_fix_inversion head) as [d' [s [hd' [typed [sorted _]]]]].
  rewrite hd in hd'. injection hd' as <-.
  exact (spine_retained args Γ _ _ _ s _ a T ht typed sorted (chain_nil _ _ _)
    (fix_decreasing_retained _ _ _ _ _ hd use) nth).
Qed.
End Spines.
