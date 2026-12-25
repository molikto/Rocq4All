(* Distributed under the terms of the MIT license. *)
(** Classification of normal outputs of closed runtime computations. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
  PCUICCumulativitySpec PCUICGlobalEnv PCUICSubstitution PCUICAnnotatedSpine
  PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICConversionChain
  PCUICNormalSyntax PCUICDeepNormal PCUICNormalInjectivity PCUICDeepNormalDeterminism
  PCUICChainCollapse PCUICFixArgumentRelevance PCUICComputationalNormalSound
  PCUICUsage PCUICUsageTyping PCUICGlobalUsage PCUICGlobalTyping PCUICUsageFix
  PCUICGradedReduction PCUICGradedProgress PCUICGradedEval PCUICRuntimeFix
  PCUICRuntimeSpine PCUICRuntimeObservation PCUICRuntimeCertificate.
Import ComputationalSoundness.

Definition pending_fix t :=
  ∑ m i args n fn, (t = mkApps (tFix m i) args) ×
    (unfold_fix m i = Some (n,fn)) × (#|args| <= n).

Inductive runtime_value : term -> Type :=
| value_lambda na sa sb A B b : runtime_value (tLambda na sa sb A B b)
| value_constructor ind k u fields : runtime_value (tConstruct ind k u fields)
| value_fix t : pending_fix t -> runtime_value t
| value_cofix m i args : runtime_value (mkApps (tCoFix m i) args).

Lemma value_normal {cf : checker_flags} {gc : GuardChecker} {Σ Γ t} :
  runtime_value t -> whnf Σ Γ t.
Proof.
  intros [| |x [m [i [args [n [fn [-> [unfolded short]]]]]]]|].
  - apply dn_whnf_lambda.
  - apply dn_whnf_construct.
  - apply dn_whnf_ne. eapply dn_whne_fix_short; [exact unfolded|].
    apply List.nth_error_None. now rewrite List.length_map.
  - apply dn_whnf_cofix_app.
Qed.

Section Values.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** A short application still has a product to consume before its guard.
    Following the codomains through conversion rules out an inductive
    result at this point. *)
Lemma short_not_data args : forall f U Q s k ind u pars,
  Σ ⨾ [] ⊢ mkApps f args : tInd ind u pars ->
  Σ ⨾ [] ⊢ f : U -> Σ ⨾ [] ⊢ Q : tSort s -> Chain Σ [] U Q ->
  retained_slot k Q = true -> #|args| <= k -> False.
Proof.
  induction args as [|a args ih]; intros f U Q s k ind u pars ht head sorted ch slot len;
    destruct Q; try solve [destruct k; discriminate slot].
  - exact (chain_prod_ind_absurd wfΣ hNorm hInj sorted
      (chain_trans (chain_sym ch) (typing_unique wfΣ _ _ _ _ head ht))).
  - destruct k; [cbn in len; lia|]. cbn [mkApps] in ht.
    destruct (annotated_mkApps_head ht) as [V node].
    destruct (annotated_app_inversion node) as [dom [cod [hf ha]]].
    pose proof (type_Prod Σ [] _ _ _ _ _ dom cod) as prod.
    pose proof (chain_trans (typing_unique wfΣ [] f _ _ hf head) ch) as link.
    destruct (chain_product_collapse wfΣ hNorm hInj prod link) as [domain body].
    destruct (annotated_prod_inversion sorted) as [_ cod'].
    pose proof (substitution0 (wfΣ := wfΣ) cod' (chain_retype wfΣ domain ha)) as sorted'.
    eapply (ih _ _ _ _ k _ _ _ ht); [|exact sorted'|exact (body _ ha)| |].
    + eapply type_App; eassumption.
    + now apply retained_slot_subst.
    + cbn in len. lia.
Qed.

Lemma pending_not_data {t ind u pars} :
  observable (Σ := Σ) [] (tInd ind u pars) ->
  graded_typing Σ [] MMany t (tInd ind u pars) -> pending_fix t -> False.
Proof.
  intros obs typed [m [i [args [n [fn [-> [eq len]]]]]]].
  destruct typed as [ht use].
  destruct (visible_usage Σ _ args _ (observe_spine wfΣ hNorm hInj obs ht) use) as [ok _].
  destruct (annotated_mkApps_head ht) as [V head].
  destruct (annotated_fix_inversion head) as [d [s [hd [typed [sorted _]]]]].
  unfold unfold_fix in eq. rewrite hd in eq. injection eq as <- <-.
  exact (short_not_data args _ _ _ _ _ _ _ _ ht typed sorted (chain_nil _ _ _)
    (fix_decreasing_retained _ _ _ _ _ hd ok) len).
Qed.

Lemma relevant_unique {a T U} :
  observable (Σ := Σ) [] T -> Σ ⨾ [] ⊢ a : T -> Σ ⨾ [] ⊢ a : U ->
  is_irrelevant typing Σ [] U -> False.
Proof.
  intros [s [st [ns _]]] ht hu [r [sr [ir]]].
  pose proof (chain_sort_relevance wfΣ hNorm hInj (typing_unique wfΣ _ _ _ _ ht hu) st sr) as rel.
  rewrite <- rel in ir. destruct s; discriminate.
Qed.

Definition classify j : Type :=
  match j with
  | nj_whne Γ t => Γ = [] -> forall T, observable (Σ := Σ) [] T ->
      graded_typing Σ [] MMany t T -> pending_fix t
  | nj_whnf Γ t => Γ = [] -> forall T, observable (Σ := Σ) [] T ->
      graded_typing Σ [] MMany t T -> runtime_value t
  | _ => unit
  end.

Lemma classify_certificate j (h : Cert.certified_derivation Σ j) : classify j.
Proof.
  induction h; cbn [classify] in *; try exact tt; intros -> Ty obs typed.
  - destruct i; discriminate.
  - exfalso. exact (no_body_spine wfΣ hNorm hInj (args := []) obs typed d e).
  - destruct (observe_app wfΣ hNorm hInj obs typed.1) as [ns ofn].
    pose proof typed.2 as use. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rewrite ns in use. apply Bool.andb_true_iff in use as [uf _].
    destruct (IHh eq_refl _ ofn (annotated_app_head typed.1, uf))
      as [m [i [args [n [fn [eq _]]]]]].
    unfold isFixApp in e. rewrite eq, head_mkApps in e. discriminate.
  - destruct (observe_case wfΣ hNorm hInj obs typed) as [_ [oc tc]].
    exfalso. exact (pending_not_data oc tc (IHh eq_refl _ oc tc)).
  - exfalso. exact (no_irrelevant_case wfΣ hNorm hInj obs typed
      (Cert.ic_declared d) (Cert.ic_relevance d)).
  - exfalso. exact (no_irrelevant_case wfΣ hNorm hInj obs typed d e).
  - destruct (observe_projection wfΣ typed) as [oc tc].
    exfalso. exact (pending_not_data oc tc (IHh eq_refl _ oc tc)).
  - destruct (annotated_fix_inversion typed.1) as [d [s [hd _]]].
    unfold unfold_fix in e. rewrite hd in e. discriminate.
  - exists mfix, idx, args, narg, fn. split; [reflexivity|]. split; [exact e|].
    apply List.nth_error_None in e0. now rewrite List.length_map in e0.
  - rewrite List.nth_error_map in e0. destruct (nth_error args narg) as [b|] eqn:nth;
      [|discriminate]. injection e0 as <-.
    destruct (observe_guard wfΣ hNorm hInj obs typed e nth) as [_ [ind [u [pars [oa ta]]]]].
    exfalso. exact (pending_not_data oa ta (IHh eq_refl _ oa ta)).
  - destruct (observe_guard wfΣ hNorm hInj obs typed e e0) as [_ [ind [u [pars [oa ta]]]]].
    exfalso. eapply (relevant_unique oa ta.1); eassumption.
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - apply value_fix. exact (IHh eq_refl _ obs typed).
  - exfalso. destruct (typing_principal typed.1) as [A [head [ha _]]].
    inversion head; subst. exact (observable_no_sort wfΣ hNorm hInj obs typed.1 ha).
  - exfalso. destruct (typing_principal typed.1) as [X [head [ha _]]].
    inversion head; subst. exact (observable_no_sort wfΣ hNorm hInj obs typed.1 ha).
  - constructor.
  - exfalso. destruct (typing_principal typed.1) as [A [head [ha _]]].
    inversion head; subst. exact (observable_no_sort wfΣ hNorm hInj obs typed.1 ha).
  - constructor.
  - exact (value_cofix mfix idx []).
  - discriminate (typed.2).
  - apply value_cofix.
  - exfalso. exact (observable_no_lift wfΣ hNorm hInj obs typed.1).
  - exfalso. exact (observable_no_lift wfΣ hNorm hInj obs typed.1).
  - exfalso. exact (observable_no_lift wfΣ hNorm hInj obs typed.1).
  - discriminate (typed.2).
Qed.

(** The arity argument of [cofix_case_scrutinee_absurd] depends only on
    the scrutinee's assigned type and the finiteness of the block. *)
Lemma cofix_not_finite {m i args ind u pars md id} :
  declared_inductive Σ ind md id -> isCoFinite md.(ind_finite) = false ->
  Σ ⨾ [] ⊢ mkApps (tCoFix m i) args : tInd ind u pars -> False.
Proof.
  intros hd finite ht.
  destruct (annotated_mkApps_head ht) as [U head].
  destruct (inversion_CoFix_decl head) as [decl [nth wf]].
  destruct (typing_principal head) as [A [principal [ha _]]].
  pose proof (head_type_unique wfΣ principal (head_CoFix Σ [] m i decl nth)) as eq. subst A.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ha) as [s st].
  destruct (wf_cofixpoint_arity wf nth) as [kn [n [block [arity [lookup co]]]]].
  destruct (mkApps_arity_concl wfΣ hNorm hInj args [] _ _ _ n s ht ha st arity)
    as [r [B [q [concl [sorted chain]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [si hi].
  pose proof (arity_concl_ind_head wfΣ hNorm hInj r [] B ind u pars q si
    concl sorted hi chain) as mind.
  pose proof (declared_minductive_to_gen (wfΣ := wfΣ) (proj1 hd)) as found.
  unfold declared_minductive_gen in found. rewrite mind, lookup in found.
  injection found as eq. subst block. rewrite co in finite. discriminate.
Qed.

Theorem finite_value_constructor {t ind u pars md id} :
  declared_inductive Σ ind md id -> isCoFinite md.(ind_finite) = false ->
  observable (Σ := Σ) [] (tInd ind u pars) ->
  graded_typing Σ [] MMany t (tInd ind u pars) -> runtime_value t ->
  ∑ k v fields, t = tConstruct ind k v fields.
Proof.
  intros hd finite obs typed value. destruct value.
  - eapply (canonical_constructor wfΣ hNorm hInj); [reflexivity|exact typed.1].
  - eapply (canonical_constructor wfΣ hNorm hInj); [reflexivity|exact typed.1].
  - exfalso. now apply (pending_not_data obs typed).
  - exfalso. exact (cofix_not_finite hd finite typed.1).
Qed.
End Values.
