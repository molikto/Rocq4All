(* Distributed under the terms of the MIT license. *)
(** Weak-head observations of typed functions and inductive data.
    This interface puts no syntactic restriction on the program or its
    global definitions. The assigned type may itself compute. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
  PCUICCumulativitySpec PCUICGlobalEnv PCUICSubstitution PCUICAnnotatedSpine
  PCUICAnnotatedProjection PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary
  PCUICConversionChain PCUICConversionBoundary PCUICDeepNormal PCUICNormalInjectivity
  PCUICDeepNormalDeterminism PCUICChainCollapse PCUICFixArgumentRelevance
  PCUICComputationalNormalSound PCUICUsage PCUICUsageTyping PCUICGlobalUsage
  PCUICGlobalTyping PCUICUsageReduction PCUICUsageIota PCUICGradedReduction
  PCUICGradedEval PCUICRuntimeFix PCUICRuntimeSpine.
Import ComputationalSoundness.

Definition observable_head t :=
  match t with tInd _ _ _ | tProd _ _ _ _ _ => true | _ => false end.

Lemma retained_relevant a :
  retained_argument a = true -> Sort.is_sprop a.(aa_sdom) = false.
Proof.
  unfold retained_argument, runtime_grade. destruct (Sort.is_sprop (aa_sdom a)); trivial; discriminate.
Qed.

Lemma no_static_field Δ i : available (argument_grades MZero Δ) i = false.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in i |- *; [destruct i; reflexivity|apply ih|].
  destruct i; [reflexivity|apply ih].
Qed.

Section Observations.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** Type codes may contain erased variables. The runtime results here
    are neither type codes nor SProp proofs. This condition is stable
    under conversion and the explicit universe lifts of PCUIC. *)
Definition observable Γ T :=
  ∑ s, (Σ ⨾ Γ ⊢ T : tSort s) × (Sort.is_sprop s = false) × (forall t r,
    Σ ⨾ Γ ⊢ t : T -> Σ ⨾ Γ ⊢ t : tSort r -> False).

Lemma observable_no_sort {Γ T t s} :
  observable Γ T -> Σ ⨾ Γ ⊢ t : T -> Σ ⨾ Γ ⊢ t : tSort s -> False.
Proof. intros [_ [_ [_ no]]]. exact (no t s). Qed.

Lemma observable_from_head {Γ T r} :
  Σ ⨾ Γ ⊢ T : tSort r -> Sort.is_sprop r = false ->
  observable_head T = true -> observable Γ T.
Proof.
  intros st ns shape. exists r. split; [exact st|]. split; [exact ns|].
  intros t s ht hs.
  pose proof (typing_unique wfΣ _ _ _ _ ht hs) as ch.
  destruct T; try discriminate shape.
  - exact (chain_prod_sort_absurd wfΣ hNorm hInj st ch).
  - destruct (annotated_typing_boundary (wfΣ := wfΣ) hs) as [q sq].
    pose proof (chain_ctor_agree wfΣ hNorm hInj st sq
      (Cert.dn_whnf_ind Σ Γ _ _ _) (Cert.dn_whnf_sort Σ Γ _) eq_refl eq_refl ch) as agree.
    destruct (deep_ind_agreement_left agree) as [eq|irr].
    + destruct eq as (v & fields & md & id & e & _). discriminate.
    + destruct irr as (v & fields & md & id & var & _ & _ & _ & _ & _ & _ & [e|[x [y e]]]);
        discriminate.
Qed.

Lemma observable_chain {Γ T U r} :
  observable Γ T -> Chain Σ Γ T U -> Σ ⨾ Γ ⊢ U : tSort r -> observable Γ U.
Proof.
  intros [s [st [ns no]]] ch su. exists r. split; [exact su|]. split.
  - pose proof (chain_sort_relevance wfΣ hNorm hInj ch st su) as rel.
    now rewrite <- (sprop_of_relevance _ _ rel).
  - intros t q ht. exact (no t q (chain_retype wfΣ (chain_sym ch) ht)).
Qed.


Lemma observe_spine {Γ f args T} :
  observable Γ T -> Σ ⨾ Γ ⊢ mkApps f args : T -> visible args = true.
Proof.
  intros [s [st [ns _]]] ht. exact (typed_spine_visible wfΣ hNorm hInj _ _ _ _ _ ht st ns).
Qed.

Lemma observe_app {Γ na sa sb A B f a T} :
  observable Γ T -> Σ ⨾ Γ ⊢ tApp na sa sb A B f a : T ->
  (Sort.is_sprop sb = false) × observable Γ (tProd na sa sb A B).
Proof.
  intros obs ht.
  pose proof (observe_spine (args := [mk_app_annot na sa sb A B a]) (f := f) obs ht) as vis.
  apply Bool.andb_true_iff in vis as [ns _]. apply Bool.negb_true_iff in ns.
  destruct (annotated_app_inversion ht) as [dom [cod _]].
  split; [exact ns|]. apply (observable_from_head (type_Prod Σ Γ na A B sa sb dom cod));
    [|reflexivity].
  cbn in ns. destruct sa, sb; try discriminate; reflexivity.
Qed.

Lemma observe_ind {Γ i u args c md id} :
  declared_inductive Σ i md id -> constructor_mode id = MMany ->
  Σ ⨾ Γ ⊢ c : tInd i u args -> observable Γ (tInd i u args).
Proof.
  intros hd mode hc. destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [s st].
  apply (observable_from_head (annotated_ind_node_sort wfΣ hd st)); [|reflexivity]. unfold constructor_mode in mode.
  destruct (ind_sort id); try discriminate; reflexivity.
Qed.

Lemma observe_case {Γ ci p c brs T} :
  observable Γ T -> graded_typing Σ Γ MMany (tCase ci p c brs) T ->
  let I := tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) in
  (Sort.is_sprop p.(psort) = false) × observable Γ I × graded_typing Σ Γ MMany c I.
Proof.
  intros [s [st [ns _]]] [ht use] I.
  destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (case_type_sorting (wfΣ := wfΣ) hd hp hs hc) as sort.
  pose proof (type_Case Σ Γ ci p c brs _ ps md id hd hp hc
    (case_side_conditions_c_of hs) (case_branch_typing_c_of hb) sort) as principal.
  pose proof (chain_sort_relevance wfΣ hNorm hInj
    (typing_unique wfΣ _ _ _ _ principal ht) sort st) as rel.
  assert (eq : Sort.is_sprop p.(psort) = false).
  { assert (e : p.(psort) = ps) by (destruct hs; assumption).
    now rewrite e, (sprop_of_relevance _ _ rel), ns. }
  split; [exact eq|].
  cbn [usage at_grade runtime_usage runtime_usage_in] in use.
  rewrite eq, (declared_case_parameters wfΣ hd) in use.
  destruct (ind_relevance id); [|discriminate].
  destruct (constructor_mode id) eqn:mode; [discriminate|].
  rewrite !Bool.andb_true_iff in use. destruct use as [[_ uc] _].
  exact (observe_ind hd mode hc, (hc, uc)).
Qed.

Lemma observe_projection {Γ p u pars s c T} :
  graded_typing Σ Γ MMany (tProj p u pars s c) T ->
  observable Γ (tInd p.(proj_ind) u pars) ×
  graded_typing Σ Γ MMany c (tInd p.(proj_ind) u pars).
Proof.
  intros [ht use].
  destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [_ [hc _]]]]]]].
  apply Bool.andb_true_iff in use as [slot uc].
  unfold runtime_projection in slot.
  rewrite (declared_runtime_constructor wfΣ (declared_projection_constructor' hd)) in slot.
  unfold constructor_grades in slot. destruct (constructor_mode id) eqn:mode.
  - rewrite no_static_field in slot. discriminate.
  - exact (observe_ind (proj1 (proj1 hd)) mode hc, (hc, uc)).
Qed.

Lemma observe_guard {Γ m i args T n f a} :
  observable Γ T -> graded_typing Σ Γ MMany (mkApps (tFix m i) args) T ->
  unfold_fix m i = Some (n,f) -> nth_error args n = Some a ->
  (retained_argument a = true) ×
  (∑ ind u pars, observable Γ (tInd ind u pars) ×
     graded_typing Σ Γ MMany a.(aa_arg) (tInd ind u pars)).
Proof.
  intros obs [ht use]. unfold unfold_fix.
  destruct (nth_error m i) as [d|] eqn:hd; [|discriminate].
  intro eq. injection eq as <- <-. intro nth.
  destruct (visible_usage Σ _ args _ (observe_spine obs ht) use) as [head arguments].
  pose proof (fix_actual_retained wfΣ hNorm hInj ht head hd nth) as ret.
  split; [exact ret|].
  destruct (fix_argument_inductive wfΣ hInj hNorm ht hd nth) as [ind [u [pars ha]]].
  exists ind, u, pars. split.
  - destruct (annotated_typing_boundary (wfΣ := wfΣ) ha) as [s st].
    destruct (annotated_mkApps_argument ht nth) as [ha' st'].
    pose proof (chain_sort_relevance wfΣ hNorm hInj
      (typing_unique wfΣ _ _ _ _ ha ha') st st') as rel.
    apply (observable_from_head st); [|reflexivity].
    rewrite (sprop_of_relevance _ _ rel). exact (retained_relevant _ ret).
  - exact (ha, arguments a (List.nth_error_In _ _ nth) ret).
Qed.

Lemma observable_no_lift {Γ s s' A T} :
  observable Γ T -> Σ ⨾ Γ ⊢ tUp s s' A : T -> False.
Proof.
  intros obs ht. destruct (inversion_tUp ht) as [h [ws le]].
  exact (observable_no_sort obs ht (type_Up _ _ _ _ _ h ws le)).
Qed.

Lemma no_body_spine {Γ c u decl args T} :
  observable Γ T -> graded_typing Σ Γ MMany (mkApps (tConst c u) args) T ->
  declared_constant Σ c decl -> decl.(cst_body) = None -> False.
Proof.
  intros obs [ht use] hd eb.
  destruct (visible_usage Σ _ args _ (observe_spine obs ht) use) as [head _].
  change (runtime_constant Σ c = true) in head.
  rewrite (declared_runtime_constant wfΣ hd) in head. unfold runtime_definition in head.
  rewrite eb in head. destruct (cst_mult decl), (cst_relevance decl); discriminate.
Qed.

Lemma no_irrelevant_case {Γ ci p c brs T md id} :
  observable Γ T -> graded_typing Σ Γ MMany (tCase ci p c brs) T ->
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Irrelevant -> False.
Proof.
  intros obs typed hd rel. pose proof (observe_case obs typed).1 as ns.
  pose proof typed.2 as use. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
  rewrite ns, (declared_case_parameters wfΣ hd), rel in use. discriminate.
Qed.
End Observations.
