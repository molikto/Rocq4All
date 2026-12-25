(* Distributed under the terms of the MIT license. *)
(** Progress for closed graded terms at a computational head. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICCtxInst PCUICContextSubst PCUICUnivSubst
  PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary
  PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICConversionChain
  PCUICDeepNormal PCUICNormalSound PCUICNormalInjectivity PCUICChainCollapse
  PCUICComputationalNormalSound PCUICNormalComparisonSteps PCUICNormalFormEquality PCUICUsage PCUICGlobalUsage
  PCUICUsageTyping PCUICGlobalTyping PCUICUsageIota PCUICGradedReduction.
From MetaRocq.PCUIC Require PCUICNormalCertificate.
Import ComputationalSoundness.

(** Only inspect the path to the next redex. Bodies of functions, branches
    and arguments of applications are unrestricted by this test. *)
Fixpoint computational_head (t : term) : bool :=
  match t with
  | tSort _ | tInd _ _ _ | tProd _ _ _ _ _ | tLambda _ _ _ _ _ _
  | tConstruct _ _ _ _ | tConst _ _ | tLetIn _ _ _ _ _ _ => true
  | tApp _ _ s _ _ f _ => negb (Sort.is_sprop s) && computational_head f
  | tCase _ p c _ => negb (Sort.is_sprop p.(psort)) && computational_head c
  | tProj _ _ _ _ c => computational_head c
  | _ => false
  end.

Definition head_value (t : term) : bool :=
  match t with
  | tSort _ | tInd _ _ _ | tProd _ _ _ _ _ | tLambda _ _ _ _ _ _
  | tConstruct _ _ _ _ => true
  | _ => false
  end.

Section Progress.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ).

Lemma head_value_whnf {Γ t} : head_value t = true -> whnf Σ Γ t.
Proof.
  destruct t; try discriminate; intro;
    solve [ apply dn_whnf_sort | apply dn_whnf_prod | apply dn_whnf_lambda
          | apply dn_whnf_ind | apply dn_whnf_construct ].
Qed.

(** Invert the assigned type even after an arbitrary conversion chain. *)
Lemma value_principal {Γ t T} :
  head_value t = true -> Σ ⨾ Γ ⊢ t : T ->
  PCUICNormalCertificate.TypingCertificates.whnf Σ Γ T -> lift_core T = T ->
  ∑ A, head_type Σ Γ t A × deep_type_ctor_agree Σ Γ T A.
Proof.
  intros hv ht wh core.
  destruct (typing_principal ht) as [A [head [ha ch]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s st].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ha) as [r sa].
  exists A. split; [exact head|].
  refine (chain_ctor_agree wfΣ hNorm hInj st sa wh _ core _ (chain_sym ch)).
  - destruct head; try discriminate hv;
      solve [ apply PCUICNormalCertificate.TypingCertificates.dn_whnf_sort
            | apply PCUICNormalCertificate.TypingCertificates.dn_whnf_prod
            | apply PCUICNormalCertificate.TypingCertificates.dn_whnf_ind ].
  - destruct head; try discriminate hv; reflexivity.
Qed.

Lemma canonical_function {Γ t na sa sb A B} :
  head_value t = true -> Σ ⨾ Γ ⊢ t : tProd na sa sb A B ->
  ∑ na' sa' sb' A' B' b, t = tLambda na' sa' sb' A' B' b.
Proof.
  intros hv ht.
  destruct (value_principal hv ht ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_prod)
    eq_refl) as [T [head agree]].
  destruct (deep_product_agreement_left agree) as (na' & sa' & sb' & A' & B' & e & _).
  destruct head; try discriminate hv; try discriminate e.
  do 6 eexists. reflexivity.
Qed.

Lemma canonical_constructor {Γ t ind u args} :
  head_value t = true -> Σ ⨾ Γ ⊢ t : tInd ind u args ->
  ∑ k v fields, t = tConstruct ind k v fields.
Proof.
  intros hv ht.
  destruct (value_principal hv ht ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_ind)
    eq_refl) as [T [head agree]].
  assert (shape : ∑ v fields, T = tInd ind v fields).
  { destruct (deep_ind_agreement_left agree) as [eq|irr].
    - destruct eq as (v & fields & md & id & e & _). now exists v, fields.
    - destruct irr as (v & fields & md & id & var & _ & _ & _ & _ & _ & _ & [e|[s [s' e]]]).
      + now exists v, fields.
      + destruct head; try discriminate hv; discriminate e. }
  destruct shape as [v [fields e]].
  destruct head; try discriminate hv; try discriminate e.
  unfold cstr_node_type in e. inversion e; subst. do 3 eexists. reflexivity.
Qed.

Lemma same_inductive {ind md id md' id'} :
  declared_inductive Σ ind md id -> declared_inductive Σ ind md' id' ->
  md' = md /\ id' = id.
Proof.
  intros h h'. exact (declared_inductive_inj
    (declared_inductive_to_gen (wfΣ := wfΣ) h)
    (declared_inductive_to_gen (wfΣ := wfΣ) h')).
Qed.

(** The principal type and the assigned type determine the comparison
    used by [dn_iota], including the variance mask of a movable block. *)
Lemma constructor_comparison {Γ ind md id k v fields u args} :
  declared_inductive Σ ind md id ->
  Σ ⨾ Γ ⊢ tConstruct ind k v fields : tInd ind u args ->
  ∑ cd, declared_constructor Σ (ind, k) md id cd ×
    (iota_instance_eqb Σ ind md id v u = true).
Proof.
  intros hd ht. destruct (typing_principal ht) as [T [head [ha ch]]].
  inversion head; subst.
  match goal with hc : declared_constructor _ _ _ _ _ |- _ =>
    destruct (same_inductive hd (proj1 hc)) as [-> ->];
    eexists; split; [exact hc|]
  end.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s st].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ha) as [r sa].
  unfold cstr_node_type in ch, sa.
  destruct (chain_ind_agree wfΣ hNorm hInj sa st ch) as [eq|irr].
  - destruct eq as (md' & id' & _ & _ & _ & ce & _).
    apply iota_instance_eqb_of_normal. now apply normal_instance_eqb_spec.
  - destruct irr as (md' & id' & var & hd' & hv & _ & _ & cmp & _).
    destruct (same_inductive hd hd') as [-> ->].
    unfold iota_instance_eqb. rewrite hv. now apply masked_instance_cmp_eqb.
Qed.

Definition next_step t := ∑ u, ∑ step : whred1 Σ [] t u, runtime_path step = true.

Lemma case_progress {ci p c brs T} :
  Sort.is_sprop p.(psort) = false ->
  head_value c = true ->
  graded_typing Σ [] MMany (tCase ci p c brs) T ->
  next_step (tCase ci p c brs).
Proof.
  intros ns val [ht use].
  destruct (annotated_case_parts ht) as [ps [md [id [hd [_ [hc [_ [_ hb]]]]]]]].
  destruct (canonical_constructor val hc) as [k [v [fields ->]]].
  destruct (constructor_comparison hd hc) as [cd [hdc cmp]].
  destruct (All2i_nth_error_l _ _ _ _ _ _ hb (proj2 hdc)) as [br [hbr _]].
  cbn [usage at_grade runtime_usage runtime_usage_in] in use.
  rewrite ns, (declared_case_parameters wfΣ hd) in use.
  destruct (ind_relevance id) eqn:rel; [|discriminate].
  destruct (selected_branch wfΣ hbr ht) as [md' [id' [cd' [_ [_ [_ [_ len]]]]]]].
  eexists. exists (dn_iota Σ [] ci k v fields p brs br md id hd rel hbr len cmp).
  cbn [runtime_path]. now rewrite ns.
Qed.

Lemma projection_progress {p u pars s c T} :
  head_value c = true ->
  Σ ⨾ [] ⊢ tProj p u pars s c : T ->
  next_step (tProj p u pars s c).
Proof.
  intros val ht.
  destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [_ [hc _]]]]]]].
  destruct (canonical_constructor val hc) as [k [v [fields ->]]].
  destruct (constructor_comparison (proj1 (proj1 hd)) hc) as [cd' [hdc cmp]].
  destruct (on_declared_projection (wfΣ := wfΣ) hd) as [[ctors oind] [_ [bound _]]].
  assert (ek : k = 0 /\ cd' = cd).
  { pose proof (proj2 hdc) as hk. cbn in hk. rewrite ctors in hk.
    destruct k as [|[|k]]; [inversion hk; auto|discriminate|discriminate]. }
  destruct ek as [-> ->].
  assert (eq : normal_form_eqb Σ (normal_instance u) (normal_instance v) = true).
  { apply normal_form_eqb_sym. unfold iota_instance_eqb, ind_var, ind_movable in cmp.
    pose proof (proj1 (proj2 hd)) as hp.
    destruct (ind_projs id); [destruct (proj_arg p); discriminate|].
    destruct (eta_record id), (isCoFinite (ind_finite md)); exact cmp. }
  pose proof (constructor_telescope_typing wfΣ hdc hc) as inst.
  pose proof (context_subst_assumptions_length (ctx_inst_context_subst inst)) as len.
  unfold cstr_telescope, app_context in len.
  rewrite context_assumptions_app, !context_assumptions_subst_instance, (onNpars oind) in len.
  assert (lt : (p.(proj_npars) + p.(proj_arg) < #|fields|)%nat).
  { rewrite <- (proj2 (proj2 hd)). lia. }
  destruct (nth_error fields (p.(proj_npars) + p.(proj_arg))) as [a|] eqn:e.
  - exists a, (dn_proj Σ [] p u pars s fields v a e eq). reflexivity.
  - apply List.nth_error_None in e. lia.
Qed.

(** No step witness or test on a reduction trace is an input. *)
Theorem closed_head_progress : forall t T,
  computational_head t = true ->
  graded_typing Σ [] MMany t T ->
  (head_value t = true) + next_step t.
Proof.
  fix IH 1. destruct t; intros T' head typed; try discriminate head;
    try solve [left; reflexivity]; right.
  - eexists. exists (dn_zeta Σ [] na sB t1 t2 t3 t4). reflexivity.
  - apply Bool.andb_true_iff in head as [ns hf]. apply Bool.negb_true_iff in ns.
    destruct typed as [ht use]. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rewrite ns in use. apply Bool.andb_true_iff in use as [uf _].
    pose proof (annotated_app_head ht) as tf.
    destruct (IH t3 _ hf (tf, uf)) as [val|[g [step ok]]].
    + destruct (canonical_function val tf) as (n & x & y & A & B & b & ->).
      eexists. exists (dn_beta Σ [] na sA sB t1 t2 n x y A B b t4).
      cbn [runtime_path]. now rewrite ns.
    + eexists. exists (dn_step_app Σ [] na sA sB t1 t2 t3 g t4 step).
      cbn [runtime_path]. now rewrite ns.
  - destruct typed as [ht use]. destruct (inversion_Const_parts ht) as [cd [hd _]].
    change (runtime_constant Σ k = true) in use.
    rewrite (declared_runtime_constant wfΣ hd) in use.
    destruct (cst_body cd) as [b|] eqn:e.
    + eexists. exists (dn_delta Σ [] k cd b ui hd e). reflexivity.
    + unfold runtime_definition in use. rewrite e in use.
      destruct (cst_mult cd), (cst_relevance cd); discriminate.
  - apply Bool.andb_true_iff in head as [ns h]. apply Bool.negb_true_iff in ns.
    destruct typed as [ht use].
    destruct (annotated_case_parts ht) as [ps [md [id [hd [_ [hc _]]]]]].
    pose proof use as checks.
    cbn [usage at_grade runtime_usage runtime_usage_in] in checks.
    rewrite ns, (declared_case_parameters wfΣ hd) in checks.
    destruct (ind_relevance id) eqn:rel; [|discriminate].
    destruct (constructor_mode id); [discriminate|].
    rewrite !Bool.andb_true_iff in checks. destruct checks as [[_ uc] _].
    destruct (IH t _ h (hc, uc)) as [val|[c' [step ok]]].
    + exact (case_progress ns val (ht, use)).
    + eexists. exists (dn_step_case Σ [] indn p t c' brs md id hd rel step).
      cbn [runtime_path]. now rewrite ns.
  - destruct typed as [ht use].
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    apply Bool.andb_true_iff in use as [_ uc].
    destruct (IH t _ head (hc, uc)) as [val|[c' [step ok]]].
    + exact (projection_progress val ht).
    + eexists. exists (dn_step_proj Σ [] p ui params s t c' step). exact ok.
Qed.
End Progress.
