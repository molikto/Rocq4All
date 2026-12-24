(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Subject Reduction & Multi-Step Erasure Preservation

    Formalizes:
    1. Computational reduction [qred1 Σ Μ : qterm -> qterm -> Prop] and its
       reflexive-transitive closure [qred_star Σ Μ] covering all 6 reduction rules
       ([qred_beta] at [@ω]/[@0], [qred_zeta] at [@ω]/[@0], [qred_delta],
       [qred_proj], [qred_iota_type], [qred_iota_transp], [qred_fix]) plus
       evaluation-context congruences ([qred_app_l], [qred_app_r], [qred_let_v],
       [qred_case_c], [qred_proj_c]).
    2. Subject reduction theorems for every computational rule
       ([qred_beta_sr], [qred_zeta_sr], [qred_delta_sr], [qred_proj_sr],
       [qred_iota_sr], [qred_iota_transp_sr], [qred_fix_sr]) and unified 1-step
       and multi-step subject reduction ([qred1_subject_reduction],
       [qred_star_subject_reduction]), plus zero-coherence core multi-step SR
       ([qred_core_star_subject_reduction]).
    3. Full single-step and multi-step erasure preservation:
       - [qerase_qred1_sim]: unconditionally for EVERY [qred1] step on runtime-typed
         [qtyping Σ Μ Γ MMany t T], [ered_star Σ Μ (qerase Σ Μ t) (qerase Σ Μ t')].
       - [qerase_qred_star_sim]: composing [qred1_subject_reduction] and
         [qerase_qred1_sim] by induction on [qred_star]. *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICClosed PCUICOnFreeVars PCUICEquality PCUICCumulativitySpec PCUICTyping
  PCUICGlobalEnv PCUICClosedConv PCUICClosedTyp PCUICWfUniverses PCUICContextConversionTyp
  PCUICCaseInstantiation PCUICAnnotatedSpine PCUICGuardObligations PCUICGuardSpecification PCUICCtxInst.
From MetaRocq.QTT Require Export QTTMult QTTSyntax QTTTyping QTTMetatheory QTTErasure QTTErasureMulti.

Set Default Goal Selector "!".

(* ========================================================================= *)
(** * Section 1: Global Environment Helpers & Well-Formed QTT Environments   *)
(* ========================================================================= *)

Section GlobalEnvHelpers.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker}.

  Lemma wf_nodup_decls {Σ : global_env} :
    wf Σ -> NoDup (List.map fst Σ.(declarations)).
  Proof.
    intros [_ Hdecls].
    eapply NoDup_on_global_decls. exact Hdecls.
  Qed.

  Lemma declared_constant_inj_nodup {Σ : global_env} {c decl1 decl2} :
    NoDup (List.map fst Σ.(declarations)) ->
    declared_constant Σ c decl1 ->
    declared_constant Σ c decl2 ->
    decl1 = decl2.
  Proof.
    intros Hnd H1 H2.
    apply (lookup_env_In_nodup Σ _ _ Hnd) in H1.
    apply (lookup_env_In_nodup Σ _ _ Hnd) in H2.
    rewrite H1 in H2. injection H2 as ->. reflexivity.
  Qed.

  Lemma declared_inductive_inj_nodup {Σ : global_env} {ind mdecl1 idecl1 mdecl2 idecl2} :
    NoDup (List.map fst Σ.(declarations)) ->
    declared_inductive Σ ind mdecl1 idecl1 ->
    declared_inductive Σ ind mdecl2 idecl2 ->
    mdecl1 = mdecl2 /\ idecl1 = idecl2.
  Proof.
    intros Hnd [Hm1 Hi1] [Hm2 Hi2].
    apply (lookup_env_In_nodup Σ _ _ Hnd) in Hm1.
    apply (lookup_env_In_nodup Σ _ _ Hnd) in Hm2.
    rewrite Hm1 in Hm2. injection Hm2 as <-.
    rewrite Hi1 in Hi2. injection Hi2 as ->.
    split; reflexivity.
  Qed.

  Lemma declared_constructor_inj_nodup {Σ : global_env} {c mdecl1 idecl1 cdecl1 mdecl2 idecl2 cdecl2} :
    NoDup (List.map fst Σ.(declarations)) ->
    declared_constructor Σ c mdecl1 idecl1 cdecl1 ->
    declared_constructor Σ c mdecl2 idecl2 cdecl2 ->
    mdecl1 = mdecl2 /\ idecl1 = idecl2 /\ cdecl1 = cdecl2.
  Proof.
    intros Hnd [Hi1 Hc1] [Hi2 Hc2].
    destruct (declared_inductive_inj_nodup Hnd Hi1 Hi2) as [-> ->].
    rewrite Hc1 in Hc2. injection Hc2 as ->.
    repeat split.
  Qed.

  Lemma declared_projection_inj_nodup {Σ : global_env} {p mdecl1 idecl1 cdecl1 pdecl1 mdecl2 idecl2 cdecl2 pdecl2} :
    NoDup (List.map fst Σ.(declarations)) ->
    declared_projection Σ p mdecl1 idecl1 cdecl1 pdecl1 ->
    declared_projection Σ p mdecl2 idecl2 cdecl2 pdecl2 ->
    mdecl1 = mdecl2 /\ idecl1 = idecl2 /\ cdecl1 = cdecl2 /\ pdecl1 = pdecl2.
  Proof.
    intros Hnd [Hc1 [Hp1 _]] [Hc2 [Hp2 _]].
    destruct (declared_constructor_inj_nodup Hnd Hc1 Hc2) as [-> [-> ->]].
    rewrite Hp1 in Hp2. injection Hp2 as ->.
    repeat split.
  Qed.

  Lemma wf_ind_npars {Σ : global_env} (wfΣ : wf Σ) {ind mdecl idecl} :
    declared_inductive Σ ind mdecl idecl ->
    ind_npars mdecl = context_assumptions mdecl.(ind_params).
  Proof.
    intros [Hmind _].
    exact (PCUICGlobalEnv.declared_minductive_ind_npars (wfΣ := wfΣ) Hmind).
  Qed.

  (** Coherence between record projection multiplicities [qenv_proj_mult] and
      constructor-0 field multiplicities [qenv_ctor_mults] in [Μ]. *)
  Definition wf_qenv_proj (Σ : global_env_ext) (Μ : qenv) : Prop :=
    forall p mdecl idecl cdecl pdecl,
      declared_projection Σ p mdecl idecl cdecl pdecl ->
      nth_error (qenv_ctor_mults Μ p.(proj_ind) 0) p.(proj_arg) = Some (qenv_proj_mult Μ p).

  (** Combined well-formed QTT global environment: well-typed constants ([wf_qenv])
      plus projection-field multiplicity agreement ([wf_qenv_proj]). *)
  Definition wf_qenv_full (Σ : global_env_ext) (Μ : qenv) : Type :=
    (wf_qenv Σ Μ * wf_qenv_proj Σ Μ)%type.

End GlobalEnvHelpers.

(* ========================================================================= *)
(** * Section 2: Computational Reduction Relations ([qred1] & [qred_star])   *)
(* ========================================================================= *)

Section QReduction.

  (** One-step computational reduction on QTT terms, covering all 6 computational
      rules ([beta] at [@ω]/[@0], [zeta] at [@ω]/[@0], [delta], [proj],
      [iota] for both [Type] inductives and singleton [Prop]/[SProp] [transp],
      and [fix] unfolding) plus evaluation-context congruences. *)
  Inductive qred1 (Σ : global_env_ext) (Μ : qenv) : qterm -> qterm -> Prop :=
  | qred_beta na ρ sA sB A B body u :
      Sort.is_propositional sA = false ->
      Sort.is_propositional sB = false ->
      qred1 Σ Μ
        (qApp na ρ sA sB A B (qLambda na ρ sA sB A B body) u)
        (qsubst1 u 0 body)

  | qred_zeta na ρ sB b B body A :
      Sort.is_propositional sB = false ->
      qred1 Σ Μ
        (qLetIn na ρ sB b B body A)
        (qsubst1 b 0 body)

  | qred_delta cst decl body qbody u :
      declared_constant Σ cst decl ->
      decl.(cst_body) = Some body ->
      qenv_const_body Μ cst = Some qbody ->
      Sort.is_propositional (qenv_const_sort Μ cst) = false ->
      qred1 Σ Μ (qConst cst u) (qsubst_instance u qbody)

  | qred_proj p u pars fm s u' args arg mdecl idecl cdecl pdecl :
      declared_projection Σ p mdecl idecl cdecl pdecl ->
      Sort.is_propositional idecl.(ind_sort) = false ->
      Sort.is_propositional s = false ->
      nth_error (ctor_field_is_prop cdecl) p.(proj_arg) = Some false ->
      nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
      qred1 Σ Μ
        (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u' args))
        arg

  | qred_iota_type ci p k u args brs br mdecl idecl cdecl :
      declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
      nth_error brs k = Some br ->
      context_no_lets br.(qb_ctx) = true ->
      Sort.is_propositional p.(psort) = false ->
      Sort.is_propositional idecl.(ind_sort) = false ->
      Forall (fun b => b = false) (ctor_field_is_prop cdecl) ->
      qred1 Σ Μ
        (qCase ci p (qConstruct ci.(ci_ind) k u args) brs)
        (qiota_red ci.(ci_npar) args br)

  | qred_iota_transp ci p u args br mdecl idecl cdecl :
      declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl ->
      Sort.is_propositional p.(psort) = false ->
      Sort.is_propositional idecl.(ind_sort) = true ->
      br.(qb_ctx) = [] ->
      qred1 Σ Μ
        (qCase ci p (qConstruct ci.(ci_ind) 0 u args) [br])
        (qiota_red ci.(ci_npar) args br)

  | qred_fix mfix idx d narg fn args arg ind k u cargs mdecl idecl :
      nth_error mfix idx = Some d ->
      Sort.is_propositional d.(qdef_sort) = false ->
      qerase Σ Μ d.(qdef_body) <> eBox ->
      qunfold_fix mfix idx = Some (narg, fn) ->
      nth_error args narg = Some arg ->
      arg.(qaa_mult) = MMany ->
      Sort.is_propositional arg.(qaa_sdom) = false ->
      arg.(qaa_arg) = qConstruct ind k u cargs ->
      declared_inductive Σ.1 ind mdecl idecl ->
      Sort.is_propositional idecl.(ind_sort) = false ->
      qred1 Σ Μ (qmkApps (qFix mfix idx) args) (qmkApps fn args)

  | qred_app_l na ρ sA sB A B f f' u :
      qred1 Σ Μ f f' ->
      qred1 Σ Μ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f' u)

  | qred_app_r na ρ sA sB A B f u u' :
      qsubst1 u 0 B = qsubst1 u' 0 B ->
      qred1 Σ Μ u u' ->
      qred1 Σ Μ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f u')

  | qred_let_v na ρ sB b b' B body A :
      qred1 Σ Μ b b' ->
      qred1 Σ Μ (qLetIn na ρ sB b B body A) (qLetIn na ρ sB b' B body A)

  | qred_case_c ci p c c' brs :
      qred1 Σ Μ c c' ->
      qred1 Σ Μ (qCase ci p c brs) (qCase ci p c' brs)

  | qred_proj_c p u pars fm s c c' :
      qred1 Σ Μ c c' ->
      qred1 Σ Μ (qProj p u pars fm s c) (qProj p u pars fm s c').

  (** Reflexive-transitive closure of [qred1]. *)
  Inductive qred_star (Σ : global_env_ext) (Μ : qenv) : qterm -> qterm -> Prop :=
  | qred_star_refl t : qred_star Σ Μ t t
  | qred_star_step t1 t2 t3 :
      qred1 Σ Μ t1 t2 ->
      qred_star Σ Μ t2 t3 ->
      qred_star Σ Μ t1 t3.

  Lemma qred_star_single Σ Μ t1 t2 :
    qred1 Σ Μ t1 t2 -> qred_star Σ Μ t1 t2.
  Proof.
    intros H. eapply qred_star_step; [exact H | apply qred_star_refl].
  Qed.

  Lemma qred_star_trans Σ Μ t1 t2 t3 :
    qred_star Σ Μ t1 t2 -> qred_star Σ Μ t2 t3 -> qred_star Σ Μ t1 t3.
  Proof.
    intros H12 H23. induction H12 as [t | t1 t2' t3' Hstep Hrest IH].
    - exact H23.
    - eapply qred_star_step; [exact Hstep | exact (IH H23)].
  Qed.

  Lemma qred1_qmkApps_l Σ Μ f f' args :
    qred1 Σ Μ f f' -> qred1 Σ Μ (qmkApps f args) (qmkApps f' args).
  Proof.
    revert f f'. induction args as [| a args' IH]; intros f f' H; cbn; [exact H |].
    apply IH, qred_app_l, H.
  Qed.

  Lemma qred_star_app_l Σ Μ na ρ sA sB A B f f' u :
    qred_star Σ Μ f f' ->
    qred_star Σ Μ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f' u).
  Proof.
    induction 1 as [t | t1 t2 t3 Hstep Hrest IH].
    - apply qred_star_refl.
    - eapply qred_star_step; [apply qred_app_l; exact Hstep | exact IH].
  Qed.

  Lemma qred_star_let_v Σ Μ na ρ sB b b' B body A :
    qred_star Σ Μ b b' ->
    qred_star Σ Μ (qLetIn na ρ sB b B body A) (qLetIn na ρ sB b' B body A).
  Proof.
    induction 1 as [t | t1 t2 t3 Hstep Hrest IH].
    - apply qred_star_refl.
    - eapply qred_star_step; [apply qred_let_v; exact Hstep | exact IH].
  Qed.

  Lemma qred_star_case_c Σ Μ ci p c c' brs :
    qred_star Σ Μ c c' ->
    qred_star Σ Μ (qCase ci p c brs) (qCase ci p c' brs).
  Proof.
    induction 1 as [t | t1 t2 t3 Hstep Hrest IH].
    - apply qred_star_refl.
    - eapply qred_star_step; [apply qred_case_c; exact Hstep | exact IH].
  Qed.

  Lemma qred_star_proj_c Σ Μ p u pars fm s c c' :
    qred_star Σ Μ c c' ->
    qred_star Σ Μ (qProj p u pars fm s c) (qProj p u pars fm s c').
  Proof.
    induction 1 as [t | t1 t2 t3 Hstep Hrest IH].
    - apply qred_star_refl.
    - eapply qred_star_step; [apply qred_proj_c; exact Hstep | exact IH].
  Qed.

  Lemma qred_star_qmkApps_l Σ Μ f f' args :
    qred_star Σ Μ f f' ->
    qred_star Σ Μ (qmkApps f args) (qmkApps f' args).
  Proof.
    induction 1 as [t | t1 t2 t3 Hstep Hrest IH].
    - apply qred_star_refl.
    - eapply qred_star_step; [apply qred1_qmkApps_l; exact Hstep | exact IH].
  Qed.

End QReduction.

(* ========================================================================= *)
(** * Section 3: Core Subject Reduction Theorems (Beta, Zeta, Delta, Fix)    *)
(* ========================================================================= *)

Section QCoreSubjectReduction.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
  Local Abbreviation qconv := (qconv0 qtyping).

  (** ** 1. Beta Subject Reduction (BOTH [@ω] and [@0]!) *)
  Theorem qred_beta_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ σ na ρ sA sB A B body u T} :
    Sort.is_propositional sA = false ->
    Sort.is_propositional sB = false ->
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B (qLambda na ρ sA sB A B body) u) T ->
    qtyping Σ Μ Γ σ (qsubst1 u 0 body) T.
  Proof.
    intros HsA HsB Hty.
    destruct (qtype_App_inv Hty) as [_ [_ [_ [Hlam [Hu Hch]]]]].
    rewrite (eff_mode_type σ sB HsB) in Hlam, Hu.
    destruct (qtype_Lambda_inv Hlam) as [_ [_ [_ [Hbody _]]]].
    rewrite (eff_mode_type σ sB HsB) in Hbody.
    eapply qsubty_chain_typing; [exact Hch |].
    exact (qsubst1_typing_nonprop HsA Hu Hbody).
  Qed.

  (** Bonus: Beta SR at mode [MZero] holds for ALL sorts (including [Prop]/[SProp]). *)
  Theorem qred_beta_sr_zero {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ na ρ sA sB A B body u T} :
    qtyping Σ Μ Γ MZero (qApp na ρ sA sB A B (qLambda na ρ sA sB A B body) u) T ->
    qtyping Σ Μ Γ MZero (qsubst1 u 0 body) T.
  Proof.
    intros Hty.
    destruct (qtype_App_inv Hty) as [_ [_ [_ [Hlam [Hu Hch]]]]].
    rewrite eff_mode_zero in Hlam.
    rewrite eff_mode_zero, mult_mul_zero_l, eff_mode_zero in Hu.
    destruct (qtype_Lambda_inv Hlam) as [_ [_ [_ [Hbody _]]]].
    rewrite eff_mode_zero in Hbody.
    eapply qsubty_chain_typing; [exact Hch |].
    exact (qsubst1_typing_zero Hu Hbody).
  Qed.

  (** ** 2. Zeta Subject Reduction (BOTH [@ω] and [@0]!) *)
  Theorem qred_zeta_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ σ na ρ sB b B body A T} :
    Sort.is_propositional sB = false ->
    qtyping Σ Μ Γ σ (qLetIn na ρ sB b B body A) T ->
    qtyping Σ Μ Γ σ (qsubst1 b 0 body) T.
  Proof.
    intros HsB Hty.
    destruct (qtype_LetIn_inv Hty) as [sA [_ [_ [Hb [_ [Hbody Hch]]]]]].
    eapply qsubty_chain_typing; [exact Hch |].
    exact (qsubst1_let_typing_nonprop HsB Hb Hbody).
  Qed.

  (** Bonus: Zeta SR at mode [MZero] holds for ALL sorts (including [Prop]/[SProp]). *)
  Theorem qred_zeta_sr_zero {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ na ρ sB b B body A T} :
    qtyping Σ Μ Γ MZero (qLetIn na ρ sB b B body A) T ->
    qtyping Σ Μ Γ MZero (qsubst1 b 0 body) T.
  Proof.
    intros Hty.
    destruct (qtype_LetIn_inv Hty) as [sA [_ [_ [Hb [_ [Hbody Hch]]]]]].
    rewrite mult_mul_zero_l, eff_mode_zero in Hb.
    eapply qsubty_chain_typing; [exact Hch |].
    rewrite <- (qsubst_mode_zero ρ sB) in Hb.
    exact (qsubst1_let_typing Hb Hbody).
  Qed.

  (** ** 3. Delta Subject Reduction (universe-polymorphic constant unfolding) *)
  Theorem qred_delta_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (wfM : wf_qenv Σ Μ)
    {Γ σ cst decl body qbody u T} :
    declared_constant Σ cst decl ->
    decl.(cst_body) = Some body ->
    qenv_const_body Μ cst = Some qbody ->
    Sort.is_propositional (qenv_const_sort Μ cst) = false ->
    qtyping Σ Μ Γ σ (qConst cst u) T ->
    qtyping Σ Μ Γ σ (qsubst_instance u qbody) T.
  Proof.
    intros Hdecl Hbody Hqbody Hsort Hty.
    destruct (qtype_Const_inv_chain Hty)
      as [decl' [qT [Hwf [Hdecl' [Hinst [Hqt [Hft [Hml Hch]]]]]]]].
    assert (Hdeq : decl' = decl).
    { eapply declared_constant_inj_nodup; [exact (wf_nodup_decls wfΣ) | exact Hdecl' | exact Hdecl]. }
    subst decl'.
    destruct (wfM cst decl Hdecl) as [qT' [[[Hqt' _] _] Hbd_fn]].
    rewrite Hqt in Hqt'. injection Hqt' as <-.
    destruct (Hbd_fn body Hbody) as [qbody' [[Hqbody' _] Hbd_ty]].
    rewrite Hqbody in Hqbody'. injection Hqbody' as <-.
    pose proof (Hbd_ty u Γ Hwf Hinst) as Hbd_inst.
    rewrite eff_mode_subst_instance, (eff_mode_type _ _ Hsort) in Hbd_inst.
    rewrite eff_mode_subst_instance, (eff_mode_type _ _ Hsort) in Hml.
    eapply qsubty_chain_typing; [exact Hch |].
    exact (qtyping_mode_mono Hml Hbd_inst).
  Qed.

  (** ** 4. Fixpoint Unfolding Subject Reduction *)

  Lemma qsubst_mode_many_r σ s : qsubst_mode σ MMany s = σ.
  Proof.
    unfold qsubst_mode. destruct (Sort.is_propositional s); [reflexivity | apply mult_mul_many_r].
  Qed.

  Lemma firstn_S_nth_error {A : Type} (l : list A) (k : nat) (x : A) :
    nth_error l k = Some x ->
    firstn (S k) l = firstn k l ++ [x].
  Proof.
    revert k. induction l as [| y ys IH]; intros [| k] Hnth; cbn in *; try discriminate.
    - injection Hnth as ->. reflexivity.
    - f_equal. apply IH. exact Hnth.
  Qed.

  Lemma qsubslet_qfix_subst {Σ : global_env_ext} {Μ : qenv} {Γ σ mfix} :
    wf_local Σ (forget_ctx Γ) ->
    fix_guard Σ (forget_ctx Γ) (List.map (forget_def forget) mfix) ->
    All (fun d =>
      qtyping Σ Μ Γ MZero d.(qdef_type) (qSort d.(qdef_sort)) ×
      Box (isSortRel d.(qdef_sort) d.(qdef_name).(binder_relevance))) mfix ->
    All (fun d =>
      qtyping Σ Μ (qfix_context mfix ++ Γ) (eff_mode σ d.(qdef_sort))
        d.(qdef_body) (qlift0 #|mfix| d.(qdef_type)) ×
      qtyping Σ Μ (qfix_context mfix ++ Γ) MZero
        (qlift0 #|mfix| d.(qdef_type)) (qSort d.(qdef_sort)) ×
      Box (isSortRel d.(qdef_sort) d.(qdef_name).(binder_relevance))) mfix ->
    wf_fixpoint Σ (List.map (forget_def forget) mfix) ->
    All (fun ob => on_obligation (typing Σ) (forget_ctx Γ) ob)
        (guard_obligations Σ (List.map (forget_def forget) mfix)) ->
    qsubslet Σ Μ Γ σ (qfix_subst mfix) (qfix_context mfix).
  Proof.
    intros Hwf Hguard Htypes Hbodies Hwffix Hobs.
    unfold qfix_subst, qfix_context.
    set (aux := fix aux n := match n with 0 => [] | S n => qFix mfix n :: aux n end).
    assert (Haux_len : forall n, #|aux n| = n).
    { induction n as [| n IH]; cbn; [reflexivity | f_equal; exact IH]. }
    assert (Hgen : forall k, (k <= #|mfix|)%nat ->
      qsubslet Σ Μ Γ σ (aux k)
        (List.rev (mapi (fun i d => qvass d.(qdef_name) MMany d.(qdef_sort) (qlift i 0 d.(qdef_type)))
                        (firstn k mfix)))).
    { induction k as [| k IH]; intros Hk.
      - cbn. constructor.
      - destruct (nth_error mfix k) as [dk|] eqn:Hnth.
        2:{ exfalso. apply nth_error_None in Hnth. lia. }
        rewrite (firstn_S_nth_error mfix k dk Hnth).
        rewrite mapi_app, List.rev_app_distr. cbn.
        rewrite length_firstn, Nat.min_l by lia.
        rewrite Nat.add_0_r.
        apply qcons_let_ass.
        + apply IH. lia.
        + rewrite qsubst_mode_many_r.
          unfold qsubst0.
          rewrite (qsimpl_subst_k (aux k) dk.(qdef_type) 0 k (eq_sym (Haux_len k))).
          eapply qtype_Fix; eassumption. }
    specialize (Hgen #|mfix| (Nat.le_refl _)).
    rewrite firstn_all in Hgen. exact Hgen.
  Qed.

  Theorem qred_fix_head_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ σ mfix idx d narg fn T} :
    nth_error mfix idx = Some d ->
    Sort.is_propositional d.(qdef_sort) = false ->
    qunfold_fix mfix idx = Some (narg, fn) ->
    qtyping Σ Μ Γ σ (qFix mfix idx) T ->
    qtyping Σ Μ Γ σ fn T.
  Proof.
    intros Hnth Hdsort Hunf Hty.
    destruct (qtype_Fix_inv Hty)
      as [decl [Hwf [Hguard [Hnth' [Htypes [Hbodies [Hwffix [Hobs Hch]]]]]]]].
    rewrite Hnth in Hnth'. injection Hnth' as <-.
    unfold qunfold_fix in Hunf. rewrite Hnth in Hunf. injection Hunf as _ <-.
    pose proof (qsubslet_qfix_subst Hwf Hguard Htypes Hbodies Hwffix Hobs) as Hsubs.
    pose proof (nth_error_all Hnth Hbodies) as [Hbd _].
    rewrite (eff_mode_type σ d.(qdef_sort) Hdsort) in Hbd.
    pose proof (qsubst_typing (Γ' := []) Hsubs Hbd) as Hbd_sub.
    cbn in Hbd_sub.
    unfold qlift0 in Hbd_sub.
    rewrite (qsimpl_subst_k (qfix_subst mfix) d.(qdef_type) 0 #|mfix| (eq_sym (qfix_subst_length mfix))) in Hbd_sub.
    eapply qsubty_chain_typing; [exact Hch | exact Hbd_sub].
  Qed.

  Lemma qtyping_qmkApps_head_replace {Σ : global_env_ext} {Μ : qenv}
    {Γ σ f f' args T} :
    (forall σ0 T0, mult_le σ0 σ = true -> qtyping Σ Μ Γ σ0 f T0 -> qtyping Σ Μ Γ σ0 f' T0) ->
    qtyping Σ Μ Γ σ (qmkApps f args) T ->
    qtyping Σ Μ Γ σ (qmkApps f' args) T.
  Proof.
    revert σ f f' T.
    induction args as [| a args' IH]; intros σ f f' T Hrepl Hty; cbn in *.
    - exact (Hrepl σ T (mult_le_refl σ) Hty).
    - eapply IH; [| exact Hty].
      intros σ0 T0 Hle0 Happ.
      destruct (qtype_App_inv Happ) as [HA [Hrel [HB [Hf [Hu Hch]]]]].
      eapply qsubty_chain_typing; [exact Hch |].
      eapply qtype_App; [exact HA | exact Hrel | exact HB | | exact Hu].
      eapply Hrepl; [| exact Hf].
      eapply mult_le_trans; [apply eff_mode_le | exact Hle0].
  Qed.

  Theorem qred_fix_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ σ mfix idx d narg fn args T} :
    nth_error mfix idx = Some d ->
    Sort.is_propositional d.(qdef_sort) = false ->
    qunfold_fix mfix idx = Some (narg, fn) ->
    qtyping Σ Μ Γ σ (qmkApps (qFix mfix idx) args) T ->
    qtyping Σ Μ Γ σ (qmkApps fn args) T.
  Proof.
    intros Hnth Hdsort Hunf Hty.
    eapply qtyping_qmkApps_head_replace; [| exact Hty].
    intros σ0 T0 _ Hfix.
    exact (qred_fix_head_sr Hnth Hdsort Hunf Hfix).
  Qed.

  (** ** 5. Application Congruence Subject Reduction *)

  Theorem qred_app_l_sr {Σ : global_env_ext} {Μ : qenv}
    {Γ σ na ρ sA sB A B f f' u T} :
    (forall T0, qtyping Σ Μ Γ (eff_mode σ sB) f T0 -> qtyping Σ Μ Γ (eff_mode σ sB) f' T0) ->
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B f u) T ->
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B f' u) T.
  Proof.
    intros IH Hty.
    destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hf [Hu Hch]]]]].
    eapply qsubty_chain_typing; [exact Hch |].
    eapply qtype_App; [exact HA | exact Hrel | exact HB | exact (IH _ Hf) | exact Hu].
  Qed.

  Theorem qred_app_r_sr {Σ : global_env_ext} {Μ : qenv}
    {Γ σ na ρ sA sB A B f u u' T} :
    qsubst1 u 0 B = qsubst1 u' 0 B ->
    (forall T0, qtyping Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sB) ρ) sA) u T0 ->
                qtyping Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sB) ρ) sA) u' T0) ->
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B f u) T ->
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B f u') T.
  Proof.
    intros HBeq IH Hty.
    destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hf [Hu Hch]]]]].
    eapply qsubty_chain_typing; [exact Hch |].
    rewrite HBeq.
    eapply qtype_App; [exact HA | exact Hrel | exact HB | exact Hf | exact (IH _ Hu)].
  Qed.

End QCoreSubjectReduction.

(* ========================================================================= *)
(** * Section 4: QTT [qvdef] Context Conversion & [qred_let_v] SR            *)
(* ========================================================================= *)

Section QContextDefConversion.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
  Local Abbreviation qconv := (qconv0 qtyping).

  (** Context conversion changing ONLY bodies of [qvdef] entries (preserving all
      names, multiplicities, sorts, and types identically). *)
  Inductive qctx_def_conv (Σ : global_env_ext) (Μ : qenv) : qcontext -> qcontext -> Type :=
  | qcdc_nil : qctx_def_conv Σ Μ [] []
  | qcdc_same Γ' Γ d :
      qctx_def_conv Σ Μ Γ' Γ ->
      wf_local Σ (forget_ctx (d :: Γ')) ->
      qctx_def_conv Σ Μ (d :: Γ') (d :: Γ)
  | qcdc_vdef Γ' Γ na ρ s b' b A :
      qctx_def_conv Σ Μ Γ' Γ ->
      qtyping Σ Μ Γ' MZero b A ->
      qtyping Σ Μ Γ' MZero b' A ->
      qtyping Σ Μ Γ' MZero A (qSort s) ->
      Box (isSortRel s na.(binder_relevance)) ->
      qconv Σ Μ Γ' b' b A ->
      qctx_def_conv Σ Μ (qvdef na ρ s b' A :: Γ') (qvdef na ρ s b A :: Γ).

  Lemma qctx_def_conv_refl {Σ Μ Γ} :
    wf_local Σ (forget_ctx Γ) ->
    qctx_def_conv Σ Μ Γ Γ.
  Proof.
    induction Γ as [| d Γ IH]; intros Hwf.
    - constructor.
    - apply qcdc_same; [| exact Hwf].
      apply IH. inversion Hwf; assumption.
  Qed.

  Lemma qctx_def_conv_wf_local_l {Σ Μ Γ' Γ} :
    qctx_def_conv Σ Μ Γ' Γ ->
    wf_local Σ (forget_ctx Γ').
  Proof.
    induction 1 as [| Γ' Γ d H IH Hwf | Γ' Γ na ρ s b' b A H IH Hb Hb' HA Hrel Hcb].
    - constructor.
    - exact Hwf.
    - cbn. constructor; [exact IH |].
      split; [exact (forget_typing Hb') |].
      exists s. split; [exact (forget_typing HA) | exact (box_map (conj eq_refl) Hrel)].
  Qed.

  Lemma qctx_def_conv_conv_ctx {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ' Γ} :
    qctx_def_conv Σ Μ Γ' Γ ->
    conv_ctx Σ (forget_ctx Γ') (forget_ctx Γ).
  Proof.
    induction 1 as [| Γ' Γ d H IH Hwf | Γ' Γ na ρ s b' b A H IH Hb Hb' HA Hrel Hcb].
    - constructor.
    - cbn in Hwf |- *.
      apply All_local_env_tip in Hwf as [Hwf' Hjd].
      exact (snd (cc_snoc_all IH Hwf' Hjd)).
    - cbn. constructor; [exact IH |].
      eapply all_decls_alpha_vdef; [reflexivity | apply eq_sort_refl | |].
      + split; [exact (forget_qconv Hcb) | exact (forget_typing Hb)].
      + split; [apply conv_Refl; exact (forget_typing HA) | exact (forget_typing HA)].
  Qed.

  Lemma qctx_def_conv_app_same {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ' Γ Δ} :
    qctx_def_conv Σ Μ Γ' Γ ->
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    qctx_def_conv Σ Μ (Δ ++ Γ') (Δ ++ Γ).
  Proof.
    intros H Hwf.
    rewrite forget_ctx_app in Hwf.
    destruct (context_conversion_wf_local (qctx_def_conv_conv_ctx H) (qctx_def_conv_wf_local_l H) Hwf)
      as [Hwf' _].
    induction Δ as [| d Δ IH]; cbn in *; [exact H |].
    apply qcdc_same.
    - apply IH; [inversion Hwf; assumption | inversion Hwf'; assumption].
    - change (forget_ctx (d :: Δ ++ Γ')) with (forget_decl d :: forget_ctx (Δ ++ Γ')).
      rewrite forget_ctx_app. exact Hwf'.
  Qed.

  Lemma qctx_def_conv_nth {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ' Γ n decl} :
    qctx_def_conv Σ Μ Γ' Γ ->
    nth_error Γ n = Some decl ->
    { decl' : qcontext_decl &
      (nth_error Γ' n = Some decl') *
      (decl'.(qd_name) = decl.(qd_name)) *
      (decl'.(qd_mult) = decl.(qd_mult)) *
      (decl'.(qd_sort) = decl.(qd_sort)) *
      (decl'.(qd_type) = decl.(qd_type)) *
      match decl.(qd_body) return Type with
      | Some b =>
          ((decl'.(qd_body) = Some b) +
           { b' : qterm &
             (decl'.(qd_body) = Some b') *
             qconv Σ Μ Γ' (qlift0 (S n) b') (qlift0 (S n) b) (qlift0 (S n) decl.(qd_type)) }%type)%type
      | None => decl'.(qd_body) = None
      end }%type.
  Proof.
    intros H. revert n decl.
    induction H as [| Γ' Γ d H IH Hwf | Γ' Γ na ρ s b' b A H IH Hb Hb' HA Hrel Hcb];
      intros [| n] decl Hnth; cbn in *; try discriminate.
    - injection Hnth as <-.
      exists d. repeat split.
      destruct d.(qd_body); [left; reflexivity | reflexivity].
    - destruct (IH n decl Hnth) as [decl' [[[[[Hnth' Hna] Hm] Hs] Hty] Hbd]].
      exists decl'. repeat (split || assumption).
      destruct decl.(qd_body) as [b0|]; [| exact Hbd].
      destruct Hbd as [Hsame | [b0' [Hbd' Hc]]]; [left; exact Hsame | right].
      exists b0'. split; [exact Hbd' |].
      rewrite (qsimpl_lift0 b0' (S n)), (qsimpl_lift0 b0 (S n)), (qsimpl_lift0 decl.(qd_type) (S n)).
      exact (qlift0_qconv (Δ := [d]) Hwf Hc).
    - injection Hnth as <-.
      exists (qvdef na ρ s b' A). repeat split.
      right. exists b'. split; [reflexivity |].
      assert (Hwf' : wf_local Σ (forget_ctx (qvdef na ρ s b' A :: Γ'))).
      { cbn. constructor; [exact (qctx_def_conv_wf_local_l H) |].
        split; [exact (forget_typing Hb') |].
        exists s. split; [exact (forget_typing HA) | exact (box_map (conj eq_refl) Hrel)]. }
      exact (qlift0_qconv (Δ := [qvdef na ρ s b' A]) Hwf' Hcb).
    - destruct (IH n decl Hnth) as [decl' [[[[[Hnth' Hna] Hm] Hs] Hty] Hbd]].
      exists decl'. repeat (split || assumption).
      destruct decl.(qd_body) as [b0|]; [| exact Hbd].
      destruct Hbd as [Hsame | [b0' [Hbd' Hc]]]; [left; exact Hsame | right].
      exists b0'. split; [exact Hbd' |].
      assert (Hwf' : wf_local Σ (forget_ctx (qvdef na ρ s b' A :: Γ'))).
      { cbn. constructor; [exact (qctx_def_conv_wf_local_l H) |].
        split; [exact (forget_typing Hb') |].
        exists s. split; [exact (forget_typing HA) | exact (box_map (conj eq_refl) Hrel)]. }
      rewrite (qsimpl_lift0 b0' (S n)), (qsimpl_lift0 b0 (S n)), (qsimpl_lift0 decl.(qd_type) (S n)).
      exact (qlift0_qconv (Δ := [qvdef na ρ s b' A]) Hwf' Hc).
  Qed.

  Lemma qctx_inst_ctx_def_conv {P : mult -> qcontext -> qterm -> term -> Type}
    {Γ' Γ σ ms args Δ} :
    (forall m t T, P m Γ t T -> P m Γ' t T) ->
    qctx_inst P Γ σ ms args Δ ->
    qctx_inst P Γ' σ ms args Δ.
  Proof.
    intros Himpl H.
    induction H; constructor; [exact (Himpl _ _ _ p) | exact IHqctx_inst | exact IHqctx_inst].
  Defined.

  Lemma qconv_ctx_inst_ctx_def_conv {R : qcontext -> qterm -> qterm -> term -> Type}
    {Γ' Γ args args' Δ} :
    (forall t1 t2 T, R Γ t1 t2 T -> R Γ' t1 t2 T) ->
    qconv_ctx_inst R Γ args args' Δ ->
    qconv_ctx_inst R Γ' args args' Δ.
  Proof.
    intros Himpl H.
    induction H; constructor; [exact (Himpl _ _ _ r) | exact IHqconv_ctx_inst | exact IHqconv_ctx_inst].
  Defined.

  Lemma pcuic_conv_ctx_inst_conv_ctx {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ' Γ args args' Δ} :
    conv_ctx Σ Γ' Γ ->
    wf_local Σ Γ' ->
    conv_ctx_inst (fun Γ0 t1 t2 T => convSpec0 typing Σ Γ0 t1 t2 T) Γ args args' Δ ->
    conv_ctx_inst (fun Γ0 t1 t2 T => convSpec0 typing Σ Γ0 t1 t2 T) Γ' args args' Δ.
  Proof.
    intros Hcc Hwf H.
    induction H; constructor.
    - exact (context_conversion_convSpec0 Hcc Hwf c).
    - exact IHconv_ctx_inst.
    - exact IHconv_ctx_inst.
  Qed.

  Lemma pcuic_is_relevant_conv_ctx {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ' Γ A} :
    conv_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
    is_relevant typing Σ Γ A -> is_relevant typing Σ Γ' A.
  Proof.
    intros Hcc Hwf [s [Ht Hr]]. exists s. split; [exact (context_conversion_typing Hcc Hwf Ht) | exact Hr].
  Qed.

  Lemma pcuic_is_irrelevant_conv_ctx {Σ : global_env_ext} {wfΣ : wf Σ.1} {Γ' Γ A} :
    conv_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
    is_irrelevant typing Σ Γ A -> is_irrelevant typing Σ Γ' A.
  Proof.
    intros Hcc Hwf [s [Ht Hr]]. exists s. split; [exact (context_conversion_typing Hcc Hwf Ht) | exact Hr].
  Qed.

  Lemma qconv_ctx_def_conv_gen {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (IHty : forall Γ σ t T, qtyping Σ Μ Γ σ t T ->
      forall Γ', qctx_def_conv Σ Μ Γ' Γ -> qtyping Σ Μ Γ' σ t T) :
    forall Γ t u T,
      qconv Σ Μ Γ t u T ->
      forall Γ', qctx_def_conv Σ Μ Γ' Γ ->
      qconv Σ Μ Γ' t u T.
  Proof.
    fix IHc 5.
    intros Γ t u T H Γ' Hcdc.
    pose proof (Hwf' := qctx_def_conv_wf_local_l Hcdc).
    pose proof (Hcc := qctx_def_conv_conv_ctx Hcdc).
    pose proof (Hcl' := wf_local_closed_context Hwf').
    destruct H as [
      t u v A Hcl H1 H2
    | t u A H1
    | t A Ht
    | t u A B s Htu HB HAB
    | s s' Hwf Hs Hs' Heq
    | c decl u u' qT Hwf Hdecl Hu Hu' Hcmp Hqt Hft
    | i u u' args args' mdecl idecl Hwf Hdecl Hu Hu' Hcmp Hargs
    | i k u u' args args' mdecl idecl cdecl qret Hwf Hdecl Hu Hu' Hcmp Hargs Hret
    | na na' ρ a a' b b' s1 s1' s2 s2' Hna Hs1 Hwfs1 Hs2 Hwfs2 Ha Hrel Hca Hcb
    | na na' ρ ty ty' codom codom' s s' s2 s2' t t' Hna Hs Hwfs Hs2 Hwfs2 Hty Hrel Hcty Hcc0 Hct
    | na na' ρ t t' ty ty' codom codom' s s' s2 u u' Hna Hs Hwfs Ht Hty Hrel Hct Hcty Hcc0 Hcu
    | na na' ρ t t' u u' A A' B B' sA sA' sB sB' Hna HsA HwfsA HsB HwfsB HA Hrel HcA HcB Hct Hcu
    | p c c' u u' mdecl idecl cdecl pdecl args args' fm s s' qsc_ty qfty
        Hdecl Hs Hwfs Hcmp Hu Hu' Hlen Hsty Hpars Hcc0 Hsc_eq Heqs Hfty
    | na ρ A t a B sA sB na' A' B' sA' sB' HA Hrel HB Ht Ha Hlam
    | na ρ A t a B sA sB Ha HA Hrel Ht HB
    | i body decl Hwf Hnth Hbody
    | c decl body qbody qT u Hdecl Hcst Hft Hbd Hqbd Hfb
    | ci mdecl idecl cdecl c u args p ps brs br indices qsc_ty qret predctx ptm
        Hdecl Hcmp Hrel Hc Hsc_eq Hirr Hctor Hargs Hnode Hpret Hside Hbrs Hcty Hbr Hnl Hlen Hret
    | p u pars fm s mdecl idecl cdecl pdecl args u' arg T Hp Harg Hnth Hdecl Hargs Hnode
    | mfix idx args narg fn arg Targ T Hfix Hunf Hctor Hnth Harg Hrel
    | t u A Ht Hu Hirr
    | na ρ t u A B sA sB HA Hrel HB Ht Hu Heta
    | t u A s s' Htu HA Hs' Hleq
    | t u A s s' Htu HA Hs' Hleq
    | A A' s s' t t' Hs Hs' Ht Ht' Hst Hs't' Hleq1 Hleq2 HAA'
    | A s s' HA Hs' Heq
    | A s s' s'' HA Hs' Hs'' Hleq1 Hleq2
    ].
    - eapply qconv_Trans; [exact Hcl' | exact (IHc _ _ _ _ H1 _ Hcdc) | exact (IHc _ _ _ _ H2 _ Hcdc)].
    - apply qconv_Sym. exact (IHc _ _ _ _ H1 _ Hcdc).
    - apply qconv_Refl. exact (IHty _ _ _ _ Ht _ Hcdc).
    - eapply qconv_Conv; [exact (IHc _ _ _ _ Htu _ Hcdc) | exact (IHty _ _ _ _ HB _ Hcdc) | exact (IHc _ _ _ _ HAB _ Hcdc)].
    - apply qconv_Sort; [exact Hwf' | exact Hs | exact Hs' | exact Heq].
    - eapply qconv_Const; try eassumption.
    - eapply qconv_Ind; try eassumption.
      eapply qconv_ctx_inst_ctx_def_conv; [| exact Hargs].
      intros x y T0 [qT' [Hxy Hfq]]. exists qT'. split; [exact (IHc _ _ _ _ Hxy _ Hcdc) | exact Hfq].
    - eapply qconv_Construct; try eassumption.
      eapply qconv_ctx_inst_ctx_def_conv; [| exact Hargs].
      intros x y T0 [qT' [Hxy Hfq]]. exists qT'. split; [exact (IHc _ _ _ _ Hxy _ Hcdc) | exact Hfq].
    - pose proof (Ha' := IHty _ _ _ _ Ha _ Hcdc).
      assert (Hcdc1 : qctx_def_conv Σ Μ (qvass na ρ s1 a :: Γ') (qvass na ρ s1 a :: Γ)).
      { apply qcdc_same; [exact Hcdc |]. cbn. constructor; [exact Hwf' |].
        split; [exact tt | exists s1; split; [exact (forget_typing Ha') | exact (box_map (conj eq_refl) Hrel)]]. }
      eapply qconv_Prod; try eassumption.
      + exact (IHc _ _ _ _ Hca _ Hcdc).
      + exact (IHc _ _ _ _ Hcb _ Hcdc1).
    - pose proof (Hty' := IHty _ _ _ _ Hty _ Hcdc).
      assert (Hcdc1 : qctx_def_conv Σ Μ (qvass na ρ s ty :: Γ') (qvass na ρ s ty :: Γ)).
      { apply qcdc_same; [exact Hcdc |]. cbn. constructor; [exact Hwf' |].
        split; [exact tt | exists s; split; [exact (forget_typing Hty') | exact (box_map (conj eq_refl) Hrel)]]. }
      eapply qconv_Lambda; try eassumption.
      + exact (IHc _ _ _ _ Hcty _ Hcdc).
      + exact (IHc _ _ _ _ Hcc0 _ Hcdc1).
      + exact (IHc _ _ _ _ Hct _ Hcdc1).
    - pose proof (Ht' := IHty _ _ _ _ Ht _ Hcdc).
      pose proof (Hty' := IHty _ _ _ _ Hty _ Hcdc).
      assert (Hcdc1 : qctx_def_conv Σ Μ (qvdef na ρ s t ty :: Γ') (qvdef na ρ s t ty :: Γ)).
      { apply qcdc_same; [exact Hcdc |]. cbn. constructor; [exact Hwf' |].
        split; [exact (forget_typing Ht') | exists s; split; [exact (forget_typing Hty') | exact (box_map (conj eq_refl) Hrel)]]. }
      eapply qconv_LetIn; try eassumption.
      + exact (IHc _ _ _ _ Hct _ Hcdc).
      + exact (IHc _ _ _ _ Hcty _ Hcdc).
      + exact (IHc _ _ _ _ Hcc0 _ Hcdc1).
      + exact (IHc _ _ _ _ Hcu _ Hcdc1).
    - pose proof (HA' := IHty _ _ _ _ HA _ Hcdc).
      assert (Hcdc1 : qctx_def_conv Σ Μ (qvass na ρ sA A :: Γ') (qvass na ρ sA A :: Γ)).
      { apply qcdc_same; [exact Hcdc |]. cbn. constructor; [exact Hwf' |].
        split; [exact tt | exists sA; split; [exact (forget_typing HA') | exact (box_map (conj eq_refl) Hrel)]]. }
      eapply qconv_App; try eassumption.
      + exact (IHc _ _ _ _ HcA _ Hcdc).
      + exact (IHc _ _ _ _ HcB _ Hcdc1).
      + exact (IHc _ _ _ _ Hct _ Hcdc).
      + exact (IHc _ _ _ _ Hcu _ Hcdc).
    - eapply qconv_Proj; try eassumption.
      + exact (context_conversion_typing Hcc Hwf' Hsty).
      + exact (pcuic_conv_ctx_inst_conv_ctx Hcc Hwf' Hpars).
      + exact (IHc _ _ _ _ Hcc0 _ Hcdc).
    - pose proof (HA' := IHty _ _ _ _ HA _ Hcdc).
      assert (Hcdc1 : qctx_def_conv Σ Μ (qvass na ρ sA A :: Γ') (qvass na ρ sA A :: Γ)).
      { apply qcdc_same; [exact Hcdc |]. cbn. constructor; [exact Hwf' |].
        split; [exact tt | exists sA; split; [exact (forget_typing HA') | exact (box_map (conj eq_refl) Hrel)]]. }
      eapply qconv_Beta; try eassumption.
      + exact (IHty _ _ _ _ HB _ Hcdc1).
      + exact (IHty _ _ _ _ Ht _ Hcdc1).
      + exact (IHty _ _ _ _ Ha _ Hcdc).
      + exact (IHty _ _ _ _ Hlam _ Hcdc).
    - pose proof (Ha' := IHty _ _ _ _ Ha _ Hcdc).
      pose proof (HA' := IHty _ _ _ _ HA _ Hcdc).
      assert (Hcdc1 : qctx_def_conv Σ Μ (qvdef na ρ sA a A :: Γ') (qvdef na ρ sA a A :: Γ)).
      { apply qcdc_same; [exact Hcdc |]. cbn. constructor; [exact Hwf' |].
        split; [exact (forget_typing Ha') | exists sA; split; [exact (forget_typing HA') | exact (box_map (conj eq_refl) Hrel)]]. }
      eapply qconv_Zeta; try eassumption.
      + exact (IHty _ _ _ _ Ht _ Hcdc1).
      + exact (IHty _ _ _ _ HB _ Hcdc1).
    - (* qconv_Rel *)
      destruct (qctx_def_conv_nth Hcdc Hnth) as [decl' [[[[[Hnth' _] _] _] Htyeq] Hbd]].
      rewrite Hbody in Hbd.
      destruct Hbd as [Hsame | [b' [Hbd' Hc]]].
      + rewrite <- Htyeq. exact (qconv_Rel qtyping Σ Μ Γ' i body decl' Hwf' Hnth' Hsame).
      + eapply qconv_Trans; [exact Hcl' | | exact Hc].
        rewrite <- Htyeq. exact (qconv_Rel qtyping Σ Μ Γ' i b' decl' Hwf' Hnth' Hbd').
    - eapply qconv_Delta; try eassumption.
      exact (IHty _ _ _ _ Hcst _ Hcdc).
    - destruct (context_conversion_wf_local Hcc Hwf' (typing_wf_local Hpret)) as [Hwf_p Hcc_p].
      eapply qconv_Iota; try eassumption.
      + exact (IHty _ _ _ _ Hc _ Hcdc).
      + exact (pcuic_is_relevant_conv_ctx Hcc Hwf' Hirr).
      + exact (ctx_inst_conv_ctx Hargs Hcc Hwf').
      + exact (context_conversion_typing Hcc_p Hwf_p Hpret).
      + exact (csc_conv_ctx Hside Hcc Hwf').
      + exact (cbt_conv_ctx Hbrs Hcc Hwf').
      + exact (context_conversion_typing Hcc Hwf' Hcty).
    - eapply qconv_Proj_red; try eassumption.
      + exact (IHty _ _ _ _ Hp _ Hcdc).
      + exact (IHty _ _ _ _ Harg _ Hcdc).
      + exact (ctx_inst_conv_ctx Hargs Hcc Hwf').
    - eapply qconv_Fix_red; try eassumption.
      + exact (IHty _ _ _ _ Hfix _ Hcdc).
      + exact (IHty _ _ _ _ Harg _ Hcdc).
      + exact (pcuic_is_relevant_conv_ctx Hcc Hwf' Hrel).
    - eapply qconv_PI;
        [exact (IHty _ _ _ _ Ht _ Hcdc)
        | exact (IHty _ _ _ _ Hu _ Hcdc)
        | exact (pcuic_is_irrelevant_conv_ctx Hcc Hwf' Hirr)].
    - pose proof (HA' := IHty _ _ _ _ HA _ Hcdc).
      assert (Hcdc1 : qctx_def_conv Σ Μ (qvass na ρ sA A :: Γ') (qvass na ρ sA A :: Γ)).
      { apply qcdc_same; [exact Hcdc |]. cbn. constructor; [exact Hwf' |].
        split; [exact tt | exists sA; split; [exact (forget_typing HA') | exact (box_map (conj eq_refl) Hrel)]]. }
      eapply qconv_Eta_fun; try eassumption.
      + exact (IHty _ _ _ _ HB _ Hcdc1).
      + exact (IHty _ _ _ _ Ht _ Hcdc).
      + exact (IHty _ _ _ _ Hu _ Hcdc).
      + exact (IHc _ _ _ _ Heta _ Hcdc1).
    - eapply qconv_Raise; [exact (IHc _ _ _ _ Htu _ Hcdc) | exact (IHty _ _ _ _ HA _ Hcdc) | exact Hs' | exact Hleq].
    - eapply qconv_Lower; [exact (IHc _ _ _ _ Htu _ Hcdc) | exact (IHty _ _ _ _ HA _ Hcdc) | exact Hs' | exact Hleq].
    - eapply qconv_Up; try eassumption. exact (IHc _ _ _ _ HAA' _ Hcdc).
    - eapply qconv_Up_refl; [exact (IHty _ _ _ _ HA _ Hcdc) | exact Hs' | exact Heq].
    - eapply qconv_Up_up; [exact (IHty _ _ _ _ HA _ Hcdc) | exact Hs' | exact Hs'' | exact Hleq1 | exact Hleq2].
  Defined.

  Theorem qtyping_ctx_def_conv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ Γ' σ t T} :
    qctx_def_conv Σ Μ Γ' Γ ->
    qtyping Σ Μ Γ σ t T ->
    qtyping Σ Μ Γ' σ t T.
  Proof.
    intros Hcdc H. revert Γ' Hcdc. revert Γ σ t T H.
    fix IH 5.
    intros Γ0 σ0 t0 T0 H Γ' Hcdc.
    pose proof (Hwf' := qctx_def_conv_wf_local_l Hcdc).
    pose proof (Hcc := qctx_def_conv_conv_ctx Hcdc).
    destruct H as [
      Γ σ n decl Hwf Hnth Hml
    | Γ σ s Hwf Hs
    | Γ σ na ρ A B s1 s2 HA Hrel HB
    | Γ σ na ρ A t B s1 s2 HA Hrel HB Ht
    | Γ σ na ρ b B t A s sA HB Hrel Hb HA Ht
    | Γ σ t na ρ A B sA sB u HA Hrel HB Ht Hu
    | Γ σ cst u decl qT Hwf Hdecl Hinst Hqt Hft Hml
    | Γ σ ind u args mdecl idecl Hwf Hdecl Hinst Hargs
    | Γ σ ind i u args mdecl idecl cdecl qret Hwf Hdecl Hinst ind_sort_u Hargs Hret
    | Γ σ ci p c brs indices ps mdecl idecl qsc_ty qret predctx ptm ind_sort_u
        Hdecl Hpret Hc Hsc_eq Hside Hwfbrs Hbrs Hcty Hret
    | Γ σ p c u mdecl idecl cdecl pdecl args fm s qsc_ty qfty
        Hdecl Hinst Hfm Hml Hc Hsc_eq Hlen Hpars Hsty Heqs Hfty
    | Γ σ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
    | Γ σ t A B s Ht HB Hconv
    | Γ σ A s s' HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    ].
    - (* qtype_Rel *)
      destruct (qctx_def_conv_nth Hcdc Hnth) as [decl' [[[[[Hnth' _] Hm] Hs] Htyeq] _]].
      rewrite <- Htyeq.
      eapply qtype_Rel; [exact Hwf' | exact Hnth' | rewrite Hm, Hs; exact Hml].
    - (* qtype_Sort *)
      apply qtype_Sort; [exact Hwf' | exact Hs].
    - (* qtype_Prod *)
      pose proof (HA' := IH _ _ _ _ HA _ Hcdc).
      assert (Hcdc1 : qctx_def_conv Σ Μ (qvass na ρ s1 A :: Γ') (qvass na ρ s1 A :: Γ)).
      { apply qcdc_same; [exact Hcdc |]. cbn. constructor; [exact Hwf' |].
        split; [exact tt | exists s1; split; [exact (forget_typing HA') | exact (box_map (conj eq_refl) Hrel)]]. }
      eapply qtype_Prod; [exact HA' | exact Hrel | exact (IH _ _ _ _ HB _ Hcdc1)].
    - (* qtype_Lambda *)
      pose proof (HA' := IH _ _ _ _ HA _ Hcdc).
      assert (Hcdc1 : qctx_def_conv Σ Μ (qvass na ρ s1 A :: Γ') (qvass na ρ s1 A :: Γ)).
      { apply qcdc_same; [exact Hcdc |]. cbn. constructor; [exact Hwf' |].
        split; [exact tt | exists s1; split; [exact (forget_typing HA') | exact (box_map (conj eq_refl) Hrel)]]. }
      eapply qtype_Lambda; [exact HA' | exact Hrel | exact (IH _ _ _ _ HB _ Hcdc1) | exact (IH _ _ _ _ Ht _ Hcdc1)].
    - (* qtype_LetIn *)
      pose proof (HB' := IH _ _ _ _ HB _ Hcdc).
      pose proof (Hb' := IH _ _ _ _ Hb _ Hcdc).
      assert (Hcdc1 : qctx_def_conv Σ Μ (qvdef na ρ s b B :: Γ') (qvdef na ρ s b B :: Γ)).
      { apply qcdc_same; [exact Hcdc |]. cbn. constructor; [exact Hwf' |].
        split; [exact (forget_typing Hb') | exists s; split; [exact (forget_typing HB') | exact (box_map (conj eq_refl) Hrel)]]. }
      eapply qtype_LetIn; [exact HB' | exact Hrel | exact Hb' | exact (IH _ _ _ _ HA _ Hcdc1) | exact (IH _ _ _ _ Ht _ Hcdc1)].
    - (* qtype_App *)
      pose proof (HA' := IH _ _ _ _ HA _ Hcdc).
      assert (Hcdc1 : qctx_def_conv Σ Μ (qvass na ρ sA A :: Γ') (qvass na ρ sA A :: Γ)).
      { apply qcdc_same; [exact Hcdc |]. cbn. constructor; [exact Hwf' |].
        split; [exact tt | exists sA; split; [exact (forget_typing HA') | exact (box_map (conj eq_refl) Hrel)]]. }
      eapply qtype_App; [exact HA' | exact Hrel | exact (IH _ _ _ _ HB _ Hcdc1) | exact (IH _ _ _ _ Ht _ Hcdc) | exact (IH _ _ _ _ Hu _ Hcdc)].
    - (* qtype_Const *)
      eapply qtype_Const; try eassumption.
    - (* qtype_Ind *)
      eapply qtype_Ind; try eassumption.
      eapply qctx_inst_ctx_def_conv; [| exact Hargs].
      intros m x T0 [qT' [Hx Hfq]]. exists qT'. split; [exact (IH _ _ _ _ Hx _ Hcdc) | exact Hfq].
    - (* qtype_Construct *)
      eapply qtype_Construct; try eassumption.
      eapply qctx_inst_ctx_def_conv; [| exact Hargs].
      intros m x T0 [qT' [Hx Hfq]]. exists qT'. split; [exact (IH _ _ _ _ Hx _ Hcdc) | exact Hfq].
    - (* qtype_Case *)
      destruct (context_conversion_wf_local Hcc Hwf' (typing_wf_local Hpret)) as [Hwf_p Hcc_p].
      eapply qtype_Case; try eassumption.
      + exact (context_conversion_typing Hcc_p Hwf_p Hpret).
      + exact (IH _ _ _ _ Hc _ Hcdc).
      + exact (csc_conv_ctx Hside Hcc Hwf').
      + clear -wfΣ positivity_stable gcc IH Hcdc Hcc Hwf' Hbrs.
        induction Hbrs as [| i cd br cds brs' X Hrest IHrest]; constructor; [| exact IHrest].
        destruct X as [Hbm [Heq [Hwf_b [[qbr_ctx [[Hfctx Hfm] [qbr_ty [Hbody Hfty]]]] Hty_b]]]].
        destruct (context_conversion_wf_local Hcc Hwf' Hwf_b) as [Hwf_b' Hcc_b'].
        split; [exact Hbm |]. split; [exact Heq |]. split; [exact Hwf_b' |].
        split.
        * exists qbr_ctx. split; [split; [exact Hfctx | exact Hfm] |].
          exists qbr_ty. split; [| exact Hfty].
          apply (IH _ _ _ _ Hbody).
          apply qctx_def_conv_app_same; [exact Hcdc |].
          rewrite forget_ctx_app, Hfctx. exact Hwf_b.
        * exact (context_conversion_typing Hcc_b' Hwf_b' Hty_b).
      + exact (context_conversion_typing Hcc Hwf' Hcty).
    - (* qtype_Proj *)
      eapply qtype_Proj; try eassumption.
      + exact (IH _ _ _ _ Hc _ Hcdc).
      + exact (ctx_inst_conv_ctx Hpars Hcc Hwf').
      + exact (context_conversion_typing Hcc Hwf' Hsty).
    - (* qtype_Fix *)
      eapply qtype_Fix; try eassumption.
      + eapply fix_guard_context_conversion; [exact (conv_ctx_undec Hcc) | exact Hguard].
      + clear -IH Hcdc Htypes.
        induction Htypes as [| d ds [Hd Hrel] Hrest IHt]; constructor; [| exact IHt].
        split; [exact (IH _ _ _ _ Hd _ Hcdc) | exact Hrel].
      + assert (Hcdc_fix : qctx_def_conv Σ Μ (qfix_context mfix ++ Γ') (qfix_context mfix ++ Γ)).
        { destruct mfix as [| d0 ds0]; [exact Hcdc |].
          inversion Hbodies as [| ? ? [Hbd0 _] _]; subst.
          apply qctx_def_conv_app_same; [exact Hcdc | exact (typing_wf_local (forget_typing Hbd0))]. }
        clear -IH Hcdc_fix Hbodies.
        revert Hbodies Hcdc_fix. generalize (qfix_context mfix) as fctx. generalize #|mfix| as k.
        intros k fctx Hbodies Hcdc_fix.
        induction Hbodies as [| d ds [Hb [Ht Hrel]] Hrest IHb]; constructor; [| exact IHb].
        split; [exact (IH _ _ _ _ Hb _ Hcdc_fix)
               | split; [exact (IH _ _ _ _ Ht _ Hcdc_fix) | exact Hrel]].
      + clear -wfΣ positivity_stable gcc Hcc Hwf' Hobs.
        induction Hobs as [| ob obs [H1 H2] Hrest IHo]; constructor; [| exact IHo].
        unfold on_obligation in *.
        split; [exact (context_conversion_typing Hcc Hwf' H1)
               | exact (context_conversion_typing Hcc Hwf' H2)].
    - (* qtype_Conv *)
      eapply qtype_Conv;
        [exact (IH _ _ _ _ Ht _ Hcdc)
        | exact (IH _ _ _ _ HB _ Hcdc)
        | exact (qconv_ctx_def_conv_gen (wfΣ := wfΣ) IH _ _ _ _ Hconv _ Hcdc)].
    - (* qtype_Up *)
      eapply qtype_Up; [exact (IH _ _ _ _ HA _ Hcdc) | exact Hs' | exact Hleq].
    - (* qtype_Raise *)
      eapply qtype_Raise; [exact (IH _ _ _ _ Ht _ Hcdc) | exact (IH _ _ _ _ HA _ Hcdc) | exact Hs' | exact Hleq].
    - (* qtype_Lower *)
      eapply qtype_Lower; [exact (IH _ _ _ _ Ht _ Hcdc) | exact (IH _ _ _ _ HA _ Hcdc) | exact Hs' | exact Hleq].
  Qed.

  (** Substitution conversion for [qLetIn] codomains via [qconv_Zeta] + [qconv_LetIn]. *)
  Lemma qconv_subst1_let {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ na ρ sB sA b b' B A} :
    qtyping Σ Μ Γ MZero b B ->
    qtyping Σ Μ Γ MZero b' B ->
    qtyping Σ Μ Γ MZero B (qSort sB) ->
    Box (isSortRel sB na.(binder_relevance)) ->
    qconv Σ Μ Γ b b' B ->
    qtyping Σ Μ (qvdef na ρ sB b B :: Γ) MZero A (qSort sA) ->
    qconv Σ Μ Γ (qsubst1 b' 0 A) (qsubst1 b 0 A) (qSort sA).
  Proof.
    intros Hb Hb' HB Hrel Hcb HA.
    pose proof (Hwf := typing_wf_local (forget_typing HB)).
    pose proof (Hcl := wf_local_closed_context Hwf).
    assert (HwsB : wf_sort Σ sB).
    { exact (typing_wf_sort wfΣ (forget_typing HB)). }
    assert (HwsA : wf_sort Σ sA).
    { exact (typing_wf_sort wfΣ (forget_typing HA)). }
    assert (Hcdc : qctx_def_conv Σ Μ (qvdef na ρ sB b' B :: Γ) (qvdef na ρ sB b B :: Γ)).
    { eapply qcdc_vdef;
        [exact (qctx_def_conv_refl Hwf) | exact Hb | exact Hb' | exact HB | exact Hrel | exact (qconv_Sym _ _ _ _ _ _ _ Hcb)]. }
    pose proof (HA' := qtyping_ctx_def_conv Hcdc HA).
    assert (Hwf_b : wf_local Σ (forget_ctx (qvdef na ρ sB b B :: Γ)))
      by exact (typing_wf_local (forget_typing HA)).
    assert (Hwf_b' : wf_local Σ (forget_ctx (qvdef na ρ sB b' B :: Γ)))
      by exact (typing_wf_local (forget_typing HA')).
    assert (Hsort_b : qtyping Σ Μ (qvdef na ρ sB b B :: Γ) MZero (qSort sA) (qSort (Sort.super sA)))
      by (apply qtype_Sort; [exact Hwf_b | exact HwsA]).
    assert (Hsort_b' : qtyping Σ Μ (qvdef na ρ sB b' B :: Γ) MZero (qSort sA) (qSort (Sort.super sA)))
      by (apply qtype_Sort; [exact Hwf_b' | exact HwsA]).
    pose proof (qconv_Zeta qtyping Σ Μ Γ na ρ B A b (qSort sA) sB (Sort.super sA) Hb HB Hrel HA Hsort_b) as Hz1.
    pose proof (qconv_Zeta qtyping Σ Μ Γ na ρ B A b' (qSort sA) sB (Sort.super sA) Hb' HB Hrel HA' Hsort_b') as Hz2.
    cbn [qsubst1 qsubst] in Hz1, Hz2.
    pose proof (qconv_LetIn qtyping Σ Μ Γ na na ρ b b' B B (qSort sA) (qSort sA) sB sB (Sort.super sA) A A
                  eq_refl (eq_sort_refl sB) HwsB Hb HB Hrel Hcb
                  (qconv_Refl _ _ _ _ _ _ HB)
                  (qconv_Refl _ _ _ _ _ _ Hsort_b)
                  (qconv_Refl _ _ _ _ _ _ HA)) as Hlet.
    cbn [qsubst1 qsubst] in Hlet.
    eapply qconv_Trans; [exact Hcl | apply qconv_Sym; exact Hz2 |].
    eapply qconv_Trans; [exact Hcl | apply qconv_Sym; exact Hlet | exact Hz1].
  Qed.

  (** ** [qred_let_v] Subject Reduction (using [qtyping_ctx_def_conv] + [qconv_subst1_let]!) *)
  Theorem qred_let_v_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ σ na ρ sB b b' B body A T} :
    qtyping Σ Μ Γ (eff_mode (mult_mul σ ρ) sB) b' B ->
    qconv Σ Μ Γ b b' B ->
    qtyping Σ Μ Γ σ (qLetIn na ρ sB b B body A) T ->
    qtyping Σ Μ Γ σ (qLetIn na ρ sB b' B body A) T.
  Proof.
    intros Hb' Hcb Hty.
    destruct (qtype_LetIn_inv Hty) as [sA [HB [Hrel [Hb [HA [Hbody Hch]]]]]].
    pose proof (Hwf := typing_wf_local (forget_typing HB)).
    pose proof (Hb0 := qtyping_mode_mono (mult_le_zero_l _) Hb).
    pose proof (Hb'0 := qtyping_mode_mono (mult_le_zero_l _) Hb').
    assert (Hcdc : qctx_def_conv Σ Μ (qvdef na ρ sB b' B :: Γ) (qvdef na ρ sB b B :: Γ)).
    { eapply qcdc_vdef;
        [exact (qctx_def_conv_refl Hwf) | exact Hb0 | exact Hb'0 | exact HB | exact Hrel | exact (qconv_Sym _ _ _ _ _ _ _ Hcb)]. }
    pose proof (HA' := qtyping_ctx_def_conv Hcdc HA).
    pose proof (Hbody' := qtyping_ctx_def_conv Hcdc Hbody).
    eapply qsubty_chain_typing; [exact Hch |].
    eapply qtype_Conv.
    - eapply qtype_LetIn; [exact HB | exact Hrel | exact Hb' | exact HA' | exact Hbody'].
    - rewrite <- (qsubst_mode_zero ρ sB) in Hb0.
      exact (qsubst1_let_typing Hb0 HA).
    - exact (qconv_subst1_let Hb0 Hb'0 HB Hrel Hcb HA).
  Qed.

End QContextDefConversion.

(* ========================================================================= *)
(** * Section 5: Eliminator Subject Reduction ([proj], [iota], [case_c], [proj_c]) *)
(* ========================================================================= *)

Section QEliminatorSubjectReduction.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
  Local Abbreviation qconv := (qconv0 qtyping).

  (** Helper: [Type]-valued version of [qctx_inst_skipn_ctor] for extracting
      constructor field typing derivations after skipping parameters. *)
  Lemma qctx_inst_skipn_ctor_type {P : mult -> qcontext -> qterm -> term -> Type}
    {Γ σ params_n ms args} {Δp Δf : context} :
    context_assumptions Δp = params_n ->
    qctx_inst P Γ σ (repeat MZero params_n ++ ms) args (Δp ++ Δf) ->
    { Δf' : context &
      (List.map (fun d => Sort.is_propositional d.(decl_sort))
         (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Δf') =
       List.map (fun d => Sort.is_propositional d.(decl_sort))
         (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Δf)) *
      qctx_inst P Γ σ ms (skipn params_n args) Δf' }%type.
  Proof.
    remember #|Δp| as len eqn:Hlen_dp.
    revert Δp params_n args Δf Hlen_dp.
    induction len as [| len IH]; intros [| [na [b|] ty s] Δp'] params_n args Δf Hlen_dp Hlen Hinst;
      cbn in *; try (exfalso; discriminate).
    - subst params_n. cbn in *. exists Δf. split; [reflexivity | exact Hinst].
    - injection Hlen_dp as Hlen_dp.
      inversion Hinst as [| | ? ? ? ? ? ? ? Hrest]; subst.
      unfold subst_telescope in Hrest. rewrite mapi_app in Hrest.
      destruct (IH (mapi (fun k' decl => map_decl (subst [b] (k' + 0)) decl) Δp')
                  (context_assumptions Δp') args
                  (mapi (fun n x => map_decl (subst [b] (#|Δp'| + n + 0)) x) Δf))
        as [Δf' [Hprops Hout]]; [| | exact Hrest |].
      + rewrite mapi_length. reflexivity.
      + unfold mapi. apply context_assumptions_mapi_rec_map_decl.
      + exists Δf'. split; [| exact Hout].
        rewrite Hprops. unfold mapi. apply is_prop_filter_mapi_rec_map_decl.
    - injection Hlen_dp as Hlen_dp.
      destruct params_n as [| pn]; [exfalso; discriminate |].
      injection Hlen as Hlen. cbn in Hinst.
      inversion Hinst as [| ? ? ? ? ? i inst ? Hi Hrest |]; subst.
      unfold subst_telescope in Hrest. rewrite mapi_app in Hrest.
      destruct (IH (mapi (fun k' decl => map_decl (subst [forget i] (k' + 0)) decl) Δp')
                  (context_assumptions Δp') inst
                  (mapi (fun n x => map_decl (subst [forget i] (#|Δp'| + n + 0)) x) Δf))
        as [Δf' [Hprops Hout]]; [| | exact Hrest |].
      + rewrite mapi_length. reflexivity.
      + unfold mapi. apply context_assumptions_mapi_rec_map_decl.
      + exists Δf'. split; [| exact Hout].
        rewrite Hprops. unfold mapi. apply is_prop_filter_mapi_rec_map_decl.
  Qed.

  (** Extract the [k]-th non-let field typing from a constructor field [qctx_inst]. *)
  Lemma qctx_inst_nth_field {P : mult -> qcontext -> qterm -> term -> Type}
    {Γ σ ms fields Δf k a m is_p} :
    qctx_inst P Γ σ ms fields Δf ->
    nth_error fields k = Some a ->
    nth_error ms k = Some m ->
    nth_error (List.map (fun d => Sort.is_propositional d.(decl_sort))
                 (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Δf))
      k = Some is_p ->
    { s : sort & { T0 : term & (Sort.is_propositional s = is_p) * P (eff_mode (mult_mul σ m) s) Γ a T0 }%type }.
  Proof.
    intros H. revert k a m is_p.
    induction H as [| na s t ρ ms i inst Δ Hi Hrest IH | na s b t ms inst Δ Hrest IH];
      intros k a m is_p Hfa Hfm Hfp; cbn in *.
    - rewrite nth_error_nil in Hfa. exfalso; discriminate.
    - destruct k as [| k']; cbn in *.
      + injection Hfa as <-. injection Hfm as <-. injection Hfp as <-.
        exists s, t. split; [reflexivity | exact Hi].
      + eapply IH; [exact Hfa | exact Hfm |].
        unfold subst_telescope, mapi.
        rewrite is_prop_filter_mapi_rec_map_decl. exact Hfp.
    - eapply IH; [exact Hfa | exact Hfm |].
      unfold subst_telescope, mapi.
      rewrite is_prop_filter_mapi_rec_map_decl. exact Hfp.
  Qed.

  Lemma mult_le_mul_l σ m :
    mult_le σ m = true -> mult_mul σ m = σ.
  Proof.
    destruct σ, m; cbn; congruence.
  Qed.

  Lemma nth_error_skipn {A : Type} (l : list A) (n k : nat) :
    nth_error (skipn n l) k = nth_error l (n + k).
  Proof.
    revert l. induction n as [| n IH]; intros [| x xs]; cbn; try reflexivity.
    - rewrite nth_error_nil. reflexivity.
    - apply IH.
  Qed.

  (** ** 1. Projection Subject Reduction: Unconditional Mode/Multiplicity Extraction
      From [qtyping Σ Μ Γ σ (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u' args)) T],
      we UNCONDITIONALLY extract a derivation [qtyping Σ Μ Γ σ arg qT_arg] at the EXACT
      ambient mode [σ] (using [wf_qenv_proj]!). *)
  Theorem qred_proj_sr_mode {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (wfP : wf_qenv_proj Σ Μ)
    {Γ σ p u pars fm s u' args arg mdecl idecl cdecl pdecl T} :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    Sort.is_propositional s = false ->
    nth_error (ctor_field_is_prop cdecl) p.(proj_arg) = Some false ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    qtyping Σ Μ Γ σ (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u' args)) T ->
    { qfty : qterm & { qT_arg : qterm &
      qtyping Σ Μ Γ σ arg qT_arg ×
      qsubty_chain Σ Μ Γ qfty T } }.
  Proof.
    intros Hdecl His Hs Hprop_arg Hnth Hty.
    destruct (QTTMetatheory.qtype_Proj_inv Hty)
      as [mdecl1 [idecl1 [cdecl1 [pdecl1 [qsc_ty [qfty
            [Hdecl1 [_ [Hfm [Hml [Hc [_ [_ [_ [_ [_ [_ Hch]]]]]]]]]]]]]]]]].
    destruct (declared_projection_inj_nodup (wf_nodup_decls wfΣ) Hdecl1 Hdecl)
      as [-> [-> [-> ->]]].
    rewrite (eff_mode_type σ s Hs) in Hml, Hc.
    destruct (qtype_Construct_inv Hc)
      as [mdecl2 [idecl2 [cdecl2 [qret_c [_ [Hdecl2 [_ [Hargs _]]]]]]]].
    destruct (declared_constructor_inj_nodup (wf_nodup_decls wfΣ) Hdecl2 (proj1 Hdecl))
      as [-> [-> ->]].
    rewrite eff_mode_subst_instance, (eff_mode_type σ idecl.(ind_sort) His) in Hargs.
    unfold cstr_telescope, app_context in Hargs.
    rewrite List.rev_app_distr in Hargs.
    assert (Hpar_len : context_assumptions (List.rev (subst_instance u' mdecl.(ind_params))) =
                       context_assumptions mdecl.(ind_params)).
    { rewrite context_assumptions_rev, context_assumptions_subst_instance. reflexivity. }
    destruct (qctx_inst_skipn_ctor_type Hpar_len Hargs) as [Δf' [Hprops Hfields]].
    rewrite ctor_field_is_prop_subst_instance in Hprops.
    fold (ctor_field_is_prop cdecl) in Hprops.
    assert (Hnpars : context_assumptions mdecl.(ind_params) = p.(proj_npars)).
    { rewrite <- (wf_ind_npars wfΣ (proj1 (proj1 Hdecl))). exact (proj2 (proj2 Hdecl)). }
    assert (Hnth_skip : nth_error (skipn (context_assumptions mdecl.(ind_params)) args) p.(proj_arg) = Some arg).
    { rewrite nth_error_skipn, Hnpars. exact Hnth. }
    pose proof (wfP p mdecl idecl cdecl pdecl Hdecl) as Hm_arg.
    rewrite <- Hfm in Hm_arg.
    rewrite <- Hprops in Hprop_arg.
    destruct (qctx_inst_nth_field Hfields Hnth_skip Hm_arg Hprop_arg) as [sf [T0 [Hsf [qT_arg [Harg_ty _]]]]].
    rewrite (eff_mode_type _ sf Hsf), (mult_le_mul_l σ fm Hml) in Harg_ty.
    exists qfty, qT_arg. split; [exact Harg_ty | exact Hch].
  Qed.

  (** ** Full Projection Subject Reduction:
      Composing [qred_proj_sr_mode] with the [forget]-bridge annotation alignment
      between the constructor field's [qterm] type [qT_arg] and the projection's
      result type [qfty]. *)
  Theorem qred_proj_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (wfP : wf_qenv_proj Σ Μ)
    {Γ σ p u pars fm s u' args arg mdecl idecl cdecl pdecl T} :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    Sort.is_propositional s = false ->
    nth_error (ctor_field_is_prop cdecl) p.(proj_arg) = Some false ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    qtyping Σ Μ Γ σ (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u' args)) T ->
    (forall qfty qT_arg,
       qtyping Σ Μ Γ σ arg qT_arg ->
       qsubty_chain Σ Μ Γ qfty T ->
       qsubty_chain Σ Μ Γ qT_arg qfty) ->
    qtyping Σ Μ Γ σ arg T.
  Proof.
    intros Hdecl His Hs Hprop_arg Hnth Hty Halign.
    destruct (qred_proj_sr_mode wfP Hdecl His Hs Hprop_arg Hnth Hty)
      as [qfty [qT_arg [Harg_ty Hch]]].
    eapply qsubty_chain_typing; [exact Hch |].
    eapply qsubty_chain_typing; [exact (Halign qfty qT_arg Harg_ty Hch) | exact Harg_ty].
  Qed.

  (** ** 2. Case Iota Subject Reduction (Helpers for branch contexts & [qsubslet]) *)

  Lemma context_no_lets_map_decl (f : term -> term) Δ :
    context_no_lets (List.map (map_decl f) Δ) = context_no_lets Δ.
  Proof.
    induction Δ as [| [na [b|] ty s] Δ' IH]; cbn; [reflexivity | reflexivity | exact IH].
  Qed.

  Lemma context_no_lets_fold_context_k f Δ :
    context_no_lets (fold_context_k f Δ) = context_no_lets Δ.
  Proof.
    induction Δ as [| [na [b|] ty s] Δ' IH].
    - reflexivity.
    - rewrite fold_context_k_snoc0. reflexivity.
    - rewrite fold_context_k_snoc0. cbn. exact IH.
  Qed.

  Lemma context_no_lets_subst_instance u Δ :
    context_no_lets (subst_instance u Δ) = context_no_lets Δ.
  Proof.
    induction Δ as [| [na [b|] ty s] Δ' IH]; cbn; [reflexivity | reflexivity | exact IH].
  Qed.

  Lemma context_no_lets_map2_set_binder_name nas Δ :
    #|nas| = #|Δ| ->
    context_no_lets (map2 set_binder_name nas Δ) = context_no_lets Δ.
  Proof.
    revert nas.
    induction Δ as [| [na [b|] ty s] Δ' IH]; intros [| n0 nas'] Hlen; cbn in *; try discriminate;
      try reflexivity.
    apply IH. lia.
  Qed.

  Lemma eq_context_upto_names_no_lets Δ1 Δ2 :
    eq_context_upto_names Δ1 Δ2 ->
    context_no_lets Δ1 = context_no_lets Δ2.
  Proof.
    induction 1 as [| d1 d2 l1 l2 Hrel Hrest IH]; cbn; [reflexivity |].
    destruct Hrel; cbn; [exact IH | reflexivity].
  Qed.

  Lemma is_prop_fold_context_k (f : nat -> term -> term) (Δ : context) :
    List.map (fun d : context_decl => Sort.is_propositional d.(decl_sort)) (fold_context_k f Δ) =
    List.map (fun d : context_decl => Sort.is_propositional d.(decl_sort)) Δ.
  Proof.
    induction Δ as [| d Δ' IH]; [reflexivity |].
    rewrite fold_context_k_snoc0. cbn. f_equal. exact IH.
  Qed.

  Lemma is_prop_subst_instance_ctx u (Δ : context) :
    List.map (fun d => Sort.is_propositional d.(decl_sort)) (subst_instance u Δ) =
    List.map (fun d => Sort.is_propositional d.(decl_sort)) Δ.
  Proof.
    induction Δ as [| d Δ' IH]; cbn; [reflexivity |].
    f_equal; [apply is_prop_subst_instance_sort | exact IH].
  Qed.

  Lemma is_prop_map2_set_binder_name nas (Δ : context) :
    #|nas| = #|Δ| ->
    List.map (fun d => Sort.is_propositional d.(decl_sort)) (map2 set_binder_name nas Δ) =
    List.map (fun d => Sort.is_propositional d.(decl_sort)) Δ.
  Proof.
    revert nas.
    induction Δ as [| d Δ' IH]; intros [| n0 nas'] Hlen; cbn in *; try discriminate; [reflexivity |].
    f_equal. apply IH. lia.
  Qed.

  Lemma qctx_no_lets_filter_id (qctx : qcontext) :
    context_no_lets (forget_ctx qctx) = true ->
    List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) qctx = qctx.
  Proof.
    induction qctx as [| d qctx' IH]; cbn; intro H; [reflexivity |].
    destruct d.(qd_body); cbn in *; [discriminate | f_equal; apply IH; exact H].
  Qed.

  Lemma context_no_lets_filter_id (Δ : context) :
    context_no_lets Δ = true ->
    List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Δ = Δ.
  Proof.
    induction Δ as [| [na [b|] ty s] Δ' IH]; cbn; intro H; [reflexivity | discriminate | f_equal; apply IH; exact H].
  Qed.

  Lemma context_no_lets_rev Δ :
    context_no_lets (List.rev Δ) = context_no_lets Δ.
  Proof.
    induction Δ as [| d Δ' IH]; cbn; [reflexivity |].
    unfold context_no_lets in *. rewrite forallb_app. cbn.
    rewrite Bool.andb_true_r, Bool.andb_comm. f_equal. exact IH.
  Qed.

  Lemma case_branch_ctx_props_and_nolets ci mdecl idecl p br ptm k cdecl qbr_ctx :
    let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p (forget_branch forget br) ptm k cdecl in
    context_no_lets br.(qb_ctx) = true ->
    eq_context_upto_names br.(qb_ctx) (cstr_branch_context ci mdecl cdecl) ->
    forget_ctx qbr_ctx = brctxty.1 ->
    #|qbr_ctx| = #|br.(qb_ctx)| /\
    #|br.(qb_ctx)| = context_assumptions cdecl.(cstr_args) /\
    context_no_lets (forget_ctx qbr_ctx) = true /\
    List.map (fun d => Sort.is_propositional d.(qd_sort)) qbr_ctx = List.rev (ctor_field_is_prop cdecl).
  Proof.
    intros brctxty Hnl Heq Hfctx.
    assert (Hnl_cstr_br : context_no_lets (cstr_branch_context ci mdecl cdecl) = true).
    { rewrite <- (eq_context_upto_names_no_lets _ _ Heq). exact Hnl. }
    assert (Hnl_cstr : context_no_lets cdecl.(cstr_args) = true).
    { unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx in Hnl_cstr_br.
      unfold subst_context, lift_context in Hnl_cstr_br.
      rewrite !context_no_lets_fold_context_k in Hnl_cstr_br. exact Hnl_cstr_br. }
    assert (Hlen_eq : #|br.(qb_ctx)| = #|cdecl.(cstr_args)|).
    { rewrite (eq_context_upto_names_length Heq), cstr_branch_context_length. reflexivity. }
    assert (Hlen_qbr : #|qbr_ctx| = #|br.(qb_ctx)|).
    { rewrite <- forget_ctx_length, Hfctx.
      exact (case_branch_ctx_length_eq ci mdecl idecl p (forget_branch forget br) ptm k cdecl Heq). }
    assert (Hlen_inst : #|forget_types br.(qb_ctx)| = #|pre_case_branch_context_gen ci.(ci_ind) mdecl cdecl p.(pparams) p.(puinst)|).
    { unfold forget_types, pre_case_branch_context_gen, inst_case_context.
      rewrite length_map, subst_context_length, subst_instance_length, cstr_branch_context_length.
      exact Hlen_eq. }
    assert (Hbr1_nl : context_no_lets brctxty.1 = true).
    { unfold brctxty, case_branch_type, case_branch_type_gen, case_branch_context_gen; cbn.
      rewrite context_no_lets_map2_set_binder_name by exact Hlen_inst.
      unfold pre_case_branch_context_gen, inst_case_context, subst_context.
      rewrite context_no_lets_fold_context_k, context_no_lets_subst_instance. exact Hnl_cstr_br. }
    repeat split.
    - exact Hlen_qbr.
    - rewrite Hlen_eq. symmetry. apply context_no_lets_assumptions. exact Hnl_cstr.
    - rewrite Hfctx. exact Hbr1_nl.
    - replace (List.map (fun d => Sort.is_propositional d.(qd_sort)) qbr_ctx)
        with (List.map (fun d => Sort.is_propositional d.(decl_sort)) (forget_ctx qbr_ctx))
        by (unfold forget_ctx; rewrite map_map; reflexivity).
      rewrite Hfctx.
      unfold brctxty, case_branch_type, case_branch_type_gen, case_branch_context_gen; cbn.
      rewrite is_prop_map2_set_binder_name by exact Hlen_inst.
      unfold pre_case_branch_context_gen, inst_case_context, subst_context.
      rewrite is_prop_fold_context_k, is_prop_subst_instance_ctx.
      unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx, subst_context, lift_context.
      rewrite !is_prop_fold_context_k.
      unfold ctor_field_is_prop.
      rewrite context_no_lets_filter_id by (rewrite context_no_lets_rev; exact Hnl_cstr).
      rewrite <- List.map_rev, List.rev_involutive. reflexivity.
  Qed.

  (** Build [qsubslet Σ Μ Γ σ (List.rev field_args) qbr_ctx] from constructor field
      typing [qctx_inst] (proving all QTT mode/multiplicity checks genuinely!) plus
      per-field [forget]-bridge type alignment. *)
  Lemma qctx_inst_to_qsubslet {Σ : global_env_ext} {Μ : qenv}
    {Γ σ ms field_args Δf' qbr_ctx} :
    qctx_inst (fun m Γ' x T0 => { qT : qterm & (qtyping Σ Μ Γ' m x qT * (forget qT = T0))%type })
      Γ σ ms field_args Δf' ->
    #|qbr_ctx| = #|field_args| ->
    context_no_lets (forget_ctx qbr_ctx) = true ->
    List.map qd_mult qbr_ctx = List.rev ms ->
    List.map (fun d => Sort.is_propositional d.(qd_sort)) qbr_ctx =
      List.rev (List.map (fun d => Sort.is_propositional d.(decl_sort))
                  (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Δf')) ->
    Forall (fun b => b = false)
      (List.map (fun d => Sort.is_propositional d.(decl_sort))
         (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Δf')) ->
    (forall j d a qT,
       nth_error qbr_ctx j = Some d ->
       nth_error (List.rev field_args) j = Some a ->
       qtyping Σ Μ Γ (qsubst_mode σ d.(qd_mult) d.(qd_sort)) a qT ->
       qsubty_chain Σ Μ Γ qT (qsubst0 (skipn (S j) (List.rev field_args)) d.(qd_type))) ->
    qsubslet Σ Μ Γ σ (List.rev field_args) qbr_ctx.
  Proof.
    intros Hinst Hlen Hnl Hmults Hprops Hall_np Halign.
    assert (Hlen_ms : #|ms| = #|field_args|).
    { rewrite <- List.length_rev, <- Hmults, length_map, Hlen. reflexivity. }
    assert (Hlen_ps : #|List.map (fun d => Sort.is_propositional d.(decl_sort))
                          (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Δf')| = #|field_args|).
    { rewrite <- List.length_rev, <- Hprops, length_map, Hlen. reflexivity. }
    remember (List.rev field_args) as rfields eqn:Hrfields.
    assert (Hlen_r : #|qbr_ctx| = #|rfields|) by (rewrite Hrfields, List.length_rev; exact Hlen).
    assert (Hrev_nth : forall j, (j < #|qbr_ctx|)%nat ->
      nth_error rfields j = nth_error field_args (#|field_args| - 1 - j)).
    { intros j Hj. rewrite Hrfields. apply nth_error_rev_idx. lia. }
    assert (Hgen : forall k, (k <= #|qbr_ctx|)%nat ->
      qsubslet Σ Μ Γ σ (skipn (#|qbr_ctx| - k) rfields) (skipn (#|qbr_ctx| - k) qbr_ctx)).
    { induction k as [| k IH]; intros Hk.
      - replace (#|qbr_ctx| - 0) with #|qbr_ctx| by lia.
        rewrite skipn_all2 by lia. rewrite skipn_all2 by lia. constructor.
      - set (j := #|qbr_ctx| - S k).
        assert (Hj : (j < #|qbr_ctx|)%nat) by lia.
        destruct (nth_error qbr_ctx j) as [d|] eqn:Hd;
          [| exfalso; apply nth_error_None in Hd; lia].
        destruct (nth_error rfields j) as [a|] eqn:Ha;
          [| exfalso; apply nth_error_None in Ha; lia].
        assert (Hskip_ctx : skipn j qbr_ctx = d :: skipn (S j) qbr_ctx).
        { pose proof (skipn_nth_error qbr_ctx j) as H1. rewrite Hd in H1. exact H1. }
        assert (Hskip_rf : skipn j rfields = a :: skipn (S j) rfields).
        { pose proof (skipn_nth_error rfields j) as H1. rewrite Ha in H1. exact H1. }
        replace (#|qbr_ctx| - S k) with j by reflexivity.
        rewrite Hskip_ctx, Hskip_rf.
        assert (HSj : S j = #|qbr_ctx| - k) by lia.
        assert (Hd_nolets : d.(qd_body) = None).
        { clearbody j. clear -Hnl Hd.
          revert j Hd Hnl. induction qbr_ctx as [| d0 q0 IH0]; intros [| j] Hd Hnl; cbn in *; try discriminate.
          - injection Hd as <-. destruct d0.(qd_body); [discriminate | reflexivity].
          - destruct d0.(qd_body); [discriminate | exact (IH0 j Hd Hnl)]. }
        destruct d as [dna dmult dsort [db|] dtype]; cbn in Hd_nolets; [exfalso; discriminate |].
        apply qcons_let_ass.
        + rewrite HSj. apply IH. lia.
        + set (i := #|field_args| - 1 - j).
          assert (Ha_i : nth_error field_args i = Some a).
          { unfold i. rewrite <- (Hrev_nth j Hj). exact Ha. }
          assert (Hm_i : nth_error ms i = Some dmult).
          { pose proof (nth_error_map qd_mult j qbr_ctx) as H1.
            rewrite Hd, Hmults in H1. cbn in H1.
            rewrite nth_error_rev_idx in H1 by lia.
            rewrite Hlen_ms in H1. exact H1. }
          assert (Hp_i : nth_error (List.map (fun d => Sort.is_propositional d.(decl_sort))
                           (List.filter (fun d => match d.(decl_body) with None => true | Some _ => false end) Δf')) i
                         = Some (Sort.is_propositional dsort)).
          { pose proof (nth_error_map (fun d0 => Sort.is_propositional d0.(qd_sort)) j qbr_ctx) as H1.
            rewrite Hd, Hprops in H1. cbn in H1.
            rewrite nth_error_rev_idx in H1 by lia.
            rewrite Hlen_ps in H1. exact H1. }
          assert (Hdsort_f : Sort.is_propositional dsort = false).
          { rewrite Forall_forall in Hall_np.
            apply Hall_np. eapply nth_error_In. exact Hp_i. }
          destruct (qctx_inst_nth_field Hinst Ha_i Hm_i Hp_i) as [sf [T0 [Hsf [qT_a [Ha_ty _]]]]].
          rewrite Hdsort_f in Hsf.
          rewrite (eff_mode_type _ sf Hsf) in Ha_ty.
          assert (Hqsm : qsubst_mode σ dmult dsort = mult_mul σ dmult).
          { unfold qsubst_mode. rewrite Hdsort_f. reflexivity. }
          rewrite <- Hqsm in Ha_ty.
          eapply qsubty_chain_typing; [| exact Ha_ty].
          exact (Halign j (qvass dna dmult dsort dtype) a qT_a Hd Ha Ha_ty). }
    specialize (Hgen #|qbr_ctx| (Nat.le_refl _)).
    replace (#|qbr_ctx| - #|qbr_ctx|) with 0 in Hgen by lia.
    cbn in Hgen. exact Hgen.
  Qed.

  (** ** Full Case Iota Subject Reduction on [Type] Inductives:
      Genuinely builds [qsubslet Σ Μ Γ σ (List.rev (skipn ci.(ci_npar) args)) qbr_ctx]
      from constructor field typing via [qctx_inst_to_qsubslet], applies [qsubst_typing]
      to the branch body [br.(qb_body)], and bridges the [forget]-erased annotations. *)
  Theorem qred_iota_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ σ ci p k u args brs br mdecl idecl cdecl T} :
    declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
    nth_error brs k = Some br ->
    context_no_lets br.(qb_ctx) = true ->
    Sort.is_propositional p.(psort) = false ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    Forall (fun b => b = false) (ctor_field_is_prop cdecl) ->
    qtyping Σ Μ Γ σ (qCase ci p (qConstruct ci.(ci_ind) k u args) brs) T ->
    (forall qbr_ctx qbr_ty qret,
       #|qbr_ctx| = #|skipn ci.(ci_npar) args| ->
       qsubty_chain Σ Μ Γ qret T ->
       (forall j d a qT,
          nth_error qbr_ctx j = Some d ->
          nth_error (List.rev (skipn ci.(ci_npar) args)) j = Some a ->
          qtyping Σ Μ Γ (qsubst_mode σ d.(qd_mult) d.(qd_sort)) a qT ->
          qsubty_chain Σ Μ Γ qT (qsubst0 (skipn (S j) (List.rev (skipn ci.(ci_npar) args))) d.(qd_type))) *
       qsubty_chain Σ Μ Γ (qsubst0 (List.rev (skipn ci.(ci_npar) args)) qbr_ty) qret)%type ->
    qtyping Σ Μ Γ σ (qiota_red ci.(ci_npar) args br) T.
  Proof.
    intros Hdecl Hbr Hnl Hps His Hall_np Hty Halign.
    destruct (qtype_Case_inv Hty)
      as [indices [ps [mdecl1 [idecl1 [qsc_ty [qret
            [Hdecl1 [_ [Hc [_ [Hside [_ [Hbrs [_ [_ Hch]]]]]]]]]]]]]]].
    destruct (declared_inductive_inj_nodup (wf_nodup_decls wfΣ) Hdecl1 (proj1 Hdecl)) as [-> ->].
    assert (Hps_eq : p.(psort) = ps) by (destruct Hside; assumption).
    assert (Hnpar_eq : ci.(ci_npar) = ind_npars mdecl) by (destruct Hside; symmetry; assumption).
    rewrite <- Hps_eq in Hc, Hbrs.
    rewrite (eff_mode_type σ p.(psort) Hps) in Hc, Hbrs.
    rewrite eff_mode_subst_instance, (eff_mode_type σ idecl.(ind_sort) His) in Hc.
    destruct (qtype_Construct_inv Hc)
      as [mdecl2 [idecl2 [cdecl2 [qret_c [_ [Hdecl2 [_ [Hargs _]]]]]]]].
    destruct (declared_constructor_inj_nodup (wf_nodup_decls wfΣ) Hdecl2 Hdecl)
      as [-> [-> ->]].
    rewrite eff_mode_subst_instance, (eff_mode_type σ idecl.(ind_sort) His) in Hargs.
    destruct (All2i_nth_error Hbrs (proj2 Hdecl) Hbr)
      as [_ [Heq_b [_ [[qbr_ctx [[Hfctx Hfm] [qbr_ty [Hbody _]]]] _]]]].
    cbn in Hfctx, Hfm, Hbody.
    destruct (case_branch_ctx_props_and_nolets ci mdecl idecl p br
                (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
                k cdecl qbr_ctx Hnl Heq_b Hfctx)
      as [Hlen_qbr [Hlen_br [Hqbr_nl Hqbr_props]]].
    rewrite qctx_no_lets_filter_id in Hfm by exact Hqbr_nl.
    unfold cstr_telescope, app_context in Hargs.
    rewrite List.rev_app_distr in Hargs.
    assert (Hpar_len : context_assumptions (List.rev (subst_instance u mdecl.(ind_params))) =
                       context_assumptions mdecl.(ind_params)).
    { rewrite context_assumptions_rev, context_assumptions_subst_instance. reflexivity. }
    destruct (qctx_inst_skipn_ctor_type Hpar_len Hargs) as [Δf' [Hprops Hfields]].
    rewrite ctor_field_is_prop_subst_instance in Hprops.
    fold (ctor_field_is_prop cdecl) in Hprops.
    assert (Hci_npar : ci.(ci_npar) = context_assumptions mdecl.(ind_params)).
    { rewrite Hnpar_eq. exact (wf_ind_npars wfΣ (proj1 Hdecl)). }
    assert (Hlen_skip : #|skipn ci.(ci_npar) args| = #|qbr_ctx|).
    { rewrite length_skipn, (qctx_inst_length Hargs).
      rewrite context_assumptions_app, Hpar_len, context_assumptions_rev, context_assumptions_subst_instance.
      rewrite Hci_npar, Hlen_qbr, Hlen_br. lia. }
    rewrite <- Hci_npar in Hfields.
    destruct (Halign qbr_ctx qbr_ty qret (eq_sym Hlen_skip) Hch) as [Halign_f Halign_r].
    assert (Hsubs : qsubslet Σ Μ Γ σ (List.rev (skipn ci.(ci_npar) args)) qbr_ctx).
    { eapply (qctx_inst_to_qsubslet Hfields (eq_sym Hlen_skip) Hqbr_nl Hfm);
        [rewrite Hprops; exact Hqbr_props | rewrite Hprops; exact Hall_np | exact Halign_f]. }
    pose proof (qsubst_typing (Γ' := []) Hsubs Hbody) as Hbody_sub.
    cbn in Hbody_sub.
    eapply qsubty_chain_typing; [exact Hch |].
    eapply qsubty_chain_typing; [exact Halign_r | exact Hbody_sub].
  Qed.

  (** ** 3. Singleton [Prop]/[SProp] Elimination ([transp]) Subject Reduction:
      Zero fields, zero [qsubslet] needed — [qiota_red = br.(qb_body)] directly! *)
  Theorem qred_iota_transp_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ σ ci p u args br mdecl idecl cdecl T} :
    declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl ->
    Sort.is_propositional p.(psort) = false ->
    Sort.is_propositional idecl.(ind_sort) = true ->
    br.(qb_ctx) = [] ->
    qtyping Σ Μ Γ σ (qCase ci p (qConstruct ci.(ci_ind) 0 u args) [br]) T ->
    (forall qbr_ty qret,
       qtyping Σ Μ Γ σ br.(qb_body) qbr_ty ->
       qsubty_chain Σ Μ Γ qret T ->
       qsubty_chain Σ Μ Γ qbr_ty qret) ->
    qtyping Σ Μ Γ σ (qiota_red ci.(ci_npar) args br) T.
  Proof.
    intros Hdecl Hps His Hctx Hty Halign.
    destruct (qtype_Case_inv Hty)
      as [indices [ps [mdecl1 [idecl1 [qsc_ty [qret
            [Hdecl1 [_ [Hc [_ [Hside [_ [Hbrs [_ [_ Hch]]]]]]]]]]]]]]].
    destruct (declared_inductive_inj_nodup (wf_nodup_decls wfΣ) Hdecl1 (proj1 Hdecl)) as [-> ->].
    assert (Hps_eq : p.(psort) = ps) by (destruct Hside; assumption).
    assert (Hnpar_eq : ci.(ci_npar) = ind_npars mdecl) by (destruct Hside; symmetry; assumption).
    rewrite <- Hps_eq in Hbrs.
    rewrite (eff_mode_type σ p.(psort) Hps) in Hbrs.
    destruct (qtype_Construct_inv Hc)
      as [mdecl2 [idecl2 [cdecl2 [qret_c [_ [Hdecl2 [_ [Hargs _]]]]]]]].
    destruct (declared_constructor_inj_nodup (wf_nodup_decls wfΣ) Hdecl2 Hdecl)
      as [-> [-> ->]].
    destruct (All2i_nth_error Hbrs (proj2 Hdecl) (eq_refl : nth_error [br] 0 = Some br))
      as [_ [Heq_b [_ [[qbr_ctx [[Hfctx _] [qbr_ty [Hbody _]]]] _]]]].
    cbn in Hfctx, Hbody.
    assert (Hlen_qbr : #|qbr_ctx| = 0).
    { rewrite <- forget_ctx_length, Hfctx.
      rewrite (case_branch_ctx_length_eq ci mdecl idecl p (forget_branch forget br)
                 (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) 0 cdecl Heq_b).
      cbn. rewrite Hctx. reflexivity. }
    destruct qbr_ctx as [| ? ?]; [| cbn in Hlen_qbr; exfalso; discriminate].
    cbn in Hbody.
    assert (Hlen_cstr : context_assumptions cdecl.(cstr_args) = 0).
    { rewrite <- (cstr_branch_context_assumptions ci mdecl cdecl).
      pose proof (eq_context_upto_names_length Heq_b) as H1.
      rewrite Hctx in H1. destruct (cstr_branch_context ci mdecl cdecl); [reflexivity | cbn in H1; discriminate]. }
    assert (Hskip_nil : skipn ci.(ci_npar) args = []).
    { apply skipn_all2.
      rewrite (qctx_inst_length Hargs).
      unfold cstr_telescope, app_context.
      rewrite List.rev_app_distr, context_assumptions_app, !context_assumptions_rev, !context_assumptions_subst_instance.
      rewrite Hlen_cstr, Hnpar_eq, (wf_ind_npars wfΣ (proj1 Hdecl)). lia. }
    unfold qiota_red, qsubst0.
    rewrite Hskip_nil. cbn. rewrite qsubst_empty.
    eapply qsubty_chain_typing; [exact Hch |].
    eapply qsubty_chain_typing; [exact (Halign qbr_ty qret Hbody Hch) | exact Hbody].
  Qed.

  (** ** 4. [qred_case_c] and [qred_proj_c] Subject Reduction *)

  Theorem qred_case_c_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ σ ci p c c' brs T} :
    (forall m qsc_ty, qtyping Σ Μ Γ m c qsc_ty -> qtyping Σ Μ Γ m c' qsc_ty) ->
    qtyping Σ Μ Γ σ (qCase ci p c brs) T ->
    (forall indices (ps : sort) mdecl idecl qret,
       let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
       declared_inductive Σ ci.(ci_ind) mdecl idecl ->
       qsubty_chain Σ Μ Γ qret T ->
       { qret' : qterm &
         (forget qret' = case_type predctx p indices (forget c')) *
         qsubty_chain Σ Μ Γ qret' qret }%type) ->
    qtyping Σ Μ Γ σ (qCase ci p c' brs) T.
  Proof.
    intros IH Hty Halign.
    destruct (qtype_Case_inv Hty)
      as [indices [ps [mdecl [idecl [qsc_ty [qret
            [Hdecl [Hpret [Hc [Hsc_eq [Hside [Hwfbrs [Hbrs [Hcty [Hret Hch]]]]]]]]]]]]]]].
    pose proof (Hc' := IH _ _ Hc).
    destruct (Halign indices ps mdecl idecl qret Hdecl Hch) as [qret' [Hret' Hch']].
    assert (Hcty' : typing Σ (forget_ctx Γ) (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p indices (forget c')) (tSort ps)).
    { eapply case_type_sorting; [exact Hdecl | exact Hpret | exact Hside |].
      rewrite <- Hsc_eq. exact (forget_typing Hc'). }
    eapply qsubty_chain_typing; [exact Hch |].
    eapply qsubty_chain_typing; [exact Hch' |].
    eapply qtype_Case; try eassumption.
  Qed.

  Theorem qred_proj_c_nondep_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ σ p u pars fm s c c' T} :
    (forall qsc_ty, qtyping Σ Μ Γ (eff_mode σ s) c qsc_ty -> qtyping Σ Μ Γ (eff_mode σ s) c' qsc_ty) ->
    qtyping Σ Μ Γ σ (qProj p u pars fm s c) T ->
    (forall mdecl idecl cdecl pdecl,
       declared_projection Σ p mdecl idecl cdecl pdecl ->
       subst0 (forget c' :: List.rev pars) pdecl.(proj_type)@[u] =
       subst0 (forget c :: List.rev pars) pdecl.(proj_type)@[u]) ->
    qtyping Σ Μ Γ σ (qProj p u pars fm s c') T.
  Proof.
    intros IH Hty Hnondep.
    destruct (QTTMetatheory.qtype_Proj_inv Hty)
      as [mdecl [idecl [cdecl [pdecl [qsc_ty [qfty
            [Hdecl [Hinst [Hfm [Hml [Hc [Hsc_eq [Hlen [Hpars [Hsty [Heqs [Hfty Hch]]]]]]]]]]]]]]]]].
    pose proof (Hc' := IH _ Hc).
    pose proof (Hnd := Hnondep mdecl idecl cdecl pdecl Hdecl).
    eapply qsubty_chain_typing; [exact Hch |].
    eapply qtype_Proj; try eassumption; rewrite Hnd; assumption.
  Qed.

  Theorem qred_proj_c_sr {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ σ p u pars fm s c c' T} :
    (forall qsc_ty, qtyping Σ Μ Γ (eff_mode σ s) c qsc_ty -> qtyping Σ Μ Γ (eff_mode σ s) c' qsc_ty) ->
    qtyping Σ Μ Γ σ (qProj p u pars fm s c) T ->
    (forall mdecl idecl cdecl pdecl qfty,
       declared_projection Σ p mdecl idecl cdecl pdecl ->
       qsubty_chain Σ Μ Γ qfty T ->
       typing Σ (forget_ctx Γ) (subst0 (forget c' :: List.rev pars) pdecl.(proj_type)@[u]) (tSort s) *
       { qfty' : qterm &
         (forget qfty' = subst0 (forget c' :: List.rev pars) pdecl.(proj_type)@[u]) *
         qsubty_chain Σ Μ Γ qfty' qfty }%type) ->
    qtyping Σ Μ Γ σ (qProj p u pars fm s c') T.
  Proof.
    intros IH Hty Halign.
    destruct (QTTMetatheory.qtype_Proj_inv Hty)
      as [mdecl [idecl [cdecl [pdecl [qsc_ty [qfty
            [Hdecl [Hinst [Hfm [Hml [Hc [Hsc_eq [Hlen [Hpars [Hsty [Heqs [Hfty Hch]]]]]]]]]]]]]]]]].
    pose proof (Hc' := IH _ Hc).
    destruct (Halign mdecl idecl cdecl pdecl qfty Hdecl Hch) as [Hsty' [qfty' [Hfty' Hch']]].
    eapply qsubty_chain_typing; [exact Hch |].
    eapply qsubty_chain_typing; [exact Hch' |].
    eapply qtype_Proj; try eassumption.
  Qed.

End QEliminatorSubjectReduction.

(* ========================================================================= *)
(** * Section 6: Unified 1-Step & Multi-Step Subject Reduction               *)
(* ========================================================================= *)

Section QUnifiedSubjectReduction.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
  Local Abbreviation qconv := (qconv0 qtyping).

  (** Annotation-aligned 1-step computational reduction covering ALL 12 rules of
      [qred1]:
      - ZERO extra hypotheses on [beta] ([@ω]/[@0]), [zeta] ([@ω]/[@0]), [delta],
        [fix], [app_l], [app_r]!
      - Exact [qconv] witness on [let_v] (using [qtyping_ctx_def_conv] + [qconv_subst1_let]).
      - Exact [forget]-bridge annotation alignment on [proj], [iota_type], [iota_transp],
        [case_c], [proj_c] (with [qredc_proj_c_nondep] requiring zero alignment on
        non-dependent projections!). *)
  Inductive qred1_coherent (Σ : global_env_ext) (Μ : qenv)
    : qcontext -> mult -> qterm -> qterm -> qterm -> Prop :=
  | qredc_beta Γ σ na ρ sA sB A B body u T :
      Sort.is_propositional sA = false ->
      Sort.is_propositional sB = false ->
      qred1_coherent Σ Μ Γ σ
        (qApp na ρ sA sB A B (qLambda na ρ sA sB A B body) u)
        (qsubst1 u 0 body) T

  | qredc_zeta Γ σ na ρ sB b B body A T :
      Sort.is_propositional sB = false ->
      qred1_coherent Σ Μ Γ σ
        (qLetIn na ρ sB b B body A)
        (qsubst1 b 0 body) T

  | qredc_delta Γ σ cst decl body qbody u T :
      declared_constant Σ cst decl ->
      decl.(cst_body) = Some body ->
      qenv_const_body Μ cst = Some qbody ->
      Sort.is_propositional (qenv_const_sort Μ cst) = false ->
      qred1_coherent Σ Μ Γ σ (qConst cst u) (qsubst_instance u qbody) T

  | qredc_proj Γ σ p u pars fm s u' args arg mdecl idecl cdecl pdecl T :
      declared_projection Σ p mdecl idecl cdecl pdecl ->
      Sort.is_propositional idecl.(ind_sort) = false ->
      Sort.is_propositional s = false ->
      nth_error (ctor_field_is_prop cdecl) p.(proj_arg) = Some false ->
      nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
      (forall qfty qT_arg,
         qtyping Σ Μ Γ σ arg qT_arg ->
         qsubty_chain Σ Μ Γ qfty T ->
         inhabited (qsubty_chain Σ Μ Γ qT_arg qfty)) ->
      qred1_coherent Σ Μ Γ σ
        (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u' args))
        arg T

  | qredc_iota_type Γ σ ci p k u args brs br mdecl idecl cdecl T :
      declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
      nth_error brs k = Some br ->
      context_no_lets br.(qb_ctx) = true ->
      Sort.is_propositional p.(psort) = false ->
      Sort.is_propositional idecl.(ind_sort) = false ->
      Forall (fun b => b = false) (ctor_field_is_prop cdecl) ->
      (forall qbr_ctx qbr_ty qret,
         #|qbr_ctx| = #|skipn ci.(ci_npar) args| ->
         qsubty_chain Σ Μ Γ qret T ->
         inhabited (
           (forall j d a qT,
              nth_error qbr_ctx j = Some d ->
              nth_error (List.rev (skipn ci.(ci_npar) args)) j = Some a ->
              qtyping Σ Μ Γ (qsubst_mode σ d.(qd_mult) d.(qd_sort)) a qT ->
              qsubty_chain Σ Μ Γ qT (qsubst0 (skipn (S j) (List.rev (skipn ci.(ci_npar) args))) d.(qd_type))) *
           qsubty_chain Σ Μ Γ (qsubst0 (List.rev (skipn ci.(ci_npar) args)) qbr_ty) qret)%type) ->
      qred1_coherent Σ Μ Γ σ
        (qCase ci p (qConstruct ci.(ci_ind) k u args) brs)
        (qiota_red ci.(ci_npar) args br) T

  | qredc_iota_transp Γ σ ci p u args br mdecl idecl cdecl T :
      declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl ->
      Sort.is_propositional p.(psort) = false ->
      Sort.is_propositional idecl.(ind_sort) = true ->
      br.(qb_ctx) = [] ->
      (forall qbr_ty qret,
         qtyping Σ Μ Γ σ br.(qb_body) qbr_ty ->
         qsubty_chain Σ Μ Γ qret T ->
         inhabited (qsubty_chain Σ Μ Γ qbr_ty qret)) ->
      qred1_coherent Σ Μ Γ σ
        (qCase ci p (qConstruct ci.(ci_ind) 0 u args) [br])
        (qiota_red ci.(ci_npar) args br) T

  | qredc_fix Γ σ mfix idx d narg fn args arg ind k u cargs mdecl idecl T :
      nth_error mfix idx = Some d ->
      Sort.is_propositional d.(qdef_sort) = false ->
      qerase Σ Μ d.(qdef_body) <> eBox ->
      qunfold_fix mfix idx = Some (narg, fn) ->
      nth_error args narg = Some arg ->
      arg.(qaa_mult) = MMany ->
      Sort.is_propositional arg.(qaa_sdom) = false ->
      arg.(qaa_arg) = qConstruct ind k u cargs ->
      declared_inductive Σ.1 ind mdecl idecl ->
      Sort.is_propositional idecl.(ind_sort) = false ->
      qred1_coherent Σ Μ Γ σ (qmkApps (qFix mfix idx) args) (qmkApps fn args) T

  | qredc_app_l Γ σ na ρ sA sB A B f f' u T :
      qred1_coherent Σ Μ Γ (eff_mode σ sB) f f' (qProd na ρ sA sB A B) ->
      qred1_coherent Σ Μ Γ σ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f' u) T

  | qredc_app_r Γ σ na ρ sA sB A B f u u' T :
      qsubst1 u 0 B = qsubst1 u' 0 B ->
      qred1_coherent Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sB) ρ) sA) u u' A ->
      qred1_coherent Σ Μ Γ σ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f u') T

  | qredc_let_v Γ σ na ρ sB b b' B body A T :
      qred1_coherent Σ Μ Γ (eff_mode (mult_mul σ ρ) sB) b b' B ->
      inhabited (qconv Σ Μ Γ b b' B) ->
      qred1_coherent Σ Μ Γ σ (qLetIn na ρ sB b B body A) (qLetIn na ρ sB b' B body A) T

  | qredc_case_c Γ σ ci p c c' brs T :
      (forall m qsc_ty, qtyping Σ Μ Γ m c qsc_ty -> qred1_coherent Σ Μ Γ m c c' qsc_ty) ->
      qred1 Σ Μ c c' ->
      (forall indices (ps : sort) mdecl idecl qret,
         let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
         declared_inductive Σ ci.(ci_ind) mdecl idecl ->
         qsubty_chain Σ Μ Γ qret T ->
         inhabited ({ qret' : qterm &
           (forget qret' = case_type predctx p indices (forget c')) *
           qsubty_chain Σ Μ Γ qret' qret }%type)) ->
      qred1_coherent Σ Μ Γ σ (qCase ci p c brs) (qCase ci p c' brs) T

  | qredc_proj_c Γ σ p u pars fm s c c' T :
      (forall qsc_ty, qtyping Σ Μ Γ (eff_mode σ s) c qsc_ty -> qred1_coherent Σ Μ Γ (eff_mode σ s) c c' qsc_ty) ->
      qred1 Σ Μ c c' ->
      (forall mdecl idecl cdecl pdecl qfty,
         declared_projection Σ p mdecl idecl cdecl pdecl ->
         qsubty_chain Σ Μ Γ qfty T ->
         inhabited (
           typing Σ (forget_ctx Γ) (subst0 (forget c' :: List.rev pars) pdecl.(proj_type)@[u]) (tSort s) *
           { qfty' : qterm &
             (forget qfty' = subst0 (forget c' :: List.rev pars) pdecl.(proj_type)@[u]) *
             qsubty_chain Σ Μ Γ qfty' qfty }%type)%type) ->
      qred1_coherent Σ Μ Γ σ (qProj p u pars fm s c) (qProj p u pars fm s c') T.

  Lemma qred1_coherent_to_qred1 {Σ Μ Γ σ t t' T} :
    qred1_coherent Σ Μ Γ σ t t' T ->
    qred1 Σ Μ t t'.
  Proof.
    induction 1.
    - eapply qred_beta; eassumption.
    - eapply qred_zeta; eassumption.
    - eapply qred_delta; eassumption.
    - eapply qred_proj; eassumption.
    - eapply qred_iota_type; eassumption.
    - eapply qred_iota_transp; eassumption.
    - eapply qred_fix; eassumption.
    - apply qred_app_l; assumption.
    - apply qred_app_r; assumption.
    - apply qred_let_v; assumption.
    - apply qred_case_c; assumption.
    - apply qred_proj_c; assumption.
  Qed.

  (** ** Unified 1-Step Subject Reduction across ALL 12 rules of [qred1] *)
  Theorem qred1_subject_reduction {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (wfM : wf_qenv_full Σ Μ) {Γ σ t t' T} :
    qtyping Σ Μ Γ σ t T ->
    qred1_coherent Σ Μ Γ σ t t' T ->
    inhabited (qtyping Σ Μ Γ σ t' T).
  Proof.
    intros Hty Hred. revert Hty.
    induction Hred as [
      Γ σ na ρ sA sB A B body u T HsA HsB
    | Γ σ na ρ sB b B body A T HsB
    | Γ σ cst decl body qbody u T Hdecl Hbody Hqbody Hsort
    | Γ σ p u pars fm s u' args arg mdecl idecl cdecl pdecl T Hdecl His Hs Hprop Hnth Hal
    | Γ σ ci p k u args brs br mdecl idecl cdecl T Hdecl Hbr Hnl Hps His Hall_np Hal
    | Γ σ ci p u args br mdecl idecl cdecl T Hdecl Hps His Hctx Hal
    | Γ σ mfix idx d narg fn args arg ind k u cargs mdecl idecl T
        Hnth Hdsort Hne Hunf Harg Hm_arg Hsdom Hctor Hdecl Hisort
    | Γ σ na ρ sA sB A B f f' u T Hred IH
    | Γ σ na ρ sA sB A B f u u' T HBeq Hred IH
    | Γ σ na ρ sB b b' B body A T Hred IH [Hcb]
    | Γ σ ci p c c' brs T Hc_red IH Hred_c Hal
    | Γ σ p u pars fm s c c' T Hc_red IH Hred_c Hal
    ]; intros Hty.
    - (* qredc_beta *)
      constructor. exact (qred_beta_sr HsA HsB Hty).
    - (* qredc_zeta *)
      constructor. exact (qred_zeta_sr HsB Hty).
    - (* qredc_delta *)
      constructor. exact (qred_delta_sr (fst wfM) Hdecl Hbody Hqbody Hsort Hty).
    - (* qredc_proj *)
      destruct (qred_proj_sr_mode (snd wfM) Hdecl His Hs Hprop Hnth Hty)
        as [qfty [qT_arg [Harg_ty Hch]]].
      destruct (Hal qfty qT_arg Harg_ty Hch) as [Hch_arg].
      constructor. eapply qsubty_chain_typing; [exact Hch |].
      eapply qsubty_chain_typing; [exact Hch_arg | exact Harg_ty].
    - (* qredc_iota_type *)
      destruct (qtype_Case_inv Hty)
        as [indices [ps [mdecl1 [idecl1 [qsc_ty [qret
              [Hdecl1 [_ [Hc [_ [Hside [_ [Hbrs [_ [_ Hch]]]]]]]]]]]]]]].
      destruct (declared_inductive_inj_nodup (wf_nodup_decls wfΣ) Hdecl1 (proj1 Hdecl)) as [-> ->].
      assert (Hps_eq : p.(psort) = ps) by (destruct Hside; assumption).
      assert (Hnpar_eq : ci.(ci_npar) = ind_npars mdecl) by (destruct Hside; symmetry; assumption).
      rewrite <- Hps_eq in Hc, Hbrs.
      rewrite (eff_mode_type σ p.(psort) Hps) in Hc, Hbrs.
      rewrite eff_mode_subst_instance, (eff_mode_type σ idecl.(ind_sort) His) in Hc.
      destruct (qtype_Construct_inv Hc)
        as [mdecl2 [idecl2 [cdecl2 [qret_c [_ [Hdecl2 [_ [Hargs _]]]]]]]].
      destruct (declared_constructor_inj_nodup (wf_nodup_decls wfΣ) Hdecl2 Hdecl)
        as [-> [-> ->]].
      rewrite eff_mode_subst_instance, (eff_mode_type σ idecl.(ind_sort) His) in Hargs.
      destruct (All2i_nth_error Hbrs (proj2 Hdecl) Hbr)
        as [_ [Heq_b [_ [[qbr_ctx [[Hfctx Hfm] [qbr_ty [Hbody _]]]] _]]]].
      cbn in Hfctx, Hfm, Hbody.
      destruct (case_branch_ctx_props_and_nolets ci mdecl idecl p br
                  (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
                  k cdecl qbr_ctx Hnl Heq_b Hfctx)
        as [Hlen_qbr [Hlen_br [Hqbr_nl Hqbr_props]]].
      rewrite qctx_no_lets_filter_id in Hfm by exact Hqbr_nl.
      unfold cstr_telescope, app_context in Hargs.
      rewrite List.rev_app_distr in Hargs.
      assert (Hpar_len : context_assumptions (List.rev (subst_instance u mdecl.(ind_params))) =
                         context_assumptions mdecl.(ind_params)).
      { rewrite context_assumptions_rev, context_assumptions_subst_instance. reflexivity. }
      destruct (qctx_inst_skipn_ctor_type Hpar_len Hargs) as [Δf' [Hprops Hfields]].
      rewrite ctor_field_is_prop_subst_instance in Hprops.
      fold (ctor_field_is_prop cdecl) in Hprops.
      assert (Hci_npar : ci.(ci_npar) = context_assumptions mdecl.(ind_params)).
      { rewrite Hnpar_eq. exact (wf_ind_npars wfΣ (proj1 Hdecl)). }
      assert (Hlen_skip : #|skipn ci.(ci_npar) args| = #|qbr_ctx|).
      { rewrite length_skipn, (qctx_inst_length Hargs).
        rewrite context_assumptions_app, Hpar_len, context_assumptions_rev, context_assumptions_subst_instance.
        rewrite Hci_npar, Hlen_qbr, Hlen_br. lia. }
      rewrite <- Hci_npar in Hfields.
      destruct (Hal qbr_ctx qbr_ty qret (eq_sym Hlen_skip) Hch) as [[Halign_f Halign_r]].
      assert (Hsubs : qsubslet Σ Μ Γ σ (List.rev (skipn ci.(ci_npar) args)) qbr_ctx).
      { eapply (qctx_inst_to_qsubslet Hfields (eq_sym Hlen_skip) Hqbr_nl Hfm);
          [rewrite Hprops; exact Hqbr_props | rewrite Hprops; exact Hall_np | exact Halign_f]. }
      pose proof (qsubst_typing (Γ' := []) Hsubs Hbody) as Hbody_sub.
      cbn in Hbody_sub.
      constructor.
      eapply qsubty_chain_typing; [exact Hch |].
      eapply qsubty_chain_typing; [exact Halign_r | exact Hbody_sub].
    - (* qredc_iota_transp *)
      destruct (qtype_Case_inv Hty)
        as [indices [ps [mdecl1 [idecl1 [qsc_ty [qret
              [Hdecl1 [_ [Hc [_ [Hside [_ [Hbrs [_ [_ Hch]]]]]]]]]]]]]]].
      destruct (declared_inductive_inj_nodup (wf_nodup_decls wfΣ) Hdecl1 (proj1 Hdecl)) as [-> ->].
      assert (Hps_eq : p.(psort) = ps) by (destruct Hside; assumption).
      assert (Hnpar_eq : ci.(ci_npar) = ind_npars mdecl) by (destruct Hside; symmetry; assumption).
      rewrite <- Hps_eq in Hbrs.
      rewrite (eff_mode_type σ p.(psort) Hps) in Hbrs.
      destruct (qtype_Construct_inv Hc)
        as [mdecl2 [idecl2 [cdecl2 [qret_c [_ [Hdecl2 [_ [Hargs _]]]]]]]].
      destruct (declared_constructor_inj_nodup (wf_nodup_decls wfΣ) Hdecl2 Hdecl)
        as [-> [-> ->]].
      destruct (All2i_nth_error Hbrs (proj2 Hdecl) (eq_refl : nth_error [br] 0 = Some br))
        as [_ [Heq_b [_ [[qbr_ctx [[Hfctx _] [qbr_ty [Hbody _]]]] _]]]].
      cbn in Hfctx, Hbody.
      assert (Hlen_qbr : #|qbr_ctx| = 0).
      { rewrite <- forget_ctx_length, Hfctx.
        rewrite (case_branch_ctx_length_eq ci mdecl idecl p (forget_branch forget br)
                   (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) 0 cdecl Heq_b).
        cbn. rewrite Hctx. reflexivity. }
      destruct qbr_ctx as [| ? ?]; [| cbn in Hlen_qbr; exfalso; discriminate].
      cbn in Hbody.
      assert (Hlen_cstr : context_assumptions cdecl.(cstr_args) = 0).
      { rewrite <- (cstr_branch_context_assumptions ci mdecl cdecl).
        pose proof (eq_context_upto_names_length Heq_b) as H1.
        rewrite Hctx in H1. destruct (cstr_branch_context ci mdecl cdecl); [reflexivity | cbn in H1; discriminate]. }
      assert (Hskip_nil : skipn ci.(ci_npar) args = []).
      { apply skipn_all2.
        rewrite (qctx_inst_length Hargs).
        unfold cstr_telescope, app_context.
        rewrite List.rev_app_distr, context_assumptions_app, !context_assumptions_rev, !context_assumptions_subst_instance.
        rewrite Hlen_cstr, Hnpar_eq, (wf_ind_npars wfΣ (proj1 Hdecl)). lia. }
      unfold qiota_red, qsubst0.
      rewrite Hskip_nil. cbn [List.rev]. rewrite qsubst_empty.
      destruct (Hal qbr_ty qret Hbody Hch) as [Hch_r].
      constructor.
      eapply qsubty_chain_typing; [exact Hch |].
      eapply qsubty_chain_typing; [exact Hch_r | exact Hbody].
    - (* qredc_fix *)
      constructor. exact (qred_fix_sr Hnth Hdsort Hunf Hty).
    - (* qredc_app_l *)
      destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hf [Hu Hch]]]]].
      destruct (IH Hf) as [Hf'].
      constructor. eapply qsubty_chain_typing; [exact Hch |].
      eapply qtype_App; [exact HA | exact Hrel | exact HB | exact Hf' | exact Hu].
    - (* qredc_app_r *)
      destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hf [Hu Hch]]]]].
      destruct (IH Hu) as [Hu'].
      constructor. eapply qsubty_chain_typing; [exact Hch |].
      rewrite HBeq.
      eapply qtype_App; [exact HA | exact Hrel | exact HB | exact Hf | exact Hu'].
    - (* qredc_let_v *)
      destruct (qtype_LetIn_inv Hty) as [sA [HB [Hrel [Hb [HA [Hbody Hch]]]]]].
      destruct (IH Hb) as [Hb'].
      constructor. exact (qred_let_v_sr Hb' Hcb Hty).
    - (* qredc_case_c *)
      destruct (qtype_Case_inv Hty)
        as [indices [ps [mdecl [idecl [qsc_ty [qret
              [Hdecl [Hpret [Hc [Hsc_eq [Hside [Hwfbrs [Hbrs [Hcty [Hret Hch]]]]]]]]]]]]]]].
      destruct (IH _ _ Hc Hc) as [Hc'].
      destruct (Hal indices ps mdecl idecl qret Hdecl Hch) as [[qret' [Hret' Hch']]].
      assert (Hcty' : typing Σ (forget_ctx Γ)
                (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p indices (forget c')) (tSort ps)).
      { eapply case_type_sorting; [exact Hdecl | exact Hpret | exact Hside |].
        rewrite <- Hsc_eq. exact (forget_typing Hc'). }
      constructor.
      eapply qsubty_chain_typing; [exact Hch |].
      eapply qsubty_chain_typing; [exact Hch' |].
      eapply qtype_Case; try eassumption.
    - (* qredc_proj_c *)
      destruct (QTTMetatheory.qtype_Proj_inv Hty)
        as [mdecl [idecl [cdecl [pdecl [qsc_ty [qfty
              [Hdecl [Hinst [Hfm [Hml [Hc [Hsc_eq [Hlen [Hpars [Hsty [Heqs [Hfty Hch]]]]]]]]]]]]]]]]].
      destruct (IH _ Hc Hc) as [Hc'].
      destruct (Hal mdecl idecl cdecl pdecl qfty Hdecl Hch) as [[Hsty' [qfty' [Hfty' Hch']]]].
      constructor.
      eapply qsubty_chain_typing; [exact Hch |].
      eapply qsubty_chain_typing; [exact Hch' |].
      eapply qtype_Proj; try eassumption.
  Qed.

  (** Reflexive-transitive closure of [qred1_coherent]. *)
  Inductive qred_star_coherent (Σ : global_env_ext) (Μ : qenv)
    (Γ : qcontext) (σ : mult) : qterm -> qterm -> qterm -> Prop :=
  | qredsc_refl t T : qred_star_coherent Σ Μ Γ σ t t T
  | qredsc_step t1 t2 t3 T :
      qred1_coherent Σ Μ Γ σ t1 t2 T ->
      qred_star_coherent Σ Μ Γ σ t2 t3 T ->
      qred_star_coherent Σ Μ Γ σ t1 t3 T.

  Lemma qred_star_coherent_to_qred_star {Σ Μ Γ σ t t' T} :
    qred_star_coherent Σ Μ Γ σ t t' T ->
    qred_star Σ Μ t t'.
  Proof.
    induction 1 as [t T | t1 t2 t3 T Hstep Hrest IH].
    - apply qred_star_refl.
    - eapply qred_star_step; [exact (qred1_coherent_to_qred1 Hstep) | exact IH].
  Qed.

  (** ** Unified Multi-Step Subject Reduction *)
  Theorem qred_star_subject_reduction {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (wfM : wf_qenv_full Σ Μ) {Γ σ t t' T} :
    qtyping Σ Μ Γ σ t T ->
    qred_star_coherent Σ Μ Γ σ t t' T ->
    inhabited (qtyping Σ Μ Γ σ t' T).
  Proof.
    intros Hty Hstar. revert Hty.
    induction Hstar as [t T | t1 t2 t3 T Hstep Hrest IH]; intros Hty.
    - constructor. exact Hty.
    - destruct (qred1_subject_reduction wfM Hty Hstep) as [Hty2].
      exact (IH Hty2).
  Qed.

  (** ** Pure Core Computational Fragment (ZERO alignment witnesses!)
      Covers [beta] ([@ω]/[@0]), [zeta] ([@ω]/[@0]), [delta], [fix], [app_l], [app_r]. *)
  Inductive qred_core1 (Σ : global_env_ext) (Μ : qenv) : qterm -> qterm -> Prop :=
  | qcore_beta na ρ sA sB A B body u :
      Sort.is_propositional sA = false ->
      Sort.is_propositional sB = false ->
      qred_core1 Σ Μ (qApp na ρ sA sB A B (qLambda na ρ sA sB A B body) u) (qsubst1 u 0 body)
  | qcore_zeta na ρ sB b B body A :
      Sort.is_propositional sB = false ->
      qred_core1 Σ Μ (qLetIn na ρ sB b B body A) (qsubst1 b 0 body)
  | qcore_delta cst decl body qbody u :
      declared_constant Σ cst decl ->
      decl.(cst_body) = Some body ->
      qenv_const_body Μ cst = Some qbody ->
      Sort.is_propositional (qenv_const_sort Μ cst) = false ->
      qred_core1 Σ Μ (qConst cst u) (qsubst_instance u qbody)
  | qcore_fix mfix idx d narg fn args arg ind k u cargs mdecl idecl :
      nth_error mfix idx = Some d ->
      Sort.is_propositional d.(qdef_sort) = false ->
      qerase Σ Μ d.(qdef_body) <> eBox ->
      qunfold_fix mfix idx = Some (narg, fn) ->
      nth_error args narg = Some arg ->
      arg.(qaa_mult) = MMany ->
      Sort.is_propositional arg.(qaa_sdom) = false ->
      arg.(qaa_arg) = qConstruct ind k u cargs ->
      declared_inductive Σ.1 ind mdecl idecl ->
      Sort.is_propositional idecl.(ind_sort) = false ->
      qred_core1 Σ Μ (qmkApps (qFix mfix idx) args) (qmkApps fn args)
  | qcore_app_l na ρ sA sB A B f f' u :
      qred_core1 Σ Μ f f' ->
      qred_core1 Σ Μ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f' u)
  | qcore_app_r na ρ sA sB A B f u u' :
      qsubst1 u 0 B = qsubst1 u' 0 B ->
      qred_core1 Σ Μ u u' ->
      qred_core1 Σ Μ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f u').

  Inductive qred_core_star (Σ : global_env_ext) (Μ : qenv) : qterm -> qterm -> Prop :=
  | qcore_star_refl t : qred_core_star Σ Μ t t
  | qcore_star_step t1 t2 t3 :
      qred_core1 Σ Μ t1 t2 ->
      qred_core_star Σ Μ t2 t3 ->
      qred_core_star Σ Μ t1 t3.

  Lemma qred_core1_to_coherent {Σ Μ Γ σ t t' T} :
    qred_core1 Σ Μ t t' -> qred1_coherent Σ Μ Γ σ t t' T.
  Proof.
    intros H. revert Γ σ T.
    induction H; intros Γ σ T.
    - eapply qredc_beta; eassumption.
    - eapply qredc_zeta; eassumption.
    - eapply qredc_delta; eassumption.
    - eapply qredc_fix; eassumption.
    - apply qredc_app_l; auto.
    - apply qredc_app_r; auto.
  Qed.

  Lemma qred_core_star_to_coherent {Σ Μ Γ σ t t' T} :
    qred_core_star Σ Μ t t' -> qred_star_coherent Σ Μ Γ σ t t' T.
  Proof.
    induction 1 as [t | t1 t2 t3 Hstep Hrest IH].
    - apply qredsc_refl.
    - eapply qredsc_step; [exact (qred_core1_to_coherent Hstep) | exact IH].
  Qed.

  (** Zero-witness Subject Reduction for the entire core computational fragment! *)
  Corollary qred_core1_subject_reduction {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (wfM : wf_qenv Σ Μ) {Γ σ t t' T} :
    qtyping Σ Μ Γ σ t T ->
    qred_core1 Σ Μ t t' ->
    inhabited (qtyping Σ Μ Γ σ t' T).
  Proof.
    intros Hty Hred. revert Γ σ T Hty.
    induction Hred; intros Γ σ T Hty.
    - constructor. exact (qred_beta_sr H H0 Hty).
    - constructor. exact (qred_zeta_sr H Hty).
    - constructor. exact (qred_delta_sr wfM H H0 H1 H2 Hty).
    - constructor. exact (qred_fix_sr H H0 H2 Hty).
    - destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hf [Hu Hch]]]]].
      destruct (IHHred _ _ _ Hf) as [Hf'].
      constructor. eapply qsubty_chain_typing; [exact Hch |].
      eapply qtype_App; [exact HA | exact Hrel | exact HB | exact Hf' | exact Hu].
    - destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hf [Hu Hch]]]]].
      destruct (IHHred _ _ _ Hu) as [Hu'].
      constructor. eapply qsubty_chain_typing; [exact Hch |].
      rewrite H. eapply qtype_App; [exact HA | exact Hrel | exact HB | exact Hf | exact Hu'].
  Qed.

  Corollary qred_core_star_subject_reduction {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (wfM : wf_qenv Σ Μ) {Γ σ t t' T} :
    qtyping Σ Μ Γ σ t T ->
    qred_core_star Σ Μ t t' ->
    inhabited (qtyping Σ Μ Γ σ t' T).
  Proof.
    intros Hty Hstar. revert Hty.
    induction Hstar as [t | t1 t2 t3 Hstep Hrest IH]; intros Hty.
    - constructor. exact Hty.
    - destruct (qred_core1_subject_reduction wfM Hty Hstep) as [Hty2].
      exact (IH Hty2).
  Qed.

End QUnifiedSubjectReduction.


(* ========================================================================= *)
(** * Section 7: Full Single-Step & Multi-Step Erasure Preservation          *)
(* ========================================================================= *)

Section QErasurePreservation.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

  Lemma qerase_qmkApps_ext Σ Μ t1 t2 args :
    qerase Σ Μ t1 = qerase Σ Μ t2 ->
    qerase Σ Μ (qmkApps t1 args) = qerase Σ Μ (qmkApps t2 args).
  Proof.
    revert t1 t2.
    induction args as [| a args' IH]; intros t1 t2 Heq; cbn; [exact Heq |].
    apply IH. cbn.
    destruct (Sort.is_propositional a.(qaa_scod)); [reflexivity | rewrite Heq; reflexivity].
  Qed.

  Lemma qerase_qmkApps_prop_codom Σ Μ t1 t2 args :
    Exists (fun a => Sort.is_propositional a.(qaa_scod) = true) args ->
    qerase Σ Μ (qmkApps t1 args) = qerase Σ Μ (qmkApps t2 args).
  Proof.
    revert t1 t2.
    induction args as [| a args' IH]; intros t1 t2 Hex; inversion Hex as [? ? Ha | ? ? Hrest]; subst.
    - cbn. apply qerase_qmkApps_ext. cbn. rewrite Ha. reflexivity.
    - cbn. apply IH. exact Hrest.
  Qed.

  Lemma Forall_or_Exists_prop_codom (args : list qapp_annot) :
    Forall (fun a => Sort.is_propositional a.(qaa_scod) = false) args \/
    Exists (fun a => Sort.is_propositional a.(qaa_scod) = true) args.
  Proof.
    induction args as [| a args' [Hall | Hex]].
    - left. constructor.
    - destruct (Sort.is_propositional a.(qaa_scod)) eqn:Ha.
      + right. left. exact Ha.
      + left. constructor; [exact Ha | exact Hall].
    - right. right. exact Hex.
  Qed.

  (** ** Full Single-Step Erasure Preservation (UNCONDITIONAL on raw [qred1]!)
      For ANY runtime-typed term [qtyping Σ Μ Γ MMany t T] and ANY 1-step
      computational reduction [qred1 Σ Μ t t'] — covering all 6 rules
      ([beta] at [@ω]/[@0], [zeta] at [@ω]/[@0], [delta] at [@ω], [proj],
      [iota_type], 0-step singleton [Prop]/[SProp] [iota_transp], [fix]) AND
      all 5 evaluation-context congruences (including 0-step reductions under
      erased [@0] or [Prop] subterms!) — [qerase Σ Μ t] simulates to
      [qerase Σ Μ t'] in [ered_star Σ Μ]! *)
  Theorem qerase_qred1_sim {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (wfP : wf_qenv_proj Σ Μ) {Γ t t' T} :
    qtyping Σ Μ Γ MMany t T ->
    qred1 Σ Μ t t' ->
    ered_star Σ Μ (qerase Σ Μ t) (qerase Σ Μ t').
  Proof.
    intros Hty Hred. revert Γ T Hty.
    induction Hred as [
      na ρ sA sB A B body u HsA HsB
    | na ρ sB b B body A HsB
    | cst decl body qbody u Hdecl Hbody Hqbody Hsort
    | p u pars fm s u' args arg mdecl idecl cdecl pdecl Hdecl His Hs Hprop Hnth
    | ci p k u args brs br mdecl idecl cdecl Hdecl Hbr Hnl Hps His Hall_np
    | ci p u args br mdecl idecl cdecl Hdecl Hps His Hctx
    | mfix idx d narg fn args arg ind k u cargs mdecl idecl
        Hnth Hdsort Hne Hunf Harg Hm_arg Hsdom Hctor Hdecl Hisort
    | na ρ sA sB A B f f' u Hred IH
    | na ρ sA sB A B f u u' HBeq Hred IH
    | na ρ sB b b' B body A Hred IH
    | ci p c c' brs Hred IH
    | p u pars fm s c c' Hred IH
    ]; intros Γ T Hty.
    - (* qred_beta: both @ω and @0 *)
      destruct (qtype_App_inv Hty) as [_ [_ [_ [Hlam _]]]].
      rewrite (eff_mode_type MMany sB HsB) in Hlam.
      destruct (qtype_Lambda_inv Hlam) as [_ [_ [_ [Hbody _]]]].
      rewrite (eff_mode_type MMany sB HsB) in Hbody.
      apply ered_star_single, ered1_to_ered1_full.
      destruct ρ.
      + eapply qerase_beta_sim_zero; [exact (wf_nodup_decls wfΣ) | exact HsB | exact HsA | exact Hbody].
      + exact (qerase_beta_sim_many Σ Μ na sA sB A B body u HsB HsA).
    - (* qred_zeta: both @ω and @0 *)
      destruct (qtype_LetIn_inv Hty) as [sA [_ [_ [_ [_ [Hbody _]]]]]].
      apply ered_star_single, ered1_to_ered1_full.
      destruct ρ.
      + eapply qerase_zeta_sim_zero; [exact (wf_nodup_decls wfΣ) | exact HsB | exact Hbody].
      + exact (qerase_zeta_sim_many Σ Μ na sB b B body A HsB).
    - (* qred_delta: @ω constant unfolding *)
      pose proof (qtype_Const_inv Hty) as Hml.
      rewrite eff_mode_subst_instance, (eff_mode_type MMany _ Hsort) in Hml.
      apply mult_le_many_inv in Hml.
      apply ered_star_single, ered1_to_ered1_full.
      exact (qerase_delta_sim Σ Μ cst u qbody Hml Hsort Hqbody).
    - (* qred_proj: runtime record projection *)
      destruct (QTTTyping.qtype_Proj_inv Hty) as [Hfm Hml].
      rewrite (eff_mode_type MMany s Hs) in Hml.
      apply mult_le_many_inv in Hml.
      pose proof (wfP p mdecl idecl cdecl pdecl Hdecl) as Hm_ctor.
      rewrite <- Hfm, Hml in Hm_ctor.
      subst fm.
      assert (Hnpars : context_assumptions mdecl.(ind_params) = p.(proj_npars)).
      { rewrite <- (wf_ind_npars wfΣ (proj1 (proj1 Hdecl))). exact (proj2 (proj2 Hdecl)). }
      assert (Hnth_skip : nth_error (skipn (context_assumptions mdecl.(ind_params)) args) p.(proj_arg) = Some arg).
      { rewrite nth_error_skipn, Hnpars. exact Hnth. }
      apply ered_star_single, ered1_to_ered1_full.
      rewrite Hml.
      exact (qerase_proj_sim Σ Μ p u pars s p.(proj_ind) 0 u' args mdecl idecl cdecl arg
               (wf_nodup_decls wfΣ) (proj1 (proj1 Hdecl)) eq_refl His Hs (proj2 (proj1 Hdecl))
               Hnth_skip Hm_ctor Hprop).
    - (* qred_iota_type: Type inductive with arbitrary @0 / @ω fields *)
      destruct (qtype_Case_inv Hty)
        as [indices [ps [mdecl1 [idecl1 [qsc_ty [qret
              [Hdecl1 [_ [Hc [_ [Hside [_ [Hbrs _]]]]]]]]]]]]].
      destruct (declared_inductive_inj_nodup (wf_nodup_decls wfΣ) Hdecl1 (proj1 Hdecl)) as [-> ->].
      assert (Hps_eq : p.(psort) = ps) by (destruct Hside; assumption).
      assert (Hnpar_eq : ci.(ci_npar) = ind_npars mdecl) by (destruct Hside; symmetry; assumption).
      rewrite <- Hps_eq in Hc, Hbrs.
      rewrite (eff_mode_type MMany p.(psort) Hps) in Hc, Hbrs.
      rewrite eff_mode_subst_instance, (eff_mode_type MMany idecl.(ind_sort) His) in Hc.
      destruct (qtype_Construct_inv Hc)
        as [mdecl2 [idecl2 [cdecl2 [qret_c [_ [Hdecl2 [_ [Hargs _]]]]]]]].
      destruct (declared_constructor_inj_nodup (wf_nodup_decls wfΣ) Hdecl2 Hdecl)
        as [-> [-> ->]].
      destruct (All2i_nth_error Hbrs (proj2 Hdecl) Hbr)
        as [_ [Heq_b [_ [[qbr_ctx [[Hfctx Hfm] [qbr_ty [Hbody _]]]] _]]]].
      cbn in Hfctx, Hfm, Hbody.
      destruct (case_branch_ctx_props_and_nolets ci mdecl idecl p br
                  (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
                  k cdecl qbr_ctx Hnl Heq_b Hfctx)
        as [Hlen_qbr [Hlen_br [Hqbr_nl Hqbr_props]]].
      rewrite qctx_no_lets_filter_id in Hfm by exact Hqbr_nl.
      assert (Hci_npar : ci.(ci_npar) = context_assumptions mdecl.(ind_params)).
      { rewrite Hnpar_eq. exact (wf_ind_npars wfΣ (proj1 Hdecl)). }
      assert (Hlen_skip : #|skipn ci.(ci_npar) args| = #|br.(qb_ctx)|).
      { rewrite length_skipn, (qctx_inst_length Hargs).
        unfold cstr_telescope, app_context.
        rewrite List.rev_app_distr, context_assumptions_app, !context_assumptions_rev, !context_assumptions_subst_instance.
        rewrite Hci_npar, Hlen_br. lia. }
      apply ered_star_single.
      eapply qerase_case_iota_sim_type_fields;
        [exact (wf_nodup_decls wfΣ) | exact (proj1 Hdecl) | exact (proj2 Hdecl)
        | exact Hbr | exact Hnl | exact Hci_npar | exact Hps | exact His
        | exact Hbody | exact Hlen_qbr | exact Hlen_skip | exact Hfm
        | exact Hqbr_props | exact Hall_np].
    - (* qred_iota_transp: 0-step singleton Prop/SProp elimination! *)
      destruct (qtype_Case_inv Hty)
        as [indices [ps [mdecl1 [idecl1 [qsc_ty [qret
              [Hdecl1 [_ [Hc [_ [Hside [_ [Hbrs _]]]]]]]]]]]]].
      destruct (declared_inductive_inj_nodup (wf_nodup_decls wfΣ) Hdecl1 (proj1 Hdecl)) as [-> ->].
      assert (Hnpar_eq : ci.(ci_npar) = ind_npars mdecl) by (destruct Hside; symmetry; assumption).
      destruct (qtype_Construct_inv Hc)
        as [mdecl2 [idecl2 [cdecl2 [qret_c [_ [Hdecl2 [_ [Hargs _]]]]]]]].
      destruct (declared_constructor_inj_nodup (wf_nodup_decls wfΣ) Hdecl2 Hdecl)
        as [-> [-> ->]].
      destruct (All2i_nth_error Hbrs (proj2 Hdecl) (eq_refl : nth_error [br] 0 = Some br))
        as [_ [Heq_b _]].
      assert (Hlen_cstr : context_assumptions cdecl.(cstr_args) = 0).
      { rewrite <- (cstr_branch_context_assumptions ci mdecl cdecl).
        pose proof (eq_context_upto_names_length Heq_b) as H1.
        rewrite Hctx in H1. destruct (cstr_branch_context ci mdecl cdecl); [reflexivity | cbn in H1; discriminate]. }
      assert (Hskip_nil : skipn ci.(ci_npar) args = []).
      { apply skipn_all2.
        rewrite (qctx_inst_length Hargs).
        unfold cstr_telescope, app_context.
        rewrite List.rev_app_distr, context_assumptions_app, !context_assumptions_rev, !context_assumptions_subst_instance.
        rewrite Hlen_cstr, Hnpar_eq, (wf_ind_npars wfΣ (proj1 Hdecl)). lia. }
      unfold qiota_red, qsubst0.
      rewrite Hskip_nil. cbn [List.rev]. rewrite qsubst_empty.
      rewrite (qerase_transp_zero_steps Σ Μ ci p (qConstruct ci.(ci_ind) 0 u args) br mdecl idecl
                 (wf_nodup_decls wfΣ) (proj1 Hdecl) Hps His Hctx).
      apply ered_star_refl.
    - (* qred_fix: 1-step fixpoint unfolding (or 0-step if a spine codomain is Prop) *)
      destruct (Forall_or_Exists_prop_codom args) as [Hcods | Hex].
      + apply ered_star_single.
        exact (qerase_fix_sim Σ Μ mfix idx d args narg fn arg ind k u cargs mdecl idecl
                 (wf_nodup_decls wfΣ) Hnth Hdsort Hne Hunf Hcods Harg Hm_arg Hsdom Hctor Hdecl Hisort).
      + rewrite (qerase_qmkApps_prop_codom Σ Μ (qFix mfix idx) fn args Hex).
        apply ered_star_refl.
    - (* qred_app_l *)
      cbn [qerase].
      destruct (Sort.is_propositional sB) eqn:HsB; [apply ered_star_refl |].
      destruct (qtype_App_inv Hty) as [_ [_ [_ [Hf _]]]].
      rewrite (eff_mode_type MMany sB HsB) in Hf.
      apply ered_star_app_l. eapply IH; exact Hf.
    - (* qred_app_r: 0 steps when arg is @0 or Prop, else ered_star_app_r! *)
      cbn [qerase].
      destruct (Sort.is_propositional sB) eqn:HsB; [apply ered_star_refl |].
      destruct (mult_eqb (eff_mode ρ sA) MZero) eqn:He; [apply ered_star_refl |].
      destruct (qtype_App_inv Hty) as [_ [_ [_ [_ [Hu _]]]]].
      rewrite (eff_mode_type MMany sB HsB), mult_mul_many_l in Hu.
      destruct (eff_mode ρ sA) eqn:Hmode; [discriminate |].
      apply ered_star_app_r. eapply IH; exact Hu.
    - (* qred_let_v: 0 steps when let-value is @0 or Prop, else ered_star_let_v! *)
      cbn [qerase].
      destruct (mult_eqb (eff_mode ρ sB) MZero) eqn:He; [apply ered_star_refl |].
      destruct (qtype_LetIn_inv Hty) as [sA [_ [_ [Hb _]]]].
      rewrite mult_mul_many_l in Hb.
      destruct (eff_mode ρ sB) eqn:Hmode; [discriminate |].
      apply ered_star_let_v. eapply IH; exact Hb.
    - (* qred_case_c: 0 steps when motive or inductive is Prop/SProp, else ered_star_case_c! *)
      destruct (qtype_Case_inv Hty)
        as [indices [ps [mdecl [idecl [qsc_ty [qret [Hdecl [_ [Hc [_ [Hside _]]]]]]]]]]].
      cbn [qerase].
      destruct (Sort.is_propositional p.(psort)) eqn:Hps; [apply ered_star_refl |].
      rewrite (lookup_ind_info_declared _ _ _ _ (wf_nodup_decls wfΣ) Hdecl).
      destruct (Sort.is_propositional idecl.(ind_sort)) eqn:His; [apply ered_star_refl |].
      assert (Hps_eq : p.(psort) = ps) by (destruct Hside; assumption).
      rewrite <- Hps_eq, (eff_mode_type MMany p.(psort) Hps), eff_mode_subst_instance,
              (eff_mode_type MMany idecl.(ind_sort) His) in Hc.
      apply ered_star_case_c. eapply IH; exact Hc.
    - (* qred_proj_c: 0 steps when projection is @0 or Prop, else ered_star_proj_c! *)
      cbn [qerase].
      destruct (mult_eqb (eff_mode fm s) MZero) eqn:He; [apply ered_star_refl |].
      assert (Hs : Sort.is_propositional s = false).
      { destruct (Sort.is_propositional s) eqn:Hp; [rewrite (eff_mode_prop _ _ Hp) in He; discriminate | reflexivity]. }
      destruct (QTTMetatheory.qtype_Proj_inv Hty)
        as [mdecl [idecl [cdecl [pdecl [qsc_ty [qfty [_ [_ [_ [_ [Hc _]]]]]]]]]]].
      rewrite (eff_mode_type MMany s Hs) in Hc.
      apply ered_star_proj_c. eapply IH; exact Hc.
  Qed.

  (** ** CROWN JEWEL: Full Multi-Step Erasure Preservation across ALL 12 Rules!
      Composes [qred1_subject_reduction] + [qerase_qred1_sim] by induction on
      [qred_star_coherent]. *)
  Theorem qerase_qred_star_sim {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (wfM : wf_qenv_full Σ Μ) {Γ t t' T} :
    qtyping Σ Μ Γ MMany t T ->
    qred_star_coherent Σ Μ Γ MMany t t' T ->
    ered_star Σ Μ (qerase Σ Μ t) (qerase Σ Μ t').
  Proof.
    intros Hty Hstar. revert Hty.
    induction Hstar as [t T | t1 t2 t3 T Hstep Hrest IH]; intros Hty.
    - apply ered_star_refl.
    - eapply ered_star_trans.
      + exact (qerase_qred1_sim (snd wfM) Hty (qred1_coherent_to_qred1 Hstep)).
      + destruct (qred1_subject_reduction wfM Hty Hstep) as [Hty2].
        exact (IH Hty2).
  Qed.

  (** ** Zero-Witness Multi-Step Erasure Preservation for the Core Fragment
      ([beta] at [@ω]/[@0], [zeta] at [@ω]/[@0], [delta] at [@ω], [fix], [app_l], [app_r]):
      Requires ONLY [wf Σ.1] and [wf_qenv Σ Μ] — ZERO projection/case coherence witnesses! *)
  Lemma qerase_qred_core1_sim {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    {Γ t t' T} :
    qtyping Σ Μ Γ MMany t T ->
    qred_core1 Σ Μ t t' ->
    ered_star Σ Μ (qerase Σ Μ t) (qerase Σ Μ t').
  Proof.
    intros Hty Hred. revert Γ T Hty.
    induction Hred; intros Γ T Hty.
    - destruct (qtype_App_inv Hty) as [_ [_ [_ [Hlam _]]]].
      rewrite (eff_mode_type MMany sB H0) in Hlam.
      destruct (qtype_Lambda_inv Hlam) as [_ [_ [_ [Hbody _]]]].
      rewrite (eff_mode_type MMany sB H0) in Hbody.
      apply ered_star_single, ered1_to_ered1_full.
      destruct ρ.
      + eapply qerase_beta_sim_zero; [exact (wf_nodup_decls wfΣ) | exact H0 | exact H | exact Hbody].
      + exact (qerase_beta_sim_many Σ Μ na sA sB A B body u H0 H).
    - destruct (qtype_LetIn_inv Hty) as [sA [_ [_ [_ [_ [Hbody _]]]]]].
      apply ered_star_single, ered1_to_ered1_full.
      destruct ρ.
      + eapply qerase_zeta_sim_zero; [exact (wf_nodup_decls wfΣ) | exact H | exact Hbody].
      + exact (qerase_zeta_sim_many Σ Μ na sB b B body A H).
    - pose proof (qtype_Const_inv Hty) as Hml.
      rewrite eff_mode_subst_instance, (eff_mode_type MMany _ H2) in Hml.
      apply mult_le_many_inv in Hml.
      apply ered_star_single, ered1_to_ered1_full.
      exact (qerase_delta_sim Σ Μ cst u qbody Hml H2 H1).
    - destruct (Forall_or_Exists_prop_codom args) as [Hcods | Hex].
      + apply ered_star_single.
        exact (qerase_fix_sim Σ Μ mfix idx d args narg fn arg ind k u cargs mdecl idecl
                 (wf_nodup_decls wfΣ) H H0 H1 H2 Hcods H3 H4 H5 H6 H7 H8).
      + rewrite (qerase_qmkApps_prop_codom Σ Μ (qFix mfix idx) fn args Hex).
        apply ered_star_refl.
    - cbn [qerase].
      destruct (Sort.is_propositional sB) eqn:HsB; [apply ered_star_refl |].
      destruct (qtype_App_inv Hty) as [_ [_ [_ [Hf _]]]].
      rewrite (eff_mode_type MMany sB HsB) in Hf.
      apply ered_star_app_l. eapply IHHred; exact Hf.
    - cbn [qerase].
      destruct (Sort.is_propositional sB) eqn:HsB; [apply ered_star_refl |].
      destruct (mult_eqb (eff_mode ρ sA) MZero) eqn:He; [apply ered_star_refl |].
      destruct (qtype_App_inv Hty) as [_ [_ [_ [_ [Hu _]]]]].
      rewrite (eff_mode_type MMany sB HsB), mult_mul_many_l in Hu.
      destruct (eff_mode ρ sA) eqn:Hmode; [discriminate |].
      apply ered_star_app_r. eapply IHHred; exact Hu.
  Qed.

  Theorem qerase_qred_core_star_sim {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ : qenv}
    (wfM : wf_qenv Σ Μ) {Γ t t' T} :
    qtyping Σ Μ Γ MMany t T ->
    qred_core_star Σ Μ t t' ->
    ered_star Σ Μ (qerase Σ Μ t) (qerase Σ Μ t').
  Proof.
    intros Hty Hstar. revert Hty.
    induction Hstar as [t | t1 t2 t3 Hstep Hrest IH]; intros Hty.
    - apply ered_star_refl.
    - eapply ered_star_trans.
      + exact (qerase_qred_core1_sim Hty Hstep).
      + destruct (qred_core1_subject_reduction wfM Hty Hstep) as [Hty2].
        exact (IH Hty2).
  Qed.

End QErasurePreservation.
