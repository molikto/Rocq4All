(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Witness-Free Subject Reduction, Multi-Step Erasure
      Simulation, Adequacy, & Audit 1 Regression Theorems

    Formalizes:
    1. Witness-free computational reduction [qred1 Σ Μ : qterm -> qterm -> Type]
       and [qred_star Σ Μ : qterm -> qterm -> Type] covering all 6 computational
       rules ([qred_beta] at [@ω]/[@0] for ALL domain sorts, [qred_zeta] at
       [@ω]/[@0] for ALL binding sorts, [qred_delta], [qred_proj],
       [qred_iota_type], [qred_iota_transp], [qred_fix]) plus all 5
       evaluation-context congruences ([qred_app_l], [qred_app_r], [qred_let_v],
       [qred_case_c], [qred_proj_c]) with ZERO coherence predicates.
    2. Simultaneous witness-free Subject Reduction and QTT Conversion
       ([qred1_sr_and_conv], [qred1_subject_reduction], [qred1_to_qconv],
       [qred_star_subject_reduction], [qred_star_to_qconv]), plus the
       [SortPropUnique]-free data fragment ([qred1_data], [qred_star_data]).
    3. Propositional non-interference ([qtyping_erase_no_prop_var]) and full
       single-step / multi-step erasure preservation ([qerase_qred1_sim],
       [qerase_qred_star_sim], [qerase_qred_star_data_sim]).
    4. Audit 1 regression theorems ([no_stuck_mult_mismatch],
       [no_proj_mult_laundering], plus [_prop] unconditional variants),
       closed-[Nat] evaluation adequacy & no-[eBox] ([qtt_nat_eval_adequacy]),
       computable evaluator [eeval] with [eeval_sound], and a concrete positive
       data-[iota] test on [Nat]. *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICClosed PCUICOnFreeVars PCUICEquality PCUICCumulativitySpec PCUICTyping
  PCUICGlobalEnv PCUICClosedConv PCUICClosedTyp PCUICWfUniverses PCUICContextConversionTyp
  PCUICWeakeningEnvTyp PCUICWeakeningTyp PCUICUnivSubstitutionConv PCUICAnnotatedCumulTyping
  PCUICConversionBoundary PCUICIrrelevantFields
  PCUICSubslet PCUICSubstitution PCUICCtxInst PCUICAnnotatedSpine
  PCUICGuardObligations PCUICGuardSpecification PCUICAnnotationSkeletonLemmas.
From MetaRocq.QTT Require Export QTTMult QTTSyntax QTTTyping QTTMetatheory QTTConvSound QTTErasure QTTErasureMulti.

Set Default Goal Selector "!".
Abbreviation qconv := (qconv0 qtyping).

(* ========================================================================= *)
(** * Section 1: Global Environment Helpers & Well-Formed QTT Environments   *)
(* ========================================================================= *)

Section GlobalEnvHelpers.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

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

  Lemma qdeclared_inductive_inj {Σ Μ ind mdecl1 idecl1 qmdecl1 qidecl1 mdecl2 idecl2 qmdecl2 qidecl2} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qdeclared_inductive Σ Μ ind mdecl1 idecl1 qmdecl1 qidecl1 ->
    qdeclared_inductive Σ Μ ind mdecl2 idecl2 qmdecl2 qidecl2 ->
    mdecl1 = mdecl2 /\ idecl1 = idecl2 /\ qmdecl1 = qmdecl2 /\ qidecl1 = qidecl2.
  Proof.
    intros Hnd H1 H2.
    destruct (declared_inductive_inj_nodup Hnd H1.(qdi_pcuic) H2.(qdi_pcuic)) as [-> ->].
    pose proof H1.(qdi_mind) as Hm1. rewrite H2.(qdi_mind) in Hm1. injection Hm1 as ->.
    pose proof H1.(qdi_body) as Hb1. rewrite H2.(qdi_body) in Hb1. injection Hb1 as ->.
    repeat split.
  Qed.

  Lemma qdeclared_constructor_inj
    {Σ Μ c mdecl1 idecl1 cdecl1 qmdecl1 qidecl1 qcdecl1 mdecl2 idecl2 cdecl2 qmdecl2 qidecl2 qcdecl2} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qdeclared_constructor Σ Μ c mdecl1 idecl1 cdecl1 qmdecl1 qidecl1 qcdecl1 ->
    qdeclared_constructor Σ Μ c mdecl2 idecl2 cdecl2 qmdecl2 qidecl2 qcdecl2 ->
    mdecl1 = mdecl2 /\ idecl1 = idecl2 /\ cdecl1 = cdecl2 /\
    qmdecl1 = qmdecl2 /\ qidecl1 = qidecl2 /\ qcdecl1 = qcdecl2.
  Proof.
    intros Hnd H1 H2.
    destruct (qdeclared_inductive_inj Hnd H1.(qdc_ind) H2.(qdc_ind)) as [-> [-> [-> ->]]].
    pose proof H1.(qdc_cdecl) as Hc1. rewrite H2.(qdc_cdecl) in Hc1. injection Hc1 as ->.
    pose proof H1.(qdc_qcdecl) as Hqc1. rewrite H2.(qdc_qcdecl) in Hqc1. injection Hqc1 as ->.
    repeat split.
  Qed.

  Lemma qdeclared_projection_inj
    {Σ Μ p mdecl1 idecl1 cdecl1 pdecl1 qmdecl1 qidecl1 qcdecl1 qpdecl1
           mdecl2 idecl2 cdecl2 pdecl2 qmdecl2 qidecl2 qcdecl2 qpdecl2} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qdeclared_projection Σ Μ p mdecl1 idecl1 cdecl1 pdecl1 qmdecl1 qidecl1 qcdecl1 qpdecl1 ->
    qdeclared_projection Σ Μ p mdecl2 idecl2 cdecl2 pdecl2 qmdecl2 qidecl2 qcdecl2 qpdecl2 ->
    mdecl1 = mdecl2 /\ idecl1 = idecl2 /\ cdecl1 = cdecl2 /\ pdecl1 = pdecl2 /\
    qmdecl1 = qmdecl2 /\ qidecl1 = qidecl2 /\ qcdecl1 = qcdecl2 /\ qpdecl1 = qpdecl2.
  Proof.
    intros Hnd H1 H2.
    destruct (qdeclared_constructor_inj Hnd H1.(qdp_ctor) H2.(qdp_ctor))
      as [-> [-> [-> [-> [-> ->]]]]].
    pose proof H1.(qdp_pdecl) as Hp1. rewrite H2.(qdp_pdecl) in Hp1. injection Hp1 as ->.
    pose proof H1.(qdp_qpdecl) as Hqp1. rewrite H2.(qdp_qpdecl) in Hqp1. injection Hqp1 as ->.
    repeat split.
  Qed.

  Lemma wf_ind_npars {Σ : global_env} (wfΣ : wf Σ) {ind mdecl idecl} :
    declared_inductive Σ ind mdecl idecl ->
    ind_npars mdecl = context_assumptions mdecl.(ind_params).
  Proof.
    intros [Hmind _].
    exact (PCUICGlobalEnv.declared_minductive_ind_npars (wfΣ := wfΣ) Hmind).
  Qed.

  Lemma eq_sort_is_propositional {Σ : global_env_ext} {s1 s2} :
    eq_sort Σ s1 s2 ->
    Sort.is_propositional s1 = Sort.is_propositional s2.
  Proof.
    destruct s1, s2; cbn; try reflexivity; intros [].
  Qed.

  Lemma is_propositional_subst_instance u (s : sort) :
    Sort.is_propositional (subst_instance_sort u s) = Sort.is_propositional s.
  Proof.
    destruct s; reflexivity.
  Qed.

  Lemma isSortRel_subst_instance u (s : sort) r :
    isSortRel s r -> isSortRel (subst_instance_sort u s) r.
  Proof.
    destruct s, r; cbn; auto.
  Qed.

  Lemma isSortRel_nonprop_relevant (s : sort) r :
    Sort.is_propositional s = false ->
    isSortRel s r ->
    r = Relevant.
  Proof.
    destruct s, r; cbn; intros H1 H2; try discriminate; try reflexivity; destruct H2.
  Qed.

  Lemma smash_context_app_prefix (Γ1 Γ2 Δ : context) :
    smash_context Γ1 (Γ2 ++ Δ) = smash_context (smash_context Γ1 Γ2) Δ.
  Proof.
    revert Γ1.
    induction Γ2 as [| [na [b|] ty s] Γ2' IH]; intros Γ1; cbn; [reflexivity | apply IH | apply IH].
  Qed.

  Lemma smash_context_in_split (Γ1 Γ2 : context) d :
    In d (smash_context Γ1 Γ2) ->
    (exists d0, In d0 Γ1 /\ d.(decl_sort) = d0.(decl_sort)) \/
    (exists d0, In d0 Γ2 /\ d0.(decl_body) = None /\ d.(decl_sort) = d0.(decl_sort)).
  Proof.
    revert Γ1.
    induction Γ2 as [| [na [b|] ty s] Γ2' IH]; intros Γ1 Hd; cbn in *.
    - left. exists d. split; [exact Hd | reflexivity].
    - destruct (IH _ Hd) as [[d0 [Hd0 Heq]] | [d0 [Hd0 [Hbd Heq]]]].
      + left. unfold subst_context, fold_context_k, mapi in Hd0.
        apply in_rev in Hd0.
        assert (Hmap : forall f (l : context) k (x : context_decl),
          In x (mapi_rec (fun i decl => map_decl (f i) decl) l k) ->
          exists (y : context_decl), In y l /\ x.(decl_sort) = y.(decl_sort)).
        { intros f l. induction l as [| y ys IHy]; intros k x Hx; cbn in *.
          - destruct Hx.
          - destruct Hx as [<- | Hx]; [exists y; split; [left; reflexivity | reflexivity] |].
            destruct (IHy (S k) x Hx) as [z [Hz Heq0]]. exists z; split; [right; exact Hz | exact Heq0]. }
        destruct (Hmap (fun i => subst [b] (i + 0)) (List.rev Γ1) 0 d0 Hd0) as [y [Hy Heqy]].
        exists y. split; [apply in_rev; exact Hy | congruence].
      + right. exists d0. repeat split; [right; exact Hd0 | exact Hbd | exact Heq].
    - destruct (IH _ Hd) as [[d0 [Hd0 Heq]] | [d0 [Hd0 [Hbd Heq]]]].
      + apply in_app_or in Hd0 as [Hd0 | [<- | []]].
        * left. exists d0. split; [exact Hd0 | exact Heq].
        * right. exists {| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |}.
          split; [left; reflexivity | split; [reflexivity | exact Heq]].
      + right. exists d0. repeat split; [right; exact Hd0 | exact Hbd | exact Heq].
  Qed.

  Lemma nth_error_smash_context_prefix (Γ1 Γ2 : context) i x :
    i < #|Γ1| ->
    nth_error (smash_context Γ1 Γ2) i = Some x ->
    exists y, nth_error Γ1 i = Some y /\ x.(decl_sort) = y.(decl_sort).
  Proof.
    revert Γ1 i x.
    induction Γ2 as [| [na [b|] ty s] Γ2' IH]; intros Γ1 i x Hi Hnth; cbn in *.
    - exists x. split; [exact Hnth | reflexivity].
    - destruct (IH (subst_context [b] 0 Γ1) i x ltac:(rewrite subst_context_length; exact Hi) Hnth) as [y [Hy Heq]].
      rewrite nth_error_subst_context in Hy.
      destruct (nth_error Γ1 i) as [z|] eqn:Hz; cbn in Hy; [| discriminate].
      injection Hy as <-. exists z. split; [reflexivity | exact Heq].
    - destruct (IH (Γ1 ++ [{| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |}])
                  i x ltac:(rewrite length_app; cbn; lia) Hnth) as [y [Hy Heq]].
      rewrite nth_error_app1 in Hy by exact Hi.
      exists y. split; [exact Hy | exact Heq].
  Qed.

  Lemma smash_context_firstn_cstr (cargs params : context) k d :
    k < context_assumptions cargs ->
    nth_error (smash_context [] (cargs ++ params)) (context_assumptions cargs - S k) = Some d ->
    exists d0, In d0 cargs /\ d0.(decl_body) = None /\ d.(decl_sort) = d0.(decl_sort).
  Proof.
    intros Hk Hnth.
    rewrite smash_context_app_prefix in Hnth.
    assert (Hlen : #|smash_context [] cargs| = context_assumptions cargs).
    { rewrite smash_context_length. cbn. lia. }
    destruct (nth_error_smash_context_prefix (smash_context [] cargs) params
                (context_assumptions cargs - S k) d ltac:(lia) Hnth) as [y [Hy Heq]].
    pose proof (nth_error_In _ _ Hy) as Hin.
    destruct (smash_context_in_split [] cargs y Hin) as [[d0 [[] _]] | [d0 [Hd0 [Hbd Heq0]]]].
    exists d0. repeat split; [exact Hd0 | exact Hbd | congruence].
  Qed.

  Lemma sorts_local_ctx_all_prop {Σ0 Γ0 Δ us} :
    sorts_local_ctx (lift_typing typing) Σ0 Γ0 Δ us ->
    forallb Sort.is_propositional us = true ->
    forall d, In d Δ -> d.(decl_body) = None -> Sort.is_propositional d.(decl_sort) = true.
  Proof.
    revert us.
    induction Δ as [| [na [b|] ty s] Δ' IH]; intros us Hsl Hall d Hd Hbd; cbn in *.
    - destruct Hd.
    - destruct Hd as [<- | Hd]; [cbn in Hbd; discriminate |].
      destruct Hsl as [Hsl' _]. exact (IH us Hsl' Hall d Hd Hbd).
    - destruct us as [| u us']; [destruct Hsl |].
      cbn in Hall. apply andb_true_iff in Hall as [Hu Hus'].
      destruct Hsl as [Hsl' [_ [Heq]]].
      destruct Hd as [<- | Hd].
      + cbn. subst u. exact Hu.
      + exact (IH us' Hsl' Hus' d Hd Hbd).
  Qed.

  (** In a well-formed PCUIC environment, any declared record projection with a
      non-propositional field sort belongs to a non-propositional record
      inductive ([Sort.is_propositional idecl.(ind_sort) = false]). *)
  Lemma declared_projection_nonprop_ind_sort {Σ : global_env} (wfΣ : wf Σ)
    {p mdecl idecl cdecl pdecl} :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    Sort.is_propositional pdecl.(proj_sort) = false ->
    Sort.is_propositional idecl.(ind_sort) = false.
  Proof.
    intros Hdp Hpsort.
    destruct (Sort.is_propositional idecl.(ind_sort)) eqn:His; [| reflexivity].
    exfalso.
    pose proof (on_declared_projection (wfΣ := wfΣ) Hdp) as [H1 H2].
    destruct H1 as [Hctors Hmind].
    destruct H2 as [Honp [Hk [Hsl Hprojs]]].
    match type of Hsl with
    | match ind_cunivs ?o with _ => _ end => set (oib := o) in *
    end.
    unfold on_projection in Honp.
    destruct (nth_error (smash_context [] (cdecl.(cstr_args) ++ mdecl.(ind_params)))
                (context_assumptions cdecl.(cstr_args) - S p.(proj_arg))) as [d|] eqn:Hnth;
      [| contradiction].
    destruct (smash_context_firstn_cstr cdecl.(cstr_args) mdecl.(ind_params) p.(proj_arg) d Hk Hnth)
      as [d0 [Hd0 [Hbd0 Heq_s0]]].
    destruct Honp as [_ _ Hps_eq _].
    destruct Hprojs as [_ Hnoidx Helim_eq _ _ _].
    assert (Hprop_d0 : Sort.is_propositional d0.(decl_sort) = true).
    - destruct idecl.(ind_sort) as [| | u] eqn:Hs_ind; cbn in His; [| | discriminate].
      + (* sSProp *)
        pose proof (ind_relevance_compat oib) as Hrel_compat.
        rewrite Hs_ind in Hrel_compat.
        assert (Hrel_irr : idecl.(ind_relevance) = Irrelevant).
        { destruct idecl.(ind_relevance); [cbn in Hrel_compat; discriminate | reflexivity]. }
        assert (Hnoind : idecl.(ind_indices) = []).
        { destruct idecl.(ind_indices); [reflexivity | cbn in Hnoidx; lia]. }
        assert (Hdi : declared_inductive Σ p.(proj_ind) mdecl idecl) by exact (proj1 (proj1 Hdp)).
        assert (Hnth0 : nth_error idecl.(ind_ctors) 0 = Some cdecl) by (rewrite Hctors; reflexivity).
        assert (Helim : forall s, is_allowed_ind_elimination idecl.(ind_kelim) s).
        { intro s0. rewrite Helim_eq. reflexivity. }
        pose proof (irrelevant_constructor_fields_no_indices
                      (Σ := (Σ, Monomorphic_ctx)) (wfΣ := wfΣ) Hdi Hrel_irr Helim Hnth0 Hnoind)
          as Happ.
        unfold assumptions_prop in Happ.
        rewrite Forall_forall in Happ.
        pose proof (Happ d0 Hd0 Hbd0) as Hd0_sprop.
        exact (f_equal Sort.is_propositional Hd0_sprop).
      + (* sProp *)
        pose proof (ind_sorts oib) as [_ [Hsorts]].
        rewrite Hs_ind, Helim_eq in Hsorts.
        destruct (ind_cunivs oib) as [| cs [| cs2 rest]] in Hsl, Hsorts;
          [destruct Hsl | | destruct Hsl].
        cbn [Sort.to_family elim_sort_prop_ind ind_eliminations_subset] in Hsorts.
        match type of Hsorts with
        | context[if ?b then _ else _] =>
            destruct b eqn:Hall; [| cbn in Hsorts; discriminate]
        end.
        exact (sorts_local_ctx_all_prop Hsl Hall d0 Hd0 Hbd0).
    - rewrite Hps_eq, Heq_s0, Hprop_d0 in Hpsort. discriminate.
  Qed.

  (** ** Well-Formed QTT No-Let Local Contexts & Full QTT Environment *)

  Inductive qwf_local_no_lets (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext) : qcontext -> Type :=
  | qwfl_nil : qwf_local_no_lets Σ Μ Γ []
  | qwfl_vass na ρ s A Δ :
      qwf_local_no_lets Σ Μ Γ Δ ->
      qtyping Σ Μ (Δ ++ Γ) MZero A (qSort s) ->
      Box (isSortRel s na.(binder_relevance)) ->
      qwf_local_no_lets Σ Μ Γ (qvass na ρ s A :: Δ).

  (** QTT well-formedness of declared record projection and field types in [Μ]:
      1. Every declared projection type is QTT-sorted in the record scrutinee
         context (with compatible sort relevance).
      2. For let-free record parameter/field telescopes, the instantiated
         parameter+field telescope is QTT-well-formed ([qwf_local_no_lets]).
      3. Every earlier projection index [k < p.(proj_arg)] of the same record is
         likewise declared in [Μ]. *)
  Definition wf_qenv_proj_types (Σ : global_env_ext) (Μ : qenv) : Type :=
    forall p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl u Γ pars,
      qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
      wf_local Σ (forget_ctx Γ) ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      #|pars| = ind_npars mdecl ->
      qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T)
        Γ MZero pars (List.rev (qsubst_instance_ctx u qmdecl.(qind_params))) ->
      let ind_sort_u := subst_instance_sort u idecl.(ind_sort) in
      (qtyping Σ Μ
         (qvass (mkBindAnn nAnon idecl.(ind_relevance)) MZero ind_sort_u (qInd p.(proj_ind) u pars) :: Γ)
         MZero (qsubst (List.rev pars) 1 (qsubst_instance u qpdecl.(qproj_type)))
         (qSort (subst_instance_sort u pdecl.(proj_sort))) ×
       Box (isSortRel ind_sort_u idecl.(ind_relevance))) ×
      ((qcontext_no_lets qmdecl.(qind_params) = true ->
        qcontext_no_lets qcdecl.(qcstr_args) = true ->
        qwf_local_no_lets Σ Μ Γ
          (qsubst_instance_ctx u (qcdecl.(qcstr_args) ++ qmdecl.(qind_params)))) ×
       (forall k, k < p.(proj_arg) ->
         { pk : projection_body & { qpk : qprojection_body &
           qdeclared_projection Σ Μ (mkProjection p.(proj_ind) p.(proj_npars) k)
             mdecl idecl cdecl pk qmdecl qidecl qcdecl qpk } })).

  Definition wf_qenv_full (Σ : global_env_ext) (Μ : qenv) : Type :=
    wf_qenv Σ Μ × wf_qenv_proj_types Σ Μ.

End GlobalEnvHelpers.

(* ========================================================================= *)
(** * Section 2: Witness-Free Computational Reduction ([qred1], [qred_star]) *)
(* ========================================================================= *)

(** One-step computational reduction on QTT terms, living in [Type] so that
    Subject Reduction and QTT Conversion return unsquashed derivations while
    [Prop]-valued erasure simulation also eliminates it directly.

    All 12 constructors are completely witness-free (ZERO coherence predicates,
    ZERO side-conditions on the 5 evaluation-context congruences, ZERO
    non-propositional domain restriction on [qred_beta]/[qred_zeta], and ZERO
    non-propositional field restriction on [qred_iota_type]). *)
Inductive qred1 (Σ : global_env_ext) (Μ : qenv) : qterm -> qterm -> Type :=
| qred_beta na ρ sA sB A B body u :
    Sort.is_propositional sB = false ->
    qred1 Σ Μ (qApp na ρ sA sB A B (qLambda na ρ sA sB A B body) u) (qsubst1 u 0 body)

| qred_zeta na ρ sB sT b B body T :
    Sort.is_propositional sT = false ->
    qred1 Σ Μ (qLetIn na ρ sB sT b B body T) (qsubst1 b 0 body)

| qred_delta cst decl body qbody u :
    declared_constant Σ cst decl ->
    decl.(cst_body) = Some body ->
    qenv_const_body Μ cst = Some qbody ->
    Sort.is_propositional (qenv_const_sort Μ cst) = false ->
    qred1 Σ Μ (qConst cst u) (qsubst_instance u qbody)

| qred_proj p u pars fm s args arg mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl :
    qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
    qcontext_no_lets qmdecl.(qind_params) = true ->
    qcontext_no_lets qcdecl.(qcstr_args) = true ->
    Sort.is_propositional s = false ->
    qcstr_node_type p.(proj_ind) qmdecl qcdecl u args = qInd p.(proj_ind) u pars ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    qred1 Σ Μ (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u args)) arg

| qred_iota_type ci p k args brs br mdecl idecl cdecl qmdecl qidecl qcdecl :
    qdeclared_constructor Σ Μ (ci.(ci_ind), k) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    nth_error brs k = Some br ->
    qcontext_no_lets qmdecl.(qind_params) = true ->
    qcontext_no_lets br.(qb_ctx) = true ->
    Sort.is_propositional p.(qpsort) = false ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    qcstr_node_type ci.(ci_ind) qmdecl qcdecl p.(qpuinst) args =
      qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ p.(qpindices)) ->
    qred1 Σ Μ (qCase ci p (qConstruct ci.(ci_ind) k p.(qpuinst) args) brs)
              (qiota_red ci.(ci_npar) p args br)

| qred_iota_transp ci p args br mdecl idecl cdecl qmdecl qidecl qcdecl :
    qdeclared_constructor Σ Μ (ci.(ci_ind), 0) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    qcontext_no_lets qmdecl.(qind_params) = true ->
    Sort.is_propositional p.(qpsort) = false ->
    Sort.is_propositional idecl.(ind_sort) = true ->
    idecl.(ind_relevance) = Relevant ->
    br.(qb_ctx) = [] ->
    qcstr_node_type ci.(ci_ind) qmdecl qcdecl p.(qpuinst) args =
      qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ p.(qpindices)) ->
    qred1 Σ Μ (qCase ci p (qConstruct ci.(ci_ind) 0 p.(qpuinst) args) [br])
              (qiota_red ci.(ci_npar) p args br)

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
    qred1 Σ Μ u u' ->
    qred1 Σ Μ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f u')

| qred_let_v na ρ sB sT b b' B body T :
    qred1 Σ Μ b b' ->
    qred1 Σ Μ (qLetIn na ρ sB sT b B body T) (qLetIn na ρ sB sT b' B body T)

| qred_case_c ci p c c' brs :
    qred1 Σ Μ c c' ->
    qred1 Σ Μ (qCase ci p c brs) (qCase ci p c' brs)

| qred_proj_c p u pars fm s c c' :
    qred1 Σ Μ c c' ->
    qred1 Σ Μ (qProj p u pars fm s c) (qProj p u pars fm s c').

Inductive qred_star (Σ : global_env_ext) (Μ : qenv) : qterm -> qterm -> Type :=
| qred_star_refl t : qred_star Σ Μ t t
| qred_star_step t t' t'' : qred1 Σ Μ t t' -> qred_star Σ Μ t' t'' -> qred_star Σ Μ t t''.

Lemma qred_star_single {Σ Μ t t'} :
  qred1 Σ Μ t t' -> qred_star Σ Μ t t'.
Proof.
  intros H. exact (qred_star_step Σ Μ _ _ _ H (qred_star_refl Σ Μ _)).
Qed.

Lemma qred_star_trans {Σ Μ t1 t2 t3} :
  qred_star Σ Μ t1 t2 -> qred_star Σ Μ t2 t3 -> qred_star Σ Μ t1 t3.
Proof.
  intros H1 H2. induction H1 as [t | t1 t2 t2' Hstep _ IH].
  - exact H2.
  - exact (qred_star_step Σ Μ _ _ _ Hstep (IH H2)).
Qed.

Lemma qred_star_app_l {Σ Μ na ρ sA sB A B f f' u} :
  qred_star Σ Μ f f' ->
  qred_star Σ Μ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f' u).
Proof.
  intros H. induction H; [apply qred_star_refl |].
  eapply qred_star_step; [apply qred_app_l; eassumption | exact IHqred_star].
Qed.

Lemma qred_star_app_r {Σ Μ na ρ sA sB A B f u u'} :
  qred_star Σ Μ u u' ->
  qred_star Σ Μ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f u').
Proof.
  intros H. induction H; [apply qred_star_refl |].
  eapply qred_star_step; [apply qred_app_r; eassumption | exact IHqred_star].
Qed.

Lemma qred_star_let_v {Σ Μ na ρ sB sT b b' B body T} :
  qred_star Σ Μ b b' ->
  qred_star Σ Μ (qLetIn na ρ sB sT b B body T) (qLetIn na ρ sB sT b' B body T).
Proof.
  intros H. induction H; [apply qred_star_refl |].
  eapply qred_star_step; [apply qred_let_v; eassumption | exact IHqred_star].
Qed.

Lemma qred_star_case_c {Σ Μ ci p c c' brs} :
  qred_star Σ Μ c c' ->
  qred_star Σ Μ (qCase ci p c brs) (qCase ci p c' brs).
Proof.
  intros H. induction H; [apply qred_star_refl |].
  eapply qred_star_step; [apply qred_case_c; eassumption | exact IHqred_star].
Qed.

Lemma qred_star_proj_c {Σ Μ p u pars fm s c c'} :
  qred_star Σ Μ c c' ->
  qred_star Σ Μ (qProj p u pars fm s c) (qProj p u pars fm s c').
Proof.
  intros H. induction H; [apply qred_star_refl |].
  eapply qred_star_step; [apply qred_proj_c; eassumption | exact IHqred_star].
Qed.

(** ** [SortPropUnique]-Free Data Fragment ([qred1_data], [qred_star_data])

    Data programs whose beta/zeta redexes bind non-propositional domains, whose
    [iota_type] constructors carry non-propositional fields, and whose mutual
    fixpoint blocks have non-propositional definitions satisfy BOTH Subject
    Reduction AND Multi-Step Erasure Simulation with ZERO [SortPropUnique] /
    normalization hypothesis! *)
Inductive qred1_data (Σ : global_env_ext) (Μ : qenv) : qterm -> qterm -> Type :=
| qred_data_beta na ρ sA sB A B body u :
    Sort.is_propositional sA = false ->
    Sort.is_propositional sB = false ->
    qred1_data Σ Μ (qApp na ρ sA sB A B (qLambda na ρ sA sB A B body) u) (qsubst1 u 0 body)

| qred_data_zeta na ρ sB sT b B body T :
    Sort.is_propositional sB = false ->
    Sort.is_propositional sT = false ->
    qred1_data Σ Μ (qLetIn na ρ sB sT b B body T) (qsubst1 b 0 body)

| qred_data_delta cst decl body qbody u :
    declared_constant Σ cst decl ->
    decl.(cst_body) = Some body ->
    qenv_const_body Μ cst = Some qbody ->
    Sort.is_propositional (qenv_const_sort Μ cst) = false ->
    qred1_data Σ Μ (qConst cst u) (qsubst_instance u qbody)

| qred_data_proj p u pars fm s args arg mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl :
    qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
    qcontext_no_lets qmdecl.(qind_params) = true ->
    qcontext_no_lets qcdecl.(qcstr_args) = true ->
    Sort.is_propositional s = false ->
    qcstr_node_type p.(proj_ind) qmdecl qcdecl u args = qInd p.(proj_ind) u pars ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    qred1_data Σ Μ (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u args)) arg

| qred_data_iota_type ci p k args brs br mdecl idecl cdecl qmdecl qidecl qcdecl :
    qdeclared_constructor Σ Μ (ci.(ci_ind), k) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    nth_error brs k = Some br ->
    qcontext_no_lets qmdecl.(qind_params) = true ->
    qcontext_no_lets br.(qb_ctx) = true ->
    Sort.is_propositional p.(qpsort) = false ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    Forall (fun b => b = false) (ctor_field_is_prop cdecl) ->
    qcstr_node_type ci.(ci_ind) qmdecl qcdecl p.(qpuinst) args =
      qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ p.(qpindices)) ->
    qred1_data Σ Μ (qCase ci p (qConstruct ci.(ci_ind) k p.(qpuinst) args) brs)
                   (qiota_red ci.(ci_npar) p args br)

| qred_data_iota_transp ci p args br mdecl idecl cdecl qmdecl qidecl qcdecl :
    qdeclared_constructor Σ Μ (ci.(ci_ind), 0) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    qcontext_no_lets qmdecl.(qind_params) = true ->
    Sort.is_propositional p.(qpsort) = false ->
    Sort.is_propositional idecl.(ind_sort) = true ->
    idecl.(ind_relevance) = Relevant ->
    br.(qb_ctx) = [] ->
    qcstr_node_type ci.(ci_ind) qmdecl qcdecl p.(qpuinst) args =
      qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ p.(qpindices)) ->
    qred1_data Σ Μ (qCase ci p (qConstruct ci.(ci_ind) 0 p.(qpuinst) args) [br])
                   (qiota_red ci.(ci_npar) p args br)

| qred_data_fix mfix idx d narg fn args arg ind k u cargs mdecl idecl :
    nth_error mfix idx = Some d ->
    Forall (fun d0 => Sort.is_propositional d0.(qdef_sort) = false) mfix ->
    qerase Σ Μ d.(qdef_body) <> eBox ->
    qunfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some arg ->
    arg.(qaa_mult) = MMany ->
    Sort.is_propositional arg.(qaa_sdom) = false ->
    arg.(qaa_arg) = qConstruct ind k u cargs ->
    declared_inductive Σ.1 ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    qred1_data Σ Μ (qmkApps (qFix mfix idx) args) (qmkApps fn args)

| qred_data_app_l na ρ sA sB A B f f' u :
    qred1_data Σ Μ f f' ->
    qred1_data Σ Μ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f' u)

| qred_data_app_r na ρ sA sB A B f u u' :
    qred1_data Σ Μ u u' ->
    qred1_data Σ Μ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f u')

| qred_data_let_v na ρ sB sT b b' B body T :
    qred1_data Σ Μ b b' ->
    qred1_data Σ Μ (qLetIn na ρ sB sT b B body T) (qLetIn na ρ sB sT b' B body T)

| qred_data_case_c ci p c c' brs :
    qred1_data Σ Μ c c' ->
    qred1_data Σ Μ (qCase ci p c brs) (qCase ci p c' brs)

| qred_data_proj_c p u pars fm s c c' :
    qred1_data Σ Μ c c' ->
    qred1_data Σ Μ (qProj p u pars fm s c) (qProj p u pars fm s c').

Inductive qred_star_data (Σ : global_env_ext) (Μ : qenv) : qterm -> qterm -> Type :=
| qred_star_data_refl t : qred_star_data Σ Μ t t
| qred_star_data_step t t' t'' :
    qred1_data Σ Μ t t' -> qred_star_data Σ Μ t' t'' -> qred_star_data Σ Μ t t''.

Lemma qred1_data_to_qred1 {Σ Μ t t'} :
  qred1_data Σ Μ t t' -> qred1 Σ Μ t t'.
Proof.
  intros H. induction H.
  - apply qred_beta; assumption.
  - apply qred_zeta; assumption.
  - eapply qred_delta; eassumption.
  - eapply qred_proj; eassumption.
  - eapply qred_iota_type; eassumption.
  - eapply qred_iota_transp; eassumption.
  - eapply qred_fix; try eassumption.
    rewrite Forall_forall in f. exact (f _ (nth_error_In _ _ e)).
  - apply qred_app_l; assumption.
  - apply qred_app_r; assumption.
  - apply qred_let_v; assumption.
  - apply qred_case_c; assumption.
  - apply qred_proj_c; assumption.
Qed.

Lemma qred_star_data_to_qred_star {Σ Μ t t'} :
  qred_star_data Σ Μ t t' -> qred_star Σ Μ t t'.
Proof.
  intros H. induction H; [apply qred_star_refl |].
  eapply qred_star_step; [apply qred1_data_to_qred1; eassumption | exact IHqred_star_data].
Qed.

(* ========================================================================= *)
(** * Section 3: Conversion, Context Conversion, Multi-Step Subst-Congruence,
      and Case Motive Spine Helpers                                          *)
(* ========================================================================= *)

Section ConversionAndContextHelpers.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

  Lemma qconv_ctx_inst_refl {Σ : global_env_ext} {Μ Γ args Δ} :
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ MZero args Δ ->
    qconv_ctx_inst (fun Γ' t1 t2 T => qconv Σ Μ Γ' t1 t2 T) Γ args args Δ.
  Proof.
    intros H. induction H as [| na ρ s t i inst Δ Hty Hrest IH | na ρ s b t inst Δ Hrest IH]; constructor.
    - apply qconv_Refl. rewrite mult_mul_zero_l, eff_mode_zero in Hty. exact Hty.
    - exact IH.
    - exact IH.
  Qed.

  Lemma qconv_trans_wf {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ t u v A} :
    wf_local Σ (forget_ctx Γ) ->
    qconv Σ Μ Γ t u A ->
    qconv Σ Μ Γ u v A ->
    qconv Σ Μ Γ t v A.
  Proof.
    intros Hwf H1 H2.
    eapply qconv_Trans; [exact (wf_local_closed_context Hwf) | exact H1 | exact H2].
  Qed.

  (** Single-variable substitution congruence for [qvass] into a sort-typed term. *)
  Lemma qconv_subst1_vass_sort {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ na ρ sA sB A u u' t} :
    qtyping Σ Μ Γ MZero A (qSort sA) ->
    Box (isSortRel sA na.(binder_relevance)) ->
    qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero t (qSort sB) ->
    qtyping Σ Μ Γ MZero u A ->
    qtyping Σ Μ Γ MZero u' A ->
    qconv Σ Μ Γ u u' A ->
    qconv Σ Μ Γ (qsubst1 u 0 t) (qsubst1 u' 0 t) (qSort sB).
  Proof.
    intros HA Hrel Ht Hu Hu' Huu'.
    pose proof (typing_wf_local (forget_typing HA)) as HwfΓ.
    pose proof (typing_wf_local (forget_typing Ht)) as Hwf_ext.
    pose proof (typing_wf_sort wfΣ (forget_typing Ht)) as HwsB.
    pose proof (typing_wf_sort wfΣ (forget_typing HA)) as HwsA.
    assert (HsortB : qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero (qSort sB) (qSort (Sort.super sB))).
    { apply qtype_Sort; [exact Hwf_ext | exact HwsB]. }
    assert (Hlam : qtyping Σ Μ Γ MZero
                     (qLambda na ρ sA (Sort.super sB) A (qSort sB) t)
                     (qProd na ρ sA (Sort.super sB) A (qSort sB))).
    { apply qtype_Lambda; [exact HA | exact Hrel | exact HsortB |].
      rewrite eff_mode_zero. exact Ht. }
    assert (Hbeta1 : qconv Σ Μ Γ
                       (qApp na ρ sA (Sort.super sB) A (qSort sB)
                          (qLambda na ρ sA (Sort.super sB) A (qSort sB) t) u)
                       (qsubst1 u 0 t) (qSort sB)).
    { change (qSort sB) with (qsubst1 u 0 (qSort sB)).
      eapply qconv_Beta; [exact HA | exact Hrel | exact HsortB | exact Ht | exact Hu | exact Hlam]. }
    assert (Hbeta2 : qconv Σ Μ Γ
                       (qApp na ρ sA (Sort.super sB) A (qSort sB)
                          (qLambda na ρ sA (Sort.super sB) A (qSort sB) t) u')
                       (qsubst1 u' 0 t) (qSort sB)).
    { change (qSort sB) with (qsubst1 u' 0 (qSort sB)).
      eapply qconv_Beta; [exact HA | exact Hrel | exact HsortB | exact Ht | exact Hu' | exact Hlam]. }
    assert (Happ : qconv Σ Μ Γ
                     (qApp na ρ sA (Sort.super sB) A (qSort sB)
                        (qLambda na ρ sA (Sort.super sB) A (qSort sB) t) u)
                     (qApp na ρ sA (Sort.super sB) A (qSort sB)
                        (qLambda na ρ sA (Sort.super sB) A (qSort sB) t) u')
                     (qSort sB)).
    { change (qSort sB) with (qsubst1 u 0 (qSort sB)).
      eapply qconv_App;
        [reflexivity | apply eq_sort_refl | exact HwsA
        | apply eq_sort_refl | apply wf_sort_super'; exact HwsB
        | exact HA | exact Hrel | apply qconv_Refl; exact HA
        | apply qconv_Refl; exact HsortB
        | apply qconv_Refl; exact Hlam
        | exact Huu']. }
    eapply (qconv_trans_wf HwfΓ); [apply qconv_Sym; exact Hbeta1 |].
    eapply (qconv_trans_wf HwfΓ); [exact Happ | exact Hbeta2].
  Qed.

  (** Single-variable substitution congruence for [qvass] into any typed term. *)
  Lemma qconv_subst1_vass {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ na ρ sA sB A B u u' t} :
    qtyping Σ Μ Γ MZero A (qSort sA) ->
    Box (isSortRel sA na.(binder_relevance)) ->
    qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero B (qSort sB) ->
    qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero t B ->
    qtyping Σ Μ Γ MZero u A ->
    qtyping Σ Μ Γ MZero u' A ->
    qconv Σ Μ Γ u u' A ->
    qconv Σ Μ Γ (qsubst1 u 0 t) (qsubst1 u' 0 t) (qsubst1 u 0 B).
  Proof.
    intros HA Hrel HB Ht Hu Hu' Huu'.
    pose proof (typing_wf_local (forget_typing HA)) as HwfΓ.
    pose proof (typing_wf_sort wfΣ (forget_typing HA)) as HwsA.
    pose proof (typing_wf_sort wfΣ (forget_typing HB)) as HwsB.
    assert (Hlam : qtyping Σ Μ Γ MZero (qLambda na ρ sA sB A B t) (qProd na ρ sA sB A B)).
    { apply qtype_Lambda; [exact HA | exact Hrel | exact HB |].
      rewrite eff_mode_zero. exact Ht. }
    assert (Hbeta1 : qconv Σ Μ Γ
                       (qApp na ρ sA sB A B (qLambda na ρ sA sB A B t) u)
                       (qsubst1 u 0 t) (qsubst1 u 0 B)).
    { eapply qconv_Beta; [exact HA | exact Hrel | exact HB | exact Ht | exact Hu | exact Hlam]. }
    assert (Hbeta2 : qconv Σ Μ Γ
                       (qApp na ρ sA sB A B (qLambda na ρ sA sB A B t) u')
                       (qsubst1 u' 0 t) (qsubst1 u' 0 B)).
    { eapply qconv_Beta; [exact HA | exact Hrel | exact HB | exact Ht | exact Hu' | exact Hlam]. }
    assert (HB_u : qtyping Σ Μ Γ MZero (qsubst1 u 0 B) (qSort sB)).
    { change (qSort sB) with (qsubst1 u 0 (qSort sB)).
      exact (qsubst1_typing_zero Hu HB). }
    assert (HB_conv : qconv Σ Μ Γ (qsubst1 u' 0 B) (qsubst1 u 0 B) (qSort sB)).
    { apply qconv_Sym. exact (qconv_subst1_vass_sort HA Hrel HB Hu Hu' Huu'). }
    assert (Hbeta2' : qconv Σ Μ Γ
                        (qApp na ρ sA sB A B (qLambda na ρ sA sB A B t) u')
                        (qsubst1 u' 0 t) (qsubst1 u 0 B)).
    { eapply qconv_Conv; [exact Hbeta2 | exact HB_u | exact HB_conv]. }
    assert (Happ : qconv Σ Μ Γ
                     (qApp na ρ sA sB A B (qLambda na ρ sA sB A B t) u)
                     (qApp na ρ sA sB A B (qLambda na ρ sA sB A B t) u')
                     (qsubst1 u 0 B)).
    { eapply qconv_App;
        [reflexivity | apply eq_sort_refl | exact HwsA
        | apply eq_sort_refl | exact HwsB
        | exact HA | exact Hrel | apply qconv_Refl; exact HA
        | apply qconv_Refl; exact HB
        | apply qconv_Refl; exact Hlam
        | exact Huu']. }
    eapply (qconv_trans_wf HwfΓ); [apply qconv_Sym; exact Hbeta1 |].
    eapply (qconv_trans_wf HwfΓ); [exact Happ | exact Hbeta2'].
  Qed.

  (** Single-variable substitution congruence for [qvdef] into a sort-typed term
      (used by [qred_let_v]). *)
  Lemma qconv_subst1_let_sort {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ na ρ sB sT b b' B T} :
    qtyping Σ Μ Γ MZero B (qSort sB) ->
    Box (isSortRel sB na.(binder_relevance)) ->
    qtyping Σ Μ Γ MZero b B ->
    qtyping Σ Μ Γ MZero b' B ->
    qconv Σ Μ Γ b b' B ->
    qtyping Σ Μ (qvdef na ρ sB b B :: Γ) MZero T (qSort sT) ->
    qtyping Σ Μ (qvdef na ρ sB b' B :: Γ) MZero T (qSort sT) ->
    qconv Σ Μ Γ (qsubst1 b 0 T) (qsubst1 b' 0 T) (qSort sT).
  Proof.
    intros HB Hrel Hb Hb' Hbb' HT HT'.
    pose proof (typing_wf_local (forget_typing HB)) as HwfΓ.
    pose proof (typing_wf_local (forget_typing HT)) as Hwf_ext.
    pose proof (typing_wf_local (forget_typing HT')) as Hwf_ext'.
    pose proof (typing_wf_sort wfΣ (forget_typing HB)) as HwsB.
    pose proof (typing_wf_sort wfΣ (forget_typing HT)) as HwsT.
    assert (HsT : qtyping Σ Μ (qvdef na ρ sB b B :: Γ) MZero (qSort sT) (qSort (Sort.super sT)))
      by (apply qtype_Sort; [exact Hwf_ext | exact HwsT]).
    assert (HsT' : qtyping Σ Μ (qvdef na ρ sB b' B :: Γ) MZero (qSort sT) (qSort (Sort.super sT)))
      by (apply qtype_Sort; [exact Hwf_ext' | exact HwsT]).
    assert (Hz1 : qconv Σ Μ Γ (qLetIn na ρ sB (Sort.super sT) b B T (qSort sT)) (qsubst1 b 0 T) (qSort sT)).
    { change (qSort sT) with (qsubst1 b 0 (qSort sT)).
      eapply qconv_Zeta; [exact Hb | exact HB | exact Hrel | exact HT | exact HsT]. }
    assert (Hz2 : qconv Σ Μ Γ (qLetIn na ρ sB (Sort.super sT) b' B T (qSort sT)) (qsubst1 b' 0 T) (qSort sT)).
    { change (qSort sT) with (qsubst1 b' 0 (qSort sT)).
      eapply qconv_Zeta; [exact Hb' | exact HB | exact Hrel | exact HT' | exact HsT']. }
    assert (Hlet : qconv Σ Μ Γ
                     (qLetIn na ρ sB (Sort.super sT) b B T (qSort sT))
                     (qLetIn na ρ sB (Sort.super sT) b' B T (qSort sT)) (qSort sT)).
    { change (qSort sT) with (qsubst1 b 0 (qSort sT)).
      eapply qconv_LetIn;
        [reflexivity | apply eq_sort_refl | exact HwsB
        | apply eq_sort_refl | apply wf_sort_super'; exact HwsT
        | exact Hb | exact HB | exact Hrel | exact Hbb'
        | apply qconv_Refl; exact HB
        | apply qconv_Refl; exact HsT
        | apply qconv_Refl; exact HT]. }
    eapply (qconv_trans_wf HwfΓ); [apply qconv_Sym; exact Hz1 |].
    eapply (qconv_trans_wf HwfΓ); [exact Hlet | exact Hz2].
  Qed.

  (** ** QTT Context Conversion ([qctx_conv]) for Both [qvass] and [qvdef] *)

  Inductive qctx_conv (Σ : global_env_ext) (Μ : qenv) : qcontext -> qcontext -> Type :=
  | qcc_nil : qctx_conv Σ Μ [] []
  | qcc_same d Γ1 Γ2 :
      qctx_conv Σ Μ Γ1 Γ2 ->
      wf_local Σ (forget_ctx (d :: Γ1)) ->
      wf_local Σ (forget_ctx (d :: Γ2)) ->
      qctx_conv Σ Μ (d :: Γ1) (d :: Γ2)
  | qcc_vass na ρ s A1 A2 Γ1 Γ2 :
      qctx_conv Σ Μ Γ1 Γ2 ->
      qtyping Σ Μ Γ1 MZero A1 (qSort s) ->
      qtyping Σ Μ Γ1 MZero A2 (qSort s) ->
      qtyping Σ Μ Γ2 MZero A1 (qSort s) ->
      qtyping Σ Μ Γ2 MZero A2 (qSort s) ->
      Box (isSortRel s na.(binder_relevance)) ->
      qconv Σ Μ Γ1 A1 A2 (qSort s) ->
      qconv Σ Μ Γ2 A1 A2 (qSort s) ->
      qctx_conv Σ Μ (qvass na ρ s A1 :: Γ1) (qvass na ρ s A2 :: Γ2)
  | qcc_vdef na ρ s b1 b2 B Γ1 Γ2 :
      qctx_conv Σ Μ Γ1 Γ2 ->
      qtyping Σ Μ Γ1 MZero B (qSort s) ->
      qtyping Σ Μ Γ2 MZero B (qSort s) ->
      Box (isSortRel s na.(binder_relevance)) ->
      qtyping Σ Μ Γ1 MZero b1 B ->
      qtyping Σ Μ Γ1 MZero b2 B ->
      qtyping Σ Μ Γ2 MZero b1 B ->
      qtyping Σ Μ Γ2 MZero b2 B ->
      qconv Σ Μ Γ1 b1 b2 B ->
      qconv Σ Μ Γ2 b1 b2 B ->
      qctx_conv Σ Μ (qvdef na ρ s b1 B :: Γ1) (qvdef na ρ s b2 B :: Γ2).

  Lemma qctx_conv_refl {Σ Μ Γ} :
    wf_local Σ (forget_ctx Γ) ->
    qctx_conv Σ Μ Γ Γ.
  Proof.
    induction Γ as [| d Γ' IH]; intros Hwf; [constructor |].
    inversion Hwf; subst; (apply qcc_same; [apply IH; assumption | exact Hwf | exact Hwf]).
  Qed.

  Lemma qctx_conv_sym {Σ Μ Γ1 Γ2} :
    qctx_conv Σ Μ Γ1 Γ2 -> qctx_conv Σ Μ Γ2 Γ1.
  Proof.
    intros H. induction H.
    - constructor.
    - apply qcc_same; assumption.
    - eapply qcc_vass; try eassumption; apply qconv_Sym; assumption.
    - eapply qcc_vdef; try eassumption; apply qconv_Sym; assumption.
  Qed.

  Lemma wf_local_qvass {Σ Μ Γ na ρ s A} :
    wf_local Σ (forget_ctx Γ) ->
    qtyping Σ Μ Γ MZero A (qSort s) ->
    isSortRel s na.(binder_relevance) ->
    wf_local Σ (forget_ctx (qvass na ρ s A :: Γ)).
  Proof.
    intros Hwf HA Hrel.
    cbn [forget_ctx List.map]. constructor; [exact Hwf |].
    split; [exact tt | exists s; repeat split; [exact (forget_typing HA) | exact Hrel]].
  Qed.

  Lemma wf_local_qvdef {Σ Μ Γ σ na ρ s b B} :
    wf_local Σ (forget_ctx Γ) ->
    qtyping Σ Μ Γ σ b B ->
    qtyping Σ Μ Γ MZero B (qSort s) ->
    isSortRel s na.(binder_relevance) ->
    wf_local Σ (forget_ctx (qvdef na ρ s b B :: Γ)).
  Proof.
    intros Hwf Hb HB Hrel.
    cbn [forget_ctx List.map]. constructor; [exact Hwf |].
    split; [exact (forget_typing Hb) | exists s; repeat split; [exact (forget_typing HB) | exact Hrel]].
  Qed.

  Lemma qctx_conv_wf {Σ Μ Γ1 Γ2} :
    qctx_conv Σ Μ Γ1 Γ2 ->
    wf_local Σ (forget_ctx Γ1) × wf_local Σ (forget_ctx Γ2).
  Proof.
    intros H. induction H as [
      | d Γ1 Γ2 _ _ Hwf1 Hwf2
      | na ρ s A1 A2 Γ1 Γ2 _ [Hwf1 Hwf2] HA11 _ _ HA22 [Hrel] _ _
      | na ρ s b1 b2 B Γ1 Γ2 _ [Hwf1 Hwf2] HB1 HB2 [Hrel] Hb11 _ _ Hb22 _ _
    ].
    - split; constructor.
    - split; assumption.
    - split; [exact (wf_local_qvass Hwf1 HA11 Hrel) | exact (wf_local_qvass Hwf2 HA22 Hrel)].
    - split; [exact (wf_local_qvdef Hwf1 Hb11 HB1 Hrel) | exact (wf_local_qvdef Hwf2 Hb22 HB2 Hrel)].
  Qed.

  Lemma qctx_conv_forget {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ1 Γ2} :
    qctx_conv Σ Μ Γ1 Γ2 ->
    conv_ctx Σ (forget_ctx Γ1) (forget_ctx Γ2).
  Proof.
    intros H. induction H as [
      | d Γ1 Γ2 Hcc IH Hwf1 Hwf2
      | na ρ s A1 A2 Γ1 Γ2 Hcc IH HA11 HA21 HA12 HA22 [Hrel] Hc1 Hc2
      | na ρ s b1 b2 B Γ1 Γ2 Hcc IH HB1 HB2 [Hrel] Hb11 Hb21 Hb12 Hb22 Hc1 Hc2
    ].
    - constructor.
    - cbn [forget_ctx List.map]. constructor; [exact IH |].
      destruct d as [na ρ ds [b|] ty]; cbn [forget_decl].
      + inversion Hwf1; subst.
        match goal with H : lift_typing0 _ _ |- _ => destruct H as [Hbd [s0 [Hty [[Heq _]]]]] end.
        cbn in Hbd, Hty, Heq. subst s0.
        constructor; [reflexivity | apply eq_sort_refl
                     | split; [apply conv_Refl; exact Hbd | exact Hbd]
                     | split; [apply conv_Refl; exact Hty | exact Hty]].
      + inversion Hwf1; subst.
        match goal with H : lift_typing0 _ _ |- _ => destruct H as [_ [s0 [Hty [[Heq _]]]]] end.
        cbn in Hty, Heq. subst s0.
        constructor; [reflexivity | apply eq_sort_refl
                     | split; [apply conv_Refl; exact Hty | exact Hty]].
    - cbn [forget_ctx List.map]. constructor; [exact IH |].
      constructor; [reflexivity | apply eq_sort_refl |].
      split; [exact (forget_qconv Hc1) | exact (forget_typing HA21)].
    - cbn [forget_ctx List.map]. constructor; [exact IH |].
      constructor; [reflexivity | apply eq_sort_refl
                   | split; [exact (forget_qconv Hc1) | exact (forget_typing Hb21)]
                   | split; [apply conv_Refl; exact (forget_typing HB1) | exact (forget_typing HB1)]].
  Qed.

  Lemma qctx_conv_app_same {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Δ Γ1 Γ2} :
    qctx_conv Σ Μ Γ1 Γ2 ->
    wf_local Σ (forget_ctx (Δ ++ Γ1)) ->
    qctx_conv Σ Μ (Δ ++ Γ1) (Δ ++ Γ2).
  Proof.
    intros Hcc Hwf.
    pose proof (snd (qctx_conv_wf Hcc)) as Hwf2.
    pose proof (qctx_conv_forget (qctx_conv_sym Hcc)) as Hfc.
    induction Δ as [| d Δ' IH]; cbn [app] in *; [exact Hcc |].
    assert (Hwf' : wf_local Σ (forget_ctx (Δ' ++ Γ1))).
    { inversion Hwf; assumption. }
    assert (Hwf2_d : wf_local Σ (forget_ctx (d :: Δ' ++ Γ2))).
    { change (d :: Δ' ++ Γ1) with ((d :: Δ') ++ Γ1) in Hwf.
      rewrite forget_ctx_app in Hwf.
      pose proof (fst (context_conversion_wf_local Hfc Hwf2 Hwf)) as H2.
      change (d :: Δ' ++ Γ2) with ((d :: Δ') ++ Γ2).
      rewrite forget_ctx_app. exact H2. }
    apply qcc_same; [apply IH; exact Hwf' | exact Hwf | exact Hwf2_d].
  Qed.

  Lemma qctx_conv_Rel_typing {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ1 Γ2 σ n decl} :
    qctx_conv Σ Μ Γ1 Γ2 ->
    nth_error Γ1 n = Some decl ->
    mult_le (eff_mode σ decl.(qd_sort)) decl.(qd_mult) = true ->
    qtyping Σ Μ Γ2 σ (qRel n) (qlift0 (S n) decl.(qd_type)).
  Proof.
    intros Hcc. revert n decl.
    induction Hcc as [
      | d Γ1 Γ2 Hcc IH Hwf1 Hwf2
      | na ρ s A1 A2 Γ1 Γ2 Hcc IH HA11 HA21 HA12 HA22 [Hrel] Hc1 Hc2
      | na ρ s b1 b2 B Γ1 Γ2 Hcc IH HB1 HB2 [Hrel] Hb11 Hb21 Hb12 Hb22 Hc1 Hc2
    ]; intros [| n'] decl Hnth Hml; cbn in Hnth; try discriminate.
    - injection Hnth as <-. eapply qtype_Rel; [exact Hwf2 | reflexivity | exact Hml].
    - pose proof (IH n' decl Hnth Hml) as Hrec.
      pose proof (qlift0_typing (Δ := [d]) Hwf2 Hrec) as Hwk.
      cbn [length] in Hwk. change (qlift0 1 (qRel n')) with (qRel (S n')) in Hwk.
      rewrite <- (qsimpl_lift0 decl.(qd_type) (S n')) in Hwk.
      exact Hwk.
    - injection Hnth as <-. cbn [qd_type qd_sort qd_mult] in *.
      assert (Hwf2 : wf_local Σ (forget_ctx (qvass na ρ s A2 :: Γ2)))
        by exact (wf_local_qvass (snd (qctx_conv_wf Hcc)) HA22 Hrel).
      assert (Hrel0 : qtyping Σ Μ (qvass na ρ s A2 :: Γ2) σ (qRel 0) (qlift0 1 A2)).
      { exact (qtype_Rel Σ Μ (qvass na ρ s A2 :: Γ2) σ 0 (qvass na ρ s A2) Hwf2 eq_refl Hml). }
      eapply qtype_Conv.
      + exact Hrel0.
      + exact (qlift0_typing (Δ := [qvass na ρ s A2]) Hwf2 HA12).
      + apply qconv_Sym.
        exact (qlift0_qconv (Δ := [qvass na ρ s A2]) Hwf2 (snd (qctx_conv_wf Hcc)) Hc2).
    - pose proof (IH n' decl Hnth Hml) as Hrec.
      assert (Hwf2 : wf_local Σ (forget_ctx (qvass na ρ s A2 :: Γ2)))
        by exact (wf_local_qvass (snd (qctx_conv_wf Hcc)) HA22 Hrel).
      pose proof (qlift0_typing (Δ := [qvass na ρ s A2]) Hwf2 Hrec) as Hwk.
      cbn [length] in Hwk. change (qlift0 1 (qRel n')) with (qRel (S n')) in Hwk.
      rewrite <- (qsimpl_lift0 decl.(qd_type) (S n')) in Hwk.
      exact Hwk.
    - injection Hnth as <-. cbn [qd_type qd_sort qd_mult] in *.
      assert (Hwf2 : wf_local Σ (forget_ctx (qvdef na ρ s b2 B :: Γ2)))
        by exact (wf_local_qvdef (snd (qctx_conv_wf Hcc)) Hb22 HB2 Hrel).
      exact (qtype_Rel Σ Μ (qvdef na ρ s b2 B :: Γ2) σ 0 (qvdef na ρ s b2 B) Hwf2 eq_refl Hml).
    - pose proof (IH n' decl Hnth Hml) as Hrec.
      assert (Hwf2 : wf_local Σ (forget_ctx (qvdef na ρ s b2 B :: Γ2)))
        by exact (wf_local_qvdef (snd (qctx_conv_wf Hcc)) Hb22 HB2 Hrel).
      pose proof (qlift0_typing (Δ := [qvdef na ρ s b2 B]) Hwf2 Hrec) as Hwk.
      cbn [length] in Hwk. change (qlift0 1 (qRel n')) with (qRel (S n')) in Hwk.
      rewrite <- (qsimpl_lift0 decl.(qd_type) (S n')) in Hwk.
      exact Hwk.
  Qed.

  Lemma qctx_conv_Rel_conv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ1 Γ2 n body decl} :
    qctx_conv Σ Μ Γ1 Γ2 ->
    nth_error Γ1 n = Some decl ->
    decl.(qd_body) = Some body ->
    qconv Σ Μ Γ2 (qRel n) (qlift0 (S n) body) (qlift0 (S n) decl.(qd_type)).
  Proof.
    intros Hcc. revert n body decl.
    induction Hcc as [
      | d Γ1 Γ2 Hcc IH Hwf1 Hwf2
      | na ρ s A1 A2 Γ1 Γ2 Hcc IH HA11 HA21 HA12 HA22 [Hrel] Hc1 Hc2
      | na ρ s b1 b2 B Γ1 Γ2 Hcc IH HB1 HB2 [Hrel] Hb11 Hb21 Hb12 Hb22 Hc1 Hc2
    ]; intros [| n'] body decl Hnth Hbd; cbn in Hnth; try discriminate.
    - injection Hnth as <-. eapply qconv_Rel; [exact Hwf2 | reflexivity | exact Hbd].
    - pose proof (IH n' body decl Hnth Hbd) as Hrec.
      pose proof (qlift0_qconv (Δ := [d]) Hwf2 (snd (qctx_conv_wf Hcc)) Hrec) as Hwk.
      cbn [length] in Hwk. change (qlift0 1 (qRel n')) with (qRel (S n')) in Hwk.
      rewrite <- (qsimpl_lift0 body (S n')), <- (qsimpl_lift0 decl.(qd_type) (S n')) in Hwk.
      exact Hwk.
    - injection Hnth as <-. cbn in Hbd. discriminate.
    - pose proof (IH n' body decl Hnth Hbd) as Hrec.
      assert (Hwf2 : wf_local Σ (forget_ctx (qvass na ρ s A2 :: Γ2)))
        by exact (wf_local_qvass (snd (qctx_conv_wf Hcc)) HA22 Hrel).
      pose proof (qlift0_qconv (Δ := [qvass na ρ s A2]) Hwf2 (snd (qctx_conv_wf Hcc)) Hrec) as Hwk.
      cbn [length] in Hwk. change (qlift0 1 (qRel n')) with (qRel (S n')) in Hwk.
      rewrite <- (qsimpl_lift0 body (S n')), <- (qsimpl_lift0 decl.(qd_type) (S n')) in Hwk.
      exact Hwk.
    - injection Hnth as <-. cbn in Hbd. injection Hbd as <-. cbn [qd_type].
      assert (Hwf2 : wf_local Σ (forget_ctx (qvdef na ρ s b2 B :: Γ2)))
        by exact (wf_local_qvdef (snd (qctx_conv_wf Hcc)) Hb22 HB2 Hrel).
      assert (Hr2 : qconv Σ Μ (qvdef na ρ s b2 B :: Γ2) (qRel 0) (qlift0 1 b2) (qlift0 1 B)).
      { exact (qconv_Rel _ Σ Μ (qvdef na ρ s b2 B :: Γ2) 0 b2 (qvdef na ρ s b2 B) Hwf2 eq_refl eq_refl). }
      eapply (qconv_trans_wf Hwf2); [exact Hr2 |].
      apply qconv_Sym.
      exact (qlift0_qconv (Δ := [qvdef na ρ s b2 B]) Hwf2 (snd (qctx_conv_wf Hcc)) Hc2).
    - pose proof (IH n' body decl Hnth Hbd) as Hrec.
      assert (Hwf2 : wf_local Σ (forget_ctx (qvdef na ρ s b2 B :: Γ2)))
        by exact (wf_local_qvdef (snd (qctx_conv_wf Hcc)) Hb22 HB2 Hrel).
      pose proof (qlift0_qconv (Δ := [qvdef na ρ s b2 B]) Hwf2 (snd (qctx_conv_wf Hcc)) Hrec) as Hwk.
      cbn [length] in Hwk. change (qlift0 1 (qRel n')) with (qRel (S n')) in Hwk.
      rewrite <- (qsimpl_lift0 body (S n')), <- (qsimpl_lift0 decl.(qd_type) (S n')) in Hwk.
      exact Hwk.
  Qed.

  Lemma qctx_inst_map_ctx {Σ Μ Γ1 Γ2 σ args Δ}
    (f : forall Γ1' Γ2' σ' x T, qctx_conv Σ Μ Γ1' Γ2' -> qtyping Σ Μ Γ1' σ' x T -> qtyping Σ Μ Γ2' σ' x T) :
    qctx_conv Σ Μ Γ1 Γ2 ->
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ1 σ args Δ ->
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ2 σ args Δ.
  Proof.
    intros Hcc H. induction H as [| na ρ s t i inst Δ Hty Hrest IH | na ρ s b t inst Δ Hrest IH];
      constructor; [exact (f _ _ _ _ _ Hcc Hty) | exact IH | exact IH].
  Defined.

  Lemma qconv_ctx_inst_map_ctx {Σ Μ Γ1 Γ2 args args' Δ}
    (f : forall Γ1' Γ2' t1 t2 T, qctx_conv Σ Μ Γ1' Γ2' -> qconv Σ Μ Γ1' t1 t2 T -> qconv Σ Μ Γ2' t1 t2 T) :
    qctx_conv Σ Μ Γ1 Γ2 ->
    qconv_ctx_inst (fun Γ' t1 t2 T => qconv Σ Μ Γ' t1 t2 T) Γ1 args args' Δ ->
    qconv_ctx_inst (fun Γ' t1 t2 T => qconv Σ Μ Γ' t1 t2 T) Γ2 args args' Δ.
  Proof.
    intros Hcc H. induction H as [| na ρ s t i i' inst inst' Δ Hc Hrest IH | na ρ s b t inst inst' Δ Hrest IH];
      constructor; [exact (f _ _ _ _ _ Hcc Hc) | exact IH | exact IH].
  Defined.

  Lemma qcase_side_conditions_ctx_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ1 Γ2 ci p ps mdecl idecl qmdecl qidecl indices qpredctx}
    (f : forall Γ1' Γ2' σ' x T, qctx_conv Σ Μ Γ1' Γ2' -> qtyping Σ Μ Γ1' σ' x T -> qtyping Σ Μ Γ2' σ' x T) :
    qctx_conv Σ Μ Γ1 Γ2 ->
    qcase_side_conditions qtyping Σ Μ Γ1 ci p ps mdecl idecl qmdecl qidecl indices qpredctx ->
    qcase_side_conditions qtyping Σ Μ Γ2 ci p ps mdecl idecl qmdecl qidecl indices qpredctx.
  Proof.
    intros Hcc [H1 [H2 [H3 [Hwf_pctx [H5 [H6 [H7 [Hinst [H9 [H10 [H11 H12]]]]]]]]]]].
    pose proof (qctx_conv_app_same Hcc Hwf_pctx) as Hcc_p.
    exact (H1, (H2, (H3, (snd (qctx_conv_wf Hcc_p), (H5, (H6, (H7, (qctx_inst_map_ctx f Hcc Hinst, (H9, (H10, (H11, H12))))))))))).
  Defined.

  Lemma qcase_branch_typing_ctx_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ1 Γ2 σ_br ci p ps mdecl idecl qmdecl qidecl qptm brs}
    (f : forall Γ1' Γ2' σ' x T, qctx_conv Σ Μ Γ1' Γ2' -> qtyping Σ Μ Γ1' σ' x T -> qtyping Σ Μ Γ2' σ' x T) :
    qctx_conv Σ Μ Γ1 Γ2 ->
    qcase_branch_typing qtyping Σ Μ Γ1 σ_br ci p ps mdecl idecl qmdecl qidecl qptm brs ->
    qcase_branch_typing qtyping Σ Μ Γ2 σ_br ci p ps mdecl idecl qmdecl qidecl qptm brs.
  Proof.
    intros Hcc [Hwfbrs Hbrs].
    split; [exact Hwfbrs |].
    clear Hwfbrs.
    induction Hbrs as [| i qcdecl br qcds brs' [Heq [Hwf_b [Hbody Hty]]] _ IH]; [constructor |].
    constructor; [| exact IH].
    pose proof (qctx_conv_app_same Hcc Hwf_b) as Hcc_b.
    exact (Heq, (snd (qctx_conv_wf Hcc_b), (f _ _ _ _ _ Hcc_b Hbody, f _ _ _ _ _ Hcc_b Hty))).
  Defined.

  Lemma qconv_ctx_conv_gen {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ}
    (IHty : forall Γ1 σ t T, qtyping Σ Μ Γ1 σ t T -> forall Γ2, qctx_conv Σ Μ Γ1 Γ2 -> qtyping Σ Μ Γ2 σ t T) :
    forall Γ1 t u T, qconv Σ Μ Γ1 t u T ->
    forall Γ2, qctx_conv Σ Μ Γ1 Γ2 -> qconv Σ Μ Γ2 t u T.
  Proof.
    fix IH 5.
    intros Γ1 t u T Hc Γ2 Hcc.
    pose proof (snd (qctx_conv_wf Hcc)) as Hwf2.
    pose proof (qctx_conv_forget (qctx_conv_sym Hcc)) as Hfc.
    destruct Hc.
    - eapply (qconv_trans_wf Hwf2); [exact (IH _ _ _ _ Hc1 _ Hcc) | exact (IH _ _ _ _ Hc2 _ Hcc)].
    - eapply qconv_Sym. exact (IH _ _ _ _ Hc _ Hcc).
    - apply qconv_Refl. exact (IHty _ _ _ _ q _ Hcc).
    - eapply qconv_Conv; [exact (IH _ _ _ _ Hc1 _ Hcc) | exact (IHty _ _ _ _ q _ Hcc) | exact (IH _ _ _ _ Hc2 _ Hcc)].
    - apply qconv_Sort; assumption.
    - eapply qconv_Const; eassumption.
    - eapply qconv_Ind; try eassumption.
      exact (qconv_ctx_inst_map_ctx (fun _ _ _ _ _ hc h => IH _ _ _ _ h _ hc) Hcc q0).
    - eapply qconv_Construct; try eassumption.
      exact (qconv_ctx_inst_map_ctx (fun _ _ _ _ _ hc h => IH _ _ _ _ h _ hc) Hcc q0).
    - assert (Hcc_ext : qctx_conv Σ Μ (qvass na ρ s1 a :: Γ1) (qvass na ρ s1 a :: Γ2)).
      { destruct b0 as [Hrel].
        apply qcc_same; [exact Hcc | exact (wf_local_qvass (fst (qctx_conv_wf Hcc)) q Hrel) | exact (wf_local_qvass Hwf2 (IHty _ _ _ _ q _ Hcc) Hrel)]. }
      eapply qconv_Prod; try eassumption.
      + exact (IHty _ _ _ _ q _ Hcc).
      + exact (IH _ _ _ _ Hc1 _ Hcc).
      + exact (IH _ _ _ _ Hc2 _ Hcc_ext).
    - assert (Hcc_ext : qctx_conv Σ Μ (qvass na ρ s ty :: Γ1) (qvass na ρ s ty :: Γ2)).
      { destruct b as [Hrel].
        apply qcc_same; [exact Hcc | exact (wf_local_qvass (fst (qctx_conv_wf Hcc)) q Hrel) | exact (wf_local_qvass Hwf2 (IHty _ _ _ _ q _ Hcc) Hrel)]. }
      eapply qconv_Lambda; try eassumption.
      + exact (IHty _ _ _ _ q _ Hcc).
      + exact (IH _ _ _ _ Hc1 _ Hcc).
      + exact (IH _ _ _ _ Hc2 _ Hcc_ext).
      + exact (IH _ _ _ _ Hc3 _ Hcc_ext).
    - assert (Hcc_ext : qctx_conv Σ Μ (qvdef na ρ s t ty :: Γ1) (qvdef na ρ s t ty :: Γ2)).
      { destruct b as [Hrel].
        apply qcc_same; [exact Hcc | exact (wf_local_qvdef (fst (qctx_conv_wf Hcc)) q q0 Hrel) | exact (wf_local_qvdef Hwf2 (IHty _ _ _ _ q _ Hcc) (IHty _ _ _ _ q0 _ Hcc) Hrel)]. }
      eapply qconv_LetIn; try eassumption.
      + exact (IHty _ _ _ _ q _ Hcc).
      + exact (IHty _ _ _ _ q0 _ Hcc).
      + exact (IH _ _ _ _ Hc1 _ Hcc).
      + exact (IH _ _ _ _ Hc2 _ Hcc).
      + exact (IH _ _ _ _ Hc3 _ Hcc_ext).
      + exact (IH _ _ _ _ Hc4 _ Hcc_ext).
    - assert (Hcc_ext : qctx_conv Σ Μ (qvass na ρ sA A :: Γ1) (qvass na ρ sA A :: Γ2)).
      { destruct b as [Hrel].
        apply qcc_same; [exact Hcc | exact (wf_local_qvass (fst (qctx_conv_wf Hcc)) q Hrel) | exact (wf_local_qvass Hwf2 (IHty _ _ _ _ q _ Hcc) Hrel)]. }
      eapply qconv_App; try eassumption.
      + exact (IHty _ _ _ _ q _ Hcc).
      + exact (IH _ _ _ _ Hc1 _ Hcc).
      + exact (IH _ _ _ _ Hc2 _ Hcc_ext).
      + exact (IH _ _ _ _ Hc3 _ Hcc).
      + exact (IH _ _ _ _ Hc4 _ Hcc).
    - (* qconv_Case *)
      pose proof (qctx_conv_app_same Hcc (typing_wf_local (forget_typing q0))) as Hcc_p.
      pose proof (qctx_conv_app_same Hcc (typing_wf_local (forget_typing q4))) as Hcc_p'.
      pose proof (qcase_side_conditions_ctx_conv (fun _ _ _ _ _ hc h => IHty _ _ _ _ h _ hc) Hcc q1) as Hside2.
      pose proof (qcase_side_conditions_ctx_conv (fun _ _ _ _ _ hc h => IHty _ _ _ _ h _ hc) Hcc q5) as Hside2'.
      pose proof (qcase_branch_typing_ctx_conv (fun _ _ _ _ _ hc h => IHty _ _ _ _ h _ hc) Hcc q2) as Hbrs2.
      pose proof (qcase_branch_typing_ctx_conv (fun _ _ _ _ _ hc h => IHty _ _ _ _ h _ hc) Hcc q6) as Hbrs2'.
      assert (Hwf_inst_p : wf_local Σ (forget_ctx (qinst_case_predicate_context p ++ Γ1))).
      { exact (typing_wf_local (fst (conv_typing wfΣ _ _ _ _ (forget_qconv Hc1)))). }
      eapply qconv_Case with (typs := typs) (indices := indices) (indices' := indices'); try eassumption.
      + exact (IHty _ _ _ _ q0 _ Hcc_p).
      + exact (IHty _ _ _ _ q3 _ Hcc).
      + exact (IHty _ _ _ _ q4 _ Hcc_p').
      + exact (qconv_ctx_inst_map_ctx (fun _ _ _ _ _ hc h => IH _ _ _ _ h _ hc) Hcc q7).
      + exact (IH _ _ _ _ Hc1 _ (qctx_conv_app_same Hcc Hwf_inst_p)).
      + exact (IH _ _ _ _ Hc2 _ Hcc).
      + clear q2 q6 q8 Hbrs2 Hbrs2'.
        induction a0 as [| br br' ty brs0 brs0' typs0 [Heqb Hcb] Hall_rest IHa]; [constructor |].
        constructor; [| exact IHa].
        split; [exact Heqb |].
        assert (Hwf_ib : wf_local Σ (forget_ctx (qinst_case_branch_context p br ++ Γ1))).
        { exact (typing_wf_local (fst (conv_typing wfΣ _ _ _ _ (forget_qconv Hcb)))). }
        exact (IH _ _ _ _ Hcb _ (qctx_conv_app_same Hcc Hwf_ib)).
      + exact (IHty _ _ _ _ q8 _ Hcc).
    - eapply qconv_Proj; try eassumption.
      + exact (IHty _ _ _ _ q0 _ Hcc).
      + exact (qconv_ctx_inst_map_ctx (fun _ _ _ _ _ hc h => IH _ _ _ _ h _ hc) Hcc q1).
      + exact (IH _ _ _ _ Hc _ Hcc).
    - assert (Hcc_ext : qctx_conv Σ Μ (qvass na ρ sA A :: Γ1) (qvass na ρ sA A :: Γ2)).
      { destruct b as [Hrel].
        apply qcc_same; [exact Hcc | exact (wf_local_qvass (fst (qctx_conv_wf Hcc)) q Hrel) | exact (wf_local_qvass Hwf2 (IHty _ _ _ _ q _ Hcc) Hrel)]. }
      eapply qconv_Beta; try eassumption;
        [exact (IHty _ _ _ _ q _ Hcc)
        | exact (IHty _ _ _ _ q0 _ Hcc_ext)
        | exact (IHty _ _ _ _ q1 _ Hcc_ext)
        | exact (IHty _ _ _ _ q2 _ Hcc)
        | exact (IHty _ _ _ _ q3 _ Hcc)].
    - assert (Hcc_ext : qctx_conv Σ Μ (qvdef na ρ sA a A :: Γ1) (qvdef na ρ sA a A :: Γ2)).
      { destruct b as [Hrel].
        apply qcc_same; [exact Hcc | exact (wf_local_qvdef (fst (qctx_conv_wf Hcc)) q q0 Hrel) | exact (wf_local_qvdef Hwf2 (IHty _ _ _ _ q _ Hcc) (IHty _ _ _ _ q0 _ Hcc) Hrel)]. }
      eapply qconv_Zeta; try eassumption;
        [exact (IHty _ _ _ _ q _ Hcc)
        | exact (IHty _ _ _ _ q0 _ Hcc)
        | exact (IHty _ _ _ _ q1 _ Hcc_ext)
        | exact (IHty _ _ _ _ q2 _ Hcc_ext)].
    - exact (qctx_conv_Rel_conv Hcc e e0).
    - eapply qconv_Delta; try eassumption. exact (IHty _ _ _ _ q _ Hcc).
    - pose proof (qctx_conv_app_same Hcc (typing_wf_local (forget_typing q2))) as Hcc_p.
      eapply qconv_Iota; try eassumption.
      + exact (IHty _ _ _ _ q0 _ Hcc).
      + destruct i as [s_r [Ht_r Hrel_r]].
        exists s_r. split; [exact (context_conversion_typing Hfc Hwf2 Ht_r) | exact Hrel_r].
      + exact (qctx_inst_map_ctx (fun _ _ _ _ _ hc h => IHty _ _ _ _ h _ hc) Hcc q1).
      + exact (IHty _ _ _ _ q2 _ Hcc_p).
      + exact (qcase_side_conditions_ctx_conv (fun _ _ _ _ _ hc h => IHty _ _ _ _ h _ hc) Hcc q3).
      + exact (qcase_branch_typing_ctx_conv (fun _ _ _ _ _ hc h => IHty _ _ _ _ h _ hc) Hcc q4).
      + exact (IHty _ _ _ _ q5 _ Hcc).
    - eapply qconv_Proj_red; try eassumption.
      + exact (IHty _ _ _ _ q _ Hcc).
      + exact (IHty _ _ _ _ q0 _ Hcc).
      + exact (qctx_inst_map_ctx (fun _ _ _ _ _ hc h => IHty _ _ _ _ h _ hc) Hcc q2).
    - eapply qconv_Fix_red; try eassumption.
      + exact (IHty _ _ _ _ q _ Hcc).
      + exact (IHty _ _ _ _ q0 _ Hcc).
      + destruct i as [s_r [Ht_r Hrel_r]].
        exists s_r. split; [exact (context_conversion_typing Hfc Hwf2 Ht_r) | exact Hrel_r].
    - eapply qconv_PI; [exact (IHty _ _ _ _ q _ Hcc) | exact (IHty _ _ _ _ q0 _ Hcc) |].
      destruct i as [s_i [Ht_i Hrel_i]].
      exists s_i. split; [exact (context_conversion_typing Hfc Hwf2 Ht_i) | exact Hrel_i].
    - assert (Hcc_ext : qctx_conv Σ Μ (qvass na ρ sA A :: Γ1) (qvass na ρ sA A :: Γ2)).
      { destruct b as [Hrel].
        apply qcc_same; [exact Hcc | exact (wf_local_qvass (fst (qctx_conv_wf Hcc)) q Hrel) | exact (wf_local_qvass Hwf2 (IHty _ _ _ _ q _ Hcc) Hrel)]. }
      eapply qconv_Eta_fun; try eassumption.
      + exact (IHty _ _ _ _ q _ Hcc).
      + exact (IHty _ _ _ _ q0 _ Hcc_ext).
      + exact (IHty _ _ _ _ q1 _ Hcc).
      + exact (IHty _ _ _ _ q2 _ Hcc).
      + exact (IH _ _ _ _ Hc _ Hcc_ext).
    - eapply qconv_Raise; [exact (IH _ _ _ _ Hc _ Hcc) | exact (IHty _ _ _ _ q _ Hcc) | exact w | exact l].
    - eapply qconv_Lower; [exact (IH _ _ _ _ Hc _ Hcc) | exact (IHty _ _ _ _ q _ Hcc) | exact w | exact l].
    - eapply qconv_Up; try eassumption. exact (IH _ _ _ _ Hc _ Hcc).
    - eapply qconv_Up_refl; [exact (IHty _ _ _ _ q _ Hcc) | exact w | exact e].
    - eapply qconv_Up_up; [exact (IHty _ _ _ _ q _ Hcc) | exact w | exact w0 | exact l | exact l0].
  Defined.

  Theorem qtyping_ctx_conv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ1 Γ2 σ t T} :
    qctx_conv Σ Μ Γ1 Γ2 ->
    qtyping Σ Μ Γ1 σ t T ->
    qtyping Σ Μ Γ2 σ t T.
  Proof.
    intros Hcc Hty. revert Γ2 Hcc. revert Γ1 σ t T Hty.
    fix IH 5.
    intros Γ σ t T Hty Γ2 Hcc.
    pose proof (snd (qctx_conv_wf Hcc)) as Hwf2.
    pose proof (qctx_conv_forget (qctx_conv_sym Hcc)) as Hfc.
    destruct Hty.
    - exact (qctx_conv_Rel_typing Hcc e e0).
    - apply qtype_Sort; [exact Hwf2 | assumption].
    - assert (Hcc_ext : qctx_conv Σ Μ (qvass na ρ s1 A :: Γ) (qvass na ρ s1 A :: Γ2)).
      { destruct b as [Hrel].
        apply qcc_same; [exact Hcc | exact (wf_local_qvass (fst (qctx_conv_wf Hcc)) Hty1 Hrel) | exact (wf_local_qvass Hwf2 (IH _ _ _ _ Hty1 _ Hcc) Hrel)]. }
      eapply qtype_Prod; [exact (IH _ _ _ _ Hty1 _ Hcc) | exact b | exact (IH _ _ _ _ Hty2 _ Hcc_ext)].
    - assert (Hcc_ext : qctx_conv Σ Μ (qvass na ρ s1 A :: Γ) (qvass na ρ s1 A :: Γ2)).
      { destruct b as [Hrel].
        apply qcc_same; [exact Hcc | exact (wf_local_qvass (fst (qctx_conv_wf Hcc)) Hty1 Hrel) | exact (wf_local_qvass Hwf2 (IH _ _ _ _ Hty1 _ Hcc) Hrel)]. }
      eapply qtype_Lambda; [exact (IH _ _ _ _ Hty1 _ Hcc) | exact b | exact (IH _ _ _ _ Hty2 _ Hcc_ext) | exact (IH _ _ _ _ Hty3 _ Hcc_ext)].
    - assert (Hcc_ext : qctx_conv Σ Μ (qvdef na ρ s b B :: Γ) (qvdef na ρ s b B :: Γ2)).
      { destruct b0 as [Hrel].
        apply qcc_same; [exact Hcc | exact (wf_local_qvdef (fst (qctx_conv_wf Hcc)) Hty2 Hty1 Hrel) | exact (wf_local_qvdef Hwf2 (IH _ _ _ _ Hty2 _ Hcc) (IH _ _ _ _ Hty1 _ Hcc) Hrel)]. }
      eapply qtype_LetIn;
        [exact (IH _ _ _ _ Hty1 _ Hcc) | exact b0 | exact (IH _ _ _ _ Hty2 _ Hcc)
        | exact (IH _ _ _ _ Hty3 _ Hcc_ext) | exact (IH _ _ _ _ Hty4 _ Hcc_ext)].
    - assert (Hcc_ext : qctx_conv Σ Μ (qvass na ρ sA A :: Γ) (qvass na ρ sA A :: Γ2)).
      { destruct b as [Hrel].
        apply qcc_same; [exact Hcc | exact (wf_local_qvass (fst (qctx_conv_wf Hcc)) Hty1 Hrel) | exact (wf_local_qvass Hwf2 (IH _ _ _ _ Hty1 _ Hcc) Hrel)]. }
      eapply qtype_App;
        [exact (IH _ _ _ _ Hty1 _ Hcc) | exact b | exact (IH _ _ _ _ Hty2 _ Hcc_ext)
        | exact (IH _ _ _ _ Hty3 _ Hcc) | exact (IH _ _ _ _ Hty4 _ Hcc)].
    - eapply qtype_Const; try eassumption.
    - eapply qtype_Ind; try eassumption.
      exact (qctx_inst_map_ctx (fun _ _ _ _ _ hc h => IH _ _ _ _ h _ hc) Hcc q0).
    - eapply qtype_Construct; try eassumption.
      exact (qctx_inst_map_ctx (fun _ _ _ _ _ hc h => IH _ _ _ _ h _ hc) Hcc q0).
    - pose proof (qctx_conv_app_same Hcc (typing_wf_local (forget_typing Hty1))) as Hcc_p.
      eapply qtype_Case; try eassumption.
      + exact (IH _ _ _ _ Hty1 _ Hcc_p).
      + exact (IH _ _ _ _ Hty2 _ Hcc).
      + exact (qcase_side_conditions_ctx_conv (fun _ _ _ _ _ hc h => IH _ _ _ _ h _ hc) Hcc q0).
      + exact (qcase_branch_typing_ctx_conv (fun _ _ _ _ _ hc h => IH _ _ _ _ h _ hc) Hcc q1).
      + exact (IH _ _ _ _ Hty3 _ Hcc).
    - eapply qtype_Proj; try eassumption.
      + exact (IH _ _ _ _ Hty1 _ Hcc).
      + exact (qctx_inst_map_ctx (fun _ _ _ _ _ hc h => IH _ _ _ _ h _ hc) Hcc q0).
      + exact (IH _ _ _ _ Hty2 _ Hcc).
    - (* qtype_Fix *)
      assert (Hwf_fix1 : wf_local Σ (forget_ctx (qfix_context mfix ++ Γ))).
      { destruct (nth_error_all e a1) as [Hbd_n _]. exact (typing_wf_local (forget_typing Hbd_n)). }
      pose proof (qctx_conv_app_same Hcc Hwf_fix1) as Hcc_fix.
      eapply qtype_Fix; try eassumption.
      + eapply fix_guard_context_conversion; [exact (conv_ctx_undec Hfc) | exact f].
      + clear f e a1 i a2 Hwf_fix1 Hcc_fix.
        induction a0 as [| d ds [Hty_d Hrel_d] _ IHa]; [constructor |].
        constructor; [split; [exact (IH _ _ _ _ Hty_d _ Hcc) | exact Hrel_d] | exact IHa].
      + clear f e a0 i a2 Hwf_fix1.
        revert a1 Hcc_fix. generalize (qfix_context mfix) as Δf. generalize #|mfix| as nf.
        intros nf Δf Ha1 Hcc_f.
        induction Ha1 as [| d ds [Hbd_d [Hty_d Hrel_d]] _ IHa]; [constructor |].
        constructor; [exact (IH _ _ _ _ Hbd_d _ Hcc_f, (IH _ _ _ _ Hty_d _ Hcc_f, Hrel_d)) | exact IHa].
      + eapply All_impl; [exact a2 |].
        intros ob [H1 H2]. split; eapply context_conversion_typing; eassumption.
    - eapply qtype_Conv;
        [exact (IH _ _ _ _ Hty1 _ Hcc)
        | exact (IH _ _ _ _ Hty2 _ Hcc)
        | exact (qconv_ctx_conv_gen (fun _ _ _ _ h _ hc => IH _ _ _ _ h _ hc) _ _ _ _ q _ Hcc)].
    - eapply qtype_Up; [exact (IH _ _ _ _ Hty _ Hcc) | exact w | exact l].
    - eapply qtype_Raise; [exact (IH _ _ _ _ Hty1 _ Hcc) | exact (IH _ _ _ _ Hty2 _ Hcc) | exact w | exact l].
    - eapply qtype_Lower; [exact (IH _ _ _ _ Hty1 _ Hcc) | exact (IH _ _ _ _ Hty2 _ Hcc) | exact w | exact l].
  Qed.

  Corollary qconv_ctx_conv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ1 Γ2 t u T} :
    qctx_conv Σ Μ Γ1 Γ2 ->
    qconv Σ Μ Γ1 t u T ->
    qconv Σ Μ Γ2 t u T.
  Proof.
    intros Hcc Hc.
    exact (qconv_ctx_conv_gen (fun _ _ _ _ h _ hc => qtyping_ctx_conv hc h) _ _ _ _ Hc _ Hcc).
  Qed.

  (** ** Multi-Step Substitution Congruence ([qconv_subst0_sort]) *)

  Lemma qsubst1_qRel0_qlift11 t : forall k,
    qsubst [qRel 0] k (qlift 1 (S k) t) = t.
  Proof.
    induction t using qterm_rect_all; intros k0;
      try (cbn; reflexivity);
      try (cbn; f_equal; auto; fail).
    - cbn [qlift qsubst].
      destruct (Nat.leb_spec (S k0) n) as [Hle | Hgt].
      + destruct (Nat.leb_spec k0 (1 + n)) as [Hle2 | Hgt2]; [| lia].
        replace (1 + n - k0) with (S (n - k0)) by lia. cbn [nth_error].
        rewrite nth_error_nil. cbn [length]. f_equal. lia.
      + destruct (Nat.leb_spec k0 n) as [Hle2 | Hgt2]; [| reflexivity].
        replace (n - k0) with 0 by lia. cbn [nth_error].
        unfold qlift0; cbn. f_equal. lia.
    - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
    - cbn. f_equal. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
    - cbn [qlift qsubst]. f_equal; [| apply IHt0 |].
      + destruct p; unfold qmap_predicate_k; cbn in *. f_equal.
        * rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
        * rewrite !map_map. induction X0; cbn; [reflexivity | f_equal; auto].
        * replace (#|qpcontext| + S k0) with (S (#|qpcontext| + k0)) by lia. apply IHt.
      + rewrite !map_map. induction X2 as [| [bctx bbd] bs [_ Hbd] _ IHX]; cbn; [reflexivity |].
        f_equal; [| exact IHX]. unfold qlift_branch; cbn. f_equal.
        replace (#|bctx| + S k0) with (S (#|bctx| + k0)) by lia. apply Hbd.
    - cbn. f_equal; [| apply IHt]. rewrite !map_map. induction X; cbn; [reflexivity | f_equal; auto].
    - cbn [qlift qsubst]. f_equal. rewrite !map_map, length_map.
      generalize #|mfix| as nf. intros nf.
      induction X as [| [dna dty dbd drarg dsort] ds [Hty Hbd] _ IHX]; cbn; [reflexivity |].
      f_equal; [| exact IHX]. unfold qlift_def; cbn. f_equal; [apply Hty |].
      replace (nf + S k0) with (S (nf + k0)) by lia. apply Hbd.
  Qed.

  (** Single-variable substitution congruence under an arbitrary no-let telescope [Ξ],
      proved simultaneously for context conversion, sort-typed terms, and general
      typed terms. *)
  Lemma qconv_subst1_vass_gen {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ na ρ sA A u u'} :
    qtyping Σ Μ Γ MZero A (qSort sA) ->
    Box (isSortRel sA na.(binder_relevance)) ->
    qtyping Σ Μ Γ MZero u A ->
    qtyping Σ Μ Γ MZero u' A ->
    qconv Σ Μ Γ u u' A ->
    forall Ξ,
      qwf_local_no_lets Σ Μ (qvass na ρ sA A :: Γ) Ξ ->
      qctx_conv Σ Μ (qsubst_ctx [u] 0 Ξ ++ Γ) (qsubst_ctx [u'] 0 Ξ ++ Γ) ×
      (forall B sB,
         qtyping Σ Μ (Ξ ++ qvass na ρ sA A :: Γ) MZero B (qSort sB) ->
         qconv Σ Μ (qsubst_ctx [u] 0 Ξ ++ Γ) (qsubst [u] #|Ξ| B) (qsubst [u'] #|Ξ| B) (qSort sB)) ×
      (forall t B sB,
         qtyping Σ Μ (Ξ ++ qvass na ρ sA A :: Γ) MZero B (qSort sB) ->
         qtyping Σ Μ (Ξ ++ qvass na ρ sA A :: Γ) MZero t B ->
         qconv Σ Μ (qsubst_ctx [u] 0 Ξ ++ Γ) (qsubst [u] #|Ξ| t) (qsubst [u'] #|Ξ| t) (qsubst [u] #|Ξ| B)).
  Proof.
    intros HA Hrel Hu Hu' Huu' Ξ HwfΞ.
    pose proof (typing_wf_local (forget_typing HA)) as HwfΓ.
    assert (Hs_u : qsubslet Σ Μ Γ MZero [u] [qvass na ρ sA A]).
    { apply (qsubslet_ass_tip (σ := MZero)). rewrite qsubst_mode_zero. exact Hu. }
    assert (Hs_u' : qsubslet Σ Μ Γ MZero [u'] [qvass na ρ sA A]).
    { apply (qsubslet_ass_tip (σ := MZero)). rewrite qsubst_mode_zero. exact Hu'. }
    induction HwfΞ as [| na0 ρ0 s0 A0 Ξ' HwfΞ' [Hcc' [IHsort IHterm]] HA0 Hrel0].
    - cbn [app qsubst_ctx length].
      split; [exact (qctx_conv_refl HwfΓ) |].
      split.
      + intros B sB HB. exact (qconv_subst1_vass_sort HA Hrel HB Hu Hu' Huu').
      + intros t B sB HB Ht. exact (qconv_subst1_vass HA Hrel HB Ht Hu Hu' Huu').
    - set (Γ1 := qsubst_ctx [u] 0 Ξ' ++ Γ) in *.
      set (Γ2 := qsubst_ctx [u'] 0 Ξ' ++ Γ) in *.
      set (A1 := qsubst [u] #|Ξ'| A0).
      set (A2 := qsubst [u'] #|Ξ'| A0).
      assert (HA1_1 : qtyping Σ Μ Γ1 MZero A1 (qSort s0)).
      { exact (qsubst_typing (Γ' := Ξ') Hs_u HA0). }
      assert (HA2_2 : qtyping Σ Μ Γ2 MZero A2 (qSort s0)).
      { exact (qsubst_typing (Γ' := Ξ') Hs_u' HA0). }
      assert (HA12_1 : qconv Σ Μ Γ1 A1 A2 (qSort s0)).
      { exact (IHsort A0 s0 HA0). }
      assert (HA12_2 : qconv Σ Μ Γ2 A1 A2 (qSort s0)).
      { exact (qconv_ctx_conv Hcc' HA12_1). }
      assert (HA2_1 : qtyping Σ Μ Γ1 MZero A2 (qSort s0)).
      { exact (qtyping_ctx_conv (qctx_conv_sym Hcc') HA2_2). }
      assert (HA1_2 : qtyping Σ Μ Γ2 MZero A1 (qSort s0)).
      { exact (qtyping_ctx_conv Hcc' HA1_1). }
      assert (Hcc : qctx_conv Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) (qvass na0 ρ0 s0 A2 :: Γ2)).
      { eapply qcc_vass; eassumption. }
      assert (Hctx_eq1 : qsubst_ctx [u] 0 (qvass na0 ρ0 s0 A0 :: Ξ') ++ Γ = qvass na0 ρ0 s0 A1 :: Γ1).
      { cbn [qsubst_ctx qsubst_decl app]. rewrite Nat.add_0_r. reflexivity. }
      assert (Hctx_eq2 : qsubst_ctx [u'] 0 (qvass na0 ρ0 s0 A0 :: Ξ') ++ Γ = qvass na0 ρ0 s0 A2 :: Γ2).
      { cbn [qsubst_ctx qsubst_decl app]. rewrite Nat.add_0_r. reflexivity. }
      assert (Hwf_ext1 : wf_local Σ (forget_ctx (qvass na0 ρ0 s0 A1 :: Γ1))) by exact (fst (qctx_conv_wf Hcc)).
      assert (HwfΓ1 : wf_local Σ (forget_ctx Γ1)) by exact (fst (qctx_conv_wf Hcc')).
      pose proof (typing_wf_sort wfΣ (forget_typing HA1_1)) as Hws0.
      assert (Hrel_0 : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero (qRel 0) (qlift0 1 A1)).
      { exact (qtype_Rel Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero 0 (qvass na0 ρ0 s0 A1) Hwf_ext1 eq_refl
                 ltac:(cbn [qd_sort qd_mult]; rewrite eff_mode_zero; apply mult_le_zero_l)). }
      (* Part 1 for Ξ = qvass na0 ρ0 s0 A0 :: Ξ' *)
      assert (Hpart1 : forall B sB,
        qtyping Σ Μ ((qvass na0 ρ0 s0 A0 :: Ξ') ++ qvass na ρ sA A :: Γ) MZero B (qSort sB) ->
        qconv Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) (qsubst [u] (S #|Ξ'|) B) (qsubst [u'] (S #|Ξ'|) B) (qSort sB)).
      { intros B sB HB.
        pose proof (typing_wf_local (forget_typing HB)) as Hwf_Bsrc.
        pose proof (typing_wf_sort wfΣ (forget_typing HB)) as HwsB.
        assert (HsortB : qtyping Σ Μ ((qvass na0 ρ0 s0 A0 :: Ξ') ++ qvass na ρ sA A :: Γ)
                           MZero (qSort sB) (qSort (Sort.super sB))).
        { apply qtype_Sort; [exact Hwf_Bsrc | exact HwsB]. }
        set (LB := qLambda na0 ρ0 s0 (Sort.super sB) A0 (qSort sB) B).
        assert (HLB : qtyping Σ Μ (Ξ' ++ qvass na ρ sA A :: Γ) MZero LB
                        (qProd na0 ρ0 s0 (Sort.super sB) A0 (qSort sB))).
        { apply qtype_Lambda; [exact HA0 | exact Hrel0 | exact HsortB | rewrite eff_mode_zero; exact HB]. }
        assert (HProd : qtyping Σ Μ (Ξ' ++ qvass na ρ sA A :: Γ) MZero
                          (qProd na0 ρ0 s0 (Sort.super sB) A0 (qSort sB))
                          (qSort (Sort.sort_of_product s0 (Sort.super sB)))).
        { apply qtype_Prod; [exact HA0 | exact Hrel0 | exact HsortB]. }
        pose proof (IHterm LB _ _ HProd HLB) as HLB_conv.
        pose proof (qlift0_qconv (Δ := [qvass na0 ρ0 s0 A1]) Hwf_ext1 HwfΓ1 HLB_conv) as HLB_wk.
        cbn [qsubst qlift0 qlift] in HLB_wk.
        set (B1 := qsubst [u] (S #|Ξ'|) B).
        set (B2 := qsubst [u'] (S #|Ξ'|) B).
        assert (HB1_1 : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero B1 (qSort sB)).
        { pose proof (qsubst_typing (Γ' := qvass na0 ρ0 s0 A0 :: Ξ') Hs_u HB) as H.
          rewrite Hctx_eq1 in H. exact H. }
        assert (HB2_2 : qtyping Σ Μ (qvass na0 ρ0 s0 A2 :: Γ2) MZero B2 (qSort sB)).
        { pose proof (qsubst_typing (Γ' := qvass na0 ρ0 s0 A0 :: Ξ') Hs_u' HB) as H.
          rewrite Hctx_eq2 in H. exact H. }
        assert (HB2_1 : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero B2 (qSort sB)).
        { exact (qtyping_ctx_conv (qctx_conv_sym Hcc) HB2_2). }
        assert (HA1_wk : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero (qlift0 1 A1) (qSort s0)).
        { exact (qlift0_typing (Δ := [qvass na0 ρ0 s0 A1]) Hwf_ext1 HA1_1). }
        assert (Hwf_ext2 : wf_local Σ (forget_ctx (qvass na0 ρ0 s0 (qlift0 1 A1) :: qvass na0 ρ0 s0 A1 :: Γ1)))
          by (destruct Hrel0 as [Hr0]; exact (wf_local_qvass Hwf_ext1 HA1_wk Hr0)).
        assert (HsortB_wk : qtyping Σ Μ (qvass na0 ρ0 s0 (qlift0 1 A1) :: qvass na0 ρ0 s0 A1 :: Γ1)
                              MZero (qSort sB) (qSort (Sort.super sB))).
        { apply qtype_Sort; [exact Hwf_ext2 | exact HwsB]. }
        assert (HB1_wk : qtyping Σ Μ (qvass na0 ρ0 s0 (qlift0 1 A1) :: qvass na0 ρ0 s0 A1 :: Γ1)
                           MZero (qlift 1 1 B1) (qSort sB)).
        { pose proof (qlift_typing (Γ' := [qvass na0 ρ0 s0 A1]) (Δ := [qvass na0 ρ0 s0 A1]) Hwf_ext1 HB1_1) as H.
          cbn [qlift_ctx app length qlift] in H. exact H. }
        assert (HB2_wk : qtyping Σ Μ (qvass na0 ρ0 s0 (qlift0 1 A1) :: qvass na0 ρ0 s0 A1 :: Γ1)
                           MZero (qlift 1 1 B2) (qSort sB)).
        { pose proof (qlift_typing (Γ' := [qvass na0 ρ0 s0 A1]) (Δ := [qvass na0 ρ0 s0 A1]) Hwf_ext1 HB2_1) as H.
          cbn [qlift_ctx app length qlift] in H. exact H. }
        assert (HL1_wk : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero
                           (qLambda na0 ρ0 s0 (Sort.super sB) (qlift0 1 A1) (qSort sB) (qlift 1 1 B1))
                           (qProd na0 ρ0 s0 (Sort.super sB) (qlift0 1 A1) (qSort sB))).
        { apply qtype_Lambda; [exact HA1_wk | exact Hrel0 | exact HsortB_wk | rewrite eff_mode_zero; exact HB1_wk]. }
        assert (HL2_wk : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero
                           (qLambda na0 ρ0 s0 (Sort.super sB) (qlift0 1 A2) (qSort sB) (qlift 1 1 B2))
                           (qProd na0 ρ0 s0 (Sort.super sB) (qlift0 1 A1) (qSort sB))).
        { pose proof (qsubst_typing (Γ' := Ξ') Hs_u' HLB) as HL2_2.
          cbn [qsubst] in HL2_2.
          pose proof (qtyping_ctx_conv (qctx_conv_sym Hcc') HL2_2) as HL2_1.
          assert (HProd1 : qtyping Σ Μ Γ1 MZero (qProd na0 ρ0 s0 (Sort.super sB) A1 (qSort sB))
                             (qSort (Sort.sort_of_product s0 (Sort.super sB)))).
          { pose proof (qsubst_typing (Γ' := Ξ') Hs_u HProd) as H. cbn [qsubst] in H. exact H. }
          assert (HProd_conv : qconv Σ Μ Γ1
                                 (qProd na0 ρ0 s0 (Sort.super sB) A2 (qSort sB))
                                 (qProd na0 ρ0 s0 (Sort.super sB) A1 (qSort sB))
                                 (qSort (Sort.sort_of_product s0 (Sort.super sB)))).
          { eapply qconv_Prod;
              [reflexivity | apply eq_sort_refl | exact Hws0
              | apply eq_sort_refl | apply wf_sort_super'; exact HwsB
              | exact HA2_1 | exact Hrel0 | apply qconv_Sym; exact HA12_1
              | apply qconv_Refl; apply qtype_Sort; [| exact HwsB];
                destruct Hrel0 as [Hr0]; exact (wf_local_qvass HwfΓ1 HA2_1 Hr0)]. }
          assert (HL2_1' : qtyping Σ Μ Γ1 MZero
                             (qLambda na0 ρ0 s0 (Sort.super sB) A2 (qSort sB) B2)
                             (qProd na0 ρ0 s0 (Sort.super sB) A1 (qSort sB))).
          { eapply qtype_Conv; [exact HL2_1 | exact HProd1 | exact HProd_conv]. }
          pose proof (qlift0_typing (Δ := [qvass na0 ρ0 s0 A1]) Hwf_ext1 HL2_1') as H.
          cbn [qlift0 qlift] in H. exact H. }
        assert (Hbeta1 : qconv Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1)
                           (qApp na0 ρ0 s0 (Sort.super sB) (qlift0 1 A1) (qSort sB)
                              (qLambda na0 ρ0 s0 (Sort.super sB) (qlift0 1 A1) (qSort sB) (qlift 1 1 B1)) (qRel 0))
                           B1 (qSort sB)).
        { rewrite <- (qsubst1_qRel0_qlift11 B1 0) at 2.
          change (qSort sB) with (qsubst1 (qRel 0) 0 (qSort sB)).
          eapply qconv_Beta; [exact HA1_wk | exact Hrel0 | exact HsortB_wk | exact HB1_wk | exact Hrel_0 | exact HL1_wk]. }
        assert (Hbeta2 : qconv Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1)
                           (qApp na0 ρ0 s0 (Sort.super sB) (qlift0 1 A1) (qSort sB)
                              (qLambda na0 ρ0 s0 (Sort.super sB) (qlift0 1 A2) (qSort sB) (qlift 1 1 B2)) (qRel 0))
                           B2 (qSort sB)).
        { rewrite <- (qsubst1_qRel0_qlift11 B2 0) at 2.
          change (qSort sB) with (qsubst1 (qRel 0) 0 (qSort sB)).
          eapply qconv_Beta; [exact HA1_wk | exact Hrel0 | exact HsortB_wk | exact HB2_wk | exact Hrel_0 | exact HL2_wk]. }
        assert (Happ : qconv Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1)
                         (qApp na0 ρ0 s0 (Sort.super sB) (qlift0 1 A1) (qSort sB)
                            (qLambda na0 ρ0 s0 (Sort.super sB) (qlift0 1 A1) (qSort sB) (qlift 1 1 B1)) (qRel 0))
                         (qApp na0 ρ0 s0 (Sort.super sB) (qlift0 1 A1) (qSort sB)
                            (qLambda na0 ρ0 s0 (Sort.super sB) (qlift0 1 A2) (qSort sB) (qlift 1 1 B2)) (qRel 0))
                         (qSort sB)).
        { change (qSort sB) with (qsubst1 (qRel 0) 0 (qSort sB)).
          eapply qconv_App;
            [reflexivity | apply eq_sort_refl | exact Hws0
            | apply eq_sort_refl | apply wf_sort_super'; exact HwsB
            | exact HA1_wk | exact Hrel0 | apply qconv_Refl; exact HA1_wk
            | apply qconv_Refl; exact HsortB_wk
            | exact HLB_wk
            | apply qconv_Refl; exact Hrel_0]. }
        eapply (qconv_trans_wf Hwf_ext1); [apply qconv_Sym; exact Hbeta1 |].
        eapply (qconv_trans_wf Hwf_ext1); [exact Happ | exact Hbeta2]. }
      (* Part 2 for Ξ = qvass na0 ρ0 s0 A0 :: Ξ' *)
      assert (Hpart2 : forall t B sB,
        qtyping Σ Μ ((qvass na0 ρ0 s0 A0 :: Ξ') ++ qvass na ρ sA A :: Γ) MZero B (qSort sB) ->
        qtyping Σ Μ ((qvass na0 ρ0 s0 A0 :: Ξ') ++ qvass na ρ sA A :: Γ) MZero t B ->
        qconv Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) (qsubst [u] (S #|Ξ'|) t) (qsubst [u'] (S #|Ξ'|) t) (qsubst [u] (S #|Ξ'|) B)).
      { intros t B sB HB Ht.
        pose proof (typing_wf_sort wfΣ (forget_typing HB)) as HwsB.
        set (Lt := qLambda na0 ρ0 s0 sB A0 B t).
        assert (HLt : qtyping Σ Μ (Ξ' ++ qvass na ρ sA A :: Γ) MZero Lt (qProd na0 ρ0 s0 sB A0 B)).
        { apply qtype_Lambda; [exact HA0 | exact Hrel0 | exact HB | rewrite eff_mode_zero; exact Ht]. }
        assert (HProd : qtyping Σ Μ (Ξ' ++ qvass na ρ sA A :: Γ) MZero
                          (qProd na0 ρ0 s0 sB A0 B) (qSort (Sort.sort_of_product s0 sB))).
        { apply qtype_Prod; [exact HA0 | exact Hrel0 | exact HB]. }
        pose proof (IHterm Lt _ _ HProd HLt) as HLt_conv.
        pose proof (qlift0_qconv (Δ := [qvass na0 ρ0 s0 A1]) Hwf_ext1 HwfΓ1 HLt_conv) as HLt_wk.
        cbn [qsubst qlift0 qlift] in HLt_wk.
        set (B1 := qsubst [u] (S #|Ξ'|) B).
        set (B2 := qsubst [u'] (S #|Ξ'|) B).
        set (t1 := qsubst [u] (S #|Ξ'|) t).
        set (t2 := qsubst [u'] (S #|Ξ'|) t).
        pose proof (Hpart1 B sB HB) as HB12.
        assert (HB1_1 : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero B1 (qSort sB)).
        { pose proof (qsubst_typing (Γ' := qvass na0 ρ0 s0 A0 :: Ξ') Hs_u HB) as H.
          rewrite Hctx_eq1 in H. exact H. }
        assert (Ht1_1 : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero t1 B1).
        { pose proof (qsubst_typing (Γ' := qvass na0 ρ0 s0 A0 :: Ξ') Hs_u Ht) as H.
          rewrite Hctx_eq1 in H. exact H. }
        assert (Ht2_2 : qtyping Σ Μ (qvass na0 ρ0 s0 A2 :: Γ2) MZero t2 B2).
        { pose proof (qsubst_typing (Γ' := qvass na0 ρ0 s0 A0 :: Ξ') Hs_u' Ht) as H.
          rewrite Hctx_eq2 in H. exact H. }
        assert (Ht2_1 : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero t2 B1).
        { eapply qtype_Conv;
            [exact (qtyping_ctx_conv (qctx_conv_sym Hcc) Ht2_2)
            | exact HB1_1 | apply qconv_Sym; exact HB12]. }
        assert (HA1_wk : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero (qlift0 1 A1) (qSort s0)).
        { exact (qlift0_typing (Δ := [qvass na0 ρ0 s0 A1]) Hwf_ext1 HA1_1). }
        assert (HB1_wk : qtyping Σ Μ (qvass na0 ρ0 s0 (qlift0 1 A1) :: qvass na0 ρ0 s0 A1 :: Γ1)
                           MZero (qlift 1 1 B1) (qSort sB)).
        { pose proof (qlift_typing (Γ' := [qvass na0 ρ0 s0 A1]) (Δ := [qvass na0 ρ0 s0 A1]) Hwf_ext1 HB1_1) as H.
          cbn [qlift_ctx app length qlift] in H. exact H. }
        assert (Ht1_wk : qtyping Σ Μ (qvass na0 ρ0 s0 (qlift0 1 A1) :: qvass na0 ρ0 s0 A1 :: Γ1)
                           MZero (qlift 1 1 t1) (qlift 1 1 B1)).
        { pose proof (qlift_typing (Γ' := [qvass na0 ρ0 s0 A1]) (Δ := [qvass na0 ρ0 s0 A1]) Hwf_ext1 Ht1_1) as H.
          cbn [qlift_ctx app length qlift] in H. exact H. }
        assert (Ht2_wk : qtyping Σ Μ (qvass na0 ρ0 s0 (qlift0 1 A1) :: qvass na0 ρ0 s0 A1 :: Γ1)
                           MZero (qlift 1 1 t2) (qlift 1 1 B1)).
        { pose proof (qlift_typing (Γ' := [qvass na0 ρ0 s0 A1]) (Δ := [qvass na0 ρ0 s0 A1]) Hwf_ext1 Ht2_1) as H.
          cbn [qlift_ctx app length qlift] in H. exact H. }
        assert (HL1_wk : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero
                           (qLambda na0 ρ0 s0 sB (qlift0 1 A1) (qlift 1 1 B1) (qlift 1 1 t1))
                           (qProd na0 ρ0 s0 sB (qlift0 1 A1) (qlift 1 1 B1))).
        { apply qtype_Lambda; [exact HA1_wk | exact Hrel0 | exact HB1_wk | rewrite eff_mode_zero; exact Ht1_wk]. }
        assert (HL2_wk : qtyping Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1) MZero
                           (qLambda na0 ρ0 s0 sB (qlift0 1 A2) (qlift 1 1 B2) (qlift 1 1 t2))
                           (qProd na0 ρ0 s0 sB (qlift0 1 A1) (qlift 1 1 B1))).
        { pose proof (qsubst_typing (Γ' := Ξ') Hs_u' HLt) as HL2_2.
          cbn [qsubst] in HL2_2.
          pose proof (qtyping_ctx_conv (qctx_conv_sym Hcc') HL2_2) as HL2_1.
          assert (HProd1 : qtyping Σ Μ Γ1 MZero (qProd na0 ρ0 s0 sB A1 B1) (qSort (Sort.sort_of_product s0 sB))).
          { pose proof (qsubst_typing (Γ' := Ξ') Hs_u HProd) as H. cbn [qsubst] in H. exact H. }
          assert (Hcc_a21 : qctx_conv Σ Μ (qvass na0 ρ0 s0 A2 :: Γ1) (qvass na0 ρ0 s0 A1 :: Γ1)).
          { eapply qcc_vass; try eassumption; [exact (qctx_conv_refl HwfΓ1) | apply qconv_Sym; exact HA12_1 | apply qconv_Sym; exact HA12_1]. }
          assert (HProd_conv : qconv Σ Μ Γ1
                                 (qProd na0 ρ0 s0 sB A2 B2) (qProd na0 ρ0 s0 sB A1 B1)
                                 (qSort (Sort.sort_of_product s0 sB))).
          { eapply qconv_Prod;
              [reflexivity | apply eq_sort_refl | exact Hws0
              | apply eq_sort_refl | exact HwsB
              | exact HA2_1 | exact Hrel0 | apply qconv_Sym; exact HA12_1
              | apply qconv_Sym; exact (qconv_ctx_conv (qctx_conv_sym Hcc_a21) HB12)]. }
          assert (HL2_1' : qtyping Σ Μ Γ1 MZero (qLambda na0 ρ0 s0 sB A2 B2 t2) (qProd na0 ρ0 s0 sB A1 B1)).
          { eapply qtype_Conv; [exact HL2_1 | exact HProd1 | exact HProd_conv]. }
          pose proof (qlift0_typing (Δ := [qvass na0 ρ0 s0 A1]) Hwf_ext1 HL2_1') as H.
          cbn [qlift0 qlift] in H. exact H. }
        assert (Hbeta1 : qconv Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1)
                           (qApp na0 ρ0 s0 sB (qlift0 1 A1) (qlift 1 1 B1)
                              (qLambda na0 ρ0 s0 sB (qlift0 1 A1) (qlift 1 1 B1) (qlift 1 1 t1)) (qRel 0))
                           t1 B1).
        { rewrite <- (qsubst1_qRel0_qlift11 t1 0) at 2.
          rewrite <- (qsubst1_qRel0_qlift11 B1 0) at 3.
          eapply qconv_Beta; [exact HA1_wk | exact Hrel0 | exact HB1_wk | exact Ht1_wk | exact Hrel_0 | exact HL1_wk]. }
        assert (Hbeta2 : qconv Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1)
                           (qApp na0 ρ0 s0 sB (qlift0 1 A1) (qlift 1 1 B1)
                              (qLambda na0 ρ0 s0 sB (qlift0 1 A2) (qlift 1 1 B2) (qlift 1 1 t2)) (qRel 0))
                           t2 B1).
        { rewrite <- (qsubst1_qRel0_qlift11 t2 0) at 2.
          rewrite <- (qsubst1_qRel0_qlift11 B1 0) at 2.
          eapply qconv_Beta; [exact HA1_wk | exact Hrel0 | exact HB1_wk | exact Ht2_wk | exact Hrel_0 | exact HL2_wk]. }
        assert (Happ : qconv Σ Μ (qvass na0 ρ0 s0 A1 :: Γ1)
                         (qApp na0 ρ0 s0 sB (qlift0 1 A1) (qlift 1 1 B1)
                            (qLambda na0 ρ0 s0 sB (qlift0 1 A1) (qlift 1 1 B1) (qlift 1 1 t1)) (qRel 0))
                         (qApp na0 ρ0 s0 sB (qlift0 1 A1) (qlift 1 1 B1)
                            (qLambda na0 ρ0 s0 sB (qlift0 1 A2) (qlift 1 1 B2) (qlift 1 1 t2)) (qRel 0))
                         B1).
        { rewrite <- (qsubst1_qRel0_qlift11 B1 0) at 4.
          eapply qconv_App;
            [reflexivity | apply eq_sort_refl | exact Hws0
            | apply eq_sort_refl | exact HwsB
            | exact HA1_wk | exact Hrel0 | apply qconv_Refl; exact HA1_wk
            | apply qconv_Refl; exact HB1_wk
            | exact HLt_wk
            | apply qconv_Refl; exact Hrel_0]. }
        eapply (qconv_trans_wf Hwf_ext1); [apply qconv_Sym; exact Hbeta1 |].
        eapply (qconv_trans_wf Hwf_ext1); [exact Happ | exact Hbeta2]. }
      rewrite Hctx_eq1, Hctx_eq2. cbn [length].
      split; [exact Hcc | split; [exact Hpart1 | exact Hpart2]].
  Qed.

  (** Pointwise-convertible multi-step substitution for a let-free telescope [Δ]. *)
  Inductive qconv_subslet_no_lets (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext)
    : list qterm -> list qterm -> qcontext -> Type :=
  | qcs_nil : qconv_subslet_no_lets Σ Μ Γ [] [] []
  | qcs_vass s1 s2 t1 t2 na ρ sA A Δ :
      qconv_subslet_no_lets Σ Μ Γ s1 s2 Δ ->
      qtyping Σ Μ Γ MZero t1 (qsubst0 s1 A) ->
      qtyping Σ Μ Γ MZero t2 (qsubst0 s1 A) ->
      qconv Σ Μ Γ t1 t2 (qsubst0 s1 A) ->
      qconv_subslet_no_lets Σ Μ Γ (t1 :: s1) (t2 :: s2) (qvass na ρ sA A :: Δ).

  Lemma qwf_local_no_lets_app {Σ Μ Γ Δ1 Δ2} :
    qwf_local_no_lets Σ Μ Γ Δ2 ->
    qwf_local_no_lets Σ Μ (Δ2 ++ Γ) Δ1 ->
    qwf_local_no_lets Σ Μ Γ (Δ1 ++ Δ2).
  Proof.
    intros H2 H1. induction H1; cbn [app]; [exact H2 |].
    apply qwfl_vass; [exact IHqwf_local_no_lets | rewrite <- app_assoc; exact q | exact b].
  Qed.

  Lemma qwf_local_no_lets_qsubst {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ s Ξ} :
    qsubslet Σ Μ Γ MZero s Δ ->
    qwf_local_no_lets Σ Μ (Δ ++ Γ) Ξ ->
    qwf_local_no_lets Σ Μ Γ (qsubst_ctx s 0 Ξ).
  Proof.
    intros Hs Hwf. induction Hwf as [| na ρ s0 A Ξ' Hwf' IH HA Hrel].
    - constructor.
    - cbn [qsubst_ctx qsubst_decl]. rewrite Nat.add_0_r. apply qwfl_vass; [exact IH | | exact Hrel].
      exact (qsubst_typing (Γ' := Ξ') Hs HA).
  Qed.

  Lemma qwf_local_no_lets_forget_wf {Σ Μ Γ Δ} :
    wf_local Σ (forget_ctx Γ) ->
    qwf_local_no_lets Σ Μ Γ Δ ->
    wf_local Σ (forget_ctx (Δ ++ Γ)).
  Proof.
    intros HwfΓ H. induction H as [| na ρ s A Δ' _ IH HA [Hrel]]; cbn [app]; [exact HwfΓ |].
    exact (wf_local_qvass IH HA Hrel).
  Qed.

  Lemma qsubst_ctx_app_simpl s1 s2 k Ξ :
    qsubst_ctx (s1 ++ s2) k Ξ = qsubst_ctx s1 k (qsubst_ctx s2 (#|s1| + k) Ξ).
  Proof.
    induction Ξ as [| d Ξ' IH]; cbn; [reflexivity |].
    cbn [qsubst_ctx qsubst_decl]. f_equal; [| exact IH].
    destruct d as [na ρ ds [b|] ty]; unfold qsubst_decl; cbn; f_equal.
    - f_equal. rewrite qsubst_app_simpl, qsubst_ctx_length. f_equal. f_equal. lia.
    - rewrite qsubst_app_simpl, qsubst_ctx_length. f_equal. f_equal. lia.
    - rewrite qsubst_app_simpl, qsubst_ctx_length. f_equal. f_equal. lia.
  Qed.

  (** Multi-step substitution congruence into sort-typed terms over any let-free
      telescope [Δ] (with an optional upper let-free telescope [Ξ]). *)
  Lemma qconv_subst_sort_gen {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ s1 s2} :
    wf_local Σ (forget_ctx Γ) ->
    qwf_local_no_lets Σ Μ Γ Δ ->
    qconv_subslet_no_lets Σ Μ Γ s1 s2 Δ ->
    qsubslet Σ Μ Γ MZero s1 Δ ×
    (forall Ξ t s,
       qwf_local_no_lets Σ Μ (Δ ++ Γ) Ξ ->
       qtyping Σ Μ (Ξ ++ Δ ++ Γ) MZero t (qSort s) ->
       qconv Σ Μ (qsubst_ctx s1 0 Ξ ++ Γ) (qsubst s1 #|Ξ| t) (qsubst s2 #|Ξ| t) (qSort s)).
  Proof.
    intros HwfΓ HwfΔ Hcs.
    induction Hcs as [| s1' s2' t1 t2 na ρ sA A Δ' Hcs' IH Ht1 Ht2 Htt'].
    - split; [constructor |].
      intros Ξ t s _ Ht.
      assert (Hqnil : forall l k, qsubst_ctx [] k l = l).
      { intros l. induction l as [| [na ρ ds [b|] ty] l' IHl]; intros k; cbn; [reflexivity | |];
        f_equal; try apply IHl; unfold qsubst_decl; cbn; rewrite !qsubst_empty; reflexivity. }
      rewrite Hqnil, !qsubst_empty.
      apply qconv_Refl. exact Ht.
    - inversion HwfΔ as [| ? ? ? ? ? HwfΔ' HA Hrel]; subst.
      destruct (IH HwfΔ') as [Hs1' IHconv].
      assert (Hs1 : qsubslet Σ Μ Γ MZero (t1 :: s1') (qvass na ρ sA A :: Δ')).
      { constructor; [exact Hs1' | rewrite qsubst_mode_zero; exact Ht1]. }
      split; [exact Hs1 |].
      intros Ξ t s HwfΞ Ht.
      assert (HwfΞ' : qwf_local_no_lets Σ Μ (Δ' ++ Γ) (Ξ ++ [qvass na ρ sA A])).
      { apply qwf_local_no_lets_app; [apply qwfl_vass; [constructor | exact HA | exact Hrel] | exact HwfΞ]. }
      assert (Ht_reassoc : qtyping Σ Μ ((Ξ ++ [qvass na ρ sA A]) ++ Δ' ++ Γ) MZero t (qSort s)).
      { rewrite <- app_assoc. exact Ht. }
      pose proof (IHconv (Ξ ++ [qvass na ρ sA A]) t s HwfΞ' Ht_reassoc) as Hih.
      rewrite length_app in Hih; cbn [length] in Hih; rewrite Nat.add_1_r in Hih.
      assert (Hctx_split : qsubst_ctx s1' 0 (Ξ ++ [qvass na ρ sA A]) ++ Γ =
                           qsubst_ctx s1' 1 Ξ ++ [qvass na ρ sA (qsubst0 s1' A)] ++ Γ).
      { rewrite qsubst_ctx_app. cbn [qsubst_ctx qsubst_decl length Nat.add]. rewrite <- app_assoc. reflexivity. }
      rewrite Hctx_split in Hih.
      assert (Hwf_src : wf_local Σ (forget_ctx (qsubst_ctx s1' 1 Ξ ++ [qvass na ρ sA (qsubst0 s1' A)] ++ Γ))).
      { rewrite <- Hctx_split.
        exact (qwf_local_no_lets_forget_wf HwfΓ (qwf_local_no_lets_qsubst Hs1' HwfΞ')). }
      assert (Hs_t2 : qsubslet Σ Μ Γ MZero [t2] [qvass na ρ sA (qsubst0 s1' A)]).
      { apply (qsubslet_ass_tip (σ := MZero)). rewrite qsubst_mode_zero. exact Ht2. }
      (* Step 2 via qsubst_qconv with [t2] *)
      pose proof (qsubst_qconv (Γ' := qsubst_ctx s1' 1 Ξ) Hs_t2 Hwf_src Hih) as Hstep2_in2.
      rewrite qsubst_ctx_length in Hstep2_in2.
      (* Step 1 via qconv_subst1_vass_gen with t1 ≡ t2 *)
      assert (HA_s1' : qtyping Σ Μ Γ MZero (qsubst0 s1' A) (qSort sA)).
      { exact (qsubst_typing (Γ' := []) Hs1' HA). }
      assert (HwfΞ_s1' : qwf_local_no_lets Σ Μ (qvass na ρ sA (qsubst0 s1' A) :: Γ) (qsubst_ctx s1' 1 Ξ)).
      { clear -wfΣ positivity_stable gcc Hs1' HwfΞ HA Hrel.
        induction HwfΞ as [| na0 ρ0 s0 A0 Ξ0 HwfΞ0 IH0 HA0 Hrel0]; cbn [qsubst_ctx]; [constructor |].
        cbn [qsubst_ctx qsubst_decl]. apply qwfl_vass; [exact IH0 | | exact Hrel0].
        pose proof (qsubst_typing (Γ' := Ξ0 ++ [qvass na ρ sA A]) Hs1'
                      ltac:(rewrite <- app_assoc; exact HA0)) as Hsub.
        rewrite qsubst_ctx_app in Hsub. cbn [qsubst_ctx qsubst_decl length Nat.add] in Hsub.
        rewrite <- app_assoc, length_app in Hsub; cbn [length] in Hsub; rewrite Nat.add_1_r in Hsub.
        replace (#|Ξ0| + 1) with (S #|Ξ0|) by lia.
        exact Hsub. }
      destruct (qconv_subst1_vass_gen HA_s1' Hrel Ht1 Ht2 Htt' (qsubst_ctx s1' 1 Ξ) HwfΞ_s1')
        as [Hcc_12 [Hsort_12 _]].
      assert (Ht_s1' : qtyping Σ Μ (qsubst_ctx s1' 1 Ξ ++ qvass na ρ sA (qsubst0 s1' A) :: Γ)
                         MZero (qsubst s1' (S #|Ξ|) t) (qSort s)).
      { pose proof (qsubst_typing (Γ' := Ξ ++ [qvass na ρ sA A]) Hs1' Ht_reassoc) as H.
        rewrite Hctx_split, length_app in H; cbn [length] in H; rewrite Nat.add_1_r in H.
        exact H. }
      pose proof (Hsort_12 _ s Ht_s1') as Hstep1.
      rewrite qsubst_ctx_length in Hstep1.
      pose proof (qconv_ctx_conv (qctx_conv_sym Hcc_12) Hstep2_in2) as Hstep2.
      change (t1 :: s1') with ([t1] ++ s1').
      change (t2 :: s2') with ([t2] ++ s2').
      rewrite (qsubst_ctx_app_simpl [t1] s1' 0 Ξ). cbn [length Nat.add].
      rewrite (qsubst_app_simpl t [t1] s1' #|Ξ|).
      rewrite (qsubst_app_simpl t [t2] s2' #|Ξ|).
      cbn [length Nat.add].
      assert (Hwf_dst : wf_local Σ (forget_ctx (qsubst_ctx [t1] 0 (qsubst_ctx s1' 1 Ξ) ++ Γ))).
      { change 1 with (#|[t1]| + 0). rewrite <- (qsubst_ctx_app_simpl [t1] s1' 0 Ξ).
        exact (qwf_local_no_lets_forget_wf HwfΓ (qwf_local_no_lets_qsubst Hs1 HwfΞ)). }
      rewrite Nat.add_1_r.
      eapply (qconv_trans_wf Hwf_dst); [exact Hstep1 | exact Hstep2].
  Qed.

  Corollary qconv_subst0_sort {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ Δ s1 s2 t s} :
    wf_local Σ (forget_ctx Γ) ->
    qwf_local_no_lets Σ Μ Γ Δ ->
    qconv_subslet_no_lets Σ Μ Γ s1 s2 Δ ->
    qtyping Σ Μ (Δ ++ Γ) MZero t (qSort s) ->
    qconv Σ Μ Γ (qsubst0 s1 t) (qsubst0 s2 t) (qSort s).
  Proof.
    intros HwfΓ HwfΔ Hcs Ht.
    exact (snd (qconv_subst_sort_gen HwfΓ HwfΔ Hcs) [] t s (qwfl_nil _ _ _) Ht).
  Qed.

  (** ** Case Motive Spine Decomposition ([qcase_type_last_app])

      Exposes the final [qApp] on scrutinee [c] in [qcase_type qpredctx p indices c],
      whose head, domain, and codomain [qSort p.(qpsort)] are completely
      independent of [c]. This makes [qred_case_c] hold with ZERO extra hypotheses! *)

  Lemma qapp_spine_tel_last (Δt : qcontext) (d_head : qcontext_decl) (s : Sort.t) (T : qterm)
    (σ indices : list qterm) :
    d_head.(qd_body) = None ->
    #|indices| = qcontext_assumptions Δt ->
    { sp_pre : list qapp_annot & { A_last : qterm & { B_last : qterm &
      forall c,
        qapp_spine_tel (Δt ++ [d_head]) s T σ (indices ++ [c]) =
        sp_pre ++ [mk_qapp_annot d_head.(qd_name) d_head.(qd_mult) d_head.(qd_sort) s A_last B_last c] /\
        (forall s0, T = qSort s0 -> B_last = qSort s0) } } }.
  Proof.
    intros Hbd. revert σ indices.
    induction Δt as [| [na ρ ds [b|] ty] Δt' IH]; intros σ indices Hlen; cbn [qcontext_assumptions qd_body] in Hlen.
    - destruct indices; [| cbn in Hlen; lia].
      exists [], (qsubst σ 0 d_head.(qd_type)), (qsubst σ 1 T).
      intro c. cbn [app qapp_spine_tel]. rewrite Hbd.
      cbn [List.rev qit_sort_of_prod qit_mkProd_or_LetIn].
      split; [reflexivity | intros s0 ->; reflexivity].
    - destruct (IH (qsubst σ 0 b :: σ) indices Hlen) as [sp [A_l [B_l Hrec]]].
      exists sp, A_l, B_l. intro c. cbn [app qapp_spine_tel]. exact (Hrec c).
    - destruct indices as [| a indices']; [cbn in Hlen; lia |].
      cbn [length] in Hlen.
      destruct (IH (a :: σ) indices' ltac:(lia)) as [sp [A_l [B_l Hrec]]].
      exists (mk_qapp_annot na ρ ds
                (qit_sort_of_prod (List.rev (Δt' ++ [d_head])) s)
                (qsubst σ 0 ty)
                (qsubst σ 1 (qit_mkProd_or_LetIn (List.rev (Δt' ++ [d_head])) s T))
                a :: sp),
             A_l, B_l.
      intro c. cbn [app qapp_spine_tel].
      destruct (Hrec c) as [Hsp HT].
      rewrite Hsp. split; [reflexivity | exact HT].
  Qed.

  Lemma qcontext_assumptions_rev (Δ : qcontext) :
    qcontext_assumptions (List.rev Δ) = qcontext_assumptions Δ.
  Proof.
    induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; cbn; [reflexivity | |];
    rewrite qcontext_assumptions_app; cbn; lia.
  Qed.

  Lemma qcase_predicate_context_head {ind mdecl idecl qmdecl qidecl p} :
    #|p.(qpcontext)| = S #|qidecl.(qind_indices)| ->
    { d_head : qcontext_decl & { qpred_tail : qcontext &
      qcase_predicate_context ind mdecl idecl qmdecl qidecl p = d_head :: qpred_tail /\
      d_head.(qd_body) = None /\
      qcontext_assumptions qpred_tail = qcontext_assumptions qidecl.(qind_indices) } }.
  Proof.
    intros Hlen.
    unfold qcase_predicate_context, qcase_predicate_context_gen, qpre_case_predicate_context_gen,
           qind_predicate_context, qinst_case_context.
    cbn [qsubst_instance_ctx List.map].
    destruct p.(qpcontext) as [| dp pctx']; [cbn in Hlen; lia |].
    unfold qforget_types; cbn [List.map].
    cbn [qsubst_ctx qsubst_decl map2].
    eexists _, _. split; [reflexivity | split; [reflexivity |]].
    assert (Hmap2 : forall nas (Δ : qcontext),
      #|nas| = #|Δ| ->
      qcontext_assumptions (map2 qset_binder_name nas Δ) = qcontext_assumptions Δ).
    { intros nas. induction nas as [| na nas' IHn]; intros [| [n0 r0 s0 [b0|] t0] Δ'] Hl; cbn in *; try lia; try reflexivity.
      - apply IHn; lia.
      - f_equal. apply IHn; lia. }
    assert (Hmap_inst : forall u (Δ : qcontext),
      qcontext_assumptions (List.map (qsubst_instance_decl u) Δ) = qcontext_assumptions Δ).
    { intros u Δ. induction Δ as [| [n0 r0 s0 [b0|] t0] Δ' IHd]; cbn; [reflexivity | apply IHd | f_equal; apply IHd]. }
    assert (Hsubst_ass : forall s k (Δ : qcontext),
      qcontext_assumptions (qsubst_ctx s k Δ) = qcontext_assumptions Δ).
    { intros s k Δ. induction Δ as [| [n0 r0 s0 [b0|] t0] Δ' IHd]; cbn; [reflexivity | apply IHd | f_equal; apply IHd]. }
    assert (Hlift_ass : forall n k (Δ : qcontext),
      qcontext_assumptions (qlift_ctx n k Δ) = qcontext_assumptions Δ).
    { intros n k Δ. induction Δ as [| [n0 r0 s0 [b0|] t0] Δ' IHd]; cbn; [reflexivity | apply IHd | f_equal; apply IHd]. }
    rewrite Hmap2.
    - rewrite Hsubst_ass, Hmap_inst. unfold qexpand_lets_ctx, qexpand_lets_k_ctx.
      rewrite Hsubst_ass, Hlift_ass. reflexivity.
    - rewrite length_map, qsubst_ctx_length, length_map, qexpand_lets_ctx_length. cbn in Hlen. lia.
  Qed.

  Lemma qmkApps_app t l1 l2 :
    qmkApps t (l1 ++ l2) = qmkApps (qmkApps t l1) l2.
  Proof.
    revert t. induction l1 as [| a l1' IH]; intros t; cbn; [reflexivity | apply IH].
  Qed.

  Lemma qcase_type_last_app {ind mdecl idecl qmdecl qidecl p indices} :
    #|p.(qpcontext)| = S #|qidecl.(qind_indices)| ->
    #|indices| = qcontext_assumptions qidecl.(qind_indices) ->
    let qpredctx := qcase_predicate_context ind mdecl idecl qmdecl qidecl p in
    { na_s : aname & { ρ_s : mult & { sA_s : sort & { A_s : qterm & { F_idx : qterm &
      forall c,
        qcase_type qpredctx p indices c =
        qApp na_s ρ_s sA_s (Sort.super p.(qpsort)) A_s (qSort p.(qpsort)) F_idx c } } } } }.
  Proof.
    intros Hplen Hilen qpredctx.
    destruct (qcase_predicate_context_head (ind := ind) (mdecl := mdecl) (idecl := idecl)
                (qmdecl := qmdecl) (qidecl := qidecl) (p := p) Hplen)
      as [d_head [qpred_tail [Hpred [Hbd Htail]]]].
    assert (Hilen' : #|indices| = qcontext_assumptions (List.rev qpred_tail)).
    { rewrite qcontext_assumptions_rev, Htail. exact Hilen. }
    destruct (qapp_spine_tel_last (List.rev qpred_tail) d_head (Sort.super p.(qpsort)) (qSort p.(qpsort))
                [] indices Hbd Hilen')
      as [sp_pre [A_last [B_last Hrec]]].
    exists d_head.(qd_name), d_head.(qd_mult), d_head.(qd_sort), A_last,
           (qmkApps (qcase_motive qpredctx p) sp_pre).
    intro c.
    unfold qcase_type, qapp_spine.
    unfold qpredctx at 2.
    rewrite Hpred. cbn [List.rev].
    destruct (Hrec c) as [Hsp HB].
    rewrite Hsp, (HB p.(qpsort) eq_refl).
    rewrite qmkApps_app. reflexivity.
  Qed.

End ConversionAndContextHelpers.


(* ========================================================================= *)
(** * Section 4: Simultaneous Witness-Free Subject Reduction & Conversion    *)
(* ========================================================================= *)

Section SubjectReduction.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

  Lemma qcontext_assumptions_qsubst_instance_ctx u Δ :
    qcontext_assumptions (qsubst_instance_ctx u Δ) = qcontext_assumptions Δ.
  Proof.
    induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; cbn; [reflexivity | exact IH | f_equal; exact IH].
  Qed.

  Lemma qsubst_instance_ctx_app u Δ1 Δ2 :
    qsubst_instance_ctx u (Δ1 ++ Δ2) = qsubst_instance_ctx u Δ1 ++ qsubst_instance_ctx u Δ2.
  Proof.
    unfold qsubst_instance_ctx. apply map_app.
  Qed.

  Lemma qeq_context_upto_names_no_lets {Γ Δ} :
    qeq_context_upto_names Γ Δ ->
    qcontext_no_lets Γ = qcontext_no_lets Δ.
  Proof.
    intros H. induction H as [| d1 d2 l1 l2 Hd _ IH]; cbn; [reflexivity |].
    destruct Hd; cbn; [exact IH | reflexivity].
  Qed.

  Lemma qeq_context_upto_names_assumptions {Γ Δ} :
    qeq_context_upto_names Γ Δ ->
    qcontext_assumptions Γ = qcontext_assumptions Δ.
  Proof.
    intros H. induction H as [| d1 d2 l1 l2 Hd _ IH]; cbn; [reflexivity |].
    destruct Hd; cbn; [f_equal; exact IH | exact IH].
  Qed.

  Lemma qctx_inst_mode_mono {Σ Μ Γ σ1 σ2 args Δ} :
    mult_le σ2 σ1 = true ->
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ σ1 args Δ ->
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ σ2 args Δ.
  Proof.
    intros Hle H. induction H as [| na ρ s t i inst Δ Hty Hrest IH | na ρ s b t inst Δ Hrest IH]; constructor.
    - eapply qtyping_mode_mono; [| exact Hty].
      unfold eff_mode. destruct (Sort.is_propositional s); [apply mult_le_refl |].
      destruct σ1, σ2, ρ; cbn in Hle |- *; try reflexivity; discriminate.
    - exact IH.
    - exact IH.
  Qed.

  (** ** 4.1 Beta, Zeta, and Delta *)

  Theorem qred_beta_sr {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ na ρ sA sB A B body u T} :
    wf_qenv Σ Μ ->
    SortPropUnique Σ ->
    Sort.is_propositional sB = false ->
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B (qLambda na ρ sA sB A B body) u) T ->
    qtyping Σ Μ Γ σ (qsubst1 u 0 body) T.
  Proof.
    intros HwfM Hspu HsB Hty.
    destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hlam [Hu Hsub]]]]].
    rewrite (eff_mode_type σ sB HsB) in Hlam, Hu.
    destruct (qtype_Lambda_inv Hlam) as [_ [_ [_ [Hbody _]]]].
    rewrite (eff_mode_type σ sB HsB) in Hbody.
    eapply qsubty_chain_typing; [exact Hsub |].
    exact (qsubst1_typing_app HwfM Hspu HA Hbody Hu).
  Qed.

  Lemma qred_beta_sr_nonprop {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ na ρ sA sB A B body u T} :
    Sort.is_propositional sA = false ->
    Sort.is_propositional sB = false ->
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B (qLambda na ρ sA sB A B body) u) T ->
    qtyping Σ Μ Γ σ (qsubst1 u 0 body) T.
  Proof.
    intros HsA HsB Hty.
    destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hlam [Hu Hsub]]]]].
    rewrite (eff_mode_type σ sB HsB) in Hlam, Hu.
    rewrite (eff_mode_type _ sA HsA) in Hu.
    destruct (qtype_Lambda_inv Hlam) as [_ [_ [_ [Hbody _]]]].
    rewrite (eff_mode_type σ sB HsB) in Hbody.
    eapply qsubty_chain_typing; [exact Hsub |].
    exact (qsubst1_typing_nonprop HsA Hu Hbody).
  Qed.

  Lemma qred_beta_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ na ρ sA sB A B body u T} :
    qtyping Σ Μ Γ MZero (qApp na ρ sA sB A B (qLambda na ρ sA sB A B body) u) T ->
    qconv Σ Μ Γ (qApp na ρ sA sB A B (qLambda na ρ sA sB A B body) u) (qsubst1 u 0 body) T.
  Proof.
    intros Hty.
    destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hlam [Hu Hsub]]]]].
    rewrite eff_mode_zero in Hlam, Hu. rewrite mult_mul_zero_l, eff_mode_zero in Hu.
    destruct (qtype_Lambda_inv Hlam) as [_ [_ [_ [Hbody _]]]].
    rewrite eff_mode_zero in Hbody.
    eapply qsubty_chain_qconv; [exact Hsub |].
    eapply qconv_Beta; [exact HA | exact Hrel | exact HB | exact Hbody | exact Hu | exact Hlam].
  Qed.

  Theorem qred_zeta_sr {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ na ρ sB sT b B body T0 T} :
    wf_qenv Σ Μ ->
    SortPropUnique Σ ->
    Sort.is_propositional sT = false ->
    qtyping Σ Μ Γ σ (qLetIn na ρ sB sT b B body T0) T ->
    qtyping Σ Μ Γ σ (qsubst1 b 0 body) T.
  Proof.
    intros HwfM Hspu HsT Hty.
    destruct (qtype_LetIn_inv Hty) as [HB [Hrel [Hb [HT0 [Hbody Hsub]]]]].
    rewrite (eff_mode_type σ sT HsT) in Hb, Hbody.
    eapply qsubty_chain_typing; [exact Hsub |].
    exact (qsubst1_let_typing_app HwfM Hspu HB Hbody Hb).
  Qed.

  Lemma qred_zeta_sr_nonprop {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ na ρ sB sT b B body T0 T} :
    Sort.is_propositional sB = false ->
    Sort.is_propositional sT = false ->
    qtyping Σ Μ Γ σ (qLetIn na ρ sB sT b B body T0) T ->
    qtyping Σ Μ Γ σ (qsubst1 b 0 body) T.
  Proof.
    intros HsB HsT Hty.
    destruct (qtype_LetIn_inv Hty) as [HB [Hrel [Hb [HT0 [Hbody Hsub]]]]].
    rewrite (eff_mode_type σ sT HsT) in Hb, Hbody.
    rewrite (eff_mode_type _ sB HsB) in Hb.
    eapply qsubty_chain_typing; [exact Hsub |].
    exact (qsubst1_let_typing_nonprop HsB Hb Hbody).
  Qed.

  Lemma qred_zeta_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ na ρ sB sT b B body T0 T} :
    qtyping Σ Μ Γ MZero (qLetIn na ρ sB sT b B body T0) T ->
    qconv Σ Μ Γ (qLetIn na ρ sB sT b B body T0) (qsubst1 b 0 body) T.
  Proof.
    intros Hty.
    destruct (qtype_LetIn_inv Hty) as [HB [Hrel [Hb [HT0 [Hbody Hsub]]]]].
    rewrite eff_mode_zero in Hb, Hbody. rewrite mult_mul_zero_l, eff_mode_zero in Hb.
    eapply qsubty_chain_qconv; [exact Hsub |].
    eapply qconv_Zeta; [exact Hb | exact HB | exact Hrel | exact Hbody | exact HT0].
  Qed.

  Theorem qred_delta_sr {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ cst decl body qbody u T} :
    wf_qenv Σ Μ ->
    declared_constant Σ cst decl ->
    decl.(cst_body) = Some body ->
    qenv_const_body Μ cst = Some qbody ->
    Sort.is_propositional (qenv_const_sort Μ cst) = false ->
    qtyping Σ Μ Γ σ (qConst cst u) T ->
    qtyping Σ Μ Γ σ (qsubst_instance u qbody) T.
  Proof.
    intros HwfM Hdecl Hbd Hqbd Hns Hty.
    destruct (qtype_Const_inv_chain Hty) as [decl' [qT [Hwf [Hdecl' [Hinst [Hqt [Hft [Hml Hsub]]]]]]]].
    pose proof (declared_constant_inj_nodup (wf_declarations_NoDup wfΣ) Hdecl Hdecl') as <-.
    destruct (HwfM cst decl Hdecl) as [qT' [[[Hqt' _] _] Hbody_ex]].
    rewrite Hqt in Hqt'. injection Hqt' as ->.
    destruct (Hbody_ex body Hbd) as [qbody' [[Hqbd' _] Hty_body]].
    rewrite Hqbd in Hqbd'. injection Hqbd' as ->.
    eapply qsubty_chain_typing; [exact Hsub |].
    pose proof (Hty_body u Γ Hwf Hinst) as Hbody_ty.
    assert (Hns_u : Sort.is_propositional (subst_instance_sort u (qenv_const_sort Μ cst)) = false).
    { rewrite is_propositional_subst_instance. exact Hns. }
    unfold eff_mode in Hml, Hbody_ty. rewrite Hns_u in Hml, Hbody_ty.
    eapply qtyping_mode_mono; [exact Hml | exact Hbody_ty].
  Qed.

  Lemma qred_delta_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ cst decl body qbody u T} :
    wf_qenv Σ Μ ->
    declared_constant Σ cst decl ->
    decl.(cst_body) = Some body ->
    qenv_const_body Μ cst = Some qbody ->
    qtyping Σ Μ Γ MZero (qConst cst u) T ->
    qconv Σ Μ Γ (qConst cst u) (qsubst_instance u qbody) T.
  Proof.
    intros HwfM Hdecl Hbd Hqbd Hty.
    destruct (qtype_Const_inv_chain Hty) as [decl' [qT [Hwf [Hdecl' [Hinst [Hqt [Hft [Hml Hsub]]]]]]]].
    pose proof (declared_constant_inj_nodup (wf_declarations_NoDup wfΣ) Hdecl Hdecl') as <-.
    destruct (HwfM cst decl Hdecl) as [qT' [[[Hqt' _] _] Hbody_ex]].
    rewrite Hqt in Hqt'. injection Hqt' as ->.
    destruct (Hbody_ex body Hbd) as [qbody' [[Hqbd' Hfb] _]].
    rewrite Hqbd in Hqbd'. injection Hqbd' as ->.
    eapply qsubty_chain_qconv; [exact Hsub |].
    eapply qconv_Delta; try eassumption.
    eapply qtype_Const; try eassumption.
  Qed.

  (** ** 4.2 Fixpoint Unfolding ([qred_fix]) *)

  Lemma qfix_subst_aux_cons mfix n :
    (fix aux (m : nat) : list qterm :=
       match m with 0 => [] | S m' => qFix mfix m' :: aux m' end) (S n) =
    qFix mfix n ::
    (fix aux (m : nat) : list qterm :=
       match m with 0 => [] | S m' => qFix mfix m' :: aux m' end) n.
  Proof. reflexivity. Qed.

  Lemma firstn_S_nth_error {A : Type} (l : list A) (n : nat) (x : A) :
    nth_error l n = Some x ->
    firstn (S n) l = firstn n l ++ [x].
  Proof.
    revert n. induction l as [| y ys IH]; intros [| n'] H; cbn in *; try discriminate.
    - injection H as ->. reflexivity.
    - f_equal. apply IH. exact H.
  Qed.

  Lemma skipn_nth_error_cons {A : Type} (l : list A) (n : nat) (x : A) :
    nth_error l n = Some x ->
    skipn n l = x :: skipn (S n) l.
  Proof.
    revert n. induction l as [| y ys IH]; intros [| n'] H; cbn in *; try discriminate.
    - injection H as ->. reflexivity.
    - apply IH. exact H.
  Qed.

  Lemma All2i_nth_error_both {A B : Type} {R : nat -> A -> B -> Type} {n l1 l2 k x y} :
    All2i R n l1 l2 ->
    nth_error l1 k = Some x ->
    nth_error l2 k = Some y ->
    R (n + k) x y.
  Proof.
    intros H. revert k. induction H as [| n0 a b l1' l2' Hr _ IH]; intros [| k'] H1 H2; cbn in *; try discriminate.
    - injection H1 as ->. injection H2 as ->. rewrite Nat.add_0_r. exact Hr.
    - replace (n0 + S k') with (S n0 + k') by lia. exact (IH k' H1 H2).
  Qed.

  Lemma qfix_context_firstn mfix n :
    n < #|mfix| ->
    forall d, nth_error mfix n = Some d ->
    List.rev (mapi (fun i d0 => qvass d0.(qdef_name) MMany d0.(qdef_sort) (qlift i 0 d0.(qdef_type))) (firstn (S n) mfix)) =
    qvass d.(qdef_name) MMany d.(qdef_sort) (qlift n 0 d.(qdef_type)) ::
    List.rev (mapi (fun i d0 => qvass d0.(qdef_name) MMany d0.(qdef_sort) (qlift i 0 d0.(qdef_type))) (firstn n mfix)).
  Proof.
    intros Hlt d Hnth.
    rewrite (firstn_S_nth_error _ _ _ Hnth).
    unfold mapi. rewrite mapi_rec_app. cbn [mapi_rec Nat.add].
    rewrite List.firstn_length_le by lia.
    rewrite List.rev_app_distr. cbn [List.rev app]. rewrite Nat.add_0_r. reflexivity.
  Qed.

  Lemma qsubst_qlift_cancel s t :
    qsubst s 0 (qlift #|s| 0 t) = t.
  Proof.
    pose proof (qsubst_app_qlift s [] 0 t) as H.
    rewrite app_nil_r, qsubst_empty in H. exact H.
  Qed.

  Lemma qsubslet_qfix_subst {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ mfix idx decl} :
    wf_local Σ (forget_ctx Γ) ->
    fix_guard Σ (forget_ctx Γ) (List.map (forget_def forget) mfix) ->
    nth_error mfix idx = Some decl ->
    Sort.is_propositional decl.(qdef_sort) = false ->
    All (fun d =>
      qtyping Σ Μ Γ MZero d.(qdef_type) (qSort d.(qdef_sort)) ×
      Box (isSortRel d.(qdef_sort) d.(qdef_name).(binder_relevance))) mfix ->
    All (fun d =>
      qtyping Σ Μ (qfix_context mfix ++ Γ) (eff_mode (eff_mode σ decl.(qdef_sort)) d.(qdef_sort))
        d.(qdef_body) (qlift0 #|mfix| d.(qdef_type)) ×
      qtyping Σ Μ (qfix_context mfix ++ Γ) MZero
        (qlift0 #|mfix| d.(qdef_type)) (qSort d.(qdef_sort)) ×
      Box (isSortRel d.(qdef_sort) d.(qdef_name).(binder_relevance))) mfix ->
    wf_fixpoint Σ (List.map (forget_def forget) mfix) ->
    All (fun ob => on_obligation (typing Σ) (forget_ctx Γ) ob)
        (guard_obligations Σ (List.map (forget_def forget) mfix)) ->
    qsubslet Σ Μ Γ σ (qfix_subst mfix) (qfix_context mfix).
  Proof.
    intros Hwf Hguard Hnth Hns Htypes Hbodies Hwffix Hobs.
    rewrite (eff_mode_type σ _ Hns) in Hbodies.
    unfold qfix_subst, qfix_context.
    assert (Haux : forall n, n <= #|mfix| ->
      qsubslet Σ Μ Γ σ
        ((fix aux (m : nat) : list qterm :=
            match m with 0 => [] | S m' => qFix mfix m' :: aux m' end) n)
        (List.rev (mapi (fun i d0 => qvass d0.(qdef_name) MMany d0.(qdef_sort) (qlift i 0 d0.(qdef_type))) (firstn n mfix)))).
    { induction n as [| n IH]; intros Hle.
      - cbn. constructor.
      - destruct (nth_error mfix n) as [dn|] eqn:Hnn; [| exfalso; apply nth_error_None in Hnn; lia].
        rewrite (qfix_context_firstn mfix n ltac:(lia) dn Hnn).
        cbn [app].
        constructor; [apply IH; lia |].
        set (s_n := (fix aux (m : nat) : list qterm :=
                       match m with 0 => [] | S m' => qFix mfix m' :: aux m' end) n).
        assert (Hlen_aux : #|s_n| = n).
        { unfold s_n. clear. induction n; cbn; congruence. }
        unfold qsubst0.
        replace (qlift n 0 dn.(qdef_type)) with (qlift #|s_n| 0 dn.(qdef_type))
          by (rewrite Hlen_aux; reflexivity).
        rewrite qsubst_qlift_cancel.
        eapply qtype_Fix; [exact Hwf | exact Hguard | exact Hnn | exact Htypes | | exact Hwffix | exact Hobs].
        eapply All_impl; [exact Hbodies |].
        intros d [Hbd [Hty Hrel]].
        split; [| exact (Hty, Hrel)].
        eapply qtyping_mode_mono; [| exact Hbd].
        unfold eff_mode, qsubst_mode.
        destruct (Sort.is_propositional dn.(qdef_sort)),
                 (Sort.is_propositional d.(qdef_sort)), σ; reflexivity. }
    pose proof (Haux #|mfix| (Nat.le_refl _)) as Hres.
    rewrite firstn_all in Hres. exact Hres.
  Qed.

  Lemma qred_fix_head_sr {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ mfix idx d narg fn T} :
    nth_error mfix idx = Some d ->
    Sort.is_propositional d.(qdef_sort) = false ->
    qunfold_fix mfix idx = Some (narg, fn) ->
    qtyping Σ Μ Γ σ (qFix mfix idx) T ->
    qtyping Σ Μ Γ σ fn T.
  Proof.
    intros Hnth Hns Hunf Hty.
    destruct (qtype_Fix_inv Hty) as [decl [Hwf [Hguard [Hnth' [Htypes [Hbodies [Hwffix [Hobs Hsub]]]]]]]].
    rewrite Hnth in Hnth'. injection Hnth' as <-.
    unfold qunfold_fix in Hunf. rewrite Hnth in Hunf. injection Hunf as _ <-.
    pose proof (qsubslet_qfix_subst Hwf Hguard Hnth Hns Htypes Hbodies Hwffix Hobs) as Hsub_fix.
    destruct (nth_error_all Hnth Hbodies) as [Hbd_d _].
    rewrite (eff_mode_type σ _ Hns) in Hbd_d.
    rewrite (eff_mode_type σ _ Hns) in Hbd_d.
    pose proof (qsubst_typing (Γ' := []) Hsub_fix Hbd_d) as Hty_fn.
    cbn [qsubst_ctx app length] in Hty_fn.
    unfold qlift0 in Hty_fn.
    rewrite <- (qfix_subst_length mfix) in Hty_fn.
    rewrite qsubst_qlift_cancel in Hty_fn.
    eapply qsubty_chain_typing; [exact Hsub | exact Hty_fn].
  Qed.

  Lemma qtyping_qmkApps_head_replace {Σ Μ Γ σ h h' args T} :
    (forall σ' T', qtyping Σ Μ Γ σ' h T' -> qtyping Σ Μ Γ σ' h' T') ->
    qtyping Σ Μ Γ σ (qmkApps h args) T ->
    qtyping Σ Μ Γ σ (qmkApps h' args) T.
  Proof.
    intros Hrep. revert h h' σ T Hrep.
    induction args as [| a args' IH]; intros h h' σ T Hrep Hty; cbn in *.
    - exact (Hrep σ T Hty).
    - eapply IH; [| exact Hty].
      intros σ' T' Happ.
      destruct (qtype_App_inv Happ) as [HA [Hrel [HB [Hf [Hu Hsub]]]]].
      eapply qsubty_chain_typing; [exact Hsub |].
      eapply qtype_App; [exact HA | exact Hrel | exact HB | exact (Hrep _ _ Hf) | exact Hu].
  Qed.

  Lemma qtyping_qmkApps_nth_arg {Σ Μ Γ σ h args narg arg T} :
    qtyping Σ Μ Γ σ (qmkApps h args) T ->
    nth_error args narg = Some arg ->
    qtyping Σ Μ Γ MZero arg.(qaa_dom) (qSort arg.(qaa_sdom)) ×
    qtyping Σ Μ Γ MZero arg.(qaa_arg) arg.(qaa_dom).
  Proof.
    revert h σ T narg.
    induction args as [| a args' IH]; intros h σ T narg Hty Hnth; [rewrite nth_error_nil in Hnth; discriminate |].
    destruct narg as [| narg'].
    - injection Hnth as <-.
      cbn [qmkApps] in Hty.
      (* Peel off args' from qmkApps (qApp ... h a) args' *)
      assert (Hpeel : forall l f0 σ0 T0,
        qtyping Σ Μ Γ σ0 (qmkApps f0 l) T0 ->
        { σ1 : mult & { T1 : qterm & qtyping Σ Μ Γ σ1 f0 T1 } }).
      { induction l as [| x l' IHl]; intros f0 σ0 T0 H; cbn in *.
        - exists σ0, T0. exact H.
        - destruct (IHl _ _ _ H) as [σ1 [T1 Happ]].
          destruct (qtype_App_inv Happ) as [_ [_ [_ [Hf _]]]].
          eexists _, _. exact Hf. }
      destruct (Hpeel args' _ _ _ Hty) as [σ1 [T1 Happ]].
      destruct (qtype_App_inv Happ) as [HA [_ [_ [_ [Hu _]]]]].
      split; [exact HA | eapply qtyping_mode_mono; [apply mult_le_zero_l | exact Hu]].
    - cbn [qmkApps] in Hty. exact (IH _ _ _ _ Hty Hnth).
  Qed.

  Theorem qred_fix_sr {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ σ mfix idx d narg fn args T} :
    nth_error mfix idx = Some d ->
    Sort.is_propositional d.(qdef_sort) = false ->
    qunfold_fix mfix idx = Some (narg, fn) ->
    qtyping Σ Μ Γ σ (qmkApps (qFix mfix idx) args) T ->
    qtyping Σ Μ Γ σ (qmkApps fn args) T.
  Proof.
    intros Hnth Hns Hunf Hty.
    eapply qtyping_qmkApps_head_replace; [| exact Hty].
    intros σ' T' Hfix. exact (qred_fix_head_sr Hnth Hns Hunf Hfix).
  Qed.

  Lemma qred_fix_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ mfix idx narg fn args arg ind k u cargs T} :
    qunfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some arg ->
    Sort.is_propositional arg.(qaa_sdom) = false ->
    arg.(qaa_arg) = qConstruct ind k u cargs ->
    qtyping Σ Μ Γ MZero (qmkApps (qFix mfix idx) args) T ->
    qconv Σ Μ Γ (qmkApps (qFix mfix idx) args) (qmkApps fn args) T.
  Proof.
    intros Hunf Hnth Hsdom Hctor Hty.
    destruct (qtyping_qmkApps_nth_arg Hty Hnth) as [Hdom Harg].
    assert (Hisq : is_qconstructor narg (List.map qaa_arg args) = true).
    { unfold is_qconstructor. rewrite nth_error_map, Hnth. cbn. rewrite Hctor. reflexivity. }
    assert (Hrel : is_relevant typing Σ (forget_ctx Γ) (forget arg.(qaa_dom))).
    { exists arg.(qaa_sdom). split; [exact (forget_typing Hdom) |].
      constructor. destruct arg.(qaa_sdom); cbn in Hsdom |- *; [discriminate | discriminate | reflexivity]. }
    eapply qconv_Fix_red; [exact Hty | exact Hunf | exact Hisq | exact Hnth | exact Harg | exact Hrel].
  Qed.

  (** ** 4.3 Dependent Record Projection ([qred_proj]) *)

  Lemma qsmash_context_no_lets_rev (Γ1 Γ2 : qcontext) :
    qcontext_no_lets Γ2 = true ->
    qsmash_context Γ1 Γ2 = Γ1 ++ Γ2.
  Proof.
    revert Γ1.
    induction Γ2 as [| [na ρ ds [b|] ty] Γ2' IH]; intros Γ1 Hnl; cbn in *.
    - rewrite app_nil_r. reflexivity.
    - discriminate.
    - rewrite (IH _ Hnl), <- app_assoc. reflexivity.
  Qed.

  Lemma qwf_local_no_lets_skipn {Σ Μ Γ Δ} (n : nat) :
    qwf_local_no_lets Σ Μ Γ Δ ->
    qwf_local_no_lets Σ Μ Γ (skipn n Δ).
  Proof.
    intros H. revert n.
    induction H; intros [| n']; cbn; [constructor | constructor | apply qwfl_vass; assumption | apply IHqwf_local_no_lets].
  Qed.

  Lemma qwf_local_no_lets_nth_error {Σ Μ Γ Δ k d} :
    qwf_local_no_lets Σ Μ Γ Δ ->
    nth_error Δ k = Some d ->
    qtyping Σ Μ (skipn (S k) Δ ++ Γ) MZero d.(qd_type) (qSort d.(qd_sort)) ×
    qwf_local_no_lets Σ Μ Γ (skipn (S k) Δ).
  Proof.
    intros Hwf. revert k d.
    induction Hwf as [| na ρ s A Δ' Hwf' IH HA Hrel]; intros [| k'] d Hnth; cbn in Hnth; try discriminate.
    - injection Hnth as <-. cbn [skipn qd_type qd_sort]. split; [exact HA | exact Hwf'].
    - exact (IH k' d Hnth).
  Qed.

  Lemma qctx_inst_no_lets_nth {Σ Μ Γ σ args Δ k d arg} :
    qcontext_no_lets Δ = true ->
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ σ args (List.rev Δ) ->
    k < #|Δ| ->
    nth_error Δ (#|Δ| - S k) = Some d ->
    nth_error args k = Some arg ->
    qtyping Σ Μ Γ (eff_mode (mult_mul σ d.(qd_mult)) d.(qd_sort)) arg
      (qsubst0 (List.rev (firstn k args)) d.(qd_type)).
  Proof.
    intros Hnl Hci. revert args k d arg Hci.
    induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros args k d arg Hci Hk Hnth_d Hnth_a; cbn in Hk; [lia | discriminate |].
    cbn [qcontext_no_lets forallb] in Hnl.
    cbn [List.rev] in Hci.
    assert (Hnl_rev : qcontext_no_lets (List.rev Δ') = true).
    { unfold qcontext_no_lets. rewrite forallb_rev. exact Hnl. }
    destruct (qctx_inst_app_inv_no_lets Hnl_rev Hci) as [Hpre Hlast].
    rewrite List.length_rev in Hpre, Hlast.
    pose proof (qctx_inst_length Hci) as Hlen.
    rewrite qcontext_assumptions_app, qcontext_assumptions_rev, (qcontext_no_lets_assumptions _ Hnl) in Hlen.
    cbn in Hlen.
    cbn [length] in Hnth_d.
    destruct (Nat.eq_dec k #|Δ'|) as [-> | Hneq].
    - replace (S #|Δ'| - S #|Δ'|) with 0 in Hnth_d by lia.
      cbn [nth_error] in Hnth_d. injection Hnth_d as <-.
      assert (Hskip_len : #|skipn #|Δ'| args| = 1) by (rewrite length_skipn; lia).
      destruct (skipn #|Δ'| args) as [| a0 [| a1 rest]] eqn:Hskip; cbn in Hskip_len; try lia.
      assert (Ha_eq : a0 = arg).
      { pose proof (nth_error_skipn #|Δ'| args 0) as Hs.
        rewrite Nat.add_0_r, Hnth_a, Hskip in Hs. cbn in Hs. congruence. }
      subst a0.
      cbn [qsubst_telescope mapi mapi_rec qsubst_decl qd_name qd_mult qd_sort qd_body qd_type] in Hlast.
      inversion Hlast as [| ? ? ? ? ? ? ? Ha _ |]; subst.
      exact Ha.
    - assert (Hk' : k < #|Δ'|) by lia.
      replace (S #|Δ'| - S k) with (S (#|Δ'| - S k)) in Hnth_d by lia.
      cbn [nth_error] in Hnth_d.
      assert (Hnth_first : nth_error (firstn #|Δ'| args) k = Some arg).
      { rewrite <- (firstn_skipn #|Δ'| args) in Hnth_a.
        rewrite nth_error_app1 in Hnth_a by (rewrite List.firstn_length_le by lia; exact Hk').
        exact Hnth_a. }
      pose proof (IH Hnl _ k d arg Hpre Hk' Hnth_d Hnth_first) as Hres.
      rewrite firstn_firstn, Nat.min_l in Hres by lia.
      exact Hres.
  Qed.

  Lemma qctx_inst_to_qconv_subslet_refl {Σ Μ Γ args Δ} :
    qcontext_no_lets Δ = true ->
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ MZero args (List.rev Δ) ->
    qconv_subslet_no_lets Σ Μ Γ (List.rev args) (List.rev args) Δ.
  Proof.
    intros Hnl Hci. revert args Hci.
    induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros args Hci; cbn in Hnl.
    - cbn in Hci. inversion Hci; subst. constructor.
    - discriminate.
    - cbn [List.rev] in Hci.
      assert (Hnl_rev : qcontext_no_lets (List.rev Δ') = true).
      { unfold qcontext_no_lets. rewrite forallb_rev. exact Hnl. }
      destruct (qctx_inst_app_inv_no_lets Hnl_rev Hci) as [Hpre Hlast].
      rewrite List.length_rev in Hpre, Hlast.
      pose proof (qctx_inst_length Hci) as Hlen.
      rewrite qcontext_assumptions_app, qcontext_assumptions_rev, (qcontext_no_lets_assumptions _ Hnl) in Hlen.
      cbn in Hlen.
      assert (Hskip_len : #|skipn #|Δ'| args| = 1) by (rewrite length_skipn; lia).
      destruct (skipn #|Δ'| args) as [| a [| a2 rest]] eqn:Hskip; cbn in Hskip_len; try lia.
      cbn [qsubst_telescope mapi mapi_rec qsubst_decl qd_name qd_mult qd_sort qd_body qd_type] in Hlast.
      inversion Hlast as [| ? ? ? ? ? ? ? Ha _ |]; subst.
      rewrite mult_mul_zero_l, eff_mode_zero in Ha.
      assert (Hargs_eq : args = firstn #|Δ'| args ++ [a]).
      { rewrite <- Hskip. symmetry. apply firstn_skipn. }
      rewrite Hargs_eq, List.rev_app_distr. cbn [List.rev app].
      eapply qcs_vass; [exact (IH Hnl _ Hpre) | exact Ha | exact Ha | apply qconv_Refl; exact Ha].
  Qed.

  Lemma qred_proj_sr_and_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ p u pars fm s args arg mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl} :
    wf_qenv_proj_types Σ Μ ->
    qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
    qcontext_no_lets qmdecl.(qind_params) = true ->
    qcontext_no_lets qcdecl.(qcstr_args) = true ->
    Sort.is_propositional s = false ->
    qcstr_node_type p.(proj_ind) qmdecl qcdecl u args = qInd p.(proj_ind) u pars ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    (forall σ T,
       qtyping Σ Μ Γ σ (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u args)) T ->
       qtyping Σ Μ Γ σ arg T) ×
    (forall T,
       qtyping Σ Μ Γ MZero (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u args)) T ->
       qconv Σ Μ Γ (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u args)) arg T).
  Proof.
    intros Hwf_proj Hdp Hnl_p Hnl_a Hs Hnode Hnth_arg.
    assert (Hsr : forall σ T,
      qtyping Σ Μ Γ σ (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u args)) T ->
      qtyping Σ Μ Γ σ arg T).
    { intros σ T Hty.
      destruct (QTTMetatheory.qtype_Proj_inv Hty)
        as [md' [id' [cd' [pd' [qmd' [qid' [qcd' [qpd'
            [Hdp' [Hinst [Hfm [Hml [Hc [Hlen_pars [Hpars_inst [Hsty [Heqs Hsub]]]]]]]]]]]]]]]]].
      destruct (qdeclared_projection_inj (wf_declarations_NoDup wfΣ) Hdp Hdp')
        as [<- [<- [<- [<- [<- [<- [<- <-]]]]]]].
      pose proof (typing_wf_local (forget_typing Hc)) as HwfΓ.
      (* Sort non-propositionality of pdecl and idecl *)
      assert (Hpsort_np : Sort.is_propositional pdecl.(proj_sort) = false).
      { pose proof (eq_sort_is_propositional Heqs) as Heq_p.
        rewrite is_propositional_subst_instance, Hs in Heq_p. exact Heq_p. }
      pose proof (declared_projection_nonprop_ind_sort wfΣ (qdeclared_projection_pcuic Hdp) Hpsort_np)
        as Hisort_np.
      rewrite (eff_mode_type σ s Hs) in Hml, Hc.
      (* Invert constructor typing *)
      destruct (qtype_Construct_inv Hc)
        as [md2 [id2 [cd2 [qmd2 [qid2 [qcd2 [_ [Hdc2 [_ [Hargs_inst _]]]]]]]]]].
      destruct (qdeclared_constructor_inj (wf_declarations_NoDup wfΣ) Hdp.(qdp_ctor) Hdc2)
        as [<- [<- [<- [<- [<- <-]]]]].
      assert (Hisort_u_np : Sort.is_propositional (subst_instance_sort u idecl.(ind_sort)) = false).
      { rewrite is_propositional_subst_instance. exact Hisort_np. }
      rewrite (eff_mode_type σ _ Hisort_u_np) in Hargs_inst.
      (* Unpack wf_qenv_proj_types *)
      destruct (Hwf_proj p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl u Γ pars
                  Hdp HwfΓ Hinst Hlen_pars Hpars_inst)
        as [[_ _] [Hwf_tel_fn Hprev_projs]].
      pose proof (Hwf_tel_fn Hnl_p Hnl_a) as Hwf_tel.
      (* Lengths and parameter/field split *)
      pose proof (wf_ind_npars wfΣ Hdp.(qdp_ctor).(qdc_ind).(qdi_pcuic)) as Hnpars_eq.
      pose proof (forget_qcontext_assumptions qmdecl.(qind_params)) as Hpass_f.
      rewrite Hdp.(qdp_ctor).(qdc_ind).(qdi_params_forget) in Hpass_f.
      assert (Hlen_qpars : #|qmdecl.(qind_params)| = ind_npars mdecl).
      { rewrite Hnpars_eq, Hpass_f, (qcontext_no_lets_assumptions _ Hnl_p). reflexivity. }
      assert (Hlen_qargs : #|qcdecl.(qcstr_args)| = context_assumptions cdecl.(cstr_args)).
      { pose proof (forget_qcontext_assumptions qcdecl.(qcstr_args)) as Ha_f.
        rewrite Hdp.(qdp_ctor).(qdc_args_forget) in Ha_f.
        rewrite Ha_f, (qcontext_no_lets_assumptions _ Hnl_a). reflexivity. }
      pose proof (on_declared_projection (wfΣ := wfΣ) (qdeclared_projection_pcuic Hdp)) as [_ [_ [Hparg_lt [_ Hprojs_pcuic]]]].
      pose proof (Hprojs_pcuic.(on_projs_all _ _ _ _ _ _)) as Hprojs_len.
      assert (Hqprojs_len : p.(proj_arg) < #|qidecl.(qind_projs)|).
      { apply nth_error_Some. rewrite Hdp.(qdp_qpdecl). discriminate. }
      pose proof (qctx_inst_length Hargs_inst) as Hargs_len.
      rewrite qcontext_assumptions_rev in Hargs_len.
      assert (Hpar_len_q : #|pars| = qcontext_assumptions qmdecl.(qind_params)).
      { rewrite (qcontext_no_lets_assumptions _ Hnl_p). lia. }
      destruct (qcstr_node_type_parameters (indices := []) Hpar_len_q Hargs_len
                  ltac:(rewrite app_nil_r; exact Hnode)) as [Hfirst_pars _].
      assert (Hfirst_eq : firstn #|qmdecl.(qind_params)| args = pars).
      { rewrite <- (qcontext_no_lets_assumptions _ Hnl_p). exact Hfirst_pars. }
      set (field_args := skipn #|qmdecl.(qind_params)| args).
      assert (Hfield_len : #|field_args| = #|qcdecl.(qcstr_args)|).
      { unfold field_args. rewrite length_skipn, Hargs_len.
        unfold qcstr_telescope.
        rewrite qcontext_assumptions_app, !qcontext_assumptions_qsubst_instance_ctx,
                (qcontext_no_lets_assumptions _ Hnl_a), (qcontext_no_lets_assumptions _ Hnl_p). lia. }
      (* Extract qctx_inst for the full telescope [qcstr_args ++ ind_params] at MZero *)
      assert (Hargs_inst0 : qctx_inst (fun m Γ' x T0 => qtyping Σ Μ Γ' m x T0) Γ MZero args
                              (List.rev (qsubst_instance_ctx u (qcdecl.(qcstr_args) ++ qmdecl.(qind_params))))).
      { rewrite qsubst_instance_ctx_app.
        change (qsubst_instance_ctx u qcdecl.(qcstr_args) ++ qsubst_instance_ctx u qmdecl.(qind_params))
          with (qcstr_telescope p.(proj_ind) qmdecl qcdecl u).
        eapply qctx_inst_mode_mono; [apply mult_le_zero_l | exact Hargs_inst]. }
      pose proof (subst_instance_id_mdecl Σ u mdecl Hinst) as Hu_id.
      set (c_node := qConstruct p.(proj_ind) 0 u args).
      set (mults := List.map qproj_mult qidecl.(qind_projs)).
      set (sorts_u := List.map (fun pd => subst_instance_sort u pd.(proj_sort)) idecl.(ind_projs)).
      (* Main induction on k <= p.(proj_arg): build qconv_subslet_no_lets relating
         [qrecord_projections ... c_node k ++ rev pars] to [rev (firstn k field_args) ++ rev pars]
         over [qsubst_instance_ctx u (skipn (#|qcstr_args| - k) qcstr_args ++ ind_params)]. *)
      assert (Hrec : forall k, k <= p.(proj_arg) ->
        qconv_subslet_no_lets Σ Μ Γ
          (qrecord_projections p.(proj_ind) mdecl.(ind_npars) u pars mults sorts_u c_node k ++ List.rev pars)
          (List.rev (firstn k field_args) ++ List.rev pars)
          (qsubst_instance_ctx u (skipn (#|qcdecl.(qcstr_args)| - k) qcdecl.(qcstr_args) ++ qmdecl.(qind_params)))).
      { induction k as [| k' IHk]; intros Hkle.
        - rewrite Nat.sub_0_r, skipn_all. cbn [firstn List.rev qrecord_projections app].
          apply qctx_inst_to_qconv_subslet_refl;
            [rewrite qcontext_no_lets_qsubst_instance_ctx; exact Hnl_p | exact Hpars_inst].
        - pose proof (IHk ltac:(lia)) as Hcs_k'.
          destruct (Hprev_projs k' ltac:(lia)) as [pk [qpk Hdp_k']].
          assert (Hk'_lt : k' < #|qcdecl.(qcstr_args)|) by lia.
          set (idx_k := #|qcdecl.(qcstr_args)| - S k').
          destruct (nth_error qcdecl.(qcstr_args) idx_k) as [qdk|] eqn:Hnth_qdk;
            [| exfalso; apply nth_error_None in Hnth_qdk; lia].
          assert (Hskip_eq :
            skipn idx_k qcdecl.(qcstr_args) =
            qdk :: skipn (#|qcdecl.(qcstr_args)| - k') qcdecl.(qcstr_args)).
          { replace (#|qcdecl.(qcstr_args)| - k') with (S idx_k) by lia.
            apply skipn_nth_error_cons. exact Hnth_qdk. }
          rewrite Hskip_eq. cbn [app].
          destruct qdk as [na_k ρ_k s_k [bk|] ty_k] eqn:Hqdk_eq.
          { exfalso. pose proof (forallb_forall (fun d => match d.(qd_body) with None => true | Some _ => false end)
                                   qcdecl.(qcstr_args)) as [Hf _].
            pose proof (Hf Hnl_a _ (nth_error_In _ _ Hnth_qdk)) as Habs. cbn in Habs. discriminate. }
          cbn [qsubst_instance_ctx List.map qsubst_instance_decl].
          cbn [qrecord_projections app].
          (* Identify mults[k'] and sorts_u[k'] *)
          assert (Hmk' : nth_error mults k' = Some qpk.(qproj_mult)).
          { unfold mults. rewrite nth_error_map. pose proof Hdp_k'.(qdp_qpdecl) as Hq. cbn in Hq. rewrite Hq. reflexivity. }
          assert (Hsk' : nth_error sorts_u k' = Some (subst_instance_sort u pk.(proj_sort))).
          { unfold sorts_u. rewrite nth_error_map. pose proof Hdp_k'.(qdp_pdecl) as Hp. cbn in Hp. rewrite Hp. reflexivity. }
          rewrite Hmk', Hsk'.
          (* Identify firstn (S k') field_args = firstn k' field_args ++ [ak] *)
          destruct (nth_error field_args k') as [ak|] eqn:Hnth_ak;
            [| exfalso; apply nth_error_None in Hnth_ak; lia].
          rewrite (firstn_S_nth_error _ _ _ Hnth_ak), List.rev_app_distr. cbn [List.rev app].
          (* qon_proj for k' gives qproj_type equation matching qdk *)
          pose proof Hdp_k'.(qdp_on_proj) as Hon_qk'.
          unfold qon_projection in Hon_qk'. cbn [proj_ind proj_arg] in Hon_qk'.
          rewrite (qsmash_context_no_lets_rev [] (qcdecl.(qcstr_args) ++ qmdecl.(qind_params)) ltac:(rewrite qcontext_no_lets_app, Hnl_a, Hnl_p; reflexivity)) in Hon_qk'.
          cbn [app] in Hon_qk'.
          rewrite (qcontext_no_lets_assumptions _ Hnl_a) in Hon_qk'.
          rewrite nth_error_app1 in Hon_qk' by lia.
          fold idx_k in Hon_qk'. rewrite Hnth_qdk in Hon_qk'.
          (* Instantiate projection type at k' *)
          pose proof (qinstantiate_projection_type (c := c_node) Hon_qk' Hu_id Hpar_len_q
                        ltac:(lia) ltac:(lia)) as Hinst_pk'.
          fold mults sorts_u in Hinst_pk'.
          cbn [qd_type] in Hinst_pk'.
          (* Projection typing for proj_k' at MZero *)
          destruct (Hwf_proj (mkProjection p.(proj_ind) p.(proj_npars) k')
                      mdecl idecl cdecl pk qmdecl qidecl qcdecl qpk u Γ pars
                      Hdp_k' HwfΓ Hinst Hlen_pars Hpars_inst) as [[Hpk_sort _] _].
          assert (Hc0 : qtyping Σ Μ Γ MZero c_node (qInd p.(proj_ind) u pars)).
          { eapply qtyping_mode_mono; [apply mult_le_zero_l | exact Hc]. }
          assert (Hpk_sty : qtyping Σ Μ Γ MZero
                              (qsubst0 (c_node :: List.rev pars) (qsubst_instance u qpk.(qproj_type)))
                              (qSort (subst_instance_sort u pk.(proj_sort)))).
          { change (qSort (subst_instance_sort u pk.(proj_sort)))
              with (qsubst1 c_node 0 (qSort (subst_instance_sort u pk.(proj_sort)))).
            pose proof (qsubst1_typing_zero Hc0 Hpk_sort) as Hsub1.
            change (c_node :: List.rev pars) with ([c_node] ++ List.rev pars).
            unfold qsubst0. rewrite (qsubst_app_simpl _ [c_node] (List.rev pars) 0).
            cbn [length Nat.add]. exact Hsub1. }
          assert (Hproj_k'_ty : qtyping Σ Μ Γ MZero
                                  (qProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k') u pars
                                     qpk.(qproj_mult) (subst_instance_sort u pk.(proj_sort)) c_node)
                                  (qsubst0 (c_node :: List.rev pars) (qsubst_instance u qpk.(qproj_type)))).
          { rewrite Hdp.(qdp_npars).
            eapply qtype_Proj;
              [exact Hdp_k' | exact Hinst | reflexivity
              | rewrite eff_mode_zero; apply mult_le_zero_l
              | rewrite eff_mode_zero; exact Hc0
              | exact Hlen_pars | exact Hpars_inst | exact Hpk_sty | apply eq_sort_refl]. }
          (* Field ak typing from Hargs_inst0 *)
          assert (Hnth_ak_full : nth_error args (p.(proj_npars) + k') = Some ak).
          { unfold field_args in Hnth_ak. rewrite nth_error_skipn in Hnth_ak.
            rewrite Hlen_qpars, Hdp.(qdp_npars) in Hnth_ak. exact Hnth_ak. }
          assert (Hnth_tel_k' :
            nth_error (qsubst_instance_ctx u (qcdecl.(qcstr_args) ++ qmdecl.(qind_params)))
              (#|qsubst_instance_ctx u (qcdecl.(qcstr_args) ++ qmdecl.(qind_params))| - S (p.(proj_npars) + k')) =
            Some (qvass na_k ρ_k (subst_instance_sort u s_k) (qsubst_instance u ty_k))).
          { rewrite qsubst_instance_ctx_length, length_app, Hlen_qpars, Hdp.(qdp_npars).
            replace (#|qcdecl.(qcstr_args)| + p.(proj_npars) - S (p.(proj_npars) + k'))
              with idx_k by lia.
            unfold qsubst_instance_ctx. rewrite nth_error_map, nth_error_app1 by lia.
            rewrite Hnth_qdk. reflexivity. }
          pose proof (qctx_inst_no_lets_nth
                        (Δ := qsubst_instance_ctx u (qcdecl.(qcstr_args) ++ qmdecl.(qind_params)))
                        (k := p.(proj_npars) + k')
                        ltac:(rewrite qcontext_no_lets_qsubst_instance_ctx, qcontext_no_lets_app, Hnl_a, Hnl_p; reflexivity)
                        Hargs_inst0
                        ltac:(rewrite qsubst_instance_ctx_length, length_app, Hlen_qpars, Hdp.(qdp_npars); lia)
                        Hnth_tel_k' Hnth_ak_full) as Hak_ty.
          cbn [qd_mult qd_sort qd_type] in Hak_ty.
          rewrite mult_mul_zero_l, eff_mode_zero in Hak_ty.
          assert (Hfirst_k'_eq : firstn (p.(proj_npars) + k') args = pars ++ firstn k' field_args).
          { rewrite <- (firstn_skipn #|qmdecl.(qind_params)| args) at 1.
            rewrite Hfirst_eq. fold field_args.
            rewrite <- Hdp.(qdp_npars), <- Hlen_pars, firstn_app_2. reflexivity. }
          rewrite Hfirst_k'_eq, List.rev_app_distr in Hak_ty.
          (* Convert between field type at [qrecord_projections] and field type at [firstn k' field_args] *)
          assert (Htel_ty_k' :
            qtyping Σ Μ
              (qsubst_instance_ctx u (skipn (#|qcdecl.(qcstr_args)| - k') qcdecl.(qcstr_args) ++ qmdecl.(qind_params)) ++ Γ)
              MZero (qsubst_instance u ty_k) (qSort (subst_instance_sort u s_k)) ×
            qwf_local_no_lets Σ Μ Γ
              (qsubst_instance_ctx u (skipn (#|qcdecl.(qcstr_args)| - k') qcdecl.(qcstr_args) ++ qmdecl.(qind_params)))).
          { pose proof (qwf_local_no_lets_nth_error Hwf_tel
                          (k := idx_k)
                          (d := qvass na_k ρ_k (subst_instance_sort u s_k) (qsubst_instance u ty_k))
                          ltac:(unfold qsubst_instance_ctx; rewrite nth_error_map, nth_error_app1 by lia; rewrite Hnth_qdk; reflexivity))
              as [Hty_k' Hwf_k'].
            cbn [qd_type qd_sort] in Hty_k'.
            unfold qsubst_instance_ctx in Hty_k', Hwf_k' |- *.
            rewrite skipn_map, skipn_app in Hty_k', Hwf_k'.
            replace (S idx_k - #|qcdecl.(qcstr_args)|) with 0 in Hty_k', Hwf_k' by lia.
            replace (S idx_k) with (#|qcdecl.(qcstr_args)| - k') in Hty_k', Hwf_k' by lia.
            cbn [skipn] in Hty_k', Hwf_k'.
            split; [exact Hty_k' | exact Hwf_k']. }
          destruct Htel_ty_k' as [Hty_k' Hwf_k'].
          pose proof (qconv_subst0_sort HwfΓ Hwf_k' Hcs_k' Hty_k') as Hty_conv_k'.
          (* Convert Hak_ty from [firstn k' field_args] to [qrecord_projections] *)
          assert (Hty_proj_sort :
            qtyping Σ Μ Γ MZero
              (qsubst0 (qrecord_projections p.(proj_ind) mdecl.(ind_npars) u pars mults sorts_u c_node k' ++ List.rev pars)
                 (qsubst_instance u ty_k))
              (qSort (subst_instance_sort u s_k))).
          { exact (qsubst_typing (Γ' := []) (fst (qconv_subst_sort_gen HwfΓ Hwf_k' Hcs_k')) Hty_k'). }
          assert (Hak_ty_proj :
            qtyping Σ Μ Γ MZero ak
              (qsubst0 (qrecord_projections p.(proj_ind) mdecl.(ind_npars) u pars mults sorts_u c_node k' ++ List.rev pars)
                 (qsubst_instance u ty_k))).
          { eapply qtype_Conv; [exact Hak_ty | exact Hty_proj_sort | apply qconv_Sym; exact Hty_conv_k']. }
          rewrite Hinst_pk' in Hproj_k'_ty.
          eapply qcs_vass; [exact Hcs_k' | exact Hproj_k'_ty | exact Hak_ty_proj |].
          (* qconv_Proj_red relates proj_k' and ak! *)
          rewrite Hdp.(qdp_npars) in Hproj_k'_ty, Hak_ty_proj |- *.
          eapply (qconv_Proj_red _ Σ Μ Γ (mkProjection p.(proj_ind) p.(proj_npars) k'));
            [exact Hproj_k'_ty | exact Hak_ty_proj | exact Hnth_ak_full | exact Hdp_k' | | exact Hnode].
          eapply qctx_inst_mode_mono; [apply mult_le_zero_l | exact Hargs_inst]. }
      (* Now apply Hrec at k = p.(proj_arg)! *)
      pose proof (Hrec p.(proj_arg) (Nat.le_refl _)) as Hcs_p.
      set (idx_p := #|qcdecl.(qcstr_args)| - S p.(proj_arg)).
      destruct (nth_error qcdecl.(qcstr_args) idx_p) as [qdp|] eqn:Hnth_qdp;
        [| exfalso; apply nth_error_None in Hnth_qdp; lia].
      destruct qdp as [na_p ρ_p s_p [bp|] ty_p] eqn:Hqdp_eq.
      { exfalso. pose proof (forallb_forall (fun d => match d.(qd_body) with None => true | Some _ => false end)
                               qcdecl.(qcstr_args)) as [Hf _].
        pose proof (Hf Hnl_a _ (nth_error_In _ _ Hnth_qdp)) as Habs. cbn in Habs. discriminate. }
      (* qon_proj at p.(proj_arg) gives qproj_mult = ρ_p and qproj_type equation *)
      pose proof Hdp.(qdp_on_proj) as Hon_qp.
      unfold qon_projection in Hon_qp.
      rewrite (qsmash_context_no_lets_rev [] (qcdecl.(qcstr_args) ++ qmdecl.(qind_params)) ltac:(rewrite qcontext_no_lets_app, Hnl_a, Hnl_p; reflexivity)) in Hon_qp.
      cbn [app] in Hon_qp.
      rewrite (qcontext_no_lets_assumptions _ Hnl_a) in Hon_qp.
      rewrite nth_error_app1 in Hon_qp by lia.
      fold idx_p in Hon_qp. rewrite Hnth_qdp in Hon_qp.
      pose proof Hon_qp.(qon_proj_mult) as Hmult_p. cbn [qd_mult] in Hmult_p.
      pose proof (qinstantiate_projection_type (c := c_node) Hon_qp Hu_id Hpar_len_q
                    ltac:(lia) ltac:(lia)) as Hinst_qp.
      fold mults sorts_u in Hinst_qp. cbn [qd_type] in Hinst_qp.
      (* Show s_p = pdecl.(proj_sort) from PCUIC on_projection + forget_ctx *)
      assert (Hsp_eq : s_p = pdecl.(proj_sort)).
      { pose proof (on_declared_projection (wfΣ := wfΣ) (qdeclared_projection_pcuic Hdp)) as [_ [Hon_pc _]].
        unfold on_projection in Hon_pc.
        pose proof (forget_qsmash_context [] (qcdecl.(qcstr_args) ++ qmdecl.(qind_params))) as Hfsm.
        rewrite forget_ctx_app, Hdp.(qdp_ctor).(qdc_args_forget), Hdp.(qdp_ctor).(qdc_ind).(qdi_params_forget) in Hfsm.
        cbn [forget_ctx List.map] in Hfsm.
        rewrite <- Hfsm in Hon_pc.
        rewrite (qsmash_context_no_lets_rev [] (qcdecl.(qcstr_args) ++ qmdecl.(qind_params)) ltac:(rewrite qcontext_no_lets_app, Hnl_a, Hnl_p; reflexivity)) in Hon_pc.
        cbn [app] in Hon_pc.
        unfold forget_ctx in Hon_pc.
        rewrite nth_error_map, <- Hlen_qargs, nth_error_app1 in Hon_pc by lia.
        fold idx_p in Hon_pc. rewrite Hnth_qdp in Hon_pc. cbn [option_map] in Hon_pc.
        destruct Hon_pc as [_ _ Hps_eq _]. cbn [forget_decl decl_sort] in Hps_eq.
        symmetry. exact Hps_eq. }
      (* Extract arg typing at mode σ from Hargs_inst! *)
      assert (Hargs_inst_tel : qctx_inst (fun m Γ' x T0 => qtyping Σ Μ Γ' m x T0) Γ σ args
                                 (List.rev (qsubst_instance_ctx u (qcdecl.(qcstr_args) ++ qmdecl.(qind_params))))).
      { rewrite qsubst_instance_ctx_app. exact Hargs_inst. }
      assert (Hnth_tel_p :
        nth_error (qsubst_instance_ctx u (qcdecl.(qcstr_args) ++ qmdecl.(qind_params)))
          (#|qsubst_instance_ctx u (qcdecl.(qcstr_args) ++ qmdecl.(qind_params))| - S (p.(proj_npars) + p.(proj_arg))) =
        Some (qvass na_p ρ_p (subst_instance_sort u s_p) (qsubst_instance u ty_p))).
      { rewrite qsubst_instance_ctx_length, length_app, Hlen_qpars, Hdp.(qdp_npars).
        replace (#|qcdecl.(qcstr_args)| + p.(proj_npars) - S (p.(proj_npars) + p.(proj_arg)))
          with idx_p by lia.
        unfold qsubst_instance_ctx. rewrite nth_error_map, nth_error_app1 by lia.
        rewrite Hnth_qdp. reflexivity. }
      pose proof (qctx_inst_no_lets_nth
                    (Δ := qsubst_instance_ctx u (qcdecl.(qcstr_args) ++ qmdecl.(qind_params)))
                    (k := p.(proj_npars) + p.(proj_arg))
                    ltac:(rewrite qcontext_no_lets_qsubst_instance_ctx, qcontext_no_lets_app, Hnl_a, Hnl_p; reflexivity)
                    Hargs_inst_tel
                    ltac:(rewrite qsubst_instance_ctx_length, length_app, Hlen_qpars, Hdp.(qdp_npars); lia)
                    Hnth_tel_p Hnth_arg) as Harg_ty.
      cbn [qvass qd_mult qd_sort qd_type] in Harg_ty.
      assert (Hmode_arg : eff_mode (mult_mul σ ρ_p) (subst_instance_sort u s_p) = σ).
      { rewrite Hsp_eq.
        rewrite (eff_mode_type _ _ ltac:(rewrite is_propositional_subst_instance; exact Hpsort_np)).
        rewrite Hfm, Hmult_p in Hml.
        destruct σ, ρ_p; cbn in Hml |- *; try reflexivity; discriminate. }
      rewrite Hmode_arg in Harg_ty.
      assert (Hfirst_p_eq : firstn (p.(proj_npars) + p.(proj_arg)) args = pars ++ firstn p.(proj_arg) field_args).
      { rewrite <- (firstn_skipn #|qmdecl.(qind_params)| args) at 1.
        rewrite Hfirst_eq. fold field_args.
        rewrite <- Hdp.(qdp_npars), <- Hlen_pars, firstn_app_2. reflexivity. }
      rewrite Hfirst_p_eq, List.rev_app_distr in Harg_ty.
      (* Convert Harg_ty from [firstn p.(proj_arg) field_args] to [c_node :: rev pars] *)
      assert (Htel_ty_p :
        qtyping Σ Μ
          (qsubst_instance_ctx u (skipn (#|qcdecl.(qcstr_args)| - p.(proj_arg)) qcdecl.(qcstr_args) ++ qmdecl.(qind_params)) ++ Γ)
          MZero (qsubst_instance u ty_p) (qSort (subst_instance_sort u s_p)) ×
        qwf_local_no_lets Σ Μ Γ
          (qsubst_instance_ctx u (skipn (#|qcdecl.(qcstr_args)| - p.(proj_arg)) qcdecl.(qcstr_args) ++ qmdecl.(qind_params)))).
      { pose proof (qwf_local_no_lets_nth_error Hwf_tel
                      (k := idx_p)
                      (d := qvass na_p ρ_p (subst_instance_sort u s_p) (qsubst_instance u ty_p))
                      ltac:(unfold qsubst_instance_ctx; rewrite nth_error_map, nth_error_app1 by lia; rewrite Hnth_qdp; reflexivity))
          as [Hty_p Hwf_p].
        cbn [qd_type qd_sort] in Hty_p.
        unfold qsubst_instance_ctx in Hty_p, Hwf_p |- *.
        rewrite skipn_map, skipn_app in Hty_p, Hwf_p.
        replace (S idx_p - #|qcdecl.(qcstr_args)|) with 0 in Hty_p, Hwf_p by lia.
        replace (S idx_p) with (#|qcdecl.(qcstr_args)| - p.(proj_arg)) in Hty_p, Hwf_p by lia.
        cbn [skipn] in Hty_p, Hwf_p.
        split; [exact Hty_p | exact Hwf_p]. }
      destruct Htel_ty_p as [Hty_p Hwf_p].
      pose proof (qconv_subst0_sort HwfΓ Hwf_p Hcs_p Hty_p) as Hty_conv_p.
      rewrite <- Hinst_qp in Hty_conv_p.
      rewrite Hsp_eq in Hty_conv_p.
      pose proof (typing_wf_sort wfΣ (forget_typing Hsty)) as Hws.
      assert (Hty_conv_s :
        qconv Σ Μ Γ
          (qsubst0 (List.rev (firstn p.(proj_arg) field_args) ++ List.rev pars) (qsubst_instance u ty_p))
          (qsubst0 (c_node :: List.rev pars) (qsubst_instance u qpdecl.(qproj_type)))
          (qSort s)).
      { eapply qconv_Conv.
        - apply qconv_Sym. exact Hty_conv_p.
        - apply qtype_Sort; [exact HwfΓ | exact Hws].
        - apply qconv_Sort;
            [exact HwfΓ
            | rewrite <- Hsp_eq; exact (typing_wf_sort wfΣ (forget_typing (qsubst_typing (Γ' := []) (fst (qconv_subst_sort_gen HwfΓ Hwf_p Hcs_p)) Hty_p)))
            | exact Hws
            | exact Heqs]. }
      eapply qsubty_chain_typing; [exact Hsub |].
      eapply qtype_Conv; [exact Harg_ty | exact Hsty | exact Hty_conv_s]. }
    split; [exact Hsr |].
    intros T Hty.
    pose proof (Hsr MZero T Hty) as Harg_ty.
    destruct (QTTMetatheory.qtype_Proj_inv Hty)
      as [md' [id' [cd' [pd' [qmd' [qid' [qcd' [qpd' [Hdp' [_ [_ [_ [Hc _]]]]]]]]]]]]].
    destruct (qdeclared_projection_inj (wf_declarations_NoDup wfΣ) Hdp Hdp')
      as [<- [<- [<- [<- [<- [<- [<- <-]]]]]]].
    rewrite eff_mode_zero in Hc.
    destruct (qtype_Construct_inv Hc)
      as [md2 [id2 [cd2 [qmd2 [qid2 [qcd2 [_ [Hdc2 [_ [Hargs_inst _]]]]]]]]]].
    destruct (qdeclared_constructor_inj (wf_declarations_NoDup wfΣ) Hdp.(qdp_ctor) Hdc2)
      as [<- [<- [<- [<- [<- <-]]]]].
    rewrite eff_mode_zero in Hargs_inst.
    eapply qconv_Proj_red; [exact Hty | exact Harg_ty | exact Hnth_arg | exact Hdp | exact Hargs_inst | exact Hnode].
  Qed.

  (** ** 4.4 Pattern Matching ([qred_iota_type], [qred_iota_transp]) *)

  Lemma qctx_inst_to_qsubslet_app {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ σ args Δ} :
    wf_qenv Σ Μ ->
    SortPropUnique Σ ->
    wf_local Σ (forget_ctx (Δ ++ Γ)) ->
    qcontext_no_lets Δ = true ->
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ σ args (List.rev Δ) ->
    qsubslet Σ Μ Γ σ (List.rev args) Δ.
  Proof.
    intros HwfM Hspu Hwf Hnl Hci.
    revert args Hci.
    induction Δ as [| [na ρ ds [b|] ty] Δ' IH]; intros args Hci.
    - cbn in Hci. inversion Hci; subst. constructor.
    - cbn in Hnl. discriminate.
    - cbn [qcontext_no_lets forallb] in Hnl.
      cbn [List.rev] in Hci.
      assert (Hwf' : wf_local Σ (forget_ctx (Δ' ++ Γ))).
      { inversion Hwf; assumption. }
      assert (Hnl_rev : qcontext_no_lets (List.rev Δ') = true).
      { unfold qcontext_no_lets. rewrite forallb_rev. exact Hnl. }
      destruct (qctx_inst_app_inv_no_lets Hnl_rev Hci) as [Hpre Hlast].
      rewrite List.length_rev in Hpre, Hlast.
      pose proof (qctx_inst_length Hci) as Hlen.
      rewrite qcontext_assumptions_app, qcontext_assumptions_rev,
              (qcontext_no_lets_assumptions _ Hnl) in Hlen. cbn in Hlen.
      assert (Hskip_len : #|skipn #|Δ'| args| = 1) by (rewrite length_skipn; lia).
      destruct (skipn #|Δ'| args) as [| a [| a2 rest]] eqn:Hskip; cbn in Hskip_len; try lia.
      cbn [qsubst_telescope mapi mapi_rec qsubst_decl qd_name qd_mult qd_sort qd_body qd_type] in Hlast.
      inversion Hlast as [| ? ? ? ? ? ? ? Ha _ |]; subst.
      assert (Hargs_eq : args = firstn #|Δ'| args ++ [a]).
      { rewrite <- Hskip. symmetry. apply firstn_skipn. }
      rewrite Hargs_eq, List.rev_app_distr. cbn [List.rev app].
      pose proof (IH Hwf' Hnl _ Hpre) as Hsub_pre.
      apply qsubslet_ass; [exact Hsub_pre |].
      destruct (Sort.is_propositional ds) eqn:Hds.
      + unfold qsubst_mode, eff_mode in Ha |- *. rewrite Hds in Ha |- *.
        assert (Hty_f : typing Σ (forget_ctx Γ ,,, forget_ctx Δ') (forget ty) (tSort ds)).
        { inversion Hwf; subst.
          match goal with H : lift_typing0 _ _ |- _ => destruct H as [_ [s0 [Hts [[Heq _]]]]] end.
          cbn in Hts, Heq. subst s0.
          rewrite forget_ctx_app in Hts. exact Hts. }
        pose proof (qsubslet_forget Hsub_pre) as Hsub_f.
        pose proof (PCUICSubstitution.substitution (wfΣ := wfΣ) (Δ := []) Hsub_f Hty_f) as Hty_sub.
        cbn [app_context subst_context length] in Hty_sub.
        change (subst (List.map forget (List.rev (firstn #|Δ'| args))) 0 (forget ty))
          with (subst0 (List.map forget (List.rev (firstn #|Δ'| args))) (forget ty)) in Hty_sub.
        rewrite <- forget_qsubst0 in Hty_sub.
        exact (qtyping_prop_mode_lift HwfM Hspu Ha Hty_sub Hds).
      + unfold qsubst_mode, eff_mode in Ha |- *. rewrite Hds in Ha |- *. exact Ha.
  Qed.

  Lemma qred_iota_type_sr_and_conv_gen {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ ci p k args brs br mdecl idecl cdecl qmdecl qidecl qcdecl} :
    qdeclared_constructor Σ Μ (ci.(ci_ind), k) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    nth_error brs k = Some br ->
    qcontext_no_lets qmdecl.(qind_params) = true ->
    qcontext_no_lets br.(qb_ctx) = true ->
    Sort.is_propositional p.(qpsort) = false ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    qcstr_node_type ci.(ci_ind) qmdecl qcdecl p.(qpuinst) args =
      qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ p.(qpindices)) ->
    ((wf_qenv Σ Μ × SortPropUnique Σ) + Forall (fun b => b = false) (ctor_field_is_prop cdecl)) ->
    (forall σ T,
       qtyping Σ Μ Γ σ (qCase ci p (qConstruct ci.(ci_ind) k p.(qpuinst) args) brs) T ->
       qtyping Σ Μ Γ σ (qiota_red ci.(ci_npar) p args br) T) ×
    (forall T,
       qtyping Σ Μ Γ MZero (qCase ci p (qConstruct ci.(ci_ind) k p.(qpuinst) args) brs) T ->
       qconv Σ Μ Γ (qCase ci p (qConstruct ci.(ci_ind) k p.(qpuinst) args) brs)
         (qiota_red ci.(ci_npar) p args br) T).
  Proof.
    intros Hdc Hbr Hnl_p Hnl_b Hps Hisort Hnode Hmode_opt.
    assert (Hsr : forall σ T,
      qtyping Σ Μ Γ σ (qCase ci p (qConstruct ci.(ci_ind) k p.(qpuinst) args) brs) T ->
      qtyping Σ Μ Γ σ (qiota_red ci.(ci_npar) p args br) T).
    { intros σ T Hty.
      destruct (qtype_Case_inv Hty)
        as [indices [ps [md' [id' [qmd' [qid' [Hdi' [Hpret [Hc [Hside [Hbrs [Hcty Hsub]]]]]]]]]]]].
      destruct (qdeclared_inductive_inj (wf_declarations_NoDup wfΣ) Hdc.(qdc_ind) Hdi')
        as [<- [<- [<- <-]]].
      destruct Hside as [Hnpars [Hwfp [Hcons [Hwfpctx [Hconvp [Halim [Hrel [Hindinst [Hncof [Hnoeta [Hindeq Hsorteq]]]]]]]]]]].
      subst ps indices.
      rewrite (eff_mode_type σ _ Hps) in Hc, Hbrs.
      assert (His_u : Sort.is_propositional (subst_instance_sort p.(qpuinst) idecl.(ind_sort)) = false).
      { rewrite is_propositional_subst_instance. exact Hisort. }
      rewrite (eff_mode_type σ _ His_u) in Hc.
      destruct (qtype_Construct_inv Hc)
        as [md2 [id2 [cd2 [qmd2 [qid2 [qcd2 [_ [Hdc2 [_ [Hargs_inst _]]]]]]]]]].
      destruct (qdeclared_constructor_inj (wf_declarations_NoDup wfΣ) Hdc Hdc2)
        as [<- [<- [<- [<- [<- <-]]]]].
      rewrite (eff_mode_type σ _ His_u) in Hargs_inst.
      (* Extract k-th branch typing *)
      destruct Hbrs as [_ Hbrs_all].
      pose proof (All2i_nth_error_both Hbrs_all Hdc.(qdc_qcdecl) Hbr)
        as [Heq_bctx [Hwf_b [Hbody _]]].
      rewrite Nat.add_0_l in Hwf_b, Hbody.
      (* Check lengths *)
      pose proof (wf_ind_npars wfΣ Hdc.(qdc_ind).(qdi_pcuic)) as Hnpars_eq.
      pose proof (forget_qcontext_assumptions qmdecl.(qind_params)) as Hpass_f.
      rewrite Hdc.(qdc_ind).(qdi_params_forget) in Hpass_f.
      assert (Hpar_len : #|p.(qpparams)| = qcontext_assumptions qmdecl.(qind_params)).
      { destruct Hwfp as [Hwfp_len _]. unfold forget_predicate, forget_predicate_gen in Hwfp_len; cbn in Hwfp_len.
        rewrite length_map in Hwfp_len. lia. }
      assert (Hnl_cargs : qcontext_no_lets qcdecl.(qcstr_args) = true).
      { pose proof (qeq_context_upto_names_no_lets Heq_bctx) as Hn1.
        rewrite Hnl_b in Hn1. unfold qcstr_branch_context in Hn1.
        rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p) in Hn1. symmetry. exact Hn1. }
      pose proof (qctx_inst_length Hargs_inst) as Harg_len.
      rewrite qcontext_assumptions_rev in Harg_len.
      pose proof (qcase_branch_qctx_inst_no_lets Hnl_p Hpar_len Heq_bctx Hargs_inst Hnode) as Hbr_inst.
      set (qbrctx := qcase_branch_context ci.(ci_ind) qmdecl p (qforget_types br.(qb_ctx)) qcdecl) in *.
      assert (Hnl_qbr : qcontext_no_lets qbrctx = true).
      { unfold qbrctx, qcase_branch_context, qcase_branch_context_gen, qpre_case_branch_context_gen,
               qcstr_branch_context, qinst_case_context.
        rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p).
        assert (Hmap2_nl : forall nas Δ, #|nas| = #|Δ| -> qcontext_no_lets Δ = true ->
          qcontext_no_lets (map2 qset_binder_name nas Δ) = true).
        { intros nas. induction nas as [| na nas' IHn]; intros [| [n0 r0 s0 [b0|] t0] Δ'] Hl Hn; cbn in *; try lia; try reflexivity; try discriminate.
          apply IHn; [lia | exact Hn]. }
        apply Hmap2_nl.
        - unfold qforget_types. rewrite length_map, qsubst_ctx_length, qsubst_instance_ctx_length.
          pose proof (qeq_context_upto_names_length Heq_bctx) as Hl.
          unfold qcstr_branch_context in Hl. rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p) in Hl. exact Hl.
        - rewrite qcontext_no_lets_qsubst_ctx, qcontext_no_lets_qsubst_instance_ctx. exact Hnl_cargs. }
      assert (Hsubs_br : qsubslet Σ Μ Γ σ (List.rev (skipn (qcontext_assumptions qmdecl.(qind_params)) args)) qbrctx).
      { destruct Hmode_opt as [[HwfM Hspu] | Hall_np].
        - exact (qctx_inst_to_qsubslet_app HwfM Hspu Hwf_b Hnl_qbr Hbr_inst).
        - apply (qctx_inst_to_qsubslet_no_lets Hnl_qbr); [| exact Hbr_inst].
          intros d Hd.
          assert (Hds_np : Sort.is_propositional d.(qd_sort) = false).
          { (* Every decl in qbrctx has sort matching a decl in cdecl.(cstr_args) *)
            assert (Hmap_s :
              List.map (fun d0 => Sort.is_propositional d0.(qd_sort)) qbrctx =
              List.rev (ctor_field_is_prop cdecl)).
            { (* Wait: check exact order of ctor_field_is_prop! *)
              unfold qbrctx, qcase_branch_context, qcase_branch_context_gen, qpre_case_branch_context_gen,
                     qcstr_branch_context, qinst_case_context.
              rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p).
              assert (Hmap2_s : forall nas Δ, #|nas| = #|Δ| ->
                List.map (fun d0 => Sort.is_propositional d0.(qd_sort)) (map2 qset_binder_name nas Δ) =
                List.map (fun d0 => Sort.is_propositional d0.(qd_sort)) Δ).
              { intros nas. induction nas as [| na nas' IHn]; intros [| d0 Δ'] Hl; cbn in *; try lia; try reflexivity.
                f_equal. apply IHn; lia. }
              rewrite Hmap2_s.
              - assert (Hsub_s : forall s0 k0 Δ,
                  List.map (fun d0 => Sort.is_propositional d0.(qd_sort)) (qsubst_ctx s0 k0 Δ) =
                  List.map (fun d0 => Sort.is_propositional d0.(qd_sort)) Δ).
                { intros s0 k0 Δ. induction Δ as [| d0 Δ' IHd]; cbn; [reflexivity | f_equal; apply IHd]. }
                rewrite Hsub_s.
                unfold qsubst_instance_ctx. rewrite map_map.
                assert (Hinst_s : List.map (fun x => Sort.is_propositional (qsubst_instance_decl p.(qpuinst) x).(qd_sort)) qcdecl.(qcstr_args) =
                                  List.map (fun x => Sort.is_propositional x.(qd_sort)) qcdecl.(qcstr_args)).
                { apply map_ext. intro x. cbn. apply is_propositional_subst_instance. }
                rewrite Hinst_s.
                unfold ctor_field_is_prop.
                rewrite <- Hdc.(qdc_args_forget).
                clear -Hnl_cargs.
                induction qcdecl.(qcstr_args) as [| [n0 r0 s0 [b0|] t0] l IHl]; cbn in *; [reflexivity | discriminate |].
                unfold forget_ctx in IHl |- *. cbn [List.map List.rev].
                rewrite filter_app, map_app, List.rev_app_distr. cbn. f_equal. exact (IHl Hnl_cargs).
              - unfold qforget_types. rewrite length_map, qsubst_ctx_length, qsubst_instance_ctx_length.
                pose proof (qeq_context_upto_names_length Heq_bctx) as Hl.
                unfold qcstr_branch_context in Hl. rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p) in Hl. exact Hl. }
            assert (Hin : In (Sort.is_propositional d.(qd_sort)) (List.rev (ctor_field_is_prop cdecl))).
            { rewrite <- Hmap_s. exact (in_map (fun d0 => Sort.is_propositional d0.(qd_sort)) _ _ Hd). }
            apply in_rev in Hin. rewrite Forall_forall in Hall_np. exact (Hall_np _ Hin). }
          unfold qsubst_mode, eff_mode. rewrite Hds_np. apply mult_le_refl. }
      pose proof (qsubst_typing (Γ' := []) Hsubs_br Hbody) as Hty_red.
      cbn [qsubst_ctx app length] in Hty_red.
      change (qsubst (List.rev (skipn (qcontext_assumptions qmdecl.(qind_params)) args)) 0)
        with (qsubst0 (List.rev (skipn (qcontext_assumptions qmdecl.(qind_params)) args))) in Hty_red.
      rewrite (qcase_branch_type_subst_no_lets Hnl_p Hnl_cargs Hpar_len Harg_len Hnode) in Hty_red.
      rewrite (qiota_red_no_lets ci.(ci_npar) p args br Hnl_b).
      replace ci.(ci_npar) with (qcontext_assumptions qmdecl.(qind_params)) by lia.
      eapply qsubty_chain_typing; [exact Hsub | exact Hty_red]. }
    split; [exact Hsr |].
    intros T Hty.
    destruct (qtype_Case_inv Hty)
      as [indices [ps [md' [id' [qmd' [qid' [Hdi' [Hpret [Hc [Hside [Hbrs [Hcty Hsub]]]]]]]]]]]].
    destruct (qdeclared_inductive_inj (wf_declarations_NoDup wfΣ) Hdc.(qdc_ind) Hdi')
      as [<- [<- [<- <-]]].
    destruct Hside as [Hnpars [Hwfp [Hcons [Hwfpctx [Hconvp [Halim [Hrel [Hindinst [Hncof [Hnoeta [Hindeq Hsorteq]]]]]]]]]]].
    subst ps indices.
    rewrite eff_mode_zero in Hc, Hbrs. rewrite eff_mode_zero in Hc.
    destruct (qtype_Construct_inv Hc)
      as [md2 [id2 [cd2 [qmd2 [qid2 [qcd2 [HwfΓ [Hdc2 [Hinst_c [Hargs_inst _]]]]]]]]]].
    destruct (qdeclared_constructor_inj (wf_declarations_NoDup wfΣ) Hdc Hdc2)
      as [<- [<- [<- [<- [<- <-]]]]].
    rewrite eff_mode_zero in Hargs_inst.
    pose proof (on_declared_inductive (wfΣ := wfΣ) Hdc.(qdc_ind).(qdi_pcuic)) as [_ oib].
    pose proof (isSortRel_nonprop_relevant _ _ Hisort oib.(ind_relevance_compat)) as Hrel_ind.
    assert (His_rel : is_relevant typing Σ (forget_ctx Γ)
                        (forget (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ p.(qpindices))))).
    { exists (subst_instance_sort p.(qpuinst) idecl.(ind_sort)).
      split.
      - pose proof (qtype_Ind Σ Μ Γ MZero ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ p.(qpindices))
                      mdecl idecl qmdecl qidecl HwfΓ Hdc.(qdc_ind) Hcons Hindinst) as Hind_ty.
        exact (forget_typing Hind_ty).
      - constructor. apply isSortRel_subst_instance. rewrite <- Hrel_ind. exact oib.(ind_relevance_compat). }
    pose proof (wf_ind_npars wfΣ Hdc.(qdc_ind).(qdi_pcuic)) as Hnpars_eq.
    pose proof (forget_qcontext_assumptions qmdecl.(qind_params)) as Hpass_f.
    rewrite Hdc.(qdc_ind).(qdi_params_forget) in Hpass_f.
    destruct Hbrs as [Hwfbrs Hbrs_all].
    pose proof (All2i_nth_error_both Hbrs_all Hdc.(qdc_qcdecl) Hbr) as [Heq_bctx _].
    assert (Hargs_len_eq : #|args| = (ci.(ci_npar) + qcontext_assumptions br.(qb_ctx))%nat).
    { pose proof (qctx_inst_length Hargs_inst) as Hl.
      rewrite qcontext_assumptions_rev in Hl.
      unfold qcstr_telescope in Hl.
      rewrite qcontext_assumptions_app, !qcontext_assumptions_qsubst_instance_ctx in Hl.
      pose proof (qeq_context_upto_names_assumptions Heq_bctx) as Ha.
      unfold qcstr_branch_context in Ha. rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p) in Ha. lia. }
    eapply qsubty_chain_qconv; [exact Hsub |].
    eapply qconv_Iota;
      [exact Hdc | apply cmp_universe_instance_refl; intro; apply eq_universe_refl | exact Hrel_ind
      | exact Hc | exact His_rel | exact Hargs_inst | exact Hnode
      | exact Hpret
      | exact (Hnpars, (Hwfp, (Hcons, (Hwfpctx, (Hconvp, (Halim, (Hrel, (Hindinst, (Hncof, (Hnoeta, (eq_refl, eq_refl)))))))))))
      | exact (Hwfbrs, Hbrs_all)
      | exact Hcty | exact Hbr | exact Hargs_len_eq].
  Qed.

  Lemma qred_iota_transp_sr_and_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ ci p args br mdecl idecl cdecl qmdecl qidecl qcdecl} :
    qdeclared_constructor Σ Μ (ci.(ci_ind), 0) mdecl idecl cdecl qmdecl qidecl qcdecl ->
    qcontext_no_lets qmdecl.(qind_params) = true ->
    Sort.is_propositional p.(qpsort) = false ->
    idecl.(ind_relevance) = Relevant ->
    br.(qb_ctx) = [] ->
    qcstr_node_type ci.(ci_ind) qmdecl qcdecl p.(qpuinst) args =
      qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ p.(qpindices)) ->
    (forall σ T,
       qtyping Σ Μ Γ σ (qCase ci p (qConstruct ci.(ci_ind) 0 p.(qpuinst) args) [br]) T ->
       qtyping Σ Μ Γ σ (qiota_red ci.(ci_npar) p args br) T) ×
    (forall T,
       qtyping Σ Μ Γ MZero (qCase ci p (qConstruct ci.(ci_ind) 0 p.(qpuinst) args) [br]) T ->
       qconv Σ Μ Γ (qCase ci p (qConstruct ci.(ci_ind) 0 p.(qpuinst) args) [br])
         (qiota_red ci.(ci_npar) p args br) T).
  Proof.
    intros Hdc Hnl_p Hps Hrel_ind Hbr_nil Hnode.
    assert (Hbr0 : nth_error [br] 0 = Some br) by reflexivity.
    assert (Hnl_b : qcontext_no_lets br.(qb_ctx) = true) by (rewrite Hbr_nil; reflexivity).
    assert (Hsr : forall σ T,
      qtyping Σ Μ Γ σ (qCase ci p (qConstruct ci.(ci_ind) 0 p.(qpuinst) args) [br]) T ->
      qtyping Σ Μ Γ σ (qiota_red ci.(ci_npar) p args br) T).
    { intros σ T Hty.
      destruct (qtype_Case_inv Hty)
        as [indices [ps [md' [id' [qmd' [qid' [Hdi' [Hpret [Hc [Hside [Hbrs [Hcty Hsub]]]]]]]]]]]].
      destruct (qdeclared_inductive_inj (wf_declarations_NoDup wfΣ) Hdc.(qdc_ind) Hdi')
        as [<- [<- [<- <-]]].
      destruct Hside as [Hnpars [Hwfp [Hcons [Hwfpctx [Hconvp [Halim [Hrel [Hindinst [Hncof [Hnoeta [Hindeq Hsorteq]]]]]]]]]]].
      subst ps indices.
      rewrite (eff_mode_type σ _ Hps) in Hbrs.
      destruct Hbrs as [_ Hbrs_all].
      pose proof (All2i_nth_error_both Hbrs_all Hdc.(qdc_qcdecl) Hbr0)
        as [Heq_bctx [_ [Hbody _]]].
      rewrite Nat.add_0_l in Hbody.
      assert (Hcargs_nil : qcdecl.(qcstr_args) = []).
      { pose proof (qeq_context_upto_names_length Heq_bctx) as Hl.
        rewrite Hbr_nil in Hl. unfold qcstr_branch_context in Hl.
        rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p) in Hl.
        destruct qcdecl.(qcstr_args); [reflexivity | cbn in Hl; lia]. }
      pose proof (wf_ind_npars wfΣ Hdc.(qdc_ind).(qdi_pcuic)) as Hnpars_eq.
      pose proof (forget_qcontext_assumptions qmdecl.(qind_params)) as Hpass_f.
      rewrite Hdc.(qdc_ind).(qdi_params_forget) in Hpass_f.
      assert (Hpar_len : #|p.(qpparams)| = qcontext_assumptions qmdecl.(qind_params)).
      { destruct Hwfp as [Hwfp_len _]. unfold forget_predicate, forget_predicate_gen in Hwfp_len; cbn in Hwfp_len.
        rewrite length_map in Hwfp_len. lia. }
      destruct (qtype_Construct_inv Hc)
        as [md2 [id2 [cd2 [qmd2 [qid2 [qcd2 [_ [Hdc2 [_ [Hargs_inst _]]]]]]]]]].
      destruct (qdeclared_constructor_inj (wf_declarations_NoDup wfΣ) Hdc Hdc2)
        as [<- [<- [<- [<- [<- <-]]]]].
      pose proof (qctx_inst_length Hargs_inst) as Harg_len.
      rewrite qcontext_assumptions_rev in Harg_len.
      assert (Hskip_nil : skipn (qcontext_assumptions qmdecl.(qind_params)) args = []).
      { apply skipn_all2. unfold qcstr_telescope in Harg_len.
        rewrite qcontext_assumptions_app, !qcontext_assumptions_qsubst_instance_ctx, Hcargs_nil in Harg_len.
        cbn [qcontext_assumptions] in Harg_len. lia. }
      assert (Hqbr_nil : qcase_branch_context ci.(ci_ind) qmdecl p (qforget_types br.(qb_ctx)) qcdecl = []).
      { unfold qcase_branch_context, qcase_branch_context_gen, qpre_case_branch_context_gen,
               qcstr_branch_context, qinst_case_context.
        rewrite Hbr_nil, Hcargs_nil. reflexivity. }
      cbn [snd] in Hbody.
      change (qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br
                (qcase_motive (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p) 0 qcdecl).1
        with (qcase_branch_context ci.(ci_ind) qmdecl p (qforget_types br.(qb_ctx)) qcdecl) in Hbody.
      rewrite Hqbr_nil in Hbody. cbn [app] in Hbody.
      pose proof (qcase_branch_type_subst_no_lets (ci := ci) (mdecl := mdecl) (idecl := idecl)
                    (qidecl := qidecl) (br := br) (i := 0) Hnl_p
                    ltac:(rewrite Hcargs_nil; reflexivity) Hpar_len Harg_len Hnode) as Hbt.
      rewrite Hskip_nil in Hbt. cbn [List.rev] in Hbt.
      unfold qsubst0 in Hbt. rewrite qsubst_empty in Hbt.
      rewrite Hbt in Hbody.
      rewrite (qiota_red_no_lets ci.(ci_npar) p args br Hnl_b).
      replace ci.(ci_npar) with (qcontext_assumptions qmdecl.(qind_params)) by lia.
      rewrite Hskip_nil. cbn [List.rev]. unfold qsubst0. rewrite qsubst_empty.
      eapply qsubty_chain_typing; [exact Hsub | exact Hbody]. }
    split; [exact Hsr |].
    intros T Hty.
    destruct (qtype_Case_inv Hty)
      as [indices [ps [md' [id' [qmd' [qid' [Hdi' [Hpret [Hc [Hside [Hbrs [Hcty Hsub]]]]]]]]]]]].
    destruct (qdeclared_inductive_inj (wf_declarations_NoDup wfΣ) Hdc.(qdc_ind) Hdi')
      as [<- [<- [<- <-]]].
    destruct Hside as [Hnpars [Hwfp [Hcons [Hwfpctx [Hconvp [Halim [Hrel [Hindinst [Hncof [Hnoeta [Hindeq Hsorteq]]]]]]]]]]].
    subst ps indices.
    rewrite eff_mode_zero in Hc, Hbrs. rewrite eff_mode_zero in Hc.
    destruct (qtype_Construct_inv Hc)
      as [md2 [id2 [cd2 [qmd2 [qid2 [qcd2 [HwfΓ [Hdc2 [_ [Hargs_inst _]]]]]]]]]].
    destruct (qdeclared_constructor_inj (wf_declarations_NoDup wfΣ) Hdc Hdc2)
      as [<- [<- [<- [<- [<- <-]]]]].
    rewrite eff_mode_zero in Hargs_inst.
    pose proof (on_declared_inductive (wfΣ := wfΣ) Hdc.(qdc_ind).(qdi_pcuic)) as [_ oib].
    assert (His_rel : is_relevant typing Σ (forget_ctx Γ)
                        (forget (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ p.(qpindices))))).
    { exists (subst_instance_sort p.(qpuinst) idecl.(ind_sort)).
      split.
      - pose proof (qtype_Ind Σ Μ Γ MZero ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ p.(qpindices))
                      mdecl idecl qmdecl qidecl HwfΓ Hdc.(qdc_ind) Hcons Hindinst) as Hind_ty.
        exact (forget_typing Hind_ty).
      - constructor. apply isSortRel_subst_instance. rewrite <- Hrel_ind. exact oib.(ind_relevance_compat). }
    pose proof (wf_ind_npars wfΣ Hdc.(qdc_ind).(qdi_pcuic)) as Hnpars_eq.
    pose proof (forget_qcontext_assumptions qmdecl.(qind_params)) as Hpass_f.
    rewrite Hdc.(qdc_ind).(qdi_params_forget) in Hpass_f.
    destruct Hbrs as [Hwfbrs Hbrs_all].
    pose proof (All2i_nth_error_both Hbrs_all Hdc.(qdc_qcdecl) Hbr0) as [Heq_bctx _].
    assert (Hargs_len_eq : #|args| = (ci.(ci_npar) + qcontext_assumptions br.(qb_ctx))%nat).
    { pose proof (qctx_inst_length Hargs_inst) as Hl.
      rewrite qcontext_assumptions_rev in Hl.
      unfold qcstr_telescope in Hl.
      rewrite qcontext_assumptions_app, !qcontext_assumptions_qsubst_instance_ctx in Hl.
      pose proof (qeq_context_upto_names_assumptions Heq_bctx) as Ha.
      unfold qcstr_branch_context in Ha. rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p) in Ha. lia. }
    eapply qsubty_chain_qconv; [exact Hsub |].
    eapply qconv_Iota;
      [exact Hdc | apply cmp_universe_instance_refl; intro; apply eq_universe_refl | exact Hrel_ind
      | exact Hc | exact His_rel | exact Hargs_inst | exact Hnode
      | exact Hpret
      | exact (Hnpars, (Hwfp, (Hcons, (Hwfpctx, (Hconvp, (Halim, (Hrel, (Hindinst, (Hncof, (Hnoeta, (eq_refl, eq_refl)))))))))))
      | exact (Hwfbrs, Hbrs_all)
      | exact Hcty | exact Hbr0 | exact Hargs_len_eq].
  Qed.

  (** ** 4.5 Unified Simultaneous Subject Reduction & Conversion (All 12 Rules!) *)

  Lemma qred_app_l_sr_and_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ na ρ sA sB A B f f' u} :
    (forall σ T, qtyping Σ Μ Γ σ f T -> qtyping Σ Μ Γ σ f' T) ->
    (forall T, qtyping Σ Μ Γ MZero f T -> qconv Σ Μ Γ f f' T) ->
    (forall σ T, qtyping Σ Μ Γ σ (qApp na ρ sA sB A B f u) T -> qtyping Σ Μ Γ σ (qApp na ρ sA sB A B f' u) T) ×
    (forall T, qtyping Σ Μ Γ MZero (qApp na ρ sA sB A B f u) T -> qconv Σ Μ Γ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f' u) T).
  Proof.
    intros IHsr IHconv. split.
    - intros σ T Hty.
      destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hf [Hu Hsub]]]]].
      eapply qsubty_chain_typing; [exact Hsub |].
      eapply qtype_App; [exact HA | exact Hrel | exact HB | exact (IHsr _ _ Hf) | exact Hu].
    - intros T Hty.
      destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hf [Hu Hsub]]]]].
      rewrite eff_mode_zero in Hf, Hu. rewrite mult_mul_zero_l, eff_mode_zero in Hu.
      pose proof (typing_wf_sort wfΣ (forget_typing HA)) as HwsA.
      pose proof (typing_wf_sort wfΣ (forget_typing HB)) as HwsB.
      eapply qsubty_chain_qconv; [exact Hsub |].
      eapply qconv_App;
        [reflexivity | apply eq_sort_refl | exact HwsA
        | apply eq_sort_refl | exact HwsB
        | exact HA | exact Hrel | apply qconv_Refl; exact HA
        | apply qconv_Refl; exact HB
        | exact (IHconv _ Hf)
        | apply qconv_Refl; exact Hu].
  Qed.

  Lemma qred_app_r_sr_and_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ na ρ sA sB A B f u u'} :
    (forall σ T, qtyping Σ Μ Γ σ u T -> qtyping Σ Μ Γ σ u' T) ->
    (forall T, qtyping Σ Μ Γ MZero u T -> qconv Σ Μ Γ u u' T) ->
    (forall σ T, qtyping Σ Μ Γ σ (qApp na ρ sA sB A B f u) T -> qtyping Σ Μ Γ σ (qApp na ρ sA sB A B f u') T) ×
    (forall T, qtyping Σ Μ Γ MZero (qApp na ρ sA sB A B f u) T -> qconv Σ Μ Γ (qApp na ρ sA sB A B f u) (qApp na ρ sA sB A B f u') T).
  Proof.
    intros IHsr IHconv. split.
    - intros σ T Hty.
      destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hf [Hu Hsub]]]]].
      pose proof (IHsr _ _ Hu) as Hu'.
      assert (Hu0 : qtyping Σ Μ Γ MZero u A) by (eapply qtyping_mode_mono; [apply mult_le_zero_l | exact Hu]).
      assert (Hu'0 : qtyping Σ Μ Γ MZero u' A) by (eapply qtyping_mode_mono; [apply mult_le_zero_l | exact Hu']).
      pose proof (IHconv _ Hu0) as Huu'.
      pose proof (qconv_subst1_vass_sort HA Hrel HB Hu0 Hu'0 Huu') as HBu_conv.
      assert (HBu : qtyping Σ Μ Γ MZero (qsubst1 u 0 B) (qSort sB)).
      { change (qSort sB) with (qsubst1 u 0 (qSort sB)). exact (qsubst1_typing_zero Hu0 HB). }
      eapply qsubty_chain_typing; [exact Hsub |].
      eapply qtype_Conv;
        [eapply qtype_App; [exact HA | exact Hrel | exact HB | exact Hf | exact Hu']
        | exact HBu
        | apply qconv_Sym; exact HBu_conv].
    - intros T Hty.
      destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hf [Hu Hsub]]]]].
      rewrite eff_mode_zero in Hf, Hu. rewrite mult_mul_zero_l, eff_mode_zero in Hu.
      pose proof (typing_wf_sort wfΣ (forget_typing HA)) as HwsA.
      pose proof (typing_wf_sort wfΣ (forget_typing HB)) as HwsB.
      eapply qsubty_chain_qconv; [exact Hsub |].
      eapply qconv_App;
        [reflexivity | apply eq_sort_refl | exact HwsA
        | apply eq_sort_refl | exact HwsB
        | exact HA | exact Hrel | apply qconv_Refl; exact HA
        | apply qconv_Refl; exact HB
        | apply qconv_Refl; exact Hf
        | exact (IHconv _ Hu)].
  Qed.

  Lemma qred_let_v_sr_and_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ na ρ sB sT b b' B body T0} :
    (forall σ T, qtyping Σ Μ Γ σ b T -> qtyping Σ Μ Γ σ b' T) ->
    (forall T, qtyping Σ Μ Γ MZero b T -> qconv Σ Μ Γ b b' T) ->
    (forall σ T, qtyping Σ Μ Γ σ (qLetIn na ρ sB sT b B body T0) T -> qtyping Σ Μ Γ σ (qLetIn na ρ sB sT b' B body T0) T) ×
    (forall T, qtyping Σ Μ Γ MZero (qLetIn na ρ sB sT b B body T0) T -> qconv Σ Μ Γ (qLetIn na ρ sB sT b B body T0) (qLetIn na ρ sB sT b' B body T0) T).
  Proof.
    intros IHsr IHconv. split.
    - intros σ T Hty.
      destruct (qtype_LetIn_inv Hty) as [HB [Hrel [Hb [HT0 [Hbody Hsub]]]]].
      pose proof (typing_wf_local (forget_typing HB)) as HwfΓ.
      pose proof (IHsr _ _ Hb) as Hb'.
      assert (Hb0 : qtyping Σ Μ Γ MZero b B) by (eapply qtyping_mode_mono; [apply mult_le_zero_l | exact Hb]).
      assert (Hb'0 : qtyping Σ Μ Γ MZero b' B) by (eapply qtyping_mode_mono; [apply mult_le_zero_l | exact Hb']).
      pose proof (IHconv _ Hb0) as Hbb'.
      assert (Hcc : qctx_conv Σ Μ (qvdef na ρ sB b B :: Γ) (qvdef na ρ sB b' B :: Γ)).
      { eapply qcc_vdef; [exact (qctx_conv_refl HwfΓ) | exact HB | exact HB | exact Hrel
                         | exact Hb0 | exact Hb'0 | exact Hb0 | exact Hb'0 | exact Hbb' | exact Hbb']. }
      pose proof (qtyping_ctx_conv Hcc HT0) as HT0'.
      pose proof (qtyping_ctx_conv Hcc Hbody) as Hbody'.
      pose proof (qconv_subst1_let_sort HB Hrel Hb0 Hb'0 Hbb' HT0 HT0') as HT_conv.
      assert (HT_b : qtyping Σ Μ Γ MZero (qsubst1 b 0 T0) (qSort sT)).
      { change (qSort sT) with (qsubst1 b 0 (qSort sT)).
        eapply qsubst1_let_typing; [rewrite qsubst_mode_zero; exact Hb0 | exact HT0]. }
      eapply qsubty_chain_typing; [exact Hsub |].
      eapply qtype_Conv;
        [eapply qtype_LetIn; [exact HB | exact Hrel | exact Hb' | exact HT0' | exact Hbody']
        | exact HT_b
        | apply qconv_Sym; exact HT_conv].
    - intros T Hty.
      destruct (qtype_LetIn_inv Hty) as [HB [Hrel [Hb [HT0 [Hbody Hsub]]]]].
      rewrite eff_mode_zero in Hb, Hbody. rewrite mult_mul_zero_l, eff_mode_zero in Hb.
      pose proof (typing_wf_sort wfΣ (forget_typing HB)) as HwsB.
      pose proof (typing_wf_sort wfΣ (forget_typing HT0)) as HwsT.
      eapply qsubty_chain_qconv; [exact Hsub |].
      eapply qconv_LetIn;
        [reflexivity | apply eq_sort_refl | exact HwsB
        | apply eq_sort_refl | exact HwsT
        | exact Hb | exact HB | exact Hrel | exact (IHconv _ Hb)
        | apply qconv_Refl; exact HB
        | apply qconv_Refl; exact HT0
        | apply qconv_Refl; exact Hbody].
  Qed.

  Lemma qred_case_c_sr_and_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ ci p c c' brs} :
    (forall σ T, qtyping Σ Μ Γ σ c T -> qtyping Σ Μ Γ σ c' T) ->
    (forall T, qtyping Σ Μ Γ MZero c T -> qconv Σ Μ Γ c c' T) ->
    (forall σ T, qtyping Σ Μ Γ σ (qCase ci p c brs) T -> qtyping Σ Μ Γ σ (qCase ci p c' brs) T) ×
    (forall T, qtyping Σ Μ Γ MZero (qCase ci p c brs) T -> qconv Σ Μ Γ (qCase ci p c brs) (qCase ci p c' brs) T).
  Proof.
    intros IHsr IHconv.
    assert (Hsr : forall σ T, qtyping Σ Μ Γ σ (qCase ci p c brs) T -> qtyping Σ Μ Γ σ (qCase ci p c' brs) T).
    { intros σ T Hty.
      destruct (qtype_Case_inv Hty)
        as [indices [ps [mdecl [idecl [qmdecl [qidecl [Hdi [Hpret [Hc [Hside [Hbrs [Hcty Hsub]]]]]]]]]]]].
      destruct Hside as [Hnpars [Hwfp [Hcons [Hwfpctx [Hconvp [Halim [Hrel [Hindinst [Hncof [Hnoeta [Hindeq Hsorteq]]]]]]]]]]].
      (* Expose the final qApp on c vs c' in qcase_type qpredctx p indices _ *)
      assert (Hplen : #|p.(qpcontext)| = S #|qidecl.(qind_indices)|).
      { pose proof (qeq_context_upto_names_length Hconvp) as Hl.
        unfold qind_predicate_context in Hl. cbn [length] in Hl.
        rewrite qexpand_lets_ctx_length in Hl. exact Hl. }
      assert (Hilen : #|indices| = qcontext_assumptions qidecl.(qind_indices)).
      { pose proof (qctx_inst_length Hindinst) as Hl.
        rewrite qcontext_assumptions_rev in Hl. unfold qind_telescope in Hl.
        rewrite qcontext_assumptions_qsubst_instance_ctx, qcontext_assumptions_app, length_app in Hl.
        destruct Hwfp as [Hwfp_len _]. unfold forget_predicate, forget_predicate_gen in Hwfp_len; cbn in Hwfp_len.
        rewrite length_map in Hwfp_len.
        pose proof (wf_ind_npars wfΣ Hdi.(qdi_pcuic)) as Hnp.
        pose proof (forget_qcontext_assumptions qmdecl.(qind_params)) as Hpf.
        rewrite Hdi.(qdi_params_forget) in Hpf. lia. }
      destruct (qcase_type_last_app (ind := ci.(ci_ind)) (mdecl := mdecl) (idecl := idecl)
                  (qmdecl := qmdecl) (qidecl := qidecl) (p := p) (indices := indices) Hplen Hilen)
        as [na_s [ρ_s [sA_s [A_s [F_idx Hct_eq]]]]].
      rewrite (Hct_eq c) in Hcty.
      destruct (qtype_App_inv Hcty) as [HA_s [Hrel_s [HB_s [HF_idx [Hc_As Hsub_ct]]]]].
      rewrite eff_mode_zero in HF_idx, Hc_As. rewrite mult_mul_zero_l, eff_mode_zero in Hc_As.
      pose proof (IHsr MZero A_s Hc_As) as Hc'_As.
      pose proof (IHconv A_s Hc_As) as Hcc'_As.
      pose proof (typing_wf_sort wfΣ (forget_typing HA_s)) as HwsA_s.
      pose proof (typing_wf_sort wfΣ (forget_typing HB_s)) as HwsB_s.
      assert (Hcty' : qtyping Σ Μ Γ MZero (qcase_type (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p indices c') (qSort ps)).
      { rewrite (Hct_eq c'). cbn [qsubst1 qsubst] in Hsub_ct.
        eapply qsubty_chain_typing; [exact Hsub_ct |].
        change (qSort p.(qpsort)) with (qsubst1 c' 0 (qSort p.(qpsort))).
        eapply qtype_App; [exact HA_s | exact Hrel_s | exact HB_s | rewrite eff_mode_zero; exact HF_idx | rewrite eff_mode_zero, mult_mul_zero_l, eff_mode_zero; exact Hc'_As]. }
      assert (Hcty_conv :
        qconv Σ Μ Γ
          (qcase_type (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p indices c)
          (qcase_type (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p indices c')
          (qSort ps)).
      { rewrite (Hct_eq c), (Hct_eq c').
        rewrite <- Hsorteq.
        change (qSort p.(qpsort)) with (qsubst1 c 0 (qSort p.(qpsort))).
        eapply qconv_App;
          [reflexivity | apply eq_sort_refl | exact HwsA_s
          | apply eq_sort_refl | exact HwsB_s
          | exact HA_s | exact Hrel_s | apply qconv_Refl; exact HA_s
          | apply qconv_Refl; exact HB_s
          | apply qconv_Refl; exact HF_idx
          | exact Hcc'_As]. }
      rewrite <- (Hct_eq c) in Hcty.
      eapply qsubty_chain_typing; [exact Hsub |].
      eapply qtype_Conv; [| exact Hcty | apply qconv_Sym; exact Hcty_conv].
      eapply qtype_Case;
        [exact Hdi | exact Hpret | exact (IHsr _ _ Hc)
        | exact (Hnpars, (Hwfp, (Hcons, (Hwfpctx, (Hconvp, (Halim, (Hrel, (Hindinst, (Hncof, (Hnoeta, (Hindeq, Hsorteq)))))))))))
        | exact Hbrs | exact Hcty']. }
    split; [exact Hsr |].
    intros T Hty.
    destruct (qtype_Case_inv Hty)
      as [indices [ps [mdecl [idecl [qmdecl [qidecl [Hdi [Hpret [Hc [Hside [Hbrs [Hcty Hsub]]]]]]]]]]]].
    pose proof Hside as [Hnpars [Hwfp [Hcons [Hwfpctx [Hconvp [Halim [Hrel [Hindinst [Hncof [Hnoeta [Hindeq Hsorteq]]]]]]]]]]].
    rewrite eff_mode_zero in Hc, Hbrs. rewrite eff_mode_zero in Hc.
    pose proof (Hsr MZero (qcase_type (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p indices c)
                  (qtype_Case Σ Μ Γ MZero ci p c brs indices ps mdecl idecl qmdecl qidecl
                     Hdi Hpret ltac:(rewrite !eff_mode_zero; exact Hc) Hside
                     ltac:(rewrite eff_mode_zero; exact Hbrs) Hcty)) as Hcase'.
    (* Build qconv_Refl for p.(qpreturn) in qinst_case_predicate_context p ++ Γ *)
    assert (Hpret_inst : qtyping Σ Μ (qinst_case_predicate_context p ++ Γ) MZero p.(qpreturn) (qSort ps)).
    { rewrite <- (qcase_predicate_context_eq _ _ _ _ _ _ Hconvp). exact Hpret. }
    (* Build All3 branches with qconv_Refl *)
    assert (Hbrs_all3 :
      { typs : list qterm &
        All3 (fun br br' ty =>
          qeq_context_upto_names br.(qb_ctx) br'.(qb_ctx) ×
          qconv Σ Μ (qinst_case_branch_context p br ++ Γ) br.(qb_body) br'.(qb_body) ty)
          brs brs typs }).
    { destruct Hbrs as [_ Hbrs_all].
      clear -Hbrs_all.
      induction Hbrs_all as [| i qcd br qcds brs' [Heq_b [_ [Hbd _]]] _ [typs' IH]].
      - exists []. constructor.
      - set (qbrty := (qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br
                         (qcase_motive (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p) i qcd).2).
        exists (qbrty :: typs').
        constructor; [| exact IH].
        split; [apply qeq_context_upto_names_refl |].
        apply qconv_Refl.
        unfold qcase_branch_type, qcase_branch_type_gen in Hbd; cbn [fst] in Hbd.
        rewrite <- (qcase_branch_context_eq ci.(ci_ind) qmdecl qcd p br Heq_b).
        exact Hbd. }
    destruct Hbrs_all3 as [typs Hall3].
    eapply qsubty_chain_qconv; [exact Hsub |].
    eapply qconv_Case with (typs := typs) (indices := indices) (indices' := indices);
      [exact Hdi | apply eq_sort_refl | exact Hpret | exact Hside | exact Hbrs | exact Hcty
      | exact Hpret | exact Hside | exact Hbrs
      | rewrite Hindeq; exact (qconv_ctx_inst_refl Hindinst)
      | apply cmp_universe_instance_refl; intro; apply eq_universe_refl
      | apply qeq_context_upto_names_refl
      | apply qconv_Refl; exact Hpret_inst
      | exact (IHconv _ Hc)
      | exact Hall3
      | exact Hcase'].
  Qed.

  Lemma qred_proj_c_sr_and_conv {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ p u pars fm s c c'} :
    wf_qenv_proj_types Σ Μ ->
    (forall σ T, qtyping Σ Μ Γ σ c T -> qtyping Σ Μ Γ σ c' T) ->
    (forall T, qtyping Σ Μ Γ MZero c T -> qconv Σ Μ Γ c c' T) ->
    (forall σ T, qtyping Σ Μ Γ σ (qProj p u pars fm s c) T -> qtyping Σ Μ Γ σ (qProj p u pars fm s c') T) ×
    (forall T, qtyping Σ Μ Γ MZero (qProj p u pars fm s c) T -> qconv Σ Μ Γ (qProj p u pars fm s c) (qProj p u pars fm s c') T).
  Proof.
    intros Hwf_proj IHsr IHconv. split.
    - intros σ T Hty.
      destruct (QTTMetatheory.qtype_Proj_inv Hty)
        as [mdecl [idecl [cdecl [pdecl [qmdecl [qidecl [qcdecl [qpdecl
            [Hdp [Hinst [Hfm [Hml [Hc [Hlen_pars [Hpars_inst [Hsty [Heqs Hsub]]]]]]]]]]]]]]]]].
      pose proof (typing_wf_local (forget_typing Hc)) as HwfΓ.
      pose proof (IHsr _ _ Hc) as Hc'.
      assert (Hc0 : qtyping Σ Μ Γ MZero c (qInd p.(proj_ind) u pars))
        by (eapply qtyping_mode_mono; [apply mult_le_zero_l | exact Hc]).
      assert (Hc'0 : qtyping Σ Μ Γ MZero c' (qInd p.(proj_ind) u pars))
        by (eapply qtyping_mode_mono; [apply mult_le_zero_l | exact Hc']).
      pose proof (IHconv _ Hc0) as Hcc'.
      destruct (Hwf_proj p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl u Γ pars
                  Hdp HwfΓ Hinst Hlen_pars Hpars_inst) as [[Hpt_sort Hrel_ind] _].
      assert (Hind_ty : qtyping Σ Μ Γ MZero (qInd p.(proj_ind) u pars) (qSort (subst_instance_sort u idecl.(ind_sort)))).
      { eapply qtype_Ind; [exact HwfΓ | exact Hdp.(qdp_ctor).(qdc_ind) | exact Hinst |].
        (* Record has no indices! *)
        pose proof (on_declared_projection (wfΣ := wfΣ) (qdeclared_projection_pcuic Hdp)) as [_ [_ [_ [_ Hprojs_pc]]]].
        pose proof (Hprojs_pc.(on_projs_noidx _ _ _ _ _ _)) as Hni.
        assert (Hqni : qidecl.(qind_indices) = []).
        { pose proof Hdp.(qdp_ctor).(qdc_ind).(qdi_indices_forget) as Hif.
          destruct qidecl.(qind_indices); [reflexivity | cbn in Hif; rewrite <- Hif in Hni; cbn in Hni; lia]. }
        unfold qind_telescope. rewrite Hqni. cbn [qsubst_instance_ctx app]. exact Hpars_inst. }
      pose proof (qconv_subst1_vass_sort (na := mkBindAnn nAnon idecl.(ind_relevance)) Hind_ty Hrel_ind Hpt_sort Hc0 Hc'0 Hcc') as Hpt_conv.
      assert (Hsub_eq : forall x,
        qsubst1 x 0 (qsubst (List.rev pars) 1 (qsubst_instance u qpdecl.(qproj_type))) =
        qsubst0 (x :: List.rev pars) (qsubst_instance u qpdecl.(qproj_type))).
      { intro x. change (x :: List.rev pars) with ([x] ++ List.rev pars).
        unfold qsubst0. rewrite (qsubst_app_simpl _ [x] (List.rev pars) 0). reflexivity. }
      rewrite !Hsub_eq in Hpt_conv.
      pose proof (typing_wf_sort wfΣ (forget_typing Hsty)) as Hws.
      assert (Hsty' : qtyping Σ Μ Γ MZero (qsubst0 (c' :: List.rev pars) (qsubst_instance u qpdecl.(qproj_type))) (qSort s)).
      { assert (H1 : qtyping Σ Μ Γ MZero (qsubst0 (c' :: List.rev pars) (qsubst_instance u qpdecl.(qproj_type)))
                       (qSort (subst_instance_sort u pdecl.(proj_sort)))).
        { rewrite <- Hsub_eq.
          change (qSort (subst_instance_sort u pdecl.(proj_sort)))
            with (qsubst1 c' 0 (qSort (subst_instance_sort u pdecl.(proj_sort)))).
          exact (qsubst1_typing_zero Hc'0 Hpt_sort). }
        eapply qtype_Conv;
          [exact H1
          | apply qtype_Sort; [exact HwfΓ | exact Hws]
          | apply qconv_Sort; [exact HwfΓ | exact (typing_wf_sort wfΣ (forget_typing H1)) | exact Hws | exact Heqs]]. }
      assert (Hpt_conv_s :
        qconv Σ Μ Γ
          (qsubst0 (c' :: List.rev pars) (qsubst_instance u qpdecl.(qproj_type)))
          (qsubst0 (c :: List.rev pars) (qsubst_instance u qpdecl.(qproj_type)))
          (qSort s)).
      { eapply qconv_Conv;
          [apply qconv_Sym; exact Hpt_conv
          | apply qtype_Sort; [exact HwfΓ | exact Hws]
          | apply qconv_Sort;
              [exact HwfΓ
              | exact (typing_wf_sort wfΣ (forget_typing (qsubst1_typing_zero Hc0 Hpt_sort)))
              | exact Hws
              | exact Heqs]]. }
      eapply qsubty_chain_typing; [exact Hsub |].
      eapply qtype_Conv;
        [eapply qtype_Proj;
           [exact Hdp | exact Hinst | exact Hfm | exact Hml | exact Hc' | exact Hlen_pars
           | exact Hpars_inst | exact Hsty' | exact Heqs]
        | exact Hsty
        | exact Hpt_conv_s].
    - intros T Hty.
      destruct (QTTMetatheory.qtype_Proj_inv Hty)
        as [mdecl [idecl [cdecl [pdecl [qmdecl [qidecl [qcdecl [qpdecl
            [Hdp [Hinst [Hfm [Hml [Hc [Hlen_pars [Hpars_inst [Hsty [Heqs Hsub]]]]]]]]]]]]]]]]].
      rewrite eff_mode_zero in Hc.
      pose proof (typing_wf_sort wfΣ (forget_typing Hsty)) as Hws.
      eapply qsubty_chain_qconv; [exact Hsub |].
      eapply qconv_Proj;
        [exact Hdp | exact Hfm | apply eq_sort_refl | exact Hws
        | apply cmp_universe_instance_refl; intro; apply eq_universe_refl | exact Hinst | exact Hinst
        | exact Hlen_pars | exact Hsty
        | exact (qconv_ctx_inst_refl Hpars_inst)
        | exact (IHconv _ Hc)
        | exact Heqs].
  Qed.

  (** ** Crown Jewel 1: Simultaneous Witness-Free Subject Reduction & Conversion *)
  Theorem qred1_sr_and_conv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ t t'} :
    wf_qenv_full Σ Μ ->
    SortPropUnique Σ ->
    qred1 Σ Μ t t' ->
    (forall σ T, qtyping Σ Μ Γ σ t T -> qtyping Σ Μ Γ σ t' T) ×
    (forall T, qtyping Σ Μ Γ MZero t T -> qconv Σ Μ Γ t t' T).
  Proof.
    intros [HwfM Hwf_proj] Hspu Hred.
    induction Hred.
    - split; [intros σ T; apply (qred_beta_sr HwfM Hspu e) | intros T; apply qred_beta_conv].
    - split; [intros σ T0; apply (qred_zeta_sr HwfM Hspu e) | intros T0; apply qred_zeta_conv].
    - split; [intros σ T; exact (qred_delta_sr HwfM d e e0 e1) | intros T; exact (qred_delta_conv HwfM d e e0)].
    - exact (qred_proj_sr_and_conv Hwf_proj q e e0 e1 e2 e3).
    - exact (qred_iota_type_sr_and_conv_gen q e e0 e1 e2 e3 e4 (inl (HwfM, Hspu))).
    - exact (qred_iota_transp_sr_and_conv q e e0 e2 e3 e4).
    - split;
        [intros σ T; exact (qred_fix_sr e e0 e1)
        | intros T; exact (qred_fix_conv e1 e2 e4 e5)].
    - exact (qred_app_l_sr_and_conv (fst IHHred) (snd IHHred)).
    - exact (qred_app_r_sr_and_conv (fst IHHred) (snd IHHred)).
    - exact (qred_let_v_sr_and_conv (fst IHHred) (snd IHHred)).
    - exact (qred_case_c_sr_and_conv (fst IHHred) (snd IHHred)).
    - exact (qred_proj_c_sr_and_conv Hwf_proj (fst IHHred) (snd IHHred)).
  Qed.

  Theorem qred1_subject_reduction {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ σ t t' T} :
    wf_qenv_full Σ Μ ->
    SortPropUnique Σ ->
    qtyping Σ Μ Γ σ t T ->
    qred1 Σ Μ t t' ->
    qtyping Σ Μ Γ σ t' T.
  Proof.
    intros Hwf Hspu Hty Hred.
    exact (fst (qred1_sr_and_conv Hwf Hspu Hred) σ T Hty).
  Qed.

  Theorem qred1_to_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ t t' T} :
    wf_qenv_full Σ Μ ->
    SortPropUnique Σ ->
    qtyping Σ Μ Γ MZero t T ->
    qred1 Σ Μ t t' ->
    qconv Σ Μ Γ t t' T.
  Proof.
    intros Hwf Hspu Hty Hred.
    exact (snd (qred1_sr_and_conv Hwf Hspu Hred) T Hty).
  Qed.

  Theorem qred_star_subject_reduction {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ σ t t' T} :
    wf_qenv_full Σ Μ ->
    SortPropUnique Σ ->
    qtyping Σ Μ Γ σ t T ->
    qred_star Σ Μ t t' ->
    qtyping Σ Μ Γ σ t' T.
  Proof.
    intros Hwf Hspu Hty Hstar.
    induction Hstar as [t | t1 t2 t3 Hstep _ IH]; [exact Hty |].
    exact (IH (qred1_subject_reduction Hwf Hspu Hty Hstep)).
  Qed.

  Theorem qred_star_to_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ t t' T} :
    wf_qenv_full Σ Μ ->
    SortPropUnique Σ ->
    qtyping Σ Μ Γ MZero t T ->
    qred_star Σ Μ t t' ->
    qconv Σ Μ Γ t t' T.
  Proof.
    intros Hwf Hspu Hty Hstar.
    induction Hstar as [t | t1 t2 t3 Hstep _ IH].
    - apply qconv_Refl. exact Hty.
    - pose proof (typing_wf_local (forget_typing Hty)) as HwfΓ.
      pose proof (qred1_to_qconv Hwf Hspu Hty Hstep) as Hc12.
      pose proof (qred1_subject_reduction Hwf Hspu Hty Hstep) as Hty2.
      exact (qconv_trans_wf HwfΓ Hc12 (IH Hty2)).
  Qed.

  (** ** [SortPropUnique]-Free Data Fragment Subject Reduction & Conversion *)

  Theorem qred1_data_sr_and_conv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ t t'} :
    wf_qenv_full Σ Μ ->
    qred1_data Σ Μ t t' ->
    (forall σ T, qtyping Σ Μ Γ σ t T -> qtyping Σ Μ Γ σ t' T) ×
    (forall T, qtyping Σ Μ Γ MZero t T -> qconv Σ Μ Γ t t' T).
  Proof.
    intros [HwfM Hwf_proj] Hred.
    induction Hred.
    - split; [intros σ T; apply (qred_beta_sr_nonprop e e0) | intros T; apply qred_beta_conv].
    - split; [intros σ T0; apply (qred_zeta_sr_nonprop e e0) | intros T0; apply qred_zeta_conv].
    - split; [intros σ T; exact (qred_delta_sr HwfM d e e0 e1) | intros T; exact (qred_delta_conv HwfM d e e0)].
    - exact (qred_proj_sr_and_conv Hwf_proj q e e0 e1 e2 e3).
    - exact (qred_iota_type_sr_and_conv_gen q e e0 e1 e2 e3 e4 (inr f)).
    - exact (qred_iota_transp_sr_and_conv q e e0 e2 e3 e4).
    - split.
      + intros σ T.
        assert (Hns : Sort.is_propositional d.(qdef_sort) = false).
        { rewrite Forall_forall in f. exact (f _ (nth_error_In _ _ e)). }
        exact (qred_fix_sr e Hns e0).
      + intros T. exact (qred_fix_conv e0 e1 e3 e4).
    - exact (qred_app_l_sr_and_conv (fst IHHred) (snd IHHred)).
    - exact (qred_app_r_sr_and_conv (fst IHHred) (snd IHHred)).
    - exact (qred_let_v_sr_and_conv (fst IHHred) (snd IHHred)).
    - exact (qred_case_c_sr_and_conv (fst IHHred) (snd IHHred)).
    - exact (qred_proj_c_sr_and_conv Hwf_proj (fst IHHred) (snd IHHred)).
  Qed.

  Theorem qred1_data_subject_reduction {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ σ t t' T} :
    wf_qenv_full Σ Μ ->
    qtyping Σ Μ Γ σ t T ->
    qred1_data Σ Μ t t' ->
    qtyping Σ Μ Γ σ t' T.
  Proof.
    intros Hwf Hty Hred. exact (fst (qred1_data_sr_and_conv Hwf Hred) σ T Hty).
  Qed.

  Theorem qred1_data_to_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ t t' T} :
    wf_qenv_full Σ Μ ->
    qtyping Σ Μ Γ MZero t T ->
    qred1_data Σ Μ t t' ->
    qconv Σ Μ Γ t t' T.
  Proof.
    intros Hwf Hty Hred. exact (snd (qred1_data_sr_and_conv Hwf Hred) T Hty).
  Qed.

  Theorem qred_star_data_subject_reduction {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ σ t t' T} :
    wf_qenv_full Σ Μ ->
    qtyping Σ Μ Γ σ t T ->
    qred_star_data Σ Μ t t' ->
    qtyping Σ Μ Γ σ t' T.
  Proof.
    intros Hwf Hty Hstar.
    induction Hstar as [t | t1 t2 t3 Hstep _ IH]; [exact Hty |].
    exact (IH (qred1_data_subject_reduction Hwf Hty Hstep)).
  Qed.

  Theorem qred_star_data_to_qconv {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ t t' T} :
    wf_qenv_full Σ Μ ->
    qtyping Σ Μ Γ MZero t T ->
    qred_star_data Σ Μ t t' ->
    qconv Σ Μ Γ t t' T.
  Proof.
    intros Hwf Hty Hstar.
    induction Hstar as [t | t1 t2 t3 Hstep _ IH].
    - apply qconv_Refl. exact Hty.
    - pose proof (typing_wf_local (forget_typing Hty)) as HwfΓ.
      pose proof (qred1_data_to_qconv Hwf Hty Hstep) as Hc12.
      pose proof (qred1_data_subject_reduction Hwf Hty Hstep) as Hty2.
      exact (qconv_trans_wf HwfΓ Hc12 (IH Hty2)).
  Qed.

End SubjectReduction.

(* ========================================================================= *)
(** * Section 5: Propositional Non-Interference & Witness-Free Multi-Step
      Erasure Simulation                                                     *)
(* ========================================================================= *)

Section ErasureSimulation.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

  (** Clean induction directly on [Hci : qctx_inst (qtyping) Γ σ0 args Δ_tel]
      keeping the PCUIC telescope [Δ_tel_f = forget_ctx (List.rev Δ_tel)] in sync! *)
  Lemma qctx_inst_enoccur_prop {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ Γ k decl}
    (IH : forall Γ0 σ0 t0 T0, qtyping Σ Μ Γ0 σ0 t0 T0 ->
            forall sT0, typing Σ (forget_ctx Γ0) (forget T0) (tSort sT0) ->
            Sort.is_propositional sT0 = false ->
            forall k0 decl0,
              nth_error Γ0 k0 = Some decl0 ->
              Sort.is_propositional decl0.(qd_sort) = true ->
              enoccur k0 (qerase Σ Μ t0) = true)
    (Hnth : nth_error Γ k = Some decl)
    (Hprop : Sort.is_propositional decl.(qd_sort) = true) :
    forall σ0 args Δ_tel,
      qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ σ0 args Δ_tel ->
      wf_local Σ (forget_ctx Γ ,,, List.rev (forget_ctx Δ_tel)) ->
      qctx_inst (fun m Γ' x _ => m = MMany -> enoccur k (qerase Σ Μ x) = true)
        Γ MMany args Δ_tel.
  Proof.
    intros σ0 args Δ_tel Hci.
    induction Hci as [| na ρ s t i inst Δ' Hi Hrest IHrest | na ρ s b t inst Δ' Hrest IHrest];
      intros Hwf_tel; constructor.
    - intros Hm.
      destruct (Sort.is_propositional s) eqn:Hs.
      + unfold eff_mode in Hm. rewrite Hs in Hm. discriminate.
      + cbn [forget_ctx List.map List.rev] in Hwf_tel.
        change (List.rev (map forget_decl Δ') ++ [forget_decl (qvass na ρ s t)])
          with ([forget_decl (qvass na ρ s t)] ,,, List.rev (forget_ctx Δ')) in Hwf_tel.
        rewrite app_context_assoc in Hwf_tel.
        pose proof (All_local_env_app_inv Hwf_tel) as [Hwf_tip _].
        inversion Hwf_tip; subst.
        match goal with H : lift_typing0 _ _ |- _ => destruct H as [_ [s0 [Hts [[Heq _]]]]] end.
        cbn in Hts, Heq. subst s0.
        exact (IH _ _ _ _ Hi s Hts Hs k decl Hnth Hprop).
    - apply IHrest.
      cbn [forget_ctx List.map List.rev] in Hwf_tel.
      change (List.rev (map forget_decl Δ') ++ [forget_decl (qvass na ρ s t)])
        with ([vass na s (forget t)] ,,, List.rev (forget_ctx Δ')) in Hwf_tel.
      rewrite app_context_assoc in Hwf_tel.
      assert (Hsub : subslet Σ (forget_ctx Γ) [forget i] [vass na s (forget t)]).
      { change [vass na s (forget t)] with ([] ,, vass na s (forget t)).
        apply cons_let_ass; [constructor | rewrite subst_empty; exact (forget_typing Hi)]. }
      pose proof (PCUICSubstitution.substitution_wf_local (wfΣ := wfΣ) Hsub Hwf_tel) as Hwf_sub.
      rewrite <- forget_ctx_rev, <- (List.rev_involutive Δ'), <- qsubst_ctx_rev, List.rev_involutive, forget_qsubst_ctx, forget_ctx_rev.
      exact Hwf_sub.
    - apply IHrest.
      cbn [forget_ctx List.map List.rev] in Hwf_tel.
      change (List.rev (map forget_decl Δ') ++ [forget_decl (qvdef na ρ s b t)])
        with ([vdef na s (forget b) (forget t)] ,,, List.rev (forget_ctx Δ')) in Hwf_tel.
      rewrite app_context_assoc in Hwf_tel.
      pose proof (All_local_env_app_inv Hwf_tel) as [Hwf_tip _].
      inversion Hwf_tip; subst.
      match goal with H : lift_typing0 _ _ |- _ => destruct H as [Hbd _] end.
      cbn in Hbd.
      assert (Hsub : subslet Σ (forget_ctx Γ) [forget b] [vdef na s (forget b) (forget t)]).
      { change [vdef na s (forget b) (forget t)] with ([] ,, vdef na s (forget b) (forget t)).
        replace [forget b] with (subst0 [] (forget b) :: []) by (rewrite subst_empty; reflexivity).
        apply cons_let_def; [constructor | rewrite !subst_empty; exact Hbd]. }
      pose proof (PCUICSubstitution.substitution_wf_local (wfΣ := wfΣ) Hsub Hwf_tel) as Hwf_sub.
      rewrite <- forget_ctx_rev, <- (List.rev_involutive Δ'), <- qsubst_ctx_rev, List.rev_involutive, forget_qsubst_ctx, forget_ctx_rev.
      exact Hwf_sub.
  Defined.

  (** ** Propositional Non-Interference ([qtyping_erase_no_prop_var])

      In ANY well-typed computational term [t : T] whose type [T] has a
      non-propositional sort [sT], NO propositional variable from [Γ]
      ([Sort.is_propositional decl.(qd_sort) = true]) can occur free in the
      erased runtime program [qerase Σ Μ t]! *)
  Theorem qtyping_erase_no_prop_var {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ σ t T sT} :
    wf_qenv Σ Μ ->
    SortPropUnique Σ ->
    qtyping Σ Μ Γ σ t T ->
    typing Σ (forget_ctx Γ) (forget T) (tSort sT) ->
    Sort.is_propositional sT = false ->
    forall k decl,
      nth_error Γ k = Some decl ->
      Sort.is_propositional decl.(qd_sort) = true ->
      enoccur k (qerase Σ Μ t) = true.
  Proof.
    intros HwfM Hspu Hty.
    pose proof (wf_declarations_NoDup wfΣ) as Hnd.
    revert sT. revert Γ σ t T Hty.
    fix IH 5.
    intros Γ0 σ0 t0 T0 Hty sT HsT_ty HsT_np k decl Hnth Hprop.
    destruct Hty as [
      Γ σ n decl0 Hwf Hnth0 Hml
    | Γ σ s Hwf Hs
    | Γ σ na ρ A B s1 s2 HA Hrel HB
    | Γ σ na ρ A t B s1 s2 HA Hrel HB Ht
    | Γ σ na ρ b B t A s sA HB Hrel Hb HA Ht
    | Γ σ t na ρ A B sA sB u HA Hrel HB Ht Hu
    | Γ σ cst u decl0 qT Hwf Hdecl Hinst Hqt Hft Hml
    | Γ σ ind u args mdecl idecl qmdecl qidecl Hwf Hdi Hinst Hargs
    | Γ σ ind i u args mdecl idecl cdecl qmdecl qidecl qcdecl Hwf Hdc Hinst ind_sort_u Hargs
    | Γ σ ci p c brs indices ps mdecl idecl qmdecl qidecl qpredctx qptm ind_sort_u
        Hdi Hpret Hc Hside Hbrs Hcty
    | Γ σ p c u mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args fm s
        Hdp Hinst Hfm Hml Hc Hlen Hpars Hsty Heqs
    | Γ σ mfix n decl0 Hwf Hguard Hnth0 Htypes Hbodies Hwffix Hobs
    | Γ σ t A B s Ht HB Hconv
    | Γ σ A s s' HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    ]; cbn [qerase enoccur].
    - (* qtype_Rel *)
      destruct (Nat.eqb n k) eqn:Heq; [| reflexivity].
      apply Nat.eqb_eq in Heq. subst n.
      rewrite Hnth in Hnth0. injection Hnth0 as <-.
      exfalso.
      assert (Hnth_f : nth_error (forget_ctx Γ) k = Some (forget_decl decl)).
      { unfold forget_ctx. rewrite nth_error_map, Hnth. reflexivity. }
      pose proof (All_local_env_nth_error_weaken wfΣ Hwf Hnth_f) as [_ [s0 [Hs0 [[Heq_s _]]]]].
      cbn in Hs0, Heq_s. subst s0.
      rewrite forget_qlift0 in HsT_ty.
      pose proof (Hspu _ _ _ _ Hs0 HsT_ty) as Heq_p.
      rewrite Hprop, HsT_np in Heq_p. discriminate.
    - (* qtype_Sort *) reflexivity.
    - (* qtype_Prod *) reflexivity.
    - (* qtype_Lambda *)
      destruct (Sort.is_propositional s2) eqn:Hs2; [reflexivity |].
      cbn [enoccur].
      eapply IH; [exact Ht | exact (forget_typing HB) | exact Hs2 | cbn; exact Hnth | exact Hprop].
    - (* qtype_LetIn *)
      destruct (Sort.is_propositional sA) eqn:HsA; [reflexivity |].
      cbn [enoccur]. apply Bool.andb_true_iff. split.
      + destruct (mult_eqb (eff_mode ρ s) MZero) eqn:He; [reflexivity |].
        assert (Hs_np : Sort.is_propositional s = false).
        { destruct (Sort.is_propositional s) eqn:Hs; [rewrite (eff_mode_prop _ _ Hs) in He; discriminate | reflexivity]. }
        eapply IH; [exact Hb | exact (forget_typing HB) | exact Hs_np | exact Hnth | exact Hprop].
      + eapply IH; [exact Ht | exact (forget_typing HA) | exact HsA | cbn; exact Hnth | exact Hprop].
    - (* qtype_App *)
      destruct (Sort.is_propositional sB) eqn:HsB; [reflexivity |].
      cbn [enoccur]. apply Bool.andb_true_iff. split.
      + assert (Hprod_ty : typing Σ (forget_ctx Γ) (forget (qProd na ρ sA sB A B))
                             (tSort (Sort.sort_of_product sA sB))).
        { exact (forget_typing (qtype_Prod Σ Μ Γ MZero na ρ A B sA sB HA Hrel HB)). }
        assert (Hprod_np : Sort.is_propositional (Sort.sort_of_product sA sB) = false).
        { rewrite sort_of_product_is_propositional. exact HsB. }
        eapply IH; [exact Ht | exact Hprod_ty | exact Hprod_np | exact Hnth | exact Hprop].
      + destruct (mult_eqb (eff_mode ρ sA) MZero) eqn:He; [reflexivity |].
        assert (HsA_np : Sort.is_propositional sA = false).
        { destruct (Sort.is_propositional sA) eqn:Hs; [rewrite (eff_mode_prop _ _ Hs) in He; discriminate | reflexivity]. }
        eapply IH; [exact Hu | exact (forget_typing HA) | exact HsA_np | exact Hnth | exact Hprop].
    - (* qtype_Const *)
      destruct (mult_eqb _ MZero); reflexivity.
    - (* qtype_Ind *) reflexivity.
    - (* qtype_Construct *)
      pose proof Hdc.(qdc_ind).(qdi_pcuic) as Hdecl_ind.
      pose proof Hdc.(qdc_cdecl) as Hnth_ctor.
      cbn in Hdecl_ind, Hnth_ctor.
      rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdecl_ind).
      destruct (Sort.is_propositional idecl.(ind_sort)) eqn:His; [reflexivity |].
      rewrite Hnth_ctor, mask_ctor_fields_skip_map. cbn [enoccur].
      assert (Hwf_ctel : wf_local Σ (forget_ctx Γ ,,, List.rev (forget_ctx (List.rev (qcstr_telescope ind qmdecl qcdecl u))))).
      { rewrite forget_ctx_rev, List.rev_involutive.
        rewrite (forget_qcstr_telescope ind mdecl cdecl qmdecl qcdecl u
                   Hdc.(qdc_ind).(qdi_params_forget) Hdc.(qdc_args_forget)).
        exact (conv_boundary_cstr_telescope (wfΣ := wfΣ) Hwf (qdeclared_constructor_pcuic Hdc) Hinst). }
      pose proof (qctx_inst_enoccur_prop IH Hnth Hprop _ _ _ Hargs Hwf_ctel) as Hargs_no.
      unfold qcstr_telescope in Hargs_no.
      rewrite List.rev_app_distr in Hargs_no.
      assert (Hpar_len : qcontext_assumptions (List.rev (qsubst_instance_ctx u qmdecl.(qind_params))) =
                         context_assumptions mdecl.(ind_params)).
      { rewrite <- forget_qcontext_assumptions, forget_ctx_rev, forget_qsubst_instance_ctx,
                Hdc.(qdc_ind).(qdi_params_forget), context_assumptions_rev, context_assumptions_subst_instance.
        reflexivity. }
      destruct (qctx_inst_skipn_ctor Hpar_len Hargs_no) as [Δf' [Hmults [Hprops [Hfield_inst]]]].
      rewrite (qdeclared_constructor_mults Hdc).
      unfold ctor_field_is_prop.
      rewrite <- Hdc.(qdc_args_forget).
      rewrite <- (qctx_mults_rev_subst_instance u qcdecl.(qcstr_args)), <- Hmults.
      rewrite <- (qctx_is_prop_rev_subst_instance u qcdecl.(qcstr_args)), <- Hprops.
      exact (erase_ctor_fields_enoccur Hfield_inst).
    - (* qtype_Case *)
      destruct (Sort.is_propositional p.(qpsort)) eqn:Hps; [reflexivity |].
      rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdi.(qdi_pcuic)).
      destruct Hside as [_ [_ [Hcons [_ [_ [_ [_ [Hindinst [_ [_ [_ Hps_eq]]]]]]]]]]].
      rewrite Hps_eq in Hps.
      assert (Hbrs_no :
        forallb (fun b : nat * eterm => enoccur (fst b + k) (snd b))
          (List.map (fun b : qbranch qterm => (#|b.(qb_ctx)|, qerase Σ Μ b.(qb_body))) brs) = true).
      { destruct Hbrs as [_ Hbrs_all].
        unfold qptm, qpredctx in Hbrs_all.
        clear -IH Hbrs_all Hps Hnth Hprop.
        induction Hbrs_all as [| i qcd br qcds brs' [Heq [_ [Hbody Hty_b]]] _ IHrest]; cbn; [reflexivity |].
        apply Bool.andb_true_iff. split; [| exact IHrest].
        eapply IH; [exact Hbody | exact (forget_typing Hty_b) | exact Hps | | exact Hprop].
        rewrite <- (qcase_branch_ctx_length_eq ci mdecl idecl qmdecl qidecl p br
                     (qcase_motive (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p) i qcd Heq).
        rewrite nth_error_app_ge_len. exact Hnth. }
      destruct (Sort.is_propositional idecl.(ind_sort)) eqn:His.
      + destruct brs as [| br [| br2 brs']].
        * reflexivity.
        * cbn in Hbrs_no. rewrite Bool.andb_true_r in Hbrs_no.
          destruct br.(qb_ctx) as [| d ds] eqn:Hctx; cbn in *.
          -- exact Hbrs_no.
          -- rewrite Hctx, Bool.andb_true_r. exact Hbrs_no.
        * cbn in *. exact Hbrs_no.
      + cbn. apply Bool.andb_true_iff. split; [| exact Hbrs_no].
        assert (HwfΓ : wf_local Σ (forget_ctx Γ)) by exact (typing_wf_local (forget_typing Hc)).
        assert (Hind_ty : typing Σ (forget_ctx Γ)
                            (forget (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices)))
                            (tSort (subst_instance_sort p.(qpuinst) idecl.(ind_sort)))).
        { exact (forget_typing (qtype_Ind Σ Μ Γ MZero ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices)
                                  mdecl idecl qmdecl qidecl HwfΓ Hdi Hcons Hindinst)). }
        eapply IH; [exact Hc | exact Hind_ty | rewrite is_propositional_subst_instance; exact His | exact Hnth | exact Hprop].
    - (* qtype_Proj *)
      destruct (mult_eqb (eff_mode fm s) MZero) eqn:He; [reflexivity |].
      cbn [enoccur].
      assert (Hs_np : Sort.is_propositional s = false).
      { destruct (Sort.is_propositional s) eqn:Hp; [rewrite (eff_mode_prop _ _ Hp) in He; discriminate | reflexivity]. }
      assert (Hps_np : Sort.is_propositional pdecl.(proj_sort) = false).
      { pose proof (eq_sort_is_propositional Heqs) as Heq.
        rewrite is_propositional_subst_instance, Hs_np in Heq. exact Heq. }
      pose proof (declared_projection_nonprop_ind_sort wfΣ (qdeclared_projection_pcuic Hdp) Hps_np) as His_np.
      assert (HwfΓ : wf_local Σ (forget_ctx Γ)) by exact (typing_wf_local (forget_typing Hc)).
      assert (Hind_ty : typing Σ (forget_ctx Γ)
                          (forget (qInd p.(proj_ind) u args))
                          (tSort (subst_instance_sort u idecl.(ind_sort)))).
      { pose proof (on_declared_projection (wfΣ := wfΣ) (qdeclared_projection_pcuic Hdp)) as [_ [_ [_ [_ Hprojs_pc]]]].
        pose proof (Hprojs_pc.(on_projs_noidx _ _ _ _ _ _)) as Hni.
        assert (Hqni : qidecl.(qind_indices) = []).
        { pose proof Hdp.(qdp_ctor).(qdc_ind).(qdi_indices_forget) as Hif.
          destruct qidecl.(qind_indices); [reflexivity | cbn in Hif; rewrite <- Hif in Hni; cbn in Hni; lia]. }
        change (tSort (subst_instance_sort u idecl.(ind_sort))) with (forget (qSort (subst_instance_sort u idecl.(ind_sort)))).
        eapply forget_typing.
        eapply (qtype_Ind _ _ _ MZero); [exact HwfΓ | exact Hdp.(qdp_ctor).(qdc_ind) | exact Hinst |].
        unfold qind_telescope. rewrite Hqni. cbn [qsubst_instance_ctx app]. exact Hpars. }
      eapply IH; [exact Hc | exact Hind_ty | rewrite is_propositional_subst_instance; exact His_np | exact Hnth | exact Hprop].
    - (* qtype_Fix *)
      rewrite Hnth0.
      destruct (Sort.is_propositional decl0.(qdef_sort)) eqn:Hdecl; [reflexivity |].
      cbn [enoccur]. rewrite length_map.
      assert (Hfix_len : #|qfix_context mfix| = #|mfix|) by apply qfix_context_length.
      assert (Hnth_fix : nth_error (qfix_context mfix ++ Γ) (#|mfix| + k) = Some decl).
      { rewrite <- Hfix_len, nth_error_app_ge_len. exact Hnth. }
      clear -IH Hbodies Hnth_fix Hprop.
      revert Hbodies Hnth_fix. generalize (#|mfix| + k) as kk. generalize (qfix_context mfix) as fctx.
      intros fctx kk Hbodies Hnth_fix.
      induction Hbodies as [| d ds [Hb [Hty_d _]] _ IHb]; cbn; [reflexivity |].
      apply Bool.andb_true_iff. split; [| exact IHb].
      destruct (Sort.is_propositional d.(qdef_sort)) eqn:Hds; [reflexivity |].
      eapply IH; [exact Hb | exact (forget_typing Hty_d) | exact Hds | exact Hnth_fix | exact Hprop].
    - (* qtype_Conv *)
      pose proof (conv_typing (Σ := Σ) wfΣ _ _ _ _ (forget_qconv Hconv)) as [HfA HfB].
      cbn [forget] in HfA, HfB.
      pose proof (Hspu _ _ _ _ HfB HsT_ty) as Heq_p.
      rewrite HsT_np in Heq_p.
      exact (IH _ _ _ _ Ht s HfA Heq_p k decl Hnth Hprop).
    - (* qtype_Up *) reflexivity.
    - (* qtype_Raise *)
      assert (Hup : typing Σ (forget_ctx Γ) (tUp s s' (forget A)) (tSort s')).
      { apply type_Up; [exact (forget_typing HA) | exact Hs' | exact Hleq]. }
      cbn [forget] in HsT_ty.
      pose proof (Hspu _ _ _ _ Hup HsT_ty) as Heq_p.
      rewrite HsT_np in Heq_p.
      rewrite <- (leq_sort_is_propositional Hleq) in Heq_p.
      exact (IH _ _ _ _ Ht s (forget_typing HA) Heq_p k decl Hnth Hprop).
    - (* qtype_Lower *)
      pose proof (forget_typing HA) as HAf.
      pose proof (Hspu _ _ _ _ HAf HsT_ty) as Heq_p.
      rewrite HsT_np in Heq_p.
      rewrite (leq_sort_is_propositional Hleq) in Heq_p.
      assert (Hup : typing Σ (forget_ctx Γ) (forget (qUp s s' A)) (tSort s')).
      { cbn [forget]. apply type_Up; [exact HAf | exact Hs' | exact Hleq]. }
      exact (IH _ _ _ _ Ht s' Hup Heq_p k decl Hnth Hprop).
  Qed.

  (** ** Helper Lemmas for Erasure Simulation *)

  Lemma qerase_qmkApps_eq_head Σ Μ f1 f2 args :
    qerase Σ Μ f1 = qerase Σ Μ f2 ->
    qerase Σ Μ (qmkApps f1 args) = qerase Σ Μ (qmkApps f2 args).
  Proof.
    revert f1 f2.
    induction args as [| a args' IH]; intros f1 f2 Heq; cbn; [exact Heq |].
    apply IH. cbn [qerase]. rewrite Heq. reflexivity.
  Qed.

  Lemma qerase_qmkApps_has_prop_cod Σ Μ f1 f2 args :
    Exists (fun a => Sort.is_propositional a.(qaa_scod) = true) args ->
    qerase Σ Μ (qmkApps f1 args) = qerase Σ Μ (qmkApps f2 args).
  Proof.
    revert f1 f2.
    induction args as [| a args' IH]; intros f1 f2 Hex; inversion Hex as [? ? Ha | ? ? Hrest]; subst; cbn.
    - apply qerase_qmkApps_eq_head. cbn [qerase]. rewrite Ha. reflexivity.
    - apply IH. exact Hrest.
  Qed.

  Lemma Forall_or_Exists_prop_cod (args : list qapp_annot) :
    Forall (fun a => Sort.is_propositional a.(qaa_scod) = false) args +
    Exists (fun a => Sort.is_propositional a.(qaa_scod) = true) args.
  Proof.
    induction args as [| a args' [Hall | Hex]].
    - left. constructor.
    - destruct (Sort.is_propositional a.(qaa_scod)) eqn:Ha.
      + right. left. exact Ha.
      + left. constructor; [exact Ha | exact Hall].
    - right. right. exact Hex.
  Qed.

  Lemma qtyping_qmkApps_peel_nonprop {Σ Μ Γ σ h args T} :
    Forall (fun a => Sort.is_propositional a.(qaa_scod) = false) args ->
    qtyping Σ Μ Γ σ (qmkApps h args) T ->
    { T_h : qterm & qtyping Σ Μ Γ σ h T_h }.
  Proof.
    revert h T.
    induction args as [| a args' IH]; intros h T Hall Hty; cbn in *.
    - exists T. exact Hty.
    - pose proof (Forall_inv Hall) as Ha.
      pose proof (Forall_inv_tail Hall) as Hrest.
      destruct (IH _ _ Hrest Hty) as [T1 Happ].
      destruct (qtype_App_inv Happ) as [_ [_ [_ [Hf _]]]].
      rewrite (eff_mode_type σ _ Ha) in Hf.
      eexists _. exact Hf.
  Qed.

  Lemma qcase_branch_context_mults_no_lets {ind qmdecl qcdecl p br} :
    qcontext_no_lets qmdecl.(qind_params) = true ->
    qcontext_no_lets qcdecl.(qcstr_args) = true ->
    qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ind qmdecl qcdecl) ->
    List.map qd_mult (qcase_branch_context ind qmdecl p (qforget_types br.(qb_ctx)) qcdecl) =
    List.rev (qctx_assumption_mults qcdecl.(qcstr_args)).
  Proof.
    intros Hnl_p Hnl_a Heq.
    unfold qcase_branch_context, qcase_branch_context_gen, qpre_case_branch_context_gen,
           qcstr_branch_context, qinst_case_context.
    rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p).
    assert (Hmap2 : forall nas Δ, #|nas| = #|Δ| ->
      List.map qd_mult (map2 qset_binder_name nas Δ) = List.map qd_mult Δ).
    { intros nas. induction nas as [| na nas' IHn]; intros [| d Δ'] Hl; cbn in *; try lia; try reflexivity.
      f_equal. apply IHn; lia. }
    assert (Hsub : forall s k Δ, List.map qd_mult (qsubst_ctx s k Δ) = List.map qd_mult Δ).
    { intros s k Δ. induction Δ as [| d Δ' IHd]; cbn; [reflexivity | f_equal; exact IHd]. }
    rewrite Hmap2.
    - rewrite Hsub. unfold qsubst_instance_ctx. rewrite map_map.
      assert (Hinst : List.map (fun x => (qsubst_instance_decl p.(qpuinst) x).(qd_mult)) qcdecl.(qcstr_args) =
                      List.map qd_mult qcdecl.(qcstr_args)).
      { apply map_ext. intro x. reflexivity. }
      rewrite Hinst.
      unfold qctx_assumption_mults. rewrite List.rev_involutive.
      clear -Hnl_a.
      induction qcdecl.(qcstr_args) as [| [n0 r0 s0 [b0|] t0] l IHl]; cbn in *; [reflexivity | discriminate |].
      f_equal. exact (IHl Hnl_a).
    - unfold qforget_types. rewrite length_map, qsubst_ctx_length, qsubst_instance_ctx_length.
      pose proof (qeq_context_upto_names_length Heq) as Hl.
      unfold qcstr_branch_context in Hl. rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p) in Hl. exact Hl.
  Qed.

  Lemma qcase_branch_context_sorts_no_lets {ind qmdecl cdecl qcdecl p br} :
    forget_ctx qcdecl.(qcstr_args) = cdecl.(cstr_args) ->
    qcontext_no_lets qmdecl.(qind_params) = true ->
    qcontext_no_lets qcdecl.(qcstr_args) = true ->
    qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ind qmdecl qcdecl) ->
    List.map (fun d => Sort.is_propositional d.(qd_sort))
      (qcase_branch_context ind qmdecl p (qforget_types br.(qb_ctx)) qcdecl) =
    List.rev (ctor_field_is_prop cdecl).
  Proof.
    intros Hforg Hnl_p Hnl_a Heq.
    unfold qcase_branch_context, qcase_branch_context_gen, qpre_case_branch_context_gen,
           qcstr_branch_context, qinst_case_context.
    rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p).
    assert (Hmap2 : forall nas Δ, #|nas| = #|Δ| ->
      List.map (fun d => Sort.is_propositional d.(qd_sort)) (map2 qset_binder_name nas Δ) =
      List.map (fun d => Sort.is_propositional d.(qd_sort)) Δ).
    { intros nas. induction nas as [| na nas' IHn]; intros [| d Δ'] Hl; cbn in *; try lia; try reflexivity.
      f_equal. apply IHn; lia. }
    assert (Hsub : forall s k Δ,
      List.map (fun d => Sort.is_propositional d.(qd_sort)) (qsubst_ctx s k Δ) =
      List.map (fun d => Sort.is_propositional d.(qd_sort)) Δ).
    { intros s k Δ. induction Δ as [| d Δ' IHd]; cbn; [reflexivity | f_equal; exact IHd]. }
    rewrite Hmap2.
    - rewrite Hsub. unfold qsubst_instance_ctx. rewrite map_map.
      assert (Hinst : List.map (fun x => Sort.is_propositional (qsubst_instance_decl p.(qpuinst) x).(qd_sort)) qcdecl.(qcstr_args) =
                      List.map (fun x => Sort.is_propositional x.(qd_sort)) qcdecl.(qcstr_args)).
      { apply map_ext. intro x. cbn. apply is_propositional_subst_instance. }
      rewrite Hinst.
      unfold ctor_field_is_prop. rewrite <- Hforg.
      clear -Hnl_a.
      induction qcdecl.(qcstr_args) as [| [n0 r0 s0 [b0|] t0] l IHl]; cbn in *; [reflexivity | discriminate |].
      unfold forget_ctx in IHl |- *. cbn [List.map List.rev].
      rewrite filter_app, map_app, List.rev_app_distr. cbn. f_equal. exact (IHl Hnl_a).
    - unfold qforget_types. rewrite length_map, qsubst_ctx_length, qsubst_instance_ctx_length.
      pose proof (qeq_context_upto_names_length Heq) as Hl.
      unfold qcstr_branch_context in Hl. rewrite (qexpand_lets_ctx_no_lets _ _ Hnl_p) in Hl. exact Hl.
  Qed.

  (** ** Crown Jewel 2: Witness-Free Single-Step & Multi-Step Erasure Simulation *)

  Theorem qerase_qred1_sim {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ t t' T} :
    wf_qenv Σ Μ ->
    SortPropUnique Σ ->
    qtyping Σ Μ Γ MMany t T ->
    qred1 Σ Μ t t' ->
    ered_star Σ Μ (qerase Σ Μ t) (qerase Σ Μ t').
  Proof.
    intros HwfM Hspu Hty Hred.
    pose proof (wf_declarations_NoDup wfΣ) as Hnd.
    revert Γ T Hty.
    induction Hred; intros Γ T0 Hty.
    - (* qred_beta *)
      destruct (qtype_App_inv Hty) as [HA [Hrel [HB [Hlam [Hu _]]]]].
      rewrite (eff_mode_type MMany sB e) in Hlam.
      destruct (qtype_Lambda_inv Hlam) as [_ [_ [_ [Hbody _]]]].
      rewrite (eff_mode_type MMany sB e) in Hbody.
      destruct (Sort.is_propositional sA) eqn:HsA.
      + (* Propositional domain: qerase passes eBox, ignored by qtyping_erase_no_prop_var! *)
        apply ered_star_single.
        cbn [qerase]. rewrite e, (eff_mode_prop ρ sA HsA). cbn.
        unfold qsubst1. rewrite qerase_qsubst. cbn.
        change (esubst [qerase Σ Μ u] 0 (qerase Σ Μ body)) with (esubst1 (qerase Σ Μ u) 0 (qerase Σ Μ body)).
        rewrite (enoccur_esubst_irrel (qerase Σ Μ body) 0 (qerase Σ Μ u) eBox).
        * apply eredf_beta.
        * eapply (qtyping_erase_no_prop_var HwfM Hspu Hbody (forget_typing HB) e 0 (qvass na ρ sA A));
            [reflexivity | exact HsA].
      + destruct ρ.
        * apply ered_star_single, ered1_to_ered1_full.
          eapply qerase_beta_sim_zero; [exact Hnd | exact e | exact HsA | exact Hbody].
        * apply ered_star_single, ered1_to_ered1_full.
          apply qerase_beta_sim_many; [exact e | exact HsA].
    - (* qred_zeta *)
      destruct (qtype_LetIn_inv Hty) as [HB [Hrel [Hb [HT_s [Hbody _]]]]].
      rewrite (eff_mode_type MMany sT e) in Hbody.
      destruct (Sort.is_propositional sB) eqn:HsB.
      + apply ered_star_single.
        cbn [qerase]. rewrite e, (eff_mode_prop ρ sB HsB). cbn.
        unfold qsubst1. rewrite qerase_qsubst. cbn.
        change (esubst [qerase Σ Μ b] 0 (qerase Σ Μ body)) with (esubst1 (qerase Σ Μ b) 0 (qerase Σ Μ body)).
        rewrite (enoccur_esubst_irrel (qerase Σ Μ body) 0 (qerase Σ Μ b) eBox).
        * apply eredf_zeta.
        * eapply (qtyping_erase_no_prop_var HwfM Hspu Hbody (forget_typing HT_s) e 0 (qvdef na ρ sB b B));
            [reflexivity | exact HsB].
      + destruct ρ.
        * apply ered_star_single, ered1_to_ered1_full.
          eapply qerase_zeta_sim_zero; [exact Hnd | exact HsB | exact e | exact Hbody].
        * apply ered_star_single, ered1_to_ered1_full.
          apply qerase_zeta_sim_many; [exact HsB | exact e].
    - (* qred_delta *)
      destruct (qtype_Const_inv_chain Hty) as [decl' [qT [_ [Hdecl' [_ [_ [_ [Hml _]]]]]]]].
      pose proof (declared_constant_inj_nodup Hnd d Hdecl') as <-.
      unfold eff_mode in Hml. rewrite is_propositional_subst_instance, e1 in Hml.
      assert (Hm_many : qenv_const_mult Μ cst = MMany).
      { destruct (qenv_const_mult Μ cst); [cbn in Hml; discriminate | reflexivity]. }
      apply ered_star_single, ered1_to_ered1_full.
      apply qerase_delta_sim; [exact Hm_many | exact e1 | exact e0].
    - (* qred_proj *)
      destruct (QTTMetatheory.qtype_Proj_inv Hty)
        as [md' [id' [cd' [pd' [qmd' [qid' [qcd' [qpd' [Hdp' [_ [Hfm [Hml [Hc [_ [_ [_ [Heqs _]]]]]]]]]]]]]]]]].
      destruct (qdeclared_projection_inj Hnd q Hdp') as [<- [<- [<- [<- [<- [<- [<- <-]]]]]]].
      rewrite (eff_mode_type MMany s e1) in Hml, Hc.
      assert (Hfm_many : fm = MMany) by (destruct fm; [discriminate | reflexivity]).
      subst fm.
      assert (Hpsort_np : Sort.is_propositional pdecl.(proj_sort) = false).
      { pose proof (eq_sort_is_propositional Heqs) as Heq.
        rewrite is_propositional_subst_instance, e1 in Heq. exact Heq. }
      pose proof (declared_projection_nonprop_ind_sort wfΣ (qdeclared_projection_pcuic q) Hpsort_np) as Hisort_np.
      pose proof (wf_ind_npars wfΣ q.(qdp_ctor).(qdc_ind).(qdi_pcuic)) as Hnpars_eq.
      pose proof q.(qdp_npars) as Hnpars_p.
      assert (Hskip_arg : nth_error (skipn (context_assumptions mdecl.(ind_params)) args) p.(proj_arg) = Some arg).
      { rewrite nth_error_skipn, <- Hnpars_eq, Hnpars_p. exact e3. }
      (* Get field mult = MMany and field is_prop = false at p.(proj_arg) *)
      pose proof (on_declared_projection (wfΣ := wfΣ) (qdeclared_projection_pcuic q)) as [_ [Hon_pc [Hparg_lt _]]].
      assert (Hlen_qargs : #|qcdecl.(qcstr_args)| = context_assumptions cdecl.(cstr_args)).
      { pose proof (forget_qcontext_assumptions qcdecl.(qcstr_args)) as Ha_f.
        rewrite q.(qdp_ctor).(qdc_args_forget) in Ha_f.
        rewrite Ha_f, (qcontext_no_lets_assumptions _ e0). reflexivity. }
      set (idx_p := #|qcdecl.(qcstr_args)| - S p.(proj_arg)).
      destruct (nth_error qcdecl.(qcstr_args) idx_p) as [qdp|] eqn:Hnth_qdp;
        [| exfalso; apply nth_error_None in Hnth_qdp; lia].
      pose proof q.(qdp_on_proj) as Hon_qp.
      unfold qon_projection in Hon_qp.
      rewrite (qsmash_context_no_lets_rev [] (qcdecl.(qcstr_args) ++ qmdecl.(qind_params))
                 ltac:(rewrite qcontext_no_lets_app, e0, e; reflexivity)) in Hon_qp.
      cbn [app] in Hon_qp.
      rewrite (qcontext_no_lets_assumptions _ e0) in Hon_qp.
      rewrite nth_error_app1 in Hon_qp by lia.
      fold idx_p in Hon_qp. rewrite Hnth_qdp in Hon_qp.
      pose proof Hon_qp.(qon_proj_mult) as Hmult_eq.
      assert (Hmult_nth : nth_error (qenv_ctor_mults Μ p.(proj_ind) 0) p.(proj_arg) = Some MMany).
      { rewrite (qdeclared_constructor_mults q.(qdp_ctor)).
        unfold qctx_assumption_mults.
        assert (Hfilt_id :
          List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) qcdecl.(qcstr_args) =
          qcdecl.(qcstr_args)).
        { clear -e0. induction qcdecl.(qcstr_args) as [| [n0 r0 s0 [b0|] t0] l IHl]; cbn in *; [reflexivity | discriminate |].
          f_equal. exact (IHl e0). }
        rewrite Hfilt_id.
        rewrite nth_error_rev_idx by (rewrite length_map; lia).
        rewrite length_map. replace (#|qcdecl.(qcstr_args)| - 1 - p.(proj_arg)) with idx_p by lia.
        rewrite nth_error_map, Hnth_qdp. cbn. congruence. }
      assert (Hprop_nth : nth_error (ctor_field_is_prop cdecl) p.(proj_arg) = Some false).
      { assert (Hrev_eq :
          List.rev (ctor_field_is_prop cdecl) =
          List.map (fun d => Sort.is_propositional d.(qd_sort)) qcdecl.(qcstr_args)).
        { unfold ctor_field_is_prop. rewrite <- q.(qdp_ctor).(qdc_args_forget).
          clear -e0. induction qcdecl.(qcstr_args) as [| [n0 r0 s0 [b0|] t0] l IHl]; cbn in *; [reflexivity | discriminate |].
          unfold forget_ctx in IHl |- *. cbn [List.map List.rev].
          rewrite filter_app, map_app, List.rev_app_distr. cbn. f_equal. exact (IHl e0). }
        assert (Hsp_eq : qdp.(qd_sort) = pdecl.(proj_sort)).
        { unfold on_projection in Hon_pc.
          pose proof (forget_qsmash_context [] (qcdecl.(qcstr_args) ++ qmdecl.(qind_params))) as Hfsm.
          rewrite forget_ctx_app, q.(qdp_ctor).(qdc_args_forget), q.(qdp_ctor).(qdc_ind).(qdi_params_forget) in Hfsm.
          cbn [forget_ctx List.map] in Hfsm. rewrite <- Hfsm in Hon_pc.
          rewrite (qsmash_context_no_lets_rev [] (qcdecl.(qcstr_args) ++ qmdecl.(qind_params))
                     ltac:(rewrite qcontext_no_lets_app, e0, e; reflexivity)) in Hon_pc.
          cbn [app] in Hon_pc. unfold forget_ctx in Hon_pc.
          rewrite nth_error_map, <- Hlen_qargs, nth_error_app1 in Hon_pc by lia.
          fold idx_p in Hon_pc. rewrite Hnth_qdp in Hon_pc. cbn [option_map] in Hon_pc.
          destruct Hon_pc as [_ _ Hps_eq _]. symmetry. exact Hps_eq. }
        rewrite <- List.rev_involutive with (l := ctor_field_is_prop cdecl), Hrev_eq.
        rewrite nth_error_rev_idx by (rewrite length_map; lia).
        rewrite length_map. replace (#|qcdecl.(qcstr_args)| - 1 - p.(proj_arg)) with idx_p by lia.
        rewrite nth_error_map, Hnth_qdp. cbn. rewrite Hsp_eq, Hpsort_np. reflexivity. }
      apply ered_star_single, ered1_to_ered1_full.
      rewrite Hfm_many.
      eapply qerase_proj_sim;
        [exact Hnd | exact q.(qdp_ctor).(qdc_ind).(qdi_pcuic) | reflexivity
        | exact Hisort_np | exact e1 | exact q.(qdp_ctor).(qdc_cdecl)
        | exact Hskip_arg | exact Hmult_nth | exact Hprop_nth].
    - (* qred_iota_type *)
      destruct (qtype_Case_inv Hty)
        as [indices [ps [md' [id' [qmd' [qid' [Hdi' [_ [Hc [Hside [Hbrs _]]]]]]]]]]].
      destruct (qdeclared_inductive_inj Hnd q.(qdc_ind) Hdi') as [<- [<- [<- <-]]].
      destruct Hside as [Hnpars [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hps_eq]]]]]]]]]]].
      subst ps.
      rewrite (eff_mode_type MMany _ e2) in Hc, Hbrs.
      assert (His_u : Sort.is_propositional (subst_instance_sort p.(qpuinst) idecl.(ind_sort)) = false).
      { rewrite is_propositional_subst_instance. exact e3. }
      rewrite (eff_mode_type MMany _ His_u) in Hc.
      destruct (qtype_Construct_inv Hc)
        as [md2 [id2 [cd2 [qmd2 [qid2 [qcd2 [_ [Hdc2 [_ [Hargs_inst _]]]]]]]]]].
      destruct (qdeclared_constructor_inj Hnd q Hdc2) as [<- [<- [<- [<- [<- <-]]]]].
      destruct Hbrs as [_ Hbrs_all].
      pose proof (All2i_nth_error_both Hbrs_all q.(qdc_qcdecl) e) as [Heq_bctx [_ [Hbody Hty_b]]].
      rewrite Nat.add_0_l in Hbody, Hty_b.
      assert (Hnl_cargs : qcontext_no_lets qcdecl.(qcstr_args) = true).
      { pose proof (qeq_context_upto_names_no_lets Heq_bctx) as Hn1.
        rewrite e1 in Hn1. unfold qcstr_branch_context in Hn1.
        rewrite (qexpand_lets_ctx_no_lets _ _ e0) in Hn1. symmetry. exact Hn1. }
      pose proof (wf_ind_npars wfΣ q.(qdc_ind).(qdi_pcuic)) as Hnpars_eq.
      set (qbrctx := (qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br
                        (qcase_motive (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p)
                        k qcdecl).1) in *.
      assert (Hqbr_len : #|qbrctx| = #|br.(qb_ctx)|).
      { exact (qcase_branch_ctx_length_eq ci mdecl idecl qmdecl qidecl p br
                 (qcase_motive (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p)
                 k qcdecl Heq_bctx). }
      assert (Hskip_len : #|skipn ci.(ci_npar) args| = #|br.(qb_ctx)|).
      { rewrite length_skipn.
        pose proof (qctx_inst_length Hargs_inst) as Hl.
        rewrite qcontext_assumptions_rev in Hl. unfold qcstr_telescope in Hl.
        rewrite qcontext_assumptions_app, !qcontext_assumptions_qsubst_instance_ctx in Hl.
        pose proof (forget_qcontext_assumptions qmdecl.(qind_params)) as Hpf.
        rewrite q.(qdc_ind).(qdi_params_forget) in Hpf.
        pose proof (qeq_context_upto_names_length Heq_bctx) as Hbl.
        unfold qcstr_branch_context in Hbl. rewrite (qexpand_lets_ctx_no_lets _ _ e0) in Hbl.
        rewrite (qcontext_no_lets_assumptions _ Hnl_cargs) in Hl. lia. }
      apply ered_star_single.
      eapply qerase_case_iota_sim;
        [exact Hnd | exact q.(qdc_ind).(qdi_pcuic) | exact q.(qdc_cdecl) | exact e | exact e1
        | rewrite <- Hnpars, Hnpars_eq; reflexivity
        | exact e2 | exact e3 | exact Hbody | exact Hqbr_len | exact Hskip_len
        | rewrite (qdeclared_constructor_mults q); exact (qcase_branch_context_mults_no_lets e0 Hnl_cargs Heq_bctx)
        | exact (qcase_branch_context_sorts_no_lets q.(qdc_args_forget) e0 Hnl_cargs Heq_bctx)
        |].
      intros j d Hd Hdsort.
      eapply (qtyping_erase_no_prop_var HwfM Hspu Hbody (forget_typing Hty_b) e2 j d).
      + rewrite nth_error_app1 by (apply nth_error_Some; rewrite Hd; discriminate). exact Hd.
      + exact Hdsort.
    - (* qred_iota_transp *)
      rewrite (qerase_transp_zero_steps Σ Μ ci p _ br mdecl idecl Hnd q.(qdc_ind).(qdi_pcuic) e0 e1 e3).
      rewrite (qiota_red_no_lets ci.(ci_npar) p args br ltac:(rewrite e3; reflexivity)).
      destruct (qtype_Case_inv Hty)
        as [indices [ps [md' [id' [qmd' [qid' [Hdi' [_ [Hc [Hside [Hbrs _]]]]]]]]]]].
      destruct (qdeclared_inductive_inj Hnd q.(qdc_ind) Hdi') as [<- [<- [<- <-]]].
      destruct Hside as [Hnpars _].
      destruct (qtype_Construct_inv Hc)
        as [md2 [id2 [cd2 [qmd2 [qid2 [qcd2 [_ [Hdc2 [_ [Hargs_inst _]]]]]]]]]].
      destruct (qdeclared_constructor_inj Hnd q Hdc2) as [<- [<- [<- [<- [<- <-]]]]].
      destruct Hbrs as [_ Hbrs_all].
      pose proof (All2i_nth_error_both Hbrs_all q.(qdc_qcdecl) (k := 0) (y := br) eq_refl) as [Heq_bctx _].
      assert (Hcargs_nil : qcdecl.(qcstr_args) = []).
      { pose proof (qeq_context_upto_names_length Heq_bctx) as Hl.
        rewrite e3 in Hl. unfold qcstr_branch_context in Hl.
        rewrite (qexpand_lets_ctx_no_lets _ _ e) in Hl.
        destruct qcdecl.(qcstr_args); [reflexivity | cbn in Hl; lia]. }
      assert (Hskip_nil : skipn ci.(ci_npar) args = []).
      { apply skipn_all2.
        pose proof (qctx_inst_length Hargs_inst) as Hl.
        rewrite qcontext_assumptions_rev in Hl. unfold qcstr_telescope in Hl.
        rewrite qcontext_assumptions_app, !qcontext_assumptions_qsubst_instance_ctx, Hcargs_nil in Hl.
        cbn [qcontext_assumptions] in Hl.
        pose proof (wf_ind_npars wfΣ q.(qdc_ind).(qdi_pcuic)) as Hnp.
        pose proof (forget_qcontext_assumptions qmdecl.(qind_params)) as Hpf.
        rewrite q.(qdc_ind).(qdi_params_forget) in Hpf. lia. }
      rewrite Hskip_nil. cbn [List.rev]. unfold qsubst0. rewrite qsubst_empty.
      apply ered_star_refl.
    - (* qred_fix *)
      destruct (Forall_or_Exists_prop_cod args) as [Hall_cod | Hex_cod].
      + destruct (qtyping_qmkApps_peel_nonprop Hall_cod Hty) as [T_fix Hfix_ty].
        destruct (qtype_Fix_inv Hfix_ty) as [decl' [_ [_ [Hnth' [_ [Hbodies _]]]]]].
        rewrite e in Hnth'. injection Hnth' as <-.
        destruct (nth_error_all e Hbodies) as [Hbd_d [Hty_d _]].
        rewrite (eff_mode_type MMany _ e0) in Hbd_d.
        rewrite (eff_mode_type MMany _ e0) in Hbd_d.
        apply ered_star_single.
        eapply qerase_fix_sim_mixed;
          [exact Hnd | exact e | exact e0 | exact n | | exact e1 | exact Hall_cod
          | exact e2 | exact e3 | exact e4 | exact e5 | exact d0 | exact e6].
        intros j d_j Hnj Hdj_prop.
        assert (Hj_lt : j < #|mfix|) by (apply nth_error_Some; rewrite Hnj; discriminate).
        assert (Hnth_fctx : nth_error (qfix_context mfix ++ Γ) (#|mfix| - 1 - j) =
                            Some (qvass d_j.(qdef_name) MMany d_j.(qdef_sort) (qlift j 0 d_j.(qdef_type)))).
        { rewrite nth_error_app1 by (rewrite qfix_context_length; lia).
          unfold qfix_context.
          rewrite nth_error_rev_idx by (rewrite mapi_length; lia).
          rewrite mapi_length.
          replace (#|mfix| - 1 - (#|mfix| - 1 - j)) with j by lia.
          unfold mapi. rewrite nth_error_mapi_rec, Hnj. cbn. rewrite Nat.add_0_r. reflexivity. }
        eapply (qtyping_erase_no_prop_var HwfM Hspu Hbd_d (forget_typing Hty_d) e0
                  (#|mfix| - 1 - j) _ Hnth_fctx).
        exact Hdj_prop.
      + rewrite (qerase_qmkApps_has_prop_cod Σ Μ (qFix mfix idx) fn args Hex_cod).
        apply ered_star_refl.
    - (* qred_app_l *)
      cbn [qerase].
      destruct (Sort.is_propositional sB) eqn:HsB; [apply ered_star_refl |].
      destruct (qtype_App_inv Hty) as [_ [_ [_ [Hf _]]]].
      rewrite (eff_mode_type MMany sB HsB) in Hf.
      apply ered_star_app_l. exact (IHHred _ _ Hf).
    - (* qred_app_r *)
      cbn [qerase].
      destruct (Sort.is_propositional sB) eqn:HsB; [apply ered_star_refl |].
      destruct (mult_eqb (eff_mode ρ sA) MZero) eqn:He; [apply ered_star_refl |].
      destruct (qtype_App_inv Hty) as [_ [_ [_ [_ [Hu _]]]]].
      rewrite (eff_mode_type MMany sB HsB), mult_mul_many_l in Hu.
      assert (Hu_many : eff_mode ρ sA = MMany) by (destruct (eff_mode ρ sA); [discriminate | reflexivity]).
      rewrite Hu_many in Hu.
      apply ered_star_app_r. exact (IHHred _ _ Hu).
    - (* qred_let_v *)
      cbn [qerase].
      destruct (Sort.is_propositional sT) eqn:HsT; [apply ered_star_refl |].
      destruct (mult_eqb (eff_mode ρ sB) MZero) eqn:He; [apply ered_star_refl |].
      destruct (qtype_LetIn_inv Hty) as [_ [_ [Hb _]]].
      rewrite (eff_mode_type MMany sT HsT), mult_mul_many_l in Hb.
      assert (Hb_many : eff_mode ρ sB = MMany) by (destruct (eff_mode ρ sB); [discriminate | reflexivity]).
      rewrite Hb_many in Hb.
      apply ered_star_let_v. exact (IHHred _ _ Hb).
    - (* qred_case_c *)
      cbn [qerase].
      destruct (Sort.is_propositional p.(qpsort)) eqn:Hps; [apply ered_star_refl |].
      destruct (qtype_Case_inv Hty)
        as [indices [ps [mdecl [idecl [qmdecl [qidecl [Hdi [_ [Hc [Hside _]]]]]]]]]].
      destruct Hside as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hps_eq]]]]]]]]]]].
      subst ps.
      rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdi.(qdi_pcuic)).
      destruct (Sort.is_propositional idecl.(ind_sort)) eqn:His; [apply ered_star_refl |].
      rewrite (eff_mode_type MMany _ Hps) in Hc.
      rewrite (eff_mode_type MMany _ ltac:(rewrite is_propositional_subst_instance; exact His)) in Hc.
      apply ered_star_case_c. exact (IHHred _ _ Hc).
    - (* qred_proj_c *)
      cbn [qerase].
      destruct (mult_eqb (eff_mode fm s) MZero) eqn:He; [apply ered_star_refl |].
      destruct (QTTMetatheory.qtype_Proj_inv Hty)
        as [mdecl [idecl [cdecl [pdecl [qmdecl [qidecl [qcdecl [qpdecl [_ [_ [_ [_ [Hc _]]]]]]]]]]]]].
      assert (Hs_np : Sort.is_propositional s = false).
      { destruct (Sort.is_propositional s) eqn:Hs; [rewrite (eff_mode_prop _ _ Hs) in He; discriminate | reflexivity]. }
      rewrite (eff_mode_type MMany s Hs_np) in Hc.
      apply ered_star_proj_c. exact (IHHred _ _ Hc).
  Qed.

  Theorem qerase_qred_star_sim {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ t t' T} :
    wf_qenv_full Σ Μ ->
    SortPropUnique Σ ->
    qtyping Σ Μ Γ MMany t T ->
    qred_star Σ Μ t t' ->
    ered_star Σ Μ (qerase Σ Μ t) (qerase Σ Μ t').
  Proof.
    intros Hwf Hspu Hty Hstar.
    induction Hstar as [t | t1 t2 t3 Hstep _ IH].
    - apply ered_star_refl.
    - pose proof (qerase_qred1_sim (fst Hwf) Hspu Hty Hstep) as H12.
      pose proof (qred1_subject_reduction Hwf Hspu Hty Hstep) as Hty2.
      exact (ered_star_trans _ _ _ _ _ H12 (IH Hty2)).
  Qed.

  (** ** [SortPropUnique]-Free Data Fragment Erasure Simulation *)

  Theorem qerase_qred1_data_sim {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ t t' T} :
    wf_qenv Σ Μ ->
    qtyping Σ Μ Γ MMany t T ->
    qred1_data Σ Μ t t' ->
    ered_star Σ Μ (qerase Σ Μ t) (qerase Σ Μ t').
  Proof.
    intros HwfM Hty Hred.
    pose proof (wf_declarations_NoDup wfΣ) as Hnd.
    revert Γ T Hty.
    induction Hred; intros Γ T0 Hty.
    - (* qred_data_beta *)
      destruct (qtype_App_inv Hty) as [_ [_ [_ [Hlam _]]]].
      rewrite (eff_mode_type MMany sB e0) in Hlam.
      destruct (qtype_Lambda_inv Hlam) as [_ [_ [_ [Hbody _]]]].
      rewrite (eff_mode_type MMany sB e0) in Hbody.
      destruct ρ; apply ered_star_single, ered1_to_ered1_full.
      + eapply qerase_beta_sim_zero; [exact Hnd | exact e0 | exact e | exact Hbody].
      + apply qerase_beta_sim_many; [exact e0 | exact e].
    - (* qred_data_zeta *)
      destruct (qtype_LetIn_inv Hty) as [_ [_ [_ [_ [Hbody _]]]]].
      rewrite (eff_mode_type MMany sT e0) in Hbody.
      destruct ρ; apply ered_star_single, ered1_to_ered1_full.
      + eapply qerase_zeta_sim_zero; [exact Hnd | exact e | exact e0 | exact Hbody].
      + apply qerase_zeta_sim_many; [exact e | exact e0].
    - (* qred_data_delta *)
      destruct (qtype_Const_inv_chain Hty) as [decl' [qT [_ [Hdecl' [_ [_ [_ [Hml _]]]]]]]].
      pose proof (declared_constant_inj_nodup Hnd d Hdecl') as <-.
      unfold eff_mode in Hml. rewrite is_propositional_subst_instance, e1 in Hml.
      assert (Hm_many : qenv_const_mult Μ cst = MMany).
      { destruct (qenv_const_mult Μ cst); [cbn in Hml; discriminate | reflexivity]. }
      apply ered_star_single, ered1_to_ered1_full.
      apply qerase_delta_sim; [exact Hm_many | exact e1 | exact e0].
    - (* qred_data_proj *)
      destruct (QTTMetatheory.qtype_Proj_inv Hty)
        as [md' [id' [cd' [pd' [qmd' [qid' [qcd' [qpd' [Hdp' [_ [Hfm [Hml [Hc [_ [_ [_ [Heqs _]]]]]]]]]]]]]]]]].
      destruct (qdeclared_projection_inj Hnd q Hdp') as [<- [<- [<- [<- [<- [<- [<- <-]]]]]]].
      rewrite (eff_mode_type MMany s e1) in Hml, Hc.
      assert (Hfm_many : fm = MMany) by (destruct fm; [discriminate | reflexivity]).
      subst fm.
      assert (Hpsort_np : Sort.is_propositional pdecl.(proj_sort) = false).
      { pose proof (eq_sort_is_propositional Heqs) as Heq.
        rewrite is_propositional_subst_instance, e1 in Heq. exact Heq. }
      pose proof (declared_projection_nonprop_ind_sort wfΣ (qdeclared_projection_pcuic q) Hpsort_np) as Hisort_np.
      pose proof (wf_ind_npars wfΣ q.(qdp_ctor).(qdc_ind).(qdi_pcuic)) as Hnpars_eq.
      assert (Hskip_arg : nth_error (skipn (context_assumptions mdecl.(ind_params)) args) p.(proj_arg) = Some arg).
      { rewrite nth_error_skipn, <- Hnpars_eq, q.(qdp_npars). exact e3. }
      pose proof (on_declared_projection (wfΣ := wfΣ) (qdeclared_projection_pcuic q)) as [_ [Hon_pc [Hparg_lt _]]].
      assert (Hlen_qargs : #|qcdecl.(qcstr_args)| = context_assumptions cdecl.(cstr_args)).
      { pose proof (forget_qcontext_assumptions qcdecl.(qcstr_args)) as Ha_f.
        rewrite q.(qdp_ctor).(qdc_args_forget) in Ha_f.
        rewrite Ha_f, (qcontext_no_lets_assumptions _ e0). reflexivity. }
      set (idx_p := #|qcdecl.(qcstr_args)| - S p.(proj_arg)).
      destruct (nth_error qcdecl.(qcstr_args) idx_p) as [qdp|] eqn:Hnth_qdp;
        [| exfalso; apply nth_error_None in Hnth_qdp; lia].
      pose proof q.(qdp_on_proj) as Hon_qp.
      unfold qon_projection in Hon_qp.
      rewrite (qsmash_context_no_lets_rev [] (qcdecl.(qcstr_args) ++ qmdecl.(qind_params))
                 ltac:(rewrite qcontext_no_lets_app, e0, e; reflexivity)) in Hon_qp.
      cbn [app] in Hon_qp.
      rewrite (qcontext_no_lets_assumptions _ e0) in Hon_qp.
      rewrite nth_error_app1 in Hon_qp by lia.
      fold idx_p in Hon_qp. rewrite Hnth_qdp in Hon_qp.
      pose proof Hon_qp.(qon_proj_mult) as Hmult_eq.
      assert (Hmult_nth : nth_error (qenv_ctor_mults Μ p.(proj_ind) 0) p.(proj_arg) = Some MMany).
      { rewrite (qdeclared_constructor_mults q.(qdp_ctor)).
        unfold qctx_assumption_mults.
        assert (Hfilt_id :
          List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) qcdecl.(qcstr_args) =
          qcdecl.(qcstr_args)).
        { clear -e0. induction qcdecl.(qcstr_args) as [| [n0 r0 s0 [b0|] t0] l IHl]; cbn in *; [reflexivity | discriminate |].
          f_equal. exact (IHl e0). }
        rewrite Hfilt_id.
        rewrite nth_error_rev_idx by (rewrite length_map; lia).
        rewrite length_map. replace (#|qcdecl.(qcstr_args)| - 1 - p.(proj_arg)) with idx_p by lia.
        rewrite nth_error_map, Hnth_qdp. cbn. congruence. }
      assert (Hprop_nth : nth_error (ctor_field_is_prop cdecl) p.(proj_arg) = Some false).
      { assert (Hrev_eq :
          List.rev (ctor_field_is_prop cdecl) =
          List.map (fun d => Sort.is_propositional d.(qd_sort)) qcdecl.(qcstr_args)).
        { unfold ctor_field_is_prop. rewrite <- q.(qdp_ctor).(qdc_args_forget).
          clear -e0. induction qcdecl.(qcstr_args) as [| [n0 r0 s0 [b0|] t0] l IHl]; cbn in *; [reflexivity | discriminate |].
          unfold forget_ctx in IHl |- *. cbn [List.map List.rev].
          rewrite filter_app, map_app, List.rev_app_distr. cbn. f_equal. exact (IHl e0). }
        assert (Hsp_eq : qdp.(qd_sort) = pdecl.(proj_sort)).
        { unfold on_projection in Hon_pc.
          pose proof (forget_qsmash_context [] (qcdecl.(qcstr_args) ++ qmdecl.(qind_params))) as Hfsm.
          rewrite forget_ctx_app, q.(qdp_ctor).(qdc_args_forget), q.(qdp_ctor).(qdc_ind).(qdi_params_forget) in Hfsm.
          cbn [forget_ctx List.map] in Hfsm. rewrite <- Hfsm in Hon_pc.
          rewrite (qsmash_context_no_lets_rev [] (qcdecl.(qcstr_args) ++ qmdecl.(qind_params))
                     ltac:(rewrite qcontext_no_lets_app, e0, e; reflexivity)) in Hon_pc.
          cbn [app] in Hon_pc. unfold forget_ctx in Hon_pc.
          rewrite nth_error_map, <- Hlen_qargs, nth_error_app1 in Hon_pc by lia.
          fold idx_p in Hon_pc. rewrite Hnth_qdp in Hon_pc. cbn [option_map] in Hon_pc.
          destruct Hon_pc as [_ _ Hps_eq _]. symmetry. exact Hps_eq. }
        rewrite <- List.rev_involutive with (l := ctor_field_is_prop cdecl), Hrev_eq.
        rewrite nth_error_rev_idx by (rewrite length_map; lia).
        rewrite length_map. replace (#|qcdecl.(qcstr_args)| - 1 - p.(proj_arg)) with idx_p by lia.
        rewrite nth_error_map, Hnth_qdp. cbn. rewrite Hsp_eq, Hpsort_np. reflexivity. }
      apply ered_star_single, ered1_to_ered1_full.
      rewrite Hfm_many.
      eapply qerase_proj_sim;
        [exact Hnd | exact q.(qdp_ctor).(qdc_ind).(qdi_pcuic) | reflexivity
        | exact Hisort_np | exact e1 | exact q.(qdp_ctor).(qdc_cdecl)
        | exact Hskip_arg | exact Hmult_nth | exact Hprop_nth].
    - (* qred_data_iota_type *)
      destruct (qtype_Case_inv Hty)
        as [indices [ps [md' [id' [qmd' [qid' [Hdi' [_ [Hc [Hside [Hbrs _]]]]]]]]]]].
      destruct (qdeclared_inductive_inj Hnd q.(qdc_ind) Hdi') as [<- [<- [<- <-]]].
      destruct Hside as [Hnpars [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hps_eq]]]]]]]]]]].
      subst ps.
      rewrite (eff_mode_type MMany _ e2) in Hc, Hbrs.
      assert (His_u : Sort.is_propositional (subst_instance_sort p.(qpuinst) idecl.(ind_sort)) = false).
      { rewrite is_propositional_subst_instance. exact e3. }
      rewrite (eff_mode_type MMany _ His_u) in Hc.
      destruct (qtype_Construct_inv Hc)
        as [md2 [id2 [cd2 [qmd2 [qid2 [qcd2 [_ [Hdc2 [_ [Hargs_inst _]]]]]]]]]].
      destruct (qdeclared_constructor_inj Hnd q Hdc2) as [<- [<- [<- [<- [<- <-]]]]].
      destruct Hbrs as [_ Hbrs_all].
      pose proof (All2i_nth_error_both Hbrs_all q.(qdc_qcdecl) e) as [Heq_bctx [_ [Hbody _]]].
      rewrite Nat.add_0_l in Hbody.
      assert (Hnl_cargs : qcontext_no_lets qcdecl.(qcstr_args) = true).
      { pose proof (qeq_context_upto_names_no_lets Heq_bctx) as Hn1.
        rewrite e1 in Hn1. unfold qcstr_branch_context in Hn1.
        rewrite (qexpand_lets_ctx_no_lets _ _ e0) in Hn1. symmetry. exact Hn1. }
      pose proof (wf_ind_npars wfΣ q.(qdc_ind).(qdi_pcuic)) as Hnpars_eq.
      set (qbrctx := (qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br
                        (qcase_motive (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p)
                        k qcdecl).1) in *.
      assert (Hqbr_len : #|qbrctx| = #|br.(qb_ctx)|).
      { exact (qcase_branch_ctx_length_eq ci mdecl idecl qmdecl qidecl p br
                 (qcase_motive (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p)
                 k qcdecl Heq_bctx). }
      assert (Hskip_len : #|skipn ci.(ci_npar) args| = #|br.(qb_ctx)|).
      { rewrite length_skipn.
        pose proof (qctx_inst_length Hargs_inst) as Hl.
        rewrite qcontext_assumptions_rev in Hl. unfold qcstr_telescope in Hl.
        rewrite qcontext_assumptions_app, !qcontext_assumptions_qsubst_instance_ctx in Hl.
        pose proof (forget_qcontext_assumptions qmdecl.(qind_params)) as Hpf.
        rewrite q.(qdc_ind).(qdi_params_forget) in Hpf.
        pose proof (qeq_context_upto_names_length Heq_bctx) as Hbl.
        unfold qcstr_branch_context in Hbl. rewrite (qexpand_lets_ctx_no_lets _ _ e0) in Hbl.
        rewrite (qcontext_no_lets_assumptions _ Hnl_cargs) in Hl. lia. }
      apply ered_star_single.
      eapply qerase_case_iota_sim_type_fields;
        [exact Hnd | exact q.(qdc_ind).(qdi_pcuic) | exact q.(qdc_cdecl) | exact e | exact e1
        | rewrite <- Hnpars, Hnpars_eq; reflexivity
        | exact e2 | exact e3 | exact Hbody | exact Hqbr_len | exact Hskip_len
        | rewrite (qdeclared_constructor_mults q); exact (qcase_branch_context_mults_no_lets e0 Hnl_cargs Heq_bctx)
        | exact (qcase_branch_context_sorts_no_lets q.(qdc_args_forget) e0 Hnl_cargs Heq_bctx)
        | exact f].
    - (* qred_data_iota_transp *)
      rewrite (qerase_transp_zero_steps Σ Μ ci p _ br mdecl idecl Hnd q.(qdc_ind).(qdi_pcuic) e0 e1 e3).
      rewrite (qiota_red_no_lets ci.(ci_npar) p args br ltac:(rewrite e3; reflexivity)).
      destruct (qtype_Case_inv Hty)
        as [indices [ps [md' [id' [qmd' [qid' [Hdi' [_ [Hc [Hside [Hbrs _]]]]]]]]]]].
      destruct (qdeclared_inductive_inj Hnd q.(qdc_ind) Hdi') as [<- [<- [<- <-]]].
      destruct Hside as [Hnpars _].
      destruct (qtype_Construct_inv Hc)
        as [md2 [id2 [cd2 [qmd2 [qid2 [qcd2 [_ [Hdc2 [_ [Hargs_inst _]]]]]]]]]].
      destruct (qdeclared_constructor_inj Hnd q Hdc2) as [<- [<- [<- [<- [<- <-]]]]].
      destruct Hbrs as [_ Hbrs_all].
      pose proof (All2i_nth_error_both Hbrs_all q.(qdc_qcdecl) (k := 0) (y := br) eq_refl) as [Heq_bctx _].
      assert (Hcargs_nil : qcdecl.(qcstr_args) = []).
      { pose proof (qeq_context_upto_names_length Heq_bctx) as Hl.
        rewrite e3 in Hl. unfold qcstr_branch_context in Hl.
        rewrite (qexpand_lets_ctx_no_lets _ _ e) in Hl.
        destruct qcdecl.(qcstr_args); [reflexivity | cbn in Hl; lia]. }
      assert (Hskip_nil : skipn ci.(ci_npar) args = []).
      { apply skipn_all2.
        pose proof (qctx_inst_length Hargs_inst) as Hl.
        rewrite qcontext_assumptions_rev in Hl. unfold qcstr_telescope in Hl.
        rewrite qcontext_assumptions_app, !qcontext_assumptions_qsubst_instance_ctx, Hcargs_nil in Hl.
        cbn [qcontext_assumptions] in Hl.
        pose proof (wf_ind_npars wfΣ q.(qdc_ind).(qdi_pcuic)) as Hnp.
        pose proof (forget_qcontext_assumptions qmdecl.(qind_params)) as Hpf.
        rewrite q.(qdc_ind).(qdi_params_forget) in Hpf. lia. }
      rewrite Hskip_nil. cbn [List.rev]. unfold qsubst0. rewrite qsubst_empty.
      apply ered_star_refl.
    - (* qred_data_fix *)
      destruct (Forall_or_Exists_prop_cod args) as [Hall_cod | Hex_cod].
      + apply ered_star_single.
        eapply qerase_fix_sim;
          [exact Hnd | exact e | exact f | exact n | exact e0 | exact Hall_cod
          | exact e1 | exact e2 | exact e3 | exact e4 | exact d0 | exact e5].
      + rewrite (qerase_qmkApps_has_prop_cod Σ Μ (qFix mfix idx) fn args Hex_cod).
        apply ered_star_refl.
    - (* qred_data_app_l *)
      cbn [qerase].
      destruct (Sort.is_propositional sB) eqn:HsB; [apply ered_star_refl |].
      destruct (qtype_App_inv Hty) as [_ [_ [_ [Hf _]]]].
      rewrite (eff_mode_type MMany sB HsB) in Hf.
      apply ered_star_app_l. exact (IHHred _ _ Hf).
    - (* qred_data_app_r *)
      cbn [qerase].
      destruct (Sort.is_propositional sB) eqn:HsB; [apply ered_star_refl |].
      destruct (mult_eqb (eff_mode ρ sA) MZero) eqn:He; [apply ered_star_refl |].
      destruct (qtype_App_inv Hty) as [_ [_ [_ [_ [Hu _]]]]].
      rewrite (eff_mode_type MMany sB HsB), mult_mul_many_l in Hu.
      assert (Hu_many : eff_mode ρ sA = MMany) by (destruct (eff_mode ρ sA); [discriminate | reflexivity]).
      rewrite Hu_many in Hu.
      apply ered_star_app_r. exact (IHHred _ _ Hu).
    - (* qred_data_let_v *)
      cbn [qerase].
      destruct (Sort.is_propositional sT) eqn:HsT; [apply ered_star_refl |].
      destruct (mult_eqb (eff_mode ρ sB) MZero) eqn:He; [apply ered_star_refl |].
      destruct (qtype_LetIn_inv Hty) as [_ [_ [Hb _]]].
      rewrite (eff_mode_type MMany sT HsT), mult_mul_many_l in Hb.
      assert (Hb_many : eff_mode ρ sB = MMany) by (destruct (eff_mode ρ sB); [discriminate | reflexivity]).
      rewrite Hb_many in Hb.
      apply ered_star_let_v. exact (IHHred _ _ Hb).
    - (* qred_data_case_c *)
      cbn [qerase].
      destruct (Sort.is_propositional p.(qpsort)) eqn:Hps; [apply ered_star_refl |].
      destruct (qtype_Case_inv Hty)
        as [indices [ps [mdecl [idecl [qmdecl [qidecl [Hdi [_ [Hc [Hside _]]]]]]]]]].
      destruct Hside as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hps_eq]]]]]]]]]]].
      subst ps.
      rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdi.(qdi_pcuic)).
      destruct (Sort.is_propositional idecl.(ind_sort)) eqn:His; [apply ered_star_refl |].
      rewrite (eff_mode_type MMany _ Hps) in Hc.
      rewrite (eff_mode_type MMany _ ltac:(rewrite is_propositional_subst_instance; exact His)) in Hc.
      apply ered_star_case_c. exact (IHHred _ _ Hc).
    - (* qred_data_proj_c *)
      cbn [qerase].
      destruct (mult_eqb (eff_mode fm s) MZero) eqn:He; [apply ered_star_refl |].
      destruct (QTTMetatheory.qtype_Proj_inv Hty)
        as [mdecl [idecl [cdecl [pdecl [qmdecl [qidecl [qcdecl [qpdecl [_ [_ [_ [_ [Hc _]]]]]]]]]]]]].
      assert (Hs_np : Sort.is_propositional s = false).
      { destruct (Sort.is_propositional s) eqn:Hs; [rewrite (eff_mode_prop _ _ Hs) in He; discriminate | reflexivity]. }
      rewrite (eff_mode_type MMany s Hs_np) in Hc.
      apply ered_star_proj_c. exact (IHHred _ _ Hc).
  Qed.

  Theorem qerase_qred_star_data_sim {Σ : global_env_ext} {wfΣ : wf Σ.1} {Μ Γ t t' T} :
    wf_qenv_full Σ Μ ->
    qtyping Σ Μ Γ MMany t T ->
    qred_star_data Σ Μ t t' ->
    ered_star Σ Μ (qerase Σ Μ t) (qerase Σ Μ t').
  Proof.
    intros Hwf Hty Hstar.
    induction Hstar as [t | t1 t2 t3 Hstep _ IH].
    - apply ered_star_refl.
    - pose proof (qerase_qred1_data_sim (fst Hwf) Hty Hstep) as H12.
      pose proof (qred1_data_subject_reduction Hwf Hty Hstep) as Hty2.
      exact (ered_star_trans _ _ _ _ _ H12 (IH Hty2)).
  Qed.

End ErasureSimulation.

(* ========================================================================= *)
(** * Section 6: Audit 1 Regression Theorems, Closed-[Nat] Adequacy &        *)
(**   No-[eBox], Computable Evaluator [eeval], & Positive Data-[iota] Test   *)
(* ========================================================================= *)

Section Audit1Regressions.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

  (** ** Regression 1: No Stuck Multiplicity Mismatch ([no_stuck_mult_mismatch])

      Rules out Audit 1's stuck [@0]-application of an [@ω]-lambda: if a
      beta-redex [qApp na ρ ... (qLambda na' ρ' ... body) u] is well-typed in
      QTT, the application and lambda multiplicities MUST agree ([ρ = ρ']). *)
  Theorem no_stuck_mult_mismatch {Σ : global_env_ext} {Μ Γ σ na na' ρ ρ' sA sB sA' sB' A B A' B' body u T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    SortRelevanceUnique Σ ->
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B (qLambda na' ρ' sA' sB' A' B' body) u) T ->
    ρ = ρ'.
  Proof.
    intros wfΣ wfM Hsru Hty.
    destruct (qtype_App_inv Hty) as [_ [_ [_ [Hlam _]]]].
    pose proof (proj1 (qconv_sound_mutual wfΣ wfM Hsru) _ _ _ _ _ _ _ _ _ _ Hlam) as Hj.
    unfold merase in Hj. cbn in Hj.
    destruct (mjoin_mProd_inv _ _ _ _ _ _ _ _ _ _ _ Hj) as [Hρ _].
    symmetry. exact Hρ.
  Qed.

  (** ** Regression 2: No Record Projection Multiplicity Laundering ([no_proj_mult_laundering]) *)

  Lemma qtyping_qProj_mjoin {Σ : global_env_ext} {Μ Γ σ p u args fm s c T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    SortRelevanceUnique Σ ->
    qtyping Σ Μ Γ σ (qProj p u args fm s c) T ->
    { mdecl & { idecl & { cdecl & { pdecl &
    { qmdecl & { qidecl & { qcdecl & { qpdecl &
      qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ×
      Box (mjoin (qdelta Σ Μ)
             (merase Σ Μ (env_of_ctx Σ Μ Γ)
                (qsubst0 (c :: List.rev args) (qsubst_instance u qpdecl.(qproj_type))))
             (merase Σ Μ (env_of_ctx Σ Μ Γ) T)) } } } } } } } }.
  Proof.
    intros wfΣ wfM Hsru H.
    pose proof (delta_closed_qdelta wfΣ wfM) as Hdc.
    remember (qProj p u args fm s c) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - clear IH. injection Heq as <- <- <- <- <- <-.
      exists mdecl, idecl, cdecl, pdecl, qmdecl, qidecl, qcdecl, qpdecl.
      split; [assumption | constructor; apply mjoin_refl].
    - destruct (IH _ _ _ _ H Heq) as [md [id [cd [pd [qmd [qid [qcd [qpd [Hdp [Hj]]]]]]]]]].
      exists md, id, cd, pd, qmd, qid, qcd, qpd.
      split; [exact Hdp | constructor; eapply mjoin_trans; [exact Hdc | exact Hj | exact (qconv_sound wfΣ wfM Hsru q)]].
    - destruct (IH _ _ _ _ H Heq) as [md [id [cd [pd [qmd [qid [qcd [qpd [Hdp [Hj]]]]]]]]]].
      exists md, id, cd, pd, qmd, qid, qcd, qpd.
      split; [exact Hdp | constructor; unfold merase; cbn; exact Hj].
    - destruct (IH _ _ _ _ H Heq) as [md [id [cd [pd [qmd [qid [qcd [qpd [Hdp [Hj]]]]]]]]]].
      exists md, id, cd, pd, qmd, qid, qcd, qpd.
      split; [exact Hdp | constructor; unfold merase in Hj; cbn in Hj; exact Hj].
  Qed.

  (** If a record projection [p] has declared field type [(@ω x : A) -> B], then
      projecting [p] can NEVER be typed at an [@0] Pi type [(@0 x : A') -> B']. *)
  Theorem no_proj_mult_laundering
    {Σ : global_env_ext} {Μ Γ σ p u s c mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl
     na na' sA sB sA' sB' A B A' B'} :
    wf Σ ->
    wf_qenv Σ Μ ->
    SortRelevanceUnique Σ ->
    qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
    qpdecl.(qproj_type) = qProd na MMany sA sB A B ->
    qtyping Σ Μ Γ σ (qProj p u [] MMany s c) (qProd na' MZero sA' sB' A' B') ->
    False.
  Proof.
    intros wfΣ wfM Hsru Hdp Hptype Hty.
    destruct (qtyping_qProj_mjoin wfΣ wfM Hsru Hty)
      as [md' [id' [cd' [pd' [qmd' [qid' [qcd' [qpd' [Hdp' [Hj]]]]]]]]]].
    destruct (qdeclared_projection_inj (wf_declarations_NoDup wfΣ) Hdp Hdp')
      as [<- [<- [<- [<- [<- [<- [<- <-]]]]]]].
    rewrite Hptype in Hj.
    cbn [qsubst_instance qsubst0 qsubst] in Hj.
    unfold merase in Hj; cbn in Hj.
    destruct (mjoin_mProd_inv _ _ _ _ _ _ _ _ _ _ _ Hj) as [Hρ _].
    discriminate.
  Qed.

End Audit1Regressions.

Section Audit1RegressionsPropFlags.
  Local Existing Instance prop_checker_flags.
  Context {gc : GuardChecker}
          {positivity_criterion : PositivityCriterion}
          {positivity_stable : PositivityStable}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

  Theorem no_stuck_mult_mismatch_prop
    {Σ : global_env_ext} {Μ Γ σ na na' ρ ρ' sA sB sA' sB' A B A' B' body u T} :
    wf Σ ->
    wf_qenv Σ Μ ->
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B (qLambda na' ρ' sA' sB' A' B' body) u) T ->
    ρ = ρ'.
  Proof.
    intros wfΣ wfM.
    exact (no_stuck_mult_mismatch wfΣ wfM (sort_relevance_unique_prop Σ wfΣ)).
  Qed.

  Theorem no_proj_mult_laundering_prop
    {Σ : global_env_ext} {Μ Γ σ p u s c mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl
     na na' sA sB sA' sB' A B A' B'} :
    wf Σ ->
    wf_qenv Σ Μ ->
    qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
    qpdecl.(qproj_type) = qProd na MMany sA sB A B ->
    qtyping Σ Μ Γ σ (qProj p u [] MMany s c) (qProd na' MZero sA' sB' A' B') ->
    False.
  Proof.
    intros wfΣ wfM.
    exact (no_proj_mult_laundering wfΣ wfM (sort_relevance_unique_prop Σ wfΣ)).
  Qed.

End Audit1RegressionsPropFlags.

(* ========================================================================= *)
(** ** Closed-[Nat] Evaluation Adequacy, No-[eBox], & Computable Evaluator   *)
(* ========================================================================= *)

Fixpoint qnat_of_nat (nat_ind : inductive) (n : nat) : qterm :=
  match n with
  | 0 => qConstruct nat_ind 0 [] []
  | S n' => qConstruct nat_ind 1 [] [qnat_of_nat nat_ind n']
  end.

Fixpoint enat_of_nat (nat_ind : inductive) (n : nat) : eterm :=
  match n with
  | 0 => eConstruct nat_ind 0 []
  | S n' => eConstruct nat_ind 1 [enat_of_nat nat_ind n']
  end.

Fixpoint is_qnat_val (nat_ind : inductive) (t : qterm) : bool :=
  match t with
  | qConstruct ind 0 [] [] => eqb ind nat_ind
  | qConstruct ind 1 [] [t'] => eqb ind nat_ind && is_qnat_val nat_ind t'
  | _ => false
  end.

Lemma is_qnat_val_spec nat_ind v :
  is_qnat_val nat_ind v = true ->
  { n : nat & v = qnat_of_nat nat_ind n }.
Proof.
  induction v using qterm_rect_all; intros H; cbn in H; try discriminate.
  match goal with
  | |- context[qConstruct ?ind ?k ?ui ?args] =>
      destruct k as [| [| k']]; try discriminate;
      destruct ui; try discriminate;
      destruct args as [| a [| a2 args']]; try discriminate;
      [apply eqb_eq in H; subst ind; exists 0; reflexivity
      | apply Bool.andb_true_iff in H as [Hind Ha];
        apply eqb_eq in Hind; subst ind;
        inversion X as [| ? ? IHa _]; subst;
        destruct (IHa Ha) as [n Hn];
        exists (S n); cbn; rewrite Hn; reflexivity]
  end.
Qed.

Lemma enat_of_nat_neq_eBox nat_ind n :
  enat_of_nat nat_ind n <> eBox.
Proof.
  destruct n; discriminate.
Qed.

Lemma emkApps_neq_eConstruct f args ind k cargs :
  f <> eConstruct ind k cargs ->
  (args <> [] \/ f <> eConstruct ind k cargs) ->
  emkApps f args <> eConstruct ind k cargs.
Proof.
  revert f. induction args as [| a args' IH]; intros f Hf _.
  - cbn. exact Hf.
  - cbn. apply IH; [discriminate | right; discriminate].
Qed.

Lemma enat_of_nat_normal Σ Μ nat_ind n :
  forall e', ~ ered1_full Σ Μ (enat_of_nat nat_ind n) e'.
Proof.
  intros e' H.
  destruct n; cbn in H; inversion H;
    match goal with
    | Heq : emkApps (eFix _ _) _ = eConstruct _ _ _ |- _ =>
        eapply emkApps_neq_eConstruct; [| | exact Heq]; [discriminate | right; discriminate]
    end.
Qed.

Lemma qerase_qnat_of_nat Σ Μ nat_ind nat_mdecl nat_idecl c_O c_S n :
  NoDup (List.map fst Σ.1.(declarations)) ->
  declared_inductive Σ.1 nat_ind nat_mdecl nat_idecl ->
  context_assumptions nat_mdecl.(ind_params) = 0 ->
  Sort.is_propositional nat_idecl.(ind_sort) = false ->
  nth_error nat_idecl.(ind_ctors) 0 = Some c_O ->
  nth_error nat_idecl.(ind_ctors) 1 = Some c_S ->
  ctor_field_is_prop c_S = [false] ->
  qenv_ctor_mults Μ nat_ind 1 = [MMany] ->
  qerase Σ Μ (qnat_of_nat nat_ind n) = enat_of_nat nat_ind n.
Proof.
  intros Hnd Hdecl Hnp Hns HcO HcS HfS HmS.
  induction n as [| n' IH]; cbn [qnat_of_nat enat_of_nat qerase].
  - rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdecl), Hns, HcO, Hnp.
    cbn [List.map skipn]. destruct (qenv_ctor_mults Μ nat_ind 0); reflexivity.
  - rewrite (lookup_ind_info_declared _ _ _ _ Hnd Hdecl), Hns, HcS, Hnp, HmS, HfS.
    cbn [List.map skipn mask_ctor_fields]. rewrite IH. reflexivity.
Qed.

Section NatAdequacy.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

  (** ** Closed-[Nat] Evaluation Adequacy & No-[eBox] ([qtt_nat_eval_adequacy]) *)
  Theorem qtt_nat_eval_adequacy {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ nat_ind nat_mdecl nat_idecl c_O c_S t v} :
    wf_qenv_full Σ Μ ->
    SortPropUnique Σ ->
    declared_inductive Σ.1 nat_ind nat_mdecl nat_idecl ->
    context_assumptions nat_mdecl.(ind_params) = 0 ->
    Sort.is_propositional nat_idecl.(ind_sort) = false ->
    nth_error nat_idecl.(ind_ctors) 0 = Some c_O ->
    nth_error nat_idecl.(ind_ctors) 1 = Some c_S ->
    ctor_field_is_prop c_S = [false] ->
    qenv_ctor_mults Μ nat_ind 1 = [MMany] ->
    qtyping Σ Μ [] MMany t (qInd nat_ind [] []) ->
    qred_star Σ Μ t v ->
    is_qnat_val nat_ind v = true ->
    { n : nat &
      ((v = qnat_of_nat nat_ind n) ×
       qconv Σ Μ [] t (qnat_of_nat nat_ind n) (qInd nat_ind [] []) ×
       Box (ered_star Σ Μ (qerase Σ Μ t) (enat_of_nat nat_ind n) /\
            enat_of_nat nat_ind n <> eBox /\
            (forall e', ~ ered1_full Σ Μ (enat_of_nat nat_ind n) e')))%type }.
  Proof.
    intros Hwf Hspu Hdecl Hnp Hns HcO HcS HfS HmS Hty Hstar Hval.
    destruct (is_qnat_val_spec nat_ind v Hval) as [n Hv]. subst v.
    pose proof (qred_star_to_qconv Hwf Hspu (qtyping_mode_mono (mult_le_zero_l _) Hty) Hstar) as Hconv.
    pose proof (qerase_qred_star_sim Hwf Hspu Hty Hstar) as Hered.
    rewrite (qerase_qnat_of_nat Σ Μ nat_ind nat_mdecl nat_idecl c_O c_S n
               (wf_declarations_NoDup wfΣ) Hdecl Hnp Hns HcO HcS HfS HmS) in Hered.
    exists n.
    split; [reflexivity | split; [exact Hconv | constructor]].
    repeat split; [exact Hered | apply enat_of_nat_neq_eBox | apply enat_of_nat_normal].
  Qed.

  (** Audit 1 §6 propositional-equality witness corollary: when [Eq] + [Eq_refl]
      are declared on [Nat], the closed program [t] is provably equal to its
      canonical numeral [qnat_of_nat nat_ind n] inside QTT at mode [MZero]! *)
  Corollary qtt_nat_eval_adequacy_eq {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ nat_ind nat_mdecl nat_idecl c_O c_S
     eq_ind eq_u eq_mdecl eq_idecl eq_cdecl eq_qmdecl eq_qidecl eq_qcdecl t v} :
    wf_qenv_full Σ Μ ->
    SortPropUnique Σ ->
    declared_inductive Σ.1 nat_ind nat_mdecl nat_idecl ->
    context_assumptions nat_mdecl.(ind_params) = 0 ->
    Sort.is_propositional nat_idecl.(ind_sort) = false ->
    nth_error nat_idecl.(ind_ctors) 0 = Some c_O ->
    nth_error nat_idecl.(ind_ctors) 1 = Some c_S ->
    ctor_field_is_prop c_S = [false] ->
    qenv_ctor_mults Μ nat_ind 1 = [MMany] ->
    qdeclared_constructor Σ Μ (eq_ind, 0) eq_mdecl eq_idecl eq_cdecl eq_qmdecl eq_qidecl eq_qcdecl ->
    consistent_instance_ext Σ eq_mdecl.(ind_universes) eq_u ->
    (forall x,
       qtyping Σ Μ [] MZero x (qInd nat_ind [] []) ->
       qctx_inst (fun m Γ' a T => qtyping Σ Μ Γ' m a T) [] MZero [qInd nat_ind [] []; x]
         (List.rev (qcstr_telescope eq_ind eq_qmdecl eq_qcdecl eq_u)) ×
       (qcstr_node_type eq_ind eq_qmdecl eq_qcdecl eq_u [qInd nat_ind [] []; x] =
        qInd eq_ind eq_u [qInd nat_ind [] []; x; x])) ->
    (forall x y,
       qtyping Σ Μ [] MZero x (qInd nat_ind [] []) ->
       qtyping Σ Μ [] MZero y (qInd nat_ind [] []) ->
       qtyping Σ Μ [] MZero (qInd eq_ind eq_u [qInd nat_ind [] []; x; y])
         (qSort (subst_instance_sort eq_u eq_idecl.(ind_sort))) ×
       (qconv Σ Μ [] x y (qInd nat_ind [] []) ->
        qconv Σ Μ [] (qInd eq_ind eq_u [qInd nat_ind [] []; y; y])
                     (qInd eq_ind eq_u [qInd nat_ind [] []; x; y])
                     (qSort (subst_instance_sort eq_u eq_idecl.(ind_sort))))) ->
    qtyping Σ Μ [] MMany t (qInd nat_ind [] []) ->
    qred_star Σ Μ t v ->
    is_qnat_val nat_ind v = true ->
    { n : nat &
      ((v = qnat_of_nat nat_ind n) ×
       { p : qterm & qtyping Σ Μ [] MZero p (qInd eq_ind eq_u [qInd nat_ind [] []; t; qnat_of_nat nat_ind n]) } ×
       Box (ered_star Σ Μ (qerase Σ Μ t) (enat_of_nat nat_ind n) /\
            enat_of_nat nat_ind n <> eBox /\
            (forall e', ~ ered1_full Σ Μ (enat_of_nat nat_ind n) e')))%type }.
  Proof.
    intros Hwf Hspu Hdecl Hnp Hns HcO HcS HfS HmS Hdc_eq Hinst_eq Hrefl_eq Heq_cong Hty Hstar Hval.
    destruct (qtt_nat_eval_adequacy Hwf Hspu Hdecl Hnp Hns HcO HcS HfS HmS Hty Hstar Hval)
      as [n [Hv [Hconv [Hbox]]]].
    subst v.
    pose proof (qred_star_subject_reduction Hwf Hspu Hty Hstar) as Hty_n.
    pose proof (qtyping_mode_mono (mult_le_zero_l _) Hty) as Hty0.
    pose proof (qtyping_mode_mono (mult_le_zero_l _) Hty_n) as Hty_n0.
    destruct (Hrefl_eq (qnat_of_nat nat_ind n) Hty_n0) as [Hinst_n Hnode_n].
    destruct (Heq_cong t (qnat_of_nat nat_ind n) Hty0 Hty_n0) as [Heq_sort Heq_c].
    exists n.
    split; [reflexivity | split; [| constructor; exact Hbox]].
    exists (qConstruct eq_ind 0 eq_u [qInd nat_ind [] []; qnat_of_nat nat_ind n]).
    eapply (qtype_Conv _ _ _ _ _ (qInd eq_ind eq_u [qInd nat_ind [] []; qnat_of_nat nat_ind n; qnat_of_nat nat_ind n])).
    - rewrite <- Hnode_n.
      eapply qtype_Construct; [constructor | exact Hdc_eq | exact Hinst_eq | rewrite eff_mode_zero; exact Hinst_n].
    - exact Heq_sort.
    - exact (Heq_c Hconv).
  Qed.

  (** [SortPropUnique]-free data adequacy corollary for closed [Nat] programs. *)
  Theorem qtt_nat_eval_adequacy_data {Σ : global_env_ext} {wfΣ : wf Σ.1}
    {Μ nat_ind nat_mdecl nat_idecl c_O c_S t v} :
    wf_qenv_full Σ Μ ->
    declared_inductive Σ.1 nat_ind nat_mdecl nat_idecl ->
    context_assumptions nat_mdecl.(ind_params) = 0 ->
    Sort.is_propositional nat_idecl.(ind_sort) = false ->
    nth_error nat_idecl.(ind_ctors) 0 = Some c_O ->
    nth_error nat_idecl.(ind_ctors) 1 = Some c_S ->
    ctor_field_is_prop c_S = [false] ->
    qenv_ctor_mults Μ nat_ind 1 = [MMany] ->
    qtyping Σ Μ [] MMany t (qInd nat_ind [] []) ->
    qred_star_data Σ Μ t v ->
    is_qnat_val nat_ind v = true ->
    { n : nat &
      ((v = qnat_of_nat nat_ind n) ×
       qconv Σ Μ [] t (qnat_of_nat nat_ind n) (qInd nat_ind [] []) ×
       Box (ered_star Σ Μ (qerase Σ Μ t) (enat_of_nat nat_ind n) /\
            enat_of_nat nat_ind n <> eBox /\
            (forall e', ~ ered1_full Σ Μ (enat_of_nat nat_ind n) e')))%type }.
  Proof.
    intros Hwf Hdecl Hnp Hns HcO HcS HfS HmS Hty Hstar Hval.
    destruct (is_qnat_val_spec nat_ind v Hval) as [n Hv]. subst v.
    pose proof (qred_star_data_to_qconv Hwf (qtyping_mode_mono (mult_le_zero_l _) Hty) Hstar) as Hconv.
    pose proof (qerase_qred_star_data_sim Hwf Hty Hstar) as Hered.
    rewrite (qerase_qnat_of_nat Σ Μ nat_ind nat_mdecl nat_idecl c_O c_S n
               (wf_declarations_NoDup wfΣ) Hdecl Hnp Hns HcO HcS HfS HmS) in Hered.
    exists n.
    split; [reflexivity | split; [exact Hconv | constructor]].
    repeat split; [exact Hered | apply enat_of_nat_neq_eBox | apply enat_of_nat_normal].
  Qed.

End NatAdequacy.

(** ** Computable Fuel-Bounded Evaluator ([eeval]) & Soundness ([eeval_sound]) *)

Definition is_eBox (e : eterm) : bool :=
  match e with eBox => true | _ => false end.

Fixpoint edecompose_app_rec (e : eterm) (acc : list eterm) : eterm * list eterm :=
  match e with
  | eApp f u => edecompose_app_rec f (u :: acc)
  | _ => (e, acc)
  end.

Definition edecompose_app (e : eterm) : eterm * list eterm :=
  edecompose_app_rec e [].

Lemma edecompose_app_rec_sound e acc :
  emkApps (fst (edecompose_app_rec e acc)) (snd (edecompose_app_rec e acc)) = emkApps e acc.
Proof.
  revert acc. induction e; intros acc; cbn; try reflexivity.
  rewrite IHe1. reflexivity.
Qed.

Lemma edecompose_app_sound e :
  emkApps (fst (edecompose_app e)) (snd (edecompose_app e)) = e.
Proof.
  exact (edecompose_app_rec_sound e []).
Qed.

Fixpoint find_ctor_arg (args : list eterm) (i : nat) : option nat :=
  match args with
  | [] => None
  | eConstruct _ _ _ :: _ => Some i
  | _ :: args' => find_ctor_arg args' (S i)
  end.

Lemma find_ctor_arg_sound args i n :
  find_ctor_arg args i = Some n ->
  exists ind k cargs, n >= i /\ nth_error args (n - i) = Some (eConstruct ind k cargs).
Proof.
  revert i. induction args as [| a args' IH]; intros i H; cbn in H; [discriminate |].
  destruct a;
    try (destruct (IH (S i) H) as [ind0 [k0 [cargs0 [Hge Hnth]]]];
         exists ind0, k0, cargs0; split; [lia |];
         replace (n - i) with (S (n - S i)) by lia; exact Hnth; fail).
  injection H as <-. eexists _, _, _. split; [lia | rewrite Nat.sub_diag; reflexivity].
Qed.

Fixpoint eeval_step (Σ : global_env_ext) (Μ : qenv) (e : eterm) : option eterm :=
  match e with
  | eApp (eLambda body) arg => Some (esubst1 arg 0 body)
  | eApp f u =>
      match edecompose_app (eApp f u) with
      | (eFix bodies idx, args) =>
          match nth_error bodies idx with
          | Some body =>
              if negb (is_eBox body) then
                match find_ctor_arg args 0 with
                | Some _ => Some (emkApps (esubst (efix_subst bodies) 0 body) args)
                | None =>
                    match eeval_step Σ Μ f with
                    | Some f' => Some (eApp f' u)
                    | None => option_map (eApp f) (eeval_step Σ Μ u)
                    end
                end
              else
                match eeval_step Σ Μ f with
                | Some f' => Some (eApp f' u)
                | None => option_map (eApp f) (eeval_step Σ Μ u)
                end
          | None =>
              match eeval_step Σ Μ f with
              | Some f' => Some (eApp f' u)
              | None => option_map (eApp f) (eeval_step Σ Μ u)
              end
          end
      | _ =>
          match eeval_step Σ Μ f with
          | Some f' => Some (eApp f' u)
          | None => option_map (eApp f) (eeval_step Σ Μ u)
          end
      end
  | eLetIn val body => Some (esubst1 val 0 body)
  | eConst c =>
      if negb (mult_eqb (eff_mode (qenv_const_mult Μ c) (qenv_const_sort Μ c)) MZero) then
        option_map (qerase Σ Μ) (qenv_const_body Μ c)
      else None
  | eCase ind (eConstruct ind' k args) brs =>
      if eqb ind ind' then
        match nth_error brs k with
        | Some (arity, body) =>
            if Nat.eqb arity #|args| then Some (esubst (List.rev args) 0 body) else None
        | None => None
        end
      else None
  | eCase ind c brs =>
      option_map (fun c' => eCase ind c' brs) (eeval_step Σ Μ c)
  | eProj p (eConstruct ind k args) =>
      if eqb p.(proj_ind) ind then nth_error args p.(proj_arg) else None
  | eProj p c =>
      option_map (eProj p) (eeval_step Σ Μ c)
  | _ => None
  end.

Fixpoint eeval (Σ : global_env_ext) (Μ : qenv) (fuel : nat) (e : eterm) : eterm :=
  match fuel with
  | 0 => e
  | S fuel' =>
      match eeval_step Σ Μ e with
      | Some e' => eeval Σ Μ fuel' e'
      | None => e
      end
  end.

Lemma eeval_app_fallback Σ Μ f u e' :
  (forall f', eeval_step Σ Μ f = Some f' -> ered1_full Σ Μ f f') ->
  (forall u', eeval_step Σ Μ u = Some u' -> ered1_full Σ Μ u u') ->
  match eeval_step Σ Μ f with
  | Some f' => Some (eApp f' u)
  | None => option_map (eApp f) (eeval_step Σ Μ u)
  end = Some e' ->
  ered1_full Σ Μ (eApp f u) e'.
Proof.
  intros IHf IHu H.
  destruct (eeval_step Σ Μ f) as [f'|] eqn:Hf.
  - injection H as <-. apply eredf_app_l. exact (IHf _ eq_refl).
  - destruct (eeval_step Σ Μ u) as [u'|] eqn:Hu; cbn in H; [| discriminate].
    injection H as <-. apply eredf_app_r. exact (IHu _ eq_refl).
Qed.

Lemma eeval_step_sound Σ Μ e e' :
  eeval_step Σ Μ e = Some e' ->
  ered1_full Σ Μ e e'.
Proof.
  revert e'.
  induction e as [| n | b IHb | v IHv b IHb | f IHf u IHu | c | ind k args | ind c IHc brs | p c IHc | bodies idx];
    intros e' Hstep; cbn [eeval_step] in Hstep; try discriminate.
  - (* eLetIn *)
    injection Hstep as <-. apply eredf_zeta.
  - (* eApp *)
    destruct f;
      [ exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)
      | exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)
      | injection Hstep as <-; apply eredf_beta
      | exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)
      | | exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)
      | exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)
      | exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)
      | exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)
      | ].
    + (* f = eApp f1 f2 *)
      pose proof (edecompose_app_sound (eApp (eApp f1 f2) u)) as Hds.
      destruct (edecompose_app (eApp (eApp f1 f2) u)) as [hd args] eqn:Hdec.
      cbn [fst snd] in Hds.
      destruct hd as [| | | | | | | | | bodies idx];
        try (exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)).
      destruct (nth_error bodies idx) as [body|] eqn:Hbd;
        [| exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)].
      destruct (is_eBox body) eqn:Hbox; cbn [negb] in Hstep;
        [exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep) |].
      destruct (find_ctor_arg args 0) as [narg|] eqn:Hfc;
        [| exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)].
      injection Hstep as <-.
      destruct (find_ctor_arg_sound args 0 narg Hfc) as [ind [k [cargs [_ Hnth]]]].
      rewrite Nat.sub_0_r in Hnth.
      rewrite <- Hds.
      eapply eredf_fix; [exact Hbd | destruct body; cbn in Hbox; discriminate | exact Hnth].
    + (* f = eFix bodies idx *)
      cbn [edecompose_app edecompose_app_rec] in Hstep.
      destruct (nth_error bodies idx) as [body|] eqn:Hbd;
        [| exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)].
      destruct (is_eBox body) eqn:Hbox; cbn [negb] in Hstep;
        [exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep) |].
      destruct (find_ctor_arg [u] 0) as [narg|] eqn:Hfc;
        [| exact (eeval_app_fallback Σ Μ _ u e' IHf IHu Hstep)].
      injection Hstep as <-.
      destruct (find_ctor_arg_sound [u] 0 narg Hfc) as [ind [k [cargs [_ Hnth]]]].
      rewrite Nat.sub_0_r in Hnth.
      change (eApp (eFix bodies idx) u) with (emkApps (eFix bodies idx) [u]).
      change (eApp (esubst (efix_subst bodies) 0 body) u) with (emkApps (esubst (efix_subst bodies) 0 body) [u]).
      eapply eredf_fix; [exact Hbd | destruct body; cbn in Hbox; discriminate | exact Hnth].
  - (* eConst *)
    destruct (mult_eqb (eff_mode (qenv_const_mult Μ c) (qenv_const_sort Μ c)) MZero) eqn:He; cbn in Hstep; [discriminate |].
    destruct (qenv_const_body Μ c) as [qb|] eqn:Hqb; cbn in Hstep; [| discriminate].
    injection Hstep as <-. eapply eredf_delta; [exact He | exact Hqb].
  - (* eCase *)
    destruct c as [| | | | | | ind' k args | | |];
      try (destruct (eeval_step Σ Μ _) as [c'|] eqn:Hc; cbn in Hstep; [| discriminate];
           injection Hstep as <-; apply eredf_case_c; exact (IHc _ eq_refl)).
    destruct (eqb ind ind') eqn:Heq; [| discriminate].
    apply eqb_eq in Heq. subst ind'.
    destruct (nth_error brs k) as [[arity body]|] eqn:Hbr; [| discriminate].
    destruct (Nat.eqb arity #|args|) eqn:Hlen; [| discriminate].
    apply Nat.eqb_eq in Hlen. injection Hstep as <-.
    eapply eredf_case; [exact Hbr | exact Hlen].
  - (* eProj *)
    destruct c as [| | | | | | ind' k args | | |];
      try (destruct (eeval_step Σ Μ _) as [c'|] eqn:Hc; cbn in Hstep; [| discriminate];
           injection Hstep as <-; apply eredf_proj_c; exact (IHc _ eq_refl)).
    destruct (eqb p.(proj_ind) ind') eqn:Heq; [| discriminate].
    apply eqb_eq in Heq.
    eapply eredf_proj; [exact Heq | exact Hstep].
Qed.

Theorem eeval_sound Σ Μ fuel e :
  ered_star Σ Μ e (eeval Σ Μ fuel e).
Proof.
  revert e. induction fuel as [| fuel' IH]; intros e; cbn [eeval].
  - apply ered_star_refl.
  - destruct (eeval_step Σ Μ e) as [e'|] eqn:Hstep.
    + eapply ered_star_step; [exact (eeval_step_sound Σ Μ e e' Hstep) | apply IH].
    + apply ered_star_refl.
Qed.

(* ========================================================================= *)
(** ** Concrete Positive Data-[iota] Test on [Nat]                           *)
(**    [match S O with | O => O | S n => n end  -->  O]                      *)
(* ========================================================================= *)

Section ConcreteNatIotaTest.
  Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
  Context `{cf : checker_flags} {gc : GuardChecker}
          {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

  Definition test_nat_kn : kername := (MPfile ["QTTTest"], "nat").
  Definition test_nat_ind : inductive := {| inductive_mind := test_nat_kn; inductive_ind := 0 |}.

  Definition test_nat_cO : constructor_body :=
    {| cstr_name := "O";
       cstr_args := [];
       cstr_indices := [];
       cstr_type := tInd test_nat_ind [] [];
       cstr_arity := 0 |}.

  Definition test_nat_cS : constructor_body :=
    {| cstr_name := "S";
       cstr_args := [vass (mkBindAnn (nNamed "n") Relevant) Sort.type0 (tInd test_nat_ind [] [])];
       cstr_indices := [];
       cstr_type := tProd (mkBindAnn (nNamed "n") Relevant) Sort.type0 Sort.type0
                      (tInd test_nat_ind [] []) (tInd test_nat_ind [] []);
       cstr_arity := 1 |}.

  Definition test_nat_idecl : one_inductive_body :=
    {| ind_name := "nat";
       ind_indices := [];
       ind_sort := Sort.type0;
       ind_type := tSort Sort.type0;
       ind_type_sort := Sort.super Sort.type0;
       ind_kelim := Some IntoAny;
       ind_ctors := [test_nat_cO; test_nat_cS];
       ind_projs := [];
       ind_relevance := Relevant |}.

  Definition test_nat_mdecl : mutual_inductive_body :=
    {| ind_finite := Finite;
       ind_npars := 0;
       ind_npars_rec := 0;
       ind_params := [];
       ind_bodies := [test_nat_idecl];
       ind_universes := Monomorphic_ctx;
       ind_variance := None |}.

  Definition test_nat_qcO : qconstructor_body :=
    {| qcstr_args := []; qcstr_indices := [] |}.

  Definition test_nat_qcS : qconstructor_body :=
    {| qcstr_args := [qvass (mkBindAnn (nNamed "n") Relevant) MMany Sort.type0 (qInd test_nat_ind [] [])];
       qcstr_indices := [] |}.

  Definition test_nat_qidecl : qone_inductive_body :=
    {| qind_indices := [];
       qind_ctors := [test_nat_qcO; test_nat_qcS];
       qind_projs := [] |}.

  Definition test_nat_qmdecl : qmutual_inductive_body :=
    {| qind_params := [];
       qind_bodies := [test_nat_qidecl] |}.

  Definition test_nat_Σ : global_env_ext :=
    ({| universes := ContextSet.empty;
        declarations := [(test_nat_kn, InductiveDecl test_nat_mdecl)];
        retroknowledge := Retroknowledge.empty |}, Monomorphic_ctx).

  Definition test_nat_Μ : qenv :=
    {| qenv_const_mult := fun _ => MMany;
       qenv_const_sort := fun _ => Sort.type0;
       qenv_const_type := fun _ => None;
       qenv_const_body := fun _ => None;
       qenv_mind := fun kn => if eqb kn test_nat_kn then Some test_nat_qmdecl else None |}.

  Definition test_nat_ci : case_info :=
    {| ci_ind := test_nat_ind;
       ci_npar := 0;
       ci_relevance := Relevant |}.

  Definition test_nat_pred : qpredicate qterm :=
    {| qpuinst := [];
       qpparams := [];
       qpindices := [];
       qpsort := Sort.type0;
       qpcontext := [qvass (mkBindAnn nAnon Relevant) MZero Sort.type0 (qInd test_nat_ind [] [])];
       qpreturn := qInd test_nat_ind [] [] |}.

  Definition test_nat_brO : qbranch qterm :=
    {| qb_ctx := [];
       qb_body := qnat_of_nat test_nat_ind 0 |}.

  Definition test_nat_brS : qbranch qterm :=
    {| qb_ctx := [qvass (mkBindAnn (nNamed "n") Relevant) MMany Sort.type0 (qInd test_nat_ind [] [])];
       qb_body := qRel 0 |}.

  (** Concrete term: [match S O with | O => O | S n => n end]. *)
  Definition test_pred_one : qterm :=
    qCase test_nat_ci test_nat_pred (qnat_of_nat test_nat_ind 1) [test_nat_brO; test_nat_brS].

  Lemma test_nat_qdeclared_ind :
    qdeclared_inductive test_nat_Σ test_nat_Μ test_nat_ind
      test_nat_mdecl test_nat_idecl test_nat_qmdecl test_nat_qidecl.
  Proof.
    constructor;
      [ split; [left; reflexivity | reflexivity]
      | cbn; rewrite eqb_refl; reflexivity
      | reflexivity
      | reflexivity
      | reflexivity
      | reflexivity
      | reflexivity
      | constructor; [split; reflexivity | constructor; [split; reflexivity | constructor]]
      | constructor
      | exact I ].
  Defined.

  Lemma test_nat_qdeclared_cO :
    qdeclared_constructor test_nat_Σ test_nat_Μ (test_nat_ind, 0)
      test_nat_mdecl test_nat_idecl test_nat_cO
      test_nat_qmdecl test_nat_qidecl test_nat_qcO.
  Proof.
    exact (Build_qdeclared_constructor test_nat_Σ test_nat_Μ (test_nat_ind, 0)
             test_nat_mdecl test_nat_idecl test_nat_cO
             test_nat_qmdecl test_nat_qidecl test_nat_qcO
             test_nat_qdeclared_ind eq_refl eq_refl eq_refl eq_refl).
  Defined.

  Lemma test_nat_qdeclared_cS :
    qdeclared_constructor test_nat_Σ test_nat_Μ (test_nat_ind, 1)
      test_nat_mdecl test_nat_idecl test_nat_cS
      test_nat_qmdecl test_nat_qidecl test_nat_qcS.
  Proof.
    exact (Build_qdeclared_constructor test_nat_Σ test_nat_Μ (test_nat_ind, 1)
             test_nat_mdecl test_nat_idecl test_nat_cS
             test_nat_qmdecl test_nat_qidecl test_nat_qcS
             test_nat_qdeclared_ind eq_refl eq_refl eq_refl eq_refl).
  Defined.

  Lemma wf_sort_test_type0 : wf_sort test_nat_Σ Sort.type0.
  Proof.
    intros l Hin%LevelExprSet.singleton_spec. subst l.
    apply global_ext_levels_InSet.
  Qed.

  Lemma test_nat_ty Γ σ :
    wf_local test_nat_Σ (forget_ctx Γ) ->
    qtyping test_nat_Σ test_nat_Μ Γ σ (qInd test_nat_ind [] []) (qSort Sort.type0).
  Proof.
    intro Hwf.
    replace Sort.type0 with (subst_instance_sort [] test_nat_idecl.(ind_sort)) by apply subst_instance_sort_type0.
    eapply qtype_Ind; [exact Hwf | exact test_nat_qdeclared_ind | reflexivity | constructor].
  Qed.

  Lemma test_nat_one_typed :
    qtyping test_nat_Σ test_nat_Μ [] MMany (qnat_of_nat test_nat_ind 1) (qInd test_nat_ind [] []).
  Proof.
    assert (Hzero : qtyping test_nat_Σ test_nat_Μ [] MMany (qnat_of_nat test_nat_ind 0) (qInd test_nat_ind [] [])).
    { change (qInd test_nat_ind [] [])
        with (qcstr_node_type test_nat_ind test_nat_qmdecl test_nat_qcO [] []).
      eapply qtype_Construct; [constructor | exact test_nat_qdeclared_cO | reflexivity | constructor]. }
    change (qInd test_nat_ind [] [])
      with (qcstr_node_type test_nat_ind test_nat_qmdecl test_nat_qcS [] [qnat_of_nat test_nat_ind 0]).
    eapply qtype_Construct; [constructor | exact test_nat_qdeclared_cS | reflexivity |].
    cbn -[Sort.type0 subst_instance_sort]. rewrite !subst_instance_sort_type0.
    apply qctx_inst_ass; [exact Hzero | constructor].
  Qed.

  (** Concrete closed [qtyping] derivation of [match S O with | O => O | S n => n end : Nat]
      with ZERO hypotheses! *)
  Example test_pred_one_typed :
    qtyping test_nat_Σ test_nat_Μ [] MMany test_pred_one (qInd test_nat_ind [] []).
  Proof.
    assert (Hpctx_eq :
              qcase_predicate_context test_nat_ind test_nat_mdecl test_nat_idecl
                test_nat_qmdecl test_nat_qidecl test_nat_pred =
              [qvass (mkBindAnn nAnon Relevant) MZero Sort.type0 (qInd test_nat_ind [] [])]).
    { unfold qcase_predicate_context, qcase_predicate_context_gen, qpre_case_predicate_context_gen,
             qind_predicate_context, qexpand_lets_ctx, qexpand_lets_k_ctx, qinst_case_context,
             qsubst_ctx, qsubst_instance_ctx, qset_binder_name, qsubst_decl, qsubst_instance_decl;
      cbn -[Sort.type0 subst_instance_sort].
      rewrite ?subst_instance_sort_type0. reflexivity. }
    assert (Hpctx_wf : wf_local test_nat_Σ
              (forget_ctx ([qvass (mkBindAnn nAnon Relevant) MZero Sort.type0 (qInd test_nat_ind [] [])] ++ []))).
    { cbn. apply localenv_cons_abs; [constructor |].
      split; [exact tt | exists Sort.type0; split].
      - exact (forget_typing (test_nat_ty [] MZero localenv_nil)).
      - constructor; split; reflexivity. }
    assert (HbS_wf : wf_local test_nat_Σ
              (forget_ctx ([qvass (mkBindAnn (nNamed "n") Relevant) MMany Sort.type0
                              (qInd test_nat_ind [] [])] ++ []))).
    { cbn. apply localenv_cons_abs; [constructor |].
      split; [exact tt | exists Sort.type0; split].
      - exact (forget_typing (test_nat_ty [] MZero localenv_nil)).
      - constructor; split; reflexivity. }
    assert (Hmotive_ty : forall Γ0,
              wf_local test_nat_Σ (forget_ctx Γ0) ->
              qtyping test_nat_Σ test_nat_Μ Γ0 MZero
                (qLambda (mkBindAnn nAnon Relevant) MZero Sort.type0 (Sort.super Sort.type0)
                   (qInd test_nat_ind [] []) (qSort Sort.type0) (qInd test_nat_ind [] []))
                (qProd (mkBindAnn nAnon Relevant) MZero Sort.type0 (Sort.super Sort.type0)
                   (qInd test_nat_ind [] []) (qSort Sort.type0))).
    { intros Γ0 Hwf0.
      assert (Hwf1 : wf_local test_nat_Σ
                (forget_ctx (qvass (mkBindAnn nAnon Relevant) MZero Sort.type0 (qInd test_nat_ind [] []) :: Γ0))).
      { apply localenv_cons_abs; [exact Hwf0 |].
        split; [exact tt | exists Sort.type0; split; [exact (forget_typing (test_nat_ty Γ0 MZero Hwf0)) | constructor; split; reflexivity]]. }
      eapply qtype_Lambda.
      - exact (test_nat_ty Γ0 MZero Hwf0).
      - constructor; reflexivity.
      - apply qtype_Sort; [exact Hwf1 | exact wf_sort_test_type0].
      - exact (test_nat_ty _ MZero Hwf1). }
    assert (Hcty : qtyping test_nat_Σ test_nat_Μ [] MZero
              (qcase_type (qcase_predicate_context test_nat_ind test_nat_mdecl test_nat_idecl
                             test_nat_qmdecl test_nat_qidecl test_nat_pred)
                 test_nat_pred [] (qnat_of_nat test_nat_ind 1))
              (qSort Sort.type0)).
    { rewrite Hpctx_eq. cbn.
      change (qSort Sort.type0) with (qsubst1 (qnat_of_nat test_nat_ind 1) 0 (qSort Sort.type0)).
      eapply qtype_App.
      - exact (test_nat_ty [] MZero localenv_nil).
      - constructor; reflexivity.
      - apply qtype_Sort; [exact Hpctx_wf | exact wf_sort_test_type0].
      - exact (Hmotive_ty [] localenv_nil).
      - exact (qtyping_mode_mono (mult_le_zero_l _) test_nat_one_typed). }
    assert (Hcase : qtyping test_nat_Σ test_nat_Μ [] MMany test_pred_one
              (qcase_type (qcase_predicate_context test_nat_ind test_nat_mdecl test_nat_idecl
                             test_nat_qmdecl test_nat_qidecl test_nat_pred)
                 test_nat_pred [] (qnat_of_nat test_nat_ind 1))).
    { eapply qtype_Case with (indices := []) (ps := Sort.type0)
        (mdecl := test_nat_mdecl) (idecl := test_nat_idecl)
        (qmdecl := test_nat_qmdecl) (qidecl := test_nat_qidecl).
      - exact test_nat_qdeclared_ind.
      - cbn [test_nat_ci ci_ind]; rewrite Hpctx_eq. exact (test_nat_ty _ MZero Hpctx_wf).
      - cbn [test_nat_pred qpuinst test_nat_idecl ind_sort].
        rewrite subst_instance_sort_type0.
        exact test_nat_one_typed.
      - unfold qcase_side_conditions; cbn [test_nat_ci ci_ind]; rewrite Hpctx_eq. repeat split; try reflexivity;
          [ constructor; [reflexivity | constructor]
          | exact Hpctx_wf
          | constructor; [constructor; reflexivity | constructor]
          | constructor ].
      - unfold qcase_branch_typing, qcase_motive;
        cbn [test_nat_ci ci_ind]; rewrite Hpctx_eq.
        split.
        + constructor;
            [ constructor
            | constructor;
                [ constructor; [reflexivity | constructor]
                | constructor ] ].
        + constructor.
          * (* Branch O *)
            cbn zeta.
            split; [constructor |].
            assert (HbrO_eq :
                      qcase_branch_type test_nat_ind test_nat_mdecl test_nat_idecl
                        test_nat_qmdecl test_nat_qidecl test_nat_pred test_nat_brO
                        (qit_mkLambda_or_LetIn
                           [qvass (mkBindAnn nAnon Relevant) MZero Sort.type0 (qInd test_nat_ind [] [])]
                           (qSort test_nat_pred.(qpsort)) (Sort.super test_nat_pred.(qpsort))
                           test_nat_pred.(qpreturn)) 0 test_nat_qcO =
                      ([],
                       qApp (mkBindAnn nAnon Relevant) MZero Sort.type0 (Sort.super Sort.type0)
                         (qInd test_nat_ind [] []) (qSort Sort.type0)
                         (qLambda (mkBindAnn nAnon Relevant) MZero Sort.type0 (Sort.super Sort.type0)
                            (qInd test_nat_ind [] []) (qSort Sort.type0) (qInd test_nat_ind [] []))
                         (qConstruct test_nat_ind 0 [] []))).
            { unfold qcase_branch_type, qcase_branch_type_gen, qcase_branch_context_gen,
                     qpre_case_branch_context_gen, qcstr_branch_context, qcase_predicate_context_gen,
                     qpre_case_predicate_context_gen, qind_predicate_context,
                     qexpand_lets_ctx, qexpand_lets_k_ctx, qinst_case_context,
                     qlift_ctx, qsubst_ctx, qsubst_instance_ctx, qset_binder_name,
                     qlift_decl, qsubst_decl, qsubst_instance_decl;
              cbn -[Sort.type0 subst_instance_sort].
              rewrite ?subst_instance_sort_type0. reflexivity. }
            rewrite HbrO_eq. cbn [fst snd app].
            split; [constructor |].
            assert (HbO_ty : qtyping test_nat_Σ test_nat_Μ [] MZero
                      (qApp (mkBindAnn nAnon Relevant) MZero Sort.type0 (Sort.super Sort.type0)
                         (qInd test_nat_ind [] []) (qSort Sort.type0)
                         (qLambda (mkBindAnn nAnon Relevant) MZero Sort.type0 (Sort.super Sort.type0)
                            (qInd test_nat_ind [] []) (qSort Sort.type0) (qInd test_nat_ind [] []))
                         (qConstruct test_nat_ind 0 [] []))
                      (qSort Sort.type0)).
            { change (qSort Sort.type0) with (qsubst1 (qConstruct test_nat_ind 0 [] []) 0 (qSort Sort.type0)).
              eapply qtype_App.
              - exact (test_nat_ty [] MZero localenv_nil).
              - constructor; reflexivity.
              - apply qtype_Sort; [exact Hpctx_wf | exact wf_sort_test_type0].
              - exact (Hmotive_ty [] localenv_nil).
              - change (qInd test_nat_ind [] [])
                  with (qcstr_node_type test_nat_ind test_nat_qmdecl test_nat_qcO [] []).
                eapply qtype_Construct; [constructor | exact test_nat_qdeclared_cO | reflexivity | constructor]. }
            split; [| exact HbO_ty].
            eapply qtype_Conv.
            -- change (qInd test_nat_ind [] [])
                 with (qcstr_node_type test_nat_ind test_nat_qmdecl test_nat_qcO [] []).
               eapply qtype_Construct; [constructor | exact test_nat_qdeclared_cO | reflexivity | constructor].
            -- exact HbO_ty.
            -- apply qconv_Sym.
               change (qInd test_nat_ind [] []) with (qsubst1 (qConstruct test_nat_ind 0 [] []) 0 (qInd test_nat_ind [] [])) at 2.
               change (qSort Sort.type0) with (qsubst1 (qConstruct test_nat_ind 0 [] []) 0 (qSort Sort.type0)).
               eapply qconv_Beta.
               ++ exact (test_nat_ty [] MZero localenv_nil).
               ++ constructor; reflexivity.
               ++ apply qtype_Sort; [exact Hpctx_wf | exact wf_sort_test_type0].
               ++ exact (test_nat_ty _ MZero Hpctx_wf).
               ++ change (qInd test_nat_ind [] [])
                    with (qcstr_node_type test_nat_ind test_nat_qmdecl test_nat_qcO [] []).
                  eapply qtype_Construct; [constructor | exact test_nat_qdeclared_cO | reflexivity | constructor].
               ++ exact (Hmotive_ty [] localenv_nil).
          * (* Branch S *)
            constructor; [| constructor].
            cbn zeta.
            split.
            -- unfold qcstr_branch_context, qexpand_lets_ctx, qexpand_lets_k_ctx; cbn.
               constructor; [constructor; reflexivity | constructor].
            -- assert (HbrS_eq :
                         qcase_branch_type test_nat_ind test_nat_mdecl test_nat_idecl
                           test_nat_qmdecl test_nat_qidecl test_nat_pred test_nat_brS
                           (qit_mkLambda_or_LetIn
                              [qvass (mkBindAnn nAnon Relevant) MZero Sort.type0 (qInd test_nat_ind [] [])]
                              (qSort test_nat_pred.(qpsort)) (Sort.super test_nat_pred.(qpsort))
                              test_nat_pred.(qpreturn)) 1 test_nat_qcS =
                         ([qvass (mkBindAnn (nNamed "n") Relevant) MMany Sort.type0 (qInd test_nat_ind [] [])],
                          qApp (mkBindAnn nAnon Relevant) MZero Sort.type0 (Sort.super Sort.type0)
                            (qInd test_nat_ind [] []) (qSort Sort.type0)
                            (qLambda (mkBindAnn nAnon Relevant) MZero Sort.type0 (Sort.super Sort.type0)
                               (qInd test_nat_ind [] []) (qSort Sort.type0) (qInd test_nat_ind [] []))
                            (qConstruct test_nat_ind 1 [] [qRel 0]))).
               { unfold qcase_branch_type, qcase_branch_type_gen, qcase_branch_context_gen,
                        qpre_case_branch_context_gen, qcstr_branch_context, qcase_predicate_context_gen,
                        qpre_case_predicate_context_gen, qind_predicate_context,
                        qexpand_lets_ctx, qexpand_lets_k_ctx, qinst_case_context,
                        qlift_ctx, qsubst_ctx, qsubst_instance_ctx, qset_binder_name,
                        qlift_decl, qsubst_decl, qsubst_instance_decl;
                 cbn -[Sort.type0 subst_instance_sort].
                 rewrite ?subst_instance_sort_type0. reflexivity. }
               rewrite HbrS_eq. cbn [fst snd].
               split; [exact HbS_wf |].
               set (ΓS1 := [qvass (mkBindAnn (nNamed "n") Relevant) MMany Sort.type0 (qInd test_nat_ind [] [])]).
               assert (HwfS1 : wf_local test_nat_Σ (forget_ctx ΓS1)) by exact HbS_wf.
               assert (HwfS1_ext : wf_local test_nat_Σ
                         (forget_ctx (qvass (mkBindAnn nAnon Relevant) MZero Sort.type0 (qInd test_nat_ind [] []) :: ΓS1))).
               { apply localenv_cons_abs; [exact HwfS1 |].
                 split; [exact tt | exists Sort.type0; split; [exact (forget_typing (test_nat_ty ΓS1 MZero HwfS1)) | constructor; split; reflexivity]]. }
               assert (HS_rel0 : qtyping test_nat_Σ test_nat_Μ ΓS1 MZero
                         (qConstruct test_nat_ind 1 [] [qRel 0]) (qInd test_nat_ind [] [])).
               { change (qInd test_nat_ind [] [])
                   with (qcstr_node_type test_nat_ind test_nat_qmdecl test_nat_qcS [] [qRel 0]).
                 eapply qtype_Construct; [exact HwfS1 | exact test_nat_qdeclared_cS | reflexivity |].
                 unfold qcstr_telescope, qsubst_instance_ctx, qsubst_instance_decl;
                 cbn -[Sort.type0 subst_instance_sort]. rewrite ?subst_instance_sort_type0.
                 apply qctx_inst_ass; [| constructor].
                 change (qInd test_nat_ind [] []) with (qlift0 1 (qInd test_nat_ind [] [])).
                 eapply qtype_Rel with (decl := qvass (mkBindAnn (nNamed "n") Relevant) MMany Sort.type0 (qInd test_nat_ind [] []));
                   [exact HwfS1 | reflexivity | reflexivity]. }
               assert (HbS_ty : qtyping test_nat_Σ test_nat_Μ ΓS1 MZero
                         (qApp (mkBindAnn nAnon Relevant) MZero Sort.type0 (Sort.super Sort.type0)
                            (qInd test_nat_ind [] []) (qSort Sort.type0)
                            (qLambda (mkBindAnn nAnon Relevant) MZero Sort.type0 (Sort.super Sort.type0)
                               (qInd test_nat_ind [] []) (qSort Sort.type0) (qInd test_nat_ind [] []))
                            (qConstruct test_nat_ind 1 [] [qRel 0]))
                         (qSort Sort.type0)).
               { change (qSort Sort.type0) with (qsubst1 (qConstruct test_nat_ind 1 [] [qRel 0]) 0 (qSort Sort.type0)).
                 eapply qtype_App.
                 - exact (test_nat_ty ΓS1 MZero HwfS1).
                 - constructor; reflexivity.
                 - apply qtype_Sort; [exact HwfS1_ext | exact wf_sort_test_type0].
                 - exact (Hmotive_ty ΓS1 HwfS1).
                 - exact HS_rel0. }
               split; [| exact HbS_ty].
               eapply qtype_Conv.
               ++ change (qInd test_nat_ind [] []) with (qlift0 1 (qInd test_nat_ind [] [])).
                  eapply qtype_Rel with (decl := qvass (mkBindAnn (nNamed "n") Relevant) MMany Sort.type0 (qInd test_nat_ind [] []));
                    [exact HwfS1 | reflexivity | reflexivity].
               ++ exact HbS_ty.
               ++ apply qconv_Sym.
                  change (qInd test_nat_ind [] []) with (qsubst1 (qConstruct test_nat_ind 1 [] [qRel 0]) 0 (qInd test_nat_ind [] [])) at 2.
                  change (qSort Sort.type0) with (qsubst1 (qConstruct test_nat_ind 1 [] [qRel 0]) 0 (qSort Sort.type0)).
                  eapply qconv_Beta.
                  ** exact (test_nat_ty ΓS1 MZero HwfS1).
                  ** constructor; reflexivity.
                  ** apply qtype_Sort; [exact HwfS1_ext | exact wf_sort_test_type0].
                  ** exact (test_nat_ty _ MZero HwfS1_ext).
                  ** exact HS_rel0.
                  ** exact (Hmotive_ty ΓS1 HwfS1).
      - exact Hcty. }
    eapply qtype_Conv.
    - exact Hcase.
    - exact (test_nat_ty [] MZero localenv_nil).
    - rewrite Hpctx_eq. cbn.
      change (qInd test_nat_ind [] []) with (qsubst1 (qnat_of_nat test_nat_ind 1) 0 (qInd test_nat_ind [] [])) at 2.
      change (qSort Sort.type0) with (qsubst1 (qnat_of_nat test_nat_ind 1) 0 (qSort Sort.type0)).
      eapply qconv_Beta.
      + exact (test_nat_ty [] MZero localenv_nil).
      + constructor; reflexivity.
      + apply qtype_Sort; [exact Hpctx_wf | exact wf_sort_test_type0].
      + exact (test_nat_ty _ MZero Hpctx_wf).
      + exact (qtyping_mode_mono (mult_le_zero_l _) test_nat_one_typed).
      + exact (Hmotive_ty [] localenv_nil).
  Qed.

  Example test_nat_wf_qenv : wf_qenv_full test_nat_Σ test_nat_Μ.
  Proof.
    split.
    - intros c decl Hd. exfalso. destruct Hd as [H | []]. discriminate H.
    - intros p md id cd pd qmd qid qcd qpd u Γ pars Hdp.
      exfalso.
      pose proof Hdp.(qdp_pdecl) as Hp.
      destruct Hdp.(qdp_ctor).(qdc_ind).(qdi_pcuic) as [[H | []] Hi].
      cbn in H, Hi, Hp. inversion H; subst.
      destruct p.(proj_ind).(inductive_ind) as [| [| ?]]; cbn in Hi; try discriminate.
      inversion Hi; subst.
      destruct p.(proj_arg); cbn in Hp; discriminate.
  Qed.

  (** Concrete data-iota reduction step: [match S O with | O => O | S n => n end  -->  O]. *)
  Example test_pred_one_qred1_data :
    qred1_data test_nat_Σ test_nat_Μ test_pred_one (qnat_of_nat test_nat_ind 0).
  Proof.
    change (qnat_of_nat test_nat_ind 0)
      with (qiota_red test_nat_ci.(ci_npar) test_nat_pred [qnat_of_nat test_nat_ind 0] test_nat_brS).
    eapply qred_data_iota_type;
      [exact test_nat_qdeclared_cS | reflexivity | reflexivity | reflexivity
      | reflexivity | reflexivity | constructor; [reflexivity | constructor] | reflexivity].
  Qed.

  Example test_pred_one_qred1 :
    qred1 test_nat_Σ test_nat_Μ test_pred_one (qnat_of_nat test_nat_ind 0).
  Proof.
    exact (qred1_data_to_qred1 test_pred_one_qred1_data).
  Qed.

  (** Subject Reduction on the ACTUALLY INHABITED [test_pred_one_typed] produces
      [qtyping test_nat_Σ test_nat_Μ [] MMany (qnat_of_nat test_nat_ind 0) Nat]
      without [SortPropUnique]! *)
  Example test_pred_one_sr (wfΣ : wf test_nat_Σ.1) :
    qtyping test_nat_Σ test_nat_Μ [] MMany (qnat_of_nat test_nat_ind 0) (qInd test_nat_ind [] []).
  Proof.
    exact (qred1_data_subject_reduction (wfΣ := wfΣ) test_nat_wf_qenv test_pred_one_typed test_pred_one_qred1_data).
  Qed.

  (** Direct computation via [eeval] evaluates [qerase (match S O with O => O | S n => n end)]
      to [enat_of_nat test_nat_ind 0] in 1 step by [eq_refl]! *)
  Example test_pred_one_eeval :
    eeval test_nat_Σ test_nat_Μ 1 (qerase test_nat_Σ test_nat_Μ test_pred_one) =
    enat_of_nat test_nat_ind 0.
  Proof.
    reflexivity.
  Qed.

  (** And [ered1_full] directly witnesses the 1-step erased reduction! *)
  Example test_pred_one_ered1 :
    ered1_full test_nat_Σ test_nat_Μ
      (qerase test_nat_Σ test_nat_Μ test_pred_one)
      (enat_of_nat test_nat_ind 0).
  Proof.
    apply (eeval_step_sound test_nat_Σ test_nat_Μ).
    reflexivity.
  Qed.

End ConcreteNatIotaTest.
