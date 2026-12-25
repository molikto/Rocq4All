(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping
  PCUICCtxInst PCUICContextSubst PCUICGlobalTyping PCUICConversionBoundary
  PCUICWeakeningEnvTyp PCUICCases PCUICEquality PCUICAnnotatedSpine PCUICCaseInstantiation PCUICRenameTyp
  PCUICLiftSubst PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICProductChains
  PCUICUsageIota PCUICRuntimeGlobals.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionAgreements TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck
  TemplateDirectCheckApplication TemplateAnnotationSearch TemplateStaged TemplateCaseTyping
  TemplateDirectGradedArguments TemplateDirectCheckEliminations TemplateBidirectional.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckCompleteness TemplateDirectGradedCase
  TemplateDirectGradedDataComplete.
From MetaRocq.PCUIC Require Import PCUICComputationalNormalSound.
Section Acceptance.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).

Local Abbreviation universes := (template_universes Σ).
(** When the parameter prefix is consumed the remaining substitution
    is precisely the one needed for the static index telescope. *)
Lemma case_spine_accepts Γ check σ Δ subs pars inds indices
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ)))
    (typed : ctx_inst (typing Σ) Γ (pars ++ inds) (subst_telescope subs 0 Δ))
    (accepted : slots_ready (Σ := Σ) Γ check (firstn #|pars| (argument_grades σ Δ)) pars)
    (static : All2 (fun a input => trans a = input.1 /\
      direct_check_accepted Σ Γ a input.2) inds indices) :
  graded_case_spine declarations universes (trans_local Γ) σ
    (trans_local Δ) (map trans subs) (inputs check pars) indices ↦ Some tt.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in subs, pars, wfΔ, typed, accepted |- *;
    destruct pars as [|a pars].
  1,3,5: exact (direct_arguments_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    Γ _ subs inds indices wfΔ typed static).
  - contradiction.
  - rw subst_telescope_cons in typed, wfΔ. cbn [map_decl] in typed, wfΔ. cbn [app] in typed. depelim typed.
    pose proof (wfRest := telescope_definition_context wfΣ wfΔ).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [subst0 subs b] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    cbn [trans_local map trans_decl graded_case_spine TB.decl_body TB.decl_type decl_body decl_type option_map].
    unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst.
    exact (ih (subst0 subs b :: subs) (a :: pars) wfRest ltac:(now rw -subst_app_telescope in typed) accepted).
  - rw subst_telescope_cons in typed, wfΔ. cbn [map_decl] in typed, wfΔ. cbn [app] in typed. depelim typed.
    destruct accepted as [head tail].
    pose proof (sorted := unlift_TypUniv (All_local_env_tip (telescope_head wfΔ)).2).
    assert (grade : direct_grade na = runtime_grade na sd).
    { apply direct_grade_spec. destruct (All_local_env_tip (telescope_head wfΔ)).2 as [_ [s [_ [[same rel]]]]].
      cbn in same, rel. now subst s. }
    pose proof (wfRest := telescope_argument_context wfΣ wfΔ t0).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [a] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    cbn [inputs trans_local map trans_decl graded_case_spine TB.decl_body TB.decl_name
      TB.decl_type decl_body decl_name decl_type option_map].
    unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
    rw -trans_subst grade. eapply direct_bind_some; [exact (head _ _ t0 sorted)|].
    exact (ih (a :: subs) pars wfRest ltac:(now rw -subst_app_telescope in typed) tail).
Qed.

Lemma graded_case_accepts valid_instance
    (instance_spec : forall u inst, valid_instance u inst = true <-> consistent_instance_ext Σ u inst)
    Γ ci p c brs md id check indices motive scrutinee branches
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p))
    (returns : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p ⊢ p.(preturn) : tSort p.(psort))
    (typedc : Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (typedbrs : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs)
    (permitted : graded_case_mode ci = MMany ->
      id.(ind_relevance) = Relevant /\ constructor_mode id = MMany)
    (accepted : slots_ready (Σ := Σ) Γ check
      (argument_grades (graded_case_mode ci) (List.rev md.(ind_params))) p.(pparams))
    (static : All2 (fun a input => trans a = input.1 /\
      direct_check_accepted Σ Γ a input.2) p.(pindices) indices)
    (motive_ready : direct_inference_accepts Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (motive (trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p))))
    (scrutinee_ready : direct_check_accepted Σ Γ c scrutinee)
    (branches_ready : All2 (fun br input => input.1 = template_erased_branch br /\
      direct_check_accepted Σ (Γ ,,, inst_case_branch_context p br) br.(bbody)
        (input.2 (trans_local (Γ ,,, inst_case_branch_context p br)))) brs branches) :
  direct_graded_case declarations universes valid_instance (trans_local Γ) ci (template_erased_predicate p) (trans c)
    (inputs check p.(pparams)) indices motive scrutinee branches ↦
    Some (trans (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)).
Proof.
  assert (permission : id.(ind_kelim) <> None).
  { intro absent. destruct side. rw absent in allowed_elim. discriminate allowed_elim. }
  destruct (template_view_eliminable _ _
    (@direct_environment_view cf Σ declarations signature_backend translated) _ _ _ declared permission)
    as [rmd [rid [[block body] lookup]]].
  pose proof side as side0.
  destruct side0 as [npars pred consistent wfPred cache elimination rel typedargs finite eta unused unused'].
  pose proof (wfΓ := typing_wf_local typedc).
  assert (valid : valid_instance rmd.(Ast.Env.ind_universes) p.(puinst) = true).
  { rw (direct_translated_universes _ _ _ block). now apply instance_spec. }
  assert (allowed : graded_case_allowed ci rid = true).
  { unfold graded_case_allowed. destruct (graded_case_mode ci); [reflexivity|].
    destruct (permitted eq_refl) as [relevant mode].
    rw (template_translated_relevance _ _ _ _ _ _ body) relevant
      (template_translated_sort _ _ _ _ _ _ body).
    unfold constructor_mode in mode. destruct (Sort.is_sprop id.(ind_sort)); [discriminate|reflexivity]. }
  unfold direct_graded_case. cbn [template_erased_predicate Ast.pinvert Ast.pparams Ast.puinst Ast.pcontext].
  rw lookup allowed valid (template_translated_npars _ _ _ block) length_map (proj1 pred) Nat.eqb_refl.
  rw (direct_predicate_names_complete ci md id rid p Sort.type0 body pred). cbn [andb].
  eapply direct_bind_some.
  - rw (template_inductive_telescope_trans _ _ _ _ _ _ block body).
    apply (case_spine_accepts Γ check (graded_case_mode ci)
      (List.rev (ind_telescope md id p.(puinst))) [] p.(pparams) p.(pindices) indices).
    + rw subst_telescope_empty List.rev_involutive.
      exact (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).1.
    + now rw subst_telescope_empty.
    + unfold ind_telescope. rw rev_subst_instance argument_grades_instance /app_context rev_app_distr grades_append.
      assert (length : #|p.(pparams)| =
          #|argument_grades (graded_case_mode ci) (List.rev md.(ind_params))|).
      { rw grade_count context_assumptions_rev (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1).
        exact (proj1 pred). }
      now rw (firstn_app_left _ _ _ length).
    + exact static.
  - change (template_predicate_context ci rmd rid _) with
      (template_predicate_context ci rmd rid (template_erased_predicate p)).
    rw (template_predicate_context_source wfΣ declared side block body).
    destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion _ _ _ _ returns motive_ready)
      as [s [sorted [same_sort wfs]]].
    eapply direct_bind_some.
    + now rw /trans_local /app_context map_app in sorted.
    + rw (direct_case_shape_complete _ _ _ _ _ _ _ _ block body side same_sort).
      eapply direct_bind_some.
      * pose proof (sortedI := type_Ind Σ Γ ci.(ci_ind) p.(puinst) _ md id wfΓ declared consistent typedargs).
        pose proof (checked := scrutinee_ready _ _ typedc sortedI).
        cbn [trans] in checked. now rw map_app in checked.
      * eapply direct_bind_some.
        -- rw (template_translated_inductive_constructors _ _ _ _ _ _ body).
           destruct typedbrs as [shapes typedbrs].
           eapply direct_case_branches_accepts; try eassumption.
           ++ apply forall_nth_error_Alli. intros i cd found. split; assumption.
           ++ eapply Forall2_All2; [|exact (fun _ _ shape => shape)]. exact shapes.
        -- rw (template_case_motive_application wfΣ declared typedc side block body). apply hasdef_ret.
Qed.
End Acceptance.
