(* Distributed under the terms of the MIT license. *)
(** Dependent elimination on raw input. Only the parameter prefix supplies
    runtime substitutions. Once it is exhausted, the upstream static
    checker takes over for the indices with the same substitution. *)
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


Section Algorithm.
Context (declarations : E.global_declarations) (universes : template_universe_comparison)
  `{backend : template_split_driver declarations universes} (Γ : E.context).

Fixpoint graded_case_spine (σ : mult) (Δ : E.context) (subs : list T.term)
    (params : list direct_graded_argument) (indices : list direct_argument) {struct Δ} :
    partial (option unit) :=
  match params with
  | [] => direct_arguments declarations universes Γ Δ subs indices
  | (a, check) :: args =>
    match Δ with
    | [] => p_ret None
    | d :: rest =>
      match d.(TB.decl_body) with
      | Some b => graded_case_spine σ rest (TemplateSyntaxSharing.shared_subst0 subs b :: subs)
                    params indices
      | None => direct_bind (check (mult_mul σ (direct_grade d.(TB.decl_name)))
          (TemplateSyntaxSharing.shared_subst0 subs d.(TB.decl_type))) (fun _ =>
            graded_case_spine σ rest (a :: subs) args indices)
      end
    end
  end.
End Algorithm.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma graded_case_spine_correct σ Γ Δ subs params indices
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ)))
    (correct : All (fun i => direct_mode_contract (Σ := Σ) Γ i.1 i.2) params)
    (static : All (fun i => direct_check_contract (Σ := Σ) Γ i.1 i.2) indices) :
  exists result, graded_case_spine declarations universes (trans_local Γ) σ
    (trans_local Δ) (map trans subs) params indices ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ pars inds, ctx_inst (typing Σ) Γ (pars ++ inds) (subst_telescope subs 0 Δ) *
        (map trans pars = map fst params) * (map trans inds = map fst indices) *
        (check_spine (firstn #|params| (argument_grades σ Δ))
          (map (fun a => runtime_usage Σ a (context_grades Γ)) pars) = true) ∥
    end.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in subs, params, wfΔ, correct |- *;
    destruct params as [|[a infer] inputs].
  1,3,5: destruct (direct_arguments_correct wfΣ _ _ _ _ wfΔ static)
      as [result [computed sound]]; exists result; split; [exact computed|];
    destruct result; [|exact I]; destruct sound as [[inds [typed erased]]];
    apply sq; exists [], inds; exact (((typed, eq_refl), erased), eq_refl).
  - exists None. split; [apply hasdef_ret|exact I].
  - rw subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    pose proof (wfRest := telescope_definition_context wfΣ wfΔ).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [subst0 subs b] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    destruct (ih (subst0 subs b :: subs) ((a, infer) :: inputs) wfRest correct) as [result [computed sound]].
    exists result. split.
    + cbn [trans_local map trans_decl graded_case_spine TB.decl_body TB.decl_name
             TB.decl_type decl_body decl_name decl_type option_map].
        unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst. exact computed.
    + destruct result; [|exact I]. destruct sound as [[pars [inds [[[typed erased] erasedI] used]]]].
      apply sq. exists pars, inds. split; [split; [split; [|exact erased]|exact erasedI]|exact used].
      rw subst_telescope_cons. constructor. now rw -subst_app_telescope.
  - rw subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    depelim correct.
    pose proof (sorted := unlift_TypUniv (All_local_env_tip (telescope_head wfΔ)).2).
    assert (grade : direct_grade na = runtime_grade na sd).
    { apply direct_grade_spec. destruct (All_local_env_tip (telescope_head wfΔ)).2 as [_ [s [_ [[same rel]]]]].
      cbn in same, rel. now subst s. }
    destruct (d (mult_mul σ (runtime_grade na sd)) _ _ sorted)
      as [[checked|] [computed sound]].
    * destruct sound as [[arg [typed erased]]].
      pose proof (wfRest := telescope_argument_context wfΣ wfΔ typed.1).
      change (wf_local Σ (Γ ,,, List.rev
        (subst_telescope [arg] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
      rw -subst_app_telescope in wfRest.
      destruct (ih (arg :: subs) inputs wfRest correct) as [result [executed spec]].
      exists result. split.
      -- cbn [trans_local map trans_decl graded_case_spine TB.decl_body TB.decl_name
           TB.decl_type decl_body decl_name decl_type option_map].
         unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst grade.
         eapply direct_bind_some; [exact computed|]. cbn [map] in executed.
         now rw erased in executed.
      -- destruct result; [|exact I]. destruct spec as [[pars [inds [[[typedArgs erasedArgs] erasedI] used]]]].
         apply sq. exists (arg :: pars), inds. split; [split; [split|exact erasedI]|].
         ++ rw subst_telescope_cons. constructor; [exact typed.1|]. now rw -subst_app_telescope.
         ++ cbn [map]. now rw erased erasedArgs.
         ++ apply Bool.andb_true_iff. exact (conj typed.2 used).
    * exists None. split; [|exact I].
      cbn [trans_local map trans_decl graded_case_spine TB.decl_body TB.decl_name
           TB.decl_type decl_body decl_name decl_type option_map].
      unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst grade.
      now apply direct_bind_none.
Qed.

Lemma graded_case_parameters Γ σ ind md id u pars inds
    (declared : declared_inductive Σ ind md id)
    (typed : ctx_inst (typing Σ) Γ (pars ++ inds) (List.rev (ind_telescope md id u)))
    (count : #|pars| = md.(ind_npars))
    (used : check_spine (firstn #|pars| (argument_grades σ (List.rev (ind_telescope md id u))))
      (map (fun a => runtime_usage Σ a (context_grades Γ)) pars) = true) :
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) *
  (arguments_ok Σ (context_grades Γ) σ (List.rev md.(ind_params)) pars = true).
Proof.
  pose proof (npars := onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1).
  unfold ind_telescope in typed, used.
  rw subst_instance_app_ctx /app_context rev_app_distr in typed.
  destruct (ctx_inst_app_inv typed) as [parameters _].
  rw context_assumptions_rev context_assumptions_subst_instance npars -count
     (firstn_app_left _ _ _ eq_refl) in parameters.
  split; [exact parameters|].
  rw rev_subst_instance argument_grades_instance /app_context rev_app_distr grades_append in used.
  assert (length : #|pars| = #|argument_grades σ (List.rev md.(ind_params))|)
    by now rw grade_count context_assumptions_rev npars.
  now rw (firstn_app_left _ _ _ length) in used.
Qed.
End Correctness.

(** The case shape check validates this preliminary choice against the
    sort of the motive before scrutinee or branch checking can succeed. *)
Definition graded_case_mode ci :=
  match ci.(ci_relevance) with Relevant => MMany | Irrelevant => MZero end.

Lemma graded_case_mode_spec ci s :
  isSortRel s ci.(ci_relevance) -> graded_case_mode ci = result_mode MMany s.
Proof. unfold graded_case_mode. intros <-. destruct s; reflexivity. Qed.

Definition direct_check_at {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    Γ σ raw (checker : T.term -> partial (option unit)) : Prop :=
  forall A s, Σ ⨾ Γ ⊢ A : tSort s ->
    exists result, checker (trans A) ↦ result /\
      match result with
      | None => True
      | Some _ => ∥ ∑ t, graded_typing Σ Γ σ t A * (trans t = raw) ∥
      end.
