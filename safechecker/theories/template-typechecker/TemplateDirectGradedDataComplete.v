(* Distributed under the terms of the MIT license. *)
(** Completeness of graded telescope checking with dependency and lets. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping
  PCUICCtxInst PCUICContextSubst PCUICGlobalTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICProductChains.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionAgreements TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck
  TemplateDirectCheckApplication TemplateAnnotationSearch TemplateStaged.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.
From MetaRocq.SafeChecker Require Import TemplateDirectGradedArguments TemplateDirectCheckCompleteness.

Section Arguments.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (Γ : context)
  (check : T.term -> mult -> T.term -> partial (option unit)).

Definition inputs args := map (fun a => (a, check a)) (map trans args).

Fixpoint slots_ready (δ : list mult) (args : list term) : Prop :=
  match δ, args with
  | [], [] => True
  | ρ :: rest, a :: xs =>
      direct_check_accepted Σ Γ a (check (trans a) ρ) /\ slots_ready rest xs
  | _, _ => False
  end.

Lemma graded_arguments_complete σ Δ subs args
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ)))
    (typed : ctx_inst (typing Σ) Γ args (subst_telescope subs 0 Δ))
    (accepted : slots_ready (argument_grades σ Δ) args) :
  direct_graded_arguments σ (trans_local Δ) (map trans subs) (inputs args) ↦ Some tt.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in subs, args, wfΔ, typed, accepted |- *.
  - cbn [subst_telescope] in typed. depelim typed. apply hasdef_ret.
  - rw subst_telescope_cons in typed, wfΔ. cbn [map_decl] in typed, wfΔ. depelim typed.
    pose proof (wfRest := telescope_definition_context wfΣ wfΔ).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [subst0 subs b] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    cbn [trans_local map trans_decl direct_graded_arguments TB.decl_body TB.decl_type decl_body decl_type option_map].
    unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst.
    exact (ih (subst0 subs b :: subs) args wfRest ltac:(now rw -subst_app_telescope in typed) accepted).
  - rw subst_telescope_cons in typed, wfΔ. cbn [map_decl] in typed, wfΔ. depelim typed.
    destruct accepted as [head tail].
    pose proof (sorted := unlift_TypUniv (All_local_env_tip (telescope_head wfΔ)).2).
    assert (grade : direct_grade na = runtime_grade na sd).
    { apply direct_grade_spec. destruct (All_local_env_tip (telescope_head wfΔ)).2 as [_ [s [_ [[same rel]]]]].
      cbn in same, rel. now subst s. }
    pose proof (wfRest := telescope_argument_context wfΣ wfΔ t0).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [i] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    cbn [inputs trans_local map trans_decl direct_graded_arguments TB.decl_body TB.decl_name
      TB.decl_type decl_body decl_name decl_type option_map].
    unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
    rw -trans_subst grade. eapply direct_bind_some; [exact (head _ _ t0 sorted)|].
    exact (ih (i :: subs) inst wfRest ltac:(now rw -subst_app_telescope in typed) tail).
Qed.
End Arguments.
