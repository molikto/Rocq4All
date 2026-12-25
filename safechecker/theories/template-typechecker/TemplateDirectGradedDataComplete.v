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

Section Data.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : E.global_declarations}
    `{signatures : direct_signature_backend declarations}
    (translated : direct_environment_contract Σ declarations signatures)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (instances : forall u inst, valid_instance u inst = true <-> consistent_instance_ext Σ u inst)
    (Γ : context) (check : T.term -> mult -> T.term -> partial (option unit)).

Lemma graded_inductive_complete ind inst md id args
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id inst)))
    (accepted : slots_ready (Σ := Σ) Γ check
      (argument_grades MZero (List.rev (ind_telescope md id inst))) args) :
  direct_graded_data declarations valid_instance (T.tInd ind inst) (inputs check args) ↦
    Some (trans (tSort id.(ind_sort)@[inst])).
Proof.
  pose proof (lookup := @direct_signature_forward cf Σ declarations signatures translated
    ind md id declared).
  cbn [direct_graded_data]. rw lookup.
  assert (valid : valid_instance md.(ind_universes) inst = true) by now apply instances.
  rw valid. eapply direct_bind_some; [|apply hasdef_ret]. rw direct_signature_telescope_trans.
  pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).1).
  exact (graded_arguments_complete wfΣ Γ check MZero (List.rev (ind_telescope md id inst))
    [] args ltac:(now rw subst_telescope_empty List.rev_involutive)
    ltac:(now rw subst_telescope_empty) accepted).
Qed.

Lemma graded_constructor_complete ind k inst md id cd args
    (wfΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind,k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (typed : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd inst)))
    (accepted : slots_ready (Σ := Σ) Γ check (constructor_grades md id cd) args) :
  direct_graded_data declarations valid_instance (T.tConstruct ind k inst) (inputs check args) ↦
    Some (trans (cstr_node_type ind md cd inst args)).
Proof.
  destruct (template_view_constructor _ _
    (@direct_environment_view cf Σ declarations signatures translated) _ _ _ _ _ declared)
    as [rmd [rid [[block body] lookup]]].
  assert (sort_eq : rid.(E.ind_sort) = id.(ind_sort)).
  { unfold trans_one_ind_body in body. destruct id.(ind_kelim); inversion body. reflexivity. }
  cbn [direct_graded_data]. rw lookup (template_translated_inductive_constructors _ _ _ _ _ _ body)
    nth_error_map (proj2 declared) (direct_translated_universes _ _ _ block) sort_eq. cbn [option_map].
  assert (valid : valid_instance md.(ind_universes) inst = true) by now apply instances.
  rw valid. eapply direct_bind_some.
  - rw (template_constructor_telescope_trans ind md cd rmd inst block consistent).
    pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared consistent).
    rw -(constructor_grades_instance ind md id cd inst) in accepted.
    exact (graded_arguments_complete wfΣ Γ check (constructor_mode id)
      (List.rev (cstr_telescope ind md cd inst)) [] args
      ltac:(now rw subst_telescope_empty List.rev_involutive)
      ltac:(now rw subst_telescope_empty) accepted).
  - rw (template_constructor_telescope_trans ind md cd rmd inst block consistent).
    rw direct_telescope_trans. unfold inputs. rw map_map. cbn. rw map_id.
    rw (direct_constructor_result_trans ind inst md rmd cd args block consistent).
    apply hasdef_ret.
Qed.
End Data.
