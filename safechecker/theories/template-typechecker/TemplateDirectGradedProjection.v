(* Distributed under the terms of the MIT license. *)
(** A projection may only select a retained slot in the constructor.
    Account for parameters and skip definitions, just as in [ctx_inst]. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping
  PCUICAnnotatedProjection PCUICGlobalTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICProductChains.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectGradedArguments TemplateConversionAgreements TemplateCheckCompleteness
  TemplateAnnotationSearch.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.


Fixpoint direct_slots (σ : mult) (Δ : E.context) : list mult :=
  match Δ with
  | [] => []
  | d :: rest =>
    match d.(TB.decl_body) with
    | Some _ => direct_slots σ rest
    | None => mult_mul σ (direct_grade d.(TB.decl_name)) :: direct_slots σ rest
    end
  end.

Definition direct_projection_allowed decls p :=
  match template_inductive decls p.(proj_ind) with
  | Some (md,id) =>
    match nth_error id.(E.ind_ctors) 0 with
    | Some cd =>
      let σ := if Sort.is_sprop id.(E.ind_sort) then MZero else MMany in
      let slots := direct_slots σ cd.(E.cstr_args) ++ direct_slots σ md.(E.ind_params) in
      available (List.rev slots) (p.(proj_npars) + p.(proj_arg))
    | None => false
    end
  | None => false
  end.

Lemma direct_slots_abstract σ kn n base u Δ :
  direct_slots σ (abstract_block_context kn n base u Δ) = direct_slots σ Δ.
Proof.
  unfold abstract_block_context, mapi. generalize #|Δ| 0.
  induction Δ as [|[na [b|] A] ds ih]; intros; cbn; auto. now rw ih.
Qed.

Lemma direct_slots_append σ Δ Γ :
  direct_slots σ (Δ ++ Γ) = direct_slots σ Δ ++ direct_slots σ Γ.
Proof. induction Δ as [|[na [b|] A] ds ih]; cbn; congruence. Qed.

Lemma direct_slots_trans {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    σ Δ (wfΔ : wf_local Σ Δ) :
  List.rev (direct_slots σ (trans_local Δ)) = argument_grades σ (List.rev Δ).
Proof.
  induction Δ as [|[na [b|] A s] ds ih]; [reflexivity| |].
  - cbn [List.rev]. rw grades_append. cbn. rw List.app_nil_r.
    apply ih. exact (All_local_env_tip wfΔ).1.
  - assert (grade : direct_grade na = runtime_grade na s).
    { apply direct_grade_spec. destruct (All_local_env_tip wfΔ).2 as [_ [s' [_ [[same rel]]]]].
      cbn in same, rel. now subst s'. }
    cbn [trans_local map trans_decl direct_slots TB.decl_body TB.decl_name
      decl_body decl_name List.rev option_map]. rw grades_append.
    rw (ih (All_local_env_tip wfΔ).1) grade. reflexivity.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : E.global_declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend).

Lemma direct_projection_allowed_eq p md id cd
    (ctor : declared_constructor Σ (p.(proj_ind), 0) md id cd) :
  direct_projection_allowed declarations p = runtime_projection Σ p.
Proof.
  destruct (template_view_constructor _ _
    (@direct_environment_view cf Σ declarations signatures translated) _ _ _ _ _ ctor)
    as [rmd [rid [[block body] lookup]]].
  unfold direct_projection_allowed, runtime_projection.
  rw lookup (template_translated_inductive_constructors _ _ _ _ _ _ body)
    nth_error_map (proj2 ctor).
  pose proof (wfΔ := conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) ctor).
  rw (declared_runtime_constructor wfΣ ctor) (template_translated_sort _ _ _ _ _ _ body).
  assert (params : rmd.(E.ind_params) = trans_local md.(ind_params)).
  { unfold trans_minductive_body in block. destruct (map_option_out _); inversion block. reflexivity. }
  cbn [option_map trans_constructor_body E.cstr_args]. rw direct_slots_abstract params.
  unfold constructor_grades. rw -(direct_slots_trans _ _ wfΔ).
  unfold trans_local, app_context. rw List.map_app direct_slots_append. reflexivity.
Qed.

Lemma direct_projection_allowed_sound p :
  direct_projection_allowed declarations p = true -> runtime_projection Σ p = true.
Proof.
  intro ok. pose proof ok as accepted. unfold direct_projection_allowed in ok.
  destruct (template_inductive declarations p.(proj_ind)) as [[rmd rid]|] eqn:lookup;
    [|discriminate].
  destruct (direct_inductive_lookup translated _ _ _ lookup) as [md [id [[declared block] body]]].
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map in ok.
  destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:chosen; [|discriminate].
  assert (ctor : declared_constructor Σ (p.(proj_ind), 0) md id cd) by now split.
  now rw -(direct_projection_allowed_eq p _ _ _ ctor).
Qed.

(** Keep the very same scrutinee throughout head exposure and projection.
    A second existential typing of its translation would lose its usage proof. *)
Lemma graded_projection_result_sound Γ p c H s A
    (slot : runtime_projection Σ p = true)
    (use : runtime_usage Σ c (context_grades Γ) = true)
    (typed : Σ ⨾ Γ ⊢ c : H) (sorted : Σ ⨾ Γ ⊢ H : tSort s)
    (computed : direct_projection_result declarations p (trans c) (trans H) = Some A) :
  ∥ ∑ t T, graded_typing Σ Γ MMany t T * (trans t = Ast.tProj p (trans c)) * (trans T = A) ∥.
Proof.
  unfold direct_projection_result in computed.
  destruct (AstUtils.decompose_app (trans H)) as [head args] eqn:decomposed.
  destruct head; try discriminate.
  destruct (eqb ind p.(proj_ind) && Nat.eqb #|args| p.(proj_npars)) eqn:accepted;
    [|discriminate].
  move/andP: accepted=> [same count].
  apply eqb_eq in same. subst ind. apply Nat.eqb_eq in count.
  destruct (direct_projection_decl declarations p) as [rawpd|] eqn:lookup; [|discriminate].
  cbn [option_map] in computed. injection computed as <-.
  destruct (direct_projection_lookup translated _ _ lookup) as [md [id [cd [pd [declared <-]]]]].
  destruct (template_trans_inductive_typed wfΣ hInj hNorm typed sorted decomposed)
    as [pars [s' [[<- typedI] sortedI]]].
  rw length_map -(proj2 (proj2 declared)) in count.
  pose proof (parameters := typed_inductive_arguments wfΣ (proj1 (proj1 declared)) sortedI).
  rw (projection_parameter_telescope wfΣ declared u) in parameters.
  apply sq. exists (tProj p u pars pd.(proj_sort)@[u] c),
    (subst0 (c :: List.rev pars) pd.(proj_type)@[u]).
  split; [split; [|reflexivity]|].
  - split; [|apply Bool.andb_true_iff; exact (conj slot use)].
    exact (declared_projection_typing (wfΣ := wfΣ) declared typedI count parameters).
  - symmetry. apply direct_projection_type_trans.
Qed.

Lemma direct_runtime_projection_correct Γ p rawc inferred
    (slot : direct_projection_allowed declarations p = true)
    (correct : direct_runtime_correct (Σ := Σ) Γ rawc inferred) :
  direct_runtime_correct (Σ := Σ) Γ (Ast.tProj p rawc)
    (direct_projection declarations (template_universes Σ) (trans_local Γ) p rawc inferred).
Proof.
  destruct correct as [[A|] [computed sound]].
  - destruct sound as [[c [T [[[typed used] erased] type_erased]]]]. subst rawc A.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
    destruct (direct_head_total wfΣ hInj hNorm hComparison translated conversion _ _ _ sorted)
      as [H [exposed [[typedH converted]]]].
    exists (direct_projection_result declarations p (trans c) (trans H)). split.
    + unfold direct_projection. eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact exposed|apply hasdef_ret].
    + destruct (direct_projection_result declarations p (trans c) (trans H)) eqn:result;
        [|exact I].
      eapply graded_projection_result_sound; [now apply direct_projection_allowed_sound|exact used| |exact typedH|exact result].
      eapply type_Conv; eassumption.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.
End Correctness.
