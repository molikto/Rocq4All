(* Distributed under the terms of the MIT license. *)
(** The direct checker's telescope traversal, with a mode for each input.
    Check and substitute the same argument. Definitions consume no input. *)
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

Definition direct_grade (na : aname) : mult :=
  match na.(binder_relevance) with
  | Irrelevant => MZero
  | Relevant => na.(binder_mult)
  end.

Lemma direct_grade_spec na s :
  isSortRel s na.(binder_relevance) -> direct_grade na = runtime_grade na s.
Proof. intro rel. unfold direct_grade, runtime_grade. rw -rel. destruct s; reflexivity. Qed.


Section Contracts.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.
Definition direct_runtime_correct Γ raw (inferred : partial (option T.term)) : Prop :=
  exists result, inferred ↦ result /\
    match result with
    | None => True
    | Some A => ∥ ∑ t T, graded_typing Σ Γ MMany t T * (trans t = raw) * (trans T = A) ∥
    end.

Definition direct_mode_contract Γ raw (check : mult -> T.term -> partial (option unit)) : Prop :=
  forall ρ A s, Σ ⨾ Γ ⊢ A : tSort s ->
  exists result, check ρ (trans A) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ t, graded_typing Σ Γ ρ t A * (trans t = raw) ∥
    end.

End Contracts.

Definition direct_graded_argument := (T.term * (mult -> T.term -> partial (option unit))).
Fixpoint direct_graded_arguments (σ : mult) (Δ : E.context)
    (subs : list T.term) (inputs : list direct_graded_argument) : partial (option unit) :=
  match Δ with
  | [] => match inputs with [] => p_ret (Some tt) | _ => p_ret None end
  | d :: rest =>
    match d.(TB.decl_body) with
    | Some b => direct_graded_arguments σ rest (TemplateSyntaxSharing.shared_subst0 subs b :: subs) inputs
    | None => match inputs with
      | [] => p_ret None
      | (a, check) :: args =>
        direct_bind (check (mult_mul σ (direct_grade d.(TB.decl_name)))
          (TemplateSyntaxSharing.shared_subst0 subs d.(TB.decl_type))) (fun _ =>
            direct_graded_arguments σ rest (a :: subs) args)
      end
    end
  end.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma direct_graded_arguments_correct σ Γ Δ subs inputs
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ)))
    (correct : All (fun i => direct_mode_contract (Σ := Σ) Γ i.1 i.2) inputs) :
  exists result, direct_graded_arguments σ
    (trans_local Δ) (map trans subs) inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ args, graded_ctx_inst Σ Γ σ args (subst_telescope subs 0 Δ) *
        (map trans args = map fst inputs) ∥
    end.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in subs, inputs, wfΔ, correct |- *.
  - destruct inputs; eexists; split; try apply hasdef_ret; [|exact I].
    apply sq. exists []. split; [apply graded_ctx_nil|reflexivity].
  - rw subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    pose proof (wfRest := telescope_definition_context wfΣ wfΔ).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [subst0 subs b] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    destruct (ih (subst0 subs b :: subs) inputs wfRest correct) as [result [computed sound]].
    exists result. split.
    + cbn [trans_local map trans_decl direct_graded_arguments TB.decl_body TB.decl_name
             TB.decl_type decl_body decl_name decl_type option_map].
        unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst. exact computed.
    + destruct result; [|exact I]. destruct sound as [[args [typed erased]]].
      apply sq. exists args. split; [|exact erased].
      rw subst_telescope_cons. apply graded_ctx_def. now rw -subst_app_telescope.
  - rw subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    destruct inputs as [|[a infer] inputs].
    + exists None. split; [apply hasdef_ret|exact I].
    + depelim correct.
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
        -- cbn [trans_local map trans_decl direct_graded_arguments TB.decl_body TB.decl_name
             TB.decl_type decl_body decl_name decl_type option_map].
        unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst grade.
           eapply direct_bind_some; [exact computed|]. cbn [map] in executed.
           now rw erased in executed.
        -- destruct result; [|exact I]. destruct spec as [[args [typedArgs erasedArgs]]].
           apply sq. exists (arg :: args). split.
           ++ rw subst_telescope_cons. apply graded_ctx_ass; [exact typed|]. now rw -subst_app_telescope.
           ++ cbn [map]. now rw erased erasedArgs.
      * exists None. split; [|exact I].
        cbn [trans_local map trans_decl direct_graded_arguments TB.decl_body TB.decl_name
             TB.decl_type decl_body decl_name decl_type option_map].
        unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. rw -trans_subst grade.
        now apply direct_bind_none.
Qed.
End Correctness.

(** Inductive indices are static. Constructors use the sort of the
    selected member of the mutual block, including SProp erasure. *)
Definition direct_graded_data declarations
    `{signatures : direct_signature_backend declarations}
    (valid_instance : universes_decl -> Instance.t -> bool) head
    (inputs : list direct_graded_argument) : partial (option T.term) :=
  match head with
  | T.tInd ind inst =>
    match direct_signature_lookup ind with
    | Some (md,id) =>
      if valid_instance md.(signature_universes) inst then
        direct_bind (direct_graded_arguments MZero (direct_signature_telescope inst md id) [] inputs)
          (fun _ => p_ret (Some (T.tSort (subst_instance_sort inst id.(signature_sort)))))
      else p_ret None
    | None => p_ret None
    end
  | T.tConstruct ind k inst =>
    match template_inductive declarations ind with
    | Some (md,id) =>
      match nth_error id.(E.ind_ctors) k with
      | Some cd =>
        if valid_instance md.(E.ind_universes) inst then
          let Δ := template_constructor_telescope ind inst md cd in
          let σ := if Sort.is_sprop id.(E.ind_sort) then MZero else MMany in
          direct_bind (direct_graded_arguments σ Δ [] inputs) (fun _ =>
            p_ret (Some (direct_constructor_result ind inst md cd (List.rev Δ) (map fst inputs))))
        else p_ret None
      | None => p_ret None
      end
    | None => p_ret None
    end
  | _ => p_ret None
  end.

Section Data.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  (translated : direct_environment_contract Σ declarations signatures)
  (valid_instance : universes_decl -> Instance.t -> bool)
  (valid_instance_spec : forall univs inst,
    valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst).

Theorem direct_graded_data_correct Γ head inputs
    (wfΓ : wf_local Σ Γ)
    (correct : All (fun i => direct_mode_contract (Σ := Σ) Γ i.1 i.2) inputs) :
  direct_runtime_correct (Σ := Σ) Γ (Ast.mkApps head (map fst inputs))
    (direct_graded_data declarations valid_instance head inputs).
Proof.
  destruct head; cbn [direct_graded_data];
    try solve [exists None; split; [apply hasdef_ret|exact I]].
  - destruct (@direct_signature_lookup declarations signatures ind) as [[rmd rid]|] eqn:lookup;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (valid_instance rmd.(signature_universes) u) eqn:valid;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (@direct_signature_reflection cf Σ declarations signatures translated _ _ _ lookup)
      as [md [id [declared [-> ->]]]].
    apply valid_instance_spec in valid.
    pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared valid).1).
    assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (ind_telescope md id u))))).
    { now rw subst_telescope_empty List.rev_involutive. }
    destruct (direct_graded_arguments_correct wfΣ MZero _ _ [] inputs wfΔ correct)
      as [[[]|] [computed sound]].
    + destruct sound as [[args [typed erased]]]. rw subst_telescope_empty in typed.
      exists (Some (Ast.tSort (subst_instance_sort u id.(ind_sort)))). split.
      * eapply direct_bind_some; [|apply hasdef_ret].
        rw direct_signature_telescope_trans. exact computed.
      * apply sq. exists (tInd ind u args), (tSort (subst_instance_sort u id.(ind_sort))).
        split; [split|].
        -- exact (graded_ind Σ Γ MMany ind u args md id wfΓ declared valid typed.1).
        -- cbn [trans]. now rw erased.
        -- reflexivity.
    + exists None. split; [|exact I]. apply direct_bind_none.
      rw direct_signature_telescope_trans. exact computed.
  - destruct (template_inductive declarations ind) as [[rmd rid]|] eqn:lookup;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (direct_inductive_lookup translated _ _ _ lookup)
      as [md [id [[declared block] body]]].
    rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map.
    destruct (nth_error id.(ind_ctors) idx) as [cd|] eqn:selected;
      [|exists None; split; [apply hasdef_ret|exact I]].
    assert (ctor : declared_constructor Σ (ind, idx) md id cd) by now split.
    assert (sort_eq : rid.(E.ind_sort) = id.(ind_sort)).
    { unfold trans_one_ind_body in body. destruct id.(ind_kelim); inversion body. reflexivity. }
    rw sort_eq (direct_translated_universes _ _ _ block).
    destruct (valid_instance md.(ind_universes) u) eqn:valid;
      [|exists None; split; [apply hasdef_ret|exact I]].
    apply valid_instance_spec in valid.
    pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ ctor valid).
    assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (cstr_telescope ind md cd u))))).
    { now rw subst_telescope_empty List.rev_involutive. }
    destruct (direct_graded_arguments_correct wfΣ (constructor_mode id) _ _ [] inputs wfΔ correct)
      as [[[]|] [computed sound]].
    + destruct sound as [[args [typed erased]]]. rw subst_telescope_empty in typed.
      eexists (Some _). split.
      * eapply direct_bind_some; [|apply hasdef_ret].
        rw (template_constructor_telescope_trans ind md cd rmd u block valid). exact computed.
      * apply sq. exists (tConstruct ind idx u args), (cstr_node_type ind md cd u args).
        split; [split|].
        -- exact (graded_constructor wfΣ Γ MMany ind idx u args md id cd wfΓ ctor valid typed).
        -- cbn [trans]. now rw erased.
        -- rw (template_constructor_telescope_trans ind md cd rmd u block valid).
           rw direct_telescope_trans -erased.
           symmetry. exact (direct_constructor_result_trans ind u md rmd cd args block valid).
    + exists None. split; [|exact I]. apply direct_bind_none.
      rw (template_constructor_telescope_trans ind md cd rmd u block valid). exact computed.
Qed.
End Data.
