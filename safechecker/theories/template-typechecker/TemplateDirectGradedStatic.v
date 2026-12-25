(* Distributed under the terms of the MIT license. *)
(** Static subterms of a graded program must preserve their exact translation.
    Reuse direct inference at leaves and the saturated telescope checker at
    inductive heads. This avoids eta-expanding a constructor in the witness. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICProductChains.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.


Definition direct_data_head (head : T.term) : bool :=
  match head with T.tInd _ _ | T.tConstruct _ _ _ => true | _ => false end.

Section Algorithm.
Context (declarations : E.global_declarations) (universes : template_universe_comparison)
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_driver declarations universes}.

Context (guard : bool -> E.context -> TB.mfixpoint T.term -> bool).

Fixpoint direct_graded_static_guarded (raw : T.term) (Γ : E.context) : partial (option T.term) :=
  match raw with
  | T.tProd na A B =>
      direct_product declarations universes Γ na A (direct_graded_static_guarded A Γ)
        (fun _ => direct_graded_static_guarded B (E.vass na A :: Γ))
  | T.tLambda na A b =>
      direct_lambda declarations universes Γ na A (direct_graded_static_guarded A Γ)
        (fun _ => direct_graded_static_guarded b (E.vass na A :: Γ))
  | T.tLetIn na b A t =>
      direct_let declarations universes Γ na b A (direct_graded_static_guarded A Γ)
        (direct_check declarations universes Γ (direct_graded_static_guarded b Γ))
        (fun _ => direct_graded_static_guarded t (E.vdef na b A :: Γ))
  | T.tApp head (a :: args) =>
      if T.isApp head then p_ret None else
      let inputs := map (fun x => (x, direct_check declarations universes Γ
        (direct_graded_static_guarded x Γ))) (a :: args) in
      if direct_data_head head
      then direct_global_application declarations universes valid_instance Γ head inputs
      else direct_spine declarations universes Γ inputs (direct_graded_static_guarded head Γ)
  | T.tInd _ _ | T.tConstruct _ _ _ =>
      direct_global_application declarations universes valid_instance Γ raw []
  | T.tCase ci p c branches =>
      direct_case declarations universes valid_instance Γ ci p c
        (map (fun a => (a, direct_check declarations universes Γ
          (direct_graded_static_guarded a Γ))) p.(T.pparams))
        (match p.(T.pinvert) with
         | Some indices => map (fun a => (a, direct_check declarations universes Γ
             (direct_graded_static_guarded a Γ))) indices
         | None => [] end)
        (fun Ξ => direct_graded_static_guarded p.(T.preturn) Ξ)
        (direct_graded_static_guarded c Γ)
        (map (fun b => (b, fun Ξ => direct_check declarations universes Ξ
          (direct_graded_static_guarded b.(T.bbody) Ξ))) branches)
  | T.tProj p c => direct_projection declarations universes Γ p c (direct_graded_static_guarded c Γ)
  | T.tFix ds n =>
      direct_recursive declarations universes guard Γ false
        (map (fun d => (d, ((fun _ : unit => direct_graded_static_guarded d.(TB.dtype) Γ),
          (fun Ξ => direct_check declarations universes Ξ
            (direct_graded_static_guarded d.(TB.dbody) Ξ))))) ds) n
  | T.tCoFix ds n =>
      direct_recursive declarations universes guard Γ true
        (map (fun d => (d, ((fun _ : unit => direct_graded_static_guarded d.(TB.dtype) Γ),
          (fun Ξ => direct_check declarations universes Ξ
            (direct_graded_static_guarded d.(TB.dbody) Ξ))))) ds) n
  | _ => template_direct_infer declarations universes valid_sort valid_instance raw Γ
  end.
End Algorithm.

Lemma graded_mkApps_nonapp f a args :
  T.isApp f = false -> T.mkApps f (a :: args) = T.tApp f (a :: args).
Proof. destruct f; cbn; intros; congruence. Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    {declarations : E.global_declarations}
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (translated : direct_environment_contract Σ declarations signatures)
    (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).


Section Guarded.
Context (guard : bool -> E.context -> TB.mfixpoint T.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).

Local Abbreviation infer := (direct_graded_static_guarded declarations universes valid_sort valid_instance guard).

Theorem direct_graded_static_guarded_correct raw : forall Γ, wf_local Σ Γ ->
    direct_inference_correct (Σ := Σ) Γ raw (infer raw (trans_local Γ)).
Proof.
  pose proof (leaf := template_direct_infer_correct wfΣ hInj hNorm hComparison translated conversion
    valid_sort valid_instance valid_sort_spec valid_instance_spec).
  pose proof (global := direct_global_application_correct wfΣ translated valid_instance valid_instance_spec).
  revert raw. fix ih 1. intros raw Γ wfΓ. destruct raw;
    cbn [direct_graded_static_guarded]; try solve [apply leaf; assumption];
    try solve [
      match goal with |- direct_inference_correct _ ?subject (direct_recursive _ _ _ _ ?kind ?inputs _) =>
          assert (same : subject = (if kind then T.tCoFix (direct_recursive_definitions inputs) idx
            else T.tFix (direct_recursive_definitions inputs) idx))
            by (unfold direct_recursive_definitions; now rw map_map map_id);
          rw {1}same
      end;
      apply (direct_recursive_correct wfΣ hInj hNorm hComparison translated conversion guard guard_sound);
        [exact wfΓ|apply All_map; clear same; induction mfix as [|d ds tail]; constructor; [now apply ih|exact tail]
        |intros Ξ wfΞ; apply All_map; clear same; induction mfix as [|d ds tail]; constructor; [|exact tail];
         apply (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion); now apply ih]].
  - apply (direct_product_correct wfΣ hInj hNorm hComparison translated conversion); [now apply ih|].
    intros sa A typedA erasedA rel.
    rw -erasedA -(trans_local_assumption na sa A Γ).
    apply ih. apply All_local_env_snoc; [exact wfΓ|].
    split; [exact tt|]. exists sa. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel].
  - apply (direct_lambda_correct wfΣ hInj hNorm hComparison translated conversion); [now apply ih|].
    intros sa A typedA erasedA rel.
    rw -erasedA -(trans_local_assumption na sa A Γ).
    apply ih. apply All_local_env_snoc; [exact wfΓ|].
    split; [exact tt|]. exists sa. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel].
  - apply (direct_let_correct wfΣ hInj hNorm hComparison translated conversion).
    + now apply ih.
    + apply (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion). now apply ih.
    + intros s b A typedA typedb erasedA erasedb rel.
      rw -erasedA -erasedb -(trans_local_definition na s b A Γ).
      apply ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact typedb|]. exists s. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
  - destruct args as [|a args]; [now apply leaf|].
    destruct (T.isApp raw) eqn:canonical; [exists None; split; [apply hasdef_ret|exact I]|].
    assert (correct : All (fun i => direct_check_contract (Σ := Σ) Γ i.1 i.2)
      (map (fun x => (x, direct_check declarations universes (trans_local Γ)
        (infer x (trans_local Γ)))) (a :: args))).
    { apply All_map. induction (a :: args) as [|x xs rest]; constructor.
      - apply (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion).
        now apply ih.
      - exact rest. }
    rw -(graded_mkApps_nonapp raw a args canonical).
    destruct (direct_data_head raw).
    + pose proof (checked := global Γ raw _ wfΓ correct).
      cbn [map fst] in checked. rw map_map in checked. cbn in checked. now rw map_id in checked.
    + pose proof (checked := direct_spine_correct wfΣ hInj hNorm hComparison translated conversion
        Γ raw _ _ (ih raw Γ wfΓ) correct).
      cbn [map fst] in checked. rw map_map in checked. cbn in checked. now rw map_id in checked.
  - exact (global Γ (T.tInd ind u) [] wfΓ All_nil).
  - exact (global Γ (T.tConstruct ind idx u) [] wfΓ All_nil).
  - match goal with |- direct_inference_correct _ (T.tCase _ _ _ ?brs)
        (direct_case _ _ _ _ _ _ _ _ _ _ _ ?inputs) =>
        assert (same : brs = map fst inputs) by (now rw map_map map_id); rw {1}same
    end.
    apply (direct_case_correct wfΣ hInj hNorm hComparison translated conversion
      valid_instance valid_instance_spec); [exact wfΓ| | | | | |].
    + now rw map_map map_id.
    + destruct type_info.(T.pinvert) as [indices|]; intros inversion same_indices;
        [inversion same_indices; now rw map_map map_id|discriminate].
    + apply All_app_inv.
      * apply All_map. induction (T.pparams type_info) as [|a rest tail]; constructor; [|exact tail].
        apply (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion). now apply ih.
      * destruct type_info.(T.pinvert) as [indices|]; [|constructor].
        apply All_map. induction indices as [|a rest tail]; constructor; [|exact tail].
        apply (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion). now apply ih.
    + intros Δ wfΔ. now apply ih.
    + now apply ih.
    + apply All_map. clear same. induction branches as [|b rest tail]; constructor; [|exact tail].
      intros Δ wfΔ. apply (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion).
      now apply ih.
  - apply (direct_projection_correct wfΣ hInj hNorm hComparison translated conversion).
    now apply ih.
Qed.
End Guarded.

Theorem direct_graded_static_correct raw : forall Γ, wf_local Σ Γ ->
    direct_inference_correct (Σ := Σ) Γ raw
      (direct_graded_static_guarded declarations universes valid_sort valid_instance
        (fun _ _ _ => false) raw (trans_local Γ)).
Proof.
  apply direct_graded_static_guarded_correct.
  apply direct_reject_recursive_guard_spec.
Qed.
End Correctness.

(** The standalone interface has no recursion certificate. *)
Definition direct_graded_static declarations universes valid_sort valid_instance
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_driver declarations universes} :=
  direct_graded_static_guarded declarations universes valid_sort valid_instance (fun _ _ _ => false).
