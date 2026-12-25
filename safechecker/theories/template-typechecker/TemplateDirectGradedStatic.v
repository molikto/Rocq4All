(* Distributed under the terms of the MIT license. *)
(** Keep products explicit so the recursive guard recovers a witness
    with the original binder spine. Elsewhere delegate to Rocq4All and
    require its checked view to be identical to the requested syntax. *)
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

Definition static_exact (raw : T.term) (Γ : E.context) :=
  if TemplateSyntaxEquality.eqb_template_term (direct_cast_view declarations valid_instance raw) raw
  then template_direct_infer_terms declarations universes valid_sort valid_instance guard raw Γ
  else p_ret None.

Fixpoint direct_graded_static_guarded (raw : T.term) (Γ : E.context) : partial (option T.term) :=
  match raw with
  | T.tProd na A B =>
      direct_product declarations universes Γ na A (direct_graded_static_guarded A Γ)
        (fun _ => direct_graded_static_guarded B (E.vass na A :: Γ))
  | T.tSort _ => template_direct_infer declarations universes valid_sort valid_instance raw Γ
  | _ => static_exact raw Γ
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

Lemma static_exact_correct raw Γ (wfΓ : wf_local Σ Γ) :
    direct_inference_correct (Σ := Σ) Γ raw
      (static_exact declarations universes valid_sort valid_instance guard raw (trans_local Γ)).
Proof.
  unfold static_exact.
  destruct (TemplateSyntaxEquality.eqb_template_term_spec (direct_cast_view declarations valid_instance raw) raw)
    as [same|different]; [|exists None; split; [apply hasdef_ret|exact I]].
  pose proof (correct := template_direct_infer_terms_view_correct wfΣ hInj hNorm hComparison
    translated conversion valid_sort valid_instance valid_sort_spec valid_instance_spec guard guard_sound raw Γ wfΓ).
  now rw same in correct.
Qed.

Theorem direct_graded_static_guarded_correct raw : forall Γ, wf_local Σ Γ ->
    direct_inference_correct (Σ := Σ) Γ raw (infer raw (trans_local Γ)).
Proof.
  pose proof (leaf := template_direct_infer_correct wfΣ hInj hNorm hComparison translated conversion
    valid_sort valid_instance valid_sort_spec valid_instance_spec).
  revert raw. fix ih 1. intros raw Γ wfΓ. destruct raw;
    cbn [direct_graded_static_guarded]; try solve [apply static_exact_correct; assumption].
  - apply leaf. exact wfΓ.
  - apply (direct_product_correct wfΣ hInj hNorm hComparison translated conversion); [now apply ih|].
    intros sa A typedA erasedA rel.
    rw -erasedA -(trans_local_assumption na sa A Γ).
    apply ih. apply All_local_env_snoc; [exact wfΓ|].
    split; [exact tt|]. exists sa. split; [exact typedA|].
    constructor; split; [reflexivity|exact rel].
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
