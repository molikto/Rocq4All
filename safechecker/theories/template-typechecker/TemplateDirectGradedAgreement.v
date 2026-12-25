(* Distributed under the terms of the MIT license. *)
(** Static checking agrees with Rocq4All on every typed translation. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICConversionBoundary
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping PCUICGlobalTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICProductChains.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckApplication TemplateDirectCheckCompleteness TemplateDirectGradedStatic.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Agreement.
Context (declarations : E.global_declarations) (universes : template_universe_comparison)
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_driver declarations universes}
    (guard : bool -> E.context -> TB.mfixpoint T.term -> bool).

Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation graded :=
  (direct_graded_static_guarded declarations universes valid_sort valid_instance guard).
Local Abbreviation original :=
  (template_direct_infer_terms declarations universes valid_sort valid_instance guard).

Lemma static_agreement : forall raw Γ,
  view raw = raw -> graded raw Γ = original raw Γ.
Proof.
  fix ih 1. intros raw Γ same. destruct raw;
    cbn [direct_graded_static_guarded]; try reflexivity;
    try solve [unfold static_exact; now rw (TemplateSyntaxEquality.eqb_template_term_physical _ _ same)].
  cbn [direct_cast_view] in same. injection same as a b.
  cbn [template_direct_infer_terms].
  now rw (ih _ Γ a) (ih _ (E.vass _ _ :: Γ) b) a.
Qed.
End Agreement.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (settings : direct_complete_settings Σ).

Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation signatures := settings.(direct_complete_signatures).
Local Abbreviation backend := settings.(direct_complete_backend).
Definition infer_static :=
  @direct_graded_static_guarded declarations (template_universes Σ)
    settings.(direct_complete_sort) settings.(direct_complete_instance)
    signatures backend settings.(direct_complete_guard).

(** The same sorted, cumulative result as the ungraded algorithm. *)
Lemma typed_static_agreement {Γ t A} (typed : Σ ⨾ Γ ⊢ t : A) :
  infer_static (trans t) (trans_local Γ) =
    @template_direct_infer_terms declarations (template_universes Σ) signatures backend
      settings.(direct_complete_sort) settings.(direct_complete_instance)
      settings.(direct_complete_guard) (trans t) (trans_local Γ).
Proof.
  unfold infer_static. apply static_agreement. exact (direct_cast_view_typed_erasure settings typed).
Qed.

Theorem graded_static_complete {Γ t A} (typed : Σ ⨾ Γ ⊢ t : A) :
  direct_inference_accepts Σ Γ t (infer_static (trans t) (trans_local Γ)).
Proof.
  rw (typed_static_agreement typed). exact (template_direct_infer_terms_complete settings typed).2.
Qed.
End Completeness.
