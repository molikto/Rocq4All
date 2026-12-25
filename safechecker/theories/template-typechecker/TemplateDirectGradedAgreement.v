(* Distributed under the terms of the MIT license. *)
(** Reuse upstream completeness on the part of static inference where
    both algorithms perform the same checks. *)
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

(** A syntactic test on Template. An application of a data head must
    supply its entire telescope. Its head need not pass in isolation. *)
Fixpoint direct_fragment (raw : T.term) : bool :=
  match raw with
  | T.tRel _ | T.tSort _ | T.tConst _ _ => true
  | T.tProd _ A B | T.tLambda _ A B => direct_fragment A && direct_fragment B
  | T.tLetIn _ b A t => direct_fragment A && direct_fragment b && direct_fragment t
  | T.tProj _ t => direct_fragment t
  | T.tInd _ _ | T.tConstruct _ _ _ => direct_saturated declarations raw 0
  | T.tApp f ((_ :: _) as args) =>
      (if direct_data_head f then direct_saturated declarations f #|args|
       else direct_fragment f) && forallb direct_fragment args
  | _ => false
  end.

Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation graded :=
  (direct_graded_static_guarded declarations universes valid_sort valid_instance guard).
Local Abbreviation original :=
  (template_direct_infer_terms declarations universes valid_sort valid_instance guard).

Lemma fragment_view : forall raw, direct_fragment raw = true -> view raw = raw.
Proof.
  fix ih 1. intros raw. destruct raw; cbn [direct_fragment direct_cast_view];
    try discriminate; try reflexivity.
  - rw Bool.andb_true_iff. intros [a b]. now rw (ih _ a) (ih _ b).
  - rw Bool.andb_true_iff. intros [a b]. now rw (ih _ a) (ih _ b).
  - rw !Bool.andb_true_iff. intros [[a b] t]. now rw (ih _ a) (ih _ b) (ih _ t).
  - destruct args as [|a args]; [discriminate|].
    rw Bool.andb_true_iff. intros [f xs]. destruct (T.isApp raw) eqn:ap; [reflexivity|].
    assert (same : map view (a :: args) = a :: args).
    { clear f. induction (a :: args) as [|x l tail]; [reflexivity|].
      cbn [forallb] in xs. apply Bool.andb_true_iff in xs as [xok rest].
      cbn [map]. now rw (ih _ xok) (tail rest). }
    rw same. destruct (direct_data_head raw) eqn:data.
    + rw f. now apply graded_mkApps_nonapp.
    + destruct (direct_saturated _ _ _); [|rw (ih _ f)]; now apply graded_mkApps_nonapp.
  - intro sat. unfold direct_global_checked_view. now rw sat.
  - intro sat. unfold direct_global_checked_view. now rw sat.
  - intro ok. now rw (ih _ ok).
Qed.

Lemma fragment_static : forall raw Γ,
  direct_fragment raw = true -> graded raw Γ = original raw Γ.
Proof.
  fix ih 1. intros raw Γ. destruct raw;
    cbn [direct_fragment direct_graded_static_guarded template_direct_infer_terms];
    try discriminate; try reflexivity.
  - rw Bool.andb_true_iff. intros [a b].
    now rw (fragment_view _ a) (ih _ Γ a) (ih _ (E.vass _ _ :: Γ) b).
  - rw Bool.andb_true_iff. intros [a b].
    now rw (fragment_view _ a) (ih _ Γ a) (ih _ (E.vass _ _ :: Γ) b).
  - rw !Bool.andb_true_iff. intros [[a b] t]. unfold direct_check_with.
    now rw (fragment_view _ a) (fragment_view _ b) (ih _ Γ a) (ih _ Γ b)
      (ih _ (E.vdef _ _ _ :: Γ) t).
  - destruct args as [|a args]; [discriminate|].
    rw Bool.andb_true_iff. intros [f xs]. destruct (T.isApp raw); [reflexivity|].
    assert (same :
      map (fun x => (x, direct_check declarations universes Γ (graded x Γ))) (a :: args) =
      map (fun x => (view x, direct_check_with declarations universes valid_instance original x Γ)) (a :: args)).
    { clear f. induction (a :: args) as [|x l tail]; [reflexivity|].
      cbn [forallb] in xs. apply Bool.andb_true_iff in xs as [xok rest].
      cbn [map]. rw (tail rest). unfold direct_check_with. now rw (fragment_view _ xok) (ih _ Γ xok). }
    rw same. destruct (direct_data_head raw) eqn:data.
    + now rw f.
    + assert (sat : direct_saturated declarations raw #|a :: args| = false)
        by (destruct raw; try reflexivity; discriminate).
      now rw sat (ih _ Γ f).
  - intro sat. unfold direct_global_infer. now rw sat.
  - intro sat. unfold direct_global_infer. now rw sat.
  - intro ok. now rw (fragment_view _ ok) (ih _ Γ ok).
Qed.
End Agreement.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (settings : direct_complete_settings Σ).

Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation signatures := settings.(direct_complete_signatures).
Local Abbreviation backend := settings.(direct_complete_backend).
Definition in_fragment := @direct_fragment declarations signatures.
Definition infer_static :=
  @direct_graded_static_guarded declarations (template_universes Σ)
    settings.(direct_complete_sort) settings.(direct_complete_instance)
    signatures backend settings.(direct_complete_guard).

(** The same sorted, cumulative result as the ungraded algorithm. *)
Theorem fragment_static_complete {Γ t A} (typed : Σ ⨾ Γ ⊢ t : A)
    (supported : in_fragment (trans t) = true) :
  direct_inference_accepts Σ Γ t (infer_static (trans t) (trans_local Γ)).
Proof.
  unfold infer_static. rw fragment_static; [exact supported|].
  exact (template_direct_infer_terms_complete settings typed).2.
Qed.
End Completeness.
