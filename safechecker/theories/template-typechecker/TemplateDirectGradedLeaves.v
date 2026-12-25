(* Distributed under the terms of the MIT license. *)
(** Completeness for raw references, including alternative annotated
    witnesses hidden by the erasure of universe lifts. *)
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
  TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectGraded.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition reference (raw : T.term) :=
  match raw with T.tRel _ | T.tConst _ _ => true | _ => false end.

Definition reference_code (raw : T.term) :=
  match raw with
  | T.tRel n => tRel n
  | T.tConst kn inst => tConst kn inst
  | _ => tRel 0
  end.

(** Any runtime witness for this raw syntax gives one for the
    unadorned reference. Its type may have been raised. *)
Lemma reference_inversion {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ t A} :
  graded_typing Σ Γ MMany t A -> reference (trans t) = true ->
  ∑ B, graded_typing Σ Γ MMany (reference_code (trans t)) B.
Proof.
  revert A. induction t; intros A [ht use] ref;
    cbn [trans reference] in ref; try discriminate; try solve [eexists; exact (ht, use)].
  - destruct (inversion_tUp ht) as [ha _]. exact (IHt _ (ha, use) ref).
  - destruct (trans t3); discriminate.
  - destruct args; discriminate.
  - destruct args; discriminate.
Qed.

Section Complete.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : E.global_declarations}
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (translated : direct_environment_contract Σ declarations signatures)
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (instances : forall u inst, valid_instance u inst = true <-> consistent_instance_ext Σ u inst)
    (guard : bool -> E.context -> TB.mfixpoint T.term -> bool).
Local Abbreviation runtime :=
  (template_direct_runtime_guarded declarations (template_universes Σ) valid_sort valid_instance guard).

Lemma reference_complete {Γ raw t A} :
  reference raw = true -> graded_typing Σ Γ MMany t A -> trans t = raw ->
  exists B, runtime raw (trans_local Γ) ↦ Some B.
Proof.
  intros ref ht eq.
  pose proof (inv := reference_inversion ht (eq_ind_r (fun r => reference r = true) ref eq)).
  rw eq in inv. destruct inv as [B [typed use]].
  destruct raw; try discriminate; cbn [reference_code] in typed, use.
  - change (available (context_grades Γ) n = true) in use.
    unfold available, context_grades in use. rw nth_error_map in use.
    cbn [template_direct_runtime_guarded]. rw /trans_local nth_error_map.
    destruct (nth_error Γ n) as [d|] eqn:hd; [|discriminate].
    cbn [option_map] in use |- *. rw (direct_local_grade Γ n d (typing_wf_local typed) hd).
    destruct (declaration_grade d); [discriminate|eexists; apply hasdef_ret].
  - destruct (inversion_tConst (wfΣ := wfΣ) typed) as [cb [_ [decl inst]]].
    change (runtime_constant Σ c = true) in use.
    rw (declared_runtime_constant wfΣ decl) in use.
    cbn [template_direct_runtime_guarded]. unfold direct_runtime_constant.
    rw (template_view_constant _ _ (@direct_environment_view cf Σ declarations signatures translated) _ _ decl).
    destruct cb as [X [b|] univs rel quot height abbrev opaque grade];
      destruct grade, rel; try discriminate; eexists.
    exact (direct_constant_complete translated valid_instance instances _ _ _ decl inst).
Qed.

Context {retro : RetroknowledgeWellformed Σ}
    (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    (conversion : direct_conversion_contract Σ declarations backend)
    (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
    (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).

Theorem reference_iff {Γ raw} (local : wf_local Σ Γ) (ref : reference raw = true) :
  (exists B, runtime raw (trans_local Γ) ↦ Some B) <->
    ∥ ∑ t A, graded_typing Σ Γ MMany t A * (trans t = raw) ∥.
Proof.
  split.
  - intros [B run].
    destruct (template_direct_runtime_guarded_correct wfΣ hInj hNorm hComparison
      translated conversion valid_sort valid_instance sorts instances guard guard_sound raw Γ local)
      as [r [hr accepted]].
    pose proof (same := direct_hasdef_unique _ _ _ hr run). subst r.
    destruct accepted as [[t [A [w _]]]]. exact (sq (t; A; w)).
  - intros [[t [A [typed eq]]]]. exact (reference_complete ref typed eq).
Qed.
End Complete.
