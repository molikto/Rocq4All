(* Distributed under the terms of the MIT license. *)
(** Definedness of the upstream inductive checker with a total positivity
    test. Its existing soundness theorem can then be used on the result. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICGuardSpecification PCUICEnvUniverses PCUICWfUniverses PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComparisonInduction PCUICChainCollapse.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectEnvCheck TemplateDirectInductive TemplateDirectInductiveCorrectness
  TemplateDirectArityCheck TemplateDirectConstructorCheck TemplateStaged TemplateConversionEnvironmentModel TemplateRecursiveInstances
  TemplatePositivitySpecification TemplateInductiveCheck TemplateNestedInductive.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma graded_bind_total {A B} (p : partial (option A)) (f : A -> partial (option B)) a :
  p ↦ Some a -> (exists r, f a ↦ r) -> exists r, direct_bind p f ↦ r.
Proof. intros run [r done]. exists r. now eapply direct_bind_some; eassumption. Qed.

Section Bodies.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ : global_env_ext) {retro : RetroknowledgeWellformed Σ} kn md
  (wfΣ : wf Σ) (wfAr : wf (arities_env Σ kn md)) (own : md.(ind_universes) = Σ.2)
  (hInj : DeepTypeCtorInjStatement (arities_env Σ kn md))
  (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md))
  (hComparison : DeclarativeComparisonInjectivity (arities_env Σ kn md))
  ds (translated : staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort (arities_env Σ kn md) s)
  guard (guarded : direct_recursive_guard_spec (Σ := arities_env Σ kn md) guard).

Lemma graded_inductive_bodies_total i bodies raws
    (selected : Alli (fun j body => nth_error md.(ind_bodies) j = Some body) i bodies) :
  exists result, check_inductive_bodies ds (template_positivity_environment_of Σ.1)
    (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md)
    valid_sort guard kn (trans_mutual_signature md) i (map trans_inductive_signature bodies) raws ↦ result.
Proof.
  induction selected as [i|i body bodies found selected ih] in raws |- *;
    destruct raws as [|raw raws]; cbn [map check_inductive_bodies];
    try solve [eexists; apply hasdef_ret].
  destruct (direct_pending_metadata Σ kn md wfΣ wfAr own i body found)
    as [[valid declared consistent parameters indices sort wfparams wfindices]].
  pose proof (contract := staged_direct_environment_contract wfAr ds translated).
  destruct (direct_block_constructors_correct wfAr hInj hNorm hComparison contract
    (staged_direct_conversion_contract wfAr hInj (comparison_neutral_injectivity hComparison) hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md))
    sorts (direct_instanceb_spec _ _) guard guarded kn #|md.(ind_bodies)| i (abstract_ind_instance md)
    md.(ind_params) body.(ind_indices) (arities_decl md) (arities_body body) raw.(Ast.Env.ind_ctors)
    declared consistent parameters indices wfparams wfindices) as [[datas|] [computed _]].
  all: unfold TemplateInductiveCheck.check_inductive_body, staged_block_constructors, staged_prepared_block_constructors;
    cbv beta iota zeta delta [trans_mutual_signature trans_inductive_signature signature_bodies
      signature_params signature_universes signature_indices]; rw length_map (staged_summary_translated _ _ translated).
  2: { exists None. apply direct_bind_none. now apply direct_bind_none. }
  match goal with |- context [direct_bind (direct_bind ?p ?f) _] =>
    assert (finishes : exists r, direct_bind p f ↦ r)
      by (eapply graded_bind_total; [exact computed|]; cbv beta;
          unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata;
          destruct (_ && _); eexists; apply hasdef_ret)
  end.
  destruct finishes as [[head|] run]; [|exists None; now apply direct_bind_none].
  eapply graded_bind_total; [exact run|].
  destruct (ih raws) as [[tail|] executed].
  - eexists. eapply direct_bind_some; [exact executed|apply hasdef_ret].
  - exists None. now apply direct_bind_none.
Qed.
End Bodies.

Theorem graded_inductive_total {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (positivity : template_positivity_check)
    (total : forall ds env kn md, exists r, positivity ds env kn md ↦ r)
    (resources : direct_inductive_resources guard) (Σ : global_env_ext) decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn raw (own : raw.(Ast.Env.ind_universes) = Σ.2) {hretroW : RetroknowledgeWellformed Σ} :
  exists result, check_inductive use_sprop guard positivity (direct_raw_ext Σ decls) kn raw ↦ result.
Proof.
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  pose proof (guarded Σ _ wfΣ prefix) as guardPrefix.
  unfold check_inductive, check_inductive_with_arities, direct_raw_ext, direct_prefix. cbn.
  unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. rw own.
  destruct (direct_arities_correct wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
    (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
    (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls)) guardPrefix kn raw own)
    as [[signature|] [computed accepted]].
  all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
  2: { exists None. now apply direct_bind_none. }
  destruct accepted as [[md [[[wfAr erased] sameUniverses] surfaceMd]]]. subst signature.
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  destruct (injectivity _ wfAr) as [hInjAr], (normalization _ wfAr) as [hNormAr],
    (comparison _ wfAr) as [hComparisonAr].
  pose proof (guarded _ _ wfAr pending) as guardPending.
  eapply graded_bind_total; [exact computed|]. cbv beta.
  rw check_prepared_inductive_bodies_prepare.
  destruct (graded_inductive_bodies_total Σ kn md wfΣ wfAr sameUniverses
    hInjAr hNormAr hComparisonAr _ pending
    (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md)))
    (direct_sortb_spec (arities_env Σ kn md)) _ guardPending 0 md.(ind_bodies)
    raw.(Ast.Env.ind_bodies) (direct_all_bodies_selected md.(ind_bodies)))
    as [[bodies|] checked].
  2: { exists None. now apply direct_bind_none. }
  eapply graded_bind_total; [exact checked|]. cbv beta.
  destruct (template_inductive_formation_okb _ _); [|eexists; apply hasdef_ret].
  match goal with |- context [positivity ?ds ?env ?k ?m] =>
    destruct (total ds env k m) as [verdict done]
  end.
  eexists. eapply hasdef_bind; [exact done|apply hasdef_ret].
Qed.
