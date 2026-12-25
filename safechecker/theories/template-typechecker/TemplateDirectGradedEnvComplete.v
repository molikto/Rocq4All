(* Distributed under the terms of the MIT license. *)
(** Completeness for the graded declaration walk. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames UniversesDec Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICWfUniverses PCUICEnvUniverses PCUICClosedTyp PCUICWeakeningEnv PCUICWeakeningEnvTyp
  PCUICUsage PCUICUsageTyping PCUICGlobalUsage PCUICGlobalTyping PCUICGlobalWeakening.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse
  PCUICRuntimeObservation PCUICRuntimeSoundness PCUICRecursiveSoundness PCUICResultSafety.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateDirectConversionModel TemplateDirectCheck TemplateDirectEnvCheck TemplateDirectGradedStatic
  TemplateDirectGraded TemplateDirectGradedBlock TemplateDirectInductive
  TemplateDirectInductiveCorrectness TemplateDirectCheckEliminations TemplateStaged.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckCompleteness TemplateDirectGradedAgreement
  TemplateDirectGradedComplete TemplateDirectGradedGuarded TemplateDirectGradedEnv.

Definition constant_fragment (Σ : global_env_ext) (c : constant_body) :=
  match c.(cst_quot), c.(cst_body) with
  | Some _, _ => false
  | None, None => true
  | None, Some b =>
    match direct_constant_mode c.(cst_relevance) c.(cst_mult) with
    | MZero => true
    | MMany => retained_domain c.(cst_type) b && runtime_fragment (Σ := Σ) b
    end
  end.

Section Declaration.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (decls : E.global_declarations)
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some decls).
Local Abbreviation model := (completed_direct_environment_contract wfΣ decls translated).
Local Abbreviation conv :=
  (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison decls translated).
Local Abbreviation sorts := (direct_sortb use_sprop (global_ext_levels Σ)).
Local Abbreviation instances := (direct_instanceb (global_ext_levels Σ) Σ).
Context (guard : bool -> E.context -> TB.mfixpoint T.term -> bool)
  (sound : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete : direct_recursive_guard_complete (Σ := Σ) guard).
Local Abbreviation settings := (graded_settings wfΣ hInj hHeads hNorm hComparison translated
  sorts (direct_sortb_spec Σ) guard sound complete).

Lemma direct_graded_constant_complete kn c
    (typed : on_constant_decl (lift_typing typing) Σ kn c)
    (used : check_declaration_usage Σ (ConstantDecl c) = true)
    (ok : constant_fragment Σ c = true) :
  direct_graded_constant decls (template_universes Σ) sorts instances guard
    (trans_constant_body c) ↦ Some tt.
Proof.
  destruct c as [A b u rel [quot|] height abbrev opaque grade]; [discriminate|].
  destruct typed as [[body [s [sa [[_ same]]]]] _].
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison model conv
    [] _ _ _ sa (graded_static_complete settings sa)) as [s' [run [le _]]].
  cbn in same.
  cbn [direct_graded_constant trans_constant_body E.cst_type E.cst_body
    E.cst_relevance E.cst_mult E.cst_quot cst_type cst_body cst_relevance cst_mult cst_quot].
  eapply direct_bind_some; [exact run|].
  rw (leq_relevance_eq le) same eqb_refl.
  destruct b as [b|]; [|apply hasdef_ret].
  change (Σ ⨾ [] ⊢ b : A) in body.
  change (argument settings [] b (direct_constant_mode rel grade) (trans A) ↦ Some tt).
  cbn [constant_fragment cst_quot cst_body cst_relevance cst_mult cst_type] in ok.
  destruct rel, grade; try exact (static_argument settings body A s body sa).
  apply Bool.andb_true_iff in ok as [data frag].
  apply Bool.andb_true_iff in used as [_ usage].
  exact (retained_argument_complete settings body data
    (runtime_fragment_complete settings (body, usage) frag) A s body sa).
Qed.
End Declaration.
From MetaRocq.SafeChecker Require Import TemplateInductiveCheck TemplateNestedInductive
  TemplateDirectGradedInductive.
From MetaRocq.SafeChecker.SyntacticPositivity Require Import TemplateSyntacticPositivityCorrect.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.

Section Environment.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (guard : direct_staged_guard)
  (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard).

(** The syntactic positivity certificate is the upstream condition for
    nested inductives. The field test excludes computational let fields. *)
Lemma direct_graded_block_complete (Σ : global_env_ext) decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    {retro : RetroknowledgeWellformed Σ} kn md raw
    (own : md.(ind_universes) = Σ.2)
    (fresh : fresh_global kn Σ.1.(declarations))
    (levels : on_udecl Σ.1.(universes) md.(ind_universes))
    (valid : on_inductive (lift_typing typing) Σ kn md)
    (positive : positive_inductive Σ kn md)
    (erased : trans_minductive_body kn md = Some raw)
    (fields : graded_block_fields raw = true) :
  direct_graded_block guard use_sprop (direct_raw_ext Σ decls) kn raw ↦ Some tt.
Proof.
  assert (rawOwn : raw.(E.ind_universes) = Σ.2).
  { unfold trans_minductive_body in erased. destruct (map_option_out _) as [bs|]; [|discriminate].
    injection erased as <-. exact own. }
  destruct (graded_inductive_total guard template_syntactic_positivity_check
    (ltac:(intros; unfold template_syntactic_positivity_check; eexists; apply hasdef_ret))
    resources Σ decls wfΣ translated kn raw rawOwn) as [result run].
  pose proof (accepted := nested_inductive_execution_complete guard resources complete
    template_syntactic_positivity_check syntactic_positivity_condition template_syntactic_positivity_complete
    Σ decls wfΣ translated kn md raw result own fresh levels valid positive erased run).
  subst result. unfold direct_graded_block. eapply direct_bind_some; [exact run|].
  rw (proj2 (graded_block_equal_spec raw raw) eq_refl) fields. apply hasdef_ret.
Qed.
End Environment.
