(* Distributed under the terms of the MIT license. *)
(** Retained recursive arguments survive translation. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping
  PCUICFixTyping PCUICFixObligation PCUICCtxInst PCUICContextSubst PCUICGlobalTyping PCUICConversionBoundary
  PCUICWeakeningEnvTyp PCUICCases PCUICEquality PCUICAnnotatedSpine PCUICCaseInstantiation PCUICRenameTyp
  PCUICLiftSubst PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICProductChains
  PCUICUsageFix PCUICRuntimeGlobals.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionAgreements TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck
  TemplateDirectCheckApplication TemplateAnnotationSearch TemplateStaged TemplateCaseTyping
  TemplateDirectGradedArguments TemplateDirectCheckEliminations TemplateBidirectional
  TemplateRecursiveTyping TemplateDirectGradedStatic TemplateDirectGradedCase.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
From MetaRocq.SafeChecker Require Import TemplateDirectGradedFix TemplateDirectCheckCompleteness.

Section Slots.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

Lemma direct_slot_complete A : forall Γ s i,
  Σ ⨾ Γ ⊢ A : tSort s -> retained_slot i A = true ->
  direct_retained_slot i (trans A) = true.
Proof.
  induction A; intros Γ rr decreasing sorted slot; destruct decreasing; try discriminate slot.
  all: destruct (inversion_tProd sorted) as [dom cod].
  all: cbn [retained_slot trans direct_retained_slot] in *.
  - now rw (direct_grade_spec _ _ (vass_s_rel dom)).
  - now apply (IHA2 _ _ _ cod).
Qed.

Lemma direct_rec_guards_complete Γ ds
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds) :
    rec_guards ds = true -> direct_rec_guards (map template_erased_definition ds) = true.
Proof.
  induction types as [|d ds ty tys ih]; [reflexivity|].
  unfold direct_rec_guards, rec_guards. cbn [forallb map].
  move/andP=> [head rest]. apply andb_true_iff. split; [|now apply ih].
  change (at_grade (direct_grade d.(dname))
    (direct_retained_slot d.(rarg) (trans d.(dtype))) = true).
  rw (direct_grade_spec _ _ (recursive_declaration_relevance ty)).
  unfold rec_grade in head. destruct (runtime_grade d.(dname) d.(dsort)); [reflexivity|].
  exact (direct_slot_complete _ _ _ _ (recursive_declaration_type ty) head).
Qed.
End Slots.
