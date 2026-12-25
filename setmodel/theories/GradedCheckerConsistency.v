(* Distributed under the terms of the MIT license. *)
(** The exported program, its runtime usage certificate and the semantic
    interpretation share one reconstruction of the raw declarations. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalTyping PCUICUsageTyping.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuard PCUICFixElimGuardCorrect.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCorrectness TemplateExportPipeline
  TemplateGradedExportPipeline TemplateGradedElimGuard.
From MetaRocq.Export Require ExportJsonEnv.
From MetaRocq.SetModel Require Import SetTheory ConsistencySpec SetModelInstantiation.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable
  elim_guard_checker elim_guard_checker_correct.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Module GradedConsistency (Z : IZFU) (C : ChoiceOp Z).
Module Import M := SetModelInstantiation.Instances Z C.
Import M.Core.

Section Checker.
Context {cf : checker_flags} (kernel : direct_kernel_assumptions).

Definition supported_model (env : global_env) t T :=
  env.(retroknowledge) = Retroknowledge.empty ->
  only_supported env ->
  all_axioms_semantically_valid env ->
  let Σ := (env, Monomorphic_ctx) : global_env_ext in
  (env_model env *
   Pty Σ (genv_of env.(declarations)) [] t T *
   (forall na s p, Sort.is_propositional s = true ->
     Σ ⨾ [] ⊢ p : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False) *
   (forall ind u args p md id, declared_inductive env ind md id ->
     id.(ind_ctors) = [] -> Σ ⨾ [] ⊢ p : tInd ind u args -> False))%type.

Theorem graded_export_model source out :
  run_graded_elim use_sprop source ↦ CheckAccepted out ->
  exists raw input, ExportJsonEnv.parse_env source = Some raw /\
    graded_entry raw = Some input /\
    ∥ ∑ env t T, graded_program env t T * (trans_global_env env = Some raw) *
        (trans t = input) * supported_model env t T ∥.
Proof.
  intro accepted.
  destruct (graded_elim_sound kernel source out accepted)
    as [_ [raw [input [A [parsed [entry [[env [t [T [[[[program translated] erased] _] _]]]]]]]]]]].
  exists raw, input. split; [exact parsed|]. split; [exact entry|].
  apply sq. exists env, t, T. split; [exact ((program, translated), erased)|].
  intros retro supported axioms.
  pose (Σ := (env, Monomorphic_ctx) : global_env_ext).
  assert (wfΣ : wf_ext Σ) by (apply on_global_env_ext_empty_ext; exact program.1.1).
  destruct (soundness_of_semantic_instance syntactic_elim Σ retro wfΣ supported axioms)
    as [model [sound _]].
  split; [split; [exact (model, sound [] t T program.2.1)|]|].
  - intros na s p. exact (consistency_of_semantic_instance syntactic_elim Σ na s p
      retro wfΣ supported axioms).
  - intros ind u args p md id. exact (empty_inductive_of_semantic_instance syntactic_elim
      Σ ind u args p md id retro wfΣ supported axioms).
Qed.
End Checker.
End GradedConsistency.
