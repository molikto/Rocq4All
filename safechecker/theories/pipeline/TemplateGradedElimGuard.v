(* Distributed under the terms of the MIT license. *)
(** The concrete runtime entry uses the guard pair of the upstream
    eliminator model. Neither guard correspondence nor extra branch
    obligations are hypotheses of these corollaries. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuard PCUICFixElimGuardCorrect.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductiveCorrectness
  TemplateDirectGradedEnv TemplateExportPipeline TemplateGradedExportPipeline
  TemplateGradedKernel TemplateGradedCanonicity.
From MetaRocq.SafeChecker.ElimGuard Require Import TemplateFixElimGuard TemplateFixElimGuardCorrect.
From MetaRocq.Export Require ExportJsonEnv.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable
  PCUICFixElimGuard.elim_guard_checker elim_guard_checker_correct TemplateFixElimGuard.elim_guard_checker.
Local Open Scope type_scope.

Definition run_graded_elim := run_graded_main template_recursive_guard.

Section Kernel.
Context {cf : checker_flags} (assumptions : direct_kernel_assumptions).

Lemma graded_elim_resources : direct_inductive_resources template_recursive_guard.
Proof. exact (template_guard_resources assumptions). Qed.

Theorem graded_elim_total source : defined (run_graded_elim use_sprop source).
Proof. exact (graded_kernel_total _ graded_elim_resources source). Qed.

Theorem graded_elim_sound source out :
  run_graded_elim use_sprop source ↦ CheckAccepted out ->
  out = source /\
  exists raw input A, ExportJsonEnv.parse_env source = Some raw /\
    graded_entry raw = Some input /\ ∥ direct_program_witness raw input A ∥.
Proof. exact (graded_kernel_sound _ graded_elim_resources source out). Qed.

Definition graded_elim_canonicity := graded_kernel_canonicity _ graded_elim_resources.
End Kernel.
