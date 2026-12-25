(* Distributed under the terms of the MIT license. *)
(** Instantiate the graded pipeline with the same kernel assumptions as
    ordinary direct checking. Reuse its staged guard contract for
    both ordinary declarations and inductive blocks. Keep the chosen flags in the conclusion. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCorrectness TemplateDirectGradedEnv
  TemplateExportPipeline TemplateGradedExportPipeline.
From MetaRocq.SafeChecker Require Import TemplateDirectInductive.
From MetaRocq.Export Require ExportJsonEnv ImportUnified.
Import ImportUnified(hasdef_ret_inv, hasdef_bind_inv, hasdef_fun).
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Kernel.
Context (guard : direct_staged_guard) {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (assumptions : direct_inductive_resources guard).

Theorem graded_kernel_total source : defined (run_graded_main guard use_sprop source).
Proof.
  apply (run_graded_main_total guard (gc := gc)).
  eapply certify_graded_kernel with (cf := cf) (gcc := gcc); [reflexivity|exact assumptions].
Qed.

Theorem graded_kernel_sound source out :
  run_graded_main guard use_sprop source ↦ CheckAccepted out ->
  out = source /\
  exists raw input A, ExportJsonEnv.parse_env source = Some raw /\
    graded_entry raw = Some input /\ ∥ direct_program_witness raw input A ∥.
Proof.
  unfold run_graded_main.
  destruct (ExportJsonEnv.parse_env source) as [raw|];
    [|intro bad; apply hasdef_ret_inv in bad; discriminate].
  destruct (graded_entry raw) as [input|] eqn:entry;
    [|intro bad; apply hasdef_ret_inv in bad; discriminate].
  intro accepted. destruct (hasdef_bind_inv _ _ _ accepted) as [[A|] [run returned]];
    apply hasdef_ret_inv in returned; [|discriminate].
  injection returned as same. split; [now symmetry|].
  exists raw, input, A. split; [reflexivity|]. split; [exact entry|].
  destruct (direct_graded_program_correct guard assumptions raw input) as [r [computed sound]].
  pose proof (agree := hasdef_fun _ _ _ computed run). now subst r.
Qed.
End Kernel.
