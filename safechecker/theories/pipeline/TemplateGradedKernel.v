(* Distributed under the terms of the MIT license. *)
(** Instantiate the graded pipeline with the same kernel assumptions as
    ordinary direct checking. There is no external recursive or inductive
    validator in this fragment. Keep the chosen flags in the conclusion. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckEliminations
  TemplateDirectEnvCheck TemplateDirectInductiveCorrectness TemplateDirectGradedEnv
  TemplateExportPipeline TemplateGradedExportPipeline.
From MetaRocq.Export Require ExportJsonEnv ImportUnified.
Import ImportUnified(hasdef_ret_inv, hasdef_bind_inv, hasdef_fun).
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Kernel.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (assumptions : direct_kernel_assumptions).

Local Lemma runtime_resources :
  direct_environment_resources (fun _ _ _ _ => false) direct_reject_inductive.
Proof.
  destruct assumptions as [inj norm compare].
  constructor; [exact inj|exact norm|exact compare| |apply direct_reject_inductive_correct].
  intros. apply direct_reject_recursive_guard_spec.
Qed.

Theorem graded_kernel_total source : defined (run_graded_main use_sprop source).
Proof.
  assert (certificate : direct_environment_certificate use_sprop
      (fun _ _ _ _ => false) direct_reject_inductive).
  { eapply certify_direct_environment with (cf := cf) (gcc := gcc); [reflexivity|exact runtime_resources]. }
  exact (run_graded_main_total _ _ _ certificate source).
Qed.

Theorem graded_kernel_sound source out :
  run_graded_main use_sprop source ↦ CheckAccepted out ->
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
  destruct (direct_graded_program_correct runtime_resources raw input) as [r [computed sound]].
  pose proof (agree := hasdef_fun _ _ _ computed run). now subst r.
Qed.
End Kernel.
