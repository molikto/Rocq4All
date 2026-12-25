(* Distributed under the terms of the MIT license. *)
(** The last declaration in the input file is the first in the checked
    environment. Checking its constant reference additionally requires
    a runtime body and a valid empty universe instance. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateDirectEnvCheck TemplateDirectGradedEnv
  TemplateExportPipeline.
From MetaRocq.SafeChecker Require Import TemplateDirectInductive.
From MetaRocq.Export Require ExportJsonEnv ImportUnified.
Import ImportUnified(hasdef_ret_inv, hasdef_bind_inv, hasdef_fun).
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.
Local Open Scope bs_scope.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition graded_entry (raw : Ast.Env.global_env) :=
  match raw.(Ast.Env.declarations) with
  | (kn, Ast.Env.ConstantDecl _) :: _ => Some (Ast.tConst kn [])
  | _ => None
  end.

Section Guarded.
Context (guard : direct_staged_guard).

Definition run_graded_main sprop source : partial checker_outcome :=
  match ExportJsonEnv.parse_env source with
  | None => p_ret CheckParseError
  | Some raw =>
    match graded_entry raw with
    | None => p_ret (CheckDeclined "expected a final constant declaration")
    | Some input =>
        p_bind (direct_graded_program guard sprop raw input)
          (fun answer => p_ret
            (match answer with Some _ => CheckAccepted source | None => CheckRejected end))
    end
  end.

Theorem run_graded_main_sound {gc : GuardChecker} sprop
    (certificate : graded_kernel_certificate guard sprop) source out :
  run_graded_main sprop source ↦ CheckAccepted out ->
  out = source /\
  exists raw input A, ExportJsonEnv.parse_env source = Some raw /\
    graded_entry raw = Some input /\
    ∥ ∑ cf : checker_flags, @direct_program_witness cf gc syntactic_positivity_criterion raw input A ∥.
Proof.
  unfold run_graded_main.
  destruct (ExportJsonEnv.parse_env source) as [raw|] eqn:parsed;
    [|intro bad; apply hasdef_ret_inv in bad; discriminate].
  destruct (graded_entry raw) as [input|] eqn:entry;
    [|intro bad; apply hasdef_ret_inv in bad; discriminate].
  intro accepted. destruct (hasdef_bind_inv _ _ _ accepted) as [[A|] [run returned]];
    apply hasdef_ret_inv in returned; [|discriminate].
  injection returned as same. split; [now symmetry|].
  exists raw, input, A. split; [reflexivity|]. split; [exact entry|].
  eapply (check_template_graded_program_sound guard _ _ _ certificate).
  apply (proj1 (hasdef_equiv _ _ _)). exact run.
Qed.

Theorem run_graded_main_total {gc : GuardChecker} sprop
    (certificate : graded_kernel_certificate guard sprop) source :
  defined (run_graded_main sprop source).
Proof.
  unfold run_graded_main.
  destruct (ExportJsonEnv.parse_env source) as [raw|]; [|exact I].
  destruct (graded_entry raw) as [input|]; [|exact I].
  exists (direct_graded_program_domain guard _ raw input certificate). exact I.
Qed.
End Guarded.
