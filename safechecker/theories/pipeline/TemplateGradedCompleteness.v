(* Distributed under the terms of the MIT license. *)
(** Completeness from parsed graded programs through the runtime entry.
    The exported reference has no explicit universe arguments. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuard PCUICFixElimGuardCorrect.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductiveCorrectness
  TemplateDirectGradedEnv TemplateExportPipeline TemplateGradedExportPipeline
  TemplateGradedElimGuard.
From MetaRocq.SafeChecker.ElimGuard Require Import TemplateFixElimGuard TemplateFixElimGuardCorrect.
From MetaRocq.Export Require ExportJsonEnv.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable
  PCUICFixElimGuard.elim_guard_checker elim_guard_checker_correct TemplateFixElimGuard.elim_guard_checker.
Local Open Scope type_scope.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICUsage PCUICGlobalTyping.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectGradedEnvComplete.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Kernel.
Context {cf : checker_flags} (assumptions : direct_kernel_assumptions).

Theorem graded_elim_complete source raw env kn A
    (parsed : ExportJsonEnv.parse_env source = Some raw)
    (translated : trans_global_env env = Some raw)
    (entry : graded_entry raw = Some (Ast.tConst kn []))
    (typed : graded_program env (tConst kn []) A)
    (ok : environment_fragment env) :
  run_graded_elim use_sprop source ↦ CheckAccepted source.
Proof.
  destruct (direct_graded_program_complete template_recursive_guard
    (graded_elim_resources assumptions) (template_guard_resources_complete assumptions)
    env raw _ _ typed translated ok eq_refl) as [T [s [run spec]]].
  unfold run_graded_elim, run_graded_main. rw parsed entry.
  eapply hasdef_bind; [exact run|apply hasdef_ret].
Qed.

Corollary graded_elim_accepts_definition source raw env kn c
    (parsed : ExportJsonEnv.parse_env source = Some raw)
    (translated : trans_global_env env = Some raw)
    (entry : graded_entry raw = Some (Ast.tConst kn []))
    (valid : graded_wf env)
    (ok : environment_fragment env)
    (decl : declared_constant env kn c)
    (inst : consistent_instance_ext (env, Monomorphic_ctx) c.(cst_universes) [])
    (runtime : runtime_definition c = true) :
  run_graded_elim use_sprop source ↦ CheckAccepted source.
Proof.
  refine (graded_elim_complete _ _ _ _ c.(cst_type)@[[]] parsed translated entry _ ok).
  exact (valid, graded_constant (Σ := (env, Monomorphic_ctx)) valid.1 [] MMany kn [] c
    localenv_nil decl inst runtime).
Qed.
End Kernel.
