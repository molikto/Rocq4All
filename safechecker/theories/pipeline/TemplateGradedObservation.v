(* Distributed under the terms of the MIT license. *)
(** Observe the program result using only constructor tags and grades
    from the original export. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICWeakeningEnvTyp PCUICAnnotatedTypingBoundary PCUICWfUniverses
  PCUICGlobalTyping PCUICConversionBoundary PCUICGlobalEnv PCUICUsage PCUICUsageTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICRuntimeErasure
  PCUICRuntimeSoundness PCUICRecursiveSoundness.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionAgreements
  TemplateConversionSimulations TemplateDirectCheck TemplateDirectConversionModel
  TemplateDirectEnvCheck TemplateDirectInductiveCorrectness TemplateDirectGraded
  TemplateDirectGradedEnv TemplateExportPipeline TemplateGradedExportPipeline.
From MetaRocq.SafeChecker Require Import TemplateDirectInductive TemplateDirectGradedProjection TemplateGradedElimGuard.
From MetaRocq.Export Require ExportJsonEnv ImportUnified.
Import ImportUnified(hasdef_ret_inv, hasdef_bind_inv, hasdef_fun).
Import TemplateConversionTranslation TemplateConversionSimulation.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.
Local Open Scope type_scope.
Set Default Goal Selector "!".

From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuard PCUICFixElimGuardCorrect.
Local Existing Instances elim_guard_checker elim_guard_checker_correct.

Definition exported_slots (md : E.mutual_inductive_body) (cd : E.constructor_body) :=
  List.rev (direct_slots MMany cd.(E.cstr_args) ++ direct_slots MMany md.(E.ind_params)).

Section Observation.
Context {cf : checker_flags} (kernel : direct_kernel_assumptions).

Theorem graded_export_constructor source out raw kn cb ind u rawargs rmd rid :
  run_graded_elim use_sprop source ↦ CheckAccepted out ->
  ExportJsonEnv.parse_env source = Some raw ->
  graded_entry raw = Some (Ast.tConst kn []) ->
  template_lookup raw.(E.declarations) kn = Some (E.ConstantDecl cb) ->
  AstUtils.decompose_app (subst_instance [] cb.(E.cst_type)) = (Ast.tInd ind u, rawargs) ->
  template_inductive raw.(E.declarations) ind = Some (rmd, rid) ->
  isCoFinite rmd.(E.ind_finite) = false ->
  Sort.is_sprop rid.(E.ind_sort) = false ->
  exists k cd, nth_error rid.(E.ind_ctors) k = Some cd /\
    ∥ ∑ env args n v fields,
      let Σ := (env, Monomorphic_ctx) : global_env_ext in
      (trans_global_env env = Some raw) * (map trans args = rawargs) *
      graded_program env (tConst kn []) (tInd ind u args) *
      whred Σ [] (tConst kn []) (tConstruct ind k v fields) *
      graded_typing Σ [] MMany (tConstruct ind k v fields) (tInd ind u args) *
      (forall more, execute env (n + more) (tConst kn []) =
        tConstruct ind k [] (erased_args env (exported_slots rmd cd) fields)) ∥.
Proof.
  intros accepted parsed entry found shape lookup finite relevant.
  destruct (graded_elim_canonicity kernel source out raw kn cb ind u rawargs rmd rid
    accepted parsed entry found shape lookup finite relevant)
    as [[env [args [n [k [v [fields [δ [[[[[[erased translated] program] trace] value] slots] stable]]]]]]]]].
  pose (Σ := (env, Monomorphic_ctx) : global_env_ext).
  assert (wfΣ : wf Σ) by exact program.1.1.
  pose proof (original := erased). unfold trans_global_env in erased.
  destruct (trans_global_decls env.(PCUICEnvironment.declarations)) as [ds|] eqn:decls;
    [|discriminate]. injection erased as <-.
  pose proof (contract := completed_direct_environment_contract (Σ := Σ) wfΣ ds decls).
  destruct (direct_inductive_lookup contract ind rmd rid lookup)
    as [md [id [[declared block] body]]].
  destruct (declared_inductive_to_gen (wfΣ := wfΣ) declared) as [hm hi].
  unfold declared_minductive_gen in hm. cbn in hm, hi.
  unfold runtime_constructor in slots. rw hm hi in slots.
  destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:chosen; [|discriminate].
  injection slots as <-.
  exists k. rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map chosen.
  eexists. split; [reflexivity|].
  apply sq. exists env, args, n, v, fields.
  split; [exact ((((original, translated), program), trace), value)|].
  assert (ctor : declared_constructor Σ (ind, k) md id cd) by now split.
  pose proof (wfΔ := conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) ctor).
  assert (params : rmd.(E.ind_params) = trans_local md.(ind_params)).
  { unfold trans_minductive_body in block. destruct (map_option_out _); inversion block. reflexivity. }
  rw (template_translated_sort _ _ _ _ _ _ body) in relevant.
  unfold exported_slots. cbn [trans_constructor_body E.cstr_args].
  rw direct_slots_abstract params.
  unfold constructor_grades, constructor_mode in stable.
  rw relevant -(direct_slots_trans _ _ wfΔ) in stable.
  unfold trans_local, app_context in stable. rw List.map_app direct_slots_append in stable.
  exact stable.
Qed.
(** An explicit negative verdict follows from totality and the constructor
    bound. It needs no semantic restrictions on axioms or supported blocks. *)
Corollary graded_empty_rejected source raw kn cb ind u rawargs rmd rid :
  ExportJsonEnv.parse_env source = Some raw ->
  graded_entry raw = Some (Ast.tConst kn []) ->
  template_lookup raw.(E.declarations) kn = Some (E.ConstantDecl cb) ->
  AstUtils.decompose_app (subst_instance [] cb.(E.cst_type)) = (Ast.tInd ind u, rawargs) ->
  template_inductive raw.(E.declarations) ind = Some (rmd, rid) ->
  isCoFinite rmd.(E.ind_finite) = false ->
  Sort.is_sprop rid.(E.ind_sort) = false ->
  rid.(E.ind_ctors) = [] ->
  run_graded_elim use_sprop source ↦ CheckRejected.
Proof.
  intros parsed entry found shape lookup finite relevant empty.
  pose proof (total := graded_elim_total kernel source).
  pose (answer := value _ total).
  assert (run : run_graded_elim use_sprop source ↦ answer)
    by (apply (proj2 (hasdef_equiv _ _ total)); reflexivity).
  assert (alternatives : answer = CheckAccepted source \/ answer = CheckRejected).
  { unfold run_graded_elim, run_graded_main in run. rw parsed entry in run.
    destruct (hasdef_bind_inv _ _ _ run) as [[A|] [_ returned]];
      apply hasdef_ret_inv in returned; [left|right]; congruence. }
  destruct alternatives as [yes|no]; [|now rw -no].
  rw yes in run.
  destruct (graded_export_constructor source source raw kn cb ind u rawargs rmd rid
    run parsed entry found shape lookup finite relevant) as [k [cd [chosen _]]].
  rw empty in chosen. now destruct k.
Qed.
End Observation.
