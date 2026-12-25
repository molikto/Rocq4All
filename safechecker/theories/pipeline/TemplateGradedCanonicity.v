(* Distributed under the terms of the MIT license. *)
(** Recover the exact entry constant selected by the exported checker.
    Inverting its successful lookup avoids assuming that translation is
    injective on terms with erased universe lifts. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICWeakeningEnvTyp PCUICAnnotatedTypingBoundary PCUICWfUniverses
  PCUICGlobalTyping PCUICUsage PCUICUsageTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICRuntimeErasure
  PCUICRuntimeSoundness PCUICRecursiveSoundness.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionAgreements
  TemplateConversionSimulations TemplateDirectCheck TemplateDirectConversionModel
  TemplateDirectEnvCheck TemplateDirectInductiveCorrectness TemplateDirectGraded
  TemplateDirectGradedEnv TemplateExportPipeline TemplateGradedExportPipeline.
From MetaRocq.SafeChecker Require Import TemplateDirectInductive.
From MetaRocq.Export Require ExportJsonEnv ImportUnified.
Import ImportUnified(hasdef_ret_inv, hasdef_bind_inv, hasdef_fun).
Import TemplateConversionTranslation TemplateConversionSimulation.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Kernel.
Context (guard : direct_staged_guard) {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (assumptions : direct_inductive_resources guard).

Lemma graded_kernel_entry source out raw kn cb :
  run_graded_main guard use_sprop source ↦ CheckAccepted out ->
  ExportJsonEnv.parse_env source = Some raw ->
  graded_entry raw = Some (Ast.tConst kn []) ->
  template_lookup raw.(E.declarations) kn = Some (E.ConstantDecl cb) ->
  ∥ ∑ env T, graded_program env (tConst kn []) T *
      (trans_global_env env = Some raw) *
      (trans T = subst_instance [] cb.(E.cst_type)) ∥.
Proof.
  unfold run_graded_main. intros accepted parsed entry found.
  rw parsed entry in accepted.
  destruct (hasdef_bind_inv _ _ _ accepted) as [[A|] [run returned]].
  2: { apply hasdef_ret_inv in returned. discriminate. }
  unfold direct_graded_program, direct_bind in run.
  destruct (hasdef_bind_inv _ _ _ run) as [[[]|] [checked inferred]].
  2: { apply hasdef_ret_inv in inferred. discriminate. }
  destruct (direct_graded_environment_correct guard assumptions raw) as [r [computed sound]].
  pose proof (same := hasdef_fun _ _ _ computed checked). subst r.
  destruct sound as [[env [[graded erased] _]]].
  pose (Σ := (env, Monomorphic_ctx) : global_env_ext).
  assert (wfΣ : wf Σ) by exact graded.1.
  pose proof (original := erased). unfold trans_global_env in erased.
  destruct (trans_global_decls env.(PCUICEnvironment.declarations)) as [ds|] eqn:decls;
    [|discriminate]. injection erased as <-.
  cbn [E.declarations] in found.
  cbn [E.declarations E.universes E.retroknowledge template_direct_runtime_guarded] in inferred.
  destruct (direct_runtime_constant ds kn) eqn:allowed.
  2: { apply hasdef_ret_inv in inferred. discriminate. }
  unfold direct_constant in inferred. rw found in inferred.
  apply hasdef_ret_inv in inferred.
  destruct (direct_instanceb _ _ _ _) eqn:valid; [|discriminate].
  pose proof (contract := completed_direct_environment_contract (Σ := Σ) wfΣ ds decls).
  destruct (direct_global_lookup contract kn _ found) as [[cd|md] [declared translated]].
  2: { cbn [trans_global_decl] in translated. destruct (trans_minductive_body kn md); discriminate. }
  cbn [trans_global_decl] in translated. injection translated as <-.
  apply sq. exists env, (subst_instance [] cd.(cst_type)).
  split; [split; [split; [exact graded|]|exact original]|apply trans_subst_instance].
  split; [|exact (direct_runtime_constant_sound contract kn allowed)].
  apply type_Const; [exact localenv_nil|now apply declared_constant_from_gen|].
  exact (proj1 (direct_instanceb_spec _ _ _ _) valid).
Qed.

(** All shape and relevance premises concern the parsed Template data.
    The source constructor and the machine result agree on their tag and
    on every retained field, for every sufficiently large fuel budget. *)
Theorem graded_kernel_canonicity source out raw kn cb ind u rawargs rmd rid :
  run_graded_main guard use_sprop source ↦ CheckAccepted out ->
  ExportJsonEnv.parse_env source = Some raw ->
  graded_entry raw = Some (Ast.tConst kn []) ->
  template_lookup raw.(E.declarations) kn = Some (E.ConstantDecl cb) ->
  AstUtils.decompose_app (subst_instance [] cb.(E.cst_type)) = (Ast.tInd ind u, rawargs) ->
  template_inductive raw.(E.declarations) ind = Some (rmd, rid) ->
  isCoFinite rmd.(E.ind_finite) = false ->
  Sort.is_sprop rid.(E.ind_sort) = false ->
  ∥ ∑ env args n k v fields δ,
      let Σ := (env, Monomorphic_ctx) : global_env_ext in
      (trans_global_env env = Some raw) * (map trans args = rawargs) *
      graded_program env (tConst kn []) (tInd ind u args) *
      whred Σ [] (tConst kn []) (tConstruct ind k v fields) *
      graded_typing Σ [] MMany (tConstruct ind k v fields) (tInd ind u args) *
      (runtime_constructor env ind k = Some δ) *
      (forall more, execute env (n + more) (tConst kn []) =
        tConstruct ind k [] (erased_args env δ fields)) ∥.
Proof.
  intros accepted parsed entry found shape lookup finite relevant.
  destruct (graded_kernel_entry source out raw kn cb accepted parsed entry found)
    as [[env [T [[[graded [typed used]] erased] result]]]].
  pose (Σ := (env, Monomorphic_ctx) : global_env_ext).
  assert (wfΣ : wf Σ) by exact graded.1.
  destruct (direct_inductive_injectivity guard assumptions Σ wfΣ) as [inj].
  destruct (direct_inductive_normalization guard assumptions Σ wfΣ) as [norm].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  rw -result in shape.
  destruct (template_trans_inductive_inv wfΣ inj norm sorted shape)
    as [args [core translated]].
  pose proof (principal := typing_source_surface_core wfΣ inj norm typed sorted).
  rw core in principal.
  assert (program : graded_program env (tConst kn []) (tInd ind u args))
    by exact (graded, (principal, used)).
  pose proof (original := erased). unfold trans_global_env in erased.
  destruct (trans_global_decls env.(PCUICEnvironment.declarations)) as [ds|] eqn:decls;
    [|discriminate]. injection erased as <-.
  pose proof (contract := completed_direct_environment_contract (Σ := Σ) wfΣ ds decls).
  destruct (direct_inductive_lookup contract ind rmd rid lookup)
    as [md [id [[declared block] body]]].
  rw (template_translated_sort _ _ _ _ _ _ body) in relevant.
  assert (mode : constructor_mode id = MMany) by now unfold constructor_mode; rw relevant.
  assert (kind : isCoFinite md.(ind_finite) = false).
  { unfold trans_minductive_body in block. destruct (map_option_out _); [|discriminate].
    injection block as <-. exact finite. }
  destruct (machine_canonicity wfΣ norm inj graded.2 declared kind mode program.2)
    as [n [k [v [fields [δ [trace [value [slots stable]]]]]]]].
  apply sq. exists env, args, n, k, v, fields, δ.
  exact ((((((original, translated), program), trace), value), slots), stable).
Qed.
End Kernel.
