(* Distributed under the terms of the MIT license. *)
(** Validate constants and inductive blocks in dependency order. The
    annotated body used for global typing is also the body whose usage
    we check. No choice of annotations from a prior static run is needed. *)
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

Local Notation "'let*' x ':=' p 'in' q" :=
  (direct_bind p (fun x => q)) (at level 10, x pattern, p at level 100, q at level 200).

Definition direct_constant_mode (rel : relevance) (grade : mult) :=
  match rel with Relevant => grade | Irrelevant => MZero end.

Definition direct_graded_constant declarations universes valid_sort valid_instance guard
    (cb : E.constant_body) : partial (option unit) :=
  match cb.(E.cst_quot) with
  | Some _ => p_ret None
  | None =>
    let static := direct_graded_static_guarded declarations universes valid_sort valid_instance guard in
    let* s := direct_sort declarations universes [] (static cb.(E.cst_type) []) in
    if eqb (relevance_of_sort s) cb.(E.cst_relevance) then
      match cb.(E.cst_body) with
      | None => p_ret (Some tt)
      | Some b => direct_mode_check declarations universes []
          (fun _ => static b [])
          (fun _ => template_direct_runtime_guarded declarations universes valid_sort valid_instance guard b [])
          (direct_constant_mode cb.(E.cst_relevance) cb.(E.cst_mult)) cb.(E.cst_type)
      end
    else p_ret None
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

Lemma direct_graded_constant_correct guard
    (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard) kn raw :
  exists result,
    direct_graded_constant decls (template_universes Σ) sorts instances guard raw ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d *
         (trans_constant_body d = raw) * (check_declaration_usage Σ (ConstantDecl d) = true) ∥
    end.
Proof.
  pose proof (static := direct_graded_static_guarded_correct wfΣ hInj hNorm hComparison
    model conv sorts instances (direct_sortb_spec Σ) (direct_instanceb_spec _ _) guard guard_sound).
  destruct raw as [rawA rawb u rel grade [quot|] height abbrev opaque].
  1: { exists None. split; [apply hasdef_ret|exact I]. }
  cbn [direct_graded_constant E.cst_type E.cst_body E.cst_relevance E.cst_mult E.cst_quot].
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison model conv [] rawA _
    (static rawA [] localenv_nil)) as [[s|] [run spec]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct spec as [[A [typedA erasedA]]]. subst rawA.
  destruct (eqb (relevance_of_sort s) rel) eqn:relevant.
  2: { exists None. split; [eapply direct_bind_some; [exact run|rw relevant; apply hasdef_ret]|exact I]. }
  pose proof (same := eqb_eq _ _ relevant).
  destruct rawb as [rawb|].
  - pose proof (runtime := template_direct_runtime_guarded_correct wfΣ hInj hNorm hComparison
      model conv sorts instances (direct_sortb_spec Σ) (direct_instanceb_spec _ _) guard guard_sound rawb [] localenv_nil).
    destruct (direct_mode_check_correct wfΣ hInj hNorm hComparison model conv [] rawb
      (fun _ => direct_graded_static_guarded decls (template_universes Σ) sorts instances guard rawb [])
      (fun _ => template_direct_runtime_guarded decls (template_universes Σ) sorts instances guard rawb [])
      (static rawb [] localenv_nil) runtime (direct_constant_mode rel grade) A s typedA)
      as [[[]|] [checked sound]].
    + exists (Some tt). split; [eapply direct_bind_some; [exact run|now rw relevant]|].
      destruct sound as [[b [[typedb used] erasedb]]]. subst rawb.
      apply sq. exists {| cst_type := A; cst_body := Some b; cst_universes := u;
        cst_relevance := rel; cst_mult := grade; cst_quot := None; cst_height := height;
        cst_abbrev := abbrev; cst_opaque := opaque |}.
      split; [split; [|reflexivity]|].
      * split; [|exact (box I)]. split; [exact typedb|]. exists s. split; [exact typedA|].
        constructor; split; [exact I|exact same].
      * destruct rel, grade; try reflexivity.
        apply andb_true_iff. split; [exact (subject_closed (wfΣ := wfΣ) typedb)|exact used].
    + exists None. split; [eapply direct_bind_some; [exact run|now rw relevant]|exact I].
  - exists (Some tt). split; [eapply direct_bind_some; [exact run|rw relevant; apply hasdef_ret]|].
    apply sq. exists {| cst_type := A; cst_body := None; cst_universes := u;
      cst_relevance := rel; cst_mult := grade; cst_quot := None; cst_height := height;
      cst_abbrev := abbrev; cst_opaque := opaque |}.
    split; [split; [|reflexivity]|reflexivity].
    split; [|exact (box I)]. split; [exact tt|]. exists s. split; [exact typedA|].
    constructor; split; [exact I|exact same].
Qed.
End Declaration.


From MetaRocq.SafeChecker Require Import TemplateInductiveCheck TemplateNestedInductive
  TemplateDirectGradedInductive.
From MetaRocq.SafeChecker.SyntacticPositivity Require Import TemplateSyntacticPositivityCorrect.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.
(** The recursion-free specialization requires only the ordinary
    kernel assumptions. A guarded caller supplies the same staged
    resources as the upstream direct checker. *)
Definition graded_staged_guard : direct_staged_guard := fun _ _ _ _ _ _ _ => false.

Lemma graded_recursion_free {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    (resources : direct_kernel_assumptions) :
  direct_inductive_resources graded_staged_guard.
Proof.
  destruct resources as [inj norm compare].
  constructor; [exact inj|exact norm|exact compare|].
  intros. apply direct_reject_recursive_guard_spec.
Qed.

Section Guarded.
Context (guard : direct_staged_guard).

Definition direct_graded_block sprop env kn raw :=
  let* checked := check_inductive sprop guard template_syntactic_positivity_check env kn raw in
  p_ret (if graded_block_equal raw checked && graded_block_fields checked
         then Some tt else None).

Lemma direct_graded_block_correct {cf : checker_flags} {gc : GuardChecker}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (resources : direct_inductive_resources guard) (Σ : global_env_ext) decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some decls)
    {retro : RetroknowledgeWellformed Σ} kn raw (own : raw.(E.ind_universes) = Σ.2) :
  exists result, direct_graded_block use_sprop (direct_raw_ext Σ decls) kn raw ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ m, on_inductive (lift_typing typing) Σ kn m *
        (trans_minductive_body kn m = Some raw) * (m.(ind_universes) = Σ.2) *
        (forall env, check_declaration_usage env (InductiveDecl m) = true) ∥
    end.
Proof.
  unfold direct_graded_block.
  destruct (graded_inductive_total guard template_syntactic_positivity_check
    (ltac:(intros; unfold template_syntactic_positivity_check; eexists; apply hasdef_ret)) resources Σ decls wfΣ translated kn raw own)
    as [[checked|] run].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  pose proof (good := nested_inductive_sound guard resources _
    template_syntactic_positivity_sound Σ decls wfΣ translated kn raw checked own run).
  eexists. split; [eapply direct_bind_some; [exact run|apply hasdef_ret]|].
  destruct (graded_block_equal raw checked && graded_block_fields checked) eqn:ok; [|exact I].
  apply Bool.andb_true_iff in ok as [same fields].
  apply graded_block_equal_spec in same. subst checked.
  destruct good as [[md [[[formed erased] universes] _]]].
  apply sq. exists md. split; [exact ((formed, erased), universes)|].
  intro env. exact (graded_block_fields_sound env kn md raw erased fields).
Qed.

(** Each step reads exactly the previously checked suffix. It cannot
    refer to itself or to a newer declaration. *)
Section Algorithm.
Context (sprop : bool) (univs : ContextSet.t)
  (retro : MetaRocq.Common.Environment.Retroknowledge.t).

Definition direct_graded_step (decls : E.global_declarations) kn (raw : E.global_decl)
    : partial (option unit) :=
  if direct_freshb kn decls then
    match raw, direct_registered_tags retro kn with
    | E.ConstantDecl c, [] =>
      let u := c.(E.cst_universes) in
      if on_udecl_dec univs u then
        let levels := direct_ext_levels univs u in
        let constraints := direct_ext_constraints univs u in
        direct_graded_constant decls
          (template_environment_universes constraints retro (template_summary_of decls))
          (direct_sortb sprop levels) (direct_instanceb levels constraints)
          (guard univs u retro (stage_completed decls)) c
      else p_ret None
    | E.InductiveDecl m, _ =>
      let u := m.(E.ind_universes) in
      if on_udecl_dec univs u then
        direct_graded_block sprop (direct_prefix univs retro decls, u) kn m
      else p_ret None
    | _, _ => p_ret None
    end
  else p_ret None.

Fixpoint direct_graded_prefix (raws : E.global_declarations) : partial (option unit) :=
  match raws with
  | [] => p_ret (Some tt)
  | (kn, d) :: rest =>
      let* _ := direct_graded_prefix rest in direct_graded_step rest kn d
  end.
End Algorithm.

Definition direct_graded_environment sprop (raw : E.global_env) :=
  if on_global_univs_dec raw.(E.universes)
  then direct_graded_prefix sprop raw.(E.universes) raw.(E.retroknowledge) raw.(E.declarations)
  else p_ret None.

Section Environment.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (resources : direct_inductive_resources guard)
  (univs : ContextSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t).

Local Abbreviation prefix ds := (mk_global_env univs ds retro).

Lemma direct_graded_step_correct ds decls
    (wfds : graded_wf (prefix ds))
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (prefix ds)) kn raw :
  exists result, direct_graded_step use_sprop univs retro decls kn raw ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ d, graded_wf (prefix ((kn, d) :: ds)) *
        (trans_global_decl kn d = Some raw) *
        retroknowledge_wellformed_env (prefix ((kn, d) :: ds)) ∥
    end.
Proof.
  unfold direct_graded_step.
  destruct (direct_freshb kn decls) eqn:fresh;
    [|exists None; split; [apply hasdef_ret|exact I]].
  apply (direct_freshb_spec _ _ _ translated) in fresh.
  destruct raw as [c|m].
  2: { destruct (on_udecl_dec univs m.(E.ind_universes)) as [udecl|bad];
         [|exists None; split; [apply hasdef_ret|exact I]].
       pose (Σ := (prefix ds, m.(E.ind_universes)) : global_env_ext).
       assert (wfΣ : wf Σ) by exact wfds.1.
       pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
       destruct (direct_graded_block_correct resources Σ decls wfΣ translated kn m eq_refl)
         as [[[]|] [computed sound]].
       2: { exists None. split; [exact computed|exact I]. }
       exists (Some tt). split; [exact computed|].
       destruct sound as [[md [[[typed erased] equal] used]]].
       assert (head : on_global_decls_data (lift_typing typing) univs retro ds kn (InductiveDecl md)).
       { refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
         - cbn. rw equal. exact udecl.
         - cbn. rw equal. exact typed. }
       assert (extended : wf (add_global_decl (prefix ds) (kn, InductiveDecl md))).
       { destruct wfΣ as [universes tail]. split; [exact universes|]. constructor; assumption. }
       apply sq. exists (InductiveDecl md). split; [split|].
       - exact (graded_wf_add wfds extended (used _)).
       - cbn [trans_global_decl]. now rw erased.
       - apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag cdecl _ e. discriminate e. }
  destruct (direct_registered_tags retro kn) eqn:registered;
    [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (on_udecl_dec univs c.(E.cst_universes)) as [udecl|bad];
    [|exists None; split; [apply hasdef_ret|exact I]].
  pose (Σ := (prefix ds, c.(E.cst_universes)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact wfds.1.
  destruct (direct_inductive_injectivity guard resources _ wfΣ) as [hInj].
  destruct (direct_inductive_normalization guard resources _ wfΣ) as [hNorm].
  destruct (direct_inductive_comparison guard resources _ wfΣ) as [hComparison].
  pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
  rw (TemplateConversionEnvironment.template_summary_translated _ _ translated).
  destruct (direct_graded_constant_correct (Σ := Σ) wfΣ hInj
    (comparison_neutral_injectivity hComparison) hNorm hComparison decls translated _
    (direct_inductive_guard guard resources Σ _ wfΣ (staged_translation_completed _ _ translated)) kn c)
    as [[[]|] [computed sound]].
  2: { exists None. split; [exact computed|exact I]. }
  exists (Some tt). split; [exact computed|].
  destruct sound as [[d [[typed erased] used]]].
  assert (equal : d.(cst_universes) = c.(E.cst_universes))
    by exact (f_equal E.cst_universes erased).
  assert (head : on_global_decls_data (lift_typing typing) univs retro ds kn (ConstantDecl d)).
  { refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
    - cbn. now rw equal.
    - cbn. rw equal. exact typed. }
  assert (extended : wf (add_global_decl (prefix ds) (kn, ConstantDecl d))).
  { destruct wfΣ as [universes tail]. split; [exact universes|]. constructor; assumption. }
  apply sq. exists (ConstantDecl d). split; [split|].
  - apply (graded_wf_add wfds extended).
    eapply check_declaration_extends; [|exact used].
    intros name decl. apply (extends_lookup _ _ name decl extended).
    destruct (extends_refl (prefix ds)) as [hu _ hr]. split; [exact hu| |exact hr].
    apply strictly_extends_decls_extends_part. exists [(kn, ConstantDecl d)]. reflexivity.
  - cbn [trans_global_decl]. now rw erased.
  - apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro).
    intros tag cdecl hc _. exfalso. rw direct_primitive_constant_env in hc.
    apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc. exact hc.
Qed.

Lemma direct_graded_prefix_correct (hunivs : on_global_univs univs) raws :
  exists result, direct_graded_prefix use_sprop univs retro raws ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ ds, graded_wf (prefix ds) * (trans_global_decls ds = Some raws) *
        retroknowledge_wellformed_env (prefix ds) ∥
    end.
Proof.
  induction raws as [|[kn d] rest ih].
  - exists (Some tt). split; [apply hasdef_ret|]. apply sq. exists [].
    split; [split; [|reflexivity]|apply retroknowledge_wellformed_nil].
    split; [split; [exact (box hunivs)|constructor]|reflexivity].
  - destruct ih as [[[]|] [run accepted]].
    2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct accepted as [[ds [[wfds translated] hretro]]].
    destruct (direct_graded_step_correct ds rest wfds translated hretro kn d)
      as [[[]|] [step sound]].
    + exists (Some tt). split; [eapply direct_bind_some; [exact run|exact step]|].
      destruct sound as [[head [[extended erased] valid]]]. apply sq. exists ((kn, head) :: ds).
      split; [split; [exact extended|now apply trans_global_declarations_cons]|exact valid].
    + exists None. split; [eapply direct_bind_some; [exact run|exact step]|exact I].
Qed.
End Environment.

Theorem direct_graded_environment_correct
    {cf : checker_flags} {gc : GuardChecker}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (resources : direct_inductive_resources guard) raw :
  exists result, direct_graded_environment use_sprop raw ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ env, graded_wf env * (trans_global_env env = Some raw) *
        retroknowledge_wellformed_env env ∥
    end.
Proof.
  destruct raw as [univs decls retro]. unfold direct_graded_environment.
  destruct (on_global_univs_dec _) as [ok|bad].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (direct_graded_prefix_correct resources univs retro ok decls)
    as [[[]|] [run spec]].
  2: { exists None. split; [exact run|exact I]. }
  exists (Some tt). split; [exact run|].
  destruct spec as [[ds [[wfds translated] valid]]].
  apply sq. exists (mk_global_env univs ds retro). split; [split; [exact wfds|]|exact valid].
  unfold trans_global_env. cbn [PCUICEnvironment.declarations]. now rw translated.
Qed.


(** No annotated input, global usage premise or hand-supplied type for
    the entry term. The term is checked only after validating the prefix. *)
Definition direct_graded_program sprop (raw : E.global_env) (input : T.term) :=
  let* _ := direct_graded_environment sprop raw in
  let levels := direct_ext_levels raw.(E.universes) Monomorphic_ctx in
  let constraints := direct_ext_constraints raw.(E.universes) Monomorphic_ctx in
  let ds := raw.(E.declarations) in
  template_direct_runtime_guarded ds
    (template_environment_universes constraints raw.(E.retroknowledge) (template_summary_of ds))
    (direct_sortb sprop levels) (direct_instanceb levels constraints)
    (guard raw.(E.universes) Monomorphic_ctx raw.(E.retroknowledge) (stage_completed ds)) input [].

Definition direct_program_witness {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} (raw : E.global_env) input A :=
  ∑ env t T, graded_program env t T * (trans_global_env env = Some raw) *
    (trans t = input) * (trans T = A) *
    (program_guarantee (env, Monomorphic_ctx) t T *
    (observable (Σ := (env, Monomorphic_ctx)) [] T -> forall fuel,
      machine_safe (Σ := (env, Monomorphic_ctx)) t T (execute env fuel t))).

Theorem direct_graded_program_correct
    {cf : checker_flags} {gc : GuardChecker}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (resources : direct_inductive_resources guard) raw input :
  exists result, direct_graded_program use_sprop raw input ↦ result /\
    match result with
    | None => True
    | Some A => ∥ direct_program_witness raw input A ∥
    end.
Proof.
  unfold direct_graded_program.
  destruct (direct_graded_environment_correct resources raw) as [[[]|] [run spec]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct spec as [[env [[[wfenv globals] translated] hretro]]].
  pose (Σ := (env, Monomorphic_ctx) : global_env_ext).
  assert (wfΣ : wf Σ) by exact wfenv.
  destruct (direct_inductive_injectivity guard resources _ wfΣ) as [hInj].
  destruct (direct_inductive_normalization guard resources _ wfΣ) as [hNorm].
  destruct (direct_inductive_comparison guard resources _ wfΣ) as [hComparison].
  pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
  pose proof (original := translated). unfold trans_global_env in translated.
  destruct (trans_global_decls env.(PCUICEnvironment.declarations)) as [ds|] eqn:decls;
    [|discriminate]. injection translated as <-.
  cbn [E.universes E.declarations E.retroknowledge].
  rw (TemplateConversionEnvironment.template_summary_translated _ _ decls).
  destruct (template_direct_runtime_guarded_correct (Σ := Σ) wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract (Σ := Σ) wfΣ ds decls)
    (completed_direct_conversion_contract (Σ := Σ) wfΣ hInj
      (comparison_neutral_injectivity hComparison) hNorm hComparison ds decls)
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
    (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _
    (direct_inductive_guard guard resources Σ _ wfΣ (staged_translation_completed _ _ decls))
    input [] localenv_nil)
    as [[A|] [computed sound]].
  - exists (Some A). split; [eapply direct_bind_some; [exact run|exact computed]|].
    destruct sound as [[t [T [[typed erasedt] erasedT]]]].
    assert (program : graded_program env t T) by exact ((wfenv, globals), typed).
    apply sq. exists env, t, T.
    split; [exact (((program, original), erasedt), erasedT)|].
    split.
    + exact (graded_program_guarantee hNorm hInj (comparison_neutral_injectivity hComparison) program).
    + exact (graded_program_machine_soundness hNorm hInj program).
  - exists None. split; [eapply direct_bind_some; [exact run|exact computed]|exact I].
Qed.

Inductive graded_kernel_certificate {gc : GuardChecker} sprop : Prop :=
| certify_graded_kernel {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} :
    sprop = use_sprop -> direct_inductive_resources guard -> graded_kernel_certificate sprop.

Definition direct_graded_program_domain {gc : GuardChecker} sprop raw input
    (certificate : graded_kernel_certificate sprop) :
  defined (direct_graded_program sprop raw input).
Proof.
  destruct certificate as [cf gcc -> resources].
  destruct (direct_graded_program_correct resources raw input) as [result [[domain _] _]].
  exact domain.
Qed.

Definition check_template_graded_program {gc : GuardChecker} sprop raw input
    (certificate : graded_kernel_certificate sprop) :=
  value (direct_graded_program sprop raw input)
    (direct_graded_program_domain sprop raw input certificate).

Theorem check_template_graded_program_sound {gc : GuardChecker} sprop raw input certificate A :
  check_template_graded_program sprop raw input certificate = Some A ->
  ∥ ∑ cf : checker_flags, @direct_program_witness cf gc syntactic_positivity_criterion raw input A ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted).
  destruct certificate as [cf gcc -> resources].
  destruct (direct_graded_program_correct resources raw input) as [result [actual sound]].
  pose proof (same := direct_hasdef_unique _ _ _ actual computed). subst result.
  destruct sound as [w]. apply sq. now exists cf.
Qed.
End Guarded.
