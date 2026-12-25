(* Distributed under the terms of the MIT license. *)
(** Completeness for the graded declaration walk. *)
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
From MetaRocq.SafeChecker Require Import TemplateDirectCheckCompleteness TemplateDirectGradedAgreement
  TemplateDirectGradedComplete TemplateDirectGradedGuarded TemplateDirectGradedEnv.

Definition constant_fragment (Σ : global_env_ext) (c : constant_body) :=
  match c.(cst_quot), c.(cst_body) with
  | Some _, _ => false
  | None, None => true
  | None, Some b =>
    match direct_constant_mode c.(cst_relevance) c.(cst_mult) with
    | MZero => true
    | MMany => retained_domain c.(cst_type) b && runtime_fragment (Σ := Σ) b
    end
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
Context (guard : bool -> E.context -> TB.mfixpoint T.term -> bool)
  (sound : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete : direct_recursive_guard_complete (Σ := Σ) guard).
Local Abbreviation settings := (graded_settings wfΣ hInj hHeads hNorm hComparison translated
  sorts (direct_sortb_spec Σ) guard sound complete).

Lemma direct_graded_constant_complete kn c
    (typed : on_constant_decl (lift_typing typing) Σ kn c)
    (used : check_declaration_usage Σ (ConstantDecl c) = true)
    (ok : constant_fragment Σ c = true) :
  direct_graded_constant decls (template_universes Σ) sorts instances guard
    (trans_constant_body c) ↦ Some tt.
Proof.
  destruct c as [A b u rel [quot|] height abbrev opaque grade]; [discriminate|].
  destruct typed as [[body [s [sa [[_ same]]]]] _].
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison model conv
    [] _ _ _ sa (graded_static_complete settings sa)) as [s' [run [le _]]].
  cbn in same.
  cbn [direct_graded_constant trans_constant_body E.cst_type E.cst_body
    E.cst_relevance E.cst_mult E.cst_quot cst_type cst_body cst_relevance cst_mult cst_quot].
  eapply direct_bind_some; [exact run|].
  rw (leq_relevance_eq le) same eqb_refl.
  destruct b as [b|]; [|apply hasdef_ret].
  change (Σ ⨾ [] ⊢ b : A) in body.
  change (argument settings [] b (direct_constant_mode rel grade) (trans A) ↦ Some tt).
  cbn [constant_fragment cst_quot cst_body cst_relevance cst_mult cst_type] in ok.
  destruct rel, grade; try exact (static_argument settings body A s body sa).
  apply Bool.andb_true_iff in ok as [data frag].
  apply Bool.andb_true_iff in used as [_ usage].
  exact (retained_argument_complete settings body data
    (runtime_fragment_complete settings (body, usage) frag) A s body sa).
Qed.
End Declaration.
From MetaRocq.SafeChecker Require Import TemplateInductiveCheck TemplateNestedInductive
  TemplateDirectGradedInductive.
From MetaRocq.SafeChecker.SyntacticPositivity Require Import TemplateSyntacticPositivityCorrect.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.

From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique PCUICArityRaise PCUICUsageStrengthening.
Section Environment.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (guard : direct_staged_guard)
  (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard).

(** The syntactic positivity certificate is the upstream condition for
    nested inductives. The field test excludes computational let fields. *)
Lemma direct_graded_block_complete (Σ : global_env_ext) decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    {retro : RetroknowledgeWellformed Σ} kn md raw
    (own : md.(ind_universes) = Σ.2)
    (fresh : fresh_global kn Σ.1.(declarations))
    (levels : on_udecl Σ.1.(universes) md.(ind_universes))
    (valid : on_inductive (lift_typing typing) Σ kn md)
    (positive : positive_inductive Σ kn md)
    (erased : trans_minductive_body kn md = Some raw)
    (fields : graded_block_fields raw = true) :
  direct_graded_block guard use_sprop (direct_raw_ext Σ decls) kn raw ↦ Some tt.
Proof.
  assert (rawOwn : raw.(E.ind_universes) = Σ.2).
  { unfold trans_minductive_body in erased. destruct (map_option_out _) as [bs|]; [|discriminate].
    injection erased as <-. exact own. }
  destruct (graded_inductive_total guard template_syntactic_positivity_check
    (ltac:(intros; unfold template_syntactic_positivity_check; eexists; apply hasdef_ret))
    resources Σ decls wfΣ translated kn raw rawOwn) as [result run].
  pose proof (accepted := nested_inductive_execution_complete guard resources complete
    template_syntactic_positivity_check syntactic_positivity_condition template_syntactic_positivity_complete
    Σ decls wfΣ translated kn md raw result own fresh levels valid positive erased run).
  subst result. unfold direct_graded_block. eapply direct_bind_some; [exact run|].
  rw (proj2 (graded_block_equal_spec raw raw) eq_refl) fields. apply hasdef_ret.
Qed.

Section Prefix.
Context (univs : ContextSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t).
Local Abbreviation prefix ds := (mk_global_env univs ds retro).

Definition declaration_fragment ds kn d : Type :=
  match d with
  | ConstantDecl c =>
      (direct_registered_tags retro kn = []) *
      (constant_fragment (prefix ds, c.(cst_universes)) c = true)
  | InductiveDecl md =>
      positive_inductive (prefix ds, md.(ind_universes)) kn md *
      (forall raw, trans_minductive_body kn md = Some raw -> graded_block_fields raw = true)
  end.

Fixpoint declarations_fragment (ds : global_declarations) : Type :=
  match ds with
  | [] => unit
  | (kn, d) :: rest => declaration_fragment rest kn d * declarations_fragment rest
  end.

Lemma fragment_retro ds (ok : declarations_fragment ds) :
  retroknowledge_wellformed_env (prefix ds).
Proof.
  induction ds as [|[kn d] ds ih]; [apply retroknowledge_wellformed_nil|].
  destruct ok as [head tail].
  apply (retroknowledge_wellformed_cons _ _ _ _ _ (ih tail)).
  intros tag c reg e. subst d. destruct head as [no _].
  apply (proj2 (direct_registered_tags_spec _ _ _)) in reg. now rw no in reg.
Qed.

Context (hunivs : on_global_univs univs).

Lemma direct_graded_step_complete ds decls kn d raw
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (typed : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (ok : declaration_fragment ds kn d)
    (full : global_env)
    (keep : forall nm x, lookup_env (prefix ds) nm = Some x -> lookup_env full nm = Some x)
    (used : check_declaration_usage full d = true)
    (hretro : retroknowledge_wellformed_env (prefix ds)) :
  direct_graded_step guard use_sprop univs retro decls kn raw ↦ Some tt.
Proof.
  destruct typed as [fresh udecl levels valid].
  assert (new : direct_freshb kn decls = true) by now apply (direct_freshb_spec _ _ _ translated).
  unfold direct_graded_step. rw new.
  destruct d as [c|md].
  - cbn in erased. injection erased as <-.
    destruct ok as [tags frag]. rw tags. cbn [trans_constant_body E.cst_universes].
    destruct (on_udecl_dec _ _) as [yes|no]; [|exfalso; exact (no levels)].
    pose (Σ := (prefix ds, c.(cst_universes)) : global_env_ext).
    assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
    destruct (direct_inductive_injectivity guard resources _ wfΣ) as [hInj].
    destruct (direct_inductive_normalization guard resources _ wfΣ) as [hNorm].
    destruct (direct_inductive_comparison guard resources _ wfΣ) as [hCmp].
    pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
    rw (constant_usage_strengthening (Σ := Σ) wfΣ keep kn c valid) in used.
    rw (TemplateConversionEnvironment.template_summary_translated _ _ translated).
    exact (direct_graded_constant_complete (Σ := Σ) wfΣ hInj (comparison_neutral_injectivity hCmp)
      hNorm hCmp decls translated _
      (direct_inductive_guard guard resources Σ _ wfΣ (staged_translation_completed _ _ translated))
      (complete Σ _ wfΣ (staged_translation_completed _ _ translated)) kn c valid used frag).
  - cbn in erased. destruct (trans_minductive_body kn md) as [rm|] eqn:body; [|discriminate].
    injection erased as <-. destruct ok as [positive fields].
    assert (same : rm.(E.ind_universes) = md.(ind_universes)).
    { unfold trans_minductive_body in body. destruct (map_option_out _) as [bs|]; [|discriminate].
      injection body as <-. reflexivity. }
    rw same. destruct (on_udecl_dec _ _) as [yes|no]; [|exfalso; exact (no levels)].
    pose (Σ := (prefix ds, md.(ind_universes)) : global_env_ext).
    exact (direct_graded_block_complete Σ decls (box hunivs, wfds) translated
      (retro := retroknowledge_wellformed_of_env Σ hretro) kn md rm eq_refl fresh levels
      valid positive body (fields _ body)).
Qed.

Theorem direct_graded_prefix_complete (full : global_env) ds decls
    (keep : forall nm x, lookup_env (prefix ds) nm = Some x -> lookup_env full nm = Some x)
    (used : forall kn d, In (kn,d) ds -> check_declaration_usage full d = true)
    (typed : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (ok : declarations_fragment ds) :
  direct_graded_prefix guard use_sprop univs retro decls ↦ Some tt.
Proof.
  induction typed as [|ds kn d wfds ih data] in decls, translated, ok, keep, used |- *.
  - cbn in translated. injection translated as <-. apply hasdef_ret.
  - change (trans_global_decls ((kn, d) :: ds) = Some decls) in translated.
    unfold trans_global_decls in translated. cbn [map map_option_out fst snd] in translated.
    destruct (trans_global_decl kn d) as [rd|] eqn:head; cbn [option_map] in translated; [|discriminate].
    destruct (map_option_out _) as [rds|] eqn:tail; [|discriminate].
    injection translated as <-. destruct ok as [here rest].
    assert (ext : extends (prefix ds) (prefix ((kn,d) :: ds))).
    { destruct (extends_refl (prefix ds)) as [hu _ hr]. split; [exact hu| |exact hr].
      apply strictly_extends_decls_extends_part. exists [(kn,d)]. reflexivity. }
    assert (wf : wf (prefix ((kn,d) :: ds))) by (split; [exact (box hunivs)|constructor; assumption]).
    assert (prior : forall nm x, lookup_env (prefix ds) nm = Some x -> lookup_env full nm = Some x).
    { intros nm x found. exact (keep nm x (extends_lookup _ _ nm x wf ext found)). }
    eapply direct_bind_some; [exact (ih _ prior (fun k x hx => used k x (or_intror hx)) tail rest)|].
    exact (direct_graded_step_complete ds rds kn d rd wfds tail data head here
      full prior (used kn d (or_introl eq_refl)) (fragment_retro _ rest)).
Qed.
End Prefix.

Definition environment_fragment (env : global_env) :=
  declarations_fragment env.(universes) env.(retroknowledge) env.(declarations).

Theorem direct_graded_environment_complete env raw
    (typed : graded_wf env) (translated : trans_global_env env = Some raw)
    (ok : environment_fragment env) :
  direct_graded_environment guard use_sprop raw ↦ Some tt.
Proof.
  destruct typed as [typed globals].
  unfold trans_global_env in translated.
  destruct (trans_global_decls env.(declarations)) as [ds|] eqn:decls; [|discriminate].
  injection translated as <-. unfold direct_graded_environment.
  cbn [E.universes E.declarations E.retroknowledge].
  destruct (on_global_univs_dec _) as [valid|invalid]; [|exfalso; exact (invalid (unbox typed.1))].
  exact (direct_graded_prefix_complete _ _ valid env _ _ (fun _ _ eq => eq)
    (fun kn d => check_globals_decl env kn d globals) typed.2 decls ok).
Qed.


Theorem direct_graded_program_complete env raw t A
    (typed : graded_program env t A) (translated : trans_global_env env = Some raw)
    (ok : environment_fragment env)
    (entry : runtime_fragment (Σ := (env, Monomorphic_ctx)) t = true) :
  exists T s,
    direct_graded_program guard use_sprop raw (trans t) ↦ Some (trans T) /\
    ∥ (env, Monomorphic_ctx) ⨾ [] ⊢ T : tSort s ∥ /\ ∥ Raise (env, Monomorphic_ctx) [] T A ∥.
Proof.
  destruct typed as [[wfenv globals] ht].
  pose proof (checked := direct_graded_environment_complete _ _ (wfenv, globals) translated ok).
  pose (Σ := (env, Monomorphic_ctx) : global_env_ext).
  assert (wfΣ : wf Σ) by exact wfenv.
  destruct (direct_inductive_injectivity guard resources _ wfΣ) as [hInj].
  destruct (direct_inductive_normalization guard resources _ wfΣ) as [hNorm].
  destruct (direct_inductive_comparison guard resources _ wfΣ) as [hCmp].
  pose proof (retroI := retroknowledge_wellformed_of_env Σ
    (fragment_retro env.(universes) env.(retroknowledge) env.(declarations) ok)).
  unfold trans_global_env in translated.
  destruct (trans_global_decls env.(declarations)) as [ds|] eqn:decls; [|discriminate].
  injection translated as <-.
  pose (settings := graded_settings (Σ := Σ) wfΣ hInj (comparison_neutral_injectivity hCmp)
    hNorm hCmp decls (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ) _
    (direct_inductive_guard guard resources Σ _ wfΣ (staged_translation_completed _ _ decls))
    (complete Σ _ wfΣ (staged_translation_completed _ _ decls))).
  destruct (runtime_fragment_complete settings ht entry) as [X [T [s [spec run]]]].
  exists T, s. split.
  - unfold direct_graded_program. eapply direct_bind_some; [exact checked|].
    cbn [E.universes E.declarations E.retroknowledge].
    rw (TemplateConversionEnvironment.template_summary_translated _ _ decls). exact run.
  - destruct spec as [[[tx sorted] raised]]. split; [exact (sq sorted)|].
    exact (sq (raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ tx ht.1))).
Qed.

Theorem check_template_graded_program_complete env raw t A certificate
    (typed : graded_program env t A) (translated : trans_global_env env = Some raw)
    (ok : environment_fragment env)
    (entry : runtime_fragment (Σ := (env, Monomorphic_ctx)) t = true) :
  exists T s,
    check_template_graded_program guard use_sprop raw (trans t) certificate = Some (trans T) /\
    ∥ (env, Monomorphic_ctx) ⨾ [] ⊢ T : tSort s ∥ /\ ∥ Raise (env, Monomorphic_ctx) [] T A ∥.
Proof.
  destruct (direct_graded_program_complete _ _ _ _ typed translated ok entry)
    as [T [s [run spec]]].
  exists T, s. split; [|exact spec].
  exact (proj1 (hasdef_equiv _ _ _) run).
Qed.
End Environment.
