(* Distributed under the terms of the MIT license. *)
(** Validate ordinary constant declarations in dependency order. The
    annotated body used for global typing is also the body whose usage
    we check. No choice of annotations from a prior static run is needed. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames UniversesDec Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICWfUniverses PCUICEnvUniverses PCUICClosedTyp PCUICWeakeningEnvTyp
  PCUICUsage PCUICUsageTyping PCUICGlobalUsage PCUICGlobalTyping PCUICGlobalWeakening.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateDirectConversionModel TemplateDirectCheck TemplateDirectEnvCheck TemplateDirectGraded.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Local Notation "'let*' x ':=' p 'in' q" :=
  (direct_bind p (fun x => q)) (at level 10, x pattern, p at level 100, q at level 200).

Definition direct_constant_mode (rel : relevance) (grade : mult) :=
  match rel with Relevant => grade | Irrelevant => MZero end.

Definition direct_graded_constant declarations universes valid_sort valid_instance
    (cb : E.constant_body) : partial (option unit) :=
  match cb.(E.cst_quot) with
  | Some _ => p_ret None
  | None =>
    let static := template_direct_infer declarations universes valid_sort valid_instance in
    let* s := direct_sort declarations universes [] (static cb.(E.cst_type) []) in
    if eqb (relevance_of_sort s) cb.(E.cst_relevance) then
      match cb.(E.cst_body) with
      | None => p_ret (Some tt)
      | Some b => direct_mode_check declarations universes []
          (fun _ => static b [])
          (fun _ => template_direct_runtime declarations universes valid_sort valid_instance b [])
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

Lemma direct_graded_constant_correct kn raw :
  exists result,
    direct_graded_constant decls (template_universes Σ) sorts instances raw ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d *
         (trans_constant_body d = raw) * (check_declaration_usage Σ (ConstantDecl d) = true) ∥
    end.
Proof.
  pose proof (static := template_direct_infer_correct wfΣ hInj hNorm hComparison
    model conv sorts instances (direct_sortb_spec Σ) (direct_instanceb_spec _ _)).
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
  - pose proof (runtime := template_direct_runtime_correct wfΣ hInj hNorm hComparison
      model conv sorts instances (direct_sortb_spec Σ) (direct_instanceb_spec _ _) rawb [] localenv_nil).
    destruct (direct_mode_check_correct wfΣ hInj hNorm hComparison model conv [] rawb
      (fun _ => template_direct_infer decls (template_universes Σ) sorts instances rawb [])
      (fun _ => template_direct_runtime decls (template_universes Σ) sorts instances rawb [])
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
