(* Distributed under the terms of the MIT license. *)
(** An open computation can stop on an assumption. Show that the erased
    machine also stops, including when a recursive guard is neutral. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
  PCUICCumulativitySpec PCUICGlobalEnv PCUICSubstitution PCUICAnnotatedSpine
  PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICConversionChain
  PCUICNormalSyntax PCUICDeepNormal PCUICNormalInjectivity PCUICDeepNormalDeterminism
  PCUICChainCollapse PCUICFixArgumentRelevance PCUICComputationalNormalSound
  PCUICUsage PCUICUsageTyping PCUICGlobalUsage PCUICGlobalTyping PCUICUsageFix
  PCUICGradedReduction PCUICGradedProgress PCUICGradedEval PCUICRuntimeFix
  PCUICRuntimeSpine PCUICRuntimeObservation PCUICRuntimeCertificate.
Import ComputationalSoundness.
From MetaRocq.PCUIC Require Import PCUICRuntimeErasure PCUICRuntimeGlobals
  PCUICRuntimeSimulation.

Definition neutral_head t :=
  match head t with
  | tRel _ | tFix _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ => true
  | _ => false
  end.

Section Stuck.
Variable E : runtime_env.
Variable L : runtime_locals.

Definition blocked t := neutral_head t = true /\ local_step E L t = None.

Lemma blocked_app f a :
  blocked f -> isFixApp f = false -> blocked (mkApp a f).
Proof.
  intros [shape done] nf. split.
  - unfold neutral_head. now rewrite head_tapp.
  - rewrite guarded_frame; [|destruct f; try discriminate; reflexivity|exact done].
    unfold guarded_call. unfold isFixApp, head in nf.
    destruct (decompose_app f) as [x args]. destruct x; try discriminate; reflexivity.
Qed.

Lemma blocked_case ci p c brs :
  blocked c -> blocked (tCase ci p c brs).
Proof.
  intros [shape done]. split; [reflexivity|].
  cbn [local_step]. rewrite done. destruct c; try discriminate; reflexivity.
Qed.

Lemma blocked_proj p u pars s c :
  blocked c -> blocked (tProj p u pars s c).
Proof.
  intros [shape done]. split; [reflexivity|].
  cbn [local_step]. rewrite done.
  assert (force : force_cofix p u pars s c = None).
  { unfold force_cofix. unfold neutral_head, head in shape.
    destruct (decompose_app c) as [x args]. destruct x; try discriminate; reflexivity. }
  destruct c; try discriminate; exact force.
Qed.

Lemma blocked_fix m i args n fn a :
  unfold_fix m i = Some (n,fn) -> nth_error args n = Some a ->
  blocked a.(aa_arg) -> blocked (mkApps (tFix m i) args).
Proof.
  intros eq nth [shape done]. split.
  - unfold neutral_head. now rewrite head_mkApps.
  - induction args as [|b args ih] using rev_ind; [destruct n; discriminate|].
    rewrite mkApps_app. cbn [mkApps].
    rewrite guarded_frame; [|apply fix_shape|].
    + unfold guarded_call. rewrite decompose_app_mkApps by reflexivity. rewrite eq.
      destruct (Nat.eqb_spec #|args| n) as [len|]; [|reflexivity].
      rewrite List.nth_error_app2 in nth by lia. rewrite <- len, Nat.sub_diag in nth.
      injection nth as ->. rewrite done. destruct (aa_arg a); try discriminate; reflexivity.
    + destruct (le_dec #|args| n) as [le|gt].
      * exact (short_fix_done L E _ _ _ _ _ eq le).
      * apply ih. now rewrite List.nth_error_app1 in nth by lia.
Qed.
End Stuck.

Section Values.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).
Lemma relevant_unique_open {Γ a T U} :
  observable (Σ := Σ) Γ T -> Σ ⨾ Γ ⊢ a : T -> Σ ⨾ Γ ⊢ a : U ->
  is_irrelevant typing Σ Γ U -> False.
Proof.
  intros [s [st [ns _]]] ht hu [r [sr [ir]]].
  pose proof (chain_sort_relevance wfΣ hNorm hInj (typing_unique wfΣ _ _ _ _ ht hu) st sr) as rel.
  rewrite <- rel in ir. destruct s; discriminate.
Qed.

Definition stops_open j : Prop :=
  match j with
  | nj_whne Γ t => forall T, observable (Σ := Σ) Γ T ->
      graded_typing Σ Γ MMany t T ->
      blocked (compile_globals Σ) (compile_locals Σ Γ) (erase_runtime Σ t) /\
        isFixApp (erase_runtime Σ t) = isFixApp t
  | nj_whnf Γ t => forall T, observable (Σ := Σ) Γ T ->
      graded_typing Σ Γ MMany t T ->
      local_step (compile_globals Σ) (compile_locals Σ Γ) (erase_runtime Σ t) = None
  | _ => True
  end.

Lemma normal_stops j (h : Cert.certified_derivation Σ j) : stops_open j.
Proof.
  induction h; cbn [stops_open] in *; try exact I; intros Ty obs typed.
  - repeat split; try reflexivity.
    cbn [erase_runtime local_step]. unfold local_code, compile_locals.
    rewrite List.nth_error_map. destruct (nth_error Γ i) as [d|]; [|discriminate].
    cbn [option_map] in e |- *. injection e as e. rewrite e.
    destruct (declaration_grade d); reflexivity.
  - exfalso. exact (no_body_spine wfΣ hNorm hInj (args := []) obs typed d e).
  - destruct (observe_app wfΣ hNorm hInj obs typed.1) as [ns ofn].
    pose proof typed.2 as use. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rewrite ns in use. apply Bool.andb_true_iff in use as [uf _].
    destruct (IHh _ ofn (annotated_app_head typed.1, uf)) as [stuck fixeq].
    cbn [erase_runtime]. rewrite ns. split.
    + apply (blocked_app _ _ _ (erase_node Σ (mk_app_annot na sA sB A B a)) stuck).
      now rewrite fixeq.
    + unfold isFixApp, head, decompose_app. cbn [decompose_app_rec].
      now rewrite !fst_decompose_app_rec.
  - destruct (observe_case wfΣ hNorm hInj obs typed) as [ns [oc tc]].
    cbn [erase_runtime]. rewrite ns.
    destruct (runtime_case_parameters Σ (ci_ind ci)) eqn:params.
    + split; [apply blocked_case; exact (proj1 (IHh _ oc tc))|reflexivity].
    + pose proof typed.2 as use. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
      rewrite ns, params in use. discriminate.
  - exfalso. exact (no_irrelevant_case wfΣ hNorm hInj obs typed
      (Cert.ic_declared d) (Cert.ic_relevance d)).
  - exfalso. exact (no_irrelevant_case wfΣ hNorm hInj obs typed d e).
  - destruct (observe_projection wfΣ hNorm hInj typed) as [oc tc].
    split; [apply blocked_proj; exact (proj1 (IHh _ oc tc))|reflexivity].
  - destruct (annotated_fix_inversion typed.1) as [d [s [hd _]]].
    unfold unfold_fix in e. rewrite hd in e. discriminate.
  - pose proof (observe_spine wfΣ hNorm hInj obs typed.1) as vis.
    destruct (visible_usage Σ _ _ _ vis typed.2) as [use _].
    rewrite visible_erase by exact vis. split.
    + split; [unfold neutral_head; now rewrite head_mkApps|].
      eapply short_fix_done; [exact (erase_unfold_fix Σ _ _ _ _ _ e use)|].
      apply List.nth_error_None in e0. now rewrite List.length_map in e0 |- *.
    + unfold isFixApp. now rewrite !head_mkApps.
  - rewrite List.nth_error_map in e0. destruct (nth_error args narg) as [b|] eqn:nth;
      [|discriminate]. injection e0 as <-.
    destruct (observe_guard wfΣ hNorm hInj obs typed e nth) as [ret [ind [u [pars [oa ta]]]]].
    pose proof (observe_spine wfΣ hNorm hInj obs typed.1) as vis.
    destruct (visible_usage Σ _ _ _ vis typed.2) as [use _].
    rewrite visible_erase by exact vis. split.
    + eapply blocked_fix with (a := erase_node Σ b).
      * exact (erase_unfold_fix Σ _ _ _ _ _ e use).
      * now rewrite List.nth_error_map, nth.
      * cbn [erase_node aa_arg]. unfold retained_argument in ret.
        destruct (runtime_grade (aa_name b) (aa_sdom b)); [discriminate|].
        exact (proj1 (IHh _ oa ta)).
    + unfold isFixApp. now rewrite !head_mkApps.
  - destruct (observe_guard wfΣ hNorm hInj obs typed e e0) as [_ [ind [u [pars [oa ta]]]]].
    exfalso. eapply (relevant_unique_open oa ta.1); eassumption.
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exact (proj2 (proj1 (IHh _ obs typed))).
  - reflexivity.
  - reflexivity.
  - cbn [erase_runtime]. destruct (Sort.is_sprop sB); reflexivity.
  - reflexivity.
  - cbn [erase_runtime]. destruct (runtime_constructor Σ i k); reflexivity.
  - reflexivity.
  - discriminate (typed.2).
  - rewrite visible_erase by exact (observe_spine wfΣ hNorm hInj obs typed.1).
    apply cofix_done.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Theorem erase_open_normal {Γ t T} :
  Cert.whnf Σ Γ t -> observable (Σ := Σ) Γ T -> graded_typing Σ Γ MMany t T ->
  local_step (compile_globals Σ) (compile_locals Σ Γ) (erase_runtime Σ t) = None.
Proof. intro nf. exact (normal_stops _ nf T). Qed.
End Values.
