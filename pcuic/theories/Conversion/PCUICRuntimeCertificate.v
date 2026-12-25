(* Distributed under the terms of the MIT license. *)
(** Read computational weak-head traces out of typed normalization
    certificates for runtime observations, including recursive programs. *)
From MetaRocq.PCUIC Require PCUICNormalComplete.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
  PCUICCumulativitySpec PCUICGlobalEnv PCUICAnnotatedSpine PCUICAnnotatedProjection
  PCUICDeepNormal PCUICNormalInjectivity PCUICDeepNormalDeterminism
  PCUICComputationalNormalSound PCUICUsage PCUICUsageTyping PCUICGlobalUsage
  PCUICGlobalTyping PCUICGradedReduction PCUICGradedProgress PCUICGradedEval
  PCUICRuntimeSpine PCUICRuntimeObservation.
Import ComputationalSoundness.

Lemma guard_relevance a :
  retained_argument a = true -> isSortRel a.(aa_sdom) Relevant.
Proof.
  intro ret. pose proof (retained_relevant _ ret) as ns.
  destruct (aa_sdom a); try discriminate; reflexivity.
Qed.

Section Traces.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (globals : check_globals Σ = true).

Definition runtime_certificate j : Type :=
  match j with
  | nj_step Γ t u => forall T, observable (Σ := Σ) Γ T ->
      graded_typing Σ Γ MMany t T ->
      ∑ h : whred1 Σ Γ t u, runtime_path h = true
  | nj_red Γ t u => check_lets Σ Γ = true -> forall T, observable (Σ := Σ) Γ T ->
      graded_typing Σ Γ MMany t T ->
      ∑ h : whred Σ Γ t u, runtime_path h = true
  | _ => unit
  end.

Lemma read_certificate j (h : Cert.certified_derivation Σ j) : runtime_certificate j.
Proof.
  induction h; cbn [runtime_certificate] in *; try exact tt;
    try match goal with
    | |- forall T, observable _ T -> _ => intros Ty obs typed
    end.
  - pose proof (observe_app wfΣ hNorm hInj obs typed.1).1 as ns.
    eexists (dn_beta _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    cbn [runtime_path]. now rewrite ns.
  - eexists (dn_zeta _ _ _ _ _ _ _ _). reflexivity.
  - eexists (dn_rel _ _ _ _ e). reflexivity.
  - eexists (dn_delta _ _ _ _ _ _ d e). reflexivity.
  - pose proof (observe_case wfΣ hNorm hInj obs typed).1 as ns.
    destruct (annotated_case_parts typed.1) as [ps [md [id [hd [_ [hc _]]]]]].
    destruct (constructor_comparison wfΣ hNorm hInj d hc) as [cd [_ cmp]].
    exists (dn_iota Σ Γ ci k u args p brs br mdecl idecl d e e0 e1 cmp).
    cbn [runtime_path]. now rewrite ns.
  - exfalso. exact (no_irrelevant_case wfΣ hNorm hInj obs typed
      (Cert.ic_declared d) (Cert.ic_relevance d)).
  - eexists (dn_cofix_proj _ _ _ _ _ _ _ _ _ _ _ e). reflexivity.
  - eexists (dn_proj _ _ _ _ _ _ _ _ _ e e0). reflexivity.
  - pose proof (observe_guard wfΣ hNorm hInj obs typed e e1).1 as ret.
    exists (dn_fix Σ Γ mfix idx args narg fn a e e0 e1 (guard_relevance a ret)).
    exact ret.
  - assert (nth : nth_error (pre ++ a :: suffix) narg = Some a).
    { rewrite <- e0, List.nth_error_app2 by reflexivity. now rewrite Nat.sub_diag. }
    destruct (observe_guard wfΣ hNorm hInj obs typed e nth)
      as [ret [ind [u [pars [oa ta]]]]].
    destruct (IHh _ oa ta) as [sa ok].
    exists (dn_fix_arg Σ Γ mfix idx pre a suffix a' narg fn e e0 (guard_relevance a ret) sa).
    cbn [runtime_path]. now rewrite ret.
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - exfalso. exact (no_body_spine wfΣ hNorm hInj obs typed d (quot_constant_body wfΣ d e)).
  - destruct (observe_app wfΣ hNorm hInj obs typed.1) as [ns ofn].
    pose proof typed.2 as use. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rewrite ns in use. apply Bool.andb_true_iff in use as [uf _].
    destruct (IHh _ ofn (annotated_app_head typed.1, uf)) as [sf ok].
    exists (dn_step_app Σ Γ na sA sB A B f f' a sf). cbn [runtime_path]. now rewrite ns.
  - destruct (observe_case wfΣ hNorm hInj obs typed) as [ns [oc tc]].
    destruct (IHh _ oc tc) as [sc ok].
    exists (dn_step_case Σ Γ ci p c c' brs mdecl idecl d e sc). cbn [runtime_path]. now rewrite ns.
  - destruct (observe_projection wfΣ typed) as [oc tc].
    destruct (IHh _ oc tc) as [sc ok].
    exists (dn_step_proj Σ Γ p u pars s c c' sc). exact ok.
  - intros. exists (dn_red_refl Σ Γ t). reflexivity.
  - intros local Ty obs typed.
    destruct (IHh1 _ obs typed) as [step ok].
    pose proof (graded_whred1 wfΣ hNorm hInj globals step ok local typed).1 as tu.
    destruct (IHh2 local _ obs tu) as [rest path].
    exists (dn_red_step Σ Γ t u v step rest). cbn [runtime_path]. now rewrite ok.
  - exfalso. exact (observable_no_lift wfΣ hNorm hInj obs typed.1).
  - exfalso. exact (observable_no_lift wfΣ hNorm hInj obs typed.1).
  - exfalso. exact (observable_no_lift wfΣ hNorm hInj obs typed.1).
  - exfalso. exact (observable_no_lift wfΣ hNorm hInj obs typed.1).
  - pose proof (observe_app wfΣ hNorm hInj obs typed.1).1 as ns.
    pose proof typed.2 as use. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rewrite ns in use. discriminate.
  - discriminate (typed.2).
  - discriminate (typed.2).
  - discriminate (typed.2).
Qed.

(** The witness includes the ordinary, unfiltered PCUIC reduction.
    Its target is normal in the upstream certificate semantics. *)
Theorem observed_reduction {Γ t T} :
  check_lets Σ Γ = true -> observable (Σ := Σ) Γ T ->
  graded_typing Σ Γ MMany t T ->
  ∑ u, ∑ h : whred Σ Γ t u,
    (runtime_path h = true) × Cert.whnf Σ Γ u ×
    graded_typing Σ Γ MMany u T × (Σ ⨾ Γ ⊢ t ≡ u : T).
Proof.
  intros local obs typed. destruct obs as [s [st [ns shape]]].
  destruct (@Cert.deep_type_normalization_in cf gc Σ hNorm Γ t T s typed.1 st)
    as [nT [nt hn]].
  destruct (PCUICNormalComplete.deep_normal_reduction_certificate hn ns)
    as [A [u [[_ hr] _]]].
  destruct (PCUICNormalComplete.deep_red_term_parts hr) as [red nf].
  destruct (read_certificate _ red local T (s; (st, (ns, shape))) typed) as [trace path].
  exists u, trace. split; [exact path|]. split; [exact nf|].
  exact (graded_whred wfΣ hNorm hInj globals trace path local typed).
Qed.
End Traces.
