(* Distributed under the terms of the MIT license. *)
(** Safety for closed runtime programs of observable type. No syntax
    whitelist, guard-slot test on a trace, or termination witness from
    the caller is needed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICDeepNormal PCUICDeepNormalDeterminism PCUICNormalInjectivity
  PCUICUsage PCUICUsageTyping PCUICGlobalUsage PCUICGlobalTyping
  PCUICGradedReduction PCUICGradedEval PCUICRuntimeObservation
  PCUICRuntimeCertificate PCUICRuntimeValues.

Section Safety.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (globals : check_globals Σ = true).

Theorem observed_convergence {t T} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  ∑ u, whred Σ [] t u × runtime_value u × graded_typing Σ [] MMany u T × (Σ ⨾ [] ⊢ t ≡ u : T).
Proof.
  intros obs typed.
  destruct (observed_reduction (Γ := []) wfΣ hNorm hInj globals eq_refl obs typed)
    as [u [trace [_ [nf [tu conv]]]]].
  exists u. split; [exact trace|]. split; [|exact (tu, conv)].
  exact (classify_certificate wfΣ hNorm hInj _ nf eq_refl T obs tu).
Qed.

Definition first_runtime_step j : Type :=
  match j with
  | nj_red Γ t u => runtime_value u ->
      runtime_value t + (∑ v, ∑ h : whred1 Σ Γ t v, runtime_path h = true)
  | _ => unit
  end.

Lemma first_step j (h : normal_derivation Σ j) :
  runtime_path h = true -> first_runtime_step j.
Proof.
  induction h; cbn [first_runtime_step] in *; try solve [intros; exact tt].
  - intros _ val. now left.
  - intro path. apply Bool.andb_true_iff in path as [ok _].
    intro. right. now exists u, h1.
Qed.

Theorem observed_progress {t T} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  runtime_value t + (∑ u, ∑ step : whred1 Σ [] t u, runtime_path step = true).
Proof.
  intros obs typed.
  destruct (observed_reduction (Γ := []) wfΣ hNorm hInj globals eq_refl obs typed)
    as [u [trace [path [nf [tu _]]]]].
  exact (first_step _ trace path (classify_certificate wfΣ hNorm hInj _ nf eq_refl T obs tu)).
Qed.

Lemma observed_next {t u T} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  whred1 Σ [] t u -> ∑ step : whred1 Σ [] t u, runtime_path step = true.
Proof.
  intros obs typed actual.
  destruct (observed_progress obs typed) as [val|[v [step ok]]].
  - exfalso. exact (deep_whnf_nostep wfΣ (value_normal val) actual).
  - pose proof (weak_head_step_unique wfΣ _ _ _ _ actual step) as e.
    subst u. now exists step.
Qed.

Definition observed_trace_property j : Type :=
  match j with
  | nj_red Γ t u => Γ = [] -> forall T, observable (Σ := Σ) [] T ->
      graded_typing Σ [] MMany t T ->
      ∑ h : whred Σ [] t u, runtime_path h = true
  | _ => unit
  end.

Lemma observed_trace j (h : normal_derivation Σ j) : observed_trace_property j.
Proof.
  induction h; cbn [observed_trace_property] in *; try exact tt.
  - intros. exists (dn_red_refl Σ [] t). reflexivity.
  - intros -> Ty obs typed.
    destruct (observed_next obs typed h1) as [step ok].
    pose proof (graded_whred1 wfΣ hNorm hInj globals step ok eq_refl typed).1 as tu.
    destruct (IHh2 eq_refl Ty obs tu) as [rest path].
    exists (dn_red_step Σ [] t u v step rest). cbn [runtime_path]. now rewrite ok.
Qed.

Theorem observed_preservation {t u T} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  whred Σ [] t u -> graded_typing Σ [] MMany u T × (Σ ⨾ [] ⊢ t ≡ u : T).
Proof.
  intros obs typed h. destruct (observed_trace _ h eq_refl T obs typed) as [trace ok].
  exact (graded_whred wfΣ hNorm hInj globals trace ok eq_refl typed).
Qed.

Theorem observed_safety {t u T} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T -> whred Σ [] t u ->
  graded_typing Σ [] MMany u T × (Σ ⨾ [] ⊢ t ≡ u : T) ×
    (runtime_value u + (∑ v, whred1 Σ [] u v × graded_typing Σ [] MMany v T))%type.
Proof.
  intros obs typed h. destruct (observed_preservation obs typed h) as [tu conv].
  split; [exact tu|]. split; [exact conv|].
  destruct (observed_progress obs tu) as [val|[v [step ok]]]; [now left|].
  right. exists v. exact (step, (graded_whred1 wfΣ hNorm hInj globals step ok eq_refl tu).1).
Qed.

Theorem observed_canonicity {t ind u args md id} :
  declared_inductive Σ ind md id -> isCoFinite md.(ind_finite) = false ->
  constructor_mode id = MMany -> graded_typing Σ [] MMany t (tInd ind u args) ->
  ∑ k v fields, whred Σ [] t (tConstruct ind k v fields) ×
    graded_typing Σ [] MMany (tConstruct ind k v fields) (tInd ind u args) ×
    (Σ ⨾ [] ⊢ t ≡ tConstruct ind k v fields : tInd ind u args).
Proof.
  intros hd finite mode typed. pose proof (observe_ind wfΣ hd mode typed.1) as obs.
  destruct (observed_convergence obs typed) as [r [trace [value [tr conv]]]].
  destruct (finite_value_constructor wfΣ hNorm hInj hd finite obs tr value) as [k [v [fields ->]]].
  exists k, v, fields. exact (trace, (tr, conv)).
Qed.
End Safety.
