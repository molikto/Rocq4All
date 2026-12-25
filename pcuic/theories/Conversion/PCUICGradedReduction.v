(* Distributed under the terms of the MIT license. *)
(** Graded preservation for a computational fragment of PCUIC weak-head
    reduction. The input is an upstream [normal_derivation]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping
  PCUICCumulativitySpec PCUICAnnotatedSpine PCUICAnnotatedProjection
  PCUICAnnotatedCumulTyping PCUICDeepNormal PCUICNormalSound PCUICNormalInjectivity
  PCUICComputationalNormalSound PCUICUsage PCUICGlobalUsage PCUICUsageTyping
  PCUICGlobalTyping PCUICUsageReduction PCUICUsageIota PCUICUsageFix.
From MetaRocq.PCUIC Require PCUICNormalCertificate.
Import ComputationalSoundness.

(** Read the rules of the supplied trace, never the usage of a reduct.
    An SProp computation may discard its runtime obligations, so it
    cannot participate in a sequence that promises the same runtime mode.
    At a fixpoint the actual application slot must also be retained. *)
Definition retained_argument (a : app_annot) :=
  match runtime_grade a.(aa_name) a.(aa_sdom) with MMany => true | MZero => false end.

Fixpoint runtime_path {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {j} (h : normal_derivation Σ j) : bool :=
  match h with
  | dn_beta _ _ _ sB _ _ _ _ _ _ _ _ _ => negb (Sort.is_sprop sB)
  | dn_zeta _ _ _ _ _ _ _ | dn_rel _ _ _ _ | dn_delta _ _ _ _ _ _ _ => true
  | dn_iota _ _ _ _ _ p _ _ _ _ _ _ _ _ _ => negb (Sort.is_sprop p.(psort))
  | dn_cofix_proj _ _ _ _ _ _ _ _ _ _ _ | dn_proj _ _ _ _ _ _ _ _ _ _ => true
  | dn_fix _ _ _ _ _ _ a _ _ _ _ => retained_argument a
  | dn_fix_arg _ _ _ _ a _ _ _ _ _ _ _ ha => retained_argument a && runtime_path ha
  | dn_step_app _ _ _ sB _ _ _ _ _ hf => negb (Sort.is_sprop sB) && runtime_path hf
  | dn_step_proj _ _ _ _ _ _ _ hc => runtime_path hc
  | dn_step_case _ _ p _ _ _ _ _ _ _ hc => negb (Sort.is_sprop p.(psort)) && runtime_path hc
  | dn_red_refl _ _ => true
  | dn_red_step _ _ _ _ htu huv => runtime_path htu && runtime_path huv
  | _ => false
  end.

(** A local definition is checked in the tail of its declaration. *)
Lemma checked_local_body Σ Γ i b :
  check_lets Σ Γ = true ->
  option_map decl_body (nth_error Γ i) = Some (Some b) ->
  available (context_grades Γ) i = true ->
  runtime_usage Σ (lift0 (S i) b) (context_grades Γ) = true.
Proof.
  destruct (nth_error Γ i) as [d|] eqn:hd; [|discriminate].
  destruct d as [na [v|] A s]; [|discriminate].
  intros checked eq sel. cbn in eq. inversion eq; subst v.
  unfold available, context_grades in sel. rewrite List.nth_error_map, hd in sel.
  cbn in sel.
  destruct (List.nth_error_split Γ i hd) as [pre [tail [-> len]]].
  assert (val : usage Σ (context_grades tail) (runtime_grade na s) b = true).
  { clear len hd. induction pre as [|d pre ih].
    - apply Bool.andb_true_iff in checked as [_ val].
      apply Bool.andb_true_iff in val as [_ u]. exact u.
    - apply Bool.andb_true_iff in checked as [checked _]. now apply ih. }
  change (match runtime_grade na s with MMany => true | MZero => false end = true) in sel.
  destruct (runtime_grade na s); [discriminate|].
  set (d := vdef na s b A).
  change (runtime_usage Σ (lift0 (S i) b) (context_grades (pre ++ [d] ++ tail)) = true).
  rewrite List.app_assoc.
  unfold context_grades. rewrite List.map_app.
  pose proof (runtime_usage_lift Σ b [] (context_grades tail)
    (context_grades (pre ++ [d])) val) as h.
  unfold context_grades in h. rewrite List.length_map, List.length_app, len, Nat.add_1_r in h.
  exact h.
Qed.

Section Preservation.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ).

Lemma runtime_elementary j (h : normal_derivation Σ j) :
  runtime_path h = true -> elementary_reduction h.
Proof.
  induction h; cbn [runtime_path elementary_reduction] in *;
    try discriminate; try solve [intros; exact tt].
  - intros _ T ht. eapply (projected_field_retyping wfΣ hNorm hInj); eassumption.
  - intro hpath. apply Bool.andb_true_iff in hpath as [_ sub]. now apply IHh.
  - intro hpath. apply Bool.andb_true_iff in hpath as [_ sub]. now apply IHh.
  - intro hpath. apply Bool.andb_true_iff in hpath as [_ sub]. now apply IHh.
  - exact IHh.
  - intro hpath. apply Bool.andb_true_iff in hpath as [one rest].
    exact (IHh1 one, IHh2 rest).
Qed.

Definition preserves_usage j : Type :=
  match j with
  | nj_step Γ t u | nj_red Γ t u =>
      check_lets Σ Γ = true ->
      forall T, graded_typing Σ Γ MMany t T ->
        runtime_usage Σ u (context_grades Γ) = true
  | _ => unit
  end.

Context (globals : check_globals Σ = true).

Lemma runtime_preservation j (h : normal_derivation Σ j) :
  runtime_path h = true -> preserves_usage j.
Proof.
  induction h; cbn [runtime_path preserves_usage] in *; try discriminate;
    intros path local Ty typed.
  - apply Bool.negb_true_iff in path.
    pose proof (graded_beta wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ typed) as red.
    unfold result_mode in red. rewrite path in red. exact red.2.
  - exact (graded_zeta wfΣ _ _ _ _ _ _ _ _ _ typed).2.
  - eapply checked_local_body; [exact local|eassumption|exact typed.2].
  - refine (graded_delta wfΣ globals _ _ typed).2; eassumption.
  - apply Bool.negb_true_iff in path.
    refine (graded_runtime_iota wfΣ hNorm hInj globals _ path typed).2. assumption.
  - refine (graded_cofix_proj wfΣ _ typed).2. eassumption.
  - refine (graded_proj wfΣ hNorm hInj _ _ typed).2; eassumption.
  - refine (graded_unfold_fix wfΣ _ typed).2. eassumption.
  - apply Bool.andb_true_iff in path as [ret sub].
    destruct typed as [ht use].
    assert (ea : nth_error (pre ++ a :: suffix) #|pre| = Some a).
    { rewrite List.nth_error_app2 by reflexivity. now rewrite Nat.sub_diag. }
    pose proof (annotated_mkApps_argument ht ea).1 as ha.
    change (runtime_usage Σ (mkApps (tFix mfix idx) (pre ++ a :: suffix)) (context_grades Γ) = true) in use.
    rewrite !mkApps_app in use |- *. cbn [mkApps] in use |- *. eapply runtime_mkApps_head; [|exact use].
    cbn [mkApp runtime_usage runtime_usage_in aa_arg aa_sdom aa_scod aa_name].
    destruct (Sort.is_sprop (aa_scod a)); [reflexivity|].
    rewrite !Bool.andb_true_iff. intros [head arg]. split; [exact head|].
    unfold retained_argument in ret.
    destruct (runtime_grade (aa_name a) (aa_sdom a)); [discriminate|].
    exact (IHh sub local _ (ha, arg)).
  - apply Bool.andb_true_iff in path as [ns sub]. apply Bool.negb_true_iff in ns.
    destruct typed as [ht use].
    cbn [usage at_grade runtime_usage runtime_usage_in] in use |- *.
    rewrite ns, Bool.andb_true_iff in use |- *. destruct use as [head arg].
    split; [exact (IHh sub local _ (annotated_app_head ht, head))|exact arg].
  - apply Bool.andb_true_iff in path as [ns sub]. apply Bool.negb_true_iff in ns.
    destruct typed as [ht use].
    destruct (annotated_case_parts ht) as [ps [md [id [_ [_ [hc _]]]]]].
    cbn [usage at_grade runtime_usage runtime_usage_in] in use |- *.
    rewrite ns in use |- *. destruct (runtime_case_parameters Σ (ci_ind ci)); [|discriminate].
    rewrite !Bool.andb_true_iff in use |- *. destruct use as [[params scrut] branches].
    exact (conj (conj params (IHh sub local _ (hc, scrut))) branches).
  - destruct typed as [ht use].
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    apply Bool.andb_true_iff in use as [slot scrut]. apply Bool.andb_true_iff.
    exact (conj slot (IHh path local _ (hc, scrut))).
  - exact typed.2.
  - apply Bool.andb_true_iff in path as [one rest].
    pose proof (normal_derivation_elementary_reduction_sound wfΣ hNorm hInj _ h1
      (runtime_elementary _ h1 one) Ty typed.1) as conv.
    exact (IHh2 rest local Ty ((conv_typing wfΣ _ _ _ _ conv).2, IHh1 one local Ty typed)).
Qed.

(** One theorem for open terms and arbitrarily long supported weak-head
    reductions. Typing and usage are required only at the source. *)
Theorem graded_whred {Γ t u T σ} (trace : whred Σ Γ t u) :
  runtime_path trace = true ->
  check_lets Σ Γ = true ->
  graded_typing Σ Γ σ t T ->
  graded_typing Σ Γ σ u T × (Σ ⨾ Γ ⊢ t ≡ u : T).
Proof.
  intros path local src.
  destruct (elementary_whred_sound wfΣ hNorm hInj trace
    (runtime_elementary _ trace path) src.1) as [ht conv].
  split; [split; [exact ht|]|exact conv].
  destruct σ; [reflexivity|exact (runtime_preservation _ trace path local T src)].
Qed.

Theorem graded_whred1 {Γ t u T σ} (trace : whred1 Σ Γ t u) :
  runtime_path trace = true ->
  check_lets Σ Γ = true ->
  graded_typing Σ Γ σ t T ->
  graded_typing Σ Γ σ u T × (Σ ⨾ Γ ⊢ t ≡ u : T).
Proof.
  intros path local src.
  pose proof (normal_derivation_elementary_reduction_sound wfΣ hNorm hInj _ trace
    (runtime_elementary _ trace path) T src.1) as conv.
  split; [split; [exact (conv_typing wfΣ _ _ _ _ conv).2|]|exact conv].
  destruct σ; [reflexivity|exact (runtime_preservation _ trace path local T src)].
Qed.
End Preservation.

Corollary graded_program_whred
    {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env}
    (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn (Σ, Monomorphic_ctx))
    (hInj : DeepTypeCtorInjStatement (Σ, Monomorphic_ctx))
    {t u T} (trace : whred (Σ, Monomorphic_ctx) [] t u) :
  runtime_path trace = true -> graded_program Σ t T -> graded_program Σ u T.
Proof.
  intros path [env src]. split; [exact env|].
  exact (graded_whred (Σ := (Σ, Monomorphic_ctx)) env.1 hNorm hInj env.2
    trace path eq_refl src).1.
Qed.
