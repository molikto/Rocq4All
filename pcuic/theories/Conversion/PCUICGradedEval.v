(* Distributed under the terms of the MIT license. *)
(** Executable weak-head reduction for the closed graded core. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping
  PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICDeepNormal
  PCUICNormalInjectivity PCUICUsage PCUICGlobalUsage PCUICUsageTyping
  PCUICGlobalTyping PCUICGradedReduction PCUICGradedProgress PCUICGradedSafety.
From MetaRocq.PCUIC Require PCUICNormalCertificate PCUICNormalComplete.
From MetaRocq.PCUIC Require Import PCUICAnnotatedProjection PCUICAnnotatedSpine
  PCUICGlobalEnv PCUICNormalSound PCUICComputationalNormalSound PCUICNormalFormEquality.
Import ComputationalSoundness.
Module Cert := PCUICNormalCertificate.TypingCertificates.

(** This function assumes a checked input. In particular it need not
    compare instances or check constructor arities at reduction time. *)
Fixpoint head_step (Σ : global_env) (t : term) : option term :=
  match t with
  | tLetIn _ _ b _ body _ => Some (body{0 := b})
  | tConst k u =>
      match lookup_env Σ k with
      | Some (ConstantDecl cd) => option_map (fun b => b@[u]) cd.(cst_body)
      | _ => None
      end
  | tApp na sa sb A B f a =>
      match head_step Σ f with
      | Some g => Some (tApp na sa sb A B g a)
      | None =>
          match f with
          | tLambda _ _ _ _ _ b => Some (b{0 := a})
          | _ => None
          end
      end
  | tCase ci p c brs =>
      match head_step Σ c with
      | Some c' => Some (tCase ci p c' brs)
      | None =>
          match c with
          | tConstruct _ k _ args => option_map (iota_red ci.(ci_npar) p args) (nth_error brs k)
          | _ => None
          end
      end
  | tProj p u pars s c =>
      match head_step Σ c with
      | Some c' => Some (tProj p u pars s c')
      | None =>
          match c with
          | tConstruct _ 0 _ args => nth_error args (p.(proj_npars) + p.(proj_arg))
          | _ => None
          end
      end
  | _ => None
  end.

(** Exhausting the budget returns the current term. [head_value] tests
    whether evaluation has finished on the checked fragment. *)
Fixpoint run_head (Σ : global_env) (fuel : nat) (t : term) : term :=
  match fuel with
  | 0 => t
  | S n =>
      match head_step Σ t with
      | Some u => run_head Σ n u
      | None => t
      end
  end.

Section Evaluation.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (env : core_globals Σ = true)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (globals : check_globals Σ = true).

Definition computes_step j : Prop :=
  match j with
  | nj_step Γ t u => Γ = [] -> core_term t = true -> head_step Σ t = Some u
  | _ => True
  end.

Lemma computes_runtime j (h : normal_derivation Σ j) :
  runtime_path h = true -> computes_step j.
Proof.
  induction h; cbn [runtime_path computes_step] in *;
    try discriminate; try solve [intros; exact I];
    intros path -> core; try reflexivity.
  - destruct i; discriminate.
  - match goal with hd : declared_constant _ _ _ |- _ =>
      pose proof (declared_constant_to_gen (wfΣ := wfΣ) hd) as hl end.
    unfold declared_constant_gen in hl. cbn [head_step]. now rewrite hl, e.
  - cbn [head_step]. match goal with hbr : nth_error brs k = _ |- _ => now rewrite hbr end.
  - cbn [core_term] in core. apply core_mkApps in core. discriminate.
  - assumption.
  - apply core_mkApps in core. discriminate.
  - apply core_mkApps in core. discriminate.
  - apply Bool.andb_true_iff in path as [_ sub].
    cbn [core_term] in core. rewrite !Bool.andb_true_iff in core.
    destruct core as [[_ hf] _]. cbn [head_step]. now rewrite (IHh sub eq_refl hf).
  - apply Bool.andb_true_iff in path as [_ sub].
    cbn [core_term] in core. rewrite !Bool.andb_true_iff in core.
    destruct core as [[[_ hc] _] _]. cbn [head_step]. now rewrite (IHh sub eq_refl hc).
  - cbn [head_step]. now rewrite (IHh path eq_refl core).
Qed.

Lemma value_done t : head_value t = true -> head_step Σ t = None.
Proof. destruct t; try discriminate; reflexivity. Qed.

Theorem head_step_spec {t T} :
  core_term t = true -> graded_typing Σ [] MMany t T ->
  ((head_value t = true) × (head_step Σ t = None)) +
  (∑ u, (head_step Σ t = Some u) × whred1 Σ [] t u ×
     (core_term u = true) × graded_typing Σ [] MMany u T).
Proof.
  intros core typed.
  destruct (core_progress wfΣ env hNorm hInj globals core typed)
    as [[val _]|[u [step [cu [tu _]]]]].
  - left. exact (val, value_done _ val).
  - right. exists u. split; [|exact (step, (cu, tu))].
    destruct (core_next wfΣ hNorm hInj core typed step) as [h ok].
    exact (computes_runtime _ h ok eq_refl core).
Qed.

Lemma run_head_trace fuel {t T} :
  core_term t = true -> graded_typing Σ [] MMany t T ->
  whred Σ [] t (run_head Σ fuel t).
Proof.
  induction fuel as [|n ih] in t |- *; intros core typed; cbn [run_head].
  - apply dn_red_refl.
  - destruct (head_step_spec core typed) as [[_ done]|[u [e [step [cu tu]]]]].
    + rewrite done. apply dn_red_refl.
    + rewrite e. exact (dn_red_step Σ [] t u _ step (ih _ cu tu)).
Qed.

Theorem run_head_sound fuel {t T} :
  core_term t = true -> graded_typing Σ [] MMany t T ->
  let u := run_head Σ fuel t in
  (core_term u = true) × graded_typing Σ [] MMany u T × (Σ ⨾ [] ⊢ t ≡ u : T).
Proof.
  intros core typed.
  exact (core_whred wfΣ env hNorm hInj globals core typed (run_head_trace fuel core typed)).
Qed.

(** Certify just the steps needed here. The general certification
    theorem also handles quotient eliminations and neutral spines. *)
Definition core_certifies j : Type :=
  match j with
  | nj_step Γ t u => core_term t = true -> forall T, Σ ⨾ Γ ⊢ t : T -> Cert.whred1 Σ Γ t u
  | _ => unit
  end.

Lemma certify_core_step j (h : normal_derivation Σ j) :
  runtime_path h = true -> core_certifies j.
Proof.
  induction h; cbn [runtime_path core_certifies] in *;
    try discriminate; try solve [intros; exact tt]; intros path core T' ht.
  - apply Cert.dn_beta.
  - apply Cert.dn_zeta.
  - eapply Cert.dn_rel; eassumption.
  - eapply Cert.dn_delta; eassumption.
  - destruct (annotated_case_parts ht) as [ps [md [id [hd [_ [hc _]]]]]].
    eapply Cert.dn_iota with (mdecl := mdecl) (idecl := idecl)
      (indices := p.(pindices)) (T := T'); eassumption.
  - cbn [core_term] in core. apply core_mkApps in core. discriminate.
  - destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc _]]]]]]].
    eapply Cert.dn_proj.
    + exact ht.
    + exact (projected_field_retyping wfΣ hNorm hInj Γ p u pars s args u' arg e e0 T' ht).
    + exact e.
    + exact hd.
    + eapply (constructor_telescope_at_compared_instance wfΣ
        (declared_projection_constructor' hd) hc cu).
      apply (proj1 (normal_instance_eqb_spec Σ _ _)).
      exact (normal_form_eqb_sym Σ _ _ e0).
    + exact e0.
  - apply core_mkApps in core. discriminate.
  - apply core_mkApps in core. discriminate.
  - apply Bool.andb_true_iff in path as [_ sub].
    cbn [core_term] in core. rewrite !Bool.andb_true_iff in core.
    destruct core as [[_ hf] _]. apply Cert.dn_step_app.
    exact (IHh sub hf _ (annotated_app_head ht)).
  - apply Bool.andb_true_iff in path as [_ sub].
    cbn [core_term] in core. rewrite !Bool.andb_true_iff in core.
    destruct core as [[[_ cc] _] _].
    destruct (annotated_case_parts ht) as [ps [md [id [hd [_ [hc _]]]]]].
    eapply Cert.dn_step_case; [exact d|exact e|exact hc|exact (IHh sub cc _ hc)].
  - destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc _]]]]]]].
    apply Cert.dn_step_proj. exact (IHh path core _ hc).
Qed.

Lemma certified_next {t u T} :
  core_term t = true -> graded_typing Σ [] MMany t T ->
  whred1 Σ [] t u -> Cert.whred1 Σ [] t u.
Proof.
  intros core typed step.
  destruct (core_next wfΣ hNorm hInj core typed step) as [h ok].
  exact (certify_core_step _ h ok core T typed.1).
Qed.

(** The two relations have different premises for iota and projection.
    Certify the step supplied by progress, then use determinism on the
    certificate side to follow its trace to the same endpoint. *)
Definition follows_certificate j : Type :=
  match j with
  | nj_red Γ t u => Γ = [] -> forall T, core_term t = true ->
      graded_typing Σ [] MMany t T -> Cert.whnf Σ [] u ->
      (head_value u = true) × (∑ n, forall more, run_head Σ (n + more) t = u)
  | _ => unit
  end.

Lemma run_certificate j (h : Cert.certified_derivation Σ j) : follows_certificate j.
Proof.
  induction h; cbn [follows_certificate] in *; try exact tt.
  - intros -> T core typed normal.
    destruct (head_step_spec core typed) as [[val done]|[u [_ [step _]]]].
    + split; [exact val|]. exists 0. intros [|n]; [reflexivity|].
      cbn [Nat.add run_head]. now rewrite done.
    + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj normal
        (certified_next core typed step)).
  - intros -> T core typed normal.
    destruct (head_step_spec core typed) as [[val _]|[w [e [step [cw tw]]]]].
    + assert (nf : Cert.whnf Σ [] t).
      { destruct t; try discriminate; solve [constructor]. }
      exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj nf h1).
    + pose proof (PCUICNormalComplete.weak_head_step_unique wfΣ hNorm hInj
        _ _ _ _ (certified_next core typed step) h1) as eq. subst w.
      destruct (IHh2 eq_refl T cw tw normal) as [val [n hn]].
      split; [exact val|]. exists (S n). intro more.
      cbn [Nat.add run_head]. rewrite e. apply hn.
Qed.

(** The normalization hypothesis treats proofs by proof irrelevance.
    For a non-SProp type its certificate includes actual head reduction. *)
Theorem run_head_converges {t T s} :
  core_term t = true -> graded_typing Σ [] MMany t T ->
  Σ ⨾ [] ⊢ T : tSort s -> Sort.is_sprop s = false ->
  ∑ u n, (head_value u = true) × whred Σ [] t u ×
    graded_typing Σ [] MMany u T × (forall more, run_head Σ (n + more) t = u).
Proof.
  intros core typed sorted relevant.
  destruct (@Cert.deep_type_normalization_in cf gc Σ hNorm [] t T s typed.1 sorted)
    as [nT [nt hn]].
  destruct (PCUICNormalComplete.deep_normal_reduction_certificate hn relevant)
    as [A [u [[_ hr] _]]].
  destruct (PCUICNormalComplete.deep_red_term_parts hr) as [red nf].
  destruct (run_certificate _ red eq_refl T core typed nf) as [val [n stable]].
  pose proof (run_head_trace (n + 0) core typed) as trace.
  rewrite stable in trace.
  exists u, n. split; [exact val|]. split; [exact trace|].
  exact ((core_whred wfΣ env hNorm hInj globals core typed trace).2.1, stable).
Qed.

(** Canonicity from the source alone, without an input trace or a
    hypothesis that the program has already reached weak-head form. *)
Corollary run_inductive {t ind inst args s} :
  core_term t = true -> graded_typing Σ [] MMany t (tInd ind inst args) ->
  Σ ⨾ [] ⊢ tInd ind inst args : tSort s -> Sort.is_sprop s = false ->
  ∑ k v fields n, graded_typing Σ [] MMany (tConstruct ind k v fields) (tInd ind inst args) ×
    (forall more, run_head Σ (n + more) t = tConstruct ind k v fields).
Proof.
  intros core typed sorted ns.
  destruct (run_head_converges core typed sorted ns) as [u [n [val [_ [tu stable]]]]].
  destruct (canonical_constructor wfΣ hNorm hInj val tu.1) as [k [v [fields ->]]].
  exists k, v, fields, n. exact (tu, stable).
Qed.

Corollary run_function {t na sa sb A B s} :
  core_term t = true -> graded_typing Σ [] MMany t (tProd na sa sb A B) ->
  Σ ⨾ [] ⊢ tProd na sa sb A B : tSort s -> Sort.is_sprop s = false ->
  ∑ na' sa' sb' A' B' b n,
    graded_typing Σ [] MMany (tLambda na' sa' sb' A' B' b) (tProd na sa sb A B) ×
    (forall more, run_head Σ (n + more) t = tLambda na' sa' sb' A' B' b).
Proof.
  intros core typed sorted ns.
  destruct (run_head_converges core typed sorted ns) as [u [n [val [_ [tu stable]]]]].
  destruct (canonical_function wfΣ hNorm hInj val tu.1) as (m & x & y & U & V & b & ->).
  exists m, x, y, U, V, b, n. exact (tu, stable).
Qed.
End Evaluation.
