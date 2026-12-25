(* Distributed under the terms of the MIT license. *)
(** A syntactic fragment closed under computation. Unlike [computational_head]
    this checks code that can become active after a step. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping
  PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICDeepNormal
  PCUICNormalInjectivity PCUICDeepNormalDeterminism PCUICUsage PCUICGlobalUsage
  PCUICUsageTyping PCUICGlobalTyping PCUICGradedReduction PCUICGradedProgress.
From MetaRocq.PCUIC Require PCUICNormalCertificate.

(** Type annotations never become the subject of a weak-head step. We
    check all term arguments, including erased arguments, conservatively.
    A branch let can enter a reduct through [expand_lets]. *)
Fixpoint core_term (t : term) : bool :=
  match t with
  | tRel _ | tSort _ | tProd _ _ _ _ _ | tInd _ _ _ | tConst _ _ => true
  | tLambda _ _ _ _ _ b => core_term b
  | tLetIn _ _ b _ t _ => core_term b && core_term t
  | tApp _ _ s _ _ f a => negb (Sort.is_sprop s) && core_term f && core_term a
  | tConstruct _ _ _ args => forallb core_term args
  | tProj _ _ _ _ c => core_term c
  | tCase _ p c brs =>
      negb (Sort.is_sprop p.(psort)) && core_term c && forallb core_term p.(pparams) &&
      forallb (fun br =>
        forallb (fun d => match d.(decl_body) with
                          | Some b => core_term b | None => true end) br.(bcontext)
        && core_term br.(bbody)) brs
  | _ => false
  end.

Definition core_context (Δ : context) :=
  forallb (fun d => match d.(decl_body) with
                    | Some b => core_term b | None => true end) Δ.

Lemma core_head Σ t :
  runtime_usage Σ t [] = true -> core_term t = true -> computational_head t = true.
Proof.
  induction t; cbn [runtime_usage runtime_usage_in core_term computational_head];
    try discriminate; try reflexivity.
  - destruct n; discriminate.
  - destruct (Sort.is_sprop sB); [discriminate|].
    rewrite !Bool.andb_true_iff. intros [hf _] [[_ cf] _]. split; [reflexivity|now apply IHt3].
  - destruct (Sort.is_sprop (psort p)); [discriminate|].
    destruct (runtime_case_parameters Σ (ci_ind indn)); [|discriminate].
    rewrite !Bool.andb_true_iff. intros [[_ hc] _] [[[_ cc] _] _].
    split; [reflexivity|now apply IHt].
  - rewrite Bool.andb_true_iff. intros [_ hc]. now apply IHt.
Qed.

Lemma core_lift n : forall t k, core_term t = true -> core_term (lift n k t) = true.
Proof.
  fix IH 1. destruct t; intro cutoff; cbn [lift core_term]; try discriminate; try reflexivity.
  - apply IH.
  - rewrite !Bool.andb_true_iff. intros [a b]. split; now apply IH.
  - rewrite !Bool.andb_true_iff. intros [[s f] a]. repeat split; auto.
  - induction args as [|x xs ih]; [reflexivity|]. cbn [map forallb].
    rewrite !Bool.andb_true_iff. intros [a l]. split; auto.
  - destruct p as [pars idx s u ctx ret]. cbn [map_predicate_k psort pparams].
    rewrite !Bool.andb_true_iff. intros [[[ns c] cp] cb]. repeat split; auto.
    + induction pars as [|x xs ih]; [reflexivity|]. cbn [map forallb] in cp |- *.
      apply Bool.andb_true_iff in cp as [a l]. apply Bool.andb_true_iff. split; auto.
    + induction brs as [|[Δ b] brs ih]; [reflexivity|].
      cbn [map forallb map_branch_k bcontext bbody id] in cb |- *.
      rewrite !Bool.andb_true_iff in cb |- *. destruct cb as [[d a] l]. repeat split; auto.
  - apply IH.
Qed.

Lemma core_subst sub (ok : forallb core_term sub = true) :
  forall t k, core_term t = true -> core_term (subst sub k t) = true.
Proof.
  fix IH 1. destruct t; intro cutoff; cbn [subst core_term]; try discriminate; try reflexivity.
  - destruct (Nat.leb cutoff n); [|reflexivity].
    destruct (nth_error sub (n - cutoff)) eqn:e; [|reflexivity].
    intro. apply core_lift. rewrite List.forallb_forall in ok. exact (ok _ (List.nth_error_In _ _ e)).
  - apply IH.
  - rewrite !Bool.andb_true_iff. intros [a b]. split; now apply IH.
  - rewrite !Bool.andb_true_iff. intros [[s f] a]. repeat split; auto.
  - induction args as [|x xs ih]; [reflexivity|]. cbn [map forallb].
    rewrite !Bool.andb_true_iff. intros [a l]. split; auto.
  - destruct p as [pars idx s u ctx ret]. cbn [map_predicate_k psort pparams].
    rewrite !Bool.andb_true_iff. intros [[[ns c] cp] cb]. repeat split; auto.
    + induction pars as [|x xs ih]; [reflexivity|]. cbn [map forallb] in cp |- *.
      apply Bool.andb_true_iff in cp as [a l]. apply Bool.andb_true_iff. split; auto.
    + induction brs as [|[Δ b] brs ih]; [reflexivity|].
      cbn [map forallb map_branch_k bcontext bbody id] in cb |- *.
      rewrite !Bool.andb_true_iff in cb |- *. destruct cb as [[d a] l]. repeat split; auto.
  - apply IH.
Qed.

Lemma core_instance u : forall t, core_term t = true -> core_term t@[u] = true.
Proof.
  fix IH 1. destruct t; cbn [subst_instance subst_instance_constr core_term];
    try discriminate; try reflexivity.
  - apply IH.
  - rewrite !Bool.andb_true_iff. intros [a b]. split; now apply IH.
  - destruct sB; cbn [subst_instance_sort Sort.is_sprop]; try discriminate;
      rewrite !Bool.andb_true_iff; intros [[s f] a]; repeat split; auto.
  - induction args as [|x xs ih]; [reflexivity|]. cbn [map forallb].
    rewrite !Bool.andb_true_iff. intros [a l]. split; auto.
  - destruct p as [pars idx s inst ctx ret]. cbn [map_predicate psort pparams].
    assert (e : Sort.is_sprop (subst_instance_sort u s) = Sort.is_sprop s)
      by (destruct s; reflexivity).
    rewrite e, !Bool.andb_true_iff. intros [[[ns c] cp] cb]. repeat split; auto.
    + induction pars as [|x xs ih]; [reflexivity|]. cbn [map forallb] in cp |- *.
      apply Bool.andb_true_iff in cp as [a l]. apply Bool.andb_true_iff. split; auto.
    + induction brs as [|[Δ b] brs ih]; [reflexivity|].
      cbn [map forallb map_branch bcontext bbody id] in cb |- *.
      rewrite !Bool.andb_true_iff in cb |- *. destruct cb as [[d a] l]. repeat split; auto.
  - apply IH.
Qed.

Lemma core_instance_context Δ u :
  core_context Δ = true -> core_context Δ@[u] = true.
Proof.
  unfold core_context. induction Δ as [|[na [b|] A s] Δ ih]; [reflexivity| |].
  - cbn. rewrite !Bool.andb_true_iff. intros [a l]. split; [now apply core_instance|auto].
  - exact ih.
Qed.

Lemma core_subst_context sub Δ :
  forallb core_term sub = true -> core_context Δ = true ->
  core_context (subst_context sub 0 Δ) = true.
Proof.
  intro ok. unfold core_context. induction Δ as [|[na [b|] A s] Δ ih]; [reflexivity| |];
    match goal with |- context [subst_context sub 0 (?d :: ?ds)] =>
      change (d :: ds) with (ds ,, d) end;
      rewrite subst_context_snoc0; cbn; [|exact ih].
  rewrite !Bool.andb_true_iff. intros [a l]. split; [now apply core_subst|auto].
Qed.

Lemma core_extended Δ n :
  core_context Δ = true -> forallb core_term (extended_subst Δ n) = true.
Proof.
  unfold core_context. induction Δ as [|[na [b|] A s] Δ ih] in n |- *; [reflexivity| |].
  - cbn. rewrite !Bool.andb_true_iff. intros [a l]. split; [|auto].
    apply core_subst; [auto|now apply core_lift].
  - exact (ih (S n)).
Qed.

Lemma core_rev_skipn args n :
  forallb core_term args = true -> forallb core_term (List.rev (List.skipn n args)) = true.
Proof.
  rewrite !List.forallb_forall. intros all t h. apply all.
  apply List.in_rev in h. rewrite <- (List.firstn_skipn n args). now apply List.in_or_app; right.
Qed.

Lemma core_iota n p args br :
  forallb core_term args = true ->
  forallb core_term p.(pparams) = true ->
  core_context br.(bcontext) = true ->
  core_term br.(bbody) = true ->
  core_term (iota_red n p args br) = true.
Proof.
  intros fields params ctx body. unfold iota_red, expand_lets, expand_lets_k.
  apply core_subst; [now apply core_rev_skipn|].
  apply core_subst; [|now apply core_lift].
  apply core_extended. unfold inst_case_branch_context, inst_case_context.
  apply core_subst_context; [exact (core_rev_skipn _ 0 params)|now apply core_instance_context].
Qed.

(** Only the bodies of runtime constants can be unfolded by a graded
    computational head. The terms of static declarations are unrestricted. *)
Definition core_globals (Σ : global_env) :=
  forallb (fun entry =>
    match snd entry with
    | ConstantDecl cd =>
        match cd.(cst_body) with
        | Some b => if runtime_definition cd then core_term b else true
        | None => true
        end
    | InductiveDecl _ => true
    end) Σ.(declarations).

Lemma core_mkApps f args : core_term (mkApps f args) = true -> core_term f = true.
Proof.
  induction args as [|a args ih] in f |- *; [trivial|].
  intro h. specialize (ih _ h). cbn [mkApp core_term] in ih.
  rewrite !Bool.andb_true_iff in ih. exact (proj2 (proj1 ih)).
Qed.

Section Safety.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (env : core_globals Σ = true).

Lemma core_delta {kn cd b} :
  declared_constant Σ kn cd -> cd.(cst_body) = Some b ->
  runtime_constant Σ kn = true -> core_term b = true.
Proof.
  intros hd eb use. rewrite (declared_runtime_constant wfΣ hd) in use.
  pose proof env as check. unfold core_globals in check.
  rewrite List.forallb_forall in check.
  specialize (check (kn, ConstantDecl cd) hd). cbn [snd] in check.
  now rewrite eb, use in check.
Qed.

Definition core_step_property j : Prop :=
  match j with
  | nj_step _ t u => runtime_usage Σ t [] = true -> core_term t = true -> core_term u = true
  | _ => True
  end.

Lemma core_step j (h : normal_derivation Σ j) :
  runtime_path h = true -> core_step_property j.
Proof.
  induction h; cbn [runtime_path core_step_property] in *;
    try discriminate; try solve [intros; exact I];
    intros path use core.
  - cbn [core_term] in core. rewrite !Bool.andb_true_iff in core.
    destruct core as [[_ body] arg].
    apply core_subst; [apply Bool.andb_true_iff; exact (conj arg eq_refl)|exact body].
  - apply Bool.andb_true_iff in core as [arg body].
    apply core_subst; [apply Bool.andb_true_iff; exact (conj arg eq_refl)|exact body].
  - destruct i; discriminate.
  - apply core_instance. eapply core_delta; eassumption.
  - cbn [core_term] in core. rewrite !Bool.andb_true_iff in core.
    destruct core as [[[_ args_ok] pars] branches].
    rewrite List.forallb_forall in branches.
    specialize (branches br (List.nth_error_In _ _ ltac:(eassumption))).
    apply Bool.andb_true_iff in branches as [ctx body].
    exact (core_iota _ _ _ _ args_ok pars ctx body).
  - cbn [core_term] in core. apply core_mkApps in core. discriminate.
  - cbn [core_term] in core. rewrite List.forallb_forall in core.
    apply core. eapply List.nth_error_In; eassumption.
  - apply core_mkApps in core. discriminate.
  - apply core_mkApps in core. discriminate.
  - apply Bool.andb_true_iff in path as [ns sub]. apply Bool.negb_true_iff in ns.
    cbn [runtime_usage runtime_usage_in] in use. rewrite ns in use.
    apply Bool.andb_true_iff in use as [uf _].
    cbn [core_term] in core |- *. rewrite !Bool.andb_true_iff in core |- *.
    destruct core as [[s cf'] aok]. exact (conj (conj s (IHh sub uf cf')) aok).
  - apply Bool.andb_true_iff in path as [ns sub]. apply Bool.negb_true_iff in ns.
    cbn [runtime_usage runtime_usage_in] in use. rewrite ns in use.
    destruct (runtime_case_parameters Σ ci.(ci_ind)); [|discriminate].
    rewrite !Bool.andb_true_iff in use. destruct use as [[_ uc] _].
    cbn [core_term] in core |- *. rewrite !Bool.andb_true_iff in core |- *.
    destruct core as [[[s cc] pars] branches].
    exact (conj (conj (conj s (IHh sub uc cc)) pars) branches).
  - apply Bool.andb_true_iff in use as [_ uc]. exact (IHh path uc core).
Qed.

Context (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (globals : check_globals Σ = true).

(** The upstream step supplied by the caller may be a different proof.
    Determinism identifies its target with that of the step we constructed. *)
Lemma core_next {t u T} :
  core_term t = true -> graded_typing Σ [] MMany t T -> whred1 Σ [] t u ->
  ∑ step : whred1 Σ [] t u, runtime_path step = true.
Proof.
  intros core typed actual.
  destruct (closed_head_progress wfΣ hNorm hInj t T (core_head _ _ typed.2 core) typed)
    as [val|[v [step ok]]].
  - exfalso. exact (deep_whnf_nostep wfΣ (head_value_whnf val) actual).
  - pose proof (weak_head_step_unique wfΣ _ _ _ _ actual step) as e.
    subst u. now exists step.
Qed.

Definition core_trace_property j : Type :=
  match j with
  | nj_red Γ t u => Γ = [] -> forall T, core_term t = true ->
      graded_typing Σ [] MMany t T ->
      (core_term u = true) × (∑ trace : whred Σ [] t u, runtime_path trace = true)
  | _ => unit
  end.

Lemma core_trace j (h : normal_derivation Σ j) : core_trace_property j.
Proof.
  induction h; cbn [core_trace_property] in *; try exact tt.
  - intros _ T core typed. split; [exact core|]. exists (dn_red_refl Σ [] t). reflexivity.
  - intros -> T core typed.
    destruct (core_next core typed h1) as [step ok].
    pose proof (core_step _ step ok typed.2 core) as cu.
    pose proof (graded_whred1 wfΣ hNorm hInj globals step ok eq_refl typed).1 as tu.
    destruct (IHh2 eq_refl T cu tu) as [cv [rest path]].
    split; [exact cv|]. exists (dn_red_step Σ [] t u v step rest).
    cbn [runtime_path]. now rewrite ok.
Qed.

(** Every upstream weak-head trace from a closed core term preserves
    its type, grade, membership in the fragment, and conversion. *)
Theorem core_whred {t u T} :
  core_term t = true -> graded_typing Σ [] MMany t T -> whred Σ [] t u ->
  (core_term u = true) × graded_typing Σ [] MMany u T × (Σ ⨾ [] ⊢ t ≡ u : T).
Proof.
  intros core typed red. destruct (core_trace _ red eq_refl T core typed) as [cu [trace ok]].
  exact (cu, graded_whred wfΣ hNorm hInj globals trace ok eq_refl typed).
Qed.

Definition core_outcome t T :=
  (((head_value t = true) × whnf Σ [] t) + (∑ u, whred1 Σ [] t u × (core_term u = true) ×
    graded_typing Σ [] MMany u T × (Σ ⨾ [] ⊢ t ≡ u : T)))%type.

Theorem core_progress {t T} :
  core_term t = true -> graded_typing Σ [] MMany t T -> core_outcome t T.
Proof.
  intros core typed.
  destruct (closed_head_progress wfΣ hNorm hInj t T (core_head _ _ typed.2 core) typed)
    as [val|[u [step ok]]].
  - left. exact (val, head_value_whnf val).
  - right. exists u. split; [exact step|]. split.
    + exact (core_step _ step ok typed.2 core).
    + exact (graded_whred1 wfΣ hNorm hInj globals step ok eq_refl typed).
Qed.

(** No reachable term gets stuck. Neither an accepted trace nor a
    computational-head hypothesis is required of the target. *)
Theorem core_safety {t u T} :
  core_term t = true -> graded_typing Σ [] MMany t T -> whred Σ [] t u ->
  graded_typing Σ [] MMany u T × core_outcome u T.
Proof.
  intros core typed red. destruct (core_whred core typed red) as [cu [tu _]].
  exact (tu, core_progress cu tu).
Qed.

Corollary core_inductive_canonicity {t u ind inst args} :
  core_term t = true -> graded_typing Σ [] MMany t (tInd ind inst args) ->
  whred Σ [] t u -> whnf Σ [] u ->
  ∑ k v fields, u = tConstruct ind k v fields.
Proof.
  intros core typed red nf.
  destruct (core_safety core typed red) as [tu [[val _]|[w [step _]]]].
  - exact (canonical_constructor wfΣ hNorm hInj val tu.1).
  - exfalso. exact (deep_whnf_nostep wfΣ nf step).
Qed.

Corollary core_function_canonicity {t u na sa sb A B} :
  core_term t = true -> graded_typing Σ [] MMany t (tProd na sa sb A B) ->
  whred Σ [] t u -> whnf Σ [] u ->
  ∑ na' sa' sb' A' B' b, u = tLambda na' sa' sb' A' B' b.
Proof.
  intros core typed red nf.
  destruct (core_safety core typed red) as [tu [[val _]|[w [step _]]]].
  - exact (canonical_function wfΣ hNorm hInj val tu.1).
  - exfalso. exact (deep_whnf_nostep wfΣ nf step).
Qed.
End Safety.
