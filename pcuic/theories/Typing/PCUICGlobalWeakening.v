(* Distributed under the terms of the MIT license. *)
(** Extending a signature preserves existing runtime permissions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUsage
  PCUICGlobalUsage PCUICUsageTyping PCUICGlobalTyping PCUICWeakeningEnv
  PCUICWeakeningEnvTyp.

Section Lookup.
Context {Σ Σ' : global_env}
  (keep : forall kn d, lookup_env Σ kn = Some d -> lookup_env Σ' kn = Some d).

Lemma runtime_constructor_extends ind k grades :
  runtime_constructor Σ ind k = Some grades ->
  runtime_constructor Σ' ind k = Some grades.
Proof.
  unfold runtime_constructor.
  destruct (lookup_env Σ ind.(inductive_mind)) eqn:e; [|discriminate].
  now rewrite (keep _ _ e).
Qed.

Lemma runtime_usage_in_extends lookup : forall t γ,
  runtime_usage_in Σ lookup t γ = true ->
  runtime_usage_in Σ' lookup t γ = true.
Proof.
  fix IH 1. destruct t; intro γ; cbn [runtime_usage_in];
    try discriminate; try reflexivity; try (exact (fun h => h)).
  - destruct (lookup n) as [grades|]; [|discriminate]. revert grades.
    induction l as [|a l ih]; intros [|r grades]; cbn [map check_spine];
      try discriminate; try reflexivity.
    rewrite !Bool.andb_true_iff. intros [ha hl]. split.
    + destruct r; [reflexivity|]. now apply IH.
    + now apply ih.
  - apply IH.
  - destruct (Sort.is_sprop sB); [reflexivity|]. apply IH.
  - rewrite !Bool.andb_true_iff. intros [hb ht]. split.
    + destruct (runtime_grade na sB); [reflexivity|]. now apply IH.
    + now apply IH.
  - destruct (Sort.is_sprop sB); [reflexivity|].
    rewrite !Bool.andb_true_iff. intros [hf ha]. split.
    + now apply IH.
    + destruct (runtime_grade na sA); [reflexivity|]. now apply IH.
  - unfold runtime_constant. destruct (lookup_env Σ k) eqn:e; [|discriminate].
    now rewrite (keep _ _ e).
  - destruct (runtime_constructor Σ ind n) as [grades|] eqn:e; [|discriminate].
    rewrite (runtime_constructor_extends _ _ _ e). clear e. revert grades.
    induction args as [|a l ih]; intros [|r grades]; cbn [map check_spine];
      try discriminate; try reflexivity.
    rewrite !Bool.andb_true_iff. intros [ha hl]. split.
    + destruct r; [reflexivity|]. now apply IH.
    + now apply ih.
  - destruct (Sort.is_sprop (psort p)); [reflexivity|].
    unfold runtime_case_parameters.
    destruct (lookup_env Σ (inductive_mind (ci_ind indn))) as [[cd|md]|] eqn:e;
      try discriminate.
    rewrite (keep _ _ e).
    destruct (nth_error (ind_bodies md) (inductive_ind (ci_ind indn))) as [idecl|];
      [|discriminate].
    destruct (ind_relevance idecl), (constructor_mode idecl); try discriminate.
    rewrite !Bool.andb_true_iff. intros [[ha hc] hb]. split.
    + split; [|now apply IH]. revert ha.
      generalize (argument_grades MMany (List.rev md.(ind_params))).
      destruct p as [params idx s inst ctx ret]. cbn [pparams].
      induction params as [|a l ih]; intros [|r grades]; cbn [map check_spine];
        try discriminate; try reflexivity.
      rewrite !Bool.andb_true_iff. intros [ha hl]. split.
      * destruct r; [reflexivity|]. now apply IH.
      * now apply ih.
    + induction brs as [|br brs ih]; [reflexivity|].
      cbn [forallb] in hb |- *. apply Bool.andb_true_iff in hb as [use tail].
      apply Bool.andb_true_iff. split; [now apply IH|now apply ih].
  - unfold runtime_projection.
    destruct (runtime_constructor Σ p.(proj_ind) 0) as [grades|] eqn:e; [|discriminate].
    rewrite (runtime_constructor_extends _ _ _ e), !Bool.andb_true_iff.
    intros [hp hc]. split; [exact hp|now apply IH].
  - rewrite !Bool.andb_true_iff. intros [check bodies]. split; [exact check|].
    set (Δ := List.rev (rec_grades mfix) ++ γ) in *. clear check. clearbody Δ.
    induction mfix as [|d m ih]; [reflexivity|].
    cbn [forallb] in bodies |- *. apply Bool.andb_true_iff in bodies as [hd hm].
    apply Bool.andb_true_iff. split; [|now apply ih].
    destruct (rec_grade d); [reflexivity|now apply IH].
  - rewrite !Bool.andb_true_iff. intros [check bodies]. split; [exact check|].
    set (Δ := List.rev (rec_grades mfix) ++ γ) in *. clear check. clearbody Δ.
    induction mfix as [|d m ih]; [reflexivity|].
    cbn [forallb] in bodies |- *. apply Bool.andb_true_iff in bodies as [hd hm].
    apply Bool.andb_true_iff. split; [|now apply ih].
    destruct (rec_grade d); [reflexivity|now apply IH].
Qed.

Lemma usage_extends γ σ t :
  usage Σ γ σ t = true -> usage Σ' γ σ t = true.
Proof. destruct σ; [reflexivity|apply runtime_usage_in_extends]. Qed.

Lemma check_lets_extends Δ : check_lets Σ Δ = true -> check_lets Σ' Δ = true.
Proof.
  induction Δ as [|d Δ ih]; [reflexivity|].
  cbn [check_lets]. rewrite !Bool.andb_true_iff. intros [tail hd].
  split; [now apply ih|]. destruct (decl_body d); [|reflexivity].
  apply Bool.andb_true_iff in hd as [cl hu]. apply Bool.andb_true_iff.
  split; [exact cl|now apply usage_extends].
Qed.

Lemma check_declaration_extends d :
  check_declaration_usage Σ d = true -> check_declaration_usage Σ' d = true.
Proof.
  destruct d as [cd|md]; cbn [check_declaration_usage].
  - destruct cd.(cst_body), (runtime_definition cd); try reflexivity.
    rewrite !Bool.andb_true_iff. intros [cl hu]. split; [exact cl|].
    now apply runtime_usage_in_extends.
  - rewrite !Bool.andb_true_iff, !List.forallb_forall.
    intros [hp hi]. split; [now apply check_lets_extends|].
    intros id hin. specialize (hi id hin). unfold check_inductive_usage in *.
    rewrite !Bool.andb_true_iff, !List.forallb_forall in *.
    destruct hi as [hidx hc]. split; [now apply check_lets_extends|].
    intros cd hcd. apply check_lets_extends. exact (hc cd hcd).
Qed.
End Lookup.

Section Weakening.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.

Lemma graded_weakening_env {Σ : global_env_ext} {Γ σ t T Σ'} :
  graded_typing Σ Γ σ t T -> wf Σ' -> extends Σ.1 Σ' ->
  graded_typing (Σ', Σ.2) Γ σ t T.
Proof.
  intros [ht hu] hw ext. split.
  - exact (weakening_env_typing _ _ _ _ ht _ hw ext).
  - eapply usage_extends; [|exact hu].
    intros kn d. exact (extends_lookup _ _ kn d hw ext).
Qed.

(** To check an extension it suffices to check the new declaration.
    The ordinary wf premise rules out shadowing of existing names. *)
Lemma graded_wf_add {Σ kn d} :
  graded_wf Σ -> wf (add_global_decl Σ (kn, d)) ->
  check_declaration_usage (add_global_decl Σ (kn, d)) d = true ->
  graded_wf (add_global_decl Σ (kn, d)).
Proof.
  intros [_ ok] hw hd. split; [exact hw|].
  assert (ext : extends Σ (add_global_decl Σ (kn, d))).
  { destruct (extends_refl Σ) as [hu _ hr]. split; [exact hu| |exact hr].
    apply strictly_extends_decls_extends_part. exists [(kn, d)]. reflexivity. }
  unfold check_globals in *. rewrite List.forallb_forall in *.
  intros entry [e|hin]; [now subst entry|].
  eapply check_declaration_extends; [|exact (ok entry hin)].
  intros nm decl. exact (extends_lookup _ _ nm decl hw ext).
Qed.
End Weakening.
