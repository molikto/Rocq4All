(* Distributed under the terms of the MIT license. *)
(** Computation of matches and projections after erasure. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICEquality PCUICGlobalEnv PCUICCases PCUICContextSubst PCUICUnivSubst PCUICUsage
  PCUICGlobalUsage PCUICUsageTyping PCUICGlobalTyping PCUICUsageIota
  PCUICRuntimeErasure PCUICRuntimeGlobals.

(** Use the predicate's parameters and the constructor's fields. Computed
    fields are evaluated from erased code in the target signature. Only
    the field portion of the resulting substitution binds branch variables. *)
Definition code_iota E ci k params args (brs : list (branch term)) :=
  match field_code E ci.(ci_ind) k, nth_error brs k with
  | Some Δ, Some br =>
      let sub := mk_ctx_subst Δ (params ++ List.skipn ci.(ci_npar) args) in
      Some (subst0 (List.firstn #|br.(bcontext)| sub) br.(bbody))
  | _, _ => None
  end.

Lemma erase_skip_params Σ δ δ' args :
  #|δ| <= #|args| ->
  List.skipn #|δ| (erased_args Σ (δ ++ δ') args) =
  erased_args Σ δ' (List.skipn #|δ| args).
Proof.
  unfold erased_args. induction δ as [|ρ δ ih] in args |- *; [reflexivity|].
  destruct args; cbn; [lia|]. intro len. apply ih. lia.
Qed.

Lemma erase_prefix Σ δ δ' sub :
  List.firstn #|δ| (erased_args Σ (δ ++ δ') sub) =
  erased_args Σ δ (List.firstn #|δ| sub).
Proof.
  unfold erased_args. induction δ in sub |- *; [reflexivity|].
  destruct sub; [reflexivity|]. cbn [List.firstn List.app List.length map mask]. now rewrite IHδ.
Qed.

Section Cases.
Context {positivity_criterion : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}
  {positivity_stable : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (globals : check_globals Σ = true).

Lemma erase_branch_substitution {ind k md id cd p br fields γ} :
  declared_constructor Σ (ind,k) md id cd ->
  #|p.(pparams)| = context_assumptions md.(ind_params) ->
  #|fields| = context_assumptions cd.(cstr_args) ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
  runtime_usage Σ br.(bbody) (context_grades br.(bcontext) ++ γ) = true ->
  let Δ := md.(ind_params) ,,, cd.(cstr_args) in
  let args := erased_args Σ (argument_grades MMany (List.rev Δ)) (p.(pparams) ++ fields) in
  let sub := mk_ctx_subst (erase_telescope Σ Δ) args in
  subst0 (List.firstn #|br.(bcontext)| sub) (erase_runtime Σ br.(bbody)) =
    erase_runtime Σ (subst0 (List.rev fields)
      (expand_lets (inst_case_branch_context p br) br.(bbody))).
Proof.
  intros hd np nf ha use Δ args sub.
  set (tel := cstr_telescope ind md cd p.(puinst)).
  set (full := mk_ctx_subst tel (p.(pparams) ++ fields)).
  assert (hs : context_subst tel (p.(pparams) ++ fields) full).
  { apply mk_ctx_subst_spec. unfold tel.
    rewrite constructor_context_instance, context_assumptions_subst_instance.
    unfold app_context. rewrite context_assumptions_app, List.length_app. lia. }
  pose proof (compile_context_subst Σ _ _ _ hs (constructor_lets _ globals hd)) as ec.
  pose proof (iota_field_substitution np ha hs) as hf.
  unfold tel in ec. rewrite constructor_context_instance, erase_telescope_instance,
    rev_subst_instance, argument_grades_instance, grades_instance, grades_app in ec.
  rewrite subst_instance_length in hf.
  pose proof (branch_grades ha) as grades.
  assert (size : #|br.(bcontext)| = #|cd.(cstr_args)|).
  { apply (f_equal (@List.length _)) in grades. unfold context_grades in grades.
    now rewrite !List.length_map in grades. }
  rewrite <- size in hf.
  assert (len : #|context_grades br.(bcontext)| = #|List.firstn #|br.(bcontext)| full|).
  { rewrite <- (context_subst_length hf), inst_case_branch_context_length.
    unfold context_grades. now rewrite List.length_map. }
  unfold subst0, expand_lets. rewrite <- (context_subst_subst_expand_lets _ _ _ _ 0 hf).
  pose proof (erase_parallel Σ _ _ len _ [] γ use) as ep. cbn [List.length] in ep. rewrite ep.
  unfold sub, args, Δ. rewrite ec, <- grades.
  pose proof (erase_prefix Σ (context_grades br.(bcontext)) (context_grades md.(ind_params)) full) as e.
  unfold context_grades in *. rewrite !List.length_map in e. now rewrite e.
Qed.

Lemma erase_iota {Γ ci k u args p brs br T} :
  nth_error brs k = Some br ->
  Sort.is_sprop p.(psort) = false ->
  graded_typing Σ Γ MMany (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  ∑ pars fields,
    (runtime_case_parameters Σ ci.(ci_ind) = Some pars) ×
    (runtime_constructor Σ ci.(ci_ind) k = Some fields) ×
    (code_iota (compile_globals Σ) ci k (erased_args Σ pars p.(pparams))
      (erased_args Σ fields args)
      (map (fun b => mk_branch (slots #|b.(bcontext)|) (erase_runtime Σ b.(bbody))) brs)
     = Some (erase_runtime Σ (iota_red ci.(ci_npar) p args br))).
Proof.
  intros hbr ns [ht use].
  destruct (selected_branch wfΣ hbr ht) as [md [id [cd [hd [np [hp [ha len]]]]]]].
  pose proof (declared_case_parameters wfΣ (proj1 hd)) as params.
  cbn [fst] in params.
  pose proof (declared_runtime_constructor wfΣ hd) as ctor.
  cbn [usage at_grade runtime_usage runtime_usage_in] in use.
  rewrite ns, params in use. destruct (ind_relevance id); [|discriminate].
  unfold constructor_grades in ctor. destruct (constructor_mode id); [discriminate|].
  apply Bool.andb_true_iff in use as [_ branches]. rewrite List.forallb_forall in branches.
  specialize (branches br (List.nth_error_In _ _ hbr)).
  eexists _, _. split; [exact params|]. split; [exact ctor|].
  unfold code_iota. rewrite (compiled_constructor wfΣ hd), List.nth_error_map, hbr.
  cbn [option_map bcontext bbody]. rewrite slots_length. f_equal.
  assert (nf : #|List.skipn (ci_npar ci) args| = context_assumptions cd.(cstr_args)).
  { rewrite List.length_skipn. rewrite (eq_context_upto_names_context_assumptions _ _ ha),
      cstr_branch_context_assumptions in len. lia. }
  pose proof (erase_branch_substitution hd (eq_trans hp (eq_sym np)) nf ha branches) as e.
  cbn zeta in e. unfold app_context in e |- *.
  rewrite !List.rev_app_distr, !grades_append in e |- *.
  assert (sz : #|argument_grades MMany (List.rev md.(ind_params))| = ci.(ci_npar)).
  { now rewrite grade_count, context_assumptions_rev. }
  rewrite erased_args_app in e by lia.
  pose proof (erase_skip_params Σ (argument_grades MMany (List.rev md.(ind_params)))
    (argument_grades MMany (List.rev cd.(cstr_args))) args ltac:(lia)) as skip.
  rewrite sz in skip. rewrite skip. exact e.
Qed.

Lemma erase_projection {γ p u pars s args v a} :
  runtime_usage Σ (tProj p u pars s (tConstruct p.(proj_ind) 0 v args)) γ = true ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some a ->
  ∑ δ, (runtime_constructor Σ p.(proj_ind) 0 = Some δ) ×
    (nth_error (erased_args Σ δ args) (p.(proj_npars) + p.(proj_arg)) =
       Some (erase_runtime Σ a)).
Proof.
  cbn [runtime_usage runtime_usage_in runtime_projection]. unfold runtime_projection.
  destruct (runtime_constructor Σ (proj_ind p) 0) as [δ|]; [|discriminate].
  intros use nth. apply Bool.andb_true_iff in use as [sel ok]. exists δ. split; [reflexivity|].
  assert (len : #|δ| = #|args|).
  { clear sel nth. induction δ in args, ok |- *; destruct args; try discriminate; [reflexivity|].
    apply Bool.andb_true_iff in ok as [_ tail]. cbn. f_equal. now apply IHδ. }
  now rewrite (erased_args_nth Σ _ _ _ len sel), nth.
Qed.
End Cases.
