(* Distributed under the terms of the MIT license. *)
(** Graded introduction and elimination rules for global declarations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICClosed PCUICLiftSubst PCUICUnivSubst PCUICContextSubst
  PCUICUsage PCUICGlobalUsage PCUICUsageTyping PCUICEvars.

Lemma check_lets_instance Σ Δ u :
  check_lets Σ Δ@[u] = check_lets Σ Δ.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih]; [reflexivity| |].
  - change (check_lets Σ (Δ : context)@[u] &&
        (closedn #|(Δ : context)@[u]| b@[u] &&
          usage Σ (context_grades (Δ : context)@[u]) (runtime_grade na s@[u]) b@[u]) =
      check_lets Σ Δ &&
        (closedn #|Δ| b && usage Σ (context_grades Δ) (runtime_grade na s) b)).
    now rewrite ih, subst_instance_length, closedn_subst_instance,
      grades_instance, grade_instance, usage_instance.
  - change (check_lets Σ (Δ : context)@[u] && true = check_lets Σ Δ && true). now rewrite ih.
Qed.

Lemma constructor_context_instance ind md cd u :
  cstr_telescope ind md cd u = (md.(ind_params) ,,, cd.(cstr_args))@[u].
Proof.
  unfold cstr_telescope, app_context, subst_instance, subst_instance_context,
    map_context_su. now rewrite List.map_app.
Qed.

Lemma constructor_grades_instance ind md idecl cd u :
  argument_grades (constructor_mode idecl) (List.rev (cstr_telescope ind md cd u)) =
  constructor_grades md idecl cd.
Proof.
  rewrite constructor_context_instance, rev_subst_instance, argument_grades_instance.
  reflexivity.
Qed.

Lemma grades_subst_telescope σ s k tel :
  argument_grades σ (subst_telescope s k tel) = argument_grades σ tel.
Proof.
  unfold subst_telescope, mapi. generalize 0.
  induction tel as [|[na [b|] A sa] tel IH]; intro n; cbn; auto.
  now rewrite IH.
Qed.

Lemma grades_append σ tel tel' :
  argument_grades σ (tel ++ tel') = argument_grades σ tel ++ argument_grades σ tel'.
Proof. induction tel as [|[na [b|] A sa] tel IH]; cbn; congruence. Qed.

Lemma check_spine_snoc δ l ρ b :
  check_spine (δ ++ [ρ]) (l ++ [b]) = check_spine δ l && at_grade ρ b.
Proof.
  induction δ as [|r δ ih] in l |- *; destruct l as [|x l]; cbn.
  - now rewrite Bool.andb_true_r.
  - destruct l; now rewrite Bool.andb_false_r.
  - destruct δ; now rewrite Bool.andb_false_r.
  - now rewrite ih, Bool.andb_assoc.
Qed.

Definition arguments_ok Σ γ σ tel args :=
  check_spine (argument_grades σ tel)
    (map (fun a => runtime_usage Σ a γ) args).

(** A constructor takes only the explicit arguments. Its branch receives
    a full substitution, including the values computed for let fields. *)
Lemma expand_usage Σ γ σ Δ args sub :
  context_subst Δ args sub ->
  check_lets Σ Δ = true ->
  arguments_ok Σ γ σ (List.rev Δ) args = true ->
  spine_usage Σ γ σ (context_grades Δ) sub = true.
Proof.
  intro h. induction h as [|Δ args sub na s A a hs ih|Δ args sub na s b A hs ih];
    intros lets use; [reflexivity| |].
  - apply Bool.andb_true_iff in lets as [lets _].
    unfold arguments_ok in use. cbn [List.rev] in use.
    rewrite grades_append, List.map_app in use.
    cbn [argument_grades decl_body vass map] in use. rewrite check_spine_snoc in use.
    apply Bool.andb_true_iff in use as [tail head].
    apply Bool.andb_true_iff. split; [exact head|exact (ih lets tail)].
  - apply Bool.andb_true_iff in lets as [lets val].
    apply Bool.andb_true_iff in val as [cl ub].
    unfold arguments_ok in use. cbn [List.rev] in use.
    rewrite grades_append in use. cbn [argument_grades decl_body vdef] in use.
    rewrite List.app_nil_r in use.
    specialize (ih lets use).
    apply Bool.andb_true_iff. split; [|exact ih].
    change (usage Σ γ (mult_mul σ (runtime_grade na s)) (subst0 sub b) = true).
    destruct σ; [reflexivity|]. cbn [mult_mul].
    change (usage Σ (context_grades Δ) (runtime_grade na s) b = true) in ub.
    destruct (runtime_grade na s); [reflexivity|].
    apply (usage_parallel_closed Σ _ _ _ _ _ ih); [|exact ub].
    unfold context_grades. now rewrite List.length_map.
Qed.

Section GradedRules.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Definition graded_ctx_inst Γ σ args tel :=
  (ctx_inst (typing Σ) Γ args tel *
   (arguments_ok Σ (context_grades Γ) σ tel args = true))%type.

Lemma graded_ctx_nil Γ σ : graded_ctx_inst Γ σ [] [].
Proof. split; [constructor|reflexivity]. Qed.

Lemma graded_ctx_ass Γ σ na s a A args tel :
  graded_typing Σ Γ (mult_mul σ (runtime_grade na s)) a A ->
  graded_ctx_inst Γ σ args (subst_telescope [a] 0 tel) ->
  graded_ctx_inst Γ σ (a :: args) (vass na s A :: tel).
Proof.
  intros [ht hu] [hs us]. split; [now constructor|].
  unfold arguments_ok in us. rewrite grades_subst_telescope in us.
  apply Bool.andb_true_iff. exact (conj hu us).
Qed.

Lemma graded_ctx_def Γ σ na s b A args tel :
  graded_ctx_inst Γ σ args (subst_telescope [b] 0 tel) ->
  graded_ctx_inst Γ σ args (vdef na s b A :: tel).
Proof.
  intros [hs us]. split; [now constructor|].
  unfold arguments_ok in us. rewrite grades_subst_telescope in us. exact us.
Qed.

Lemma graded_ind Γ σ ind u args md idecl :
  wf_local Σ Γ -> declared_inductive Σ ind md idecl ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md idecl u)) ->
  graded_typing Σ Γ σ (tInd ind u args) (tSort idecl.(ind_sort)@[u]).
Proof.
  intros hw hd hu hi. split; [exact (type_Ind Σ Γ ind u args md idecl hw hd hu hi)|].
  destruct σ; reflexivity.
Qed.
End GradedRules.

From MetaRocq.PCUIC Require Import PCUICWeakeningTyp PCUICClosedTyp
  PCUICSubstitution PCUICCtxInst PCUICSubslet.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.

Section Globals.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** Global validity combines ordinary PCUIC well-formedness and the
    executable usage invariant. The latter is essential for unfolding. *)
Definition graded_wf (env : global_env) :=
  (wf env * (check_globals env = true))%type.

(** A closed runtime term in a checked global environment. *)
Definition graded_program (env : global_env) t T :=
  (graded_wf env * graded_typing (env, Monomorphic_ctx) [] MMany t T)%type.

Lemma declared_runtime_constant {kn cd} :
  declared_constant Σ kn cd -> runtime_constant Σ kn = runtime_definition cd.
Proof.
  intro hd. pose proof (declared_constant_to_gen (wfΣ := wfΣ) hd) as hl.
  unfold declared_constant_gen in hl. unfold runtime_constant. now rewrite hl.
Qed.

Lemma declared_runtime_constructor {ind k md idecl cd} :
  declared_constructor Σ (ind, k) md idecl cd ->
  runtime_constructor Σ ind k = Some (constructor_grades md idecl cd).
Proof.
  intro hd. destruct (declared_constructor_to_gen (wfΣ := wfΣ) hd) as [[hm hi] hc].
  unfold declared_minductive_gen in hm. cbn in hm, hi, hc.
  unfold runtime_constructor. now rewrite hm, hi, hc.
Qed.

Lemma graded_constant Γ σ kn u cd :
  wf_local Σ Γ -> declared_constant Σ kn cd ->
  consistent_instance_ext Σ cd.(cst_universes) u ->
  at_grade σ (runtime_definition cd) = true ->
  graded_typing Σ Γ σ (tConst kn u) cd.(cst_type)@[u].
Proof.
  intros hw hd hu use. split; [exact (type_Const Σ Γ kn u cd hw hd hu)|].
  change (at_grade σ (runtime_constant Σ kn) = true).
  now rewrite (declared_runtime_constant hd).
Qed.

Lemma static_constant_unavailable {Γ kn u cd T} :
  declared_constant Σ kn cd -> cd.(cst_mult) = MZero ->
  graded_typing Σ Γ MMany (tConst kn u) T -> False.
Proof.
  intros hd hz [_ use]. change (runtime_constant Σ kn = true) in use.
  rewrite (declared_runtime_constant hd) in use.
  unfold runtime_definition in use. rewrite hz in use. discriminate.
Qed.

Lemma graded_constructor Γ σ ind k u args md idecl cd :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md idecl cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  graded_ctx_inst Σ Γ (mult_mul σ (constructor_mode idecl)) args
    (List.rev (cstr_telescope ind md cd u)) ->
  graded_typing Σ Γ σ (tConstruct ind k u args) (cstr_node_type ind md cd u args).
Proof.
  intros hw hd hu [hi use]. split.
  - exact (type_Construct Σ Γ ind k u args md idecl cd hw hd hu hi).
  - destruct σ; [reflexivity|].
    cbn [usage at_grade runtime_usage runtime_usage_in].
    rewrite (declared_runtime_constructor hd).
    unfold arguments_ok in use. cbn [mult_mul] in use.
    now rewrite constructor_grades_instance in use.
Qed.

Lemma graded_projection Γ σ p u args s c md idecl cd pd :
  declared_projection Σ p md idecl cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  graded_typing Σ Γ σ c (tInd p.(proj_ind) u args) ->
  #|args| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ args (List.rev (subst_instance u md.(ind_params))) ->
  Σ ⨾ Γ ⊢ subst0 (c :: List.rev args) pd.(proj_type)@[u] : tSort s ->
  eq_sort Σ (subst_instance_sort u pd.(proj_sort)) s ->
  at_grade σ (runtime_projection Σ p) = true ->
  graded_typing Σ Γ σ (tProj p u args s c)
    (subst0 (c :: List.rev args) pd.(proj_type)@[u]).
Proof.
  intros hd hu [hc uc] len hi ht he up. split.
  - exact (type_Proj Σ Γ p c u md idecl cd pd args s hd hu hc len hi ht he).
  - destruct σ; [reflexivity|]. apply Bool.andb_true_iff. exact (conj up uc).
Qed.

(** Applying the telescope substitution to an open term preserves its
    grade. This uses PCUIC's actual substitution, with one slot per let. *)
Lemma graded_ctx_substitution {Γ Δ σ args t T}
    (ci : ctx_inst (typing Σ) Γ args (List.rev Δ)) :
  check_lets Σ Δ = true ->
  arguments_ok Σ (context_grades Γ) σ (List.rev Δ) args = true ->
  graded_typing Σ (Γ ,,, Δ) σ t T ->
  graded_typing Σ Γ σ (subst0 (ctx_inst_sub ci) t) (subst0 (ctx_inst_sub ci) T).
Proof.
  intros lets use [ht ut].
  pose proof (expand_usage Σ _ _ _ _ _ (ctx_inst_context_subst ci) lets use) as hs.
  split.
  - eapply (substitution (wfΣ := wfΣ) (Γ' := Δ) (Δ := [])); [|exact ht].
    exact (ctx_inst_subslet (wfΣ := wfΣ) (typing_wf_local ht) ci).
  - rewrite grades_app in ut.
    exact (usage_parallel Σ _ _ _ _ hs [] t ut).
Qed.

Lemma constructor_lets {ind k md idecl cd} u :
  check_globals Σ = true ->
  declared_constructor Σ (ind, k) md idecl cd ->
  check_lets Σ (cstr_telescope ind md cd u) = true.
Proof.
  intros ok [[hm hi] hc]. rewrite constructor_context_instance, check_lets_instance.
  eapply check_globals_constructor; [exact ok|exact hm|exact hi|exact hc].
Qed.

(** Recover the argument check from a runtime constructor at any assigned
    type, including one obtained through conversion. *)
Lemma constructor_arguments {Γ ind k md idecl cd u args T} :
  declared_constructor Σ (ind, k) md idecl cd ->
  graded_typing Σ Γ MMany (tConstruct ind k u args) T ->
  arguments_ok Σ (context_grades Γ) (constructor_mode idecl)
    (List.rev (cstr_telescope ind md cd u)) args = true.
Proof.
  intros hd [_ use]. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
  rewrite (declared_runtime_constructor hd) in use.
  unfold arguments_ok. now rewrite constructor_grades_instance.
Qed.

Lemma graded_constructor_inv {Γ ind k u args T} :
  graded_typing Σ Γ MMany (tConstruct ind k u args) T ->
  ∑ md idecl cd, wf_local Σ Γ
    × declared_constructor Σ (ind, k) md idecl cd
    × consistent_instance_ext Σ md.(ind_universes) u
    × graded_ctx_inst Σ Γ (constructor_mode idecl) args
        (List.rev (cstr_telescope ind md cd u)).
Proof.
  intro hc. destruct (PCUICAlphaAdmissible.inversion_tConstruct hc.1)
    as (md & idecl & cd & hw & hd & hu & ci).
  exists md, idecl, cd. exact (hw, (hd, (hu, (ci, constructor_arguments hd hc)))).
Qed.

Corollary graded_constructor_substitution {Γ ind k md idecl cd u args T b B}
    (ci : ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u))) :
  check_globals Σ = true ->
  declared_constructor Σ (ind, k) md idecl cd ->
  graded_typing Σ Γ MMany (tConstruct ind k u args) T ->
  graded_typing Σ (Γ ,,, cstr_telescope ind md cd u) (constructor_mode idecl) b B ->
  graded_typing Σ Γ (constructor_mode idecl)
    (subst0 (ctx_inst_sub ci) b) (subst0 (ctx_inst_sub ci) B).
Proof.
  intros ok hd hc hb.
  exact (graded_ctx_substitution ci (constructor_lets u ok hd)
    (constructor_arguments hd hc) hb).
Qed.
End Globals.
