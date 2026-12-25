(* Distributed under the terms of the MIT license. *)
(** Graded pattern matching on the original annotated case nodes. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
  PCUICLiftSubst PCUICUnivSubst PCUICUnivSubstitutionConv PCUICEquality PCUICGlobalEnv PCUICContextSubst
  PCUICCtxInst PCUICCaseInstantiation PCUICSigmaCalculus PCUICBranchInstantiation PCUICRenameTyp PCUICWeakeningEnvTyp
  PCUICCumulativitySpec PCUICUsage PCUICGlobalUsage PCUICUsageTyping PCUICEvars
  PCUICGlobalTyping PCUICAnnotatedCumulTyping PCUICDeepNormal PCUICNormalSound PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require PCUICNormalCertificate.
Import ComputationalSoundness.

Lemma grades_alpha {Γ Δ} :
  eq_context_upto_names Γ Δ -> context_grades Γ = context_grades Δ.
Proof.
  intro h. induction h as [|x y xs ys eqn tail ih]; [reflexivity|].
  change (declaration_grade x :: context_grades xs = declaration_grade y :: context_grades ys).
  rewrite ih. destruct eqn as [na na' s A hn|na na' s b A hn];
    unfold declaration_grade, runtime_grade; cbn; now rewrite (eq_binder_mult hn).
Qed.

Lemma branch_grades {ci md cd br} :
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cd) ->
  context_grades br.(bcontext) = context_grades cd.(cstr_args).
Proof.
  intro ha. rewrite (grades_alpha ha).
  unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx.
  rewrite grades_subst_context. generalize (0 + #|ind_params md|) as k.
  induction (cstr_args cd) as [|d Γ ih]; intro k; [reflexivity|].
  rewrite lift_context_snoc0. unfold context_grades in *. cbn. now rewrite ih.
Qed.

Lemma replace_spine_prefix δ δ' l l' :
  check_spine δ l' = true ->
  check_spine (δ ++ δ') l = true ->
  check_spine (δ ++ δ') (l' ++ List.skipn #|l'| l) = true.
Proof.
  induction δ as [|r δ ih] in l, l' |- *; destruct l' as [|b l']; try discriminate.
  - trivial.
  - destruct l as [|a l]; [discriminate|].
    cbn [List.app check_spine List.length List.skipn].
    rewrite !Bool.andb_true_iff. intros [head tail] [_ rest].
    split; [exact head|exact (ih l l' tail rest)].
Qed.

Lemma spine_usage_prefix Σ γ σ δ δ' sub sub' :
  #|δ| = #|sub| ->
  spine_usage Σ γ σ (δ ++ δ') (sub ++ sub') = true ->
  spine_usage Σ γ σ δ sub = true.
Proof.
  induction δ as [|r δ ih] in sub |- *; destruct sub; try discriminate; try reflexivity.
  cbn [List.app List.length spine_usage]. rewrite !Bool.andb_true_iff.
  intros len [head tail]. split; [exact head|]. apply ih; [now injection len|exact tail].
Qed.

(** The runtime check inspects only the parameters, scrutinee and bodies.
    The typing premises check annotations and relate every branch context
    to the declaration, including its grades. *)
Section Rules.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma declared_case_parameters {ind md idecl} :
  declared_inductive Σ ind md idecl ->
  runtime_case_parameters Σ ind =
    match idecl.(ind_relevance), constructor_mode idecl with
    | Relevant, MMany => Some (argument_grades MMany (List.rev md.(ind_params)))
    | _, _ => None
    end.
Proof.
  intro hd. destruct (declared_inductive_to_gen (wfΣ := wfΣ) hd) as [hm hi].
  unfold declared_minductive_gen in hm. cbn in hm, hi.
  unfold runtime_case_parameters. now rewrite hm, hi.
Qed.

Lemma graded_case Γ σ ci p c brs indices ps md idecl :
  let predctx := case_predicate_context ci.(ci_ind) md idecl p in
  let ptm := case_motive predctx p in
  let mode := result_mode σ p.(psort) in
  declared_inductive Σ ci.(ci_ind) md idecl ->
  Σ ⨾ Γ ,,, predctx ⊢ p.(preturn) : tSort ps ->
  graded_typing Σ Γ mode c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md idecl ptm brs ->
  Σ ⨾ Γ ⊢ case_type predctx p indices c : tSort ps ->
  (mode = MMany -> idecl.(ind_relevance) = Relevant /\ constructor_mode idecl = MMany /\
    arguments_ok Σ (context_grades Γ) MMany (List.rev md.(ind_params)) p.(pparams) = true) ->
  (forall br, In br brs ->
    usage Σ (context_grades br.(bcontext) ++ context_grades Γ) mode br.(bbody) = true) ->
  graded_typing Σ Γ σ (tCase ci p c brs) (case_type predctx p indices c).
Proof.
  intros predctx ptm mode hd hp [hc uc] hs hb ht params branches. split.
  - exact (type_Case Σ Γ ci p c brs indices ps md idecl hd hp hc
      (case_side_conditions_c_of hs) (case_branch_typing_c_of hb) ht).
  - destruct σ; [reflexivity|]. cbn [usage at_grade runtime_usage runtime_usage_in].
    unfold mode, result_mode in *. destruct (Sort.is_sprop (psort p)); [reflexivity|].
    destruct (params eq_refl) as [hr [hm ok]].
    rewrite (declared_case_parameters hd), hr, hm, !Bool.andb_true_iff, List.forallb_forall.
    exact (conj (conj ok uc) branches).
Qed.

(** Inversion for an arbitrary branch, including branches of a stuck
    match. PCUIC types the body in the instantiated context, whereas the
    usage check reads the cache before instantiation. *)
Lemma graded_case_branch {Γ σ ci p c brs T k br} :
  nth_error brs k = Some br ->
  graded_typing Σ Γ σ (tCase ci p c brs) T ->
  ∑ md idecl cd,
    let mode := result_mode σ p.(psort) in
    let ptm := case_motive (case_predicate_context ci.(ci_ind) md idecl p) p in
    let ty := case_branch_type ci.(ci_ind) md idecl p br ptm k cd in
    declared_constructor Σ (ci.(ci_ind), k) md idecl cd ×
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ×
    graded_typing Σ Γ mode c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
    graded_typing Σ (Γ ,,, ty.1) mode br.(bbody) ty.2.
Proof.
  intros hbr [ht use].
  destruct (annotated_case_parts ht) as [ps [md [idecl [hd [_ [hc [_ [_ hb]]]]]]]].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hb hbr) as [cd [hcd [ha [_ [hbody _]]]]].
  exists md, idecl, cd. split; [exact (conj hd hcd)|]. split; [exact ha|].
  assert (hu : usage Σ (context_grades Γ) (result_mode σ p.(psort)) c = true /\
    usage Σ (context_grades br.(bcontext) ++ context_grades Γ)
      (result_mode σ p.(psort)) br.(bbody) = true).
  { unfold result_mode. destruct (Sort.is_sprop p.(psort)) eqn:s; [split; reflexivity|].
    destruct σ; [split; reflexivity|].
    cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rewrite s in use. destruct (runtime_case_parameters Σ ci.(ci_ind)); [|discriminate].
    rewrite !Bool.andb_true_iff, List.forallb_forall in use.
    destruct use as [[_ uc] ub]. split; [exact uc|exact (ub br (List.nth_error_In _ _ hbr))]. }
  split; [exact (hc, proj1 hu)|]. split; [exact hbody|].
  rewrite grades_app, case_branch_type_fst, (case_branch_context_eq ha).
  unfold inst_case_branch_context, inst_case_context.
  rewrite grades_subst_context, grades_instance. exact (proj2 hu).
Qed.

(** Split a full constructor substitution at the parameter boundary.
    No typing or comparison hypotheses are needed for this computation. *)
Lemma iota_field_substitution {ind md cd p br fields sub} :
  #|p.(pparams)| = context_assumptions md.(ind_params) ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
  context_subst (cstr_telescope ind md cd p.(puinst)) (p.(pparams) ++ fields) sub ->
  context_subst (inst_case_branch_context p br) fields
    (List.firstn #|cd.(cstr_args)@[p.(puinst)]| sub).
Proof.
  intros hnp ha full. destruct (context_subst_app full) as [hf hp].
  rewrite context_assumptions_subst_instance, (firstn_app_left _ _ _ (eq_sym hnp)) in hp.
  rewrite context_assumptions_subst_instance, (skipn_all_app_eq _ _ _ (eq_sym hnp)) in hf.
  rewrite (context_subst_subst_extended_subst _ _ _ hp) in hf.
  rewrite subst_context_map_subst_expand_lets in hf by
    now rewrite List.length_rev, context_assumptions_subst_instance.
  rewrite <- subst_instance_expand_lets_ctx in hf.
  eapply context_subst_alpha; [|exact hf].
  apply inst_case_context_alpha. now symmetry.
Qed.

Lemma iota_field_usage {ind k md idecl cd p br fields γ} :
  check_globals Σ = true ->
  declared_constructor Σ (ind, k) md idecl cd ->
  #|p.(pparams)| = context_assumptions md.(ind_params) ->
  #|fields| = context_assumptions cd.(cstr_args) ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
  arguments_ok Σ γ MMany (List.rev (md.(ind_params) ,,, cd.(cstr_args)))
    (p.(pparams) ++ fields) = true ->
  runtime_usage Σ br.(bbody) (context_grades br.(bcontext) ++ γ) = true ->
  runtime_usage Σ (subst0 (List.rev fields)
    (expand_lets (inst_case_branch_context p br) br.(bbody))) γ = true.
Proof.
  intros ok hd hnp len ha args body.
  set (Δ := cstr_telescope ind md cd p.(puinst)).
  set (sub := mk_ctx_subst Δ (p.(pparams) ++ fields)).
  assert (full : context_subst Δ (p.(pparams) ++ fields) sub).
  { apply mk_ctx_subst_spec. unfold Δ. rewrite constructor_context_instance,
      context_assumptions_subst_instance. unfold app_context.
    rewrite context_assumptions_app, List.length_app. lia. }
  assert (uargs : arguments_ok Σ γ MMany (List.rev Δ) (p.(pparams) ++ fields) = true).
  { unfold arguments_ok, Δ. rewrite constructor_context_instance, rev_subst_instance,
      argument_grades_instance. exact args. }
  pose proof (expand_usage Σ _ _ _ _ _ full (constructor_lets p.(puinst) ok hd) uargs) as us.
  pose proof (iota_field_substitution hnp ha full) as hf.
  unfold Δ in us. rewrite constructor_context_instance, grades_instance, grades_app in us.
  set (n := #|cd.(cstr_args)@[p.(puinst)]|) in *.
  rewrite <- (List.firstn_skipn n sub) in us.
  assert (sb : spine_usage Σ γ MMany (context_grades br.(bcontext)) (List.firstn n sub) = true).
  { rewrite (branch_grades ha). eapply spine_usage_prefix; [|exact us].
    pose proof (context_subst_length hf) as size.
    rewrite inst_case_branch_context_length in size.
    rewrite <- (branch_grades ha). unfold context_grades. now rewrite List.length_map. }
  unfold subst0, expand_lets. rewrite <- (context_subst_subst_expand_lets _ _ _ _ 0 hf).
  exact (usage_parallel Σ _ _ _ _ sb [] br.(bbody) body).
Qed.

(** Typing pins down the cached grades and the arity. In particular, a
    branch cannot relabel an erased field as a runtime variable. *)
Lemma selected_branch {Γ ci k u args p brs br T} :
  nth_error brs k = Some br ->
  Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) k u args) brs : T ->
  ∑ md idecl cd, declared_constructor Σ (ci.(ci_ind), k) md idecl cd ×
    (context_assumptions md.(ind_params) = ci.(ci_npar)) ×
    (#|p.(pparams)| = ci.(ci_npar)) ×
    (eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)) ×
    (#|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat).
Proof.
  intros hbr ht.
  destruct (annotated_case_parts ht) as [ps [md [idecl [hd [_ [hc [hs [_ hb]]]]]]]].
  destruct hs as [np pred _ _ _ _ _ _ _ _ _ _].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hb hbr) as [cd [hcd [ha _]]].
  assert (hdc : declared_constructor Σ (ci.(ci_ind), k) md idecl cd) by exact (conj hd hcd).
  pose proof (onNpars (on_declared_inductive (wfΣ := wfΣ) hd).1) as en.
  exists md, idecl, cd. split; [exact hdc|]. split; [now rewrite en|].
  split; [rewrite <- np; exact (proj1 pred)|]. split; [exact ha|].
  pose proof (constructor_telescope_typing wfΣ hdc hc) as inst.
  pose proof (context_subst_assumptions_length (ctx_inst_context_subst inst)) as len.
  unfold cstr_telescope, app_context in len.
  rewrite context_assumptions_app, !context_assumptions_subst_instance in len.
  rewrite (eq_context_upto_names_context_assumptions _ _ ha), cstr_branch_context_assumptions.
  lia.
Qed.

Lemma selected_usage {Γ ci k u args p brs br T} :
  check_globals Σ = true ->
  nth_error brs k = Some br ->
  Sort.is_sprop p.(psort) = false ->
  graded_typing Σ Γ MMany (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  ∑ md idecl, declared_inductive Σ ci.(ci_ind) md idecl ×
    (idecl.(ind_relevance) = Relevant) ×
    (#|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat) ×
    (runtime_usage Σ (iota_red ci.(ci_npar) p args br) (context_grades Γ) = true).
Proof.
  intros ok hbr sort [ht use].
  destruct (selected_branch hbr ht) as [md [idecl [cd [hd [np [hp [ha len]]]]]]].
  cbn [usage at_grade runtime_usage runtime_usage_in] in use.
  assert (hdi : declared_inductive Σ ci.(ci_ind) md idecl) by exact (proj1 hd).
  rewrite sort, (declared_case_parameters hdi), (declared_runtime_constructor wfΣ hd) in use.
  destruct (ind_relevance idecl) eqn:rel; [|discriminate].
  destruct (constructor_mode idecl) eqn:mode; [discriminate|].
  exists md, idecl. split; [exact (proj1 hd)|]. split; [exact rel|]. split; [exact len|].
  rewrite !Bool.andb_true_iff, List.forallb_forall in use.
  destruct use as [[pars ctor] branches].
  specialize (branches br (List.nth_error_In _ _ hbr)).
  unfold iota_red. eapply (iota_field_usage ok hd); [lia| |exact ha| |exact branches].
  - rewrite List.length_skipn. rewrite (eq_context_upto_names_context_assumptions _ _ ha),
      cstr_branch_context_assumptions in len. lia.
  - unfold constructor_grades, app_context in ctor.
    rewrite mode, List.rev_app_distr, grades_append in ctor.
    unfold arguments_ok, app_context. rewrite List.rev_app_distr, grades_append, List.map_app.
    pose proof (replace_spine_prefix _ _ _ _ pars ctor) as aligned.
    rewrite List.length_map, hp, <- map_skipn in aligned. exact aligned.
Qed.

(** Irrelevant scrutinees have no runtime elimination rule in this
    fragment. The upstream irrelevant step still applies in static mode. *)
Lemma graded_irrelevant_iota {Γ σ ci p c brs T}
    (d : irrelevant_case_data Σ Γ ci p c brs) :
  constructor_fields_are_proofs d.(ic_cdecl) = true ->
  Σ ⨾ ic_context d ⊢ ic_left d ≡ ic_right d : tSort p.(psort) ->
  graded_typing Σ Γ σ (tCase ci p c brs) T ->
  graded_typing Σ Γ (result_mode σ p.(psort)) (ic_reduct d) T.
Proof.
  intros fields guard [ht use]. split.
  - exact (conv_typing wfΣ _ _ _ _ (irrelevant_iota_step_comparison_sound wfΣ d fields guard ht)).2.
  - unfold result_mode. destruct (Sort.is_sprop p.(psort)) eqn:sort; [reflexivity|].
    destruct σ; [reflexivity|].
    cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rewrite sort, (declared_case_parameters (ic_declared d)), (ic_relevance d) in use.
    discriminate.
Qed.

Context (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Theorem graded_runtime_iota {Γ ci k u args p brs br T} :
  check_globals Σ = true ->
  nth_error brs k = Some br ->
  Sort.is_sprop p.(psort) = false ->
  graded_typing Σ Γ MMany (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  graded_typing Σ Γ MMany (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros ok hbr sort hc.
  destruct (selected_usage ok hbr sort hc) as [md [idecl [hd [rel [len use]]]]].
  split; [|exact use].
  exact (conv_typing wfΣ _ _ _ _
    (iota_step_comparison_injective wfΣ hNorm hInj hd rel hbr len hc.1)).2.
Qed.

Theorem graded_iota {Γ σ ci k u args p brs br T md idecl} :
  check_globals Σ = true ->
  declared_inductive Σ ci.(ci_ind) md idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs k = Some br ->
  graded_typing Σ Γ σ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  graded_typing Σ Γ (result_mode σ p.(psort)) (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros ok hd rel hbr hc.
  destruct (selected_branch hbr hc.1) as [md' [idecl' [cd [_ [_ [_ [_ len]]]]]]].
  split.
  - exact (conv_typing wfΣ _ _ _ _
      (iota_step_comparison_injective wfΣ hNorm hInj hd rel hbr len hc.1)).2.
  - unfold result_mode. destruct (Sort.is_sprop p.(psort)) eqn:sort; [reflexivity|].
    destruct σ; [reflexivity|]. exact (graded_runtime_iota ok hbr sort hc).2.
Qed.
End Rules.
