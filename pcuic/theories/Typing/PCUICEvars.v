(* Distributed under the terms of the MIT license. *)
(** Contextual metavariables for elaboration. An occurrence [tEvar i args]
    instantiates a declaration in its own telescope. The kernel sees only
    the instantiated solution. It needs no rule for an arbitrary hole. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst
  PCUICClosed PCUICClosedTyp PCUICWeakeningTyp PCUICSubslet PCUICSubstitution
  PCUICUsage PCUICUsageTyping.

(** Both lists are in de Bruijn order, including let entries. The ordinary
    [subslet] check below enforces the types and values of those entries. *)
Section Spines.
Variable Σ : global_env.

Fixpoint spine_usage (γ : list mult) σ (δ : list mult) (args : list term) :=
  match δ, args with
  | [], [] => true
  | ρ :: δ, a :: args =>
      usage Σ γ (mult_mul σ ρ) a && spine_usage γ σ δ args
  | _, _ => false
  end.

Lemma usage_parallel γ σ δ args :
  spine_usage γ σ δ args = true ->
  forall pre t, usage Σ (pre ++ δ ++ γ) σ t = true ->
    usage Σ (pre ++ γ) σ (subst args #|pre| t) = true.
Proof.
  induction δ as [|ρ δ IH] in args |- *; destruct args as [|a args];
    cbn [spine_usage]; try discriminate.
  - intros _ pre t ht. now rewrite subst_empty.
  - intros h pre t ht. apply Bool.andb_true_iff in h. destruct h as [ha hs].
    rewrite (subst_app_simpl [a] args), Nat.add_1_r.
    apply (usage_subst Σ σ _ pre γ ρ a ha).
    specialize (IH args hs (pre ++ [ρ]) t).
    rewrite !List.length_app, <- !List.app_assoc in IH. cbn in IH.
    rewrite Nat.add_1_r in IH. exact (IH ht).
Qed.

Lemma usage_parallel_closed γ σ δ args t :
  spine_usage γ σ δ args = true ->
  closedn #|δ| t = true ->
  usage Σ δ σ t = true ->
  usage Σ γ σ (subst0 args t) = true.
Proof.
  intros hs cl hu. apply (usage_parallel _ _ _ _ hs [] t).
  pose proof (usage_lift Σ σ t δ [] γ) as h.
  rewrite !List.app_nil_r, (lift_closed _ _ _ cl) in h. exact (h hu).
Qed.

End Spines.

Section Parallel.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma graded_parallel Γ Δ σ args t T :
  wf_local Σ Γ ->
  subslet Σ Γ args Δ ->
  spine_usage Σ (context_grades Γ) σ (context_grades Δ) args = true ->
  graded_typing Σ Δ σ t T ->
  graded_typing Σ Γ σ (subst0 args t) (subst0 args T).
Proof.
  intros hw hs hu [ht ut]. split.
  - eapply (substitution (wfΣ := wfΣ) (Γ' := Δ) (Δ := [])); [exact hs|].
    exact (weaken_ctx (wfΣ := wfΣ) Γ hw ht).
  - apply (usage_parallel_closed Σ _ _ _ _ _ hu); [|exact ut].
    unfold context_grades. rewrite List.length_map.
    exact (subject_closed (wfΣ := wfΣ) ht).
Qed.
End Parallel.

Record evar_decl := mkEvarDecl {
  ev_context : context;
  ev_mode : mult;
  ev_type : term
}.

(** Keys are stable under extension. Declarations and solutions are separate
    so that solving a hole does not invalidate existing occurrence proofs. *)
Definition evar_signature := list evar_decl.
Definition evar_solutions := nat -> option term.
Definition unsolved : evar_solutions := fun _ => None.
Definition declare_evar (E : evar_signature) d := (E ++ [d], #|E|).

Lemma declared_fresh E d :
  nth_error (fst (declare_evar E d)) (snd (declare_evar E d)) = Some d.
Proof. cbn. rewrite List.nth_error_app2, Nat.sub_diag; [reflexivity|apply Nat.le_refl]. Qed.

Definition allowed_mode (σ ρ : mult) :=
  match σ, ρ with MMany, MZero => false | _, _ => true end.

Definition evar_usage (Σ : global_env) d γ σ args :=
  allowed_mode σ d.(ev_mode) &&
  spine_usage Σ γ σ (context_grades d.(ev_context)) args.

Definition runtime_evar (E : evar_signature) i :=
  match nth_error E i with
  | Some d =>
      match d.(ev_mode) with
      | MMany => Some (context_grades d.(ev_context))
      | MZero => None
      end
  | None => None
  end.

Definition open_usage (Σ : global_env) E γ σ t :=
  at_grade σ (runtime_usage_in Σ (runtime_evar E) t γ).

Lemma open_usage_lift (Σ : global_env) E σ t pre γ δ :
  open_usage Σ E (pre ++ γ) σ t = true ->
  open_usage Σ E (pre ++ δ ++ γ) σ (lift #|δ| #|pre| t) = true.
Proof. destruct σ; [reflexivity|apply runtime_usage_in_lift]. Qed.

Lemma open_usage_subst (Σ : global_env) E σ t pre γ ρ u :
  open_usage Σ E γ (mult_mul σ ρ) u = true ->
  open_usage Σ E (pre ++ ρ :: γ) σ t = true ->
  open_usage Σ E (pre ++ γ) σ (subst [u] #|pre| t) = true.
Proof. destruct σ; [reflexivity|apply runtime_usage_in_subst]. Qed.

(** [closedn] alone accepts a free name or an unresolved hole. Inspect all
    annotations, including the local declarations inside a case. *)
Fixpoint ground (t : term) : bool :=
  match t with
  | tVar _ | tEvar _ _ => false
  | tRel _ | tSort _ | tConst _ _ | tNat _ _ => true
  | tUp _ _ A | tStr _ _ A => ground A
  | tUpA A _ f | tProd _ _ _ A f => ground A && ground f
  | tLambda _ _ _ A B b => ground A && ground B && ground b
  | tApp _ _ _ A B f a | tLetIn _ _ A B f a =>
      ground A && ground B && ground f && ground a
  | tInd _ _ args | tConstruct _ _ _ args => forallb ground args
  | tCase _ p c brs =>
      test_predicate (fun _ => true) ground p && ground c &&
      forallb (test_branch ground ground) brs
  | tProj _ _ pars _ c => forallb ground pars && ground c
  | tFix defs _ | tCoFix defs _ => forallb (test_def ground ground) defs
  | tPrim p => test_prim ground p
  end.

Definition candidate_ok (Σ : global_env) d t :=
  ground t && closedn #|d.(ev_context)| t &&
  usage Σ (context_grades d.(ev_context)) d.(ev_mode) t.

Definition fill_evar (E : evar_signature) (θ : evar_solutions) i args :=
  match nth_error E i, θ i with
  | Some d, Some t =>
      if Nat.eqb #|args| #|d.(ev_context)| then Some (subst0 args t) else None
  | _, _ => None
  end.

(** Each occurrence supplies its own local substitution. Under a binder we
    recurse on those arguments, never on a solution in the caller's scope.
    Assigned solutions must already be ground, so one pass suffices. *)
Fixpoint instantiate_evars (E : evar_signature) (θ : evar_solutions) (t : term) : term :=
  let go := instantiate_evars E θ in
  match t with
  | tEvar i args =>
      let args' := map go args in
      match fill_evar E θ i args' with
      | Some v => if forallb ground args' then v else tEvar i args'
      | None => tEvar i args'
      end
  | tRel _ | tVar _ | tSort _ | tConst _ _ | tNat _ _ => t
  | tUp s s' A => tUp s s' (go A)
  | tUpA T s f => tUpA (go T) s (go f)
  | tProd na sa sb A B => tProd na sa sb (go A) (go B)
  | tLambda na sa sb A B b => tLambda na sa sb (go A) (go B) (go b)
  | tApp na sa sb A B f a => tApp na sa sb (go A) (go B) (go f) (go a)
  | tLetIn na s b B t T => tLetIn na s (go b) (go B) (go t) (go T)
  | tInd i u args => tInd i u (map go args)
  | tConstruct i k u args => tConstruct i k u (map go args)
  | tCase ci p c brs =>
      tCase ci (map_predicate id id go go (map_context go) p) (go c)
        (map_branches go (map_context go) brs)
  | tProj p u pars s c => tProj p u (map go pars) s (go c)
  | tFix defs i => tFix (map (map_def go go) defs) i
  | tCoFix defs i => tCoFix (map (map_def go go) defs) i
  | tPrim p => tPrim (map_prim go p)
  | tStr n p e => tStr n p (go e)
  end.

(** Syntactic finalization. Ordinary typing and usage checking of the
    resulting program are still required at the kernel boundary. *)
Definition resolve_evars E θ t :=
  let u := instantiate_evars E θ t in
  if ground u then Some u else None.

Lemma resolve_ground E θ t u :
  resolve_evars E θ t = Some u -> ground u = true.
Proof.
  unfold resolve_evars. destruct (ground (instantiate_evars E θ t)) eqn:h;
    [intro e; injection e as <-; assumption|discriminate].
Qed.

(** A candidate can refer to holes already solved. Expand them before the
    occurs and scope checks. Never overwrite an existing assignment. *)
Definition prepare_evar (Σ : global_env) (E : evar_signature) (θ : evar_solutions) i raw :=
  match nth_error E i, θ i with
  | Some d, None =>
      let v := instantiate_evars E θ raw in
      if open_usage Σ E (context_grades d.(ev_context)) d.(ev_mode) raw &&
         candidate_ok Σ d v then Some v else None
  | _, _ => None
  end.

Definition put_solution (θ : evar_solutions) i v : evar_solutions :=
  fun j => if Nat.eqb j i then Some v else θ j.

Lemma put_here θ i v : put_solution θ i v i = Some v.
Proof. unfold put_solution. now rewrite Nat.eqb_refl. Qed.

Lemma put_other θ i v j : j <> i -> put_solution θ i v j = θ j.
Proof. intro h. apply Nat.eqb_neq in h. unfold put_solution. now rewrite h. Qed.

Section Elaboration.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

(** Ordinary type checking is a proof obligation, separate from the
    executable scope and usage filters. Only checked solutions can be
    committed through [solve_evar]. *)
Definition valid_solutions (E : evar_signature) (θ : evar_solutions) :=
  forall i v, θ i = Some v ->
    ∑ d, (nth_error E i = Some d) × (ground v = true) ×
      graded_typing Σ d.(ev_context) d.(ev_mode) v d.(ev_type).

Lemma empty_solutions E : valid_solutions E unsolved.
Proof. intros i v h. discriminate h. Qed.

Lemma extend_solutions E θ d :
  valid_solutions E θ -> valid_solutions (fst (declare_evar E d)) θ.
Proof.
  intros ok i v hv. destruct (ok i v hv) as [d' [hd' h]].
  exists d'. split; [|exact h]. cbn. rewrite List.nth_error_app1; [assumption|].
  apply List.nth_error_Some. rewrite hd'. discriminate.
Qed.

Definition solve_evar (E : evar_signature) θ i raw d v
    (ok : valid_solutions E θ)
    (hd : nth_error E i = Some d) (hv : prepare_evar Σ E θ i raw = Some v)
    (ht : Σ ⨾ d.(ev_context) ⊢ v : d.(ev_type)) :
    ∑ θ', valid_solutions E θ' × (θ' i = Some v) ×
      (forall j, j <> i -> θ' j = θ j).
Proof.
  exists (put_solution θ i v). split.
  - intros j w hw. unfold put_solution in hw. destruct (Nat.eqb j i) eqn:e.
    + apply Nat.eqb_eq in e. subst j. injection hw as <-.
      unfold prepare_evar in hv. rewrite hd in hv. destruct (θ i); [discriminate|].
      destruct (open_usage Σ E (context_grades d.(ev_context)) d.(ev_mode) raw);
        [|discriminate]. cbn [andb] in hv.
      destruct (candidate_ok Σ d (instantiate_evars E θ raw)) eqn:check; [|discriminate].
      injection hv as <-. unfold candidate_ok in check.
      apply Bool.andb_true_iff in check as [hg hu].
      apply Bool.andb_true_iff in hg as [hg _].
      exists d. exact (hd, (hg, (ht, hu))).
    + exact (ok j w hw).
  - split; [apply put_here|apply put_other].
Defined.

(** This is a local obligation on an occurrence before solving. The type
    of the hole is instantiated with the same arguments as its solution.
    An erased goal may only be used in a static position. *)
Inductive pending_evar (E : evar_signature) (Γ : context) σ : term -> term -> Type :=
| pending_intro i d args :
    nth_error E i = Some d ->
    isType Σ d.(ev_context) d.(ev_type) ->
    wf_local Σ Γ ->
    subslet Σ Γ args d.(ev_context) ->
    evar_usage Σ d (context_grades Γ) σ args = true ->
    pending_evar E Γ σ (tEvar i args) (subst0 args d.(ev_type)).

Lemma pending_extend E Γ σ t T d :
  pending_evar E Γ σ t T -> pending_evar (fst (declare_evar E d)) Γ σ t T.
Proof.
  intros h. destruct h as [i d' args hi ht hw hs hu].
  eapply pending_intro; [|exact ht|exact hw|exact hs|exact hu].
  cbn. rewrite List.nth_error_app1; [assumption|].
  apply List.nth_error_Some. rewrite hi. discriminate.
Qed.
End Elaboration.

Definition fill_head E θ t :=
  match t with tEvar i args => fill_evar E θ i args | _ => None end.

Section Instantiation.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  {E : evar_signature} {θ : evar_solutions} (ok : valid_solutions Σ E θ).

(** No postulated typing for a hole or a substitution result. The supplied
    solution has the declared mode, and [graded_parallel] checks its use. *)
Theorem fill_head_sound {Γ σ t T v} :
  pending_evar Σ E Γ σ t T ->
  fill_head E θ t = Some v ->
  graded_typing Σ Γ σ v T.
Proof.
  intros pending. destruct pending as [i d args hi hT hw hs hu].
  cbn [fill_head]. unfold fill_evar. rewrite hi, (subslet_length hs), Nat.eqb_refl.
  destruct (θ i) as [u|] eqn:e; [|discriminate]. intro h. injection h as <-.
  destruct (ok i u e) as [d' [hi' [_ [ht ut]]]].
  rewrite hi in hi'. injection hi' as <-.
  unfold evar_usage in hu. apply Bool.andb_true_iff in hu as [mode spine].
  apply (graded_parallel wfΣ _ _ _ _ _ _ hw hs spine). split; [exact ht|].
  destruct σ; [reflexivity|]. destruct (ev_mode d); [discriminate|assumption].
Qed.

(** Every assigned, well-formed occurrence can be filled. Its solution
    is typed at the occurrence's instantiated result type. *)
Corollary assigned_evar {Γ σ i args T u} :
  pending_evar Σ E Γ σ (tEvar i args) T ->
  θ i = Some u ->
  graded_typing Σ Γ σ (subst0 args u) T.
Proof.
  intros pending assigned. apply (fill_head_sound pending).
  remember (tEvar i args) as t eqn:e in pending |- *.
  destruct pending as [j d xs hd _ _ hs _]. injection e as -> ->.
  cbn [fill_head]. unfold fill_evar.
  now rewrite hd, assigned, (subslet_length hs), Nat.eqb_refl.
Qed.

(** Nested arguments are resolved before the local [subslet] obligation.
    A successful resolution at the head then yields a genuine kernel term. *)
Theorem resolve_evar_sound {Γ σ i args T v} :
  pending_evar Σ E Γ σ (tEvar i (map (instantiate_evars E θ) args)) T ->
  resolve_evars E θ (tEvar i args) = Some v ->
  graded_typing Σ Γ σ v T.
Proof.
  intros pending result. apply (fill_head_sound pending). revert result.
  unfold resolve_evars. cbn [instantiate_evars fill_head].
  destruct (fill_evar E θ i (map (instantiate_evars E θ) args)) as [u|];
    [|discriminate].
  destruct (forallb ground (map (instantiate_evars E θ) args)); [|discriminate].
  destruct (ground u); [trivial|discriminate].
Qed.

Lemma fill_head_closed {i args v} :
  fill_evar E θ i args = Some v ->
  ∑ u, (θ i = Some u) × (closedn #|args| u = true) × (v = subst0 args u).
Proof.
  unfold fill_evar. destruct (nth_error E i) as [d|] eqn:hd; [|discriminate].
  destruct (θ i) as [u|] eqn:e; [|discriminate].
  destruct (Nat.eqb #|args| #|ev_context d|) eqn:len; [|discriminate].
  intro h. injection h as <-. exists u. split; [reflexivity|]. split; [|reflexivity].
  destruct (ok i u e) as [d' [hd' [_ [ht _]]]].
  rewrite hd in hd'. injection hd' as <-. apply Nat.eqb_eq in len.
  rewrite len. exact (subject_closed (wfΣ := wfΣ) ht).
Qed.

(** Capture avoidance for the original [lift] and [subst] on [tEvar]. *)
Lemma fill_head_lift {i args v} n k :
  fill_head E θ (tEvar i args) = Some v ->
  fill_head E θ (lift n k (tEvar i args)) = Some (lift n k v).
Proof.
  intro h. destruct (fill_head_closed h) as [u [hu [cl ->]]].
  cbn [lift fill_head]. unfold fill_evar. cbn [fill_head] in h.
  unfold fill_evar in h. rewrite List.length_map, hu, distr_lift_subst.
  rewrite (lift_closed n _ _ (closed_upwards _ cl (Nat.le_add_r _ k))).
  rewrite hu in h. destruct (nth_error E i) as [d|]; [|discriminate].
  destruct (Nat.eqb #|args| #|ev_context d|); [reflexivity|discriminate].
Qed.

Lemma fill_head_subst {i args v} s k :
  fill_head E θ (tEvar i args) = Some v ->
  fill_head E θ (subst s k (tEvar i args)) = Some (subst s k v).
Proof.
  intro h. destruct (fill_head_closed h) as [u [hu [cl ->]]].
  cbn [subst fill_head]. unfold fill_evar. cbn [fill_head] in h.
  unfold fill_evar in h. rewrite List.length_map, hu, distr_subst.
  rewrite (subst_closedn s _ _ (closed_upwards _ cl (Nat.le_add_r _ k))).
  rewrite hu in h. destruct (nth_error E i) as [d|]; [|discriminate].
  destruct (Nat.eqb #|args| #|ev_context d|); [reflexivity|discriminate].
Qed.
End Instantiation.

(** Check open uses before substitution. Otherwise a static-only assignment
    that happens to be closed could be used in a runtime position. *)
Definition resolve_graded (Σ : global_env) E θ γ σ t :=
  if open_usage Σ E γ σ t then resolve_evars E θ t else None.

Section OpenUsage.
Context {positivity_criterion : PositivityCriterion}
  {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  {E : evar_signature} {θ : evar_solutions} (ok : valid_solutions Σ E θ).

Lemma runtime_fill γ i args v :
  fill_evar E θ i args = Some v ->
  (forall d, nth_error E i = Some d ->
    d.(ev_mode) = MMany /\
    spine_usage Σ γ MMany (context_grades d.(ev_context)) args = true) ->
  runtime_usage Σ v γ = true.
Proof.
  unfold fill_evar. destruct (nth_error E i) as [d|] eqn:hd; [|discriminate].
  destruct (θ i) as [u|] eqn:e; [|discriminate].
  destruct (Nat.eqb #|args| #|ev_context d|); [|discriminate].
  intros h hu. injection h as <-.
  destruct (ok i u e) as [d' [hd' [_ [ht ut]]]].
  rewrite hd in hd'. injection hd' as <-.
  destruct (hu d eq_refl) as [hm hs]. rewrite hm in ut.
  apply (usage_parallel_closed Σ _ _ _ _ _ hs); [|exact ut].
  unfold context_grades. rewrite List.length_map.
  exact (subject_closed (wfΣ := wfΣ) ht).
Qed.

(** Resolution preserves the check throughout the term, including occurrences
    under binders and inside another occurrence's substitution. *)
Lemma retained_slot_instantiate i T :
  retained_slot i T = true -> retained_slot i (instantiate_evars E θ T) = true.
Proof.
  induction i in T |- *; destruct T; try discriminate;
    cbn [instantiate_evars retained_slot]; auto.
Qed.

Lemma grades_map_context f ctx :
  context_grades (map_context f ctx) = context_grades ctx.
Proof.
  induction ctx as [|d ctx ih]; [reflexivity|]. cbn. f_equal. exact ih.
Qed.

Lemma instantiate_runtime : forall t γ,
  ground (instantiate_evars E θ t) = true ->
  runtime_usage_in Σ (runtime_evar E) t γ = true ->
  runtime_usage Σ (instantiate_evars E θ t) γ = true.
Proof.
  fix IH 1. destruct t; intros γ; cbn [instantiate_evars runtime_usage
    runtime_usage_in no_evars ground]; try discriminate; try reflexivity.
  - auto.
  - destruct (fill_evar E θ n (map (instantiate_evars E θ) l)) as [v|] eqn:fv;
      [|discriminate].
    destruct (forallb ground (map (instantiate_evars E θ) l)) eqn:gl;
      [|discriminate].
    intros _ hu. eapply runtime_fill; [exact fv|].
    intros d hd. unfold runtime_evar in hu. rewrite hd in hu.
    destruct (ev_mode d); [discriminate|]. split; [reflexivity|].
    clear fv hd. revert hu. generalize (context_grades (ev_context d)).
    induction l as [|a l ih]; intros [|ρ δ]; cbn [map check_spine spine_usage];
      try discriminate; try reflexivity.
    cbn in gl. apply Bool.andb_true_iff in gl as [ga gl].
    intro hs. apply Bool.andb_true_iff in hs as [ha hs].
    apply Bool.andb_true_iff. split.
    + destruct ρ; [reflexivity|exact (IH a γ ga ha)].
    + now apply (ih gl δ).
  - apply IH.
  - intros hg. apply Bool.andb_true_iff in hg as [_ hb].
    destruct (Sort.is_sprop sB); [reflexivity|]. now apply IH.
  - intros hg. repeat rewrite Bool.andb_true_iff in hg.
    destruct hg as [[[gb _] gt] _].
    rewrite !Bool.andb_true_iff. intros [hb ht]. split.
    + destruct (runtime_grade na sB); [reflexivity|]. now apply IH.
    + now apply IH.
  - intros hg. repeat rewrite Bool.andb_true_iff in hg.
    destruct hg as [[_ gf] ga]. destruct (Sort.is_sprop sB); [reflexivity|].
    rewrite !Bool.andb_true_iff. intros [hf ha]. split.
    + now apply IH.
    + destruct (runtime_grade na sA); [reflexivity|]. now apply IH.
  - trivial.
  - destruct (runtime_constructor Σ ind n) as [grades|]; [|discriminate].
    revert grades. induction args as [|a args ih]; intros [|ρ δ];
      cbn [map check_spine]; try discriminate; try reflexivity.
    cbn [forallb]. rewrite !Bool.andb_true_iff. intros [ga gl] [ha hl]. split.
    + destruct ρ; [reflexivity|exact (IH a γ ga ha)].
    + now apply ih.
  - destruct p as [params idx s inst ctx ret].
    unfold test_predicate. cbn [map_predicate psort pparams test_predicate id].
    destruct (Sort.is_sprop s); [reflexivity|].
    destruct (runtime_case_parameters Σ (ci_ind indn)) as [grades|]; [|discriminate].
    rewrite !Bool.andb_true_iff. intros [[[[[[_ gp] _] _] _] gc'] gb] [[hp hc] hb].
    split.
    + split; [|now apply IH]. revert grades hp.
      induction params as [|a params ih]; intros [|r grades]; cbn [map check_spine];
        try discriminate; try reflexivity.
      cbn [forallb map] in gp. apply Bool.andb_true_iff in gp as [ga gl].
      rewrite !Bool.andb_true_iff. intros [ha hl]. split.
      * destruct r; [reflexivity|now apply IH].
      * now apply ih.
    + induction brs as [|[ctx' body] brs ih]; [reflexivity|].
      cbn [forallb map map_branches map_branch test_branch bbody bcontext] in gb, hb |- *.
      apply Bool.andb_true_iff in gb as [gbod gt]. apply Bool.andb_true_iff in gbod as [_ g].
      apply Bool.andb_true_iff in hb as [use tail]. apply Bool.andb_true_iff.
      rewrite grades_map_context. split; [now apply IH|now apply ih].
  - intros hg. apply Bool.andb_true_iff in hg as [_ gc'].
    rewrite !Bool.andb_true_iff. intros [hp hc]. split; [exact hp|].
    now apply IH.
  - rewrite rec_grades_map, !Bool.andb_true_iff.
    intros hg [[guards sel] bodies]. split.
    + split; [|exact sel]. apply rec_guards_map; [apply retained_slot_instantiate|exact guards].
    + clear guards sel.
      set (Δ := List.rev (rec_grades mfix) ++ γ) in *. clearbody Δ.
      induction mfix as [|d m ih]; [reflexivity|].
      cbn [map forallb] in hg, bodies |- *.
      apply Bool.andb_true_iff in hg as [gd gm].
      apply Bool.andb_true_iff in gd as [_ gb].
      apply Bool.andb_true_iff in bodies as [hd hm].
      apply Bool.andb_true_iff. split; [|now apply ih].
      unfold rec_grade in *. cbn [map_def dname dsort dbody] in *.
      destruct (runtime_grade (dname d) (dsort d)); [reflexivity|now apply IH].
  - rewrite rec_grades_map, !Bool.andb_true_iff.
    intros hg [sel bodies]. split; [exact sel|]. clear sel.
      set (Δ := List.rev (rec_grades mfix) ++ γ) in *. clearbody Δ.
      induction mfix as [|d m ih]; [reflexivity|].
      cbn [map forallb] in hg, bodies |- *.
      apply Bool.andb_true_iff in hg as [gd gm].
      apply Bool.andb_true_iff in gd as [_ gb].
      apply Bool.andb_true_iff in bodies as [hd hm].
      apply Bool.andb_true_iff. split; [|now apply ih].
      unfold rec_grade in *. cbn [map_def dname dsort dbody] in *.
      destruct (runtime_grade (dname d) (dsort d)); [reflexivity|now apply IH].
Qed.

Theorem resolve_graded_usage γ σ t u :
  resolve_graded Σ E θ γ σ t = Some u ->
  ground u = true /\ usage Σ γ σ u = true.
Proof.
  unfold resolve_graded, resolve_evars.
  destruct (open_usage Σ E γ σ t) eqn:hu; [|discriminate].
  destruct (ground (instantiate_evars E θ t)) eqn:hg; [|discriminate].
  intro h. injection h as <-. split; [exact hg|].
  destruct σ; [reflexivity|exact (instantiate_runtime t γ hg hu)].
Qed.
(** For a whole program the original kernel still checks the resolved
    term. The usage obligation follows from the open check and assignment
    invariant, without running a second usage check. *)
Corollary resolve_graded_typing Γ σ t u T :
  resolve_graded Σ E θ (context_grades Γ) σ t = Some u ->
  Σ ⨾ Γ ⊢ u : T -> graded_typing Σ Γ σ u T.
Proof.
  intros h ht. split; [exact ht|].
  exact (proj2 (resolve_graded_usage _ _ _ _ h)).
Qed.
End OpenUsage.
