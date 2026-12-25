(* Distributed under the terms of the MIT license. *)
(** Elaborating a PCUIC term with a telescope of contextual holes.
    Establish substitution on all syntax, including the types cached
    on applications, branches and recursive definitions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICTyping
  PCUICLiftSubst PCUICUsage PCUICUsageTyping PCUICSubslet PCUICEvars.

Section Substitution.
Variables (E : evar_signature) (θ : evar_solutions).
Local Abbreviation go := (instantiate_evars E θ).

Definition expands t u := go t = u /\ ground u = true.

Lemma expands_resolve t u : expands t u <-> resolve_evars E θ t = Some u.
Proof.
  unfold expands, resolve_evars. split.
  - intros [-> ok]. now rewrite ok.
  - destruct (ground (go t)) eqn:ok; [|discriminate]. intro e. injection e as <-. auto.
Qed.

Definition expands_under t u := forall k, expands (lift0 k t) (lift0 k u).

(** Keep lifting and parallel substitution in the same induction.
    The variable case is the only place they differ. *)
Inductive action :=
| shift (n : nat)
| replace (xs ys : list term) (related : Forall2 expands_under xs ys).

Definition source a :=
  match a with shift n => lift n | replace xs _ _ => subst xs end.
Definition target a :=
  match a with shift n => lift n | replace _ ys _ => subst ys end.

Definition transports t :=
  ground t = true -> forall a k, expands (source a k t) (target a k t).

Lemma unchanged t : transports t -> ground t = true -> go t = t.
Proof.
  intros move ok. pose proof (proj1 (move ok (shift 0) 0)) as eq.
  cbn [source target] in eq. now rewrite !lift0_id in eq.
Qed.

Lemma transport_context (Γ : context) :
  onctx transports Γ -> test_context ground Γ = true -> map_context go Γ = Γ.
Proof.
  intro hs. induction hs as [|[na [b|] A s] l [hb ha] _ ih]; [reflexivity| |];
    cbn [map_context map test_context];
    cbv beta iota zeta delta [map_decl test_decl option_default decl_type decl_body option_map];
    intro ok; rewrite !Bool.andb_true_iff in ok; destruct ok as [tail [x y]];
    cbn [option_default decl_type decl_body] in ha, hb.
  all: f_equal; [rewrite (unchanged _ ha y)|exact (ih tail)].
  - now rewrite (unchanged _ hb x).
  - reflexivity.
Qed.

Lemma transport_list ts a k :
  All transports ts -> forallb ground ts = true ->
  map go (map (source a k) ts) = map (target a k) ts /\
  forallb ground (map (target a k) ts) = true.
Proof.
  intro hs. induction hs as [|x xs h _ ih]; [intros; split; reflexivity|].
  cbn [map forallb]. intro ok. apply Bool.andb_true_iff in ok as [y z].
  destruct (h y a k) as [e g], (ih z) as [es gs]. now rewrite e, g, es, gs.
Qed.

Lemma transport_defs (m : mfixpoint) a k l :
  tFixProp transports transports m -> forallb (test_def ground ground) m = true ->
  map (map_def go go) (map (map_def (source a k) (source a l)) m) =
    map (map_def (target a k) (target a l)) m /\
  forallb (test_def ground ground) (map (map_def (target a k) (target a l)) m) = true.
Proof.
  intro hs. induction hs as [|d ds [ht hb] _ ih]; [intros; split; reflexivity|].
  cbn [map forallb]. unfold test_def, map_def. cbn [dtype dbody].
  intro ok. rewrite !Bool.andb_true_iff in ok. destruct ok as [[x y] z].
  destruct (ht x a k) as [e g], (hb y a l) as [f h], (ih z) as [es gs].
  split; [f_equal; [now rewrite e, f|exact es]|rewrite g, h; exact gs].
Qed.

Lemma transport_branches bs a k :
  tCaseBrsProp transports bs -> forallb (test_branch ground ground) bs = true ->
  map_branches go (map_context go) (map_branches_k (source a) id k bs) =
    map_branches_k (target a) id k bs /\
  forallb (test_branch ground ground) (map_branches_k (target a) id k bs) = true.
Proof.
  intro hs. induction hs as [|b bs [ctx body] _ ih]; [intros; split; reflexivity|].
  cbn [map_branches map forallb]. unfold test_branch, map_branch, map_branch_k.
  cbn [bcontext bbody id]. intro ok. rewrite !Bool.andb_true_iff in ok.
  destruct ok as [[x y] z]. destruct (body y a (#|b.(bcontext)| + k)) as [e g], (ih z) as [es gs].
  unfold id. split; [f_equal; [now rewrite (transport_context _ ctx x), e|exact es]|].
  rewrite x, g. exact gs.
Qed.

Lemma transport_variable i : transports (tRel i).
Proof.
  intros _ [n|xs ys rel] k; cbn [source target lift subst]; [split; reflexivity|].
  assert (len : #|xs| = #|ys|) by (induction rel; cbn; congruence).
  destruct (Nat.leb k i); [|split; reflexivity]. rewrite len. clear len.
  generalize (i - k) (i - #|ys|).
  induction rel as [|x y xs ys h _ ih]; intros [|j] m; cbn [nth_error];
    try solve [split; reflexivity | apply h | apply ih].
Qed.

Local Ltac move_field a k t :=
  match goal with
  | ih : transports t, ok : ground t = true |- _ =>
    let e := fresh "eq" in let g := fresh "g" in destruct (ih ok a k) as [e g]
  end.

Local Ltac finish_transport a :=
  unfold expands; destruct a; cbn [source target subst lift instantiate_evars ground] in *;
  repeat match goal with
  | h : go _ = _ |- _ => rewrite h
  | h : ground _ = true |- _ => rewrite h
  end; split; reflexivity.

Lemma transport_syntax t : transports t.
Proof.
  induction t using term_forall_list_ind; try exact (transport_variable _);
    intros ok op k; cbn [ground] in ok; try discriminate;
    try solve [destruct op; split; reflexivity];
    repeat rewrite Bool.andb_true_iff in ok; decompose [and] ok.
  - move_field op k t1. move_field op (S k) t2. finish_transport op.
  - move_field op k t1. move_field op (S k) t2. move_field op (S k) t3.
    finish_transport op.
  - move_field op k t1. move_field op k t2. move_field op (S k) t3.
    move_field op (S k) t4. finish_transport op.
  - move_field op k t1. move_field op (S k) t2. move_field op k t3.
    move_field op k t4. finish_transport op.
  - destruct (transport_list _ op k X ok) as [e g]. destruct op; split; cbn in *; congruence.
  - destruct (transport_list _ op k X ok) as [e g]. destruct op; split; cbn in *; congruence.
  - destruct ok as [[gp gc] gb]. unfold test_predicate in gp.
    rewrite !Bool.andb_true_iff in gp. destruct gp as [[[[_ hp] hi] hx] hr].
    destruct X as [par [idx [sc sr]]].
    destruct (transport_list _ op k par hp) as [ep gp].
    destruct (transport_list _ op k idx hi) as [ei gi].
    pose proof (transport_context _ sc hx) as ec.
    destruct (sr hr op (#|p.(pcontext)| + k)) as [er gr].
    destruct (IHt gc op k) as [et gt].
    destruct (transport_branches _ op k X0 gb) as [eb gb'].
    destruct op; unfold expands;
      cbn [source target subst lift instantiate_evars ground] in *;
      unfold map_predicate, map_predicate_k, test_predicate;
      cbn [pparams pindices preturn pcontext puinst psort];
      now rewrite ep, ei, ec, er, et, eb, gp, gi, hx, gr, gt, gb'.
  - destruct ok as [xs x]. destruct (transport_list _ op k X xs) as [ep gp].
    destruct (IHt x op k) as [et gt].
    destruct op; unfold expands; cbn [source target subst lift instantiate_evars ground] in *;
      now rewrite ep, et, gp, gt.
  - destruct (transport_defs _ op k (#|m| + k) X ok) as [em gm].
    destruct op; unfold expands; cbn [source target subst lift instantiate_evars ground] in *;
      now rewrite em, gm.
  - destruct (transport_defs _ op k (#|m| + k) X ok) as [em gm].
    destruct op; unfold expands; cbn [source target subst lift instantiate_evars ground] in *;
      now rewrite em, gm.
  - destruct p as [kind val]. destruct val; try solve [destruct op; split; reflexivity].
    cbn in ok, X. rewrite !Bool.andb_true_iff in ok. destruct ok as [[xs d] ty].
    destruct X as [atp [ad values]].
    destruct (transport_list _ op k values xs) as [ev gv].
    destruct (atp ty op k) as [et gt], (ad d op k) as [ed gd].
    destruct op; unfold expands; cbn in *; unfold map_array_model; cbn;
      now rewrite ev, et, ed, gv, gt, gd.
  - move_field op k t. finish_transport op.
  - move_field op k t1. move_field op k t2. finish_transport op.
  - move_field op k t. finish_transport op.
Qed.

Lemma ground_under t : ground t = true -> expands_under t t.
Proof. intros ok k. exact (transport_syntax t ok (shift k) 0). Qed.

Theorem resolve_subst xs ys t k :
  Forall2 expands_under xs ys -> ground t = true ->
  resolve_evars E θ (subst xs k t) = Some (subst ys k t).
Proof.
  intros related ok. apply expands_resolve.
  exact (transport_syntax t ok (replace xs ys related) k).
Qed.

Lemma expand_args xs ys :
  Forall2 expands_under xs ys ->
  forall n, map go (map (lift0 n) xs) = map (lift0 n) ys /\
    forallb ground (map (lift0 n) ys) = true.
Proof.
  intro rel. induction rel as [|x y xs ys h _ ih]; intro n; [split; reflexivity|].
  destruct (h n) as [e g], (ih n) as [es gs]. cbn [map forallb]. now rewrite e, g, es, gs.
Qed.

Lemma expanded_ground xs ys :
  Forall2 expands_under xs ys -> forallb ground ys = true.
Proof.
  intro rel. induction rel as [|x y xs ys h _ ih]; [reflexivity|].
  specialize (h 0). rewrite !lift0_p in h. cbn [forallb]. now rewrite (proj2 h), ih.
Qed.

Lemma ground_subst xs t :
  forallb ground xs = true -> ground t = true -> ground (subst0 xs t) = true.
Proof.
  intros gs gt. assert (ready : Forall2 expands_under xs xs).
  { induction xs as [|x xs ih]; [constructor|].
    apply Bool.andb_true_iff in gs as [g rest]. constructor; [now apply ground_under|now apply ih]. }
  exact (resolve_ground _ _ _ _ (resolve_subst _ _ _ 0 ready gt)).
Qed.
End Substitution.

Section Assigned.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  {E : evar_signature} {θ : evar_solutions} (ok : valid_solutions Σ E θ).

(** Nested actual arguments may contain other contextual holes. The
    substitution in the occurrence's type uses their expanded forms. *)
Lemma expand_assigned {Γ σ i xs ys T u} :
  Forall2 (expands_under E θ) xs ys ->
  pending_evar Σ E Γ σ (tEvar i ys) T ->
  θ i = Some u ->
  expands_under E θ (tEvar i xs) (subst0 ys u) ×
    graded_typing Σ Γ σ (subst0 ys u) T.
Proof.
  intros args pending assigned. split.
  2: { exact (assigned_evar wfΣ ok pending assigned). }
  assert (filled : fill_head E θ (tEvar i ys) = Some (subst0 ys u)).
  { remember (tEvar i ys) as t eqn:e in pending |- *.
    destruct pending as [j d zs hd _ _ hs _]. injection e as -> ->.
    cbn [fill_head]. unfold fill_evar.
    now rewrite hd, assigned, (subslet_length hs), Nat.eqb_refl. }
  destruct (ok _ _ assigned) as [d [_ [gu _]]].
  pose proof (ground_subst E θ ys u (expanded_ground E θ _ _ args) gu) as clean.
  intro k. split.
  - destruct (expand_args E θ _ _ args k) as [eq ready].
    pose proof (fill_head_lift wfΣ ok k 0 filled) as lifted.
    cbn [lift fill_head] in lifted. cbn [lift instantiate_evars].
    now rewrite eq, lifted, ready.
  - exact (proj2 (ground_under E θ _ clean k)).
Qed.

(** Each entry of a dependent telescope is discharged locally. Local
    definitions must expand to their prescribed body. *)
Inductive slot Γ σ : term -> term -> term -> Type :=
| slot_term t T : ground t = true -> graded_typing Σ Γ σ t T -> slot Γ σ t t T
| slot_evar i xs ys T u :
    Forall2 (expands_under E θ) xs ys ->
    pending_evar Σ E Γ σ (tEvar i ys) T -> θ i = Some u ->
    slot Γ σ (tEvar i xs) (subst0 ys u) T.

Lemma slot_sound Γ σ x y T :
  slot Γ σ x y T -> expands_under E θ x y × graded_typing Σ Γ σ y T.
Proof.
  intros [t U gt ht|i xs ys U u args pending eq].
  - exact (ground_under E θ _ gt, ht).
  - exact (expand_assigned args pending eq).
Qed.

Inductive hole_spine Γ σ : context -> list term -> list term -> Type :=
| holes_nil : hole_spine Γ σ [] [] []
| holes_ass Δ xs ys na s A x y :
    hole_spine Γ σ Δ xs ys ->
    slot Γ (mult_mul σ (runtime_grade na s)) x y (subst0 ys A) ->
    hole_spine Γ σ (Δ ,, vass na s A) (x :: xs) (y :: ys)
| holes_def Δ xs ys na s A b x :
    hole_spine Γ σ Δ xs ys ->
    slot Γ (mult_mul σ (runtime_grade na s)) x (subst0 ys b) (subst0 ys A) ->
    hole_spine Γ σ (Δ ,, vdef na s b A) (x :: xs) (subst0 ys b :: ys).

Lemma hole_spine_sound Γ σ Δ xs ys :
  hole_spine Γ σ Δ xs ys ->
  Forall2 (expands_under E θ) xs ys × subslet Σ Γ ys Δ ×
    (spine_usage Σ (context_grades Γ) σ (context_grades Δ) ys = true).
Proof.
  intro h. induction h as [|Δ xs ys na s A x y _ ih hx|Δ xs ys na s A b x _ ih hx].
  { split; [constructor|]. split; [constructor|reflexivity]. }
  all: destruct ih as [args [typed used]];
    destruct (slot_sound _ _ _ _ _ hx) as [ex [ty use]];
    split; [now constructor|]; split; [now constructor|];
    apply Bool.andb_true_iff; now split.
Qed.

(** No typing premise on the expanded term. The executable check on
    the raw term prevents a nested argument from hiding a forbidden use. *)
Theorem resolve_telescope {Γ σ Δ xs ys t T} :
  wf_local Σ Γ -> hole_spine Γ σ Δ xs ys ->
  ground t = true -> graded_typing Σ Δ σ t T ->
  open_usage Σ E (context_grades Γ) σ (subst0 xs t) = true ->
  (resolve_graded Σ E θ (context_grades Γ) σ (subst0 xs t) = Some (subst0 ys t)) ×
  graded_typing Σ Γ σ (subst0 ys t) (subst0 ys T).
Proof.
  intros local holes clean typed use.
  destruct (hole_spine_sound _ _ _ _ _ holes) as [args [sub grades]]. split.
  - unfold resolve_graded. rewrite use. exact (resolve_subst E θ _ _ _ 0 args clean).
  - exact (graded_parallel wfΣ _ _ _ _ _ _ local sub grades typed).
Qed.
End Assigned.
