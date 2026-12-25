(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSubslet
  PCUICUsage PCUICUsageTyping PCUICEvars PCUICEvarSubstitution.

Module EvarTests.
Local Definition zero := mkBindAnnMult nAnon Relevant MZero.
Local Definition many := mkBindAnn nAnon Relevant.
Local Definition P := tSort sProp.
Local Definition U := Sort.super sProp.
Local Definition A := vass zero U P.
Local Definition x := vass many sProp (tRel 0).
Local Definition Δ := [x; A].
Local Definition goal := mkEvarDecl Δ MMany (tRel 1).
Local Definition E := [goal].
Local Definition args := [tRel 0; tRel 1].
Local Definition hole := tEvar 0 args.
Local Definition solved := put_solution unsolved 0 (tRel 0).

(** The erased parameter A is allowed in the type of x, and in the
    corresponding static argument slot. Returning A as a value is forbidden. *)
Example open_identity : open_usage empty_global_env E (context_grades Δ) MMany hole = true.
Proof. reflexivity. Qed.

Example wrong_slot :
  open_usage empty_global_env E (context_grades Δ) MMany (tEvar 0 [tRel 1; tRel 0]) = false.
Proof. reflexivity. Qed.

Example solution_uses_prior_assignment :
  prepare_evar empty_global_env [goal; goal] solved 1 hole = Some (tRel 0).
Proof. reflexivity. Qed.

Example blocked_dependency :
  prepare_evar empty_global_env [goal; goal] unsolved 1 hole = None.
Proof. reflexivity. Qed.

Example hidden_in_erased_slot :
  resolve_graded empty_global_env E solved (context_grades Δ) MMany
    (tEvar 0 [tRel 0; tEvar 1 []]) = None.
Proof. reflexivity. Qed.

Example unresolved : resolve_graded empty_global_env E unsolved (context_grades Δ) MMany hole = None.
Proof. reflexivity. Qed.

Example wrong_arity : resolve_evars E solved (tEvar 0 [tRel 0]) = None.
Proof. reflexivity. Qed.

Example unknown_key : resolve_evars E solved (tEvar 1 args) = None.
Proof. reflexivity. Qed.

Example out_of_scope : prepare_evar empty_global_env E unsolved 0 (tRel 2) = None.
Proof. reflexivity. Qed.

Example erased_capture : prepare_evar empty_global_env E unsolved 0 (tRel 1) = None.
Proof. reflexivity. Qed.

Example assign_once : prepare_evar empty_global_env E solved 0 (tRel 0) = None.
Proof. reflexivity. Qed.

Example occurs_in_type :
  prepare_evar empty_global_env E unsolved 0 (tLambda many U U hole P (tRel 0)) = None.
Proof. reflexivity. Qed.

Example unbound_name : resolve_evars E solved (tVar "x") = None.
Proof. reflexivity. Qed.

Example nested_resolution :
  resolve_graded empty_global_env E solved (context_grades Δ) MMany (tEvar 0 [hole; tRel 1])
    = Some (tRel 0).
Proof. reflexivity. Qed.

Example underneath_binder :
  resolve_graded empty_global_env E solved (context_grades Δ) MMany
    (tLambda many U sProp P (tRel 2) (lift0 1 hole)) =
  Some (tLambda many U sProp P (tRel 2) (tRel 1)).
Proof. reflexivity. Qed.

Example solution_binds_without_capture :
  fill_evar E (put_solution unsolved 0 (tLambda many U U P P (tRel 1))) 0 args =
  Some (tLambda many U U P P (tRel 1)).
Proof. reflexivity. Qed.

Local Definition static := [mkEvarDecl [] MZero (tSort U)].
Local Definition static_solution := put_solution unsolved 0 P.

Example static_only :
  resolve_graded empty_global_env static static_solution [] MZero (tEvar 0 []) = Some P.
Proof. reflexivity. Qed.

Example no_static_promotion :
  resolve_graded empty_global_env static static_solution [] MMany (tEvar 0 []) = None.
Proof. reflexivity. Qed.

Example no_nested_promotion :
  resolve_graded empty_global_env static static_solution [] MMany
    (tLambda many U U P P (tEvar 0 [])) = None.
Proof. reflexivity. Qed.

(** A complete dependent occurrence. The proof of the result uses the
    assignment certificate and occurrence rule, without retyping the output. *)
Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (prop_ok : wf_sort Σ sProp).

Lemma wf_example : wf_local Σ Δ.
Proof.
  assert (hA : lift_typing typing Σ [] (j_vass_s zero P U)).
  { split; [exact tt|]. exists U. split.
    - apply type_Sort; [constructor|assumption].
    - constructor. split; reflexivity. }
  assert (wa : wf_local Σ [A]).
  { apply localenv_cons_abs; [constructor|exact hA]. }
  apply localenv_cons_abs; [exact wa|].
  split; [exact tt|]. exists sProp. split.
  - exact (type_Rel Σ _ 0 _ wa eq_refl).
  - constructor. split; reflexivity.
Qed.

Lemma example_pending : pending_evar Σ E Δ MMany hole (tRel 1).
Proof.
  refine (pending_intro Σ E Δ MMany 0 goal args eq_refl _ wf_example _ eq_refl).
  - apply (has_sort_isType sProp). exact (type_Rel Σ _ 1 _ wf_example eq_refl).
  - apply cons_let_ass; [apply cons_let_ass; [constructor|]|].
    + exact (type_Rel Σ _ 1 _ wf_example eq_refl).
    + exact (type_Rel Σ _ 0 _ wf_example eq_refl).
Qed.

Lemma example_solved : valid_solutions Σ E solved.
Proof.
  exact (projT2 (solve_evar Σ E unsolved 0 (tRel 0) goal (tRel 0)
    (empty_solutions Σ E) eq_refl eq_refl (type_Rel Σ _ 0 _ wf_example eq_refl))).1.
Qed.

Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (wfΣ : wf Σ).

Example example_filled : graded_typing Σ Δ MMany (tRel 0) (tRel 1).
Proof.
  exact (resolve_evar_sound wfΣ example_solved
    (i := 0) (args := args) example_pending eq_refl).
Qed.

Example typed_under_binder :
  graded_typing Σ [A] MMany
    (tLambda many sProp sProp (tRel 0) (tRel 1) (tRel 0))
    (tProd many sProp sProp (tRel 0) (tRel 1)).
Proof.
  apply (resolve_graded_typing wfΣ example_solved _ _
    (tLambda many sProp sProp (tRel 0) (tRel 1) hole) _ _); [reflexivity|].
  apply type_Lambda.
  - exact (All_local_env_tip wf_example).2.
  - exact (type_Rel Σ _ 1 _ wf_example eq_refl).
  - exact (type_Rel Σ _ 0 _ wf_example eq_refl).
Qed.

(** Return the original x under a fresh binder. The outer occurrence
    takes another occurrence as its newest argument. *)
Local Definition nested_x := tEvar 0 [hole; tRel 1].
Local Definition constant_x := tLambda many sProp sProp (tRel 1) (tRel 2) (tRel 1).
Local Definition constant_ty := tProd many sProp sProp (tRel 1) (tRel 2).

Lemma typed_source : graded_typing Σ Δ MMany constant_x constant_ty.
Proof.
  assert (hd : lift_typing typing Σ Δ (j_vass_s many (tRel 1) sProp)).
  { split; [exact tt|]. exists sProp. split.
    - exact (type_Rel Σ _ 1 _ wf_example eq_refl).
    - constructor. split; reflexivity. }
  pose proof (localenv_cons_abs wf_example hd) as ext.
  split; [|reflexivity]. apply type_Lambda; [exact hd| |].
  - exact (type_Rel Σ _ 2 _ ext eq_refl).
  - exact (type_Rel Σ _ 1 _ ext eq_refl).
Qed.

Lemma nested_spine :
  hole_spine (Σ := Σ) (E := E) (θ := solved) Δ MMany Δ [nested_x; tRel 1] args.
Proof.
  assert (base : Forall2 (expands_under E solved) args args).
  { constructor; [apply ground_under; reflexivity|].
    constructor; [apply ground_under; reflexivity|constructor]. }
  pose proof (expand_assigned wfΣ example_solved base example_pending
    (u := tRel 0) eq_refl).1 as inner.
  apply holes_ass.
  - apply holes_ass; [constructor|].
    apply slot_term; [reflexivity|].
    exact (graded_static Σ Δ _ _ (type_Rel Σ _ 1 _ wf_example eq_refl)).
  - refine (slot_evar _ _ 0 [hole; tRel 1] args _ (tRel 0) _ example_pending eq_refl).
    constructor; [exact inner|]. constructor; [apply ground_under; reflexivity|constructor].
Qed.

Example nested_under_binder :
  (resolve_graded Σ E solved (context_grades Δ) MMany
    (tLambda many sProp sProp (tRel 1) (tRel 2)
      (tEvar 0 [tEvar 0 [tRel 1; tRel 2]; tRel 2])) = Some constant_x) ×
  graded_typing Σ Δ MMany constant_x constant_ty.
Proof.
  exact (resolve_telescope wfΣ example_solved wf_example nested_spine
    (t := constant_x) eq_refl typed_source eq_refl).
Qed.
End Typed.
End EvarTests.
