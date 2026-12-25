(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICTyping PCUICWfUniverses
  PCUICNatRegistrationTests PCUICDeepNormal PCUICNormalInjectivity
  PCUICUsage PCUICUsageTyping PCUICGlobalUsage PCUICGlobalTyping PCUICEvars
  PCUICUsageFix PCUICGradedReduction.
From MetaRocq.PCUIC Require PCUICNormalCertificate.

Module GradedTraceTests.
Local Definition many := mkBindAnn nAnon Relevant.
Local Definition a := tSort Sort.type0.
Local Definition A := tSort (Sort.super Sort.type0).
Local Definition s := Sort.super (Sort.super Sort.type0).
Local Definition idA := tLambda many s s A A (tRel 0).
Local Definition apply_id x := tApp many s s A A idA x.
Local Definition source := tLetIn many s a A (apply_id (tRel 0)) A.

Section Closed.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Lemma sorted Γ : wf_local Σ Γ -> Σ ⨾ Γ ⊢ A : tSort s.
Proof. intro hw. apply type_Sort; [exact hw|apply wf_sort_super, wf_sort_type0]. Qed.

Example source_typed : graded_typing Σ [] MMany source A.
Proof.
  assert (hw : wf_local Σ []) by constructor.
  assert (ha : Σ ⨾ [] ⊢ a : A) by (apply type_Sort; [constructor|apply wf_sort_type0]).
  set (Γ := [vdef many s a A]).
  assert (hb : lift_typing typing Σ [] (Judge (Some a) A (Some s) (Some Relevant))).
  { split; [exact ha|]. exists s. split; [exact (sorted _ hw)|constructor; split; reflexivity]. }
  assert (hg : wf_local Σ Γ) by (apply localenv_cons_def; [exact hw|exact hb]).
  assert (hd : lift_typing typing Σ Γ (j_vass_s many A s)).
  { split; [exact tt|]. exists s. split; [exact (sorted _ hg)|constructor; split; reflexivity]. }
  assert (he : wf_local Σ (Γ ,, vass many s A)) by
    (apply localenv_cons_abs; [exact hg|exact hd]).
  assert (hl : Σ ⨾ Γ ⊢ idA : tProd many s s A A).
  { apply type_Lambda; [exact hd|exact (sorted _ he)|exact (type_Rel Σ _ 0 _ he eq_refl)]. }
  split; [|reflexivity].
  refine (type_LetIn Σ [] many a A (apply_id (tRel 0)) A s s hb (sorted _ hg) _).
  exact (type_App Σ Γ idA many A A s s (tRel 0) hd (sorted _ he) hl (type_Rel Σ _ 0 _ hg eq_refl)).
Qed.

Definition trace : whred Σ [] source a.
Proof.
  eapply dn_red_step; [apply dn_zeta|].
  change (whred Σ [] (apply_id a) a).
  eapply dn_red_step; [apply dn_beta|apply dn_red_refl].
Defined.

Example trace_accepted : runtime_path trace = true.
Proof. reflexivity. Qed.

(** The input typing and the trace suffice. No typing or usage hypothesis
    about the intermediate application or its reduct is supplied. *)
Example trace_preserves
    {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (env : graded_wf Σ)
    (norm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
    (inj : DeepTypeCtorInjStatement Σ) :
  graded_typing Σ [] MMany a A × (Σ ⨾ [] ⊢ source ≡ a : A).
Proof.
  exact (graded_whred (Σ := Σ) env.1 norm inj env.2 trace trace_accepted eq_refl source_typed).
Qed.

Definition proof_step : whred1 Σ []
    (tApp many s sSProp A A (tLambda many s sSProp A A (tRel 0)) a) a.
Proof. apply dn_beta. Defined.

Example proof_step_excluded : runtime_path proof_step = false.
Proof. reflexivity. Qed.
End Closed.
End GradedTraceTests.

(** Executable block and rule checks. These fixtures exercise the usage
    layer independently of PCUIC's termination and productivity guards. *)
Module BlockTests.
Local Definition ann ρ := mkBindAnnMult nAnon Relevant ρ.
Local Definition s := Sort.type1.
Local Definition ty ρ := tProd (ann ρ) s s nr_Nat nr_Nat.
Local Definition lam ρ b := tLambda (ann ρ) s s nr_Nat nr_Nat b.
Local Definition entry r ρ b := mkdef sort term (ann r) (ty ρ) (lam ρ b) 0
  (Sort.sort_of_product s s).
Local Definition block ρ := [entry MMany ρ (tRel 0)].
Local Definition z := tConstruct (mkInd nr_nat 0) 0 [] [].
Local Definition run m i := usage nr_after_nat [] MMany (tFix m i).

Example retained_fix : run (block MMany) 0 = true.
Proof. reflexivity. Qed.
Example erased_guard_unused : run [entry MMany MZero z] 0 = false.
Proof. vm_compute. reflexivity. Qed.
Example invalid_member : run (block MMany) 1 = false.
Proof. reflexivity. Qed.
Example missing_product : retained_slot 1 (ty MMany) = false.
Proof. reflexivity. Qed.
Example second_argument :
  retained_slot 1 (tProd (ann MZero) s s nr_Nat (ty MMany)) = true.
Proof. reflexivity. Qed.
Example erased_second :
  retained_slot 1 (tProd (ann MMany) s s nr_Nat (ty MZero)) = false.
Proof. reflexivity. Qed.
Example unfolds :
  unfold_fix (block MMany) 0 = Some (0, lam MMany (tRel 0)).
Proof. reflexivity. Qed.

Local Definition call i := tApp (ann MMany) s s nr_Nat nr_Nat (tRel i) (tRel 0).
Local Definition pair i := [entry MMany MMany (call i); entry MZero MMany (tRel 0)].
Example recursive_self : run (pair 2) 0 = true.
Proof. reflexivity. Qed.
Example erased_sibling : run (pair 1) 0 = false.
Proof. reflexivity. Qed.
Example static_entry : run (pair 2) 1 = false.
Proof. reflexivity. Qed.
Example mutual_unfold :
  unfold_fix (pair 2) 0 =
    Some (0, lam MMany (tApp (ann MMany) s s nr_Nat nr_Nat (tFix (pair 2) 0) (tRel 0))).
Proof. reflexivity. Qed.
Example erased_outer :
  usage nr_after_nat [MZero] MMany (tCoFix [entry MMany MMany (tRel 2)] 0) = false.
Proof. reflexivity. Qed.
Example cofix_member :
  usage nr_after_nat [] MMany (tCoFix (pair 1) 0) = false.
Proof. reflexivity. Qed.

Local Definition hole := mkEvarDecl [vass (ann MMany) s nr_Nat] MMany nr_Nat.
Example solve_under_recursion :
  resolve_graded nr_after_nat [hole] (put_solution unsolved 0 (tRel 0)) [] MMany
    (tFix [entry MMany MMany (tEvar 0 [tRel 0])] 0) = Some (tFix (block MMany) 0).
Proof. reflexivity. Qed.

Section Step.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Local Definition node ρ := mk_app_annot (ann ρ) s s nr_Nat nr_Nat z.
Definition fix_step ρ : whred1 Σ []
    (mkApps (tFix (block MMany) 0) [node ρ])
    (mkApps (lam MMany (tRel 0)) [node ρ]).
Proof.
  eapply dn_fix with (narg := 0) (a := node ρ); reflexivity.
Defined.
Example retained_actual : runtime_path (fix_step MMany) = true.
Proof. reflexivity. Qed.
Example erased_actual : runtime_path (fix_step MZero) = false.
Proof. reflexivity. Qed.
End Step.
End BlockTests.
