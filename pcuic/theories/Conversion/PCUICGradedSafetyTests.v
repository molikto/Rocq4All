(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICWfUniverses PCUICUnivSubst PCUICDeepNormal PCUICNormalInjectivity PCUICUsage PCUICUsageTyping
  PCUICGlobalUsage PCUICGlobalTyping PCUICGlobalUsageTests PCUICGlobalTypingTests
  PCUICUsageIotaTests PCUICGradedReductionTests PCUICGradedProgress PCUICGradedSafety
  PCUICGradedEval.

Module CoreTests.
Local Definition src := GradedTraceTests.source.
Local Definition a := GradedTraceTests.a.
Local Definition A := GradedTraceTests.A.
Local Definition ann := mkBindAnn nAnon Relevant.
Local Definition s := GradedTraceTests.s.
Local Definition recfun := tFix (BlockTests.block MMany) 0.

Example dormant_body :
  let f := tLambda ann s s A A recfun in
  computational_head f = true /\ core_term f = false.
Proof. split; reflexivity. Qed.

Example excluded_proof_call :
  computational_head (tApp ann s sSProp A A GradedTraceTests.idA a) = false.
Proof. reflexivity. Qed.

Example excluded_fix : computational_head recfun = false.
Proof. reflexivity. Qed.

Example runtime_global_filter :
  let add ρ := GlobalUsageTests.add empty_global_env GlobalUsageTests.f
     (GlobalUsageTests.decl ρ ann (Some recfun)) in
  core_globals (add MZero) = true /\ core_globals (add MMany) = false.
Proof. split; reflexivity. Qed.

Example one_step Σ : run_head Σ 1 src = GradedTraceTests.apply_id a.
Proof. reflexivity. Qed.

Example zeta_beta Σ : run_head Σ 2 src = a.
Proof. reflexivity. Qed.

Example delta_beta :
  run_head (GlobalProgramTests.env MMany MMany) 2
    (tApp ann GlobalProgramTests.s GlobalProgramTests.s GlobalProgramTests.A
      GlobalProgramTests.A (tConst GlobalProgramTests.kn []) a) = a.
Proof. vm_compute. reflexivity. Qed.

Example predecessor :
  run_head (Predecessor.env MMany).1 1 (Predecessor.pred MMany) = Predecessor.z.
Proof. vm_compute. reflexivity. Qed.

(** Raw reduction tests. The parameter and the first field precede the
    selected field. The branch let in the second test expands a parameter. *)
Example field :
  run_head (GlobalUsageTests.boxes GlobalUsageTests.zero) 1
    (tProj (mkProjection GlobalUsageTests.ind 1 1) [] [tRel 0] GlobalUsageTests.s
       (GlobalUsageTests.mkbox a)) = a.
Proof. reflexivity. Qed.

Example branch_let :
  run_head (CaseParameters.env MMany) 1 (CaseParameters.node a) = a.
Proof. reflexivity. Qed.

Section Typed.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (Σ : global_env_ext) (env : graded_wf Σ) (core : core_globals Σ = true)
  (norm : Cert.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ).

Example source_safe : graded_typing Σ [] MMany a A × core_outcome (Σ := Σ) a A.
Proof.
  exact (core_safety (Σ := Σ) (t := src) env.1 core norm inj env.2 eq_refl
    (GradedTraceTests.source_typed Σ) (GradedTraceTests.trace Σ)).
Qed.

Example source_converges :
  ∑ u n, (head_value u = true) × whred Σ [] src u ×
    graded_typing Σ [] MMany u A × (forall more, run_head Σ (n + more) src = u).
Proof.
  exact (run_head_converges (Σ := Σ) (t := src) env.1 core norm inj env.2 eq_refl
    (GradedTraceTests.source_typed Σ) (GradedTraceTests.sorted Σ [] ltac:(constructor)) eq_refl).
Qed.

(** The inner application is statically typed but reads its erased
    binder. Only a zero-use outer parameter can accept it here. *)
Local Definition zero := mkBindAnnMult nAnon Relevant MZero.
Local Definition call na b x := tApp na s s A A (tLambda na s s A A b) x.
Local Definition bad := call zero (tRel 0) a.
Local Definition discard := call zero a bad.

Example zero_only :
  usage Σ [] MMany bad = false /\ usage Σ [] MMany (call ann a bad) = false /\
  usage Σ [] MMany discard = true.
Proof. repeat split; reflexivity. Qed.

Lemma zero_call_typed b x :
  Σ ⨾ [vass zero s A] ⊢ b : A -> Σ ⨾ [] ⊢ x : A -> Σ ⨾ [] ⊢ call zero b x : A.
Proof.
  intros hb hx.
  assert (hd : lift_typing typing Σ [] (j_vass_s zero A s)).
  { split; [exact tt|]. exists s. split.
    - apply GradedTraceTests.sorted. constructor.
    - constructor. split; reflexivity. }
  assert (hs : Σ ⨾ [vass zero s A] ⊢ A : tSort s).
  { apply GradedTraceTests.sorted. apply localenv_cons_abs; [constructor|exact hd]. }
  exact (type_App Σ [] _ zero A A s s x hd hs
    (type_Lambda Σ [] zero A b A s s hd hs hb) hx).
Qed.

Example discard_typed : graded_typing Σ [] MMany discard A.
Proof.
  split; [|reflexivity].
  assert (hw : wf_local Σ [vass zero s A]).
  { apply localenv_cons_abs; [constructor|]. split; [exact tt|].
    exists s. split; [apply GradedTraceTests.sorted; constructor|constructor; split; reflexivity]. }
  apply zero_call_typed; [apply type_Sort; [exact hw|apply wf_sort_type0]|].
  apply zero_call_typed; [exact (type_Rel Σ _ 0 _ hw eq_refl)|].
  apply type_Sort; [constructor|apply wf_sort_type0].
Qed.

Example discard_safe :
  graded_typing Σ [] MMany a A × (Σ ⨾ [] ⊢ discard ≡ a : A).
Proof.
  exact (run_head_sound (Σ := Σ) (t := discard) env.1 core norm inj env.2
    1 eq_refl discard_typed).2.
Qed.
End Typed.
End CoreTests.
