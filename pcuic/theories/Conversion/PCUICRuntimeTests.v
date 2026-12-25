(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICTyping PCUICUnivSubst
  PCUICNatRegistrationTests PCUICAnnotatedTypingBoundary PCUICFixArgumentRelevance
  PCUICNormalInjectivity PCUICUsage PCUICGlobalUsage PCUICUsageTyping PCUICGlobalTyping
  PCUICGlobalUsageTests PCUICGlobalTypingTests PCUICUsageIotaTests PCUICGradedReductionTests
  PCUICGradedEval PCUICRuntimeErasure PCUICRuntimeGlobals PCUICRuntimeObservation
  PCUICRuntimeMachine PCUICRuntimeSoundness PCUICRecursiveSoundness.

Module MachineTests.
Local Definition zero := mkBindAnnMult nAnon Relevant MZero.
Local Definition s := Sort.type1.
Local Definition ind := mkInd nr_nat 0.
Local Definition z := Predecessor.z.
Local Definition succ a := tConstruct ind 1 [] [a].
Local Definition env := (Predecessor.env MMany).1.
Local Definition call f a := tApp anon s s nr_Nat nr_Nat f a.

(** The younger definition refers past a static slot to the oldest one.
    Lookup must shift the reference before the next step. *)
Local Definition locals x :=
  [vdef anon s (tRel 1) nr_Nat; vdef zero s x nr_Nat; vdef anon s z nr_Nat].

Example hidden_local x :
  compile_locals env (locals x) = [Some (tRel 1); None; Some z].
Proof. reflexivity. Qed.

Example skip_static_local x :
  local_step [] (compile_locals env (locals x)) (tRel 0) = Some (tRel 2) /\
  local_step [] (compile_locals env (locals x)) (tRel 1) = None /\
  run_local [] (compile_locals env (locals x)) 2 (tRel 0) = z.
Proof. repeat split; reflexivity. Qed.


Example hidden_payload x y :
  erase_runtime (Predecessor.env MZero).1 (succ x) =
  erase_runtime (Predecessor.env MZero).1 (succ y).
Proof. reflexivity. Qed.

Example retained_payload :
  erase_runtime env (succ z) <> erase_runtime env (succ (succ z)).
Proof. vm_compute. discriminate. Qed.

Example hidden_argument x :
  erase_runtime env (tApp zero s s nr_Nat nr_Nat (tLambda zero s s nr_Nat nr_Nat z) x) =
  tApp anon Sort.type0 Sort.type0 blank blank
    (tLambda anon Sort.type0 Sort.type0 blank blank z) blank.
Proof. reflexivity. Qed.

Example hidden_global :
  constant_code (compile_globals (GlobalProgramTests.env MZero MZero)) GlobalProgramTests.kn = None.
Proof. vm_compute. reflexivity. Qed.

Example closed_let_beta : execute env 2 GradedTraceTests.source = blank.
Proof. vm_compute. reflexivity. Qed.

Example match_predecessor : execute env 1 (Predecessor.pred MMany) = z.
Proof. vm_compute. reflexivity. Qed.

(** The predicate supplies a different parameter from the constructor.
    Choose a retained variable distinct from both the marker and the field. *)
Example branch_let : execute (CaseParameters.env MMany) 1 (CaseParameters.node (tRel 4)) = tRel 4.
Proof. vm_compute. reflexivity. Qed.

Example field :
  execute (GlobalUsageTests.boxes GlobalUsageTests.zero) 1
    (tProj (mkProjection GlobalUsageTests.ind 1 1) [] [tRel 0] s
      (GlobalUsageTests.mkbox (tRel 3))) = tRel 3.
Proof. vm_compute. reflexivity. Qed.

(** Direct machine tests, independent of the choice of a guard checker. *)
Local Definition ctx := [vass anon s nr_Nat].
Local Definition pred := mk_predicate [] [] s [] ctx nr_Nat.
Local Definition match_nat c b :=
  tCase (mk_case_info ind 0 Relevant) pred c [mk_branch [] z; mk_branch ctx b].
Local Definition loop :=
  let body := match_nat (tRel 0) (call (tRel 2) (tRel 0)) in
  tFix [mkdef sort term anon (tProd anon s s nr_Nat nr_Nat)
    (tLambda anon s s nr_Nat nr_Nat body) 0 (Sort.sort_of_product s s)] 0.
Local Definition countdown := call loop (succ (succ z)).

Example recursive_usage : usage env [] MMany countdown = true.
Proof. vm_compute. reflexivity. Qed.

Example recursive_result : execute env 9 countdown = z.
Proof. vm_compute. reflexivity. Qed.

Example recursive_budget : execute env 8 countdown <> z.
Proof. vm_compute. discriminate. Qed.

Example evaluate_guard :
  execute env 1 (call loop (Predecessor.pred MMany)) = erase_runtime env (call loop z).
Proof. vm_compute. reflexivity. Qed.

Example partial_fix : code_step (compile_globals env) (erase_runtime env loop) = None.
Proof. vm_compute. reflexivity. Qed.

Local Definition box_env := GlobalUsageTests.boxes GlobalUsageTests.zero.
Local Definition stream := tCoFix [mkdef sort term anon nr_Nat
  (GlobalUsageTests.mkbox (tRel 0)) 0 s] 0.
Local Definition force x := tProj (mkProjection GlobalUsageTests.ind 1 1) [] [] s x.

Example force_recursive_field : execute box_env 2 (force stream) = erase_runtime box_env stream.
Proof. vm_compute. reflexivity. Qed.
Example cofix_suspended : code_step (compile_globals box_env) (erase_runtime box_env stream) = None.
Proof. vm_compute. reflexivity. Qed.

(** A complete graded program, with a proved well-formed environment.
    Only the two comparison hypotheses and guard interfaces are parameters. *)
Section Identity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
Local Definition Σ : global_env_ext := (GlobalProgramTests.env MMany MMany, Monomorphic_ctx).
Local Definition A := GlobalProgramTests.A.
Local Definition u := GlobalProgramTests.s.
Local Definition ty := (tProd anon u u A A)@[[]].
Local Definition idref := tConst GlobalProgramTests.kn [].

Example checked_run (norm : Cert.DeepNormalizationIn Σ) (inj : DeepTypeCtorInjStatement Σ) :
  forall fuel, machine_safe (Σ := Σ) idref ty (execute Σ fuel idref).
Proof.
  apply (graded_program_machine_soundness norm inj GlobalProgramTests.checked_identity).
  pose proof GlobalProgramTests.checked_identity as program.
  destruct (annotated_typing_boundary (Σ := Σ) (wfΣ := program.1.1) program.2.1) as [r st].
  destruct (annotated_prod_inversion st) as [dom body].
  eapply (observable_from_head (Σ := Σ) program.1.1 norm inj);
    [eapply type_Prod; [exact dom|exact body]|reflexivity|reflexivity].
Qed.

Example identity_run :
  execute Σ 1 idref = tLambda anon Sort.type0 Sort.type0 blank blank (tRel 0).
Proof. vm_compute. reflexivity. Qed.
End Identity.
End MachineTests.
