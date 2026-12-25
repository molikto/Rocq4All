(* Distributed under the terms of the MIT license. *)
(** The same open constructor term in two signatures. Its only argument
    is a zero-use variable. Both terms have an ordinary PCUIC derivation.
    As in the upstream Nat typing fixtures, no global wf is assumed here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubst
  PCUICNatRegistrationTests PCUICGlobalEnv PCUICUsage PCUICGlobalUsage
  PCUICUsageTyping PCUICGlobalTyping.

Module GlobalTypingTests.
Local Definition ann ρ := mkBindAnnMult nAnon Relevant ρ.
Local Definition field ρ := vass (ann ρ) Sort.type1 nr_Nat.
Local Definition succ ρ := nr_ctor "succ" [field ρ]
  (tProd (ann ρ) Sort.type1 Sort.type1 nr_Nat nr_Nat) 1.
Local Definition body ρ := nr_body "Nat" [nr_zero; succ ρ] (Some IntoAny).
Local Definition env ρ := (add_global_decl empty_global_env
  (nr_nat, InductiveDecl (nr_block (body ρ))), Monomorphic_ctx).
Local Definition Γ := [field MZero].
Local Definition node := tConstruct (mkInd nr_nat 0) 1 [] [tRel 0].

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker}.

Lemma local_ok ρ : wf_local (env ρ) Γ.
Proof.
  apply localenv_cons_abs; [constructor|].
  split; [exact tt|]. exists Sort.type1. split.
  - change (typing (env ρ) [] (tInd (mkInd nr_nat 0) [] []) (tSort Sort.type1)).
    replace Sort.type1 with (subst_instance [] (body ρ).(ind_sort)) by
      (cbn [body nr_body]; apply closedu_subst_instance_univ; reflexivity).
    eapply type_Ind with (mdecl := nr_block (body ρ)) (idecl := body ρ).
    + constructor.
    + split; [apply declared_minductive_from_gen; reflexivity|reflexivity].
    + reflexivity.
    + constructor.
  - constructor. split; reflexivity.
Qed.

Lemma ordinary ρ : env ρ ⨾ Γ ⊢ node : nr_Nat.
Proof.
  eapply type_Construct with (mdecl := nr_block (body ρ)) (idecl := body ρ)
    (cdecl := succ ρ).
  - exact (local_ok ρ).
  - split; [split; [apply declared_minductive_from_gen; reflexivity|reflexivity]|reflexivity].
  - reflexivity.
  - apply ctx_inst_ass.
    + exact (type_Rel (env ρ) Γ 0 (field MZero) (local_ok ρ) eq_refl).
    + constructor.
Qed.

Example erased_field : graded_typing (env MZero) Γ MMany node nr_Nat.
Proof. split; [apply ordinary|vm_compute; reflexivity]. Qed.

Example static_node : graded_typing (env MMany) Γ MZero node nr_Nat.
Proof. apply graded_static, ordinary. Qed.

Example cannot_retain_field T : graded_typing (env MMany) Γ MMany node T -> False.
Proof. intros [_ hu]. vm_compute in hu. discriminate. Qed.
End Typing.
End GlobalTypingTests.

From MetaRocq.PCUIC Require Import PCUICWfUniverses.

(** A complete one-definition signature, including PCUIC global wf.
    Varying the binder grade does not invalidate the static identity.
    Only an unrestricted binder permits exporting it as runtime code. *)
Module GlobalProgramTests.
Local Definition kn : kername := (MPfile ["Usage"], "identity").
Local Definition ann ρ := mkBindAnnMult nAnon Relevant ρ.
Local Definition A := tSort Sort.type1.
Local Definition s := Sort.super Sort.type1.
Local Definition ident ρ := tLambda (ann ρ) s s A A (tRel 0).
Local Definition ty ρ := tProd (ann ρ) s s A A.
Local Definition decl σ ρ : constant_body :=
  {| cst_type := ty ρ; cst_body := Some (ident ρ);
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant;
     cst_quot := None; cst_height := 0; cst_abbrev := false;
     cst_opaque := false; cst_mult := σ |}.
Local Definition env σ ρ := add_global_decl empty_global_env (kn, ConstantDecl (decl σ ρ)).
Local Definition v : valuation :=
  {| valuation_mono := fun _ => 1%positive; valuation_poly := fun _ => 0 |}.

Section Programs.
Context {positivity_criterion : PositivityCriterion}
  {cf : checker_flags} {gc : GuardChecker}.

Lemma identity_wf σ ρ : wf (env σ ρ).
Proof.
  split.
  - constructor. split.
    + intros c h. now apply UnivConstraintSet.empty_spec in h.
    + split.
      * intros l h. apply LevelSet.union_spec in h as [h|h].
        -- now apply LevelSet.empty_spec in h.
        -- apply LevelSet.singleton_spec in h. subst. reflexivity.
      * exists v. intros c h. now apply UnivConstraintSet.empty_spec in h.
  - constructor; [constructor|]. constructor.
    + constructor.
    + split; [intros l h; now apply LevelSet.empty_spec in h|].
      split; [intros c h; now apply UnivConstraintSet.empty_spec in h|].
      exists v. intros c h. now apply UnivConstraintSet.empty_spec in h.
    + set (Σ := (empty_global_env, Monomorphic_ctx)).
      assert (hd : lift_typing typing Σ [] (j_vass_s (ann ρ) A s)).
      { split; [exact tt|]. exists s. split.
        - apply type_Sort; [constructor|apply wf_sort_type1].
        - constructor. split; reflexivity. }
      assert (hw : wf_local Σ [vass (ann ρ) s A]).
      { apply localenv_cons_abs; [constructor|exact hd]. }
      split; [|constructor; exact I]. split.
      * change (typing Σ [] (ident ρ) (ty ρ)).
        apply type_Lambda; [exact hd|apply type_Sort; [exact hw|apply wf_sort_type1]|].
        exact (type_Rel Σ _ 0 _ hw eq_refl).
      * exists (Sort.sort_of_product s s). split.
        -- change (typing Σ [] (ty ρ) (tSort (Sort.sort_of_product s s))).
           apply type_Prod; [exact hd|apply type_Sort; [exact hw|apply wf_sort_type1]].
        -- constructor. split; [exact I|reflexivity].
Qed.

Example checked_identity :
  graded_program (env MMany MMany) (tConst kn []) (ty MMany)@[[]].
Proof.
  split; [split; [apply identity_wf|reflexivity]|]. split.
  - eapply type_Const with (decl := decl MMany MMany).
    + constructor.
    + left. reflexivity.
    + reflexivity.
  - vm_compute. reflexivity.
Qed.

Example static_identity : graded_wf (env MZero MZero).
Proof. split; [apply identity_wf|reflexivity]. Qed.

Example invalid_export : graded_wf (env MMany MZero) -> False.
Proof. intros [_ bad]. discriminate. Qed.
End Programs.
End GlobalProgramTests.
