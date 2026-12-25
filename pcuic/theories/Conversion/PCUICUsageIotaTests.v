(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICTyping PCUICCumulativitySpec
  PCUICWfUniverses PCUICLiftSubst PCUICContextSubst PCUICUnivSubst PCUICNatRegistrationTests PCUICGlobalEnv
  PCUICUsage PCUICGlobalUsage PCUICUsageTyping PCUICEvars PCUICUsageIota.

(** Predecessor with the field of successor either retained or erased.
    Derive the case typing in both signatures, including both instances of
    the motive. These local tests make no global well-formedness assumption. *)
Module Predecessor.
Local Definition ann ρ := mkBindAnnMult nAnon Relevant ρ.
Local Definition s := Sort.type1.
Local Definition field ρ := vass (ann ρ) s nr_Nat.
Local Definition succ ρ := nr_ctor "succ" [field ρ]
  (tProd (ann ρ) s s nr_Nat nr_Nat) 1.
Local Definition body ρ := nr_body "Nat" [nr_zero; succ ρ] (Some IntoAny).
Local Definition md ρ := nr_block (body ρ).
Local Definition env ρ := (add_global_decl empty_global_env
  (nr_nat, InductiveDecl (md ρ)), Monomorphic_ctx).
Local Definition ind := mkInd nr_nat 0.
Local Definition ci := mk_case_info ind 0 Relevant.
Local Definition p := mk_predicate [] [] s [] [field MMany] nr_Nat.
Local Definition z := tConstruct ind 0 [] [].
Local Definition Snode a := tConstruct ind 1 [] [a].
Local Definition branches ρ b := [mk_branch [] z; mk_branch [field ρ] b].
Local Definition pred ρ := tCase ci p (Snode z) (branches ρ (tRel 0)).
Local Definition motive := tLambda (ann MMany) s (Sort.super s) nr_Nat (tSort s) nr_Nat.
Local Definition result t := tApp (ann MMany) s (Sort.super s) nr_Nat (tSort s) motive t.

Section Rules.
Context {cf : checker_flags} {gc : GuardChecker} (ρ : mult).
Local Abbreviation Σ := (env ρ).

Lemma nat_sort Γ : wf_local Σ Γ -> Σ ⨾ Γ ⊢ nr_Nat : tSort s.
Proof.
  intro hw. change (typing Σ Γ (tInd ind [] []) (tSort s)).
  replace s with (subst_instance [] (body ρ).(ind_sort)) by
    (cbn [body nr_body]; apply closedu_subst_instance_univ; reflexivity).
  eapply type_Ind with (mdecl := md ρ) (idecl := body ρ).
  - exact hw.
  - split; [apply declared_minductive_from_gen; reflexivity|reflexivity].
  - reflexivity.
  - constructor.
Qed.

Lemma domain Γ r : wf_local Σ Γ ->
  lift_typing typing Σ Γ (j_vass_s (ann r) nr_Nat s).
Proof.
  intro hw. split; [exact tt|]. exists s. split; [exact (nat_sort Γ hw)|].
  constructor; split; reflexivity.
Qed.

Lemma extended Γ r : wf_local Σ Γ -> wf_local Σ (Γ ,, field r).
Proof. intro hw. apply localenv_cons_abs; [exact hw|exact (domain Γ r hw)]. Qed.

Lemma zero_type : Σ ⨾ [] ⊢ z : nr_Nat.
Proof.
  eapply type_Construct with (mdecl := md ρ) (idecl := body ρ) (cdecl := nr_zero).
  - constructor.
  - split; [split; [apply declared_minductive_from_gen; reflexivity|reflexivity]|reflexivity].
  - reflexivity.
  - constructor.
Qed.

Lemma succ_type Γ a : wf_local Σ Γ -> Σ ⨾ Γ ⊢ a : nr_Nat -> Σ ⨾ Γ ⊢ Snode a : nr_Nat.
Proof.
  intros hw ha. eapply type_Construct with (mdecl := md ρ) (idecl := body ρ) (cdecl := succ ρ).
  - exact hw.
  - split; [split; [apply declared_minductive_from_gen; reflexivity|reflexivity]|reflexivity].
  - reflexivity.
  - apply ctx_inst_ass; [exact ha|constructor].
Qed.

Lemma motive_applied Γ a : wf_local Σ Γ -> Σ ⨾ Γ ⊢ a : nr_Nat ->
  (Σ ⨾ Γ ⊢ result a : tSort s) × (Σ ⨾ Γ ⊢ result a ≡ nr_Nat : tSort s).
Proof.
  intros hw ha.
  pose proof (domain Γ MMany hw) as hd.
  pose proof (extended Γ MMany hw) as he.
  pose proof (nat_sort _ he) as hn.
  assert (hs : Σ ⨾ Γ ,, field MMany ⊢ tSort s : tSort (Sort.super s))
    by (apply type_Sort; [exact he|apply wf_sort_type1]).
  assert (hl : Σ ⨾ Γ ⊢ motive : tProd (ann MMany) s (Sort.super s) nr_Nat (tSort s))
    by (apply type_Lambda; assumption).
  split.
  - exact (type_App Σ Γ motive (ann MMany) nr_Nat (tSort s) s (Sort.super s) a hd hs hl ha).
  - exact (conv_beta typing Σ Γ (ann MMany) nr_Nat nr_Nat a (tSort s) s (Sort.super s)
      (ann MMany) nr_Nat (tSort s) s (Sort.super s) hd hs hn ha hl).
Qed.

Lemma arm Γ a b : wf_local Σ Γ -> Σ ⨾ Γ ⊢ a : nr_Nat -> Σ ⨾ Γ ⊢ b : nr_Nat ->
  (Σ ⨾ Γ ⊢ b : result a) × (Σ ⨾ Γ ⊢ result a : tSort s).
Proof.
  intros hw ha hb. destruct (motive_applied _ _ hw ha) as [ht eq].
  split; [exact (type_Conv Σ Γ b nr_Nat (result a) s hb ht (conv_Sym _ _ _ _ _ _ eq))|exact ht].
Qed.

Lemma predctx_eq : case_predicate_context ci (md ρ) (body ρ) p = [field MMany].
Proof.
  change ([vass (ann MMany) s@[[]] nr_Nat] = [field MMany]).
  rewrite closedu_subst_instance_univ; reflexivity.
Qed.

Lemma zero_arm :
  case_branch_type ci (md ρ) (body ρ) p (mk_branch [] z) (case_motive [field MMany] p)
    0 nr_zero = ([], result z).
Proof.
  unfold case_branch_type, case_branch_type_gen.
  pose proof predctx_eq as pc. unfold case_predicate_context in pc.
  rewrite pc. reflexivity.
Qed.

Lemma succ_arm :
  case_branch_type ci (md ρ) (body ρ) p (mk_branch [field ρ] (tRel 0))
    (case_motive [field MMany] p) 1 (succ ρ) = ([field ρ], result (Snode (tRel 0))).
Proof.
  unfold case_branch_type, case_branch_type_gen.
  pose proof predctx_eq as pc. unfold case_predicate_context in pc.
  rewrite pc.
  change (([vass (ann ρ) s@[[]] nr_Nat], result (Snode (tRel 0))) = ([field ρ], result (Snode (tRel 0)))).
  rewrite closedu_subst_instance_univ; reflexivity.
Qed.

Lemma predecessor_typed : Σ ⨾ [] ⊢ pred ρ : result (Snode z).
Proof.
  assert (hw : wf_local Σ []) by constructor.
  pose proof (extended [] MMany hw) as he.
  pose proof (extended [] ρ hw) as hr.
  pose proof (succ_type [] z hw zero_type) as one.
  change (typing Σ [] (pred ρ) (case_type [field MMany] p [] (Snode z))).
  rewrite <- predctx_eq.
  refine (type_Case Σ [] ci p (Snode z) (branches ρ (tRel 0)) [] s
    (md ρ) (body ρ) _ _ one _ _ _).
  - split; [apply declared_minductive_from_gen; reflexivity|reflexivity].
  - rewrite predctx_eq. exact (nat_sort _ he).
  - rewrite predctx_eq. constructor; try reflexivity.
    + split; [reflexivity|]. constructor; [reflexivity|constructor].
    + exact he.
    + constructor; [constructor; reflexivity|constructor].
    + constructor.
  - rewrite predctx_eq. constructor.
    + constructor; [constructor|]. constructor; [constructor; [reflexivity|constructor]|constructor].
    + constructor.
      * split; [constructor|]. rewrite zero_arm. split; [exact hw|exact (arm [] z z hw zero_type zero_type)].
      * constructor; [|constructor].
        split; [constructor; [constructor; reflexivity|constructor]|].
        assert (x : Σ ⨾ [field ρ] ⊢ tRel 0 : nr_Nat) by
          exact (type_Rel Σ _ 0 _ hr eq_refl).
        rewrite succ_arm. split; [exact hr|exact (arm _ _ _ hr (succ_type _ _ hr x) x)].
  - rewrite predctx_eq. exact (motive_applied _ _ hw one).1.
Qed.
End Rules.

Section Tests.
Context {cf : checker_flags} {gc : GuardChecker}.

Example predecessor_runtime :
  graded_typing (env MMany) [] MMany (pred MMany) (result (Snode z)).
Proof. split; [apply predecessor_typed|vm_compute; reflexivity]. Qed.

Example predecessor_static :
  graded_typing (env MZero) [] MZero (pred MZero) (result (Snode z)).
Proof. apply graded_static, predecessor_typed. Qed.

Example cannot_read_erased T :
  graded_typing (env MZero) [] MMany (pred MZero) T -> False.
Proof. intros [_ bad]. vm_compute in bad. discriminate. Qed.

Example reduction : iota_red 0 p [z] (mk_branch [field MMany] (tRel 0)) = z.
Proof. reflexivity. Qed.
End Tests.

(** An open branch is checked at the extended de Bruijn context. *)
Local Definition holes := [mkEvarDecl [field MMany] MMany nr_Nat].
Local Definition solutions := put_solution unsolved 0 (tRel 0).
Local Definition with_hole ρ := tCase ci p (Snode z) (branches ρ (tEvar 0 [tRel 0])).

Example branch_resolution :
  resolve_graded (env MMany).1 holes solutions [] MMany (with_hole MMany) = Some (pred MMany).
Proof. vm_compute. reflexivity. Qed.

Example no_erased_capture :
  resolve_graded (env MZero).1 holes solutions [] MMany (with_hole MZero) = None.
Proof. vm_compute. reflexivity. Qed.

Example unselected_branch_checked :
  usage (env MZero).1 [] MMany (tCase ci p z (branches MZero (tRel 0))) = false.
Proof. vm_compute. reflexivity. Qed.

Example no_forged_branch :
  PCUICEquality.eq_context_upto_names [field MMany]
    (cstr_branch_context ind (md MZero) (succ MZero)) -> False.
Proof. intro ha. pose proof (grades_alpha ha) as eq. discriminate. Qed.
End Predecessor.

(** Shape tests for the operational rule. The second field is a let that
    returns the parameter. Only the first field consumes an argument. *)
Module CaseParameters.
Local Definition ann ρ := mkBindAnnMult nAnon Relevant ρ.
Local Definition s := Sort.type1.
Local Definition kn : kername := (MPfile ["Cases"], "WithLet").
Local Definition ind := mkInd kn 0.
Local Definition ci := mk_case_info ind 1 Relevant.
Local Definition params ρ := [vass (ann ρ) s nr_Nat].
Local Definition fields := [vdef (ann MMany) s (tRel 1) nr_Nat; vass (ann MZero) s nr_Nat].
Local Definition cd := nr_ctor "make" fields (tInd ind [] [tRel 2]) 1.
Local Definition body := nr_body "WithLet" [cd] (Some IntoAny).
Local Definition block ρ : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := params ρ; ind_bodies := [body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Local Definition env ρ := add_global_decl empty_global_env (kn, InductiveDecl (block ρ)).
Local Definition br := mk_branch fields (tRel 0).
Local Definition p a := mk_predicate [a] [] s [] [] nr_Nat.
Local Definition args := [tRel 1; tRel 0].
Local Definition node a := tCase ci (p a) (tConstruct ind 0 [] args) [br].
Local Definition γ := [MZero; MMany].

Example parameter_let : check_globals (env MMany) = true.
Proof. reflexivity. Qed.
Example erased_parameter_leak : check_globals (env MZero) = false.
Proof. reflexivity. Qed.
Example good_match : usage (env MMany) γ MMany (node (tRel 1)) = true.
Proof. vm_compute. reflexivity. Qed.
Example bad_match : usage (env MMany) γ MMany (node (tRel 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Example parameter_source a : iota_red 1 (p a) args br = a.
Proof.
  assert (cs : context_subst (inst_case_branch_context (p a) br) [tRel 0]
    [subst0 [tRel 0] (lift0 1 a); tRel 0]).
  { constructor. eapply context_subst_ass with (args := []). constructor. }
  unfold iota_red, expand_lets.
  rewrite <- (context_subst_subst_expand_lets _ _ _ _ 0 cs).
  change (lift0 0 (subst [tRel 0] 0 (lift 1 0 a)) = a).
  rewrite lift0_id. apply simpl_subst_k. reflexivity.
Qed.
End CaseParameters.
