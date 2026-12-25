(* Distributed under the terms of the MIT license. *)
(** The public static checker and the two usage modes on the same identity
    over a type variable. The codomain lives in Type, so proof erasure
    cannot account for the difference. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICPositivityDefault PCUICUsageTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts TemplateConversionOrigins
  TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckTests TemplateDirectGraded
  TemplateDirectGradedProof TemplateDirectGradedStatic.
From Partial Require Import Util Partial.

Section Identity.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  (wfΓ : wf_local Σ direct_test_type_context).

Local Definition binder ρ := mkBindAnnMult nAnon Relevant ρ.
Local Definition identity ρ :=
  tLambda (binder ρ) Sort.type0 Sort.type0 (tRel 0) (tRel 1) (tRel 0).
Local Definition arrow ρ :=
  tProd (binder ρ) Sort.type0 Sort.type0 (tRel 0) (tRel 1).

Example identity_static ρ :
  graded_typing Σ direct_test_type_context MZero (identity ρ) (arrow ρ).
Proof.
  apply graded_static.
  assert (domain : lift_typing typing Σ direct_test_type_context
    (j_vass_s (binder ρ) (tRel 0) Sort.type0)).
  { split; [exact tt|]. exists Sort.type0. split.
    - exact (type_Rel Σ _ 0 _ wfΓ eq_refl).
    - constructor. split; reflexivity. }
  pose proof (body := localenv_cons_abs wfΓ domain).
  apply type_Lambda; [exact domain|exact (type_Rel Σ _ 1 _ body eq_refl)|
    exact (type_Rel Σ _ 0 _ body eq_refl)].
Qed.

Example identity_runtime ρ :
  graded_typing Σ direct_test_type_context MMany (identity ρ) (arrow ρ) <~> ρ = MMany.
Proof.
  split.
  - intros [_ used]. destruct ρ; [discriminate|reflexivity].
  - intros ->. split; [exact (fst (identity_static MMany))|reflexivity].
Qed.

Context {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hfree : PrimitiveFree Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (constraints_empty : UnivConstraintSet.empty = Σ)
  (valid_sort : sort -> bool)
  (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s).

Example direct_identity_inference ρ :
  direct_test_run wfΣ hInj hHeads hfree hNorm hComparison declarations translated
    constraints_empty valid_sort valid_sort_spec (trans (identity ρ)) direct_test_type_context wfΓ =
  Some (trans (arrow ρ)).
Proof.
  unfold direct_test_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [identity trans template_direct_infer]. unfold direct_lambda.
  eapply direct_bind_some.
  { unfold direct_sort. eapply direct_bind_some; [apply hasdef_ret|].
    eapply direct_bind_some.
    unfold direct_head. apply template_split_graph_value, template_split_whnf_sort.
    apply hasdef_ret. }
  eapply direct_bind_some; apply hasdef_ret.
Qed.
(** The same public certificate suffices for the runtime entry point. *)
Local Definition runtime raw :=
  infer_template_direct_runtime declarations (global_ext_levels Σ) UnivConstraintSet.empty
    MetaRocq.Common.Environment.Retroknowledge.empty valid_sort raw
    (trans_local direct_test_type_context)
    (direct_test_certificate wfΣ hInj hHeads hfree hNorm hComparison declarations
      translated constraints_empty valid_sort valid_sort_spec direct_test_type_context wfΓ).

(** In X : Type, the argument x : X is erased. An erased slot may
    receive x. Changing just that slot to unrestricted must fail. *)
Local Definition pass_argument ρ :=
  T.tLambda (binder MZero) (T.tRel 0)
    (T.tApp (T.tLambda (binder ρ) (T.tRel 1) (T.tRel 2)) [T.tRel 0]).
Local Definition bind_argument ρ :=
  T.tLambda (binder MZero) (T.tRel 0)
    (T.tLetIn (binder ρ) (T.tRel 0) (T.tRel 1) (T.tRel 2)).
Local Definition result_type :=
  Some (T.tProd (binder MZero) (T.tRel 0) (T.tSort Sort.type0)).

(** Keep the backend opaque by using the ordinary direct checker's
    graph lemmas. Only reduce a branch test when its inputs are known. *)
Local Ltac decide_branch b :=
  let r := eval lazy in b in progress change b with r.

Local Ltac run_usage :=
  cbn [pass_argument bind_argument identity trans trans_local trans_decl
    direct_test_type_context direct_test_type Nat.leb Nat.add nth_error option_map
    TB.decl_type TB.decl_name direct_grade binder binder_relevance binder_mult eqb relevance_of_sort Sort.is_sprop
    TemplateSyntaxSharing.shared_lift T.lift template_direct_runtime template_direct_runtime_guarded
    direct_graded_static_guarded template_direct_infer_terms direct_cast_view direct_check_with
    direct_runtime_spine direct_spine direct_data_head T.isApp negb map direct_mode_check proof_form];
  lazymatch goal with
  | |- p_ret _ ↦ _ => apply hasdef_ret
  | |- static_exact _ _ _ _ _ _ _ ↦ _ => unfold static_exact at 1;
    rewrite (TemplateSyntaxEquality.eqb_template_term_physical _ _ eq_refl); run_usage
  | |- retry_proof _ _ _ _ _ _ ↦ _ => unfold retry_proof at 1; run_usage
  | |- direct_bind _ _ ↦ _ => dbind; [run_usage|run_usage]
  | |- p_bind _ _ ↦ _ => pbind; [run_usage|run_usage]
  | |- direct_sort _ _ _ _ ↦ _ => unfold direct_sort at 1; run_usage
  | |- direct_head _ _ _ _ ↦ _ =>
    apply template_split_graph_value, template_split_whnf_sort
  | |- direct_lambda _ _ _ _ _ _ _ ↦ _ => unfold direct_lambda at 1; run_usage
  | |- direct_product _ _ _ _ _ _ _ ↦ _ => unfold direct_product at 1; run_usage
  | |- direct_let _ _ _ _ _ _ _ _ _ ↦ _ => unfold direct_let at 1; run_usage
  | |- direct_runtime_apply _ _ _ _ _ _ ↦ _ => unfold direct_runtime_apply at 1; run_usage
  | |- direct_apply _ _ _ _ _ _ ↦ _ => unfold direct_apply at 1; run_usage
  | |- direct_application _ _ _ _ _ ↦ _ => unfold direct_application at 1; run_usage
  | |- direct_check_with _ _ _ _ _ _ _ ↦ _ => unfold direct_check_with at 1; run_usage
  | |- direct_check _ _ _ _ _ ↦ _ => unfold direct_check at 1; run_usage
  | |- (match ?b with T.tProd _ _ _ => _ | _ => _ end) ↦ _ =>
    decide_branch b; run_usage
  | |- (if ?b then _ else _) ↦ _ => decide_branch b; run_usage
  | |- (match ?b with MZero => _ | MMany => _ end) ↦ _ => decide_branch b; run_usage
  | |- (match (if valid_sort ?s then _ else _) with Some _ => _ | None => _ end) ↦ _ =>
    let hs := fresh in
    assert (hs : valid_sort s = true) by (apply valid_sort_spec, PCUICWfUniverses.wf_sort_type0);
    rewrite hs; run_usage
  | |- (match ?b with Some _ => _ | None => _ end) ↦ _ => decide_branch b; run_usage
  | |- _ => apply hasdef_ret
  end.
Local Ltac execute_usage :=
  unfold runtime; apply (proj1 (hasdef_equiv _ _ _)); unfold template_direct_runtime; run_usage.

Example runtime_rejects_zero_identity : runtime (trans (identity MZero)) = None.
Proof. execute_usage. Qed.
Example runtime_accepts_many_identity :
  runtime (trans (identity MMany)) = Some (trans (arrow MMany)).
Proof. execute_usage. Qed.
Example erased_argument : runtime (pass_argument MZero) = result_type.
Proof. execute_usage. Qed.
Example retained_argument : runtime (pass_argument MMany) = None.
Proof. execute_usage. Qed.
Example erased_let : runtime (bind_argument MZero) = result_type.
Proof. execute_usage. Qed.
Example retained_let : runtime (bind_argument MMany) = None.
Proof. execute_usage. Qed.

(** A proof-valued identity and a proof application can discard their
    computational subterms. The same binder at Prop must still obey
    its declared grade. *)
Local Definition proof_binder (s : sort) := mkBindAnnMult nAnon (relevance_of_sort s) MZero.
Local Definition proposition_context s :=
  [vass direct_test_name (Sort.super s) (tSort s)].
Local Definition proof_id s := T.tLambda (proof_binder s) (T.tRel 0) (T.tRel 0).
Local Definition proof_id_type s := T.tProd (proof_binder s) (T.tRel 0) (T.tRel 1).
Local Definition proof_context s :=
  [vass (proof_binder s) s (tRel 1);
   vass (proof_binder s) (Sort.sort_of_product s s)
      (tProd (proof_binder s) s s (tRel 0) (tRel 1));
   vass direct_test_name (Sort.super s) (tSort s)].
Local Definition infer_at Γ (wf : wf_local Σ Γ) raw :=
  infer_template_direct_runtime declarations (global_ext_levels Σ) UnivConstraintSet.empty
    MetaRocq.Common.Environment.Retroknowledge.empty valid_sort raw
    (trans_local Γ)
    (direct_test_certificate wfΣ hInj hHeads hfree hNorm hComparison declarations
      translated constraints_empty valid_sort valid_sort_spec Γ wf).
Local Ltac proof_run :=
  unfold infer_at; apply (proj1 (hasdef_equiv _ _ _)); unfold template_direct_runtime;
  cbv beta delta [proof_context proposition_context proof_binder proof_id]; run_usage.

Example sprop_identity (wf : wf_local Σ (proposition_context sSProp)) :
  infer_at _ wf (proof_id sSProp) = Some (proof_id_type sSProp).
Proof. proof_run. Qed.
Example prop_identity (wf : wf_local Σ (proposition_context sProp)) :
  infer_at _ wf (proof_id sProp) = None.
Proof. proof_run. Qed.
Example sprop_application (wf : wf_local Σ (proof_context sSProp)) :
  infer_at _ wf (T.tApp (T.tRel 1) [T.tRel 0]) = Some (T.tRel 2).
Proof. proof_run. Qed.
Example prop_application (wf : wf_local Σ (proof_context sProp)) :
  infer_at _ wf (T.tApp (T.tRel 1) [T.tRel 0]) = None.
Proof. proof_run. Qed.
End Identity.


(** Isolate the usage gate from termination and typing. Even a block with
    a retained entry can inspect an erased argument in another member. *)
From MetaRocq.SafeChecker Require Import TemplateDirectGradedFix.
From MetaRocq.Template Require Ast TemplateBasicAst.
Module RecursiveSlots.
Local Definition member (entry first second : mult) (position : nat) :=
  let ty := Ast.tSort Sort.type0 in
  {| TemplateBasicAst.dname := mkBindAnnMult nAnon Relevant entry;
     TemplateBasicAst.dtype :=
       Ast.tProd (mkBindAnnMult nAnon Relevant first) ty
         (Ast.tProd (mkBindAnnMult nAnon Relevant second) ty ty);
     TemplateBasicAst.dbody := Ast.tRel 0;
     TemplateBasicAst.rarg := position |}.
Local Definition retained := member MMany MZero MMany 1.
Local Definition unsafe := member MMany MZero MMany 0.
Local Definition erased := member MZero MZero MZero 0.

Example skip_erased_parameter : direct_rec_allowed false [retained] 0 = true.
Proof. reflexivity. Qed.
Example erased_decreasing_argument : direct_rec_allowed false [unsafe] 0 = false.
Proof. reflexivity. Qed.
Example inspect_all_members : direct_rec_allowed false [retained; unsafe] 0 = false.
Proof. reflexivity. Qed.
Example ignore_static_member : direct_rec_allowed false [retained; erased] 0 = true.
Proof. reflexivity. Qed.
Example reject_static_entry : direct_rec_allowed false [retained; erased] 1 = false.
Proof. reflexivity. Qed.
Example missing_argument : direct_rec_allowed false [member MMany MMany MMany 2] 0 = false.
Proof. reflexivity. Qed.
Example cofix_has_no_decreasing_argument : direct_rec_allowed true [unsafe] 0 = true.
Proof. reflexivity. Qed.
End RecursiveSlots.
