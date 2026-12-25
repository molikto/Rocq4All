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
  TemplateDirectCheck TemplateDirectCheckTests TemplateDirectGraded.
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

Example runtime_rejects_zero_identity : runtime (trans (identity MZero)) = None.
Proof. lazy. reflexivity. Qed.

Example runtime_accepts_many_identity :
  runtime (trans (identity MMany)) = Some (trans (arrow MMany)).
Proof. lazy. reflexivity. Qed.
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

Local Ltac sort_variable :=
  unfold direct_sort; eapply direct_bind_some; [apply hasdef_ret|];
  eapply direct_bind_some;
    [unfold direct_head; apply template_split_graph_value, template_split_whnf_sort
    |apply hasdef_ret].

Local Ltac start_body :=
  unfold runtime; apply (proj1 (hasdef_equiv _ _ _));
  cbn [pass_argument bind_argument template_direct_runtime template_direct_runtime_guarded];
  unfold direct_lambda; eapply direct_bind_some; [sort_variable|].

Local Ltac expose_application :=
  cbn [T.isApp map direct_runtime_spine]; unfold direct_runtime_apply;
  eapply direct_bind_some;
    [unfold direct_lambda; eapply direct_bind_some; [sort_variable|];
     eapply direct_bind_some; apply hasdef_ret|];
  eapply direct_bind_some; [apply hasdef_ret|].

Local Ltac static_argument :=
  cbn [direct_mode_check]; unfold direct_check;
  eapply direct_bind_some; [apply hasdef_ret|];
  eapply direct_bind_some; apply hasdef_ret.

Example erased_argument : runtime (pass_argument MZero) = result_type.
Proof.
  start_body. eapply direct_bind_some; [|apply hasdef_ret].
  expose_application. eapply direct_bind_some; [static_argument|apply hasdef_ret].
Qed.
Example retained_argument : runtime (pass_argument MMany) = None.
Proof.
  start_body. apply direct_bind_none. expose_application.
  apply direct_bind_none. cbn [direct_mode_check]. apply direct_bind_none, hasdef_ret.
Qed.
Example erased_let : runtime (bind_argument MZero) = result_type.
Proof.
  start_body. eapply direct_bind_some; [|apply hasdef_ret].
  unfold direct_let. eapply direct_bind_some; [sort_variable|].
  eapply direct_bind_some; [static_argument|]. eapply direct_bind_some; apply hasdef_ret.
Qed.
Example retained_let : runtime (bind_argument MMany) = None.
Proof.
  start_body. apply direct_bind_none.
  unfold direct_let. eapply direct_bind_some; [sort_variable|].
  apply direct_bind_none. cbn [direct_mode_check]. apply direct_bind_none, hasdef_ret.
Qed.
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
