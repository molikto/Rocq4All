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
  TemplateDirectCheck TemplateDirectCheckTests.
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
End Identity.
