(* Distributed under the terms of the MIT license. *)
(** Usage of a typed term is unchanged by extending the global signature.
    This lets completeness recover the usage of a definition in its own
    declaration prefix from the whole-program check. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICCtxInst
  PCUICWeakeningEnvTyp PCUICUsage PCUICUsageTyping PCUICGlobalTyping PCUICGlobalWeakening
  PCUICAnnotatedCumulTyping PCUICComputationalNormalSound PCUICConversionBoundary
  PCUICFixArgumentRelevance PCUICAlphaAdmissible PCUICInduction.
Import ComputationalSoundness.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Agreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {Σ' : global_env}
  (keep : forall kn d, lookup_env Σ kn = Some d -> lookup_env Σ' kn = Some d).

Local Definition typed_here Γ a := ∑ A, Σ ⨾ Γ ⊢ a : A.

Local Lemma arguments_typed Γ args Δ (typed : ctx_inst (typing Σ) Γ args Δ) :
    All (typed_here Γ) args.
Proof.
  induction typed; [constructor|constructor; [eexists; eassumption|assumption]|assumption].
Qed.

Local Definition agrees t := forall γ, runtime_usage Σ' t γ = runtime_usage Σ t γ.

Local Lemma arguments_agree Γ args (typed : All (typed_here Γ) args)
    (sub : All (fun a => forall Γ, typed_here Γ a -> agrees a) args) γ :
    map (fun a => runtime_usage Σ' a γ) args = map (fun a => runtime_usage Σ a γ) args.
Proof.
  induction typed as [|a args ha _ ih] in sub |- *; [reflexivity|].
  inversion sub as [|? ? h rest]; subst. cbn [map]. f_equal; [exact (h _ ha γ)|now apply ih].
Qed.

Local Lemma block_agree Γ Ξ ds
    (typed : All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds)
    (sub : All (fun d => forall Γ, typed_here Γ d.(dbody) -> agrees d.(dbody)) ds) γ :
    forallb (fun d => at_grade (rec_grade d) (runtime_usage Σ' d.(dbody) γ)) ds =
    forallb (fun d => at_grade (rec_grade d) (runtime_usage Σ d.(dbody) γ)) ds.
Proof.
  induction typed as [|d ds hd _ ih] in sub |- *; [reflexivity|].
  inversion sub as [|? ? h tail]; subst.
  cbn [forallb]. now rw (h _ (_; unlift_TermTyp hd) γ) (ih tail).
Qed.

Lemma typed_usage_agreement t : forall Γ, typed_here Γ t -> agrees t.
Proof.
  revert t. fix ih 1. intros t Γ [A ht] γ.
  destruct t; cbn [runtime_usage runtime_usage_in]; try reflexivity.
  - destruct (inversion_tUp ht) as [h _]. exact (ih _ _ (_; h) _).
  - destruct (annotated_lambda_parts ht) as [_ [_ h]].
    destruct (Sort.is_sprop sB); [reflexivity|exact (ih _ _ (_; h) _)].
  - destruct (inversion_tLetIn ht) as [st [[hb _] [_ body]]].
    f_equal; [f_equal; exact (ih _ _ (_; hb) _)|exact (ih _ _ (_; body) _)].
  - destruct (annotated_app_inversion ht) as [_ [_ [hf ha]]].
    destruct (Sort.is_sprop sB); [reflexivity|].
    f_equal; [exact (ih _ _ (_; hf) _)|f_equal; exact (ih _ _ (_; ha) _)].
  - destruct (inversion_tConst (wfΣ := wfΣ) ht) as [cb [_ [decl _]]].
    pose proof (lookup := declared_constant_to_gen (wfΣ := wfΣ) decl).
    unfold declared_constant_gen in lookup. unfold runtime_constant. now rw (keep _ _ lookup) lookup.
  - destruct (inversion_tConstruct (wfΣ := wfΣ) ht) as [md [id [cd [_ [decl [_ typed]]]]]].
    pose proof (found := declared_runtime_constructor wfΣ decl).
    rw (runtime_constructor_extends keep _ _ _ found) found.
    f_equal. apply (arguments_agree Γ _ (arguments_typed _ _ _ typed)).
    clear -ih. induction args as [|a l tail]; constructor; [exact (ih a)|exact tail].
  - destruct (annotated_case_parts ht) as [ps [md [id [decl [_ [hc [side [_ branches]]]]]]]].
    destruct (declared_inductive_to_gen (wfΣ := wfΣ) decl) as [lookup _].
    unfold declared_minductive_gen in lookup. unfold runtime_case_parameters. rw (keep _ _ lookup) lookup.
    destruct side as [_ _ _ _ _ _ _ typed _ _ _ _].
    destruct (All_app (arguments_typed _ _ _ typed)) as [pars _].
    destruct (Sort.is_sprop p.(psort)); [reflexivity|].
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x; try reflexivity end.
    f_equal.
    + f_equal; [|exact (ih _ _ (_; hc) _)]. f_equal. apply (arguments_agree Γ _ pars).
      clear -ih. destruct p as [params idx s u ctx ret]. cbn.
      induction params as [|a l tail]; constructor; [exact (ih a)|exact tail].
    + assert (sub : All (fun br => forall Γ, typed_here Γ br.(bbody) -> agrees br.(bbody)) brs).
      { clear -ih. induction brs as [|b l tail]; constructor; [exact (ih b.(bbody))|exact tail]. }
      clear -branches sub. induction branches as [k|k cd br cds brs [_ [_ [hb _]]] _ tail]
        in sub |- *; [reflexivity|].
      inversion sub as [|? ? h rest]; subst. cbn [forallb].
      f_equal; [exact (h _ (_; hb) _)|now apply tail].
  - destruct (inversion_tProj (wfΣ := wfΣ) ht) as [md [id [cd [pd [decl [_ [hc _]]]]]]].
    pose proof (found := declared_runtime_constructor wfΣ (declared_projection_constructor' decl)).
    unfold runtime_projection. rw (runtime_constructor_extends keep _ _ _ found) found.
    f_equal. exact (ih _ _ (_; hc) _).
  - destruct (inversion_tFix (wfΣ := wfΣ) ht) as [d [_ [_ [_ [_ [bodies _]]]]]].
    f_equal. eapply block_agree; [exact bodies|].
    clear -ih. induction mfix as [|d l tail]; constructor; [exact (ih d.(dbody))|exact tail].
  - destruct (inversion_tCoFix (wfΣ := wfΣ) ht) as [d [_ [_ [_ [_ [bodies _]]]]]].
    f_equal. eapply block_agree; [exact bodies|].
    clear -ih. induction mfix as [|d l tail]; constructor; [exact (ih d.(dbody))|exact tail].
Qed.

Theorem runtime_usage_strengthening {Γ t A} (ht : Σ ⨾ Γ ⊢ t : A) γ :
  runtime_usage Σ' t γ = runtime_usage Σ t γ.
Proof. exact (typed_usage_agreement _ _ (_; ht) γ). Qed.

Corollary constant_usage_strengthening kn c
    (typed : on_constant_decl (lift_typing typing) Σ kn c) :
  check_declaration_usage Σ' (ConstantDecl c) = check_declaration_usage Σ (ConstantDecl c).
Proof.
  destruct typed as [[body _] _]. cbn [check_declaration_usage].
  destruct c as [a [b|] u r q h ab op m]; cbn [cst_body] in body |- *; [|reflexivity].
  change (Σ ⨾ [] ⊢ b : a) in body. now rw (runtime_usage_strengthening body []).
Qed.
End Agreement.
