(* Distributed under the terms of the MIT license. *)
(** Instantiate the completeness proof on a flattened application
    whose last argument has static typing only. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICUsage PCUICUsageTyping PCUICGradedReductionTests PCUICGradedSafetyTests.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectCheckCompleteness
  TemplateDirectGradedComplete.

Module GradedCompletenessTests.
Import GradedTraceTests.
Local Definition keep := mkBindAnn nAnon Relevant.
Local Definition drop := mkBindAnnMult nAnon Relevant MZero.
Local Definition arrow := tProd drop s s A A.
Local Definition level := Sort.sort_of_product s s.
Local Definition first :=
  tLambda keep s level A arrow (tLambda drop s s A A (tRel 1)).
Local Definition bad := tApp drop s s A A (tLambda drop s s A A (tRel 0)) a.
Local Definition partial_call := tApp keep s level A arrow first a.
Local Definition call := tApp drop s s A A partial_call bad.

Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (settings : direct_complete_settings Σ).

Lemma domain Γ (na : aname) (rel : na.(binder_relevance) = Relevant)
    (hw : wf_local Σ Γ) : lift_typing typing Σ Γ (j_vass_s na A s).
Proof.
  split; [exact tt|]. exists s. split; [exact (sorted Σ Γ hw)|].
  constructor. split; [reflexivity|now rewrite rel].
Qed.

Lemma typed : graded_typing Σ [] MMany call A.
Proof.
  assert (empty : wf_local Σ []) by constructor.
  pose proof (x := domain [] keep eq_refl empty).
  pose proof (y := domain [] drop eq_refl empty).
  pose proof (wx := localenv_cons_abs empty x).
  pose proof (wy := localenv_cons_abs empty y).
  pose proof (z := domain _ drop eq_refl wx).
  pose proof (wz := localenv_cons_abs wx z).
  pose proof (cod := sorted Σ _ wz).
  pose proof (atom := type_Sort Σ [] Sort.type0 empty (wf_sort_type0 Σ)).
  assert (f : Σ ⨾ [] ⊢ first : tProd keep s level A arrow).
  { apply type_Lambda; [exact x|exact (type_Prod Σ _ _ _ _ _ _ z cod)|].
    apply type_Lambda; [exact z|exact cod|exact (type_Rel Σ _ 1 _ wz eq_refl)]. }
  split; [|reflexivity].
  refine (type_App Σ [] partial_call drop A A s s bad y (sorted Σ _ wy) _ _).
  - exact (type_App Σ [] first keep A arrow s level a x (type_Prod Σ _ _ _ _ _ _ z cod) f atom).
  - exact (CoreTests.zero_call_typed Σ _ _ (type_Rel Σ _ 0 _ wy eq_refl) atom).
Qed.

Example mixed_spine :
  usage Σ [] MMany bad = false /\
  trans call = T.tApp (trans first) [trans a; trans bad] /\
  ready settings [] call.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  exact (runtime_fragment_complete settings typed eq_refl).
Qed.

Example retained_let : ready settings [] source.
Proof. exact (runtime_fragment_complete settings (source_typed Σ) eq_refl). Qed.
End Typed.
End GradedCompletenessTests.
