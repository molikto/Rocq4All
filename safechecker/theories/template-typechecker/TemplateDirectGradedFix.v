(* Distributed under the terms of the MIT license. *)
(** Check the runtime obligations of raw mutual recursion alongside
    the direct checker's type, body and guard checks. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping
  PCUICFixTyping PCUICFixObligation PCUICCtxInst PCUICContextSubst PCUICGlobalTyping PCUICConversionBoundary
  PCUICWeakeningEnvTyp PCUICCases PCUICEquality PCUICAnnotatedSpine PCUICCaseInstantiation PCUICRenameTyp
  PCUICLiftSubst PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICProductChains
  PCUICUsageFix PCUICRuntimeGlobals.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionAgreements TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck
  TemplateDirectCheckApplication TemplateAnnotationSearch TemplateStaged TemplateCaseTyping
  TemplateDirectGradedArguments TemplateDirectCheckEliminations TemplateBidirectional
  TemplateRecursiveTyping TemplateDirectGradedStatic TemplateDirectGradedCase.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.


Fixpoint direct_retained_slot (i : nat) (A : T.term) {struct A} :=
  match A with
  | T.tProd na _ B =>
    match i with
    | 0 => match direct_grade na with MMany => true | MZero => false end
    | S j => direct_retained_slot j B
    end
  | _ => false
  end.

Definition retains_slots raw A := forall i,
  direct_retained_slot i raw = true -> retained_slot i A = true.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    {declarations : E.global_declarations}
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (translated : direct_environment_contract Σ declarations signatures)
    (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).



Context (guard : bool -> E.context -> TB.mfixpoint T.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).

Local Abbreviation infer := (direct_graded_static_guarded declarations universes valid_sort valid_instance guard).

(** Translation forgets lifts. Recover the product spine from the actual
    inference derivation, so [retained_slot] applies to its exact witness. *)
Lemma static_retains_slots raw : forall Γ, wf_local Σ Γ ->
    exists result, infer raw (trans_local Γ) ↦ result /\
      match result with
      | None => True
      | Some A => ∥ ∑ t T, (Σ ⨾ Γ ⊢ t : T) * (trans t = raw) * (trans T = A) * retains_slots raw t ∥
      end.
Proof.
  pose proof (static := direct_graded_static_guarded_correct wfΣ hInj hNorm hComparison
    translated conversion valid_sort valid_instance valid_sort_spec valid_instance_spec guard guard_sound).
  revert raw. fix ih 1. intros raw Γ wfΓ.
  pose proof (plain := static raw Γ wfΓ).
  destruct raw; try solve [
    destruct plain as [r [run spec]]; exists r; split; [exact run|];
    destruct r as [X|]; [|exact I]; destruct spec as [[a [Y typed]]];
    apply sq; exists a, Y; split; [exact typed|intros slot bad; discriminate]].
  cbn [direct_graded_static_guarded].
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion
    _ _ _ (static raw1 Γ wfΓ)) as [[sa|] [sortedA soundA]].
  - destruct soundA as [[A [typedA erasedA]]].
    destruct (eqb (relevance_of_sort sa) na.(binder_relevance)) eqn:relevant.
    + pose proof (rel := eqb_eq _ _ relevant).
      assert (wf : wf_local Σ (Γ ,, vass na sa A)).
      { apply All_local_env_snoc; [exact wfΓ|]. now apply vass_s_intro. }
      destruct (direct_sort_correct_with wfΣ hInj hNorm hComparison translated conversion
        _ _ _ _ (ih raw2 _ wf)) as [[sb|] [sortedB soundB]].
      * destruct soundB as [[B [[typedB erasedB] slots]]].
        exists (Some (T.tSort (Sort.sort_of_product sa sb))). split.
        -- unfold direct_product. eapply direct_bind_some; [exact sortedA|].
           rw relevant. eapply direct_bind_some; [|apply hasdef_ret].
           now rw trans_local_assumption erasedA in sortedB.
        -- apply sq. exists (tProd na sa sb A B), (tSort (Sort.sort_of_product sa sb)).
           split; [split; [split|reflexivity]|].
           ++ apply type_Prod; [now apply vass_s_intro|exact typedB].
           ++ cbn. now rw erasedA erasedB.
           ++ intros [|i]; cbn [direct_retained_slot retained_slot]; [|apply slots].
              now rw (direct_grade_spec _ _ rel).
      * exists None. split; [|exact I]. unfold direct_product.
        eapply direct_bind_some; [exact sortedA|]. rw relevant. apply direct_bind_none.
        now rw trans_local_assumption erasedA in sortedB.
    + exists None. split; [|exact I]. unfold direct_product.
      eapply direct_bind_some; [exact sortedA|]. rw relevant. apply hasdef_ret.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Definition recursive_slots (d : def sort term) :=
  retains_slots (trans d.(dtype)) d.(dtype).

Lemma graded_recursive_types_correct Γ inputs (wfΓ : wf_local Σ Γ)
    (correct : All (fun i : direct_recursive_input =>
       i.2.1 tt = infer i.1.(TB.dtype) (trans_local Γ)) inputs) :
  exists result, direct_recursive_types declarations universes (trans_local Γ) inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ ds, All2 direct_recursive_signature (direct_recursive_definitions inputs) ds *
        All (on_def_type (lift_typing1 (typing Σ)) Γ) ds * All recursive_slots ds ∥
    end.
Proof.
  induction correct as [|[raw [inferred body]] rest head tail ih].
  - exists (Some tt). split; [apply hasdef_ret|]. apply sq. exists []. split; [split|]; constructor.
  - cbn [direct_recursive_types]. cbn in head. rw head.
    destruct (direct_sort_correct_with wfΣ hInj hNorm hComparison translated conversion
      _ _ _ _ (static_retains_slots raw.(TB.dtype) Γ wfΓ)) as [[s|] [computed sound]].
    + destruct (eqb (relevance_of_sort s) raw.(TB.dname).(binder_relevance)) eqn:rel.
      * destruct ih as [result [executed spec]]. exists result. split.
        -- eapply direct_bind_some; [exact computed|]. now rw rel.
        -- destruct result; [|exact I]. destruct sound as [[A [[typed erased] kept]]].
           destruct spec as [[ds [[same types] slots]]]. apply eqb_eq in rel.
           apply sq. exists ({| dname := raw.(TB.dname); dtype := A;
             dsort := s; dbody := tRel 0; rarg := raw.(TB.rarg) |} :: ds).
           split; [split|]; constructor; try assumption.
           ++ apply box. split; [reflexivity|]. split; [symmetry; exact erased|reflexivity].
           ++ exact (recovered_assumption typed rel).
           ++ unfold recursive_slots. cbn [dtype]. now rw erased.
      * exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
        rw rel. apply hasdef_ret.
    + exists None. split; [now apply direct_bind_none|exact I].
Qed.
End Correctness.
