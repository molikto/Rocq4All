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
Definition direct_rec_grade (d : TB.def T.term) := direct_grade d.(TB.dname).

Definition direct_rec_guards (ds : TB.mfixpoint T.term) :=
  forallb (fun d => at_grade (direct_rec_grade d)
    (direct_retained_slot d.(TB.rarg) d.(TB.dtype))) ds.

Definition direct_rec_allowed (is_cofix : bool) ds n :=
  available (map direct_rec_grade ds) n && (is_cofix || direct_rec_guards ds).

Definition direct_graded_recursive declarations universes
    `{backend : template_split_driver declarations universes} guard Γ is_cofix inputs n :=
  if direct_rec_allowed is_cofix (direct_recursive_definitions inputs) n
  then direct_recursive declarations universes guard Γ is_cofix inputs n
  else p_ret None.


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

Lemma graded_recursive_bodies_correct Γ Ξ inputs ds
    (wfΞ : wf_local Σ (Γ ,,, Ξ))
    (same : All2 direct_recursive_signature (direct_recursive_definitions inputs) ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (slots : All recursive_slots ds)
    (correct : All (fun i => direct_check_at (Σ := Σ) (Γ ,,, Ξ)
      (direct_grade i.1.(TB.dname))
      i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  exists result, direct_recursive_bodies declarations universes (trans_local Γ) (trans_local Ξ) inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ out, ProofProduct
        (map template_erased_definition out = direct_recursive_definitions inputs)
        (All2 recursive_signature ds out *
          (All (on_def_type (lift_typing1 (typing Σ)) Γ) out *
           All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) out) *
          All recursive_slots out *
          (forallb (fun d => usage Σ (context_grades (Γ ,,, Ξ)) (rec_grade d) d.(dbody)) out = true)) ∥
    end.
Proof.
  induction inputs as [|[raw [inferred body]] rest ih] in ds, same, types, slots, correct |- *.
  - depelim same. exists (Some tt). split; [apply hasdef_ret|].
    apply sq. exists []. split; [reflexivity|]. repeat split; constructor.
  - depelim same. depelim types. depelim correct. depelim slots.
    destruct d as [[names [erased argument]]].
    pose proof (sorted := recursive_lifted_type wfΣ wfΞ o).
    destruct (d0 _ _ sorted)
      as [result [computed sound]].
    cbn [direct_recursive_bodies].
    assert (ctx : trans_local (Γ ,,, Ξ) = trans_local Ξ ++ trans_local Γ).
    { apply map_app. }
    rw ctx trans_lift in computed. rw trans_local_length erased.
    destruct result as [accepted|].
    + destruct (ih _ same types slots correct) as [result [executed spec]].
      exists result. split; [eapply direct_bind_some; eassumption|].
      destruct result; [|exact I]. destruct sound as [[b [[typed used] erasedb]]].
      destruct spec as [[out [erasedout [[[sameTypes [outTypes outBodies]] outSlots] outUsage]]]].
      apply sq. exists ({| dname := y.(dname); dtype := y.(dtype); dsort := y.(dsort);
        dbody := b; rarg := y.(rarg) |} :: out).
      split.
      * cbn [map direct_recursive_definitions]. rw erasedout.
        f_equal. unfold template_erased_definition. destruct raw; cbn in *.
        now rw -names -erased -argument erasedb.
      * split; [split; [split|constructor; assumption]|].
        -- constructor; [apply box; repeat split; reflexivity|exact sameTypes].
        -- split; constructor; try assumption.
           exact (recovered_body sorted (recursive_declaration_relevance o) typed).
        -- cbn [forallb]. apply andb_true_iff. split; [|exact outUsage].
           cbn [fst] in used. rw names (direct_grade_spec _ _ (recursive_declaration_relevance o)) in used.
           exact used.
    + exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_rec_grades_sound Γ ds
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds) :
    map direct_rec_grade (map template_erased_definition ds) = rec_grades ds.
Proof.
  induction types as [|d ds ok tail ih]; [reflexivity|].
  cbn [map]. rw ih. unfold rec_grades. cbn [map]. f_equal. exact (direct_grade_spec _ _ (recursive_declaration_relevance ok)).
Qed.

Lemma direct_rec_guards_sound Γ ds
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (slots : All recursive_slots ds) :
    direct_rec_guards (map template_erased_definition ds) = true -> rec_guards ds = true.
Proof.
  induction types as [|d ds ok tail ih] in slots |- *; [reflexivity|].
  depelim slots. unfold direct_rec_guards, rec_guards. cbn [forallb map].
  move/andP=> [hd rest]. apply andb_true_iff. split; [|now apply ih].
  change (at_grade (direct_grade d.(dname))
    (direct_retained_slot d.(rarg) (trans d.(dtype))) = true) in hd.
  rw (direct_grade_spec _ _ (recursive_declaration_relevance ok)) in hd.
  unfold rec_grade. destruct (runtime_grade d.(dname) d.(dsort)); [reflexivity|].
  apply r. exact hd.
Qed.

Theorem direct_graded_recursive_correct Γ is_cofix inputs n
    (wfΓ : wf_local Σ Γ)
    (types_correct : All (fun i : direct_recursive_input =>
      i.2.1 tt = infer i.1.(TB.dtype) (trans_local Γ)) inputs)
    (bodies_correct : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i => direct_check_at (Σ := Σ) (Γ ,,, Ξ) (direct_grade i.1.(TB.dname))
        i.1.(TB.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  direct_runtime_correct (Σ := Σ) Γ
    (if is_cofix then Ast.tCoFix (direct_recursive_definitions inputs) n
     else Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_graded_recursive declarations universes guard (trans_local Γ) is_cofix inputs n).
Proof.
  unfold direct_graded_recursive.
  destruct (direct_rec_allowed is_cofix (direct_recursive_definitions inputs) n) eqn:allowed;
    [|exists None; split; [apply hasdef_ret|exact I]].
  unfold direct_recursive.
  destruct (graded_recursive_types_correct _ _ wfΓ types_correct) as [[accepted|] [computed sound]].
  - destruct sound as [[ds [[same types] slots]]].
    pose proof (wfΞ := recursive_context_certificate wfΣ Γ ds types wfΓ).
    pose proof (ctx := direct_recursive_context _ _ same). rw ctx.
    destruct (graded_recursive_bodies_correct _ _ _ _ wfΞ same types slots (bodies_correct _ wfΞ))
      as [[checked|] [executed spec]].
    + destruct spec as [[out [erased [[[signature [outTypes outBodies]] outSlots] outUsage]]]].
      assert (body_types : All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
      { now rw -(recursive_signature_context _ _ signature). }
      destruct (guard is_cofix (trans_local Γ) (direct_recursive_definitions inputs)) eqn:guarded.
      * exists (option_map TemplateBasicAst.dtype (nth_error (direct_recursive_definitions inputs) n)).
        split.
        -- eapply direct_bind_some; [exact computed|].
           eapply direct_bind_some; [exact executed|]. try rw guarded; apply hasdef_ret.
        -- rw -erased nth_error_map.
           destruct (nth_error out n) as [d|] eqn:selected; [|exact I]. cbn [option_map].
           rw -erased in guarded.
           pose proof (valid := guard_sound is_cofix Γ out wfΓ outTypes body_types guarded).
           rw (recursive_signature_context _ _ signature) in outUsage.
           rw grades_app grades_fix_context in outUsage.
           unfold direct_rec_allowed in allowed. rw -erased (direct_rec_grades_sound Γ _ outTypes) in allowed.
           move/andP: allowed=> [available_d guards].
           unfold available, rec_grades in available_d. rw nth_error_map selected in available_d.
           assert (kept : rec_grade d = MMany).
           { cbn [option_map] in available_d. destruct (rec_grade d); [discriminate|reflexivity]. }
           destruct is_cofix.
           ++ destruct valid as [guarded' wellformed].
              apply sq. exists (tCoFix out n), d.(dtype). split; [split|reflexivity]; [|reflexivity].
              eapply graded_cofix; eauto.
           ++ destruct valid as [guarded' [wellformed [obligations]]].
              apply sq. exists (tFix out n), d.(dtype). split; [split|reflexivity]; [|reflexivity].
              eapply graded_fix; first [eassumption|solve [eauto]|idtac].
              intro. split; [exact kept|]. split; [|exact outUsage].
              exact (direct_rec_guards_sound Γ _ outTypes outSlots guards).
      * exists None. split; [|exact I].
        eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact executed|]. try rw guarded; apply hasdef_ret.
    + exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
      now apply direct_bind_none.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

End Correctness.
