(* Distributed under the terms of the MIT license. *)
(** Runtime completeness under dependent binders. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICConversionBoundary
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping PCUICGlobalTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICProductChains.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckApplication TemplateDirectCheckCompleteness TemplateDirectGradedStatic.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique PCUICArityRaise
  PCUICComputationalNormalSound PCUICGlobalUsage.
From MetaRocq.SafeChecker Require Import TemplateDirectGradedProof TemplateDirectGraded
  TemplateDirectGradedAgreement TemplateDirectGradedLeaves TemplateCheckCompleteness TemplateRecovery.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require Import PCUICSubstitution PCUICFixArgumentRelevance PCUICCtxInst PCUICInduction.
From MetaRocq.SafeChecker Require Import TemplateDirectGradedDomains TemplateDirectGradedSort TemplateDirectGradedDataComplete TemplateDirectGradedProjection.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv.
From MetaRocq.PCUIC Require Import PCUICUsageReduction PCUICUsageFix PCUICLiftSubst.
From MetaRocq.SafeChecker Require Import TemplateDirectGradedRecursion TemplateDirectGradedFix
  TemplateRecursiveTyping TemplateAnnotationSearch TemplateBidirectional.
From MetaRocq.SafeChecker Require Import TemplateDirectGradedProofComplete TemplateDirectGradedCase TemplateDirectGradedCaseComplete TemplateCaseTyping.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp PCUICRenameTyp PCUICAnnotatedSpine PCUICUsageIota PCUICCases PCUICCaseInstantiation PCUICUnivSubst PCUICUnivSubstitutionConv.
Import ComputationalSoundness.

Section Runtime.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (settings : direct_complete_settings Σ).

Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation signatures := settings.(direct_complete_signatures).
Local Abbreviation backend := settings.(direct_complete_backend).
Local Abbreviation guard := settings.(direct_complete_guard).
Local Abbreviation sorts := settings.(direct_complete_sort).
Local Abbreviation instances := settings.(direct_complete_instance).
Local Abbreviation wfΣ := settings.(direct_complete_environment).
Local Abbreviation hInj := settings.(direct_complete_injectivity).
Local Abbreviation hNorm := settings.(direct_complete_normalization).
Local Abbreviation hComparison := settings.(direct_complete_comparison).
Local Abbreviation hHeads := (comparison_neutral_injectivity hComparison).
Local Abbreviation translated := settings.(direct_complete_translation).
Local Abbreviation conversion := settings.(direct_complete_conversion).
Definition infer_runtime :=
  @template_direct_runtime_guarded declarations (template_universes Σ)
    sorts instances signatures backend guard.


(** A reference or sort has a principal inferred type even if its
    assigned type is a variable, product or sort. *)
Definition principal_input t :=
  match t with tRel _ | tConst _ _ | tSort _ => true | _ => false end.

Definition code_input t :=
  match t with
  | tUp _ _ _ | tInd _ _ _ | tProd _ _ _ _ _ => true
  | _ => false
  end.

Definition field_input t :=
  proof_input t ||
  match annotated_input_type t with
  | Some (tSort _) => true
  | Some A => returns_data A
  | None =>
    match t with tConstruct _ _ _ _ => true | _ => principal_input t || code_input t end
  end.

Definition retained_domain A a :=
  field_input a || returns_data A || match A with tSort _ => true | _ => false end.

Lemma retained_lift n A a : retained_domain A a = true -> retained_domain (lift0 n A) a = true.
Proof.
  assert (same : forall k, returns_data (lift n k A) = returns_data A).
  { induction A; intros cutoff; cbn; try reflexivity; now apply IHA2. }
  unfold retained_domain, lift0. rw same.
  destruct A; cbn [lift]; trivial.
Qed.

Definition block_member (d : def sort term) (body_ok : bool) :=
  match rec_grade d with
  | MZero => true
  | MMany => retained_domain d.(dtype) d.(dbody) && body_ok
  end.

Fixpoint runtime_fragment (t : term) : bool :=
  match t with
  | tRel _ | tConst _ _ | tSort _ => true
  | tProd _ _ _ _ _ | tInd _ _ _ => true
  | tConstruct ind k _ args =>
    match runtime_constructor Σ ind k with
    | None => false
    | Some δ => check_spine δ (map (fun a => field_input a && runtime_fragment a) args)
    end
  | tProj _ _ _ _ c => runtime_fragment c
  | tCase ci p c brs =>
    match graded_case_mode ci with
    | MZero => true
    | MMany =>
      match runtime_case_parameters Σ ci.(ci_ind) with
      | None => false
      | Some δ =>
        check_spine δ (map (fun a => field_input a && runtime_fragment a) p.(pparams)) &&
        runtime_fragment c &&
        forallb (fun b => field_input b.(bbody) && runtime_fragment b.(bbody)) brs
      end
    end
  | tFix ds _ | tCoFix ds _ =>
    forallb (fun d => block_member d (runtime_fragment d.(dbody))) ds
  | tUp _ _ A => runtime_fragment A
  | tLambda _ _ sb A _ b =>
    if Sort.is_sprop sb then true else runtime_fragment b
  | tApp na _ sb A _ f a =>
    if Sort.is_sprop sb then true else runtime_fragment f &&
    match direct_grade na with
    | MZero => true
    | MMany => retained_domain A a && runtime_fragment a
    end
  | tLetIn na _ b A t _ =>
    match direct_grade na with
    | MZero => runtime_fragment t
    | MMany => retained_domain A b && runtime_fragment b && runtime_fragment t
    end
  | _ => false
  end.

Definition ready Γ t :=
  direct_inference_accepts Σ Γ t (infer_runtime (trans t) (trans_local Γ)).

Lemma ready_reference {Γ t A} :
  graded_typing Σ Γ MMany t A -> reference (trans t) = true -> ready Γ t.
Proof.
  intros ht ref.
  destruct (reference_complete wfΣ settings.(direct_complete_translation)
    sorts instances settings.(direct_complete_instances) guard ref ht eq_refl)
    as [B run].
  destruct (template_direct_infer_terms_complete settings ht.1).2 as [X [Y [s [spec ex]]]].
  exists X, Y, s. split; [exact spec|].
  unfold infer_runtime. revert ref ex run. generalize (trans t).
  intros raw. destruct raw; try discriminate; intros _ ex run;
    cbn [template_direct_infer_terms template_direct_runtime_guarded template_direct_infer] in *.
  - destruct (nth_error _ _) as [d|]; [|pose proof (direct_hasdef_unique _ _ _ run (hasdef_ret _ _)); discriminate].
    destruct (direct_grade _); [pose proof (direct_hasdef_unique _ _ _ run (hasdef_ret _ _)); discriminate|exact ex].
  - destruct (direct_runtime_constant _ _); [exact ex|pose proof (direct_hasdef_unique _ _ _ run (hasdef_ret _ _)); discriminate].
Qed.

Lemma ready_lambda {Γ na sa sb A B b T} :
  Σ ⨾ Γ ⊢ tLambda na sa sb A B b : T ->
  ready (Γ ,, vass na sa A) b -> ready Γ (tLambda na sa sb A B b).
Proof.
  intros ht body. destruct (annotated_lambda_parts ht) as [dom [cod tb]].
  destruct dom as [_ [s [ha [[eq rel]]]]]. cbn in eq, rel. subst s.
  unfold ready, infer_runtime in *. cbn [trans template_direct_runtime_guarded].
  pose proof (accepted := direct_lambda_accepts wfΣ hInj hHeads hNorm hComparison
    translated conversion Γ na A b B sa sb _
    (fun _ => @template_direct_runtime_guarded declarations (template_universes Σ)
      sorts instances signatures backend guard (trans b) (trans_local (Γ ,, vass na sa A)))
    ha cod tb rel (graded_static_complete settings ha) body).
  destruct accepted as [X [Y [r [spec run]]]].
  exists X, Y, r. split; [exact spec|].
  unfold retry_proof. eapply hasdef_bind; [exact run|apply hasdef_ret].
Qed.

Lemma static_argument {Γ t A} (ht : Σ ⨾ Γ ⊢ t : A) :
  direct_check_accepted Σ Γ t
    (@direct_check declarations (template_universes Σ) backend (trans_local Γ)
      (infer_static settings (trans t) (trans_local Γ))).
Proof.
  rw (typed_static_agreement settings ht).
  exact (direct_ready_at_accepted settings _ _ _ (template_direct_terms_ready settings ht)).
Qed.

Lemma ready_zero_let {Γ na s b A t B T} :
  Σ ⨾ Γ ⊢ tLetIn na s b A t B : T -> direct_grade na = MZero ->
  ready (Γ ,, vdef na s b A) t -> ready Γ (tLetIn na s b A t B).
Proof.
  intros ht zero body.
  destruct (inversion_tLetIn ht) as [st [[hb [sa [ha [[eq rel]]]]] [cod typed]]].
  cbn in eq, rel. subst sa. unfold ready, infer_runtime in *.
  cbn [trans template_direct_runtime_guarded]. rw zero.
  exact (direct_let_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    Γ na b A t B s st _ _ (fun _ => @template_direct_runtime_guarded declarations
      (template_universes Σ) sorts instances signatures backend guard (trans t)
      (trans_local (Γ ,, vdef na s b A))) ha hb cod typed rel
      (graded_static_complete settings ha) (static_argument hb) body).
Qed.


Definition argument Γ a :=
  @direct_mode_check declarations (template_universes Σ) backend (trans_local Γ)
    (fun _ => infer_static settings (trans a) (trans_local Γ))
    (fun _ => infer_runtime (trans a) (trans_local Γ)).

Lemma principal_run {Γ a A} (ha : Σ ⨾ Γ ⊢ a : A)
    (shape : principal_input a = true) (accepted : ready Γ a) :
  exists X, ∥ Σ ⨾ Γ ⊢ a : X ∥ /\
    infer_runtime (trans a) (trans_local Γ) ↦ Some (trans X).
Proof.
  destruct accepted as [Y [B [r [spec run]]]].
  destruct a; try discriminate; unfold infer_runtime in *;
    cbn [trans template_direct_runtime_guarded] in *.
  - rw /trans_local nth_error_map in run |- *.
    destruct (nth_error Γ n) as [d|] eqn:found;
      [|pose proof (direct_hasdef_unique _ _ _ run (hasdef_ret _ _)); discriminate].
    cbn [option_map] in run |- *. destruct (direct_grade _) in run |- *.
    + pose proof (direct_hasdef_unique _ _ _ run (hasdef_ret _ _)); discriminate.
    + exists (lift0 (S n) d.(decl_type)). split.
      * exact (sq (type_Rel Σ Γ n d (typing_wf_local ha) found)).
      * rw trans_lift. apply hasdef_ret.
  - match type of ha with | _ ⨾ _ ⊢ tSort ?u : _ => exists (tSort (Sort.super u)) end. split.
    + apply sq. apply type_Sort; [exact (typing_wf_local ha)|now apply (typing_sort_wf wfΣ ha)].
    + cbn [direct_graded_static_guarded template_direct_infer] in run |- *.
      destruct (sorts _); [apply hasdef_ret|].
      pose proof (direct_hasdef_unique _ _ _ run (hasdef_ret _ _)); discriminate.
  - destruct (inversion_tConst (wfΣ := wfΣ) ha) as [cb [local [decl inst]]].
    eexists. split.
    + exact (sq (type_Const Σ Γ _ _ _ local decl inst)).
    + destruct (direct_runtime_constant _ _) in run |- *.
      * exact (direct_constant_complete translated instances settings.(direct_complete_instances) _ _ _ decl inst).
      * pose proof (direct_hasdef_unique _ _ _ run (hasdef_ret _ _)); discriminate.
Qed.

(** A type code can be passed to a retained argument even if the
    inferred and expected universes differ. *)
Lemma sort_argument {Γ a s} (ha : Σ ⨾ Γ ⊢ a : tSort s) (accepted : ready Γ a) :
  direct_check_accepted Σ Γ a (argument Γ a MMany).
Proof.
  intros Y r ty sy.
  destruct accepted as [X [B [u [spec run]]]].
  assert (acc : direct_inference_accepts Σ Γ a (p_ret (Some (trans B)))).
  { exists X, B, u. split; [exact spec|apply hasdef_ret]. }
  destruct spec as [[[_ sb] _]].
  destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion
    Γ B Y u r sb sy) as [answer [compared _]].
  unfold argument. cbn [direct_mode_check].
  eapply direct_bind_some; [exact run|].
  eapply direct_bind_some; [exact compared|]. destruct answer; [apply hasdef_ret|].
  destruct (direct_sort_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    Γ a s _ ha acc) as [v [read [le wv]]].
  unfold check_runtime_sort. eapply direct_bind_some; [exact read|].
  exact (direct_check_raise_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    Γ (tSort v) Y _ r _ (type_Sort Σ Γ v (typing_wf_local ha) wv) sy
    (raise_sort Σ Γ _ _ v s (chain_nil _ _ _) (typing_unique wfΣ _ _ _ _ ha ty)
      (typing_wf_sort wfΣ ha) le) (hasdef_ret _ _)).
Qed.

(** The principal case uses exact inference. Proof and data types
    rule out proper arity lifts. A sort uses cumulative checking. *)
Lemma classify_retained {Γ a A} (ha : Σ ⨾ Γ ⊢ a : A) (data : retained_domain A a = true) :
  (principal_input a = true) +
  ((∑ D s, (Σ ⨾ Γ ⊢ a : D) × (Σ ⨾ Γ ⊢ D : tSort s) ×
    ((Sort.is_sprop s = true) + (returns_data D = true))) +
   (∑ r, Σ ⨾ Γ ⊢ a : tSort r)).
Proof.
  unfold retained_domain in data. destruct (field_input a || returns_data A) eqn:allowed.
  2: { destruct A; try discriminate. right. right. eexists. exact ha. }
  destruct (code_input a) eqn:code.
  { assert (sorted : ∑ s, Σ ⨾ Γ ⊢ a : tSort s).
    { destruct a; try discriminate.
      - destruct (inversion_tUp ha) as [body [wf le]].
        eexists. exact (type_Up Σ Γ _ _ _ body wf le).
      - destruct (inversion_tProd ha) as [dom cod]. eexists. exact (type_Prod Σ Γ _ _ _ _ _ dom cod).
      - destruct (inversion_tInd ha) as [md [id [hw [decl [inst spine]]]]].
        eexists. exact (type_Ind Σ Γ _ _ _ _ _ hw decl inst spine). }
    right. now right. }
  { destruct (field_input a) eqn:shape.
    - unfold field_input in shape. destruct (proof_input a) eqn:proof.
      + destruct (proof_input_typed wfΣ ha proof) as [D [u [hd [sd pr]]]].
        right. left. exists D, u. split; [exact hd|]. split; [exact sd|now left].
      + cbn [orb] in shape. destruct (annotated_input_type a) as [D|] eqn:known.
        * pose proof (hd := annotated_input_typed wfΣ ha known).
          destruct (annotated_typing_boundary (wfΣ := wfΣ) hd) as [u sd].
          destruct D; try discriminate;
            try solve [right; left; eexists _, _; split; [exact hd|]; split; [exact sd|now right]].
          right. right. eexists. exact hd.
        * destruct a; try discriminate; try solve [left; reflexivity].
          destruct (inversion_tConstruct (wfΣ := wfΣ) ha) as [md [id [cd [hw [decl [inst spine]]]]]].
          pose proof (hd := type_Construct Σ Γ _ _ _ _ _ _ _ hw decl inst spine).
          destruct (annotated_typing_boundary (wfΣ := wfΣ) hd) as [u sd].
          right. left. eexists _, _. split; [exact hd|]. split; [exact sd|right; reflexivity].
    - destruct (annotated_typing_boundary (wfΣ := wfΣ) ha) as [u sa].
      right. left. exists A, u. split; [exact ha|]. split; [exact sa|now right]. }
Qed.

Lemma retained_argument_complete {Γ a A} :
  Σ ⨾ Γ ⊢ a : A -> retained_domain A a = true -> ready Γ a ->
  direct_check_accepted Σ Γ a (argument Γ a MMany).
Proof.
  intros ha data accepted Y r ty sy.
  destruct (classify_retained ha data) as [shape|[[D [u [hd [sa kind]]]]|[l hl]]].
  all: clear data.
  3: { exact (sort_argument hl accepted Y r ty sy). }
  { destruct (principal_run ha shape accepted) as [X [[tx] run]].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) tx) as [u sx].
    destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion
      Γ X Y u r sx sy) as [answer [compared same]].
    assert (yes : answer = true)
      by (apply same; exact (sq (typing_unique wfΣ _ _ _ _ tx ty))).
    unfold argument. cbn [direct_mode_check].
    eapply direct_bind_some; [exact run|].
    eapply direct_bind_some; [exact compared|]. rw yes. apply hasdef_ret. }
  destruct accepted as [X [B [s [[[[tx sb] raised]] run]]]].
  assert (ch : Chain Σ Γ B D).
  { pose proof (raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ tx hd)) as lift.
    destruct kind as [proof|data].
    - exact (proof_raise_chain settings sb sa (or_intror proof) lift).
    - exact (raise_data_chain wfΣ hNorm hInj hComparison sb sa data lift). }
  pose proof (by' := chain_trans ch (typing_unique wfΣ _ _ _ _ hd ty)).
  destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion
    Γ B Y s r sb sy) as [answer [compared same]].
  assert (yes : answer = true) by (apply same; exact (sq by')).
  unfold argument. cbn [direct_mode_check].
  eapply direct_bind_some; [exact run|].
  eapply direct_bind_some; [exact compared|]. rw yes. apply hasdef_ret.
Qed.

Lemma ready_retained_let {Γ na s b A t B T} :
  Σ ⨾ Γ ⊢ tLetIn na s b A t B : T -> direct_grade na = MMany ->
  retained_domain A b = true -> ready Γ b ->
  ready (Γ ,, vdef na s b A) t -> ready Γ (tLetIn na s b A t B).
Proof.
  intros ht many data value body.
  destruct (inversion_tLetIn ht) as [st [[hb [sa [ha [[eq rel]]]]] [cod typed]]].
  cbn in eq, rel. subst sa. unfold ready, infer_runtime in *.
  cbn [trans template_direct_runtime_guarded]. rw many.
  exact (direct_let_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    Γ na b A t B s st _ _ (fun _ => @template_direct_runtime_guarded declarations
      (template_universes Σ) sorts instances signatures backend guard (trans t)
      (trans_local (Γ ,, vdef na s b A))) ha hb cod typed rel
      (graded_static_complete settings ha) (retained_argument_complete hb data value) body).
Qed.

(** Raw applications are flattened. Only the last application in a
    spine may take the proof fallback, so keep the stronger invariant
    that the spine succeeds before trying that fallback. *)
Definition input Γ x :=
  (x, @direct_mode_check declarations (template_universes Σ) backend Γ
    (fun _ => infer_static settings x Γ) (fun _ => infer_runtime x Γ)).

Definition prefix raw Γ :=
  match raw with
  | T.tApp f ((_ :: _) as args) =>
    if T.isApp f || direct_data_head f then infer_runtime raw Γ
    else @direct_runtime_spine declarations (template_universes Σ) backend Γ
      (map (input Γ) args) (infer_runtime f Γ)
  | _ => infer_runtime raw Γ
  end.

Definition prefix_ready Γ t :=
  direct_inference_accepts Σ Γ t (prefix (trans t) (trans_local Γ)).

Lemma finish_ordinary {Γ t} : prefix_ready Γ t -> ready Γ t.
Proof.
  intros [X [Y [r [spec run]]]]. exists X, Y, r. split; [exact spec|].
  revert run. generalize (trans t). intros raw. destruct raw; try exact (fun x => x).
  destruct args as [|a args]; [exact (fun x => x)|].
  cbn [prefix]. destruct (T.isApp raw) eqn:app; [exact (fun x => x)|].
  destruct (direct_data_head raw) eqn:data; [exact (fun x => x)|].
  intro run. unfold infer_runtime. cbn [template_direct_runtime_guarded]. rw app data.
  unfold retry_proof. eapply hasdef_bind; [exact run|apply hasdef_ret].
Qed.

(** A proof application may succeed only at the end of a flattened
    spine. No subsequent application can return to a relevant sort. *)
Definition proof_application t :=
  match t with tApp _ _ sb _ _ _ _ => Sort.is_sprop sb | _ => false end.

Definition spine_ready Γ t :=
  if proof_application t then ready Γ t else prefix_ready Γ t.

Lemma prefix_finish {Γ t} : spine_ready Γ t -> ready Γ t.
Proof.
  unfold spine_ready. destruct (proof_application t); [trivial|apply finish_ordinary].
Qed.

Lemma computational_prefix {Γ t A s} (ht : Σ ⨾ Γ ⊢ t : A)
    (sa : Σ ⨾ Γ ⊢ A : tSort s) (relevant : Sort.is_sprop s = false) :
    spine_ready Γ t -> prefix_ready Γ t.
Proof.
  unfold spine_ready. destruct (proof_application t) eqn:pr; [|trivial].
  destruct t; try discriminate.
  destruct (annotated_app_inversion ht) as [da [cod [hf ha]]].
  pose proof (principal := type_App Σ Γ _ _ _ _ _ _ _ da cod hf ha).
  pose proof (rel := chain_sort_relevance wfΣ hNorm hInj (typing_unique wfΣ _ _ _ _ principal ht)
    (substitution0 (wfΣ := wfΣ) cod ha) sa).
  cbn [proof_application] in pr. now rw (sprop_of_relevance _ _ rel) relevant in pr.
Qed.

Lemma ordinary_proof_form raw a
    (shape : application_shape raw)
    (ordinary : ordinary_template_head (application_head raw)) :
    proof_form (T.mkApps raw [a]) = true.
Proof.
  destruct raw; cbn [application_shape application_head ordinary_template_head] in shape, ordinary;
    try discriminate ordinary; try reflexivity.
  destruct shape as [canonical nonempty]. destruct args as [|first args]; [cbn in nonempty; lia|].
  rw (application_head_nonapp _ canonical) in ordinary.
  destruct raw; try reflexivity; discriminate.
Qed.

Lemma prefix_append Γ xs ys inferred :
  @direct_runtime_spine declarations (template_universes Σ) backend Γ (xs ++ ys) inferred =
  @direct_runtime_spine declarations (template_universes Σ) backend Γ ys
    (@direct_runtime_spine declarations (template_universes Σ) backend Γ xs inferred).
Proof. induction xs as [|[a check] xs ih] in inferred |- *; cbn; auto. Qed.

Lemma prefix_application Γ raw a
    (shape : application_shape raw)
    (ordinary : ordinary_template_head (application_head raw)) :
  prefix (T.mkApps raw [trans a]) (trans_local Γ) =
    @direct_runtime_apply declarations (template_universes Σ) backend (trans_local Γ)
      (trans a) (prefix raw (trans_local Γ)) (argument Γ a).
Proof.
  destruct raw; cbn [application_shape application_head ordinary_template_head] in shape, ordinary;
    try discriminate ordinary; try reflexivity.
  destruct shape as [canonical nonempty]. destruct args as [|first args]; [cbn in nonempty; lia|].
  rw (application_head_nonapp _ canonical) in ordinary.
  assert (data : direct_data_head raw = false) by (destruct raw; try reflexivity; discriminate).
  cbn [T.mkApps prefix]. rw canonical data map_app. cbn [orb].
  rw prefix_append. reflexivity.
Qed.

Lemma prefix_apply {Γ f na sa sb A B a}
    (hf : Σ ⨾ Γ ⊢ f : tProd na sa sb A B) (ha : Σ ⨾ Γ ⊢ a : A) :
  prefix_ready Γ f -> direct_check_accepted Σ Γ a (argument Γ a (direct_grade na)) ->
  prefix_ready Γ (tApp na sa sb A B f a).
Proof.
  intros [X [Y [s [[[[tx sy] raised]] run]]]] accept.
  pose proof (ordinary := typed_function_ordinary_head wfΣ hInj hHeads hNorm hf na sa sb A B hf).
  pose proof (to_prod := raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ tx hf)).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [sp hp].
  destruct (direct_product_view_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    Γ Y s na sa sb A B sp sy hp to_prod)
    as (na' & sa' & sb' & A' & B' & sH & head & [[sorted lift]]).
  pose proof (ann := raise_prod_annot wfΣ hNorm hInj sorted hp lift).
  assert (grade : direct_grade na' = direct_grade na).
  { unfold direct_grade. now rw (eq_binder_relevance ann) (eq_binder_mult ann). }
  destruct (raise_prod_inv wfΣ hNorm hInj sorted hp lift) as [dom cod].
  pose proof (ha' := chain_retype wfΣ dom ha).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ha') as [sA' sortedA'].
  destruct (inversion_tProd hp) as [da sbt].
  destruct (inversion_tProd sorted) as [_ sbt'].
  exists (B {0 := a}), (B' {0 := a}), sb'. split.
  - apply sq. exact ((type_App Σ Γ _ _ _ _ _ _ _ da sbt hf ha,
      substitution0 (wfΣ := wfΣ) sbt' ha'), cod a ha).
  - cbn [trans]. rw (prefix_application Γ _ a (erased_application_shape f) ordinary).
    unfold direct_runtime_apply. eapply direct_bind_some; [exact run|].
    eapply direct_bind_some; [exact head|]. cbv beta iota. rw grade.
    eapply direct_bind_some; [exact (accept A' _ ha' sortedA')|].
    rw trans_subst. apply hasdef_ret.
Qed.

Lemma ready_lift {Γ s s' t A} :
  Σ ⨾ Γ ⊢ tUp s s' t : A -> prefix_ready Γ t -> prefix_ready Γ (tUp s s' t).
Proof.
  intros ht [X [Y [r [[[[tx hy] raised]] run]]]].
  destruct (inversion_tUp ht) as [st [ws le]].
  exists (tSort s'), Y, r. split; [|exact run]. apply sq.
  split; [exact (type_Up Σ Γ _ _ _ st ws le, hy)|].
  exact (raise_up wfΣ settings.(direct_complete_normalization)
    settings.(direct_complete_injectivity) (typing_wf_local st) (typing_wf_sort wfΣ st)
    ws le (chain_nil _ _ _) (raise_chain_right Σ raised (typing_unique wfΣ _ _ _ _ tx st))).
Qed.

Definition check_input Γ x := (input (trans_local Γ) x).2.

Lemma static_slots Γ Δ args (typed : ctx_inst (typing Σ) Γ args Δ) :
  slots_ready (Σ := Σ) Γ (check_input Γ) (argument_grades MZero Δ) args.
Proof.
  induction typed as [|na s A a args Δ ha tail ih|na s b A args Δ tail ih].
  - exact I.
  - split.
    + exact (static_argument ha).
    + rw grades_subst_telescope in ih. now apply ih.
  - rw grades_subst_telescope in ih. now apply ih.
Qed.

Lemma prefix_inductive {Γ ind inst args A}
    (typed : Σ ⨾ Γ ⊢ tInd ind inst args : A) :
  prefix_ready Γ (tInd ind inst args).
Proof.
  destruct (inversion_tInd typed) as [md [id [hw [decl [consistent spine]]]]].
  pose proof (tind := type_Ind Σ Γ ind inst args md id hw decl consistent spine).
  pose proof (run := graded_inductive_complete wfΣ translated instances
    settings.(direct_complete_instances) Γ (check_input Γ) ind inst md id args hw decl
    consistent spine (static_slots _ _ _ spine)).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) tind) as [s sorted].
  eexists _, _, s. split; [exact (sq ((tind, sorted), raise_refl Σ Γ _))|].
  destruct args; exact run.
Qed.

Definition subterm_complete Γ t :=
  forall A, graded_typing Σ Γ MMany t A -> runtime_fragment t = true -> spine_ready Γ t.

Lemma runtime_slots Γ δ args
    (sub : All (subterm_complete Γ) args)
    (ok : check_spine δ (map (fun a => field_input a && runtime_fragment a) args) = true)
    (use : check_spine δ (map (fun a => runtime_usage Σ a (context_grades Γ)) args) = true) :
  slots_ready (Σ := Σ) Γ (check_input Γ) δ args.
Proof.
  induction sub as [|a args head _ ih] in δ, ok, use |- *;
    destruct δ as [|ρ δ]; try discriminate; [exact I|].
  cbn [check_spine map] in ok, use.
  apply Bool.andb_true_iff in ok as [oa os]. apply Bool.andb_true_iff in use as [ua us].
  split; [|exact (ih δ os us)].
  intros A s ha hs. destruct ρ.
  - exact (static_argument ha A s ha hs).
  - apply Bool.andb_true_iff in oa as [shape frag].
    assert (data : retained_domain A a = true) by (unfold retained_domain; now rw shape).
    exact (retained_argument_complete ha data (prefix_finish (head A (ha, ua) frag)) A s ha hs).
Qed.

Lemma prefix_projection {Γ p u args s c T}
    (typed : Σ ⨾ Γ ⊢ tProj p u args s c : T)
    (allowed : runtime_projection Σ p = true) (rec : subterm_complete Γ c)
    (use : runtime_usage Σ c (context_grades Γ) = true)
    (ok : runtime_fragment c = true) : prefix_ready Γ (tProj p u args s c).
Proof.
  destruct (inversion_tProj (wfΣ := wfΣ) typed)
    as [md [id [cd [pd [decl [inst [hc [count [pars [sorted eq]]]]]]]]]].
  pose proof (proj := type_Proj Σ Γ p c u md id cd pd args s decl inst hc count pars sorted eq).
  unfold prefix_ready. cbn [trans prefix]. unfold infer_runtime. cbn [template_direct_runtime_guarded].
  rw (direct_projection_allowed_eq wfΣ translated p md id cd (declared_projection_constructor' decl)) allowed.
  exact (direct_projection_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    Γ p u args s c md id cd pd _ decl hc proj sorted (prefix_finish (rec _ (hc, use) ok))).
Qed.

Definition block_inputs Γ ds : list direct_recursive_input :=
  map (fun d : TB.def T.term =>
    (d, ((fun _ : unit => infer_static settings d.(TB.dtype) (trans_local Γ)),
      (fun Ξ => (input Ξ d.(TB.dbody)).2 (direct_grade d.(TB.dname))))))
    (map template_erased_definition ds).

Lemma block_types Γ ds
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    :
  All2 (fun i d => direct_inference_accepts Σ Γ d.(dtype) (i.2.1 tt)) (block_inputs Γ ds) ds.
Proof.
  induction types as [|d ds ty _ ih]; [constructor|].
  constructor; [exact (graded_static_complete settings (recursive_declaration_type ty))|exact ih].
Qed.

Lemma block_bodies Γ Ξ ds
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds)
    (sub : All (fun d => subterm_complete (Γ ,,, Ξ) d.(dbody)) ds)
    (ok : forallb (fun d => block_member d (runtime_fragment d.(dbody))) ds = true)
    (used : forallb (fun d => usage Σ (context_grades (Γ ,,, Ξ)) (rec_grade d) d.(dbody)) ds = true) :
  All2 (fun i d => direct_check_accepted Σ (Γ ,,, Ξ) d.(dbody)
      (i.2.2 (trans_local (Γ ,,, Ξ)))) (block_inputs Γ ds) ds.
Proof.
  induction types as [|d ds ty _ ih] in bodies, sub, ok, used |- *; [constructor|].
  depelim bodies. depelim sub.
  cbn [forallb] in ok, used.
  apply Bool.andb_true_iff in ok as [head rest]. apply Bool.andb_true_iff in used as [use tail].
  constructor; [|now apply ih].
  unfold block_member in head.
  change (direct_check_accepted Σ (Γ ,,, Ξ) d.(dbody) (argument (Γ ,,, Ξ) d.(dbody) (direct_grade d.(dname)))).
  rw (direct_grade_spec _ _ (recursive_declaration_relevance ty)).
  change (direct_check_accepted Σ (Γ ,,, Ξ) d.(dbody) (argument (Γ ,,, Ξ) d.(dbody) (rec_grade d))).
  destruct (rec_grade d).
  - exact (static_argument (unlift_TermTyp o)).
  - apply Bool.andb_true_iff in head as [data frag].
    apply (retained_argument_complete (unlift_TermTyp o)).
    + now apply retained_lift.
    + apply prefix_finish. eapply s; [exact (unlift_TermTyp o, use)|exact frag].
Qed.

Lemma block_accepts Γ (co : bool) ds n d
    (local : wf_local Σ Γ)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds)
    (guarded : if co then cofix_guard Σ Γ ds /\ wf_cofixpoint Σ ds
               else fix_guard Σ Γ ds /\ wf_fixpoint Σ ds)
    (sel : nth_error ds n = Some d)
    (sub : All (fun x => subterm_complete (Γ ,,, fix_context ds) x.(dbody)) ds)
    (ok : forallb (fun x => block_member x (runtime_fragment x.(dbody))) ds = true)
    (slot : co || rec_guards ds = true)
    (entry : available (rec_grades ds) n = true)
    (used : recursive_bodies Σ (context_grades Γ) ds = true) :
  @direct_graded_recursive declarations (template_universes Σ) backend guard
    (trans_local Γ) co (block_inputs Γ ds) n ↦ Some (trans d.(dtype)).
Proof.
  assert (erased : direct_recursive_definitions (block_inputs Γ ds) =
    map template_erased_definition ds).
  { unfold direct_recursive_definitions, block_inputs. now rw map_map map_id. }
  assert (checks : direct_rec_allowed co (direct_recursive_definitions (block_inputs Γ ds)) n = true).
  { unfold direct_rec_allowed. rw erased (direct_rec_grades_sound Γ ds types) entry.
    destruct co; [reflexivity|]. exact (direct_rec_guards_complete Γ ds types slot). }
  unfold direct_graded_recursive. rw checks.
  refine (direct_recursive_accepts wfΣ hInj hHeads hNorm hComparison translated conversion
    guard settings.(direct_complete_guard_total) Γ co _ ds n d local erased types bodies
    guarded sel (block_types Γ ds types) (block_bodies Γ _ ds types bodies sub ok _)).
  unfold context_grades, app_context. rw map_app.
  unfold recursive_bodies in used. rw -grades_fix_context in used. exact used.
Qed.

Definition static_inputs Γ args :=
  map (fun a => (a, @direct_check declarations (template_universes Σ) backend
    (trans_local Γ) (infer_static settings a (trans_local Γ)))) (map trans args).

Lemma static_indices Γ args :
  All2 (fun a i => trans a = i.1 /\ direct_check_accepted Σ Γ a i.2) args (static_inputs Γ args).
Proof.
  induction args as [|a args ih]; constructor.
  - split; [reflexivity|]. intros A s ha hs.
    exact (static_argument ha A s ha hs).
  - exact ih.
Qed.

Definition branch_inputs mode brs : list direct_case_branch :=
  map (fun b => (b, fun Ξ => (input Ξ b.(T.bbody)).2 mode)) (map template_erased_branch brs).

Lemma case_branches Γ ci p md id k cds brs
    (typed : All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k cds brs)
    (sub : All (fun b => forall Ξ, subterm_complete Ξ b.(bbody)) brs)
    (ok : match graded_case_mode ci with
     | MZero => true
     | MMany => forallb (fun b => field_input b.(bbody) && runtime_fragment b.(bbody)) brs
     end = true)
    (use : graded_case_mode ci = MMany ->
      forallb (fun br => runtime_usage Σ br.(bbody) (context_grades br.(bcontext) ++ context_grades Γ)) brs = true) :
  All2 (fun br i => i.1 = template_erased_branch br /\
    direct_check_accepted Σ (Γ ,,, inst_case_branch_context p br) br.(bbody)
      (i.2 (trans_local (Γ ,,, inst_case_branch_context p br)))) brs (branch_inputs (graded_case_mode ci) brs).
Proof.
  induction typed as [k|k cd br cds brs [cache [_ [hb _]]] rest ih] in ok, use, sub |- *;
    [constructor|].
  rw case_branch_type_fst (case_branch_context_eq (p := p) cache) in hb.
  depelim sub. constructor.
  - split; [reflexivity|]. destruct (graded_case_mode ci).
    + exact (static_argument hb).
    + specialize (use eq_refl). apply Bool.andb_true_iff in use as [used _].
      rw !Bool.andb_true_iff in ok. destruct ok as [[shape frag] _].
      assert (data : forall A, retained_domain A br.(bbody) = true) by (unfold retained_domain; now rw shape).
      apply (retained_argument_complete hb (data _)). apply prefix_finish.
      eapply s; [split; [exact hb|]|exact frag].
      rw grades_app /inst_case_branch_context /inst_case_context grades_subst_context grades_instance.
      exact used.
  - apply ih; [exact sub| |].
    + destruct (graded_case_mode ci); [reflexivity|now apply Bool.andb_true_iff in ok as [_ ok]].
    + intro active. specialize (use active). now apply Bool.andb_true_iff in use as [_ use].
Qed.

Lemma prefix_case {Γ ci p c brs T}
    (ht : graded_typing Σ Γ MMany (tCase ci p c brs) T)
    (ok : runtime_fragment (tCase ci p c brs) = true)
    (pars : All (subterm_complete Γ) p.(pparams))
    (scrut : subterm_complete Γ c)
    (sub : All (fun b => forall Ξ, subterm_complete Ξ b.(bbody)) brs) :
    prefix_ready Γ (tCase ci p c brs).
Proof.
  destruct ht as [ty use].
  destruct (annotated_case_parts ty) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  assert (same : p.(psort) = ps) by (destruct hs; assumption). subst ps.
  pose proof (sorted := case_type_sorting (wfΣ := wfΣ) (p := p) hd hp hs hc).
  pose proof (tc := type_Case Σ Γ ci p c brs _ _ md id hd hp hc
    (case_side_conditions_c_of hs) (case_branch_typing_c_of hb) sorted).
  eexists _, _, _. split; [exact (sq ((tc, sorted), raise_refl Σ Γ _))|].
  cbn [runtime_fragment] in ok.
  refine (graded_case_accepts wfΣ hInj hHeads hNorm hComparison translated conversion instances
    settings.(direct_complete_instances) Γ ci p c brs md id (check_input Γ)
    (static_inputs Γ p.(pindices)) (fun Ξ => infer_static settings (trans p.(preturn)) Ξ)
    (argument Γ c (graded_case_mode ci)) (branch_inputs (graded_case_mode ci) brs)
    hd hs hp hc hb _ _ (static_indices Γ _) (graded_static_complete settings hp) _ _).
  all: assert (mode : graded_case_mode ci = result_mode MMany p.(psort))
    by (apply graded_case_mode_spec; destruct hs; assumption).
  all: cbn [usage at_grade runtime_usage runtime_usage_in] in use.
  all: rw (declared_case_parameters wfΣ hd) in use, ok.
  - intro active. rw active /result_mode in mode.
    destruct (Sort.is_sprop p.(psort)); [discriminate|].
    destruct id.(ind_relevance), (constructor_mode id); try discriminate. now split.
  - destruct (graded_case_mode ci).
    + destruct hs as [_ pred _ _ _ _ _ typed _ _ _ _].
      unfold ind_telescope in typed. rw subst_instance_app_ctx /app_context rev_app_distr in typed.
      destruct (ctx_inst_app_inv typed) as [parameters _].
      rw context_assumptions_rev context_assumptions_subst_instance
        (onNpars (on_declared_inductive (wfΣ := wfΣ) hd).1) -(proj1 pred)
        (firstn_app_left _ _ _ eq_refl) in parameters.
      pose proof (checked := static_slots Γ _ _ parameters).
      now rw rev_subst_instance argument_grades_instance in checked.
    + unfold result_mode in mode. destruct (Sort.is_sprop p.(psort)); [discriminate|].
      destruct id.(ind_relevance), (constructor_mode id); try discriminate.
      rw !Bool.andb_true_iff in use, ok.
      exact (runtime_slots Γ _ _ pars (proj1 (proj1 ok)) (proj1 (proj1 use))).
  - destruct (graded_case_mode ci).
    + exact (static_argument hc).
    + unfold result_mode in mode. destruct (Sort.is_sprop p.(psort)); [discriminate|].
      destruct id.(ind_relevance), (constructor_mode id); try discriminate.
      rw !Bool.andb_true_iff in use, ok.
      exact (retained_argument_complete hc ltac:(unfold retained_domain; now rw Bool.orb_true_r)
        (prefix_finish (scrut _ (hc, proj2 (proj1 use)) (proj2 (proj1 ok))))).
  - destruct hb as [_ typed]. refine (case_branches _ _ _ _ _ _ _ _ typed sub _ _).
    + destruct (graded_case_mode ci).
      * reflexivity.
      * destruct id.(ind_relevance), (constructor_mode id); try discriminate.
        now apply Bool.andb_true_iff in ok as [_ ok].
    + intro active. rw active /result_mode in mode.
      destruct (Sort.is_sprop p.(psort)); [discriminate|].
      destruct id.(ind_relevance), (constructor_mode id); try discriminate.
      now apply Bool.andb_true_iff in use as [_ use].
Qed.

Lemma fragment_prefix_complete {Γ t A} (ht : graded_typing Σ Γ MMany t A)
    (ok : runtime_fragment t = true) : spine_ready Γ t.
Proof.
  revert Γ t A ht ok. fix ih 2. intros Γ t A ht ok. destruct t; cbn [runtime_fragment] in ok; try discriminate;
    try solve [exact (ready_reference ht eq_refl)].
  - exact (template_direct_infer_terms_complete settings ht.1).2.
  - destruct (inversion_tUp ht.1) as [st _].
    apply (ready_lift ht.1). apply (computational_prefix st
      (type_Sort Σ Γ _ (typing_wf_local st) (typing_wf_sort wfΣ st))).
    + destruct s; reflexivity.
    + exact (ih Γ _ _ (st, ht.2) ok).
  - exact (graded_static_complete settings ht.1).
  - destruct (annotated_lambda_parts ht.1) as [dom [cod hb]].
    destruct (Sort.is_sprop sB) eqn:ns.
    + exact (proof_runtime_complete settings (annotated_lambda_principal_typing ht.1)
        (type_Prod Σ _ _ _ _ _ _ dom cod) ltac:(destruct sA, sB; try discriminate; reflexivity) eq_refl).
    + destruct ht as [ty use]. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
      rw ns in use. exact (ready_lambda ty (prefix_finish (ih _ _ _ (hb, use) ok))).
  - destruct (inversion_tLetIn ht.1) as [st [[hv [sa [_ [[eq rel]]]]] [_ hb]]].
    cbn in eq, rel. subst sa.
    destruct ht as [ty use]. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    apply Bool.andb_true_iff in use as [uv ub].
    destruct (direct_grade na) eqn:grade.
    + exact (ready_zero_let ty grade (prefix_finish (ih _ _ _ (hb, ub) ok))).
    + rw !Bool.andb_true_iff in ok. destruct ok as [[data b] body].
      rw -(direct_grade_spec _ _ rel) grade in uv.
      exact (ready_retained_let ty grade data (prefix_finish (ih _ _ _ (hv, uv) b))
        (prefix_finish (ih _ _ _ (hb, ub) body))).
  - destruct (annotated_app_inversion ht.1) as [dom [cod [hf ha]]].
    unfold spine_ready. cbn [proof_application]. destruct (Sort.is_sprop sB) eqn:ns.
    { apply (proof_runtime_complete settings (type_App Σ Γ _ _ _ _ _ _ _ dom cod hf ha)
        (substitution0 (wfΣ := wfΣ) cod ha) ns).
      exact (ordinary_proof_form _ _ (erased_application_shape _)
        (typed_function_ordinary_head wfΣ hInj hHeads hNorm hf _ _ _ _ _ hf)). }
    apply Bool.andb_true_iff in ok as [funok argok].
    destruct ht as [ty use]. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rw ns in use. apply Bool.andb_true_iff in use as [uf ua].
    pose proof (sorted := type_Prod Σ Γ _ _ _ _ _ dom cod).
    assert (relevant : Sort.is_sprop (Sort.sort_of_product sA sB) = false)
      by (destruct sA, sB; try discriminate; reflexivity).
    apply (prefix_apply hf ha (computational_prefix hf sorted relevant (ih _ _ _ (hf, uf) funok))).
    destruct dom as [_ [sa [_ [[eq rel]]]]]. cbn in eq, rel. subst sa.
    rw -(direct_grade_spec _ _ rel) in ua. destruct (direct_grade na).
    + exact (static_argument ha).
    + apply Bool.andb_true_iff in argok as [data argok].
      exact (retained_argument_complete ha data (prefix_finish (ih _ _ _ (ha, ua) argok))).
  - exact (prefix_inductive ht.1).
  - assert (sub : All (subterm_complete Γ) args).
    { clear ht ok. induction args as [|a args tail]; constructor; [exact (ih Γ a)|exact tail]. }
    destruct ht as [ty use].
    destruct (inversion_tConstruct (wfΣ := wfΣ) ty) as [md [id [cd [hw [decl [consistent spine]]]]]].
    cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rw (declared_runtime_constructor wfΣ decl) in ok, use.
    pose proof (accepted := runtime_slots _ _ _ sub ok use).
    pose proof (run := graded_constructor_complete wfΣ translated instances
      settings.(direct_complete_instances) Γ (check_input Γ) _ _ _ _ _ _ _ hw decl
      consistent spine accepted).
    pose proof (tc := type_Construct Σ Γ _ _ _ _ _ _ _ hw decl consistent spine).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) tc) as [s sorted].
    eexists _, _, s. split; [exact (sq ((tc, sorted), raise_refl Σ Γ _))|].
    destruct args; exact run.
  - refine (prefix_case ht ok _ (ih Γ _) _).
    + clear -ih. destruct p as [params idx s u ctx ret]. cbn. induction params as [|a l tail]; constructor; [exact (ih Γ a)|exact tail].
    + clear -ih. induction brs as [|b l tail]; constructor; [intro Ξ; exact (ih Ξ b.(bbody))|exact tail].
  - destruct ht as [ty use]. cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    apply Bool.andb_true_iff in use as [allowed used].
    exact (prefix_projection ty allowed (ih Γ _) used ok).
  - destruct ht as [ty use].
    destruct (inversion_tFix (wfΣ := wfΣ) ty)
      as [d [local [guarded [sel [types [bodies [wfblock obligations]]]]]]].
    cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    rw !Bool.andb_true_iff in use. destruct use as [[slots entry] used].
    pose proof (fixterm := type_Fix Σ Γ _ _ d local guarded sel types bodies wfblock obligations).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) fixterm) as [r sorted].
    eexists _, _, r. split; [exact (sq ((fixterm, sorted), raise_refl Σ Γ _))|].
    refine (block_accepts Γ false _ _ d local types bodies (conj guarded wfblock) sel _ ok slots entry used).
    clear -ih. generalize (Γ ,,, fix_context mfix). intro Ξ.
    induction mfix as [|def ds tail]; constructor; [exact (ih Ξ def.(dbody))|exact tail].
  - destruct ht as [ty use].
    destruct (inversion_tCoFix (wfΣ := wfΣ) ty)
      as [d [local [guarded [sel [types [bodies wfblock]]]]]].
    cbn [usage at_grade runtime_usage runtime_usage_in] in use.
    apply Bool.andb_true_iff in use as [entry used].
    pose proof (cofixterm := type_CoFix Σ Γ _ _ d local guarded sel types bodies wfblock).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) cofixterm) as [r sorted].
    eexists _, _, r. split; [exact (sq ((cofixterm, sorted), raise_refl Σ Γ _))|].
    refine (block_accepts Γ true _ _ d local types bodies (conj guarded wfblock) sel _ ok eq_refl entry used).
    clear -ih. generalize (Γ ,,, fix_context mfix). intro Ξ.
    induction mfix as [|def ds tail]; constructor; [exact (ih Ξ def.(dbody))|exact tail].
Qed.

Theorem runtime_fragment_complete {Γ t A} (ht : graded_typing Σ Γ MMany t A)
    (ok : runtime_fragment t = true) : ready Γ t.
Proof. exact (prefix_finish (fragment_prefix_complete ht ok)). Qed.
End Runtime.
