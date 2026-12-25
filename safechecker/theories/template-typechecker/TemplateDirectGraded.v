(* Distributed under the terms of the MIT license. *)
(** Runtime inference on raw Template terms. Use the ordinary direct checker
    for static subterms and the same product exposure and conversion backend
    for computational applications. No annotated source term is required. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionChain PCUICUsage PCUICUsageTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse PCUICProductChains.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionBackend
  TemplateConversionEnvironmentModel TemplateConversionSimulations TemplateDirectConversionModel TemplateDirectCheck TemplateDirectGradedStatic
  TemplateDirectCheckEliminations TemplateDirectGradedSort TemplateDirectGradedProof TemplateDirectGradedProjection TemplateDirectGradedCase TemplateDirectGradedFix.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionContexts TemplateConversionSimulation.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

From MetaRocq.SafeChecker Require Export TemplateDirectGradedArguments.

Lemma direct_local_grade {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    Γ n d (wfΓ : wf_local Σ Γ) (found : nth_error Γ n = Some d) :
  direct_grade (trans_decl d).(TB.decl_name) = declaration_grade d.
Proof.
  pose proof (typed := All_local_env_nth_error wfΓ found).
  destruct typed as [_ [s [_ [[same rel]]]]].
  cbn in same, rel. subst s. now apply direct_grade_spec.
Qed.

Local Notation "'let*' x ':=' p 'in' q" :=
  (direct_bind p (fun x => q)) (at level 10, x pattern, p at level 100, q at level 200).

Definition direct_runtime_constant declarations kn :=
  match template_lookup declarations kn with
  | Some (E.ConstantDecl cb) =>
      match cb.(E.cst_mult), cb.(E.cst_relevance), cb.(E.cst_body) with
      | MMany, Relevant, Some _ => true
      | _, _, _ => false
      end
  | _ => false
  end.

Section Algorithm.
Context (declarations : E.global_declarations) (universes : template_universe_comparison)
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool).
Context `{signatures : direct_signature_backend declarations}.
Context `{backend : template_split_driver declarations universes}.

(** A retained term must check without inserting a computational arity
    lift. Static arguments use the original cumulative check. Thunks
    prevent eager extraction from running the unused inference. *)
Definition direct_mode_check Γ (static runtime : unit -> partial (option T.term))
    (ρ : mult) (A : T.term) : partial (option unit) :=
  match ρ with
  | MZero => direct_check declarations universes Γ (static tt) A
  | MMany =>
    let* B := runtime tt in
    let* equal := infer_template_backend_conversion declarations universes Γ B A in
    if equal then p_ret (Some tt) else check_runtime_sort declarations universes Γ B A
  end.

Definition direct_runtime_apply Γ a (function_type : partial (option T.term))
    (argument : mult -> T.term -> partial (option unit)) : partial (option T.term) :=
  let* F := function_type in
  let* H := direct_product_view declarations universes Γ F in
  match H with
  | T.tProd na A B =>
      let* _ := argument (direct_grade na) A in
      p_ret (Some (TemplateSyntaxSharing.shared_subst0 [a] B))
  | _ => p_ret None
  end.

Fixpoint direct_runtime_spine Γ
    (arguments : list (T.term * (mult -> T.term -> partial (option unit))))
    (function_type : partial (option T.term)) : partial (option T.term) :=
  match arguments with
  | [] => function_type
  | (a, check) :: rest =>
      direct_runtime_spine Γ rest (direct_runtime_apply Γ a function_type check)
  end.

Context (guard : bool -> E.context -> TB.mfixpoint T.term -> bool).

Local Abbreviation static :=
  (direct_graded_static_guarded declarations universes valid_sort valid_instance guard).

Fixpoint template_direct_runtime_guarded (raw : T.term) (Γ : E.context) : partial (option T.term) :=
  match raw with
  | T.tRel n =>
    match nth_error Γ n with
    | Some d =>
      match direct_grade d.(TB.decl_name) with
      | MMany => p_ret (Some (TemplateSyntaxSharing.shared_lift0 (S n) d.(TB.decl_type)))
      | MZero => p_ret None
      end
    | None => p_ret None
    end
  | T.tSort _ | T.tProd _ _ _ => static raw Γ
  | T.tLambda na A b =>
    retry_proof declarations universes static Γ raw
      (direct_lambda declarations universes Γ na A (static A Γ)
        (fun _ => template_direct_runtime_guarded b (E.vass na A :: Γ)))
  | T.tLetIn na b A t =>
    direct_let declarations universes Γ na b A (static A Γ)
      (direct_mode_check Γ (fun _ => static b Γ) (fun _ => template_direct_runtime_guarded b Γ)
        (direct_grade na))
      (fun _ => template_direct_runtime_guarded t (E.vdef na b A :: Γ))
  | T.tApp f (a :: args) =>
    if T.isApp f then p_ret None else
    let inputs := map (fun x => (x, direct_mode_check Γ (fun _ => static x Γ)
      (fun _ => template_direct_runtime_guarded x Γ))) (a :: args) in
    if direct_data_head f then direct_graded_data declarations valid_instance f inputs
    else retry_proof declarations universes static Γ raw
      (direct_runtime_spine Γ inputs (template_direct_runtime_guarded f Γ))
  | T.tInd _ _ | T.tConstruct _ _ _ =>
      direct_graded_data declarations valid_instance raw []
  | T.tCase ci p c branches =>
    direct_graded_case declarations universes valid_instance Γ ci p c
      (map (fun a => (a, direct_mode_check Γ (fun _ => static a Γ)
        (fun _ => template_direct_runtime_guarded a Γ))) p.(T.pparams))
      (match p.(T.pinvert) with
       | Some indices => map (fun a => (a, direct_check declarations universes Γ
           (static a Γ))) indices
       | None => [] end)
      (fun Ξ => static p.(T.preturn) Ξ)
      (direct_mode_check Γ (fun _ => static c Γ)
        (fun _ => template_direct_runtime_guarded c Γ) (graded_case_mode ci))
      (map (fun b => (b, fun Ξ => direct_mode_check Ξ (fun _ => static b.(T.bbody) Ξ)
        (fun _ => template_direct_runtime_guarded b.(T.bbody) Ξ) (graded_case_mode ci))) branches)
  | T.tProj p c =>
    if direct_projection_allowed declarations p then
      direct_projection declarations universes Γ p c (template_direct_runtime_guarded c Γ)
    else p_ret None
  | T.tConst kn u =>
    if direct_runtime_constant declarations kn then direct_constant declarations valid_instance kn u
    else p_ret None
  | T.tFix ds n =>
    direct_graded_recursive declarations universes guard Γ false
      (map (fun d => (d, ((fun _ : unit => static d.(TB.dtype) Γ),
        (fun Ξ => direct_mode_check Ξ (fun _ => static d.(TB.dbody) Ξ)
          (fun _ => template_direct_runtime_guarded d.(TB.dbody) Ξ) (direct_grade d.(TB.dname)))))) ds) n
  | T.tCoFix ds n =>
    direct_graded_recursive declarations universes guard Γ true
      (map (fun d => (d, ((fun _ : unit => static d.(TB.dtype) Γ),
        (fun Ξ => direct_mode_check Ξ (fun _ => static d.(TB.dbody) Ξ)
          (fun _ => template_direct_runtime_guarded d.(TB.dbody) Ξ) (direct_grade d.(TB.dname)))))) ds) n
  | _ => p_ret None
  end.
End Algorithm.

Definition template_direct_runtime declarations universes valid_sort valid_instance
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_driver declarations universes} :=
  template_direct_runtime_guarded declarations universes valid_sort valid_instance (fun _ _ _ => false).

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

Lemma direct_runtime_constant_sound kn :
  direct_runtime_constant declarations kn = true -> runtime_constant Σ kn = true.
Proof.
  unfold direct_runtime_constant, runtime_constant, lookup_env.
  destruct (template_lookup declarations kn) as [[raw|]|] eqn:found; try discriminate.
  destruct (direct_global_lookup translated kn (E.ConstantDecl raw) found)
    as [[cb|md] [declared erased]].
  - rw declared. cbn [trans_global_decl] in erased. injection erased as <-.
    destruct cb as [A [b|] univs relevance grade quot height abbrev opaque]; reflexivity || trivial.
  - cbn [trans_global_decl] in erased. destruct (trans_minductive_body kn md); discriminate.
Qed.

Lemma direct_mode_check_correct Γ raw static runtime
    (hs : direct_inference_correct (Σ := Σ) Γ raw (static tt))
    (hr : direct_runtime_correct (Σ := Σ) Γ raw (runtime tt)) :
  direct_mode_contract (Σ := Σ) Γ raw
    (direct_mode_check declarations universes (trans_local Γ) static runtime).
Proof.
  intros [|] A s sorted.
  - destruct (direct_check_correct wfΣ hInj hNorm hComparison translated conversion
      Γ raw _ A s sorted hs) as [[[]|] [run spec]].
    + exists (Some tt). split; [exact run|].
      destruct spec as [[t [typed erased]]].
      apply sq. exists t. split; [now apply graded_static|exact erased].
    + exists None. split; [exact run|exact I].
  - destruct hr as [[B|] [computed spec]].
    + destruct spec as [[t [X [[[typed used] erased] erasedX]]]]. subst B.
      destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [r sortedX].
      destruct (@direct_model_types_total cf gc pc pst Σ declarations backend conversion
        Γ X A r s sortedX sorted) as [answer [compared same]].
      destruct answer.
      * exists (Some tt). split.
        -- cbn [direct_mode_check]. eapply direct_bind_some; [exact computed|].
           eapply direct_bind_some; [exact compared|apply hasdef_ret].
        -- destruct (proj1 same eq_refl) as [chain].
           apply sq. exists t. split; [split; [exact (chain_retype wfΣ chain typed)|exact used]|exact erased].
      * destruct (check_runtime_sort_correct wfΣ hInj hNorm hComparison translated conversion
          (t := t) (X := X) (typed, used) sorted) as [r' [run ok]].
        exists r'. split.
        -- cbn [direct_mode_check]. eapply direct_bind_some; [exact computed|].
           eapply direct_bind_some; [exact compared|exact run].
        -- now subst raw.
    + exists None. split; [apply direct_bind_none; exact computed|exact I].
Qed.

Lemma direct_mode_check_at_correct Γ raw static runtime σ
    (hs : direct_inference_correct (Σ := Σ) Γ raw (static tt))
    (hr : direct_runtime_correct (Σ := Σ) Γ raw (runtime tt)) :
  direct_check_at (Σ := Σ) Γ σ raw
    (direct_mode_check declarations universes (trans_local Γ) static runtime σ).
Proof. exact (direct_mode_check_correct Γ raw static runtime hs hr σ). Qed.

Lemma runtime_product_correct Γ na rawA rawB domain codomain
    (domain_correct : direct_inference_correct (Σ := Σ) Γ rawA domain)
    (codomain_correct : forall sa A,
      Σ ⨾ Γ ⊢ A : tSort sa -> trans A = rawA ->
      isSortRel sa na.(binder_relevance) ->
      direct_inference_correct (Σ := Σ) (Γ ,, vass na sa A) rawB (codomain tt)) :
  direct_runtime_correct (Σ := Σ) Γ (T.tProd na rawA rawB)
    (direct_product declarations universes (trans_local Γ) na rawA domain codomain).
Proof.
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ domain_correct) as [[sa|] [sortedA soundA]].
  - destruct soundA as [[A [typedA erasedA]]].
    destruct (eqb (relevance_of_sort sa) na.(binder_relevance)) eqn:relevant.
    + pose proof (rel := eqb_eq _ _ relevant).
      destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ (codomain_correct sa A typedA erasedA rel))
        as [[sb|] [sortedB soundB]].
      * destruct soundB as [[B [typedB erasedB]]].
        exists (Some (T.tSort (Sort.sort_of_product sa sb))). split.
        -- unfold direct_product. eapply direct_bind_some; [exact sortedA|].
           rw relevant. eapply direct_bind_some; [|apply hasdef_ret].
           now rw trans_local_assumption erasedA in sortedB.
        -- apply sq. exists (tProd na sa sb A B), (tSort (Sort.sort_of_product sa sb)).
           split; [split|]; try now cbn; rw ?erasedA ?erasedB.
           split; [|reflexivity].
           apply type_Prod; [|exact typedB].
           split; [exact tt|]. exists sa. split; [exact typedA|].
           constructor; split; [reflexivity|exact rel].
      * exists None. split; [|exact I].
        unfold direct_product. eapply direct_bind_some; [exact sortedA|].
        rw relevant. apply direct_bind_none.
        now rw trans_local_assumption erasedA in sortedB.
    + exists None. split; [|exact I]. unfold direct_product.
      eapply direct_bind_some; [exact sortedA|]. rw relevant. apply hasdef_ret.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

(** The inferred body type is already sorted by the typing boundary. Its
    sort is used only by the proof, so neither binder needs a runtime query
    for it. *)
Lemma runtime_lambda_correct Γ na rawA rawb domain body
    (domain_correct : direct_inference_correct (Σ := Σ) Γ rawA domain)
    (body_correct : forall sa A,
      Σ ⨾ Γ ⊢ A : tSort sa -> trans A = rawA ->
      isSortRel sa na.(binder_relevance) ->
      direct_runtime_correct (Σ := Σ) (Γ ,, vass na sa A) rawb (body tt)) :
  direct_runtime_correct (Σ := Σ) Γ (T.tLambda na rawA rawb)
    (direct_lambda declarations universes (trans_local Γ) na rawA domain body).
Proof.
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ domain_correct) as [[sa|] [sortedA soundA]].
  - destruct soundA as [[A [typedA erasedA]]].
    destruct (eqb (relevance_of_sort sa) na.(binder_relevance)) eqn:relevant.
    + pose proof (rel := eqb_eq _ _ relevant).
      destruct (body_correct sa A typedA erasedA rel) as [[rawB|] [inferred soundb]].
      * destruct soundb as [[b [B [[[typedb usedb] erasedb] erasedB]]]].
        destruct (annotated_typing_boundary (wfΣ := wfΣ) typedb) as [sb sortedB].
        exists (Some (T.tProd na rawA rawB)). split.
        -- unfold direct_lambda. eapply direct_bind_some; [exact sortedA|].
           rw relevant. eapply direct_bind_some; [exact inferred|apply hasdef_ret].
        -- apply sq. exists (tLambda na sa sb A B b), (tProd na sa sb A B).
           split; [split|]; try now cbn; rw ?erasedA ?erasedb ?erasedB.
           apply graded_lambda; [|exact sortedB|].
           2: { unfold result_mode. destruct (Sort.is_sprop sb);
                  [now apply graded_static|now split]. }
           split; [exact tt|]. exists sa. split; [exact typedA|].
           constructor; split; [reflexivity|exact rel].
      * exists None. split; [|exact I]. unfold direct_lambda.
        eapply direct_bind_some; [exact sortedA|]. rw relevant.
        now apply direct_bind_none.
    + exists None. split; [|exact I]. unfold direct_lambda.
      eapply direct_bind_some; [exact sortedA|]. rw relevant. apply hasdef_ret.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma runtime_let_correct Γ na rawb rawA rawt declared_type bound body
    (type_correct : direct_inference_correct (Σ := Σ) Γ rawA declared_type)
    (bound_correct : direct_mode_contract (Σ := Σ) Γ rawb bound)
    (body_correct : forall s b A,
      Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ b : A ->
      trans A = rawA -> trans b = rawb -> isSortRel s na.(binder_relevance) ->
      direct_runtime_correct (Σ := Σ) (Γ ,, vdef na s b A) rawt (body tt)) :
  direct_runtime_correct (Σ := Σ) Γ (T.tLetIn na rawb rawA rawt)
    (direct_let declarations universes (trans_local Γ) na rawb rawA declared_type (bound (direct_grade na)) body).
Proof.
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ type_correct) as [[s|] [sortedA soundA]].
  - destruct soundA as [[A [typedA erasedA]]].
    destruct (eqb (relevance_of_sort s) na.(binder_relevance)) eqn:relevant.
    + pose proof (rel := eqb_eq _ _ relevant).
      destruct (bound_correct (direct_grade na) _ _ typedA)
        as [[[]|] [checked soundb]].
      * destruct soundb as [[b [[typedb usedb] erasedb]]].
        destruct (body_correct s b A typedA typedb erasedA erasedb rel)
          as [[rawB|] [inferred soundt]].
        -- destruct soundt as [[t [B [[[typedt usedt] erasedt] erasedB]]]].
           destruct (annotated_typing_boundary (wfΣ := wfΣ) typedt) as [sb sortedB].
           exists (Some (T.subst0 [rawb] rawB)). split.
           ++ unfold direct_let. eapply direct_bind_some; [exact sortedA|].
              rw relevant -erasedA. eapply direct_bind_some; [exact checked|].
              eapply direct_bind_some; [exact inferred|apply hasdef_ret].
           ++ apply sq. exists (tLetIn na s b A t B), (subst0 [b] B).
              split; [split|].
              ** rw (direct_grade_spec na s rel) in usedb.
                 eapply graded_let; [|exact usedb|exact sortedB|now split].
                 split; [exact typedb|]. exists s. split; [exact typedA|].
                 constructor; split; [reflexivity|exact rel].
              ** cbn [trans]. now rw erasedb erasedA erasedt.
              ** rw trans_subst. cbn. now rw erasedb erasedB.
        -- exists None. split; [|exact I]. unfold direct_let.
           eapply direct_bind_some; [exact sortedA|]. rw relevant -erasedA.
           eapply direct_bind_some; [exact checked|]. now apply direct_bind_none.
      * exists None. split; [|exact I]. unfold direct_let.
        eapply direct_bind_some; [exact sortedA|]. rw relevant -erasedA.
        now apply direct_bind_none.
    + exists None. split; [|exact I]. unfold direct_let.
      eapply direct_bind_some; [exact sortedA|]. rw relevant. apply hasdef_ret.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

(** Product exposure supplies the binder grade and dependent codomain
    together. The type used for the next argument substitutes the raw
    argument even when the current slot is erased. *)
Lemma runtime_apply_correct Γ rawf rawa function_type argument
    (function_correct : direct_runtime_correct (Σ := Σ) Γ rawf function_type)
    (argument_correct : direct_mode_contract (Σ := Σ) Γ rawa argument) :
  direct_runtime_correct (Σ := Σ) Γ (T.mkApps rawf [rawa])
    (direct_runtime_apply declarations universes (trans_local Γ) rawa function_type argument).
Proof.
  unfold direct_runtime_correct, direct_runtime_apply.
  destruct function_correct as [[F|] [computed sound]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct sound as [[f [X [[[typed used] erased] type_erased]]]]. subst F rawf.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sx sortedX].
  destruct (direct_product_view_total wfΣ hInj hNorm hComparison translated conversion _ _ _ sortedX)
    as [H [exposed [[typedH converted]]]].
  destruct (trans H) eqn:shape;
    try solve [exists None; split; [eapply direct_bind_some; [exact computed|];
      eapply direct_bind_some; [exact exposed|apply hasdef_ret]|exact I]].
  destruct (template_trans_product_inv _ _ _ _ shape)
    as [sa [sb [A [B [[shapeH erasedA] erasedB]]]]].
  assert (typedf : typing Σ Γ f (tProd na sa sb A B)).
  { rw -shapeH. eapply (typing_source_surface_core wfΣ hInj hNorm); [|exact typedH].
    eapply type_Conv; [exact typed|exact typedH|exact converted]. }
  destruct (source_surface_core_typing_sort wfΣ hInj hNorm typedH) as [sc typedC].
  rw shapeH in typedC.
  destruct (inversion_tProd typedC) as [domain sortedB].
  destruct (argument_correct (direct_grade na) A sa (vass_s_sorted domain))
    as [[[]|] [checked sounda]].
  - destruct sounda as [[a [[typeda useda] eraseda]]].
    exists (Some (T.subst0 [rawa] (trans B))). split.
    + eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact exposed|]. rw -erasedA -erasedB.
      eapply direct_bind_some; [exact checked|apply hasdef_ret].
    + apply sq. exists (tApp na sa sb A B f a), (subst0 [a] B).
      split; [split|].
      * rw (direct_grade_spec na sa (vass_s_rel domain)) in useda.
        apply graded_app; [exact domain|exact sortedB| |];
          unfold result_mode; destruct (Sort.is_sprop sb);
          [now apply graded_static|now split|now apply graded_static|now split].
      * cbn [trans]. now rw eraseda.
      * rw trans_subst. cbn. now rw eraseda.
  - exists None. split; [|exact I].
    eapply direct_bind_some; [exact computed|].
    eapply direct_bind_some; [exact exposed|]. rw -erasedA.
    now apply direct_bind_none.
Qed.

Lemma runtime_spine_correct Γ rawf arguments function_type
    (function_correct : direct_runtime_correct (Σ := Σ) Γ rawf function_type)
    (arguments_correct : All (fun a => direct_mode_contract (Σ := Σ) Γ a.1 a.2) arguments) :
  direct_runtime_correct (Σ := Σ) Γ (T.mkApps rawf (map fst arguments))
    (direct_runtime_spine declarations universes (trans_local Γ) arguments function_type).
Proof.
  induction arguments as [|[a inferred] rest ih] in rawf, function_type,
      function_correct, arguments_correct |- *.
  - exact function_correct.
  - depelim arguments_correct. cbn [direct_runtime_spine map fst snd] in *.
    rw -(AstUtils.mkApps_app rawf [a] (map fst rest)).
    apply ih; [now apply runtime_apply_correct|assumption].
Qed.
Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Lemma runtime_constant_correct Γ kn inst (wfΓ : wf_local Σ Γ)
    (ok : direct_runtime_constant declarations kn = true) :
  direct_runtime_correct (Σ := Σ) Γ (T.tConst kn inst)
    (direct_constant declarations valid_instance kn inst).
Proof.
  unfold direct_constant.
  destruct (template_lookup declarations kn) as [[raw|raw]|] eqn:found.
  - destruct (direct_global_lookup translated kn (E.ConstantDecl raw) found)
      as [[cb|md] [declared erased]].
    + cbn [trans_global_decl] in erased.
      injection erased as <-.
      cbn [trans_constant_body E.cst_universes E.cst_type].
      destruct (valid_instance cb.(cst_universes) inst) eqn:valid.
      * eexists (Some _). split; [apply hasdef_ret|]. apply sq.
        exists (tConst kn inst), (subst_instance inst cb.(cst_type)).
        split; [split; [|reflexivity]|apply trans_subst_instance].
        split; [|exact (direct_runtime_constant_sound kn ok)].
        eapply type_Const; [exact wfΓ| |now apply (proj1 (valid_instance_spec _ _))].
        apply declared_constant_from_gen. exact declared.
      * exists None. split; [apply hasdef_ret|exact I].
    + cbn [trans_global_decl] in erased.
      destruct (trans_minductive_body kn md); discriminate.
  - exists None. split; [apply hasdef_ret|exact I].
  - exists None. split; [apply hasdef_ret|exact I].
Qed.



Section Guarded.
Context (guard : bool -> E.context -> TB.mfixpoint T.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).

Local Abbreviation static :=
  (direct_graded_static_guarded declarations universes valid_sort valid_instance guard).
Local Abbreviation runtime :=
  (template_direct_runtime_guarded declarations universes valid_sort valid_instance guard).

Local Lemma static_correct raw Γ (wfΓ : wf_local Σ Γ) :
  direct_inference_correct (Σ := Σ) Γ raw (static raw (trans_local Γ)).
Proof.
  exact (direct_graded_static_guarded_correct wfΣ hInj hNorm hComparison translated conversion
    valid_sort valid_instance valid_sort_spec valid_instance_spec guard guard_sound raw Γ wfΓ).
Qed.

Theorem template_direct_runtime_guarded_correct raw : forall Γ,
    wf_local Σ Γ ->
    direct_runtime_correct (Σ := Σ) Γ raw (runtime raw (trans_local Γ)).
Proof.
  pose proof (data := direct_graded_data_correct wfΣ translated valid_instance valid_instance_spec).
  revert raw. fix ih 1. intros raw Γ wfΓ. destruct raw;
    cbn [template_direct_runtime_guarded];
    try solve [exists None; split; [apply hasdef_ret|exact I]];
    try solve [
      match goal with |- direct_runtime_correct _ ?subject (direct_graded_recursive _ _ _ _ ?kind ?inputs _) =>
        assert (same : subject = (if kind then T.tCoFix (direct_recursive_definitions inputs) idx
          else T.tFix (direct_recursive_definitions inputs) idx))
          by (unfold direct_recursive_definitions; now rw map_map map_id);
        rw {1}same
      end;
      apply (direct_graded_recursive_correct wfΣ hInj hNorm hComparison translated conversion
        valid_sort valid_instance valid_sort_spec valid_instance_spec guard guard_sound);
        [exact wfΓ
        |apply All_map; clear same; induction mfix as [|d ds tail]; constructor; [reflexivity|exact tail]
        |intros Ξ wfΞ; apply All_map; clear same; induction mfix as [|d ds tail]; constructor; [|exact tail];
         apply direct_mode_check_at_correct; [now apply static_correct|now apply ih]]].
  - rw /trans_local nth_error_map.
    destruct (nth_error Γ n) as [d|] eqn:found; [|exists None; split; [apply hasdef_ret|exact I]].
    cbn [option_map]. rw (direct_local_grade Γ n d wfΓ found).
    destruct (declaration_grade d) eqn:grade; [exists None; split; [apply hasdef_ret|exact I]|].
    exists (Some (T.lift0 (S n) (trans d.(decl_type)))). split; [apply hasdef_ret|].
    apply sq. exists (tRel n), (lift0 (S n) d.(decl_type)).
    split; [split; [eapply graded_rel; [exact wfΓ|exact found|now intros]|reflexivity]|].
    apply trans_lift.
  - cbn [direct_graded_static_guarded template_direct_infer]. destruct (valid_sort s) eqn:valid.
    + exists (Some (T.tSort (Sort.super s))). split; [apply hasdef_ret|].
      apply sq. exists (tSort s), (tSort (Sort.super s)).
      repeat split. apply type_Sort; [exact wfΓ|now apply (proj1 (valid_sort_spec s))].
    + exists None. split; [apply hasdef_ret|exact I].
  - cbn [direct_graded_static_guarded]. apply runtime_product_correct; [now apply static_correct|].
    intros sa A typedA erasedA rel.
    rw -erasedA -(trans_local_assumption na sa A Γ).
    apply static_correct. apply All_local_env_snoc; [exact wfΓ|].
    now apply vass_s_intro.
  - apply (retry_proof_correct wfΣ hInj hNorm hComparison translated conversion);
      [intro; now apply static_correct|].
    apply runtime_lambda_correct; [now apply static_correct|].
    intros sa A typedA erasedA rel.
    rw -erasedA -(trans_local_assumption na sa A Γ).
    apply ih. apply All_local_env_snoc; [exact wfΓ|].
    now apply vass_s_intro.
  - apply runtime_let_correct; [now apply static_correct| |].
    + apply direct_mode_check_correct; [now apply static_correct|now apply ih].
    + intros s b A typedA typedb erasedA erasedb rel.
      rw -erasedA -erasedb -(trans_local_definition na s b A Γ).
      apply ih. apply All_local_env_snoc; [exact wfΓ|].
      split; [exact typedb|]. exists s. split; [exact typedA|].
      constructor; split; [reflexivity|exact rel].
  - destruct args as [|a args]; [exists None; split; [apply hasdef_ret|exact I]|].
    destruct (T.isApp raw) eqn:canonical; [exists None; split; [apply hasdef_ret|exact I]|].
    assert (arguments_correct : All (fun a => direct_mode_contract (Σ := Σ) Γ a.1 a.2)
      (map (fun x => (x, direct_mode_check declarations universes (trans_local Γ)
        (fun _ => static x (trans_local Γ))
        (fun _ => runtime x (trans_local Γ)))) (a :: args))).
    { apply All_map. induction (a :: args) as [|arg rest restIH]; constructor.
      - apply direct_mode_check_correct; [now apply static_correct|now apply ih].
      - exact restIH. }
    rw -(graded_mkApps_nonapp raw a args canonical).
    destruct (direct_data_head raw).
    + pose proof (checked := data Γ raw _ wfΓ arguments_correct).
      cbn [map fst] in checked. rw map_map in checked. cbn in checked. now rw map_id in checked.
    + apply (retry_proof_correct wfΣ hInj hNorm hComparison translated conversion);
        [intro; now apply static_correct|].
      pose proof (checked := runtime_spine_correct Γ raw _ _ (ih raw Γ wfΓ) arguments_correct).
      cbn [map fst] in checked. rw map_map in checked. cbn in checked. now rw map_id in checked.
  - match goal with |- context [direct_runtime_constant declarations ?kn] =>
      destruct (direct_runtime_constant declarations kn) eqn:ok end.
    + now apply runtime_constant_correct.
    + exists None. split; [apply hasdef_ret|exact I].
  - exact (data Γ (T.tInd ind u) [] wfΓ All_nil).
  - exact (data Γ (T.tConstruct ind idx u) [] wfΓ All_nil).
  - match goal with |- direct_runtime_correct _ (T.tCase _ _ _ ?brs)
        (direct_graded_case _ _ _ _ _ _ _ _ _ _ _ ?inputs) =>
        assert (same : brs = map fst inputs) by (now rw map_map map_id); rw {1}same
    end.
    apply (direct_graded_case_correct wfΣ hInj hNorm hComparison translated conversion
      valid_instance valid_instance_spec); [exact wfΓ| | | | | | |].
    + now rw map_map map_id.
    + destruct type_info.(T.pinvert) as [indices|]; intros inversion same_indices;
        [inversion same_indices; now rw map_map map_id|discriminate].
    + apply All_map. induction (T.pparams type_info) as [|a rest tail]; constructor; [|exact tail].
      apply direct_mode_check_correct; [now apply static_correct|now apply ih].
    + destruct type_info.(T.pinvert) as [indices|]; [|constructor].
      apply All_map. induction indices as [|a rest tail]; constructor; [|exact tail].
      apply (direct_check_contract_of wfΣ hInj hNorm hComparison translated conversion).
      now apply static_correct.
    + intros Δ wfΔ. now apply static_correct.
    + apply direct_mode_check_at_correct; [now apply static_correct|now apply ih].
    + apply All_map. clear same. induction branches as [|b rest tail]; constructor; [|exact tail].
      intros Δ wfΔ. apply direct_mode_check_at_correct; [now apply static_correct|now apply ih].
  - match goal with |- context [direct_projection_allowed declarations ?p] =>
      destruct (direct_projection_allowed declarations p) eqn:slot end.
    + apply (direct_runtime_projection_correct wfΣ hInj hNorm hComparison translated conversion);
        [exact slot|now apply ih].
    + exists None. split; [apply hasdef_ret|exact I].
Qed.

End Guarded.

Local Abbreviation runtime :=
  (template_direct_runtime declarations universes valid_sort valid_instance).

Theorem template_direct_runtime_correct raw : forall Γ,
    wf_local Σ Γ ->
    direct_runtime_correct (Σ := Σ) Γ raw (runtime raw (trans_local Γ)).
Proof.
  apply template_direct_runtime_guarded_correct.
  apply direct_reject_recursive_guard_spec.
Qed.

Corollary template_direct_runtime_total raw Γ (wfΓ : wf_local Σ Γ) :
  defined (runtime raw (trans_local Γ)).
Proof.
  destruct (template_direct_runtime_correct raw Γ wfΓ) as [result [[terminates _] _]].
  exact terminates.
Qed.

Corollary template_direct_runtime_sound raw Γ A (wfΓ : wf_local Σ Γ) :
  runtime raw (trans_local Γ) ↦ Some A ->
  ∥ ∑ t T, graded_typing Σ Γ MMany t T * (trans t = raw) * (trans T = A) ∥.
Proof.
  intro accepted. destruct (template_direct_runtime_correct raw Γ wfΓ) as [result [computed sound]].
  pose proof (same := direct_hasdef_unique _ _ _ computed accepted).
  subst result. exact sound.
Qed.
End Correctness.

(** Share the original direct checker certificate. In particular it
    certifies only the environment and locals, never the input term. *)
Definition direct_runtime_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) :
    defined (template_direct_runtime declarations (template_environment_universes constraints retro (template_summary_of declarations))
      valid_sort (direct_instanceb levels constraints) raw Γ).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts [[Δ [wfΔ erased]]]].
  subst Γ levels constraints retro.
  try rw (TemplateConversionEnvironment.template_summary_translated _ _ translated).
  exact (template_direct_runtime_total wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) raw Δ wfΔ).
Qed.

Definition infer_template_direct_runtime {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints retro valid_sort Γ) : option T.term :=
  value (template_direct_runtime declarations (template_environment_universes constraints retro (template_summary_of declarations))
    valid_sort (direct_instanceb levels constraints) raw Γ)
    (direct_runtime_domain declarations levels constraints retro valid_sort raw Γ certificate).

Theorem infer_template_direct_runtime_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations levels constraints retro valid_sort raw Γ certificate A :
  infer_template_direct_runtime declarations levels constraints retro valid_sort raw Γ certificate = Some A ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) Δ t T,
      All_local_env (lift_typing1 (@typing cf gc Σ)) Δ * (trans_local Δ = Γ) * @graded_typing cf gc Σ Δ MMany t T *
      (trans t = raw) * (trans T = A) ∥.
Proof.
  intro accepted.
  pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  revert computed. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). intro computed.
  destruct (template_direct_runtime_sound wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) raw Δ A wfΔ computed) as [[t [T [[typed erasedt] erasedT]]]].
  apply sq. exists cf, Σ, Δ, t, T. split; [split; [split; [now split|exact typed]|exact erasedt]|exact erasedT].
Qed.

From MetaRocq.PCUIC Require Import PCUICGlobalUsage PCUICGlobalTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICRuntimeObservation
  PCUICRuntimeSoundness PCUICRecursiveSoundness.

(** Fix the environment before opening the squashed inference result.
    The global usage check and the evaluator must use that very environment. *)
Section Programs.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {env : global_env}.
Local Abbreviation Σ := (env, Monomorphic_ctx).
Context (wfΣ : wf env) (retro : RetroknowledgeWellformed Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : E.global_declarations)
  (translated : trans_global_decls env.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s).

Definition direct_closed_certificate :
  direct_checking_certificate declarations (global_ext_levels Σ) (global_ext_constraints Σ)
    env.(PCUICEnvironment.retroknowledge) valid_sort [].
Proof.
  eapply certify_direct_context with (Σ := Σ) (cf := cf) (gcc := gcc); [exact (sq wfΣ)|exact (sq hInj)|exact (sq hHeads)|
    exact (sq retro)|exact (sq hNorm)|exact (sq hComparison)|exact (sq translated)|
    reflexivity|reflexivity|reflexivity|exact sorts|].
  apply sq. exists []. split; [constructor|reflexivity].
Qed.

Theorem infer_template_direct_runtime_machine_sound raw A
    (globals : check_globals env = true) :
  infer_template_direct_runtime declarations (global_ext_levels Σ) (global_ext_constraints Σ)
    env.(PCUICEnvironment.retroknowledge) valid_sort raw [] direct_closed_certificate = Some A ->
  ∥ ∑ t T, graded_program env t T * (trans t = raw) * (trans T = A) *
      (observable (Σ := Σ) [] T -> forall fuel,
        machine_safe (Σ := Σ) t T (execute env fuel t)) ∥.
Proof.
  intro accepted.
  pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted).
  rw (TemplateConversionEnvironment.template_summary_translated _ _ translated) in computed.
  destruct (template_direct_runtime_sound (Σ := Σ) wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract (Σ := Σ) wfΣ declarations translated)
    (completed_direct_conversion_contract (Σ := Σ) wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) (global_ext_constraints Σ)) sorts
    (direct_instanceb_spec _ _) raw [] A ltac:(constructor) computed)
    as [[t [T [[typed erasedt] erasedT]]]].
  assert (program : graded_program env t T) by exact ((wfΣ, globals), typed).
  apply sq. exists t, T. split; [now split; [now split|]|].
  exact (graded_program_machine_soundness hNorm hInj program).
Qed.
End Programs.
