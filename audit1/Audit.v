(* Post-repair regression test suite for Audit 1 (mytt-phase-1.5).
   Verifies all Audit 1 repair criteria in Rocq:
   1. qred1_coherent has been eliminated: ordinary data matches (test_pred_one :
      match S O with | O => O | S n => n end) are closed-inhabited in qtyping,
      step directly in plain qred1, preserve qtyping via qred1_data_subject_reduction,
      and evaluate after qerase to enat_of_nat 0 <> eBox.
   2. RecordExample is now a machine-checked rejection test while retaining
      the positive @ω identity example:
      - Direct projection typing uniquely fixes qhead_type to Arr MMany
        (invalidating proj_retag).
      - A forged qenv mismatching constructor field Arr MMany against
        projection type Arr MZero is rejected before forget (Audit 1 §5.4).
      - Typing r.run at Arr MZero, typing call = (r.run) @_0 0 at Nat, and
        typing the mismatched redex after_proj = (λ @ω x. x) @_0 0 are all
        provably False under the conversion-soundness hypotheses (and
        unconditionally under prop_checker_flags).
      - Retaining the argument (call_many = (r.run) @_ω 0) is well-typed at
        Nat, passes qcheck_mult, steps in plain qred_star to zero (preserving
        qtyping), and erases/evaluates to qerase zero <> eBox.

   From the configured and built qtt directory:
   rocq compile $(sed -n '2,3p' _RocqProject) ../audit1/Audit.v *)

From Stdlib Require Import List.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICUnivSubst PCUICAnnotationSkeletonLemmas PCUICTyping PCUICGuardSpecification.
From MetaRocq.QTT Require Import QTTConvSound QTTSubjectReduction QTTChecker.

Section FindingsRepaired.
Context {cf : checker_flags} {gc : GuardChecker}
        {pc : PositivityCriterion} {ps : PositivityStable}
        {gcc : GuardCheckerCorrect}.
Context {Σ : global_env_ext} {Μ : qenv}.
Context (w : wf Σ) (wm : wf_qenv Σ Μ) (sr : SortRelevanceUnique Σ).

Lemma chain_join Γ A B :
  qsubty_chain Σ Μ Γ A B ->
  mjoin (qdelta Σ Μ) (merase Σ Μ (env_of_ctx Σ Μ Γ) A)
                     (merase Σ Μ (env_of_ctx Σ Μ Γ) B).
Proof.
  intros H. induction H.
  - apply mjoin_refl.
  - eapply mjoin_trans; [exact (delta_closed_qdelta w wm) | exact IHqsubty_chain |].
    eapply (qconv_sound w wm sr); eassumption.
  - exact IHqsubty_chain.
  - exact IHqsubty_chain.
Qed.

(* A runtime lambda cannot have a product with an erased binder. *)
Lemma wrong_lambda Γ σ na sA sB A B body :
  qtyping Σ Μ Γ σ (qLambda na MMany sA sB A B body)
                      (qProd na MZero sA sB A B) -> False.
Proof.
  intros H. destruct (qtype_Lambda_inv H) as [_ [_ [_ [_ ch]]]].
  pose proof (chain_join _ _ _ ch) as J. cbn in J.
  destruct (mjoin_mProd_inv _ _ _ _ _ _ _ _ _ _ _ J) as [E _]. discriminate.
Qed.

(* An @0 application of an @ω lambda is ill-typed at every mode and type. *)
Lemma stuck_mismatch_rejected Γ σ na na' sA sB sA' sB' A B A' B' body u T :
  qtyping Σ Μ Γ σ
    (qApp na MZero sA sB A B (qLambda na' MMany sA' sB' A' B' body) u) T ->
  False.
Proof.
  intro H.
  pose proof (no_stuck_mult_mismatch w wm sr H) as Heq.
  discriminate Heq.
Qed.

(* Positive data-iota test on Nat (plain qred1, closed inhabited qtyping,
   subject reduction without qred1_coherent, and executable erased evaluation). *)
Example positive_nat_iota_typed :
  qtyping test_nat_Σ test_nat_Μ [] MMany test_pred_one (qInd test_nat_ind [] []).
Proof. exact test_pred_one_typed. Qed.

Example positive_nat_iota_step :
  qred1 test_nat_Σ test_nat_Μ test_pred_one (qnat_of_nat test_nat_ind 0).
Proof. exact test_pred_one_qred1. Qed.

Example positive_nat_iota_sr (wf_nat : wf test_nat_Σ.1) :
  qtyping test_nat_Σ test_nat_Μ [] MMany (qnat_of_nat test_nat_ind 0) (qInd test_nat_ind [] []).
Proof. exact (test_pred_one_sr wf_nat). Qed.

Example positive_nat_iota_eval :
  eeval test_nat_Σ test_nat_Μ 1 (qerase test_nat_Σ test_nat_Μ test_pred_one) =
  enat_of_nat test_nat_ind 0
  /\ enat_of_nat test_nat_ind 0 <> eBox.
Proof.
  split; [exact test_pred_one_eeval | apply enat_of_nat_neq_eBox].
Qed.

End FindingsRepaired.

(* One-field record holding the identity on Nat:
   now a machine-checked rejection test for multiplicity laundering + forged qenv,
   while retaining the positive @ω identity example. *)
Module RecordExample.
Import QTTCheckerTests.
Local Open Scope bs_scope.

Definition x := an_rel "x".
Definition Arr m := qProd x m sT sT qNat qNat.
Definition ident := qLambda x MMany sT sT qNat qNat (qRel 0).
Definition sF := Sort.sort_of_product sT sT.
Definition field := Build_projection_body "run" Relevant (forget (Arr MMany)) sF.
Definition ctor : constructor_body :=
  {| cstr_name := "pack"; cstr_args := [vass (an_rel "run") sF (forget (Arr MMany))];
     cstr_indices := []; cstr_type := tProd (an_rel "run") sF sT (forget (Arr MMany)) (tInd pair_ind [] []);
     cstr_arity := 1 |}.
Definition rec_ind : one_inductive_body :=
  {| ind_name := "GhostPair"; ind_indices := []; ind_sort := sT;
     ind_type := tSort sT; ind_type_sort := Sort.super sT; ind_kelim := Some IntoAny;
     ind_ctors := [ctor]; ind_projs := [field]; ind_relevance := Relevant |}.
Definition rec_mut : mutual_inductive_body :=
  {| ind_finite := BiFinite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [rec_ind]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

(* Valid QTT record declaration storing Arr MMany on both constructor and projection. *)
Definition qfield : qprojection_body :=
  {| qproj_mult := MMany; qproj_type := Arr MMany |}.
Definition qctor : qconstructor_body :=
  {| qcstr_args := [qvass (an_rel "run") MMany sF (Arr MMany)];
     qcstr_indices := [] |}.
Definition qrec_ind : qone_inductive_body :=
  {| qind_indices := []; qind_ctors := [qctor]; qind_projs := [qfield] |}.
Definition qrec_mut : qmutual_inductive_body :=
  {| qind_params := []; qind_bodies := [qrec_ind] |}.

(* Forged QTT record declaration mismatching Arr MMany (constructor) vs Arr MZero (projection). *)
Definition qfield_forged : qprojection_body :=
  {| qproj_mult := MMany; qproj_type := Arr MZero |}.
Definition qrec_ind_forged : qone_inductive_body :=
  {| qind_indices := []; qind_ctors := [qctor]; qind_projs := [qfield_forged] |}.
Definition qrec_mut_forged : qmutual_inductive_body :=
  {| qind_params := []; qind_bodies := [qrec_ind_forged] |}.

Definition packed := qConstruct pair_ind 0 [] [ident].
Definition get := qProj ghost_proj [] [] MMany sF packed.
Definition zero := qConstruct nat_ind 0 [] [].
Definition call := qApp x MZero sT sT qNat qNat get zero.
Definition call_many := qApp x MMany sT sT qNat qNat get zero.
Definition after_proj := qApp x MZero sT sT qNat qNat ident zero.

Definition nat_qidecl : qone_inductive_body :=
  {| qind_indices := [];
     qind_ctors :=
       [ {| qcstr_args := []; qcstr_indices := [] |};
         {| qcstr_args := [qvass (an_rel "n") MMany sT qNat]; qcstr_indices := [] |} ];
     qind_projs := [] |}.

Section AnySignature.
Context {cf : checker_flags} {gc : GuardChecker}.
Context (S : global_env_ext) (M : qenv).
Context (qdn : qdeclared_inductive S M nat_ind nat_mdecl nat_idecl nat_qmdecl nat_qidecl)
        (qdp : qdeclared_projection S M ghost_proj rec_mut rec_ind ctor field qrec_mut qrec_ind qctor qfield).

Lemma nat_ty Γ σ : wf_local S (forget_ctx Γ) -> qtyping S M Γ σ qNat (qSort sT).
Proof.
  intro H.
  replace sT with (subst_instance_sort [] (ind_sort nat_idecl)) by apply subst_instance_sort_type0.
  apply (qtype_Ind S M Γ σ nat_ind [] [] nat_mdecl nat_idecl nat_qmdecl nat_qidecl);
    [exact H | exact qdn | reflexivity | constructor].
Qed.

Lemma nat_ctx m : wf_local S (forget_ctx [qvass x m sT qNat]).
Proof.
  apply localenv_cons_abs; [constructor |].
  split; [exact tt |]. exists sT.
  split; [exact (forget_typing (nat_ty [] MZero localenv_nil)) |].
  constructor. split; reflexivity.
Qed.

Lemma arr_ty Γ m : wf_local S (forget_ctx Γ) -> qtyping S M Γ MZero (Arr m) (qSort sF).
Proof.
  intro Hwf.
  assert (Hext : wf_local S (forget_ctx (qvass x m sT qNat :: Γ))).
  { apply localenv_cons_abs; [exact Hwf |].
    split; [exact tt | exists sT; split; [exact (forget_typing (nat_ty Γ MZero Hwf)) | constructor; split; reflexivity]]. }
  apply qtype_Prod; [exact (nat_ty Γ MZero Hwf) | constructor; reflexivity | exact (nat_ty _ MZero Hext)].
Qed.

Lemma ident_ty : qtyping S M [] MMany ident (Arr MMany).
Proof.
  apply qtype_Lambda; [apply nat_ty; constructor | constructor; reflexivity | apply nat_ty, nat_ctx |].
  exact (qtype_Rel S M _ MMany 0 (qvass x MMany sT qNat) (nat_ctx MMany) eq_refl eq_refl).
Qed.

Lemma packed_ty : qtyping S M [] MMany packed (qInd pair_ind [] []).
Proof.
  change (qInd pair_ind [] []) with (qcstr_node_type pair_ind qrec_mut qctor [] [ident]).
  apply (qtype_Construct S M [] MMany pair_ind 0 [] [ident] rec_mut rec_ind ctor qrec_mut qrec_ind qctor);
    [constructor | exact qdp.(qdp_ctor) | reflexivity |].
  unfold qcstr_telescope, qsubst_instance_ctx, qsubst_instance_decl;
  cbn -[Sort.type0 subst_instance_sort].
  unfold sF, sT in *; rewrite !product_subst_instance, !subst_instance_sort_type0.
  apply qctx_inst_ass; [exact ident_ty | constructor].
Qed.

(* Positive projection typing ONLY assigns Arr MMany (not Arr MZero!). *)
Lemma get_many_ty : qtyping S M [] MMany get (Arr MMany).
Proof.
  replace (Arr MMany)
    with (qsubst0 (packed :: List.rev []) (qsubst_instance [] qfield.(qproj_type)))
    by (cbn -[Sort.type0 subst_instance_sort]; unfold sT; rewrite !subst_instance_sort_type0; reflexivity).
  apply (qtype_Proj S M [] MMany ghost_proj packed [] rec_mut rec_ind ctor field qrec_mut qrec_ind qctor qfield [] MMany sF);
    [ exact qdp
    | reflexivity
    | reflexivity
    | reflexivity
    | exact packed_ty
    | reflexivity
    | constructor
    | cbn -[Sort.type0 subst_instance_sort];
      unfold sF, sT in *; rewrite ?product_subst_instance, !subst_instance_sort_type0;
      exact (arr_ty [] MMany localenv_nil)
    | change (eq_sort S (subst_instance_sort [] sF) sF);
      unfold sF, sT; rewrite product_subst_instance, subst_instance_sort_type0;
      apply eq_universe_refl ].
Qed.

Lemma zero_ty σ : qtyping S M [] σ zero qNat.
Proof.
  assert (HqO : qdeclared_constructor S M (nat_ind, 0) nat_mdecl nat_idecl nat_O_cdecl
                  nat_qmdecl nat_qidecl {| qcstr_args := []; qcstr_indices := [] |}).
  { exact (Build_qdeclared_constructor S M (nat_ind, 0) nat_mdecl nat_idecl nat_O_cdecl
             nat_qmdecl nat_qidecl {| qcstr_args := []; qcstr_indices := [] |}
             qdn eq_refl eq_refl eq_refl eq_refl). }
  change qNat with (qcstr_node_type nat_ind nat_qmdecl {| qcstr_args := []; qcstr_indices := [] |} [] []).
  apply (qtype_Construct S M [] σ nat_ind 0 [] [] nat_mdecl nat_idecl nat_O_cdecl
           nat_qmdecl nat_qidecl {| qcstr_args := []; qcstr_indices := [] |});
    [constructor | exact HqO | reflexivity | constructor].
Qed.

Lemma call_many_ty : qtyping S M [] MMany call_many qNat.
Proof.
  change qNat with (qsubst1 zero 0 qNat).
  apply (qtype_App S M [] MMany get x MMany qNat qNat sT sT zero);
    [ apply nat_ty; constructor
    | constructor; reflexivity
    | apply nat_ty, nat_ctx
    | exact get_many_ty
    | exact (zero_ty MMany) ].
Qed.

Lemma get_step_data : qred1_data S M get ident.
Proof.
  exact (qred_data_proj S M ghost_proj [] [] MMany sF [ident] ident
           rec_mut rec_ind ctor field qrec_mut qrec_ind qctor qfield
           qdp eq_refl eq_refl eq_refl eq_refl eq_refl).
Qed.

Lemma get_step : qred1 S M get ident.
Proof. exact (qred1_data_to_qred1 get_step_data). Qed.

Context {pc : PositivityCriterion} {ps : PositivityStable} {gcc : GuardCheckerCorrect}.

(* REJECTION 1: get = r.run CANNOT be typed at the erased-arrow type Arr MZero! *)
Lemma get_erased_arrow_rejected (w : wf S) (wm : wf_qenv S M) (sr : SortRelevanceUnique S) :
  qtyping S M [] MMany get (Arr MZero) -> False.
Proof.
  intro Hbad.
  exact (no_proj_mult_laundering w wm sr qdp eq_refl Hbad).
Qed.

(* REJECTION 2: call = (r.run) @_0 0 CANNOT be typed at Nat (or any type T)! *)
Lemma bad_call_rejected (w : wf S) (wm : wf_qenv S M) (sr : SortRelevanceUnique S) T :
  qtyping S M [] MMany call T -> False.
Proof.
  intro Hcall.
  destruct (qtype_App_inv Hcall) as [_ [_ [_ [Hget _]]]].
  cbn [eff_mode sT Sort.is_propositional] in Hget.
  exact (get_erased_arrow_rejected w wm sr Hget).
Qed.

(* REJECTION 3: after_proj = (λ @ω x. x) @_0 0 CANNOT be typed at any mode or type! *)
Lemma after_proj_rejected (w : wf S) (wm : wf_qenv S M) (sr : SortRelevanceUnique S) σ T :
  qtyping S M [] σ after_proj T -> False.
Proof.
  exact (stuck_mismatch_rejected w wm sr [] σ x x sT sT sT sT qNat qNat qNat qNat (qRel 0) zero T).
Qed.

End AnySignature.

Definition SG : global_env_ext :=
  ({| universes := ContextSet.empty;
      declarations := [(pair_kn, InductiveDecl rec_mut); (nat_kn, InductiveDecl nat_mdecl)];
      retroknowledge := Retroknowledge.empty |}, Monomorphic_ctx).

Definition MG : qenv :=
  {| qenv_const_mult := fun _ => MMany;
     qenv_const_sort := fun _ => sT;
     qenv_const_type := fun _ => None;
     qenv_const_body := fun _ => None;
     qenv_mind := fun kn =>
       if eqb kn pair_kn then Some qrec_mut
       else if eqb kn nat_kn then Some nat_qmdecl
       else None |}.

Definition MG_forged : qenv :=
  {| qenv_const_mult := fun _ => MMany;
     qenv_const_sort := fun _ => sT;
     qenv_const_type := fun _ => None;
     qenv_const_body := fun _ => None;
     qenv_mind := fun kn =>
       if eqb kn pair_kn then Some qrec_mut_forged
       else if eqb kn nat_kn then Some nat_qmdecl
       else None |}.

Lemma SG_nodup : NoDup (List.map fst SG.1.(declarations)).
Proof.
  cbn. constructor.
  - intros [H | []]. discriminate H.
  - constructor; [intros [] | constructor].
Qed.

Lemma qdn : qdeclared_inductive SG MG nat_ind nat_mdecl nat_idecl nat_qmdecl nat_qidecl.
Proof.
  constructor;
    [ split; [right; left; reflexivity | reflexivity]
    | reflexivity
    | reflexivity
    | reflexivity
    | reflexivity
    | reflexivity
    | reflexivity
    | constructor; [split; reflexivity | constructor; [split; reflexivity | constructor]]
    | constructor
    | exact I ].
Defined.

Lemma qdi_rec : qdeclared_inductive SG MG pair_ind rec_mut rec_ind qrec_mut qrec_ind.
Proof.
  constructor;
    [ split; [left; reflexivity | reflexivity]
    | reflexivity
    | reflexivity
    | reflexivity
    | reflexivity
    | reflexivity
    | reflexivity
    | constructor; [split; reflexivity | constructor]
    | constructor; [reflexivity | constructor]
    | split; [reflexivity | intros [| [| k]] qp Hnth; try discriminate; injection Hnth as <-; split; reflexivity] ].
Defined.

Lemma qdp : qdeclared_projection SG MG ghost_proj rec_mut rec_ind ctor field qrec_mut qrec_ind qctor qfield.
Proof.
  apply Build_qdeclared_projection.
  - exact (Build_qdeclared_constructor SG MG (pair_ind, 0)
             rec_mut rec_ind ctor qrec_mut qrec_ind qctor
             qdi_rec eq_refl eq_refl eq_refl eq_refl).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - split; reflexivity.
Defined.

Section ConcreteTests.
Context {cf : checker_flags} {gc : GuardChecker}.

(* REJECTION TEST A (Audit 1 §1): Direct head typing of get fixes Arr MMany uniquely
   (replacing old proj_retag). *)
Example proj_head_type_unique T :
  qhead_type SG MG [] get T -> T = Arr MMany.
Proof.
  intro Hh.
  assert (Hh0 : qhead_type SG MG [] get (Arr MMany)).
  { replace (Arr MMany)
      with (qsubst0 (packed :: List.rev []) (qsubst_instance [] qfield.(qproj_type)))
      by (cbn -[Sort.type0 subst_instance_sort]; unfold sT; rewrite !subst_instance_sort_type0; reflexivity).
    eapply qhead_Proj. exact qdp. }
  exact (qhead_type_unique SG_nodup Hh Hh0).
Qed.

(* REJECTION TEST B (Audit 1 §5.4): Forged qenv with Arr MMany on constructor and
   Arr MZero on projection is rejected unconditionally (even without wf SG!). *)
Example forged_qenv_rejected
  md id cd pd qmd qid qcd qpd :
  qdeclared_projection SG MG_forged ghost_proj md id cd pd qmd qid qcd qpd ->
  False.
Proof.
  intro Hforged.
  pose proof Hforged.(qdp_ctor).(qdc_ind).(qdi_mind) as Hmind.
  cbn in Hmind. injection Hmind as <-.
  pose proof Hforged.(qdp_ctor).(qdc_ind).(qdi_body) as Hbody.
  cbn in Hbody. injection Hbody as <-.
  pose proof Hforged.(qdp_ctor).(qdc_qcdecl) as Hqc.
  cbn in Hqc. injection Hqc as <-.
  pose proof Hforged.(qdp_qpdecl) as Hqp.
  cbn in Hqp. injection Hqp as <-.
  pose proof Hforged.(qdp_on_proj) as [_ Hty_eq].
  cbn in Hty_eq. discriminate Hty_eq.
Qed.

(* POSITIVE RETAINED IDENTITY TESTS *)
Example retained_get_ty :
  qtyping SG MG [] MMany get (Arr MMany).
Proof. exact (get_many_ty SG MG qdn qdp). Qed.

Example retained_call_ty :
  qtyping SG MG [] MMany call_many qNat.
Proof. exact (call_many_ty SG MG qdn qdp). Qed.

Example retained_checked :
  qcheck_mult SG MG [] MMany call_many = true := eq_refl.

Example retained_source_steps :
  qred_star_data SG MG call_many zero.
Proof.
  eapply qred_star_data_step.
  - apply qred_data_app_l. exact (get_step_data SG MG qdp).
  - eapply qred_star_data_step.
    + exact (qred_data_beta SG MG x MMany sT sT qNat qNat (qRel 0) zero eq_refl eq_refl).
    + apply qred_star_data_refl.
Qed.

Example retained_result :
  ered_star SG MG (qerase SG MG call_many) (qerase SG MG zero).
Proof.
  change (ered_star SG MG
    (eApp (eProj ghost_proj (eConstruct pair_ind 0 [eLambda (eRel 0)]))
       (eConstruct nat_ind 0 [])) (eConstruct nat_ind 0 [])).
  eapply ered_star_step.
  - apply eredf_app_l. eapply eredf_proj with (v := eLambda (eRel 0)); reflexivity.
  - eapply ered_star_step; [apply eredf_beta | constructor].
Qed.

Example retained_eeval :
  eeval SG MG 2 (qerase SG MG call_many) = qerase SG MG zero := eq_refl.

Example zero_result : qerase SG MG zero <> eBox.
Proof. discriminate. Qed.

Example metadata_wf : wf_qenv_full SG MG.
Proof.
  split.
  - intros c d Hd. exfalso. destruct Hd as [E | [E | []]]; discriminate.
  - intros p md id cd pd qmd qid qcd qpd u Γ pars Hdp Hwf Hinst Hlen Hpars.
    destruct Hdp.(qdp_ctor).(qdc_ind).(qdi_pcuic) as [Hd Hi].
    pose proof Hdp.(qdp_pdecl) as Hp.
    cbn in Hd, Hi.
    assert (Heq_p : p = ghost_proj).
    { destruct Hd as [E | [E | []]].
      - destruct p as [pind pnp parg]; cbn in *.
        inversion E; subst.
        destruct pind as [pkn pi]; cbn in *.
        destruct pi as [| [| ?]]; cbn in Hi; try discriminate.
        inversion Hi; subst.
        destruct parg as [| [| ?]]; cbn in Hp; try discriminate.
        pose proof Hdp.(qdp_npars) as Hnp; cbn in Hnp; subst.
        reflexivity.
      - exfalso; inversion E; subst;
        destruct p.(proj_ind).(inductive_ind) as [| [| ?]]; cbn in Hi; try discriminate;
        inversion Hi; subst; destruct p.(proj_arg); cbn in Hp; discriminate. }
    subst p.
    destruct (qdeclared_projection_inj SG_nodup Hdp qdp)
      as [-> [-> [-> [-> [-> [-> [-> ->]]]]]]].
    destruct u as [| ? ?]; [| exfalso; cbn in Hinst; discriminate Hinst].
    destruct pars as [| ? ?]; [| exfalso; cbn in Hlen; discriminate].
    split.
    + split.
      * cbn -[Sort.type0 subst_instance_sort].
        unfold sF, sT in *; rewrite ?product_subst_instance, !subst_instance_sort_type0.
        apply (arr_ty SG MG qdn _ MMany).
        apply localenv_cons_abs; [exact Hwf |].
        split; [exact tt | exists sT; split].
        -- replace sT with (subst_instance_sort [] (ind_sort rec_ind)) by apply subst_instance_sort_type0.
           exact (forget_typing (qtype_Ind SG MG Γ MZero pair_ind [] [] rec_mut rec_ind qrec_mut qrec_ind
                    Hwf qdi_rec eq_refl (qctx_inst_nil _ _ _))).
        -- constructor; split; [reflexivity | unfold sT; rewrite ?subst_instance_sort_type0; reflexivity].
      * constructor. unfold sT; rewrite ?subst_instance_sort_type0. reflexivity.
    + split.
      * intros _ _.
        unfold qsubst_instance_ctx, qsubst_instance_decl; cbn -[Sort.type0 subst_instance_sort].
        unfold sF, sT in *; rewrite ?product_subst_instance, ?subst_instance_sort_type0.
        apply qwfl_vass; [apply qwfl_nil | cbn; exact (arr_ty SG MG qdn Γ MMany Hwf) | constructor; reflexivity].
      * intros k Hk. exfalso; inversion Hk.
Qed.

Context {pc : PositivityCriterion} {ps : PositivityStable} {gcc : GuardCheckerCorrect}.

Example retained_sr (w : wf SG.1) :
  qtyping SG MG [] MMany zero qNat.
Proof.
  exact (qred_star_data_subject_reduction (wfΣ := w) metadata_wf retained_call_ty retained_source_steps).
Qed.

End ConcreteTests.

Section PropFlagsUnconditionalRejection.
Local Existing Instance prop_checker_flags.
Context {gc : GuardChecker}
        {pc : PositivityCriterion} {ps : PositivityStable}
        {gcc : GuardCheckerCorrect}.

(* Under prop_checker_flags, rejecting get : Arr MZero, call : qNat, and after_proj : qNat
   requires ONLY wf SG and wf_qenv SG MG (ZERO normalization or injectivity assumptions!). *)
Example prop_get_erased_arrow_rejected (w : wf SG) :
  qtyping SG MG [] MMany get (Arr MZero) -> False.
Proof.
  exact (get_erased_arrow_rejected SG MG qdp w (fst metadata_wf) (sort_relevance_unique_prop SG w)).
Qed.

Example prop_bad_call_rejected (w : wf SG) :
  qtyping SG MG [] MMany call qNat -> False.
Proof.
  exact (bad_call_rejected SG MG qdp w (fst metadata_wf) (sort_relevance_unique_prop SG w) qNat).
Qed.

Example prop_after_proj_rejected (w : wf SG) :
  qtyping SG MG [] MMany after_proj qNat -> False.
Proof.
  exact (after_proj_rejected SG MG w (fst metadata_wf) (sort_relevance_unique_prop SG w) MMany qNat).
Qed.

End PropFlagsUnconditionalRejection.
End RecordExample.
