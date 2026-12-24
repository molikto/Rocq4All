(* Review of mytt-phase-1.5, 62ed64e.
   no_type_iota rules out direct coherent case computation on data under
   the conversion-soundness hypotheses. RecordExample.bad_call shows
   the erased result of a closed Nat application in any duplicate-free
   signature containing the given declarations and multiplicities.
   RecordExample.fails_preservation is conditional on the metatheory
   assumptions. The concrete examples below check wf_qenv_full and
   do not assert a proof of PCUIC global wf for SG.

   From the configured and built qtt directory:
   rocq compile $(sed -n '2,3p' _RocqProject) ../audit1/Audit.v *)
From Stdlib Require Import List.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICUnivSubst PCUICAnnotationSkeletonLemmas PCUICTyping PCUICGuardSpecification.
From MetaRocq.QTT Require Import QTTConvSound QTTSubjectReduction QTTChecker.

Section Findings.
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

(* This is just the SECOND component required by qredc_iota_type,
   specialized to qret=T, a fixed context of the requested length,
   and only two possible branch types. *)
Definition arrow (na : aname) (m : mult) :=
  qProd na m (Sort.super sProp) (Sort.super sProp) (qSort sProp) (qSort sProp).

Lemma impossible_iota_component Γ T args na :
  (forall m, inhabited (qsubty_chain Σ Μ Γ (qsubst0 args (arrow na m)) T)) ->
  False.
Proof.
  intros H. destruct (H MZero) as [H0]. destruct (H MMany) as [Hω].
  pose proof (mjoin_trans _ (delta_closed_qdelta w wm) _ _ _
    (chain_join _ _ _ H0) (mjoin_sym _ _ _ (chain_join _ _ _ Hω))) as J.
  cbn in J.
  destruct (mjoin_mProd_inv _ _ _ _ _ _ _ _ _ _ _ J) as [E _]. discriminate.
Qed.

Lemma apps_neq f args t :
  f <> t -> (forall n m a b A B g v, qApp n m a b A B g v <> t) -> qmkApps f args <> t.
Proof. induction args in f |- *; cbn; intros H K; [exact H | apply IHargs; auto]. Qed.

Lemma no_type_iota Γ σ ci p k u args brs t T mdecl idecl :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  ~ qred1_coherent Σ Μ Γ σ (qCase ci p (qConstruct ci.(ci_ind) k u args) brs) t T.
Proof.
  intros Hd Hsort H. inversion H; subst.
  - match goal with
    | Hreq : forall (ctx : list qcontext_decl) (ty ret : qterm), _ |- _ =>
      let na := constr:(mkBindAnn nAnon Relevant) in
      let d := constr:(qvass na MZero sProp (qSort sProp)) in
      let fields := constr:(skipn ci.(ci_npar) args) in
      apply (impossible_iota_component Γ T (List.rev fields) na);
      intro m; destruct (Hreq (repeat d #|fields|) (arrow na m) T
         (repeat_length _ _) (qsubty_refl _ _ _ _)) as [[_ Hch]]; exact (inhabits Hch)
    end.
  - destruct H11 as [Hd' _].
    destruct (declared_inductive_inj_nodup (wf_nodup_decls w) Hd Hd') as [_ ->].
    congruence.
  - eapply apps_neq; [| |exact H0]; intros; discriminate.
  - match goal with
    | Hstep : qred1 _ _ (qConstruct _ _ _ _) _ |- _ => inversion Hstep; subst
    end.
    match goal with
    | E : qmkApps _ _ = qConstruct _ _ _ _ |- _ =>
        eapply apps_neq; [| |exact E]; intros; discriminate
    end.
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

(* Every direct projection typing can be retagged arbitrarily. *)
Lemma proj_retag Γ σ p c u md id cd pd args fm s sc ty ty' :
  declared_projection Σ p md id cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  fm = qenv_proj_mult Μ p ->
  mult_le (eff_mode σ s) fm = true ->
  qtyping Σ Μ Γ (eff_mode σ s) c sc ->
  forget sc = tInd p.(proj_ind) u args ->
  #|args| = ind_npars md ->
  ctx_inst (typing Σ) (forget_ctx Γ) args (List.rev (subst_instance u (ind_params md : context))) ->
  typing Σ (forget_ctx Γ) (subst (forget c :: List.rev args) 0 (subst_instance u pd.(proj_type))) (tSort s) ->
  eq_sort Σ (subst_instance_sort u pd.(proj_sort)) s ->
  forget ty = subst (forget c :: List.rev args) 0 (subst_instance u pd.(proj_type)) ->
  forget ty' = forget ty ->
  qtyping Σ Μ Γ σ (qProj p u args fm s c) ty * qtyping Σ Μ Γ σ (qProj p u args fm s c) ty'.
Proof. intros. split; eapply qtype_Proj; try eassumption; congruence. Qed.
End Findings.

(* A one-field record holding the identity on Nat. *)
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
Definition packed := qConstruct pair_ind 0 [] [ident].
Definition get := qProj ghost_proj [] [] MMany sF packed.
Definition zero := qConstruct nat_ind 0 [] [].
Definition call := qApp x MZero sT sT qNat qNat get zero.

Section AnySignature.
Context {cf : checker_flags} {gc : GuardChecker}.
Context (S : global_env_ext) (M : qenv).
Context (dn : declared_inductive S nat_ind nat_mdecl nat_idecl)
        (dp : declared_projection S ghost_proj rec_mut rec_ind ctor field)
        (mf : qenv_ctor_mults M pair_ind 0 = [MMany])
        (mp : qenv_proj_mult M ghost_proj = MMany)
        (mn : qenv_ctor_mults M nat_ind 0 = []).
Lemma nat_ty Γ : wf_local S (forget_ctx Γ) -> qtyping S M Γ MZero qNat (qSort sT).
Proof.
  intro H. replace sT with (subst_instance_sort [] (ind_sort nat_idecl)) by apply subst_instance_sort_type0. apply (qtype_Ind S M Γ MZero nat_ind [] [] nat_mdecl nat_idecl); [exact H|exact dn|reflexivity|constructor].
Qed.
Lemma nat_ctx m : wf_local S (forget_ctx [qvass x m sT qNat]).
Proof.
  apply localenv_cons_abs; [constructor|].
  split; [exact tt|]. exists sT. split; [exact (forget_typing (nat_ty [] localenv_nil))|].
  constructor. split; reflexivity.
Qed.
Lemma arr_ty m : qtyping S M [] MZero (Arr m) (qSort (Sort.sort_of_product sT sT)).
Proof. apply qtype_Prod; [apply nat_ty; constructor|constructor; reflexivity|apply nat_ty, nat_ctx]. Qed.
Lemma ident_ty : qtyping S M [] MMany ident (Arr MMany).
Proof.
  apply qtype_Lambda; [apply nat_ty; constructor|constructor; reflexivity|apply nat_ty, nat_ctx|].
  exact (qtype_Rel S M _ MMany 0 (qvass x MMany sT qNat) (nat_ctx MMany) eq_refl eq_refl).
Qed.
Lemma packed_ty : qtyping S M [] MMany packed (qInd pair_ind [] []).
Proof.
  apply (qtype_Construct _ _ _ _ _ _ _ _ rec_mut rec_ind ctor); [constructor|exact (proj1 dp)|reflexivity| |reflexivity].
  rewrite mf. apply qctx_inst_ass; [|constructor].
  exists (Arr MMany). split; [exact ident_ty|].
  change (forget (Arr MMany) = tProd x (subst_instance_sort [] Sort.type0)
     (subst_instance_sort [] Sort.type0) tNat tNat).
  rewrite subst_instance_sort_type0. reflexivity.
Qed.
Lemma get_both m : qtyping S M [] MMany get (Arr m).
Proof.
  apply (qtype_Proj S M [] MMany ghost_proj packed [] rec_mut rec_ind ctor field [] MMany sF (qInd pair_ind [] []));
    try reflexivity; [exact dp|symmetry; exact mp|exact packed_ty|constructor| | |].
  - change (typing S [] (tProd x (subst_instance_sort [] Sort.type0)
      (subst_instance_sort [] Sort.type0) tNat tNat) (tSort sF)).
    rewrite subst_instance_sort_type0. exact (forget_typing (arr_ty MMany)).
  - change (eq_sort S (subst_instance_sort [] sF) sF).
    unfold sF, sT. rewrite product_subst_instance, subst_instance_sort_type0. apply eq_universe_refl.
  - change (forget (Arr m) = tProd x (subst_instance_sort [] Sort.type0)
      (subst_instance_sort [] Sort.type0) tNat tNat).
    rewrite subst_instance_sort_type0. reflexivity.
Qed.
Lemma call_mode_ty m : qtyping S M [] MMany (qApp x m sT sT qNat qNat get zero) qNat.
Proof.
  apply (qtype_App S M [] MMany get x m qNat qNat sT sT zero);
    [apply nat_ty; constructor|constructor; reflexivity|apply nat_ty, nat_ctx|apply get_both|].
  apply (qtype_Construct _ _ _ _ _ _ _ _ nat_mdecl nat_idecl nat_O_cdecl);
    [constructor|split; [exact dn|reflexivity]|reflexivity|rewrite mn; constructor|reflexivity].
Qed.
Lemma call_ty : qtyping S M [] MMany call qNat.
Proof. exact (call_mode_ty MZero). Qed.
Lemma get_step : qred1 S M get ident.
Proof.
  apply (qred_proj S M ghost_proj [] [] MMany sF [] [ident] ident rec_mut rec_ind ctor field);
    [exact dp|reflexivity|reflexivity|reflexivity|reflexivity].
Qed.
Context {pc : PositivityCriterion} {ps : PositivityStable} {gcc : GuardCheckerCorrect}.
(* If the signature satisfies the soundness hypotheses, this projection
   step cannot preserve the erased-arrow typing. *)
Lemma fails_preservation (w : wf S) (wm : wf_qenv S M) (sr : SortRelevanceUnique S) :
  qtyping S M [] MMany get (Arr MZero) *
  (qred1 S M get ident /\ (qtyping S M [] MMany ident (Arr MZero) -> False)).
Proof.
  split; [apply get_both | split; [apply get_step|]].
  exact (wrong_lambda w wm sr [] MMany x sT sT qNat qNat (qRel 0)).
Qed.

(* Only ordinary declarations and duplicate-free lookup are needed. *)
Lemma bad_call (nd : NoDup (List.map fst S.1.(declarations))) :
  qtyping S M [] MMany call qNat *
  (qcheck_mult S M [] MMany call = true /\
   ered_star S M (qerase S M call) eBox /\ qerase S M zero <> eBox).
Proof.
  split; [apply call_ty|]. split; [exact (qcheck_mult_complete nd call_ty)|].
  pose proof (lookup_ind_info_declared _ _ _ _ nd (proj1 (proj1 dp))) as L.
  change (lookup_ind_info S.1 pair_ind = Some (rec_mut, rec_ind)) in L.
  split.
  - assert (E : qerase S M call =
        eApp (eProj ghost_proj (eConstruct pair_ind 0 [eLambda (eRel 0)])) eBox).
    { unfold call, get, packed. cbn [qerase]. rewrite L, mf. reflexivity. }
    rewrite E. eapply ered_star_step.
    + apply eredf_app_l. eapply eredf_proj with (v := eLambda (eRel 0)); reflexivity.
    + eapply ered_star_step; [apply eredf_beta|constructor].
  - unfold zero. cbn [qerase]. rewrite (lookup_ind_info_declared _ _ _ _ nd dn).
    discriminate.
Qed.

End AnySignature.

Definition SG : global_env_ext :=
  ({| universes := ContextSet.empty;
      declarations := [(pair_kn, InductiveDecl rec_mut); (nat_kn, InductiveDecl nat_mdecl)];
      retroknowledge := Retroknowledge.empty |}, Monomorphic_ctx).
Definition MG : qenv :=
  mk_qenv (fun _ => MMany) (fun _ => sT) (fun _ => None) (fun _ => None)
    (fun i k => if eqb i pair_ind then [MMany] else if Nat.eqb k 0 then [] else [MMany])
    (fun _ => MMany).
Lemma dn : declared_inductive SG nat_ind nat_mdecl nat_idecl.
Proof. split; [right; left|]; reflexivity. Qed.
Lemma dp : declared_projection SG ghost_proj rec_mut rec_ind ctor field.
Proof. repeat split; left; reflexivity. Qed.
Section Test.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition after_proj := qApp x MZero sT sT qNat qNat ident zero.
Example source_step : qred1 SG MG call after_proj.
Proof. apply qred_app_l. exact (get_step SG MG dp). Qed.
Lemma not_fix_spine mf i args na m a b A B u :
  qmkApps (qFix mf i) args <> qApp na m a b A B ident u.
Proof.
  assert (K : forall f, f <> ident -> f <> qApp na m a b A B ident u ->
          qmkApps f args <> qApp na m a b A B ident u).
  { induction args; intros f H1 H2; [exact H2|].
    cbn. apply IHargs; [discriminate|]. intro E. injection E. intros. congruence. }
  apply K; discriminate.
Qed.
Example source_stuck t : ~ qred1 SG MG after_proj t.
Proof.
  unfold after_proj, ident, zero. intro H. inversion H; subst.
  - discriminate.
  - eapply not_fix_spine. eassumption.
  - match goal with
    | R : qred1 _ _ (qLambda _ _ _ _ _ _ _) _ |- _ => inversion R; subst
    end.
    match goal with
    | E : qmkApps _ _ = qLambda _ _ _ _ _ _ _ |- _ =>
       eapply apps_neq; [| |exact E]; intros; discriminate
    end.
  - match goal with
    | R : qred1 _ _ (qConstruct _ _ _ _) _ |- _ => inversion R; subst
    end.
    match goal with
    | E : qmkApps _ _ = qConstruct _ _ _ _ |- _ =>
       eapply apps_neq; [| |exact E]; intros; discriminate
    end.
Qed.
Example both_types m : qtyping SG MG [] MMany get (Arr m).
Proof. exact (get_both SG MG dn dp eq_refl eq_refl m). Qed.
Example closed_nat : qtyping SG MG [] MMany call qNat.
Proof. exact (call_ty SG MG dn dp eq_refl eq_refl eq_refl). Qed.
Example checked : qcheck_mult SG MG [] MMany call = true := eq_refl.
Example box_result : ered_star SG MG (qerase SG MG call) eBox.
Proof.
  change (ered_star SG MG
    (eApp (eProj ghost_proj (eConstruct pair_ind 0 [eLambda (eRel 0)])) eBox) eBox).
  eapply ered_star_step.
  - apply eredf_app_l. eapply eredf_proj with (v := eLambda (eRel 0)); reflexivity.
  - eapply ered_star_step; [apply eredf_beta|constructor].
Qed.
Example zero_result : qerase SG MG zero <> eBox.
Proof. discriminate. Qed.
Example retained_call_ty :
  qtyping SG MG [] MMany (qApp x MMany sT sT qNat qNat get zero) qNat.
Proof. exact (call_mode_ty SG MG dn dp eq_refl eq_refl eq_refl MMany). Qed.
Example retained_result :
  ered_star SG MG (qerase SG MG (qApp x MMany sT sT qNat qNat get zero)) (qerase SG MG zero).
Proof.
  change (ered_star SG MG
    (eApp (eProj ghost_proj (eConstruct pair_ind 0 [eLambda (eRel 0)]))
       (eConstruct nat_ind 0 [])) (eConstruct nat_ind 0 [])).
  eapply ered_star_step.
  - apply eredf_app_l. eapply eredf_proj with (v := eLambda (eRel 0)); reflexivity.
  - eapply ered_star_step; [apply eredf_beta|constructor].
Qed.
Example metadata_wf : wf_qenv_full SG MG.
Proof.
  split.
  - intros c d Hd. exfalso. destruct Hd as [E|[E|[]]]; discriminate.
  - intros [[kn i] n k] md id cd pd [[[Hd Hi] Hc] [Hp Hn]].
    cbn in Hd, Hi. destruct Hd as [E|[E|[]]]; injection E as <- <-.
    + destruct i as [|[|i]]; cbn in Hi; try discriminate.
      injection Hi as <-. destruct k as [|[|k]]; cbn in Hp; try discriminate.
      reflexivity.
    + destruct i as [|[|i]]; cbn in Hi; try discriminate.
      injection Hi as <-. destruct k; discriminate.
Qed.
End Test.
End RecordExample.
