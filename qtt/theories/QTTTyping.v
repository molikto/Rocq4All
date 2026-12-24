(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Typing, Inductive Multiplicity-Preserving Conversion,
      Uniqueness of Head Types, Forgetful Soundness, & Anti-Leakage

    Formalizes:
    1. [qdeclared_inductive], [qdeclared_constructor], [qdeclared_projection]:
       deterministic QTT global declaration lookups with ZERO free [forget] bridges.
    2. [qconv0 qtyping Σ Μ Γ t u T]: FULL 28-constructor inductive typed QTT
       conversion mirroring Rocq4All's [PCUICCumulativitySpec.convSpec0] (including
       [qconv_Case]), enforcing strict multiplicity agreement at EVERY depth.
    3. [qtyping Σ Μ Γ σ t T]: Phase 1.5 QTT [{0, ω}] typing judgment where EVERY
       node's head type is a deterministic [qterm] function of [(Σ, Μ, Γ, t)]
       ([qhead_type_unique] — closing all [@ω] <-> [@0] laundering across
       [qCase], [qConstruct], [qInd], and [qProj]).
    4. [forget_typing] & [forget_qconv]: simultaneous soundness of [forget] into
       Rocq4All's [PCUICTyping.typing] and [PCUICCumulativitySpec.convSpec0].
    5. [qtyping_mode_mono]: Mode monotonicity ([σ' <= σ]).
    6. All five Phase 1.5 anti-leakage theorems ([no_erased_var_at_runtime],
       [no_erased_const_at_runtime], [no_erased_proj_at_runtime],
       [no_erased_case_at_runtime], [no_erased_arg_at_runtime]). *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICClosed PCUICOnFreeVars PCUICEquality PCUICCumulativitySpec PCUICTyping.
From MetaRocq.QTT Require Export QTTMult QTTSyntax.

Set Default Goal Selector "!".

(** ** QTT Alpha-Equivalence on [qcontext] *)

Inductive qeq_decl_upto_names : qcontext_decl -> qcontext_decl -> Type :=
| qcompare_vass {na na' ρ s T} :
    eq_binder_annot na na' ->
    qeq_decl_upto_names (qvass na ρ s T) (qvass na' ρ s T)
| qcompare_vdef {na na' ρ s b T} :
    eq_binder_annot na na' ->
    qeq_decl_upto_names (qvdef na ρ s b T) (qvdef na' ρ s b T).

Abbreviation qeq_context_upto_names := (All2 qeq_decl_upto_names).

Lemma forget_qeq_decl_upto_names {d d'} :
  qeq_decl_upto_names d d' ->
  eq_decl_upto_names (forget_decl d) (forget_decl d').
Proof.
  destruct 1; unfold forget_decl, forget_decl_gen, qvass, qvdef; cbn;
    constructor; assumption.
Qed.

Lemma forget_qeq_context_upto_names {Γ Δ} :
  qeq_context_upto_names Γ Δ ->
  eq_context_upto_names (forget_ctx Γ) (forget_ctx Δ).
Proof.
  induction 1; cbn; constructor; [apply forget_qeq_decl_upto_names; assumption | assumption].
Qed.

Lemma qeq_decl_upto_names_refl d : qeq_decl_upto_names d d.
Proof.
  destruct d as [na ρ s [b|] ty];
    [change (qeq_decl_upto_names (qvdef na ρ s b ty) (qvdef na ρ s b ty))
    | change (qeq_decl_upto_names (qvass na ρ s ty) (qvass na ρ s ty))];
    constructor; reflexivity.
Qed.

Lemma qeq_context_upto_names_refl Γ : qeq_context_upto_names Γ Γ.
Proof.
  induction Γ; constructor; [apply qeq_decl_upto_names_refl | assumption].
Qed.

Lemma qeq_decl_upto_names_sym {d d'} :
  qeq_decl_upto_names d d' -> qeq_decl_upto_names d' d.
Proof.
  destruct 1; constructor; symmetry; assumption.
Qed.

Lemma qeq_context_upto_names_sym {Γ Δ} :
  qeq_context_upto_names Γ Δ -> qeq_context_upto_names Δ Γ.
Proof.
  induction 1; constructor; [apply qeq_decl_upto_names_sym; assumption | assumption].
Qed.

Lemma qeq_context_upto_names_length {Γ Δ} :
  qeq_context_upto_names Γ Δ -> #|Γ| = #|Δ|.
Proof. apply All2_length. Qed.

Lemma qeq_context_upto_names_assumptions {Γ Δ} :
  qeq_context_upto_names Γ Δ ->
  qcontext_assumptions Γ = qcontext_assumptions Δ.
Proof.
  induction 1 as [| d1 d2 Γ' Δ' Hd _ IH]; cbn; [reflexivity |].
  destruct Hd; cbn; congruence.
Qed.

Lemma qeq_context_upto_names_mults {Γ Δ} :
  qeq_context_upto_names Γ Δ ->
  qctx_assumption_mults Γ = qctx_assumption_mults Δ.
Proof.
  unfold qctx_assumption_mults.
  intros H. f_equal.
  induction H as [| d1 d2 Γ' Δ' Hd _ IH]; cbn; [reflexivity |].
  destruct Hd; cbn; rewrite IH; reflexivity.
Qed.

Lemma qeq_context_upto_names_no_lets {Γ Δ} :
  qeq_context_upto_names Γ Δ ->
  qcontext_no_lets Γ = qcontext_no_lets Δ.
Proof.
  unfold qcontext_no_lets.
  induction 1 as [| d1 d2 Γ' Δ' Hd _ IH]; cbn; [reflexivity |].
  destruct Hd; cbn; congruence.
Qed.

Lemma qinst_case_context_set_binder_names params u Γ1 Γ2 :
  qeq_context_upto_names Γ1 Γ2 ->
  map2 qset_binder_name (qforget_types Γ1) (qinst_case_context params u Γ2) =
  qinst_case_context params u Γ1.
Proof.
  unfold qinst_case_context.
  intros H.
  induction H as [| d1 d2 l1 l2 Hd Hrest IH]; cbn; [reflexivity |].
  pose proof (qeq_context_upto_names_length Hrest) as Hlen.
  f_equal; [| exact IH].
  rewrite !length_map, Hlen.
  destruct Hd; reflexivity.
Qed.

Lemma qcase_predicate_context_eq ind mdecl idecl qmdecl qidecl p :
  qeq_context_upto_names p.(qpcontext)
    (qind_predicate_context ind mdecl idecl qmdecl qidecl) ->
  qcase_predicate_context ind mdecl idecl qmdecl qidecl p =
  qinst_case_predicate_context p.
Proof.
  unfold qcase_predicate_context, qcase_predicate_context_gen,
         qpre_case_predicate_context_gen, qinst_case_predicate_context.
  apply qinst_case_context_set_binder_names.
Qed.

Lemma qcase_branch_context_eq ind qmdecl qcdecl p br :
  qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ind qmdecl qcdecl) ->
  qcase_branch_context ind qmdecl p (qforget_types br.(qb_ctx)) qcdecl =
  qinst_case_branch_context p br.
Proof.
  unfold qcase_branch_context, qcase_branch_context_gen,
         qpre_case_branch_context_gen, qinst_case_branch_context.
  apply qinst_case_context_set_binder_names.
Qed.

(** ** QTT Global Inductive, Constructor, and Projection Lookups *)

Definition qctx_all_assumptions_zero (Δ : qcontext) : bool :=
  forallb (fun d =>
    match d.(qd_body) with
    | None => mult_eqb d.(qd_mult) MZero
    | Some _ => true
    end) Δ.

(** Pre-[forget] agreement between QTT constructor field declarations and QTT
    record projection declarations (Audit 1 §1 & §5.4). *)
Record qon_proj (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
  (qmdecl : qmutual_inductive_body) (qidecl : qone_inductive_body)
  (ind : inductive) (k : nat) (qp : qprojection_body) (qdecl : qcontext_decl) : Prop := {
  qon_proj_mult : qp.(qproj_mult) = qdecl.(qd_mult);
  qon_proj_type :
    let u := abstract_ind_instance mdecl in
    let params := qto_extended_list_k (qsmash_context [] qmdecl.(qind_params)) 1 in
    qp.(qproj_type) =
      qsubst (qprojs ind mdecl.(ind_npars) u params
                (List.map qproj_mult qidecl.(qind_projs))
                (List.map proj_sort idecl.(ind_projs)) k) 0
        (qlift 1 k qdecl.(qd_type));
}.
Arguments qon_proj_mult {_ _ _ _ _ _ _ _}.
Arguments qon_proj_type {_ _ _ _ _ _ _ _}.

Definition qon_projection (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
  (qmdecl : qmutual_inductive_body) (qidecl : qone_inductive_body)
  (qcdecl : qconstructor_body) (ind : inductive) (k : nat) (qp : qprojection_body) : Prop :=
  let Γ := qsmash_context [] (qcdecl.(qcstr_args) ++ qmdecl.(qind_params)) in
  match nth_error Γ (qcontext_assumptions qcdecl.(qcstr_args) - S k) with
  | None => False
  | Some qdecl => qon_proj mdecl idecl qmdecl qidecl ind k qp qdecl
  end.

Record qdeclared_inductive (Σ : global_env_ext) (Μ : qenv) (ind : inductive)
  (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
  (qmdecl : qmutual_inductive_body) (qidecl : qone_inductive_body) : Type := {
  qdi_pcuic : declared_inductive Σ ind mdecl idecl;
  qdi_mind : qenv_mind Μ ind.(inductive_mind) = Some qmdecl;
  qdi_body : nth_error qmdecl.(qind_bodies) ind.(inductive_ind) = Some qidecl;
  qdi_params_forget : forget_ctx qmdecl.(qind_params) = mdecl.(ind_params);
  qdi_params_zero : qctx_all_assumptions_zero qmdecl.(qind_params) = true;
  qdi_indices_forget : forget_ctx qidecl.(qind_indices) = idecl.(ind_indices);
  qdi_indices_zero : qctx_all_assumptions_zero qidecl.(qind_indices) = true;
  qdi_ctors_forget :
    All2 (fun qcd cd =>
      (forget_ctx qcd.(qcstr_args) = cd.(cstr_args)) *
      (List.map forget qcd.(qcstr_indices) = cd.(cstr_indices)))%type
      qidecl.(qind_ctors) idecl.(ind_ctors);
  qdi_projs_forget :
    All2 (fun qpd pd => forget qpd.(qproj_type) = pd.(proj_type))
      qidecl.(qind_projs) idecl.(ind_projs);
  qdi_on_projs :
    match qidecl.(qind_projs), qidecl.(qind_ctors) with
    | [], _ => True
    | _, [qcdecl] =>
        (#|qidecl.(qind_projs)| = qcontext_assumptions qcdecl.(qcstr_args)) /\
        (forall k qp, nth_error qidecl.(qind_projs) k = Some qp ->
           qon_projection mdecl idecl qmdecl qidecl qcdecl ind k qp)
    | _, _ => False
    end;
}.
Arguments qdi_pcuic {_ _ _ _ _ _ _}.
Arguments qdi_mind {_ _ _ _ _ _ _}.
Arguments qdi_body {_ _ _ _ _ _ _}.
Arguments qdi_params_forget {_ _ _ _ _ _ _}.
Arguments qdi_params_zero {_ _ _ _ _ _ _}.
Arguments qdi_indices_forget {_ _ _ _ _ _ _}.
Arguments qdi_indices_zero {_ _ _ _ _ _ _}.
Arguments qdi_ctors_forget {_ _ _ _ _ _ _}.
Arguments qdi_projs_forget {_ _ _ _ _ _ _}.
Arguments qdi_on_projs {_ _ _ _ _ _ _}.

Record qdeclared_constructor (Σ : global_env_ext) (Μ : qenv) (c : inductive * nat)
  (mdecl : mutual_inductive_body) (idecl : one_inductive_body) (cdecl : constructor_body)
  (qmdecl : qmutual_inductive_body) (qidecl : qone_inductive_body)
  (qcdecl : qconstructor_body) : Type := {
  qdc_ind : qdeclared_inductive Σ Μ (fst c) mdecl idecl qmdecl qidecl;
  qdc_cdecl : nth_error idecl.(ind_ctors) (snd c) = Some cdecl;
  qdc_qcdecl : nth_error qidecl.(qind_ctors) (snd c) = Some qcdecl;
  qdc_args_forget : forget_ctx qcdecl.(qcstr_args) = cdecl.(cstr_args);
  qdc_indices_forget : List.map forget qcdecl.(qcstr_indices) = cdecl.(cstr_indices);
}.
Arguments qdc_ind {_ _ _ _ _ _ _ _ _}.
Arguments qdc_cdecl {_ _ _ _ _ _ _ _ _}.
Arguments qdc_qcdecl {_ _ _ _ _ _ _ _ _}.
Arguments qdc_args_forget {_ _ _ _ _ _ _ _ _}.
Arguments qdc_indices_forget {_ _ _ _ _ _ _ _ _}.

Record qdeclared_projection (Σ : global_env_ext) (Μ : qenv) (p : projection)
  (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
  (cdecl : constructor_body) (pdecl : projection_body)
  (qmdecl : qmutual_inductive_body) (qidecl : qone_inductive_body)
  (qcdecl : qconstructor_body) (qpdecl : qprojection_body) : Type := {
  qdp_ctor : qdeclared_constructor Σ Μ (p.(proj_ind), 0) mdecl idecl cdecl qmdecl qidecl qcdecl;
  qdp_pdecl : nth_error idecl.(ind_projs) p.(proj_arg) = Some pdecl;
  qdp_qpdecl : nth_error qidecl.(qind_projs) p.(proj_arg) = Some qpdecl;
  qdp_npars : mdecl.(ind_npars) = p.(proj_npars);
  qdp_type_forget : forget qpdecl.(qproj_type) = pdecl.(proj_type);
  qdp_on_proj : qon_projection mdecl idecl qmdecl qidecl qcdecl p.(proj_ind) p.(proj_arg) qpdecl;
}.
Arguments qdp_ctor {_ _ _ _ _ _ _ _ _ _ _}.
Arguments qdp_pdecl {_ _ _ _ _ _ _ _ _ _ _}.
Arguments qdp_qpdecl {_ _ _ _ _ _ _ _ _ _ _}.
Arguments qdp_npars {_ _ _ _ _ _ _ _ _ _ _}.
Arguments qdp_type_forget {_ _ _ _ _ _ _ _ _ _ _}.
Arguments qdp_on_proj {_ _ _ _ _ _ _ _ _ _ _}.

Lemma qdeclared_constructor_pcuic {Σ Μ c mdecl idecl cdecl qmdecl qidecl qcdecl} :
  qdeclared_constructor Σ Μ c mdecl idecl cdecl qmdecl qidecl qcdecl ->
  declared_constructor Σ c mdecl idecl cdecl.
Proof.
  intros H. exact (conj H.(qdc_ind).(qdi_pcuic) H.(qdc_cdecl)).
Qed.

Lemma qdeclared_projection_pcuic {Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl} :
  qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
  declared_projection Σ p mdecl idecl cdecl pdecl.
Proof.
  intros H.
  exact (conj (qdeclared_constructor_pcuic H.(qdp_ctor)) (conj H.(qdp_pdecl) H.(qdp_npars))).
Qed.

Lemma qdeclared_constructor_mults {Σ Μ ind i mdecl idecl cdecl qmdecl qidecl qcdecl} :
  qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl ->
  qenv_ctor_mults Μ ind i = qctx_assumption_mults qcdecl.(qcstr_args).
Proof.
  intros H. unfold qenv_ctor_mults.
  pose proof H.(qdc_ind).(qdi_mind) as Hm.
  pose proof H.(qdc_ind).(qdi_body) as Hb.
  pose proof H.(qdc_qcdecl) as Hc.
  cbn in Hm, Hb, Hc. rewrite Hm, Hb, Hc. reflexivity.
Qed.

Lemma qdeclared_projection_mult {Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl} :
  qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
  qenv_proj_mult Μ p = qpdecl.(qproj_mult).
Proof.
  intros H. unfold qenv_proj_mult.
  pose proof H.(qdp_ctor).(qdc_ind).(qdi_mind) as Hm.
  pose proof H.(qdp_ctor).(qdc_ind).(qdi_body) as Hb.
  pose proof H.(qdp_qpdecl) as Hp.
  cbn in Hm, Hb, Hp. rewrite Hm, Hb, Hp. reflexivity.
Qed.

Lemma qdeclared_inductive_nth_ctor {Σ Μ ind mdecl idecl qmdecl qidecl i cdecl} :
  qdeclared_inductive Σ Μ ind mdecl idecl qmdecl qidecl ->
  nth_error idecl.(ind_ctors) i = Some cdecl ->
  { qcdecl : qconstructor_body &
    qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl }.
Proof.
  intros Hdi Hnth.
  pose proof Hdi.(qdi_ctors_forget) as Hall.
  assert (Hlookup : { qcdecl : qconstructor_body &
    (nth_error qidecl.(qind_ctors) i = Some qcdecl) *
    (forget_ctx qcdecl.(qcstr_args) = cdecl.(cstr_args)) *
    (List.map forget qcdecl.(qcstr_indices) = cdecl.(cstr_indices)) }%type).
  { revert i Hnth.
    induction Hall as [| qcd cd qcds cds [Hargs Hidx] Hrest IH]; intros [| i'] Hnth;
      cbn in Hnth; try discriminate.
    - injection Hnth as <-. exists qcd. repeat split; assumption.
    - destruct (IH i' Hnth) as [qcdecl [[Hqnth Ha] Hi]].
      exists qcdecl. repeat split; assumption. }
  destruct Hlookup as [qcdecl [[Hqnth Hargs] Hidx]].
  exists qcdecl.
  exact (Build_qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl
           Hdi Hnth Hqnth Hargs Hidx).
Qed.

(** ** QTT Telescope Instantiation on [qcontext] (ZERO [forget] bridges!) *)

Inductive qctx_inst
  (P : mult -> qcontext -> qterm -> qterm -> Type)
  (Γ : qcontext) (σ : mult)
  : list qterm -> qcontext -> Type :=
| qctx_inst_nil : qctx_inst P Γ σ [] []
| qctx_inst_ass na ρ s t i inst Δ :
    P (eff_mode (mult_mul σ ρ) s) Γ i t ->
    qctx_inst P Γ σ inst (qsubst_telescope [i] 0 Δ) ->
    qctx_inst P Γ σ (i :: inst) (qvass na ρ s t :: Δ)
| qctx_inst_def na ρ s b t inst Δ :
    qctx_inst P Γ σ inst (qsubst_telescope [b] 0 Δ) ->
    qctx_inst P Γ σ inst (qvdef na ρ s b t :: Δ).

Lemma qctx_inst_forget {P : mult -> qcontext -> qterm -> qterm -> Type}
  {Q : context -> term -> term -> Type} {Γ σ args Δ} :
  qctx_inst P Γ σ args Δ ->
  (forall σ' t T, P σ' Γ t T -> Q (forget_ctx Γ) (forget t) (forget T)) ->
  ctx_inst Q (forget_ctx Γ) (List.map forget args) (forget_ctx Δ).
Proof.
  intros H Himpl.
  induction H as [| na ρ s t i inst Δ Hi Hrest IH | na ρ s b t inst Δ Hrest IH]; cbn.
  - constructor.
  - rewrite forget_qsubst_telescope in IH.
    apply ctx_inst_ass; [exact (Himpl _ _ _ Hi) | exact IH].
  - rewrite forget_qsubst_telescope in IH.
    apply ctx_inst_def; exact IH.
Defined.

Lemma qctx_inst_mono {P : mult -> qcontext -> qterm -> qterm -> Type} {Γ σ σ' args Δ} :
  mult_le σ' σ = true ->
  qctx_inst P Γ σ args Δ ->
  (forall m m' t T, mult_le m' m = true -> P m Γ t T -> P m' Γ t T) ->
  qctx_inst P Γ σ' args Δ.
Proof.
  intros Hle H Hmono.
  induction H as [| na ρ s t i inst Δ Hi Hrest IH | na ρ s b t inst Δ Hrest IH].
  - constructor.
  - apply qctx_inst_ass.
    + eapply Hmono; [| exact Hi].
      apply eff_mode_mono, mult_mul_mono; [exact Hle | apply mult_le_refl].
    + exact IH.
  - apply qctx_inst_def; exact IH.
Defined.

Lemma qctx_inst_impl {P P' : mult -> qcontext -> qterm -> qterm -> Type} {Γ σ args Δ} :
  qctx_inst P Γ σ args Δ ->
  (forall m t T, P m Γ t T -> P' m Γ t T) ->
  qctx_inst P' Γ σ args Δ.
Proof.
  intros H Himpl.
  induction H; constructor; auto.
Defined.

(** Pairwise QTT conversion along a reversed [qcontext] telescope [Δ]. *)
Inductive qconv_ctx_inst
  (R : qcontext -> qterm -> qterm -> qterm -> Type)
  (Γ : qcontext)
  : list qterm -> list qterm -> qcontext -> Type :=
| qconv_ctx_inst_nil : qconv_ctx_inst R Γ [] [] []
| qconv_ctx_inst_ass na ρ s t i i' inst inst' Δ :
    R Γ i i' t ->
    qconv_ctx_inst R Γ inst inst' (qsubst_telescope [i] 0 Δ) ->
    qconv_ctx_inst R Γ (i :: inst) (i' :: inst') (qvass na ρ s t :: Δ)
| qconv_ctx_inst_def na ρ s b t inst inst' Δ :
    qconv_ctx_inst R Γ inst inst' (qsubst_telescope [b] 0 Δ) ->
    qconv_ctx_inst R Γ inst inst' (qvdef na ρ s b t :: Δ).

Lemma qconv_ctx_inst_forget {R : qcontext -> qterm -> qterm -> qterm -> Type}
  {Q : context -> term -> term -> term -> Type} {Γ args args' Δ} :
  qconv_ctx_inst R Γ args args' Δ ->
  (forall i i' T, R Γ i i' T -> Q (forget_ctx Γ) (forget i) (forget i') (forget T)) ->
  conv_ctx_inst Q (forget_ctx Γ) (List.map forget args) (List.map forget args') (forget_ctx Δ).
Proof.
  intros H Himpl.
  induction H as [| na ρ s t i i' inst inst' Δ Hi Hrest IH | na ρ s b t inst inst' Δ Hrest IH]; cbn.
  - constructor.
  - rewrite forget_qsubst_telescope in IH.
    apply conv_ctx_inst_ass; [exact (Himpl _ _ _ Hi) | exact IH].
  - rewrite forget_qsubst_telescope in IH.
    apply conv_ctx_inst_def; exact IH.
Defined.

Lemma qconv_ctx_inst_impl {R R' : qcontext -> qterm -> qterm -> qterm -> Type} {Γ args args' Δ} :
  qconv_ctx_inst R Γ args args' Δ ->
  (forall i i' T, R Γ i i' T -> R' Γ i i' T) ->
  qconv_ctx_inst R' Γ args args' Δ.
Proof.
  intros H Himpl.
  induction H; constructor; auto.
Defined.

(** Fixpoint context with all recursive functions available at runtime [MMany]. *)
Definition qfix_context (mfix : list (qdef qterm)) : qcontext :=
  List.rev (mapi (fun i d => qvass d.(qdef_name) MMany d.(qdef_sort) (qlift i 0 d.(qdef_type))) mfix).

Lemma forget_qfix_context mfix :
  forget_ctx (qfix_context mfix) = fix_context (List.map (forget_def forget) mfix).
Proof.
  unfold qfix_context, fix_context, forget_ctx.
  rewrite map_rev. f_equal.
  unfold mapi.
  assert (H : forall k,
    List.map forget_decl (mapi_rec (fun i d => qvass d.(qdef_name) MMany d.(qdef_sort) (qlift i 0 d.(qdef_type))) mfix k) =
    mapi_rec (fun i d => vass d.(dname) d.(dsort) (lift i 0 d.(dtype))) (List.map (forget_def forget) mfix) k).
  { induction mfix as [| d ds IH]; intros k; cbn; [reflexivity |].
    f_equal; [| apply IH].
    unfold forget_decl, forget_decl_gen, forget_def, qvass, vass; cbn.
    rewrite forget_qlift. reflexivity. }
  apply H.
Qed.

Section QTyping.
  Context `{cf : checker_flags} {gc : GuardChecker}.

  (** QTT Case side conditions & branch typing parameterized over [qtyping],
      with ZERO [forget] bridges on types, parameters, indices, or branch contexts. *)

  Definition qcase_side_conditions
    (qtyping : global_env_ext -> qenv -> qcontext -> mult -> qterm -> qterm -> Type)
    (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext)
    (ci : case_info) (p : qpredicate qterm) (ps : sort)
    (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
    (qmdecl : qmutual_inductive_body) (qidecl : qone_inductive_body)
    (indices : list qterm) (qpredctx : qcontext) : Type :=
    (mdecl.(ind_npars) = ci.(ci_npar)) ×
    wf_predicate mdecl idecl (forget_predicate p) ×
    consistent_instance_ext Σ (ind_universes mdecl) p.(qpuinst) ×
    wf_local Σ (forget_ctx (qpredctx ++ Γ)) ×
    qeq_context_upto_names p.(qpcontext)
      (qind_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl) ×
    is_allowed_ind_elimination idecl.(ind_kelim) ps ×
    isSortRel ps ci.(ci_relevance) ×
    qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ MZero
      (p.(qpparams) ++ indices)
      (List.rev (qind_telescope qmdecl qidecl p.(qpuinst))) ×
    (isCoFinite mdecl.(ind_finite) = false) ×
    (eta_record idecl = false) ×
    (p.(qpindices) = indices) ×
    (p.(qpsort) = ps).

  Definition qcase_branch_typing
    (qtyping : global_env_ext -> qenv -> qcontext -> mult -> qterm -> qterm -> Type)
    (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext) (σ_br : mult)
    (ci : case_info) (p : qpredicate qterm) (ps : sort)
    (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
    (qmdecl : qmutual_inductive_body) (qidecl : qone_inductive_body)
    (qptm : qterm) (brs : list (qbranch qterm)) : Type :=
    wf_branches idecl (List.map (forget_branch forget) brs) ×
    All2i (fun i qcdecl (br : qbranch qterm) =>
      qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcdecl) ×
      let qbrctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br qptm i qcdecl in
      wf_local Σ (forget_ctx (qbrctxty.1 ++ Γ)) ×
      qtyping Σ Μ (qbrctxty.1 ++ Γ) σ_br br.(qb_body) qbrctxty.2 ×
      qtyping Σ Μ (qbrctxty.1 ++ Γ) MZero qbrctxty.2 (qSort ps))
      0 qidecl.(qind_ctors) brs.

  (** ** Full 28-Constructor Inductive Multiplicity-Preserving Typed QTT Conversion ([qconv0]) *)

  Local Unset Elimination Schemes.

  Inductive qconv0
    (qtyping : global_env_ext -> qenv -> qcontext -> mult -> qterm -> qterm -> Type)
    (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext)
    : qterm -> qterm -> qterm -> Type :=

  | qconv_Trans t u v A :
      is_closed_context (forget_ctx Γ) ->
      qconv0 qtyping Σ Μ Γ t u A ->
      qconv0 qtyping Σ Μ Γ u v A ->
      qconv0 qtyping Σ Μ Γ t v A

  | qconv_Sym t u A :
      qconv0 qtyping Σ Μ Γ t u A ->
      qconv0 qtyping Σ Μ Γ u t A

  | qconv_Refl t A :
      qtyping Σ Μ Γ MZero t A ->
      qconv0 qtyping Σ Μ Γ t t A

  | qconv_Conv t u A B s :
      qconv0 qtyping Σ Μ Γ t u A ->
      qtyping Σ Μ Γ MZero B (qSort s) ->
      qconv0 qtyping Σ Μ Γ A B (qSort s) ->
      qconv0 qtyping Σ Μ Γ t u B

  | qconv_Sort s s' :
      wf_local Σ (forget_ctx Γ) ->
      wf_sort Σ s -> wf_sort Σ s' ->
      eq_sort Σ s s' ->
      qconv0 qtyping Σ Μ Γ (qSort s) (qSort s') (qSort (Sort.super s'))

  | qconv_Const c decl u u' qT :
      wf_local Σ (forget_ctx Γ) ->
      declared_constant Σ c decl ->
      consistent_instance_ext Σ decl.(cst_universes) u ->
      consistent_instance_ext Σ decl.(cst_universes) u' ->
      cmp_universe_instance (eq_universe Σ) u u' ->
      qenv_const_type Μ c = Some qT ->
      forget qT = decl.(cst_type) ->
      qconv0 qtyping Σ Μ Γ (qConst c u) (qConst c u') (qsubst_instance u qT)

  | qconv_Ind i u u' args args' mdecl idecl qmdecl qidecl :
      wf_local Σ (forget_ctx Γ) ->
      qdeclared_inductive Σ Μ i mdecl idecl qmdecl qidecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      consistent_instance_ext Σ mdecl.(ind_universes) u' ->
      cmp_universe_instance (eq_universe Σ) u u' ->
      qconv_ctx_inst
        (fun Γ' t1 t2 T => qconv0 qtyping Σ Μ Γ' t1 t2 T)
        Γ args args' (List.rev (qind_telescope qmdecl qidecl u)) ->
      qconv0 qtyping Σ Μ Γ (qInd i u args) (qInd i u' args')
        (qSort (subst_instance_sort u idecl.(ind_sort)))

  | qconv_Construct i k u u' args args' mdecl idecl cdecl qmdecl qidecl qcdecl :
      wf_local Σ (forget_ctx Γ) ->
      qdeclared_constructor Σ Μ (i, k) mdecl idecl cdecl qmdecl qidecl qcdecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      consistent_instance_ext Σ mdecl.(ind_universes) u' ->
      cmp_universe_instance (eq_universe Σ) u u' ->
      qconv_ctx_inst
        (fun Γ' t1 t2 T => qconv0 qtyping Σ Μ Γ' t1 t2 T)
        Γ args args' (List.rev (qcstr_telescope i qmdecl qcdecl u)) ->
      qconv0 qtyping Σ Μ Γ (qConstruct i k u args) (qConstruct i k u' args')
        (qcstr_node_type i qmdecl qcdecl u args)

  | qconv_Prod na na' ρ a a' b b' s1 s1' s2 s2' :
      eq_binder_annot na na' ->
      eq_sort Σ s1 s1' -> wf_sort Σ s1' ->
      eq_sort Σ s2 s2' -> wf_sort Σ s2' ->
      qtyping Σ Μ Γ MZero a (qSort s1) ->
      Box (isSortRel s1 na.(binder_relevance)) ->
      qconv0 qtyping Σ Μ Γ a a' (qSort s1) ->
      qconv0 qtyping Σ Μ (qvass na ρ s1 a :: Γ) b b' (qSort s2) ->
      qconv0 qtyping Σ Μ Γ (qProd na ρ s1 s2 a b) (qProd na' ρ s1' s2' a' b')
        (qSort (Sort.sort_of_product s1 s2))

  | qconv_Lambda na na' ρ ty ty' codom codom' s s' s2 s2' t t' :
      eq_binder_annot na na' ->
      eq_sort Σ s s' -> wf_sort Σ s' ->
      eq_sort Σ s2 s2' -> wf_sort Σ s2' ->
      qtyping Σ Μ Γ MZero ty (qSort s) ->
      Box (isSortRel s na.(binder_relevance)) ->
      qconv0 qtyping Σ Μ Γ ty ty' (qSort s) ->
      qconv0 qtyping Σ Μ (qvass na ρ s ty :: Γ) codom codom' (qSort s2) ->
      qconv0 qtyping Σ Μ (qvass na ρ s ty :: Γ) t t' codom ->
      qconv0 qtyping Σ Μ Γ (qLambda na ρ s s2 ty codom t) (qLambda na' ρ s' s2' ty' codom' t')
        (qProd na ρ s s2 ty codom)

  | qconv_LetIn na na' ρ t t' ty ty' codom codom' s s' s2 s2' u u' :
      eq_binder_annot na na' ->
      eq_sort Σ s s' -> wf_sort Σ s' ->
      eq_sort Σ s2 s2' -> wf_sort Σ s2' ->
      qtyping Σ Μ Γ MZero t ty ->
      qtyping Σ Μ Γ MZero ty (qSort s) ->
      Box (isSortRel s na.(binder_relevance)) ->
      qconv0 qtyping Σ Μ Γ t t' ty ->
      qconv0 qtyping Σ Μ Γ ty ty' (qSort s) ->
      qconv0 qtyping Σ Μ (qvdef na ρ s t ty :: Γ) codom codom' (qSort s2) ->
      qconv0 qtyping Σ Μ (qvdef na ρ s t ty :: Γ) u u' codom ->
      qconv0 qtyping Σ Μ Γ (qLetIn na ρ s s2 t ty u codom) (qLetIn na' ρ s' s2' t' ty' u' codom')
        (qsubst1 t 0 codom)

  | qconv_App na na' ρ t t' u u' A A' B B' sA sA' sB sB' :
      eq_binder_annot na na' ->
      eq_sort Σ sA sA' -> wf_sort Σ sA' ->
      eq_sort Σ sB sB' -> wf_sort Σ sB' ->
      qtyping Σ Μ Γ MZero A (qSort sA) ->
      Box (isSortRel sA na.(binder_relevance)) ->
      qconv0 qtyping Σ Μ Γ A A' (qSort sA) ->
      qconv0 qtyping Σ Μ (qvass na ρ sA A :: Γ) B B' (qSort sB) ->
      qconv0 qtyping Σ Μ Γ t t' (qProd na ρ sA sB A B) ->
      qconv0 qtyping Σ Μ Γ u u' A ->
      qconv0 qtyping Σ Μ Γ (qApp na ρ sA sB A B t u) (qApp na' ρ sA' sB' A' B' t' u')
        (qsubst1 u 0 B)

  | qconv_Case ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl qmdecl qidecl :
      let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
      let qptm := qcase_motive qpredctx p in
      let qpredctx' := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p' in
      let qptm' := qcase_motive qpredctx' p' in
      qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl ->
      eq_sort Σ ps ps' ->
      qtyping Σ Μ (qpredctx ++ Γ) MZero p.(qpreturn) (qSort ps) ->
      qcase_side_conditions qtyping Σ Μ Γ ci p ps mdecl idecl qmdecl qidecl indices qpredctx ->
      qcase_branch_typing qtyping Σ Μ Γ MZero ci p ps mdecl idecl qmdecl qidecl qptm brs ->
      qtyping Σ Μ Γ MZero (qcase_type qpredctx p indices c) (qSort ps) ->
      qtyping Σ Μ (qpredctx' ++ Γ) MZero p'.(qpreturn) (qSort ps') ->
      qcase_side_conditions qtyping Σ Μ Γ ci p' ps' mdecl idecl qmdecl qidecl indices' qpredctx' ->
      qcase_branch_typing qtyping Σ Μ Γ MZero ci p' ps' mdecl idecl qmdecl qidecl qptm' brs' ->
      qconv_ctx_inst (fun Γ0 t1 t2 T => qconv0 qtyping Σ Μ Γ0 t1 t2 T) Γ
        (p.(qpparams) ++ p.(qpindices)) (p'.(qpparams) ++ p'.(qpindices))
        (List.rev (qind_telescope qmdecl qidecl p.(qpuinst))) ->
      cmp_universe_instance (eq_universe Σ) p.(qpuinst) p'.(qpuinst) ->
      qeq_context_upto_names p.(qpcontext) p'.(qpcontext) ->
      qconv0 qtyping Σ Μ (qinst_case_predicate_context p ++ Γ) p.(qpreturn) p'.(qpreturn) (qSort ps) ->
      qconv0 qtyping Σ Μ Γ c c' (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices)) ->
      All3 (fun br br' ty =>
        qeq_context_upto_names br.(qb_ctx) br'.(qb_ctx) ×
        qconv0 qtyping Σ Μ (qinst_case_branch_context p br ++ Γ) br.(qb_body) br'.(qb_body) ty)
        brs brs' typs ->
      qtyping Σ Μ Γ MZero (qCase ci p' c' brs') (qcase_type qpredctx p indices c) ->
      qconv0 qtyping Σ Μ Γ (qCase ci p c brs) (qCase ci p' c' brs')
        (qcase_type qpredctx p indices c)

  | qconv_Proj p c c' u u' mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args args' fm s s' :
      qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
      fm = qpdecl.(qproj_mult) ->
      eq_sort Σ s s' -> wf_sort Σ s' ->
      cmp_universe_instance (eq_universe Σ) u u' ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      consistent_instance_ext Σ mdecl.(ind_universes) u' ->
      #|args| = ind_npars mdecl ->
      qtyping Σ Μ Γ MZero (qsubst0 (c :: List.rev args) (qsubst_instance u qpdecl.(qproj_type))) (qSort s) ->
      qconv_ctx_inst (fun Γ0 t1 t2 T => qconv0 qtyping Σ Μ Γ0 t1 t2 T) Γ args args'
        (List.rev (qsubst_instance_ctx u qmdecl.(qind_params))) ->
      qconv0 qtyping Σ Μ Γ c c' (qInd p.(proj_ind) u args) ->
      eq_sort Σ (subst_instance_sort u pdecl.(proj_sort)) s ->
      qconv0 qtyping Σ Μ Γ (qProj p u args fm s c) (qProj p u' args' fm s' c')
        (qsubst0 (c :: List.rev args) (qsubst_instance u qpdecl.(qproj_type)))

  (* Computation rules *)

  | qconv_Beta na ρ A t a B sA sB na' A' B' sA' sB' :
      qtyping Σ Μ Γ MZero A (qSort sA) ->
      Box (isSortRel sA na.(binder_relevance)) ->
      qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero B (qSort sB) ->
      qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero t B ->
      qtyping Σ Μ Γ MZero a A ->
      qtyping Σ Μ Γ MZero (qLambda na' ρ sA' sB' A' B' t) (qProd na ρ sA sB A B) ->
      qconv0 qtyping Σ Μ Γ
        (qApp na ρ sA sB A B (qLambda na' ρ sA' sB' A' B' t) a)
        (qsubst1 a 0 t)
        (qsubst1 a 0 B)

  | qconv_Zeta na ρ A t a B sA sB :
      qtyping Σ Μ Γ MZero a A ->
      qtyping Σ Μ Γ MZero A (qSort sA) ->
      Box (isSortRel sA na.(binder_relevance)) ->
      qtyping Σ Μ (qvdef na ρ sA a A :: Γ) MZero t B ->
      qtyping Σ Μ (qvdef na ρ sA a A :: Γ) MZero B (qSort sB) ->
      qconv0 qtyping Σ Μ Γ
        (qLetIn na ρ sA sB a A t B)
        (qsubst1 a 0 t)
        (qsubst1 a 0 B)

  | qconv_Rel i body decl :
      wf_local Σ (forget_ctx Γ) ->
      nth_error Γ i = Some decl ->
      decl.(qd_body) = Some body ->
      qconv0 qtyping Σ Μ Γ (qRel i) (qlift0 (S i) body) (qlift0 (S i) decl.(qd_type))

  | qconv_Delta c decl body qbody qT u :
      declared_constant Σ c decl ->
      qtyping Σ Μ Γ MZero (qConst c u) (qsubst_instance u qT) ->
      forget qT = decl.(cst_type) ->
      decl.(cst_body) = Some body ->
      qenv_const_body Μ c = Some qbody ->
      forget qbody = body ->
      qconv0 qtyping Σ Μ Γ (qConst c u) (qsubst_instance u qbody) (qsubst_instance u qT)

  | qconv_Iota ci mdecl idecl cdecl qmdecl qidecl qcdecl c u args p ps brs br indices :
      let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
      let qptm := qcase_motive qpredctx p in
      qdeclared_constructor Σ Μ (ci.(ci_ind), c) mdecl idecl cdecl qmdecl qidecl qcdecl ->
      cmp_universe_instance (eq_universe Σ) u p.(qpuinst) ->
      idecl.(ind_relevance) = Relevant ->
      qtyping Σ Μ Γ MZero (qConstruct ci.(ci_ind) c u args)
        (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices)) ->
      is_relevant typing Σ (forget_ctx Γ)
        (forget (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices))) ->
      qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ MZero args
        (List.rev (qcstr_telescope ci.(ci_ind) qmdecl qcdecl p.(qpuinst))) ->
      qcstr_node_type ci.(ci_ind) qmdecl qcdecl p.(qpuinst) args
        = qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices) ->
      qtyping Σ Μ (qpredctx ++ Γ) MZero p.(qpreturn) (qSort ps) ->
      qcase_side_conditions qtyping Σ Μ Γ ci p ps mdecl idecl qmdecl qidecl indices qpredctx ->
      qcase_branch_typing qtyping Σ Μ Γ MZero ci p ps mdecl idecl qmdecl qidecl qptm brs ->
      qtyping Σ Μ Γ MZero (qcase_type qpredctx p indices (qConstruct ci.(ci_ind) c u args)) (qSort ps) ->
      nth_error brs c = Some br ->
      #|args| = (ci.(ci_npar) + qcontext_assumptions br.(qb_ctx))%nat ->
      qconv0 qtyping Σ Μ Γ
        (qCase ci p (qConstruct ci.(ci_ind) c u args) brs)
        (qiota_red ci.(ci_npar) p args br)
        (qcase_type qpredctx p indices (qConstruct ci.(ci_ind) c u args))

  | qconv_Proj_red p u pars fm s mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args u' arg T :
      qtyping Σ Μ Γ MZero (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u' args)) T ->
      qtyping Σ Μ Γ MZero arg T ->
      nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
      qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
      qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T) Γ MZero args
        (List.rev (qcstr_telescope p.(proj_ind) qmdecl qcdecl u)) ->
      qcstr_node_type p.(proj_ind) qmdecl qcdecl u args = qInd p.(proj_ind) u pars ->
      qconv0 qtyping Σ Μ Γ (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u' args)) arg T

  | qconv_Fix_red mfix idx args narg fn arg Targ T :
      qtyping Σ Μ Γ MZero (qmkApps (qFix mfix idx) args) T ->
      qunfold_fix mfix idx = Some (narg, fn) ->
      is_qconstructor narg (List.map qaa_arg args) = true ->
      nth_error args narg = Some arg ->
      qtyping Σ Μ Γ MZero arg.(qaa_arg) Targ ->
      is_relevant typing Σ (forget_ctx Γ) (forget Targ) ->
      qconv0 qtyping Σ Μ Γ (qmkApps (qFix mfix idx) args) (qmkApps fn args) T

  (* Proof irrelevance & function eta *)

  | qconv_PI t u A :
      qtyping Σ Μ Γ MZero t A ->
      qtyping Σ Μ Γ MZero u A ->
      is_irrelevant typing Σ (forget_ctx Γ) (forget A) ->
      qconv0 qtyping Σ Μ Γ t u A

  | qconv_Eta_fun na ρ t u A B sA sB :
      qtyping Σ Μ Γ MZero A (qSort sA) ->
      Box (isSortRel sA na.(binder_relevance)) ->
      qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero B (qSort sB) ->
      qtyping Σ Μ Γ MZero t (qProd na ρ sA sB A B) ->
      qtyping Σ Μ Γ MZero u (qProd na ρ sA sB A B) ->
      qconv0 qtyping Σ Μ (qvass na ρ sA A :: Γ)
        (qApp na ρ sA sB (qlift0 1 A) (qlift 1 1 B) (qlift0 1 t) (qRel 0))
        (qApp na ρ sA sB (qlift0 1 A) (qlift 1 1 B) (qlift0 1 u) (qRel 0)) B ->
      qconv0 qtyping Σ Μ Γ t u (qProd na ρ sA sB A B)

  (* Universe lifting rules *)

  | qconv_Raise t u A s s' :
      qconv0 qtyping Σ Μ Γ t u A ->
      qtyping Σ Μ Γ MZero A (qSort s) ->
      wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
      qconv0 qtyping Σ Μ Γ t u (qUp s s' A)

  | qconv_Lower t u A s s' :
      qconv0 qtyping Σ Μ Γ t u (qUp s s' A) ->
      qtyping Σ Μ Γ MZero A (qSort s) ->
      wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
      qconv0 qtyping Σ Μ Γ t u A

  | qconv_Up A A' s s' t t' :
      wf_sort Σ s -> wf_sort Σ s' -> wf_sort Σ t -> wf_sort Σ t' ->
      eq_sort Σ s t -> eq_sort Σ s' t' ->
      leq_sort (global_ext_constraints Σ) s s' ->
      leq_sort (global_ext_constraints Σ) t t' ->
      qconv0 qtyping Σ Μ Γ A A' (qSort s) ->
      qconv0 qtyping Σ Μ Γ (qUp s s' A) (qUp t t' A') (qSort s')

  | qconv_Up_refl A s s' :
      qtyping Σ Μ Γ MZero A (qSort s) ->
      wf_sort Σ s' -> eq_sort Σ s s' ->
      qconv0 qtyping Σ Μ Γ (qUp s s' A) A (qSort s')

  | qconv_Up_up A s s' s'' :
      qtyping Σ Μ Γ MZero A (qSort s) ->
      wf_sort Σ s' -> wf_sort Σ s'' ->
      leq_sort (global_ext_constraints Σ) s s' ->
      leq_sort (global_ext_constraints Σ) s' s'' ->
      qconv0 qtyping Σ Μ Γ (qUp s' s'' (qUp s s' A)) (qUp s s'' A) (qSort s'').

  (** ** Phase 1.5 QTT [{0, ω}] Typing Judgment: [qtyping Σ Μ Γ σ t T]
      Every constructor computes its [qterm] head type deterministically with
      ZERO [forget] bridges. *)

  Inductive qtyping (Σ : global_env_ext) (Μ : qenv) : qcontext -> mult -> qterm -> qterm -> Type :=
  | qtype_Rel Γ σ n decl :
      wf_local Σ (forget_ctx Γ) ->
      nth_error Γ n = Some decl ->
      mult_le (eff_mode σ decl.(qd_sort)) decl.(qd_mult) = true ->
      qtyping Σ Μ Γ σ (qRel n) (qlift0 (S n) decl.(qd_type))

  | qtype_Sort Γ σ s :
      wf_local Σ (forget_ctx Γ) ->
      wf_sort Σ s ->
      qtyping Σ Μ Γ σ (qSort s) (qSort (Sort.super s))

  | qtype_Prod Γ σ na ρ A B s1 s2 :
      qtyping Σ Μ Γ MZero A (qSort s1) ->
      Box (isSortRel s1 na.(binder_relevance)) ->
      qtyping Σ Μ (qvass na ρ s1 A :: Γ) MZero B (qSort s2) ->
      qtyping Σ Μ Γ σ (qProd na ρ s1 s2 A B) (qSort (Sort.sort_of_product s1 s2))

  | qtype_Lambda Γ σ na ρ A t B s1 s2 :
      qtyping Σ Μ Γ MZero A (qSort s1) ->
      Box (isSortRel s1 na.(binder_relevance)) ->
      qtyping Σ Μ (qvass na ρ s1 A :: Γ) MZero B (qSort s2) ->
      qtyping Σ Μ (qvass na ρ s1 A :: Γ) (eff_mode σ s2) t B ->
      qtyping Σ Μ Γ σ (qLambda na ρ s1 s2 A B t) (qProd na ρ s1 s2 A B)

  | qtype_LetIn Γ σ na ρ b B t A s sA :
      qtyping Σ Μ Γ MZero B (qSort s) ->
      Box (isSortRel s na.(binder_relevance)) ->
      qtyping Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sA) ρ) s) b B ->
      qtyping Σ Μ (qvdef na ρ s b B :: Γ) MZero A (qSort sA) ->
      qtyping Σ Μ (qvdef na ρ s b B :: Γ) (eff_mode σ sA) t A ->
      qtyping Σ Μ Γ σ (qLetIn na ρ s sA b B t A) (qsubst1 b 0 A)

  | qtype_App Γ σ t na ρ A B sA sB u :
      qtyping Σ Μ Γ MZero A (qSort sA) ->
      Box (isSortRel sA na.(binder_relevance)) ->
      qtyping Σ Μ (qvass na ρ sA A :: Γ) MZero B (qSort sB) ->
      qtyping Σ Μ Γ (eff_mode σ sB) t (qProd na ρ sA sB A B) ->
      qtyping Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sB) ρ) sA) u A ->
      qtyping Σ Μ Γ σ (qApp na ρ sA sB A B t u) (qsubst1 u 0 B)

  | qtype_Const Γ σ cst u decl qT :
      wf_local Σ (forget_ctx Γ) ->
      declared_constant Σ cst decl ->
      consistent_instance_ext Σ decl.(cst_universes) u ->
      qenv_const_type Μ cst = Some qT ->
      forget qT = decl.(cst_type) ->
      mult_le (eff_mode σ (subst_instance_sort u (qenv_const_sort Μ cst)))
              (qenv_const_mult Μ cst) = true ->
      qtyping Σ Μ Γ σ (qConst cst u) (qsubst_instance u qT)

  | qtype_Ind Γ σ ind u args mdecl idecl qmdecl qidecl :
      wf_local Σ (forget_ctx Γ) ->
      qdeclared_inductive Σ Μ ind mdecl idecl qmdecl qidecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T)
        Γ MZero args (List.rev (qind_telescope qmdecl qidecl u)) ->
      qtyping Σ Μ Γ σ (qInd ind u args) (qSort (subst_instance_sort u idecl.(ind_sort)))

  | qtype_Construct Γ σ ind i u args mdecl idecl cdecl qmdecl qidecl qcdecl :
      wf_local Σ (forget_ctx Γ) ->
      qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      let ind_sort_u := subst_instance_sort u idecl.(ind_sort) in
      qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T)
        Γ (eff_mode σ ind_sort_u) args (List.rev (qcstr_telescope ind qmdecl qcdecl u)) ->
      qtyping Σ Μ Γ σ (qConstruct ind i u args)
        (qcstr_node_type ind qmdecl qcdecl u args)

  | qtype_Case Γ σ ci p c brs indices ps mdecl idecl qmdecl qidecl :
      let qpredctx := qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p in
      let qptm := qcase_motive qpredctx p in
      let ind_sort_u := subst_instance_sort p.(qpuinst) idecl.(ind_sort) in
      qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl ->
      qtyping Σ Μ (qpredctx ++ Γ) MZero p.(qpreturn) (qSort ps) ->
      qtyping Σ Μ Γ (eff_mode (eff_mode σ ps) ind_sort_u) c
        (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices)) ->
      qcase_side_conditions qtyping Σ Μ Γ ci p ps mdecl idecl qmdecl qidecl indices qpredctx ->
      qcase_branch_typing qtyping Σ Μ Γ (eff_mode σ ps) ci p ps mdecl idecl qmdecl qidecl qptm brs ->
      qtyping Σ Μ Γ MZero (qcase_type qpredctx p indices c) (qSort ps) ->
      qtyping Σ Μ Γ σ (qCase ci p c brs) (qcase_type qpredctx p indices c)

  | qtype_Proj Γ σ p c u mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args fm s :
      qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      fm = qpdecl.(qproj_mult) ->
      mult_le (eff_mode σ s) fm = true ->
      qtyping Σ Μ Γ (eff_mode σ s) c (qInd p.(proj_ind) u args) ->
      #|args| = ind_npars mdecl ->
      qctx_inst (fun m Γ' x T => qtyping Σ Μ Γ' m x T)
        Γ MZero args (List.rev (qsubst_instance_ctx u qmdecl.(qind_params))) ->
      qtyping Σ Μ Γ MZero (qsubst0 (c :: List.rev args) (qsubst_instance u qpdecl.(qproj_type))) (qSort s) ->
      eq_sort Σ (subst_instance_sort u pdecl.(proj_sort)) s ->
      qtyping Σ Μ Γ σ (qProj p u args fm s c)
        (qsubst0 (c :: List.rev args) (qsubst_instance u qpdecl.(qproj_type)))

  | qtype_Fix Γ σ mfix n decl :
      wf_local Σ (forget_ctx Γ) ->
      fix_guard Σ (forget_ctx Γ) (List.map (forget_def forget) mfix) ->
      nth_error mfix n = Some decl ->
      All (fun d =>
        qtyping Σ Μ Γ MZero d.(qdef_type) (qSort d.(qdef_sort)) ×
        Box (isSortRel d.(qdef_sort) d.(qdef_name).(binder_relevance))) mfix ->
      All (fun d =>
        qtyping Σ Μ (qfix_context mfix ++ Γ) (eff_mode (eff_mode σ decl.(qdef_sort)) d.(qdef_sort))
          d.(qdef_body) (qlift0 #|mfix| d.(qdef_type)) ×
        qtyping Σ Μ (qfix_context mfix ++ Γ) MZero
          (qlift0 #|mfix| d.(qdef_type)) (qSort d.(qdef_sort)) ×
        Box (isSortRel d.(qdef_sort) d.(qdef_name).(binder_relevance))) mfix ->
      wf_fixpoint Σ (List.map (forget_def forget) mfix) ->
      All (fun ob => on_obligation (typing Σ) (forget_ctx Γ) ob)
          (guard_obligations Σ (List.map (forget_def forget) mfix)) ->
      qtyping Σ Μ Γ σ (qFix mfix n) decl.(qdef_type)

  | qtype_Conv Γ σ t A B s :
      qtyping Σ Μ Γ σ t A ->
      qtyping Σ Μ Γ MZero B (qSort s) ->
      qconv0 qtyping Σ Μ Γ A B (qSort s) ->
      qtyping Σ Μ Γ σ t B

  | qtype_Up Γ σ A s s' :
      qtyping Σ Μ Γ MZero A (qSort s) ->
      wf_sort Σ s' ->
      leq_sort (global_ext_constraints Σ) s s' ->
      qtyping Σ Μ Γ σ (qUp s s' A) (qSort s')

  | qtype_Raise Γ σ t A s s' :
      qtyping Σ Μ Γ σ t A ->
      qtyping Σ Μ Γ MZero A (qSort s) ->
      wf_sort Σ s' ->
      leq_sort (global_ext_constraints Σ) s s' ->
      qtyping Σ Μ Γ σ t (qUp s s' A)

  | qtype_Lower Γ σ t A s s' :
      qtyping Σ Μ Γ σ t (qUp s s' A) ->
      qtyping Σ Μ Γ MZero A (qSort s) ->
      wf_sort Σ s' ->
      leq_sort (global_ext_constraints Σ) s s' ->
      qtyping Σ Μ Γ σ t A.

  Abbreviation qconv := (qconv0 qtyping).

  (** Well-formed global QTT constant environment. *)
  Definition wf_qenv (Σ : global_env_ext) (Μ : qenv) : Type :=
    forall c decl,
      declared_constant Σ c decl ->
      { qT : qterm &
        (qenv_const_type Μ c = Some qT) *
        (forget qT = decl.(cst_type)) *
        (forall u Γ, wf_local Σ (forget_ctx Γ) ->
           consistent_instance_ext Σ decl.(cst_universes) u ->
           qtyping Σ Μ Γ MZero (qsubst_instance u qT) (qSort (subst_instance_sort u (qenv_const_sort Μ c)))) *
        (forall body, decl.(cst_body) = Some body ->
           { qbody : qterm &
             (qenv_const_body Μ c = Some qbody) *
             (forget qbody = body) *
             (forall u Γ, wf_local Σ (forget_ctx Γ) ->
                consistent_instance_ext Σ decl.(cst_universes) u ->
                qtyping Σ Μ Γ (eff_mode (qenv_const_mult Μ c) (subst_instance_sort u (qenv_const_sort Μ c)))
                  (qsubst_instance u qbody) (qsubst_instance u qT)) }) }%type.

  (** ** Theorem 1: Simultaneous Soundness of Forgetful Translation into Rocq4All *)

  Lemma forget_qcase_side_conditions {Σ Μ Γ ci p ps mdecl idecl qmdecl qidecl indices qpredctx}
    (IHty : forall Γ0 σ0 t0 T0, qtyping Σ Μ Γ0 σ0 t0 T0 -> typing Σ (forget_ctx Γ0) (forget t0) (forget T0)) :
    qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl ->
    qpredctx = qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p ->
    qcase_side_conditions qtyping Σ Μ Γ ci p ps mdecl idecl qmdecl qidecl indices qpredctx ->
    case_side_conditions (fun Σ0 Γ0 => wf_local Σ0 Γ0) typing Σ (forget_ctx Γ) ci
      (forget_predicate p) ps mdecl idecl (List.map forget indices)
      (case_predicate_context ci.(ci_ind) mdecl idecl (forget_predicate p)).
  Proof.
    intros Hdi -> [Hnpars [Hwfpred [Hcons [Hwfpctx [Hconvpctx [Halim [Hrel [Hindinst [Hncof [Hnoeta [Hindeq Hsorteq]]]]]]]]]]].
    pose proof (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p
                  Hdi.(qdi_params_forget) Hdi.(qdi_indices_forget)) as Hfpctx.
    constructor.
    - exact Hnpars.
    - exact Hwfpred.
    - exact Hcons.
    - rewrite forget_ctx_app, Hfpctx in Hwfpctx. exact Hwfpctx.
    - pose proof (forget_qeq_context_upto_names Hconvpctx) as Hfc.
      rewrite (forget_qind_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl
                 Hdi.(qdi_params_forget) Hdi.(qdi_indices_forget)) in Hfc.
      exact Hfc.
    - exact Halim.
    - exact Hrel.
    - pose proof (qctx_inst_forget Hindinst (fun _ _ _ h => IHty _ _ _ _ h)) as Hfi.
      rewrite forget_ctx_rev,
              (forget_qind_telescope mdecl idecl qmdecl qidecl p.(qpuinst)
                 Hdi.(qdi_params_forget) Hdi.(qdi_indices_forget)),
              map_app in Hfi.
      exact Hfi.
    - exact Hncof.
    - exact Hnoeta.
    - unfold forget_predicate, forget_predicate_gen; cbn. rewrite Hindeq. reflexivity.
    - exact Hsorteq.
  Defined.

  Lemma forget_qcase_branch_typing_zip {Σ Γ ci mdecl idecl qmdecl qidecl p qpredctx}
    (Hpar : forget_ctx qmdecl.(qind_params) = mdecl.(ind_params))
    (Hind : forget_ctx qidecl.(qind_indices) = idecl.(ind_indices))
    (Hfptm : forget (qcase_motive qpredctx p) =
             case_motive (case_predicate_context ci.(ci_ind) mdecl idecl (forget_predicate p)) (forget_predicate p)) :
    forall k qcds cds brs,
      All2 (fun qcd cd =>
        (forget_ctx qcd.(qcstr_args) = cd.(cstr_args)) *
        (List.map forget qcd.(qcstr_indices) = cd.(cstr_indices)))%type qcds cds ->
      All2i (fun i qcd (br : qbranch qterm) =>
        qeq_context_upto_names br.(qb_ctx) (qcstr_branch_context ci.(ci_ind) qmdecl qcd) ×
        let qbrctxty := qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br (qcase_motive qpredctx p) i qcd in
        wf_local Σ (forget_ctx (qbrctxty.1 ++ Γ)) ×
        typing Σ (forget_ctx (qbrctxty.1 ++ Γ)) (forget br.(qb_body)) (forget qbrctxty.2) ×
        typing Σ (forget_ctx (qbrctxty.1 ++ Γ)) (forget qbrctxty.2) (tSort p.(qpsort)))
        k qcds brs ->
      forall ps, p.(qpsort) = ps ->
      All2i (fun i cd br =>
        eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cd) ×
        let brctxty := case_branch_type ci.(ci_ind) mdecl idecl (forget_predicate p) br
                         (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl (forget_predicate p)) (forget_predicate p)) i cd in
        wf_local Σ (forget_ctx Γ ,,, brctxty.1) ×
        typing Σ (forget_ctx Γ ,,, brctxty.1) br.(bbody) brctxty.2 ×
        typing Σ (forget_ctx Γ ,,, brctxty.1) brctxty.2 (tSort ps))
        k cds (List.map (forget_branch forget) brs).
  Proof.
    intros k qcds cds brs Hcf.
    revert k brs.
    induction Hcf as [| qcd cd qcds' cds' [Hcargs Hcidx] Hcf_rest IH];
      intros k [| br brs'] Hbrs ps Hps;
      inversion Hbrs as [| ? ? ? ? X Hrest]; subst; cbn [List.map]; constructor.
    - destruct X as [Heq [Hwf_b [Hbody' Hty_b']]].
      pose proof (forget_qeq_context_upto_names Heq) as Hfeq.
      rewrite (forget_qcstr_branch_context ci.(ci_ind) mdecl cd qmdecl qcd Hpar Hcargs) in Hfeq.
      pose proof (forget_qcase_branch_type ci.(ci_ind) mdecl idecl cd qmdecl qidecl qcd p br
                    (qcase_motive qpredctx p) k Hpar Hind Hcargs Hcidx) as Hfbty.
      rewrite Hfptm in Hfbty.
      set (brctxty := case_branch_type ci.(ci_ind) mdecl idecl (forget_predicate p) (forget_branch forget br)
                        (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl (forget_predicate p)) (forget_predicate p)) k cd) in *.
      assert (Hfb1 : forget_ctx (qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br (qcase_motive qpredctx p) k qcd).1 = brctxty.1)
        by exact (f_equal fst Hfbty).
      assert (Hfb2 : forget (qcase_branch_type ci.(ci_ind) mdecl idecl qmdecl qidecl p br (qcase_motive qpredctx p) k qcd).2 = brctxty.2)
        by exact (f_equal snd Hfbty).
      rewrite forget_ctx_app, Hfb1 in Hwf_b.
      rewrite forget_ctx_app, Hfb1, Hfb2 in Hbody'.
      rewrite forget_ctx_app, Hfb1, Hfb2 in Hty_b'.
      repeat split; assumption.
    - exact (IH (S k) brs' Hrest _ eq_refl).
  Qed.

  Lemma forget_qcase_branch_typing {Σ Μ Γ σ_br ci p ps mdecl idecl qmdecl qidecl qptm brs}
    (IHty : forall Γ0 σ0 t0 T0, qtyping Σ Μ Γ0 σ0 t0 T0 -> typing Σ (forget_ctx Γ0) (forget t0) (forget T0)) :
    qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl ->
    p.(qpsort) = ps ->
    qptm = qcase_motive (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p ->
    qcase_branch_typing qtyping Σ Μ Γ σ_br ci p ps mdecl idecl qmdecl qidecl qptm brs ->
    case_branch_typing (fun Σ0 Γ0 => wf_local Σ0 Γ0) typing Σ (forget_ctx Γ) ci
      (forget_predicate p) ps mdecl idecl
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl (forget_predicate p)) (forget_predicate p))
      (List.map (forget_branch forget) brs).
  Proof.
    intros Hdi Hps -> [Hwfbrs Hbrs].
    constructor; [exact Hwfbrs |].
    eapply (forget_qcase_branch_typing_zip Hdi.(qdi_params_forget) Hdi.(qdi_indices_forget));
      [rewrite forget_qcase_motive, (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p
                 Hdi.(qdi_params_forget) Hdi.(qdi_indices_forget)); reflexivity
      | exact Hdi.(qdi_ctors_forget)
      |
      | exact Hps].
    clear -IHty Hps Hbrs.
    induction Hbrs as [| i qcd br qcds brs' [Heq [Hwf_b [Hbody Hty_b]]] Hrest IH];
      constructor; [| exact IH].
    split; [exact Heq |].
    split; [exact Hwf_b |].
    split; [exact (IHty _ _ _ _ Hbody) |].
    rewrite <- Hps in Hty_b.
    exact (IHty _ _ _ _ Hty_b).
  Defined.

  Theorem forget_qconv_gen {Σ Μ}
    (IHty : forall Γ σ t T, qtyping Σ Μ Γ σ t T -> typing Σ (forget_ctx Γ) (forget t) (forget T)) :
    forall Γ t u T,
      qconv Σ Μ Γ t u T ->
      convSpec0 typing Σ (forget_ctx Γ) (forget t) (forget u) (forget T).
  Proof.
    fix IHc 5.
    intros Γ t u T H.
    destruct H as [
      t u v A Hcl H1 H2
    | t u A H1
    | t A Ht
    | t u A B s Htu HB HAB
    | s s' Hwf Hs Hs' Heq
    | c decl u u' qT Hwf Hdecl Hu Hu' Hcmp Hqt Hft
    | i u u' args args' mdecl idecl qmdecl qidecl Hwf Hdi Hu Hu' Hcmp Hargs
    | i k u u' args args' mdecl idecl cdecl qmdecl qidecl qcdecl Hwf Hdc Hu Hu' Hcmp Hargs
    | na na' ρ a a' b b' s1 s1' s2 s2' Hna Hs1 Hwfs1 Hs2 Hwfs2 Ha Hrel Hca Hcb
    | na na' ρ ty ty' codom codom' s s' s2 s2' t t' Hna Hs Hwfs Hs2 Hwfs2 Hty Hrel Hcty Hcc Hct
    | na na' ρ t t' ty ty' codom codom' s s' s2 s2' u u' Hna Hs Hwfs Hs2 Hwfs2 Ht Hty Hrel Hct Hcty Hcc Hcu
    | na na' ρ t t' u u' A A' B B' sA sA' sB sB' Hna HsA HwfsA HsB HwfsB HA Hrel HcA HcB Hct Hcu
    | ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl qmdecl qidecl
        qpredctx qptm qpredctx' qptm'
        Hdi Hps Hpret Hside Hbrty Hres Hpret' Hside' Hbrty' Htel Hcmp Hpctx Hcret Hcc Hcbrs Hright
    | p c c' u u' mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args args' fm s s'
        Hdp Hfm Hs Hwfs Hcmp Hu Hu' Hlen Hsty Hpars Hcc Heqs
    | na ρ A t a B sA sB na' A' B' sA' sB' HA Hrel HB Ht Ha Hlam
    | na ρ A t a B sA sB Ha HA Hrel Ht HB
    | i body decl Hwf Hnth Hbody
    | c decl body qbody qT u Hdecl Hcst Hft Hbd Hqbd Hfb
    | ci mdecl idecl cdecl qmdecl qidecl qcdecl c u args p ps brs br indices qpredctx qptm
        Hdc Hcmp Hrel Hc Hirr Hargs Hnode Hpret Hside Hbrs Hcty Hbr Hlen
    | p u pars fm s mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args u' arg T
        Hp Harg Hnth Hdp Hargs Hnode
    | mfix idx args narg fn arg Targ T Hfix Hunf Hctor Hnth Harg Hrel
    | t u A Ht Hu Hirr
    | na ρ t u A B sA sB HA Hrel HB Ht Hu Heta
    | t u A s s' Htu HA Hs' Hleq
    | t u A s s' Htu HA Hs' Hleq
    | A A' s s' t t' Hs Hs' Ht Ht' Hst Hs't' Hleq1 Hleq2 HAA'
    | A s s' HA Hs' Heq
    | A s s' s'' HA Hs' Hs'' Hleq1 Hleq2
    ].
    - (* qconv_Trans *) eapply conv_Trans; [exact Hcl | exact (IHc _ _ _ _ H1) | exact (IHc _ _ _ _ H2)].
    - (* qconv_Sym *) apply conv_Sym. exact (IHc _ _ _ _ H1).
    - (* qconv_Refl *) apply conv_Refl. exact (IHty _ _ _ _ Ht).
    - (* qconv_Conv *) eapply conv_Conv; [exact (IHc _ _ _ _ Htu) | exact (IHty _ _ _ _ HB) | exact (IHc _ _ _ _ HAB)].
    - (* qconv_Sort *) apply conv_Sort; [exact Hwf | exact Hs | exact Hs' | exact Heq].
    - (* qconv_Const *)
      cbn. rewrite forget_qsubst_instance, Hft.
      apply conv_Const; [exact Hwf | exact Hdecl | exact Hu | exact Hu' | exact Hcmp].
    - (* qconv_Ind *)
      cbn. eapply conv_Ind; [exact Hwf | exact Hdi.(qdi_pcuic) | exact Hu | exact Hu' | exact Hcmp |].
      pose proof (qconv_ctx_inst_forget Hargs (fun _ _ _ h => IHc _ _ _ _ h)) as Hfa.
      rewrite forget_ctx_rev,
              (forget_qind_telescope mdecl idecl qmdecl qidecl u
                 Hdi.(qdi_params_forget) Hdi.(qdi_indices_forget)) in Hfa.
      exact Hfa.
    - (* qconv_Construct *)
      rewrite (forget_qcstr_node_type i mdecl cdecl qmdecl qcdecl u args
                 Hdc.(qdc_ind).(qdi_params_forget) Hdc.(qdc_args_forget) Hdc.(qdc_indices_forget)).
      cbn. eapply conv_Construct; [exact Hwf | exact (qdeclared_constructor_pcuic Hdc) | exact Hu | exact Hu' | exact Hcmp |].
      pose proof (qconv_ctx_inst_forget Hargs (fun _ _ _ h => IHc _ _ _ _ h)) as Hfa.
      rewrite forget_ctx_rev,
              (forget_qcstr_telescope i mdecl cdecl qmdecl qcdecl u
                 Hdc.(qdc_ind).(qdi_params_forget) Hdc.(qdc_args_forget)) in Hfa.
      exact Hfa.
    - (* qconv_Prod *)
      cbn. eapply conv_Prod; try eassumption.
      + split; [exact tt | exists s1; split; [exact (IHty _ _ _ _ Ha) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHc _ _ _ _ Hca).
      + exact (IHc _ _ _ _ Hcb).
    - (* qconv_Lambda *)
      cbn. eapply conv_Lambda; try eassumption.
      + split; [exact tt | exists s; split; [exact (IHty _ _ _ _ Hty) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHc _ _ _ _ Hcty).
      + exact (IHc _ _ _ _ Hcc).
      + exact (IHc _ _ _ _ Hct).
    - (* qconv_LetIn *)
      cbn. rewrite forget_qsubst1.
      eapply conv_LetIn; try eassumption.
      + split; [exact (IHty _ _ _ _ Ht) | exists s; split; [exact (IHty _ _ _ _ Hty) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHc _ _ _ _ Hct).
      + exact (IHc _ _ _ _ Hcty).
      + exact (IHc _ _ _ _ Hcc).
      + exact (IHc _ _ _ _ Hcu).
    - (* qconv_App *)
      cbn. rewrite forget_qsubst1.
      eapply conv_App; try eassumption.
      + split; [exact tt | exists sA; split; [exact (IHty _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHc _ _ _ _ HcA).
      + exact (IHc _ _ _ _ HcB).
      + exact (IHc _ _ _ _ Hct).
      + exact (IHc _ _ _ _ Hcu).
    - (* qconv_Case *)
      rewrite !forget_qCase_eq.
      pose proof Hdi.(qdi_params_forget) as Hpar.
      pose proof Hdi.(qdi_indices_forget) as Hind.
      unfold qpredctx, qptm, qpredctx', qptm' in *.
      rewrite (forget_qcase_type _ p indices c),
              (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p Hpar Hind).
      assert (Hfbrs : conv_branches
                        (fun Γ0 t0 u0 A0 => convSpec0 typing Σ Γ0 t0 u0 A0)
                        (forget_ctx Γ) (forget_predicate p)
                        (List.map (forget_branch forget) brs)
                        (List.map (forget_branch forget) brs')
                        (List.map forget typs)).
      { clear -IHc Hcbrs.
        induction Hcbrs as [| br br' ty brs0 brs0' typs0 [Hbctx Hbbod] Hrest IH];
          cbn; constructor; [| exact IH].
        split.
        - exact (forget_qeq_context_upto_names Hbctx).
        - pose proof (IHc _ _ _ _ Hbbod) as Hfb.
          rewrite forget_ctx_app, forget_qinst_case_branch_context in Hfb.
          exact Hfb. }
      eapply conv_Case;
        [exact Hdi.(qdi_pcuic) | exact Hps | | | | | | | | | | exact Hfbrs |].
      + pose proof (IHty _ _ _ _ Hpret) as Hp0.
        rewrite forget_ctx_app,
                (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p Hpar Hind) in Hp0.
        exact Hp0.
      + exact (forget_qcase_side_conditions IHty Hdi eq_refl Hside).
      + exact (forget_qcase_branch_typing IHty Hdi (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd Hside))))))))))) eq_refl Hbrty).
      + pose proof (IHty _ _ _ _ Hres) as Hr0.
        rewrite (forget_qcase_type _ p indices c),
                (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p Hpar Hind) in Hr0.
        exact Hr0.
      + pose proof (IHty _ _ _ _ Hpret') as Hp0'.
        rewrite forget_ctx_app,
                (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p' Hpar Hind) in Hp0'.
        exact Hp0'.
      + exact (forget_qcase_side_conditions IHty Hdi eq_refl Hside').
      + exact (forget_qcase_branch_typing IHty Hdi (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd Hside'))))))))))) eq_refl Hbrty').
      + split.
        * pose proof (qconv_ctx_inst_forget Htel (fun _ _ _ h => IHc _ _ _ _ h)) as Hftel.
          rewrite forget_ctx_rev, (forget_qind_telescope mdecl idecl qmdecl qidecl p.(qpuinst) Hpar Hind),
                  !map_app in Hftel.
          exact Hftel.
        * split; [exact (box Hcmp) |].
          split.
          -- exact (forget_qeq_context_upto_names Hpctx).
          -- pose proof (IHc _ _ _ _ Hcret) as Hcr.
             rewrite forget_ctx_app, forget_qinst_case_predicate_context in Hcr.
             exact Hcr.
      + pose proof (IHc _ _ _ _ Hcc) as Hfc.
        cbn [forget] in Hfc. rewrite map_app in Hfc. exact Hfc.
      + pose proof (IHty _ _ _ _ Hright) as Hfr.
        rewrite forget_qCase_eq, (forget_qcase_type _ p indices c),
                (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p Hpar Hind) in Hfr.
        exact Hfr.
    - (* qconv_Proj *)
      cbn [forget].
      rewrite forget_qsubst0, forget_qsubst_instance, Hdp.(qdp_type_forget).
      cbn [List.map]. rewrite List.map_rev.
      eapply conv_Proj;
        [exact (qdeclared_projection_pcuic Hdp) | exact Hs | exact Hwfs | exact Hcmp | exact Hu | exact Hu'
        | rewrite length_map; exact Hlen | | | | exact Heqs].
      + pose proof (IHty _ _ _ _ Hsty) as Hfs.
        rewrite forget_qsubst0, forget_qsubst_instance, Hdp.(qdp_type_forget) in Hfs.
        cbn [List.map forget] in Hfs. rewrite List.map_rev in Hfs.
        exact Hfs.
      + pose proof (qconv_ctx_inst_forget Hpars (fun _ _ _ h => IHc _ _ _ _ h)) as Hfp.
        rewrite forget_ctx_rev, forget_qsubst_instance_ctx, Hdp.(qdp_ctor).(qdc_ind).(qdi_params_forget) in Hfp.
        exact Hfp.
      + exact (IHc _ _ _ _ Hcc).
    - (* qconv_Beta *)
      cbn. rewrite !forget_qsubst1.
      eapply conv_beta.
      + split; [exact tt | exists sA; split; [exact (IHty _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHty _ _ _ _ HB).
      + exact (IHty _ _ _ _ Ht).
      + exact (IHty _ _ _ _ Ha).
      + exact (IHty _ _ _ _ Hlam).
    - (* qconv_Zeta *)
      cbn. rewrite !forget_qsubst1.
      eapply conv_zeta.
      + split; [exact (IHty _ _ _ _ Ha) | exists sA; split; [exact (IHty _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHty _ _ _ _ Ht).
      + exact (IHty _ _ _ _ HB).
    - (* qconv_Rel *)
      cbn. rewrite !forget_qlift0.
      change (lift0 (S i) (forget decl.(qd_type))) with (lift0 (S i) (forget_decl decl).(decl_type)).
      eapply conv_rel; [exact Hwf | rewrite nth_error_forget_ctx, Hnth; reflexivity |].
      unfold forget_decl, forget_decl_gen; cbn. rewrite Hbody. reflexivity.
    - (* qconv_Delta *)
      cbn. rewrite !forget_qsubst_instance, Hft, Hfb.
      eapply conv_delta; [exact Hdecl | | exact Hbd].
      pose proof (IHty _ _ _ _ Hcst) as Hcst'.
      cbn in Hcst'. rewrite forget_qsubst_instance, Hft in Hcst'. exact Hcst'.
    - (* qconv_Iota *)
      rewrite forget_qCase_eq, forget_qiota_red.
      pose proof Hdc.(qdc_ind) as Hdi.
      pose proof Hdi.(qdi_params_forget) as Hpar.
      pose proof Hdi.(qdi_indices_forget) as Hind.
      unfold qpredctx, qptm in *.
      rewrite (forget_qcase_type _ p indices (qConstruct ci.(ci_ind) c u args)),
              (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p Hpar Hind).
      cbn [forget].
      eapply conv_iota_rel;
        [exact Hdi.(qdi_pcuic) | exact Hcmp | exact Hrel | | | exact Hdc.(qdc_cdecl) | | | | | | | |].
      + pose proof (IHty _ _ _ _ Hc) as Hfc.
        cbn [forget] in Hfc. rewrite map_app in Hfc. exact Hfc.
      + cbn [forget] in Hirr. rewrite map_app in Hirr. exact Hirr.
      + pose proof (qctx_inst_forget Hargs (fun _ _ _ h => IHty _ _ _ _ h)) as Hfa.
        rewrite forget_ctx_rev,
                (forget_qcstr_telescope ci.(ci_ind) mdecl cdecl qmdecl qcdecl p.(qpuinst) Hpar Hdc.(qdc_args_forget)) in Hfa.
        exact Hfa.
      + pose proof (f_equal forget Hnode) as Hfnode.
        rewrite (forget_qcstr_node_type ci.(ci_ind) mdecl cdecl qmdecl qcdecl p.(qpuinst) args
                   Hpar Hdc.(qdc_args_forget) Hdc.(qdc_indices_forget)) in Hfnode.
        cbn [forget] in Hfnode. rewrite map_app in Hfnode. exact Hfnode.
      + pose proof (IHty _ _ _ _ Hpret) as Hp0.
        rewrite forget_ctx_app,
                (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p Hpar Hind) in Hp0.
        exact Hp0.
      + exact (forget_qcase_side_conditions IHty Hdi eq_refl Hside).
      + exact (forget_qcase_branch_typing IHty Hdi (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd Hside))))))))))) eq_refl Hbrs).
      + pose proof (IHty _ _ _ _ Hcty) as Hfcty.
        rewrite (forget_qcase_type _ p indices (qConstruct ci.(ci_ind) c u args)),
                (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p Hpar Hind) in Hfcty.
        exact Hfcty.
      + rewrite nth_error_map, Hbr. reflexivity.
      + rewrite length_map.
        unfold forget_branch; cbn [bcontext].
        change (List.map (forget_decl_gen forget) br.(qb_ctx)) with (forget_ctx br.(qb_ctx)).
        rewrite forget_qcontext_assumptions. exact Hlen.
    - (* qconv_Proj_red *)
      cbn [forget].
      eapply conv_proj.
      + exact (IHty _ _ _ _ Hp).
      + exact (IHty _ _ _ _ Harg).
      + rewrite nth_error_map, Hnth. reflexivity.
      + exact (qdeclared_projection_pcuic Hdp).
      + pose proof (qctx_inst_forget Hargs (fun _ _ _ h => IHty _ _ _ _ h)) as Hfa.
        rewrite forget_ctx_rev,
                (forget_qcstr_telescope p.(proj_ind) mdecl cdecl qmdecl qcdecl u
                   Hdp.(qdp_ctor).(qdc_ind).(qdi_params_forget) Hdp.(qdp_ctor).(qdc_args_forget)) in Hfa.
        exact Hfa.
      + pose proof (f_equal forget Hnode) as Hfnode.
        rewrite (forget_qcstr_node_type p.(proj_ind) mdecl cdecl qmdecl qcdecl u args
                   Hdp.(qdp_ctor).(qdc_ind).(qdi_params_forget)
                   Hdp.(qdp_ctor).(qdc_args_forget)
                   Hdp.(qdp_ctor).(qdc_indices_forget)) in Hfnode.
        exact Hfnode.
    - (* qconv_Fix_red *)
      rewrite !forget_qmkApps.
      eapply conv_fix; [| exact (forget_qunfold_fix _ _ _ _ Hunf) | | | | exact Hrel].
      + pose proof (IHty _ _ _ _ Hfix) as Hfix'. rewrite forget_qmkApps in Hfix'. exact Hfix'.
      + rewrite map_map. unfold forget_app_annot; cbn.
        rewrite <- map_map.
        apply forget_is_qconstructor. exact Hctor.
      + rewrite nth_error_map, Hnth. reflexivity.
      + exact (IHty _ _ _ _ Harg).
    - (* qconv_PI *)
      eapply conv_PI; [exact (IHty _ _ _ _ Ht) | exact (IHty _ _ _ _ Hu) | exact Hirr].
    - (* qconv_Eta_fun *)
      cbn. eapply conv_η_fun.
      + split; [exact tt | exists sA; split; [exact (IHty _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHty _ _ _ _ HB).
      + exact (IHty _ _ _ _ Ht).
      + exact (IHty _ _ _ _ Hu).
      + pose proof (IHc _ _ _ _ Heta) as Heta'.
        cbn in Heta'. rewrite !forget_qlift0, forget_qlift in Heta'. exact Heta'.
    - (* qconv_Raise *)
      cbn. eapply conv_Raise; [exact (IHc _ _ _ _ Htu) | exact (IHty _ _ _ _ HA) | exact Hs' | exact Hleq].
    - (* qconv_Lower *)
      eapply conv_Lower; [exact (IHc _ _ _ _ Htu) | exact (IHty _ _ _ _ HA) | exact Hs' | exact Hleq].
    - (* qconv_Up *)
      cbn. eapply conv_Up; try eassumption. exact (IHc _ _ _ _ HAA').
    - (* qconv_Up_refl *)
      cbn. eapply conv_up_refl; [exact (IHty _ _ _ _ HA) | exact Hs' | exact Heq].
    - (* qconv_Up_up *)
      cbn. eapply conv_up_up; [exact (IHty _ _ _ _ HA) | exact Hs' | exact Hs'' | exact Hleq1 | exact Hleq2].
  Defined.

  Theorem forget_typing {Σ Μ Γ σ t T} :
    qtyping Σ Μ Γ σ t T ->
    typing Σ (forget_ctx Γ) (forget t) (forget T).
  Proof.
    revert Γ σ t T.
    fix IH 5.
    intros Γ0 σ0 t0 T0 H. destruct H as [
      Γ σ n decl Hwf Hnth Hle
    | Γ σ s Hwf Hs
    | Γ σ na ρ A B s1 s2 HA Hrel HB
    | Γ σ na ρ A t B s1 s2 HA Hrel HB Ht
    | Γ σ na ρ b B t A s sA HB Hrel Hb HA Ht
    | Γ σ t na ρ A B sA sB u HA Hrel HB Ht Hu
    | Γ σ cst u decl qT Hwf Hdecl Hinst Hqt Hft Hle
    | Γ σ ind u args mdecl idecl qmdecl qidecl Hwf Hdi Hinst Hargs
    | Γ σ ind i u args mdecl idecl cdecl qmdecl qidecl qcdecl Hwf Hdc Hinst ind_sort_u Hargs
    | Γ σ ci p c brs indices ps mdecl idecl qmdecl qidecl qpredctx qptm ind_sort_u
        Hdi Hpret Hc Hside Hbrs Hcty
    | Γ σ p c u mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args fm s
        Hdp Hinst Hfm Hle Hc Hlen Hpars Hsty Heqs
    | Γ σ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
    | Γ σ t A B s Ht HB Hconv
    | Γ σ A s s' HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    ].
    - (* qtype_Rel *)
      cbn. rewrite forget_qlift0.
      change (lift0 (S n) (forget decl.(qd_type))) with (lift0 (S n) (forget_decl decl).(decl_type)).
      eapply type_Rel; [exact (wf_local_c_of_wf_local Hwf) |].
      rewrite nth_error_forget_ctx, Hnth. reflexivity.
    - (* qtype_Sort *)
      cbn. apply type_Sort; [exact (wf_local_c_of_wf_local Hwf) | exact Hs].
    - (* qtype_Prod *)
      cbn. eapply type_Prod.
      + split; [exact tt | exists s1; split; [exact (IH _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IH _ _ _ _ HB).
    - (* qtype_Lambda *)
      cbn. eapply type_Lambda.
      + split; [exact tt | exists s1; split; [exact (IH _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IH _ _ _ _ HB).
      + exact (IH _ _ _ _ Ht).
    - (* qtype_LetIn *)
      cbn. rewrite forget_qsubst1.
      eapply type_LetIn.
      + split; [exact (IH _ _ _ _ Hb) | exists s; split; [exact (IH _ _ _ _ HB) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IH _ _ _ _ HA).
      + exact (IH _ _ _ _ Ht).
    - (* qtype_App *)
      cbn. rewrite forget_qsubst1.
      eapply type_App.
      + split; [exact tt | exists sA; split; [exact (IH _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IH _ _ _ _ HB).
      + exact (IH _ _ _ _ Ht).
      + exact (IH _ _ _ _ Hu).
    - (* qtype_Const *)
      cbn. rewrite forget_qsubst_instance, Hft.
      apply type_Const; [exact (wf_local_c_of_wf_local Hwf) | exact Hdecl | exact Hinst].
    - (* qtype_Ind *)
      cbn. eapply type_Ind; [exact (wf_local_c_of_wf_local Hwf) | exact Hdi.(qdi_pcuic) | exact Hinst |].
      pose proof (qctx_inst_forget Hargs (fun _ _ _ h => IH _ _ _ _ h)) as Hfa.
      rewrite forget_ctx_rev,
              (forget_qind_telescope mdecl idecl qmdecl qidecl u
                 Hdi.(qdi_params_forget) Hdi.(qdi_indices_forget)) in Hfa.
      exact Hfa.
    - (* qtype_Construct *)
      rewrite (forget_qcstr_node_type ind mdecl cdecl qmdecl qcdecl u args
                 Hdc.(qdc_ind).(qdi_params_forget) Hdc.(qdc_args_forget) Hdc.(qdc_indices_forget)).
      cbn. eapply type_Construct; [exact (wf_local_c_of_wf_local Hwf) | exact (qdeclared_constructor_pcuic Hdc) | exact Hinst |].
      pose proof (qctx_inst_forget Hargs (fun _ _ _ h => IH _ _ _ _ h)) as Hfa.
      rewrite forget_ctx_rev,
              (forget_qcstr_telescope ind mdecl cdecl qmdecl qcdecl u
                 Hdc.(qdc_ind).(qdi_params_forget) Hdc.(qdc_args_forget)) in Hfa.
      exact Hfa.
    - (* qtype_Case *)
      rewrite forget_qCase_eq.
      pose proof Hdi.(qdi_params_forget) as Hpar.
      pose proof Hdi.(qdi_indices_forget) as Hind.
      unfold qpredctx, qptm in *.
      rewrite (forget_qcase_type _ p indices c),
              (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p Hpar Hind).
      eapply type_Case;
        [exact Hdi.(qdi_pcuic) | | | | |].
      + pose proof (IH _ _ _ _ Hpret) as Hp0.
        rewrite forget_ctx_app,
                (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p Hpar Hind) in Hp0.
        exact Hp0.
      + pose proof (IH _ _ _ _ Hc) as Hfc.
        cbn [forget] in Hfc. rewrite map_app in Hfc. exact Hfc.
      + apply case_side_conditions_c_of.
        exact (forget_qcase_side_conditions IH Hdi eq_refl Hside).
      + apply case_branch_typing_c_of.
        exact (forget_qcase_branch_typing IH Hdi (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd Hside))))))))))) eq_refl Hbrs).
      + pose proof (IH _ _ _ _ Hcty) as Hfcty.
        rewrite (forget_qcase_type _ p indices c),
                (forget_qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p Hpar Hind) in Hfcty.
        exact Hfcty.
    - (* qtype_Proj *)
      cbn [forget].
      rewrite forget_qsubst0, forget_qsubst_instance, Hdp.(qdp_type_forget).
      cbn [List.map]. rewrite List.map_rev.
      eapply type_Proj;
        [exact (qdeclared_projection_pcuic Hdp) | exact Hinst | exact (IH _ _ _ _ Hc)
        | rewrite length_map; exact Hlen | | | exact Heqs].
      + pose proof (qctx_inst_forget Hpars (fun _ _ _ h => IH _ _ _ _ h)) as Hfp.
        rewrite forget_ctx_rev, forget_qsubst_instance_ctx,
                Hdp.(qdp_ctor).(qdc_ind).(qdi_params_forget) in Hfp.
        exact Hfp.
      + pose proof (IH _ _ _ _ Hsty) as Hfs.
        rewrite forget_qsubst0, forget_qsubst_instance, Hdp.(qdp_type_forget) in Hfs.
        cbn [List.map forget] in Hfs. rewrite List.map_rev in Hfs.
        exact Hfs.
    - (* qtype_Fix *)
      cbn. change (forget decl.(qdef_type)) with (forget_def forget decl).(dtype).
      eapply type_Fix; try eassumption.
      + exact (wf_local_c_of_wf_local Hwf).
      + rewrite nth_error_map, Hnth. reflexivity.
      + apply all_def_type_c_of.
        clear -IH Htypes.
        induction Htypes as [| d ds [Hd Hrel] Hrest IHt]; cbn; constructor; [| exact IHt].
        unfold on_def_type; cbn.
        split; [exact tt | exists d.(qdef_sort); split; [exact (IH _ _ _ _ Hd) | exact (box_map (conj eq_refl) Hrel)]].
      + apply all_def_body_c_of.
        rewrite <- forget_qfix_context.
        assert (Hflen : #|forget_ctx (qfix_context mfix)| = #|mfix|).
        { rewrite forget_ctx_length. unfold qfix_context. rewrite List.length_rev, mapi_length. reflexivity. }
        revert Hbodies Hflen. generalize (qfix_context mfix) as fctx. intros fctx Hbodies Hflen.
        rewrite <- Hflen in Hbodies.
        clear -IH Hbodies.
        induction Hbodies as [| d ds [Hb [Ht Hrel]] Hrest IHb]; cbn; constructor; [| exact IHb].
        unfold on_def_body; cbn.
        pose proof (IH _ _ _ _ Hb) as Hb'.
        pose proof (IH _ _ _ _ Ht) as Ht'.
        rewrite forget_ctx_app, forget_qlift0 in Hb', Ht'.
        split; [exact Hb' | exists d.(qdef_sort); split; [exact Ht' | exact (box_map (conj I) Hrel)]].
    - (* qtype_Conv *)
      eapply type_Conv; [exact (IH _ _ _ _ Ht) | exact (IH _ _ _ _ HB) | exact (forget_qconv_gen IH _ _ _ _ Hconv)].
    - (* qtype_Up *)
      cbn. eapply type_Up; [exact (IH _ _ _ _ HA) | exact Hs' | exact Hleq].
    - (* qtype_Raise *)
      cbn. eapply type_Raise; [exact (IH _ _ _ _ Ht) | exact (IH _ _ _ _ HA) | exact Hs' | exact Hleq].
    - (* qtype_Lower *)
      eapply type_Lower; [exact (IH _ _ _ _ Ht) | exact (IH _ _ _ _ HA) | exact Hs' | exact Hleq].
  Qed.

  Theorem forget_qconv {Σ Μ Γ t u T} :
    qconv Σ Μ Γ t u T ->
    convSpec0 typing Σ (forget_ctx Γ) (forget t) (forget u) (forget T).
  Proof.
    apply forget_qconv_gen. exact (@forget_typing Σ Μ).
  Qed.

  (** ** Theorem 2: Mode Monotonicity ([σ' <= σ]) *)

  Theorem qtyping_mode_mono {Σ Μ Γ σ σ' t T} :
    mult_le σ' σ = true ->
    qtyping Σ Μ Γ σ t T ->
    qtyping Σ Μ Γ σ' t T.
  Proof.
    intros Hle H. revert σ' Hle. revert Γ σ t T H.
    fix IH 5.
    intros Γ0 σ0 t0 T0 H σ' Hle.
    destruct H as [
      Γ σ n decl Hwf Hnth Hml
    | Γ σ s Hwf Hs
    | Γ σ na ρ A B s1 s2 HA Hrel HB
    | Γ σ na ρ A t B s1 s2 HA Hrel HB Ht
    | Γ σ na ρ b B t A s sA HB Hrel Hb HA Ht
    | Γ σ t na ρ A B sA sB u HA Hrel HB Ht Hu
    | Γ σ cst u decl qT Hwf Hdecl Hinst Hqt Hft Hml
    | Γ σ ind u args mdecl idecl qmdecl qidecl Hwf Hdi Hinst Hargs
    | Γ σ ind i u args mdecl idecl cdecl qmdecl qidecl qcdecl Hwf Hdc Hinst ind_sort_u Hargs
    | Γ σ ci p c brs indices ps mdecl idecl qmdecl qidecl qpredctx qptm ind_sort_u
        Hdi Hpret Hc Hside [Hwfbrs Hbrs] Hcty
    | Γ σ p c u mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl args fm s
        Hdp Hinst Hfm Hml Hc Hlen Hpars Hsty Heqs
    | Γ σ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
    | Γ σ t A B s Ht HB Hconv
    | Γ σ A s s' HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    ].
    - eapply qtype_Rel; try eassumption.
      eapply mult_le_trans; [apply eff_mode_mono; exact Hle | exact Hml].
    - eapply qtype_Sort; eassumption.
    - eapply qtype_Prod; eassumption.
    - eapply qtype_Lambda; try eassumption.
      exact (IH _ _ _ _ Ht _ (eff_mode_mono _ _ _ Hle)).
    - eapply qtype_LetIn; try eassumption.
      + exact (IH _ _ _ _ Hb _ (eff_mode_mono _ _ _ (mult_mul_mono _ _ _ _ (eff_mode_mono _ _ _ Hle) (mult_le_refl _)))).
      + exact (IH _ _ _ _ Ht _ (eff_mode_mono _ _ _ Hle)).
    - eapply qtype_App; try eassumption.
      + exact (IH _ _ _ _ Ht _ (eff_mode_mono _ _ _ Hle)).
      + exact (IH _ _ _ _ Hu _ (eff_mode_mono _ _ _ (mult_mul_mono _ _ _ _ (eff_mode_mono _ _ _ Hle) (mult_le_refl _)))).
    - eapply qtype_Const; try eassumption.
      eapply mult_le_trans; [apply eff_mode_mono; exact Hle | exact Hml].
    - eapply qtype_Ind; eassumption.
    - eapply qtype_Construct; try eassumption.
      eapply qctx_inst_mono; [apply eff_mode_mono; exact Hle | exact Hargs |].
      intros m m' x T Hmm' Hx. exact (IH _ _ _ _ Hx _ Hmm').
    - eapply qtype_Case; try eassumption.
      + exact (IH _ _ _ _ Hc _ (eff_mode_mono _ _ _ (eff_mode_mono _ _ _ Hle))).
      + split; [exact Hwfbrs |].
        unfold qptm, qpredctx in *.
        clear -IH Hle Hbrs.
        induction Hbrs as [| i qcd br qcds brs' [Heq [Hwf_b [Hbody Hty_b]]] Hrest IHrest];
          constructor; [| exact IHrest].
        split; [exact Heq |]. split; [exact Hwf_b |].
        split; [exact (IH _ _ _ _ Hbody _ (eff_mode_mono _ _ _ Hle)) | exact Hty_b].
    - eapply qtype_Proj; try eassumption.
      + eapply mult_le_trans; [apply eff_mode_mono; exact Hle | exact Hml].
      + exact (IH _ _ _ _ Hc _ (eff_mode_mono _ _ _ Hle)).
    - eapply qtype_Fix; try eassumption.
      revert Hbodies. generalize (qfix_context mfix) as fctx. generalize #|mfix| as k.
      intros k fctx Hbodies.
      clear -IH Hle Hbodies.
      induction Hbodies as [| d ds [Hb [Ht Hrel]] Hrest IHb]; constructor; [| exact IHb].
      split; [exact (IH _ _ _ _ Hb _ (eff_mode_mono _ _ _ (eff_mode_mono _ _ _ Hle))) | split; [exact Ht | exact Hrel]].
    - eapply qtype_Conv; [exact (IH _ _ _ _ Ht _ Hle) | exact HB | exact Hconv].
    - eapply qtype_Up; eauto.
    - eapply qtype_Raise; [exact (IH _ _ _ _ Ht _ Hle) | exact HA | exact Hs' | exact Hleq].
    - eapply qtype_Lower; [exact (IH _ _ _ _ Ht _ Hle) | exact HA | exact Hs' | exact Hleq].
  Qed.

  (** ** Uniqueness of QTT Head Types ([qhead_type_unique])
      Mirrors Rocq4All's [PCUICAnnotatedTypingUnique.head_type_unique]:
      every syntax-directed typing rule fixes a unique [qterm] head type! *)

  Lemma lookup_env_In_nodup (Σ : global_env) kn d :
    NoDup (List.map fst Σ.(declarations)) ->
    In (kn, d) Σ.(declarations) ->
    lookup_env Σ kn = Some d.
  Proof.
    unfold lookup_env.
    generalize Σ.(declarations) as decls. clear Σ.
    induction decls as [| [kn' d'] rest IH]; intros Hnd Hin; cbn in *.
    - destruct Hin.
    - inversion Hnd; subst.
      destruct (eqb_spec kn kn') as [<- | Hneq].
      + destruct Hin as [Heq | Hin].
        * injection Heq as ->. reflexivity.
        * exfalso. apply H1. apply in_map_iff. exists (kn, d). split; [reflexivity | exact Hin].
      + destruct Hin as [Heq | Hin].
        * injection Heq as -> _. contradiction.
        * apply IH; assumption.
  Qed.

  Lemma qdeclared_inductive_inj_nodup {Σ : global_env_ext} {Μ ind md1 id1 qmd1 qid1 md2 id2 qmd2 qid2} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qdeclared_inductive Σ Μ ind md1 id1 qmd1 qid1 ->
    qdeclared_inductive Σ Μ ind md2 id2 qmd2 qid2 ->
    md1 = md2 /\ id1 = id2 /\ qmd1 = qmd2 /\ qid1 = qid2.
  Proof.
    intros Hnd H1 H2.
    destruct H1.(qdi_pcuic) as [Hm1 Hi1], H2.(qdi_pcuic) as [Hm2 Hi2].
    apply (lookup_env_In_nodup Σ.1 _ _ Hnd) in Hm1.
    apply (lookup_env_In_nodup Σ.1 _ _ Hnd) in Hm2.
    rewrite Hm1 in Hm2. injection Hm2 as <-.
    rewrite Hi1 in Hi2. injection Hi2 as <-.
    pose proof H1.(qdi_mind) as Hqm1. rewrite H2.(qdi_mind) in Hqm1. injection Hqm1 as <-.
    pose proof H1.(qdi_body) as Hqi1. rewrite H2.(qdi_body) in Hqi1. injection Hqi1 as <-.
    repeat split.
  Qed.

  Lemma qdeclared_constructor_inj_nodup {Σ : global_env_ext} {Μ c md1 id1 cd1 qmd1 qid1 qcd1 md2 id2 cd2 qmd2 qid2 qcd2} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qdeclared_constructor Σ Μ c md1 id1 cd1 qmd1 qid1 qcd1 ->
    qdeclared_constructor Σ Μ c md2 id2 cd2 qmd2 qid2 qcd2 ->
    md1 = md2 /\ id1 = id2 /\ cd1 = cd2 /\ qmd1 = qmd2 /\ qid1 = qid2 /\ qcd1 = qcd2.
  Proof.
    intros Hnd H1 H2.
    destruct (qdeclared_inductive_inj_nodup Hnd H1.(qdc_ind) H2.(qdc_ind)) as [-> [-> [-> ->]]].
    pose proof H1.(qdc_cdecl) as Hc1. rewrite H2.(qdc_cdecl) in Hc1. injection Hc1 as <-.
    pose proof H1.(qdc_qcdecl) as Hqc1. rewrite H2.(qdc_qcdecl) in Hqc1. injection Hqc1 as <-.
    repeat split.
  Qed.

  Lemma qdeclared_projection_inj_nodup {Σ : global_env_ext}
    {Μ p md1 id1 cd1 pd1 qmd1 qid1 qcd1 qpd1 md2 id2 cd2 pd2 qmd2 qid2 qcd2 qpd2} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qdeclared_projection Σ Μ p md1 id1 cd1 pd1 qmd1 qid1 qcd1 qpd1 ->
    qdeclared_projection Σ Μ p md2 id2 cd2 pd2 qmd2 qid2 qcd2 qpd2 ->
    md1 = md2 /\ id1 = id2 /\ cd1 = cd2 /\ pd1 = pd2 /\
    qmd1 = qmd2 /\ qid1 = qid2 /\ qcd1 = qcd2 /\ qpd1 = qpd2.
  Proof.
    intros Hnd H1 H2.
    destruct (qdeclared_constructor_inj_nodup Hnd H1.(qdp_ctor) H2.(qdp_ctor))
      as [-> [-> [-> [-> [-> ->]]]]].
    pose proof H1.(qdp_pdecl) as Hp1. rewrite H2.(qdp_pdecl) in Hp1. injection Hp1 as <-.
    pose proof H1.(qdp_qpdecl) as Hqp1. rewrite H2.(qdp_qpdecl) in Hqp1. injection Hqp1 as <-.
    repeat split.
  Qed.

  Inductive qhead_type (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext) : qterm -> qterm -> Type :=
  | qhead_Rel n decl :
      nth_error Γ n = Some decl ->
      qhead_type Σ Μ Γ (qRel n) (qlift0 (S n) decl.(qd_type))
  | qhead_Sort s :
      qhead_type Σ Μ Γ (qSort s) (qSort (Sort.super s))
  | qhead_Prod na ρ s1 s2 A B :
      qhead_type Σ Μ Γ (qProd na ρ s1 s2 A B) (qSort (Sort.sort_of_product s1 s2))
  | qhead_Lambda na ρ s1 s2 A B t :
      qhead_type Σ Μ Γ (qLambda na ρ s1 s2 A B t) (qProd na ρ s1 s2 A B)
  | qhead_LetIn na ρ s sA b B t A :
      qhead_type Σ Μ Γ (qLetIn na ρ s sA b B t A) (qsubst1 b 0 A)
  | qhead_App na ρ sA sB A B f u :
      qhead_type Σ Μ Γ (qApp na ρ sA sB A B f u) (qsubst1 u 0 B)
  | qhead_Const cst u qT :
      qenv_const_type Μ cst = Some qT ->
      qhead_type Σ Μ Γ (qConst cst u) (qsubst_instance u qT)
  | qhead_Ind ind u args mdecl idecl qmdecl qidecl :
      qdeclared_inductive Σ Μ ind mdecl idecl qmdecl qidecl ->
      qhead_type Σ Μ Γ (qInd ind u args) (qSort (subst_instance_sort u idecl.(ind_sort)))
  | qhead_Construct ind i u args mdecl idecl cdecl qmdecl qidecl qcdecl :
      qdeclared_constructor Σ Μ (ind, i) mdecl idecl cdecl qmdecl qidecl qcdecl ->
      qhead_type Σ Μ Γ (qConstruct ind i u args)
        (qcstr_node_type ind qmdecl qcdecl u args)
  | qhead_Case ci p c brs indices mdecl idecl qmdecl qidecl :
      qdeclared_inductive Σ Μ ci.(ci_ind) mdecl idecl qmdecl qidecl ->
      p.(qpindices) = indices ->
      qhead_type Σ Μ Γ (qCase ci p c brs)
        (qcase_type (qcase_predicate_context ci.(ci_ind) mdecl idecl qmdecl qidecl p) p indices c)
  | qhead_Proj p u args fm s c mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl :
      qdeclared_projection Σ Μ p mdecl idecl cdecl pdecl qmdecl qidecl qcdecl qpdecl ->
      qhead_type Σ Μ Γ (qProj p u args fm s c)
        (qsubst0 (c :: List.rev args) (qsubst_instance u qpdecl.(qproj_type)))
  | qhead_Fix mfix n decl :
      nth_error mfix n = Some decl ->
      qhead_type Σ Μ Γ (qFix mfix n) decl.(qdef_type)
  | qhead_Up s s' A :
      qhead_type Σ Μ Γ (qUp s s' A) (qSort s').

  Theorem qhead_type_unique {Σ : global_env_ext} {Μ Γ t A B} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    qhead_type Σ Μ Γ t A ->
    qhead_type Σ Μ Γ t B ->
    A = B.
  Proof.
    intros Hnd HA HB.
    destruct HA; inversion HB; subst; try reflexivity; try congruence.
    - match goal with Hq : qdeclared_inductive Σ Μ ind _ _ _ _ |- _ =>
        destruct (qdeclared_inductive_inj_nodup Hnd q Hq) as [_ [-> _]]
      end; reflexivity.
    - match goal with Hq : qdeclared_constructor Σ Μ (ind, i) _ _ _ _ _ _ |- _ =>
        destruct (qdeclared_constructor_inj_nodup Hnd q Hq) as [_ [_ [_ [-> [_ ->]]]]]
      end; reflexivity.
    - match goal with Hq : qdeclared_inductive Σ Μ ci.(ci_ind) _ _ _ _ |- _ =>
        destruct (qdeclared_inductive_inj_nodup Hnd q Hq) as [-> [-> [-> ->]]]
      end; reflexivity.
    - match goal with Hq : qdeclared_projection Σ Μ p _ _ _ _ _ _ _ _ |- _ =>
        destruct (qdeclared_projection_inj_nodup Hnd q Hq) as [_ [_ [_ [_ [_ [_ [_ ->]]]]]]]
      end; reflexivity.
  Qed.

  (** ** Theorem 3: Formal Phase 1.5 Anti-Leakage Theorems *)

  Lemma qtype_Rel_inv {Σ Μ Γ σ n T} :
    qtyping Σ Μ Γ σ (qRel n) T ->
    exists decl, nth_error Γ n = Some decl /\
                 mult_le (eff_mode σ decl.(qd_sort)) decl.(qd_mult) = true.
  Proof.
    intros H. remember (qRel n) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as ->. exists decl. split; assumption.
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
  Qed.

  Theorem no_erased_var_at_runtime {Σ Μ Γ n decl T} :
    nth_error Γ n = Some decl ->
    decl.(qd_mult) = MZero ->
    Sort.is_propositional decl.(qd_sort) = false ->
    qtyping Σ Μ Γ MMany (qRel n) T -> False.
  Proof.
    intros Hnth Hm Hsort Hty.
    destruct (qtype_Rel_inv Hty) as [decl' [Hnth' Hle]].
    rewrite Hnth in Hnth'. injection Hnth' as ->.
    rewrite Hm in Hle.
    eapply eff_mode_le_zero_absurd; eassumption.
  Qed.

  Lemma qtype_Const_inv {Σ Μ Γ σ cst u T} :
    qtyping Σ Μ Γ σ (qConst cst u) T ->
    mult_le (eff_mode σ (subst_instance_sort u (qenv_const_sort Μ cst)))
            (qenv_const_mult Μ cst) = true.
  Proof.
    intros H. remember (qConst cst u) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> ->. assumption.
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
  Qed.

  Theorem no_erased_const_at_runtime {Σ Μ Γ cst u T} :
    qenv_const_mult Μ cst = MZero ->
    Sort.is_propositional (qenv_const_sort Μ cst) = false ->
    qtyping Σ Μ Γ MMany (qConst cst u) T -> False.
  Proof.
    intros Hm Hsort Hty.
    pose proof (qtype_Const_inv Hty) as Hle.
    rewrite Hm, eff_mode_subst_instance in Hle.
    eapply eff_mode_le_zero_absurd; eassumption.
  Qed.

  Lemma qtype_Proj_inv {Σ Μ Γ σ p u pars fm s c T} :
    qtyping Σ Μ Γ σ (qProj p u pars fm s c) T ->
    fm = qenv_proj_mult Μ p /\ mult_le (eff_mode σ s) fm = true.
  Proof.
    intros H. remember (qProj p u pars fm s c) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> -> -> ->.
      rewrite (qdeclared_projection_mult q). split; assumption.
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
  Qed.

  Theorem no_erased_proj_at_runtime {Σ Μ Γ p u pars fm s c T} :
    qenv_proj_mult Μ p = MZero ->
    Sort.is_propositional s = false ->
    qtyping Σ Μ Γ MMany (qProj p u pars fm s c) T -> False.
  Proof.
    intros Hm Hsort Hty.
    destruct (qtype_Proj_inv Hty) as [Hfm Hle].
    rewrite Hfm, Hm in Hle.
    eapply eff_mode_le_zero_absurd; eassumption.
  Qed.

  Lemma qtype_Case_scrut_inv {Σ Μ Γ σ ci p c brs T} :
    qtyping Σ Μ Γ σ (qCase ci p c brs) T ->
    exists mdecl idecl qsc_ty,
      declared_inductive Σ ci.(ci_ind) mdecl idecl /\
      inhabited (qtyping Σ Μ Γ
        (eff_mode (eff_mode σ p.(qpsort)) (subst_instance_sort p.(qpuinst) idecl.(ind_sort)))
        c qsc_ty).
  Proof.
    intros H. remember (qCase ci p c brs) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> ->.
      destruct q0 as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hsort_eq]]]]]]]]]]].
      exists mdecl, idecl, (qInd ci.(ci_ind) p.(qpuinst) (p.(qpparams) ++ indices)).
      rewrite Hsort_eq.
      split; [exact q.(qdi_pcuic) | constructor; assumption].
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
  Qed.

  Theorem no_erased_case_at_runtime {Σ : global_env_ext} {Μ Γ ci p n decl brs mdecl idecl T} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    nth_error Γ n = Some decl ->
    decl.(qd_mult) = MZero ->
    Sort.is_propositional decl.(qd_sort) = false ->
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    Sort.is_propositional p.(qpsort) = false ->
    qtyping Σ Μ Γ MMany (qCase ci p (qRel n) brs) T -> False.
  Proof.
    intros Hnd Hnth Hm Hdsort Hdecl Hisort Hpsort Hty.
    destruct (qtype_Case_scrut_inv Hty) as [mdecl' [idecl' [qsc_ty [Hdecl' [Hsc]]]]].
    assert (idecl' = idecl) as ->.
    { destruct Hdecl as [H1 H2], Hdecl' as [H1' H2'].
      apply (lookup_env_In_nodup Σ.1 _ _ Hnd) in H1.
      apply (lookup_env_In_nodup Σ.1 _ _ Hnd) in H1'.
      rewrite H1 in H1'. injection H1' as <-.
      rewrite H2 in H2'. injection H2' as ->. reflexivity. }
    rewrite (eff_mode_type MMany p.(qpsort) Hpsort) in Hsc.
    rewrite eff_mode_subst_instance, (eff_mode_type MMany idecl.(ind_sort) Hisort) in Hsc.
    eapply no_erased_var_at_runtime; eassumption.
  Qed.

  Lemma qtype_App_arg_inv {Σ Μ Γ σ na ρ sA sB A B f u T} :
    qtyping Σ Μ Γ σ (qApp na ρ sA sB A B f u) T ->
    inhabited (qtyping Σ Μ Γ (eff_mode (mult_mul (eff_mode σ sB) ρ) sA) u A).
  Proof.
    intros H. remember (qApp na ρ sA sB A B f u) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> -> -> -> -> ->. constructor. assumption.
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
  Qed.

  Theorem no_erased_arg_at_runtime {Σ Μ Γ na sA sB A B f n decl T} :
    nth_error Γ n = Some decl ->
    decl.(qd_mult) = MZero ->
    Sort.is_propositional decl.(qd_sort) = false ->
    Sort.is_propositional sA = false ->
    Sort.is_propositional sB = false ->
    qtyping Σ Μ Γ MMany (qApp na MMany sA sB A B f (qRel n)) T -> False.
  Proof.
    intros Hnth Hm Hdsort HsA HsB Hty.
    destruct (qtype_App_arg_inv Hty) as [Hu].
    rewrite (eff_mode_type MMany sB HsB), mult_mul_many_l, (eff_mode_type MMany sA HsA) in Hu.
    eapply no_erased_var_at_runtime; eassumption.
  Qed.

End QTyping.
