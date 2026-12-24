(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Typing, Conversion, Forgetful Soundness, & Anti-Leakage

    Formalizes the Phase 1.5 QTT [{0, ω}] typing judgment [qtyping Σ Μ Γ σ t T]
    and multiplicity-aware conversion [qconv Σ Μ Γ t u T] directly over
    Rocq4All's [PCUICTyping.typing] and [PCUICCumulativitySpec.convSpec0].

    Key verified results in this file (zero [Admitted]):
    1. [forget_typing]: Every [qtyping] derivation maps via [forget] to a valid
       Rocq4All [PCUICTyping.typing] derivation in the exact same [Σ].
    2. [qtyping_mode_mono]: Mode monotonicity ([σ' <= σ -> qtyping ... σ -> qtyping ... σ']).
    3. Phase 1.5 anti-leakage theorems:
       - [no_erased_var_at_runtime]: [@0] variable of [Type] sort cannot be used at [MMany].
       - [no_erased_const_at_runtime]: [@0] constant/axiom of [Type] sort cannot be used at [MMany].
       - [no_erased_proj_at_runtime]: [@0] record field of [Type] sort cannot be projected at [MMany].
       - [no_erased_case_at_runtime]: [@0] scrutinee of [Type] sort cannot be eliminated into [Type].
       - [no_erased_arg_at_runtime]: [@0] variable cannot be passed to a [@ω] parameter at [MMany].
       - [pi_mult_nonconvertible]: [(@0 x : A) -> B] and [(x : A) -> B] are never [qconv]-convertible. *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICEquality PCUICCumulativitySpec PCUICTyping.
From MetaRocq.QTT Require Export QTTMult QTTSyntax.

Set Default Goal Selector "!".

(** ** Local QTT Context Well-Formedness & Telescope Instantiation *)

(** Checking a list of [qterm]s against a reversed PCUIC telescope [Δ] using
    per-assumption multiplicities [ms] at ambient mode [σ]. *)
Inductive qctx_inst
  (P : mult -> qcontext -> qterm -> term -> Type)
  (Γ : qcontext) (σ : mult)
  : list mult -> list qterm -> context -> Type :=
| qctx_inst_nil : qctx_inst P Γ σ [] [] []
| qctx_inst_ass na s t ρ ms i inst Δ :
    P (eff_mode (mult_mul σ ρ) s) Γ i t ->
    qctx_inst P Γ σ ms inst (subst_telescope [forget i] 0 Δ) ->
    qctx_inst P Γ σ (ρ :: ms) (i :: inst) (vass na s t :: Δ)
| qctx_inst_def na s b t ms inst Δ :
    qctx_inst P Γ σ ms inst (subst_telescope [b] 0 Δ) ->
    qctx_inst P Γ σ ms inst (vdef na s b t :: Δ).

Lemma qctx_inst_forget {P : mult -> qcontext -> qterm -> term -> Type}
  {Q : context -> term -> term -> Type} {Γ σ ms args Δ} :
  qctx_inst P Γ σ ms args Δ ->
  (forall σ' t T, P σ' Γ t T -> Q (forget_ctx Γ) (forget t) T) ->
  ctx_inst Q (forget_ctx Γ) (List.map forget args) Δ.
Proof.
  intros H Himpl.
  induction H as [| na s t ρ ms i inst Δ Hi Hrest IH | na s b t ms inst Δ Hrest IH]; cbn.
  - constructor.
  - apply ctx_inst_ass; [exact (Himpl _ _ _ Hi) | exact IH].
  - apply ctx_inst_def; exact IH.
Defined.

Lemma qctx_inst_mono {P : mult -> qcontext -> qterm -> term -> Type} {Γ σ σ' ms args Δ} :
  mult_le σ' σ = true ->
  qctx_inst P Γ σ ms args Δ ->
  (forall m m' t T, mult_le m' m = true -> P m Γ t T -> P m' Γ t T) ->
  qctx_inst P Γ σ' ms args Δ.
Proof.
  intros Hle H Hmono.
  induction H as [| na s t ρ ms i inst Δ Hi Hrest IH | na s b t ms inst Δ Hrest IH].
  - constructor.
  - apply qctx_inst_ass.
    + eapply Hmono; [| exact Hi].
      apply eff_mode_mono, mult_mul_mono; [exact Hle | apply mult_le_refl].
    + exact IH.
  - apply qctx_inst_def; exact IH.
Defined.

(** Zip a list of multiplicities onto a PCUIC branch/fix context (forgetting back to it). *)
Fixpoint qctx_of_pcuic (f_ty : term -> qterm) (ms : list mult) (Δ : context) : qcontext :=
  match Δ with
  | [] => []
  | d :: Δ' =>
      match d.(decl_body) with
      | None =>
          let ρ := match ms with m :: _ => m | [] => MMany end in
          let ms' := match ms with _ :: tl => tl | [] => [] end in
          qvass d.(decl_name) ρ d.(decl_sort) (f_ty d.(decl_type)) :: qctx_of_pcuic f_ty ms' Δ'
      | Some b =>
          qvdef d.(decl_name) MMany d.(decl_sort) (f_ty b) (f_ty d.(decl_type)) :: qctx_of_pcuic f_ty ms Δ'
      end
  end.

(** Embedding of PCUIC terms into [qterm] (marking binders with [MMany]),
    used only for types read back from PCUIC declarations. *)
Fixpoint of_pcuic (t : term) : qterm :=
  match t with
  | tRel n => qRel n
  | tSort s => qSort s
  | tUp s s' A => qUp s s' (of_pcuic A)
  | tProd na sA sB A B => qProd na MMany sA sB (of_pcuic A) (of_pcuic B)
  | tLambda na sA sB A B M => qLambda na MMany sA sB (of_pcuic A) (of_pcuic B) (of_pcuic M)
  | tLetIn na sB b B M T => qLetIn na MMany sB (of_pcuic b) (of_pcuic B) (of_pcuic M) (of_pcuic T)
  | tApp na sA sB A B u v => qApp na MMany sA sB (of_pcuic A) (of_pcuic B) (of_pcuic u) (of_pcuic v)
  | tConst k ui => qConst k ui
  | tInd ind ui args => qInd ind ui (List.map of_pcuic args)
  | tConstruct ind k ui args => qConstruct ind k ui (List.map of_pcuic args)
  | tCase ci p c brs =>
      qCase ci p (of_pcuic c)
        (List.map (fun br => mk_qbranch [] br.(bcontext) (of_pcuic br.(bbody))) brs)
  | tProj p ui pars s c => qProj p ui pars MMany s (of_pcuic c)
  | tFix mfix idx =>
      qFix (List.map (fun d => mk_qdef d.(dname) (of_pcuic d.(dtype)) (of_pcuic d.(dbody)) d.(rarg) d.(dsort)) mfix) idx
  | _ => qSort sProp
  end.

Lemma forget_qctx_of_pcuic (f_ty : term -> qterm)
  (Hf : forall t, forget (f_ty t) = t) ms Δ :
  forget_ctx (qctx_of_pcuic f_ty ms Δ) = Δ.
Proof.
  revert ms. induction Δ as [| [na [b|] ty s] Δ IH]; intros ms; cbn.
  - reflexivity.
  - f_equal.
    + unfold forget_decl, qvdef; cbn. rewrite !Hf. reflexivity.
    + apply IH.
  - destruct ms as [| m ms']; cbn; f_equal;
      try (unfold forget_decl, qvass; cbn; rewrite Hf; reflexivity);
      apply IH.
Qed.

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
    unfold forget_decl, forget_def, qvass, vass; cbn.
    rewrite forget_qlift. reflexivity. }
  apply H.
Qed.

(** ** Multiplicity-Preserving Conversion ([qconv])

    Conversion in Phase 1.5 is mode-oblivious (checked at [MZero]) and agrees
    with Rocq4All's [convSpec0] on [forget], PLUS enforces domain multiplicity
    agreement on [qProd] (so [(@0 x : A) -> B] is strictly distinct from
    [(x : A) -> B]). *)

Fixpoint qprod_mult_skel (t : qterm) : list mult :=
  match t with
  | qProd _ ρ _ _ _ B => ρ :: qprod_mult_skel B
  | _ => []
  end.

Definition qprod_mult_compat (t u : qterm) : Prop :=
  match t, u with
  | qProd _ ρ1 _ _ _ _, qProd _ ρ2 _ _ _ _ => ρ1 = ρ2
  | _, _ => True
  end.

Section QTyping.
  Context `{cf : checker_flags} {gc : GuardChecker}.

  (** Phase 1.5 conversion: Rocq4All [convSpec0] on [forget], plus strict
      domain-multiplicity agreement on [qProd] types. *)
  Record qconv (Σ : global_env_ext) (Μ : qenv) (Γ : qcontext) (t u T : qterm) : Type := mk_qconv {
    qconv_pcuic : convSpec0 typing Σ (forget_ctx Γ) (forget t) (forget u) (forget T);
    qconv_prod_compat : qprod_mult_compat t u;
  }.

  Lemma pi_mult_nonconvertible Σ Μ Γ na na' s1 s2 A A' B B' T :
    qconv Σ Μ Γ (qProd na MZero s1 s2 A B) (qProd na' MMany s1 s2 A' B') T -> False.
  Proof.
    intros Hc. pose proof (qconv_prod_compat _ _ _ _ _ _ Hc) as Hcompat.
    cbn in Hcompat. discriminate Hcompat.
  Qed.

  (** ** Phase 1.5 QTT [{0, ω}] Typing Judgment: [qtyping Σ Μ Γ σ t T]

      Matches [mytt/docs/PHASE_1_5_QTT_ERASURE.md] and [mytt/src/kernel.rs] rule-for-rule:
      - [qtype_Rel]: requires [mult_le (eff_mode σ d.(qd_sort)) d.(qd_mult) = true].
      - [qtype_Const]: requires [mult_le (eff_mode σ s_c) (qenv_const_mult Μ cst) = true].
      - [qtype_Prod]: domain and codomain checked at [MZero].
      - [qtype_Lambda]: body checked at [eff_mode σ s2] under [qvass na ρ s1 A].
      - [qtype_LetIn]: value checked at [eff_mode (mult_mul σ ρ) s], body at [σ] under [qvdef na ρ s b B].
      - [qtype_App]: function checked at [σ' := eff_mode σ sB], argument at [eff_mode (mult_mul σ' ρ) sA].
      - [qtype_Ind]: parameters and indices checked at [MZero].
      - [qtype_Construct]: parameters checked at [MZero], constructor field [j] at [eff_mode (mult_mul σ ρ_j) s_j].
      - [qtype_Case]: motive/params/indices at [MZero], scrutinee at
          [eff_mode (eff_mode σ ps) (subst_instance_sort p.(puinst) idecl.(ind_sort))]
          (blocking [@0] [Type] scrutinee into [Type], while permitting [@0] into [Prop]
           AND permitting singleton [Prop]/[SProp] elimination such as [transp] / [Acc]!),
          each branch at [eff_mode σ ps] with constructor field multiplicities [qenv_ctor_mults Μ ind i].
      - [qtype_Proj]: requires [fm = qenv_proj_mult Μ p] and [mult_le (eff_mode σ s) fm = true],
          scrutinee checked at [eff_mode σ s].
      - [qtype_Fix]: each body checked at [eff_mode σ d.(qdef_sort)] under [qfix_context mfix].
      - [qtype_Up] / [qtype_Raise] / [qtype_Lower]: universe lifting preserving [σ].
      - [qtype_Conv]: type conversion along [qconv]. *)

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
      qtyping Σ Μ Γ (eff_mode (mult_mul σ ρ) s) b B ->
      qtyping Σ Μ (qvdef na ρ s b B :: Γ) MZero A (qSort sA) ->
      qtyping Σ Μ (qvdef na ρ s b B :: Γ) σ t A ->
      qtyping Σ Μ Γ σ (qLetIn na ρ s b B t A) (qsubst1 b 0 A)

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

  | qtype_Ind Γ σ ind u args mdecl idecl :
      wf_local Σ (forget_ctx Γ) ->
      declared_inductive Σ ind mdecl idecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      qctx_inst (fun m Γ' x T => { qT : qterm & (qtyping Σ Μ Γ' m x qT * (forget qT = T))%type })
        Γ MZero
        (repeat MZero (context_assumptions (List.rev (ind_telescope mdecl idecl u))))
        args
        (List.rev (ind_telescope mdecl idecl u)) ->
      qtyping Σ Μ Γ σ (qInd ind u args) (qSort (subst_instance_sort u idecl.(ind_sort)))

  | qtype_Construct Γ σ ind i u args mdecl idecl cdecl qret :
      wf_local Σ (forget_ctx Γ) ->
      declared_constructor Σ (ind, i) mdecl idecl cdecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      let ind_sort_u := subst_instance_sort u idecl.(ind_sort) in
      qctx_inst (fun m Γ' x T => { qT : qterm & (qtyping Σ Μ Γ' m x qT * (forget qT = T))%type })
        Γ (eff_mode σ ind_sort_u)
        (repeat MZero (context_assumptions mdecl.(ind_params)) ++ qenv_ctor_mults Μ ind i)
        args
        (List.rev (cstr_telescope ind mdecl cdecl u)) ->
      forget qret = cstr_node_type ind mdecl cdecl u (List.map forget args) ->
      qtyping Σ Μ Γ σ (qConstruct ind i u args) qret

  | qtype_Case Γ σ ci p c brs indices ps mdecl idecl qsc_ty qret :
      let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
      let ptm := case_motive predctx p in
      let ind_sort_u := subst_instance_sort p.(puinst) idecl.(ind_sort) in
      declared_inductive Σ ci.(ci_ind) mdecl idecl ->
      typing Σ (forget_ctx Γ ,,, predctx) p.(preturn) (tSort ps) ->
      qtyping Σ Μ Γ (eff_mode (eff_mode σ ps) ind_sort_u) c qsc_ty ->
      forget qsc_ty = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
      case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ (forget_ctx Γ) ci p ps
                           mdecl idecl indices predctx ->
      wf_branches idecl (List.map (forget_branch forget) brs) ->
      All2i (fun i cdecl (br : qbranch qterm) =>
        (br.(qb_mults) = qenv_ctor_mults Μ ci.(ci_ind) i) ×
        eq_context_upto_names br.(qb_ctx) (cstr_branch_context ci mdecl cdecl) ×
        let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p (forget_branch forget br) ptm i cdecl in
        wf_local Σ (forget_ctx Γ ,,, brctxty.1) ×
        { qbr_ctx : qcontext &
          (forget_ctx qbr_ctx = brctxty.1) *
          (List.map qd_mult (List.filter (fun d => match d.(qd_body) with None => true | Some _ => false end) qbr_ctx)
           = List.rev (qenv_ctor_mults Μ ci.(ci_ind) i)) *
          { qbr_ty : qterm &
            (qtyping Σ Μ (qbr_ctx ++ Γ) (eff_mode σ ps) br.(qb_body) qbr_ty *
             (forget qbr_ty = brctxty.2))%type } }%type ×
        typing Σ (forget_ctx Γ ,,, brctxty.1) brctxty.2 (tSort ps))
        0 idecl.(ind_ctors) brs ->
      typing Σ (forget_ctx Γ) (case_type predctx p indices (forget c)) (tSort ps) ->
      forget qret = case_type predctx p indices (forget c) ->
      qtyping Σ Μ Γ σ (qCase ci p c brs) qret

  | qtype_Proj Γ σ p c u mdecl idecl cdecl pdecl args fm s qsc_ty qfty :
      declared_projection Σ p mdecl idecl cdecl pdecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      fm = qenv_proj_mult Μ p ->
      mult_le (eff_mode σ s) fm = true ->
      qtyping Σ Μ Γ (eff_mode σ s) c qsc_ty ->
      forget qsc_ty = tInd p.(proj_ind) u args ->
      #|args| = ind_npars mdecl ->
      ctx_inst (typing Σ) (forget_ctx Γ) args
        (List.rev (subst_instance u (ind_params mdecl : context))) ->
      typing Σ (forget_ctx Γ) (subst0 (forget c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s) ->
      eq_sort Σ (subst_instance_sort u pdecl.(proj_sort)) s ->
      forget qfty = subst0 (forget c :: List.rev args) pdecl.(proj_type)@[u] ->
      qtyping Σ Μ Γ σ (qProj p u args fm s c) qfty

  | qtype_Fix Γ σ mfix n decl :
      wf_local Σ (forget_ctx Γ) ->
      fix_guard Σ (forget_ctx Γ) (List.map (forget_def forget) mfix) ->
      nth_error mfix n = Some decl ->
      All (fun d =>
        qtyping Σ Μ Γ MZero d.(qdef_type) (qSort d.(qdef_sort)) ×
        Box (isSortRel d.(qdef_sort) d.(qdef_name).(binder_relevance))) mfix ->
      All (fun d =>
        qtyping Σ Μ (qfix_context mfix ++ Γ) (eff_mode σ d.(qdef_sort))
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
      qconv Σ Μ Γ A B (qSort s) ->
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

  (** ** Theorem 1: Soundness of Forgetful Translation into Rocq4All's [PCUICTyping.typing] *)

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
    | Γ σ ind u args mdecl idecl Hwf Hdecl Hinst Hargs
    | Γ σ ind i u args mdecl idecl cdecl qret Hwf Hdecl Hinst ind_sort_u Hargs Hret
    | Γ σ ci p c brs indices ps mdecl idecl qsc_ty qret predctx ptm ind_sort_u
        Hdecl Hpret Hc Hsc_eq Hside Hwfbrs Hbrs Hcty Hret
    | Γ σ p c u mdecl idecl cdecl pdecl args fm s qsc_ty qfty
        Hdecl Hinst Hfm Hle Hc Hsc_eq Hlen Hpars Hsty Heqs Hfty
    | Γ σ mfix n decl Hwf Hguard Hnth Htypes Hbodies Hwffix Hobs
    | Γ σ t A B s Ht HB Hconv
    | Γ σ A s s' HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    | Γ σ t A s s' Ht HA Hs' Hleq
    ]; cbn.
    - (* qtype_Rel *)
      rewrite forget_qlift0.
      change (lift0 (S n) (forget decl.(qd_type))) with (lift0 (S n) (forget_decl decl).(decl_type)).
      eapply type_Rel; [exact (wf_local_c_of_wf_local Hwf) |].
      rewrite nth_error_forget_ctx, Hnth. reflexivity.
    - (* qtype_Sort *)
      apply type_Sort; [exact (wf_local_c_of_wf_local Hwf) | exact Hs].
    - (* qtype_Prod *)
      eapply type_Prod.
      + split; [exact tt | exists s1; split; [exact (IH _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IH _ _ _ _ HB).
    - (* qtype_Lambda *)
      eapply type_Lambda.
      + split; [exact tt | exists s1; split; [exact (IH _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IH _ _ _ _ HB).
      + exact (IH _ _ _ _ Ht).
    - (* qtype_LetIn *)
      rewrite forget_qsubst1.
      eapply type_LetIn.
      + split; [exact (IH _ _ _ _ Hb) | exists s; split; [exact (IH _ _ _ _ HB) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IH _ _ _ _ HA).
      + exact (IH _ _ _ _ Ht).
    - (* qtype_App *)
      rewrite forget_qsubst1.
      eapply type_App.
      + split; [exact tt | exists sA; split; [exact (IH _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IH _ _ _ _ HB).
      + exact (IH _ _ _ _ Ht).
      + exact (IH _ _ _ _ Hu).
    - (* qtype_Const *)
      rewrite forget_qsubst_instance, Hft.
      apply type_Const; [exact (wf_local_c_of_wf_local Hwf) | exact Hdecl | exact Hinst].
    - (* qtype_Ind *)
      eapply type_Ind; [exact (wf_local_c_of_wf_local Hwf) | exact Hdecl | exact Hinst |].
      eapply qctx_inst_forget; [exact Hargs |].
      intros m x T [qT' [Hx Hfq]]. rewrite <- Hfq. exact (IH _ _ _ _ Hx).
    - (* qtype_Construct *)
      rewrite Hret.
      eapply type_Construct; [exact (wf_local_c_of_wf_local Hwf) | exact Hdecl | exact Hinst |].
      eapply qctx_inst_forget; [exact Hargs |].
      intros m x T [qT' [Hx Hfq]]. rewrite <- Hfq. exact (IH _ _ _ _ Hx).
    - (* qtype_Case *)
      rewrite Hret.
      eapply type_Case; try eassumption.
      + rewrite <- Hsc_eq. exact (IH _ _ _ _ Hc).
      + exact (case_side_conditions_c_of Hside).
      + apply case_branch_typing_c_of.
        constructor; [exact Hwfbrs |].
        clear -IH Hbrs.
        induction Hbrs as [| i cd br cds brs' X Hrest IHrest]; cbn; constructor; [| exact IHrest].
        destruct X as [_ [Heq [Hwf_b [[qbr_ctx [[Hfctx _] [qbr_ty [Hbody Hfty]]]] Hty_b]]]].
        split; [exact Heq |].
        split; [exact Hwf_b |].
        split; [| exact Hty_b].
        unfold ptm, predctx in Hfty, Hfctx.
        rewrite <- Hfty.
        pose proof (IH _ _ _ _ Hbody) as Hbody'.
        rewrite forget_ctx_app, Hfctx in Hbody'.
        exact Hbody'.
    - (* qtype_Proj *)
      rewrite Hfty.
      eapply type_Proj; try eassumption.
      rewrite <- Hsc_eq. exact (IH _ _ _ _ Hc).
    - (* qtype_Fix *)
      change (forget decl.(qdef_type)) with (forget_def forget decl).(dtype).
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
      eapply type_Conv; [exact (IH _ _ _ _ Ht) | exact (IH _ _ _ _ HB) | exact (qconv_pcuic _ _ _ _ _ _ Hconv)].
    - (* qtype_Up *)
      eapply type_Up; [exact (IH _ _ _ _ HA) | exact Hs' | exact Hleq].
    - (* qtype_Raise *)
      eapply type_Raise; [exact (IH _ _ _ _ Ht) | exact (IH _ _ _ _ HA) | exact Hs' | exact Hleq].
    - (* qtype_Lower *)
      eapply type_Lower; [exact (IH _ _ _ _ Ht) | exact (IH _ _ _ _ HA) | exact Hs' | exact Hleq].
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
    | Γ σ ind u args mdecl idecl Hwf Hdecl Hinst Hargs
    | Γ σ ind i u args mdecl idecl cdecl qret Hwf Hdecl Hinst ind_sort_u Hargs Hret
    | Γ σ ci p c brs indices ps mdecl idecl qsc_ty qret predctx ptm ind_sort_u
        Hdecl Hpret Hc Hsc_eq Hside Hwfbrs Hbrs Hcty Hret
    | Γ σ p c u mdecl idecl cdecl pdecl args fm s qsc_ty qfty
        Hdecl Hinst Hfm Hml Hc Hsc_eq Hlen Hpars Hsty Heqs Hfty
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
      + exact (IH _ _ _ _ Hb _ (eff_mode_mono _ _ _ (mult_mul_mono _ _ _ _ Hle (mult_le_refl _)))).
      + exact (IH _ _ _ _ Ht _ Hle).
    - eapply qtype_App; try eassumption.
      + exact (IH _ _ _ _ Ht _ (eff_mode_mono _ _ _ Hle)).
      + exact (IH _ _ _ _ Hu _ (eff_mode_mono _ _ _ (mult_mul_mono _ _ _ _ (eff_mode_mono _ _ _ Hle) (mult_le_refl _)))).
    - eapply qtype_Const; try eassumption.
      eapply mult_le_trans; [apply eff_mode_mono; exact Hle | exact Hml].
    - eapply qtype_Ind; eassumption.
    - eapply qtype_Construct; try eassumption.
      eapply qctx_inst_mono; [apply eff_mode_mono; exact Hle | exact Hargs |].
      intros m m' x T Hmm' [qT' [Hx Hfq]]. exists qT'. split; [exact (IH _ _ _ _ Hx _ Hmm') | exact Hfq].
    - eapply qtype_Case; try eassumption.
      + exact (IH _ _ _ _ Hc _ (eff_mode_mono _ _ _ (eff_mode_mono _ _ _ Hle))).
      + clear -IH Hle Hbrs.
        induction Hbrs as [| i cd br cds brs' X Hrest IHrest]; constructor; [| exact IHrest].
        destruct X as [Hm [Heq [Hwf_b [[qbr_ctx [[Hfctx Hfm] [qbr_ty [Hbody Hfty]]]] Hty_b]]]].
        split; [exact Hm |]. split; [exact Heq |]. split; [exact Hwf_b |].
        split; [| exact Hty_b].
        exists qbr_ctx. split; [split; [exact Hfctx | exact Hfm] |].
        exists qbr_ty. split; [exact (IH _ _ _ _ Hbody _ (eff_mode_mono _ _ _ Hle)) | exact Hfty].
    - eapply qtype_Proj; try eassumption.
      + eapply mult_le_trans; [apply eff_mode_mono; exact Hle | exact Hml].
      + exact (IH _ _ _ _ Hc _ (eff_mode_mono _ _ _ Hle)).
    - eapply qtype_Fix; try eassumption.
      revert Hbodies. generalize (qfix_context mfix) as fctx. generalize #|mfix| as k.
      intros k fctx Hbodies.
      clear -IH Hle Hbodies.
      induction Hbodies as [| d ds [Hb [Ht Hrel]] Hrest IHb]; constructor; [| exact IHb].
      split; [exact (IH _ _ _ _ Hb _ (eff_mode_mono _ _ _ Hle)) | split; [exact Ht | exact Hrel]].
    - eapply qtype_Conv; [exact (IH _ _ _ _ Ht _ Hle) | exact HB | exact Hconv].
    - eapply qtype_Up; eauto.
    - eapply qtype_Raise; [exact (IH _ _ _ _ Ht _ Hle) | exact HA | exact Hs' | exact Hleq].
    - eapply qtype_Lower; [exact (IH _ _ _ _ Ht _ Hle) | exact HA | exact Hs' | exact Hleq].
  Qed.

  (** ** Theorem 3: Formal Phase 1.5 Anti-Leakage Theorems

      Every runtime leak vector blocked by [mytt/src/kernel.rs] is provably
      impossible in [qtyping]. *)

  (** Helper: invert [qRel] typing through arbitrary [qtype_Conv]/[qtype_Raise]/[qtype_Lower]. *)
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

  (** 3.1: An erased [@0] variable of non-propositional sort cannot be used at runtime [MMany]. *)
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

  (** Helper: invert [qConst] typing through [qtype_Conv]/[qtype_Raise]/[qtype_Lower]. *)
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

  (** 3.2: An erased [@0] constant/axiom of non-propositional sort cannot be used at runtime [MMany]. *)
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

  (** Helper: invert [qProj] typing through [qtype_Conv]/[qtype_Raise]/[qtype_Lower]. *)
  Lemma qtype_Proj_inv {Σ Μ Γ σ p u pars fm s c T} :
    qtyping Σ Μ Γ σ (qProj p u pars fm s c) T ->
    fm = qenv_proj_mult Μ p /\ mult_le (eff_mode σ s) fm = true.
  Proof.
    intros H. remember (qProj p u pars fm s c) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> -> -> ->. split; assumption.
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
  Qed.

  (** 3.3: An erased [@0] record field of non-propositional sort cannot be projected at runtime [MMany]. *)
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

  (** Helper: invert [qCase] scrutinee mode through [qtype_Conv]/[qtype_Raise]/[qtype_Lower]. *)
  Lemma qtype_Case_scrut_inv {Σ Μ Γ σ ci p c brs T} :
    qtyping Σ Μ Γ σ (qCase ci p c brs) T ->
    exists mdecl idecl qsc_ty,
      declared_inductive Σ ci.(ci_ind) mdecl idecl /\
      inhabited (qtyping Σ Μ Γ
        (eff_mode (eff_mode σ p.(psort)) (subst_instance_sort p.(puinst) idecl.(ind_sort)))
        c qsc_ty).
  Proof.
    intros H. remember (qCase ci p c brs) as t eqn:Heq.
    revert Γ σ t T H Heq. fix IH 5.
    intros Γ0 σ0 t0 T0 H Heq. destruct H; try discriminate.
    - injection Heq as -> -> -> ->.
      match goal with
      | Hs : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ =>
          destruct Hs as [_ _ _ _ _ _ _ _ _ _ _ Hsort_eq]
      end.
      exists mdecl, idecl, qsc_ty. rewrite Hsort_eq.
      split; [assumption | constructor; assumption].
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
    - exact (IH _ _ _ _ H Heq).
  Qed.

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

  (** 3.4: Eliminating an erased [@0] variable of [Type] inductive into a [Type] motive is impossible! *)
  Theorem no_erased_case_at_runtime {Σ : global_env_ext} {Μ Γ ci p n decl brs mdecl idecl T} :
    NoDup (List.map fst Σ.1.(declarations)) ->
    nth_error Γ n = Some decl ->
    decl.(qd_mult) = MZero ->
    Sort.is_propositional decl.(qd_sort) = false ->
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    Sort.is_propositional p.(psort) = false ->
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
    rewrite (eff_mode_type MMany p.(psort) Hpsort) in Hsc.
    rewrite eff_mode_subst_instance, (eff_mode_type MMany idecl.(ind_sort) Hisort) in Hsc.
    eapply no_erased_var_at_runtime; eassumption.
  Qed.

  (** Helper: invert [qApp] argument mode through [qtype_Conv]/[qtype_Raise]/[qtype_Lower]. *)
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

  (** 3.5: Passing an erased [@0] variable to a runtime [@ω] parameter in a [Type] application is impossible! *)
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
