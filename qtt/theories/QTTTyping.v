(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Typing, Inductive Multiplicity-Preserving Conversion,
      Forgetful Soundness, & Anti-Leakage

    Formalizes:
    1. [qconv0 qtyping Σ Μ Γ t u T]: FULL inductive typed QTT conversion mirroring
       Rocq4All's [PCUICCumulativitySpec.convSpec0], enforcing strict multiplicity
       agreement at EVERY depth ([qProd], [qLambda], [qLetIn], [qApp], [qProj],
       and recursively inside [qInd]/[qConstruct] argument telescopes).
    2. [qtyping Σ Μ Γ σ t T]: Phase 1.5 QTT [{0, ω}] typing judgment using [qconv0].
    3. [wf_qenv Σ Μ]: well-formed global multiplicity environment.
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

(** Pairwise QTT conversion along a reversed PCUIC telescope [Δ]. *)
Inductive qconv_ctx_inst
  (R : qcontext -> qterm -> qterm -> term -> Type)
  (Γ : qcontext)
  : list qterm -> list qterm -> context -> Type :=
| qconv_ctx_inst_nil : qconv_ctx_inst R Γ [] [] []
| qconv_ctx_inst_ass na s t i i' inst inst' Δ :
    R Γ i i' t ->
    qconv_ctx_inst R Γ inst inst' (subst_telescope [forget i] 0 Δ) ->
    qconv_ctx_inst R Γ (i :: inst) (i' :: inst') (vass na s t :: Δ)
| qconv_ctx_inst_def na s b t inst inst' Δ :
    qconv_ctx_inst R Γ inst inst' (subst_telescope [b] 0 Δ) ->
    qconv_ctx_inst R Γ inst inst' (vdef na s b t :: Δ).

Lemma qconv_ctx_inst_forget {R : qcontext -> qterm -> qterm -> term -> Type}
  {Q : context -> term -> term -> term -> Type} {Γ args args' Δ} :
  qconv_ctx_inst R Γ args args' Δ ->
  (forall i i' T, R Γ i i' T -> Q (forget_ctx Γ) (forget i) (forget i') T) ->
  conv_ctx_inst Q (forget_ctx Γ) (List.map forget args) (List.map forget args') Δ.
Proof.
  intros H Himpl.
  induction H as [| na s t i i' inst inst' Δ Hi Hrest IH | na s b t inst inst' Δ Hrest IH]; cbn.
  - constructor.
  - apply conv_ctx_inst_ass; [exact (Himpl _ _ _ Hi) | exact IH].
  - apply conv_ctx_inst_def; exact IH.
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
    unfold forget_decl, forget_def, qvass, vass; cbn.
    rewrite forget_qlift. reflexivity. }
  apply H.
Qed.

Section QTyping.
  Context `{cf : checker_flags} {gc : GuardChecker}.

  (** ** Full Inductive Multiplicity-Preserving Typed QTT Conversion ([qconv0])

      Mirrors Rocq4All's [PCUICCumulativitySpec.convSpec0] rule-for-rule while
      enforcing exact multiplicity equality at EVERY depth:
      - [qconv_Prod], [qconv_Lambda], [qconv_LetIn], [qconv_App] require identical [ρ].
      - [qconv_Proj] requires identical field multiplicity [fm].
      - [qconv_Ind] and [qconv_Construct] compare arguments recursively via [qconv_ctx_inst]
        (preventing e.g. [List ((@0 x : Nat) -> Nat) ≡ List ((x : Nat) -> Nat)]).
      - All computation rules ([qconv_Beta], [qconv_Zeta], [qconv_Rel], [qconv_Delta],
        [qconv_Iota], [qconv_Proj_red], [qconv_Fix_red], [qconv_PI], [qconv_Eta_fun],
        [qconv_Raise], [qconv_Lower], [qconv_Up], [qconv_Up_refl], [qconv_Up_up])
        forget directly to the matching constructor of [convSpec0 typing]. *)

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

  | qconv_Ind i u u' args args' mdecl idecl :
      wf_local Σ (forget_ctx Γ) ->
      declared_inductive Σ i mdecl idecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      consistent_instance_ext Σ mdecl.(ind_universes) u' ->
      cmp_universe_instance (eq_universe Σ) u u' ->
      qconv_ctx_inst
        (fun Γ' t1 t2 T => { qT : qterm & (qconv0 qtyping Σ Μ Γ' t1 t2 qT * (forget qT = T))%type })
        Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
      qconv0 qtyping Σ Μ Γ (qInd i u args) (qInd i u' args') (qSort (subst_instance_sort u idecl.(ind_sort)))

  | qconv_Construct i k u u' args args' mdecl idecl cdecl qret :
      wf_local Σ (forget_ctx Γ) ->
      declared_constructor Σ (i, k) mdecl idecl cdecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      consistent_instance_ext Σ mdecl.(ind_universes) u' ->
      cmp_universe_instance (eq_universe Σ) u u' ->
      qconv_ctx_inst
        (fun Γ' t1 t2 T => { qT : qterm & (qconv0 qtyping Σ Μ Γ' t1 t2 qT * (forget qT = T))%type })
        Γ args args' (List.rev (cstr_telescope i mdecl cdecl u)) ->
      forget qret = cstr_node_type i mdecl cdecl u (List.map forget args) ->
      qconv0 qtyping Σ Μ Γ (qConstruct i k u args) (qConstruct i k u' args') qret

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

  | qconv_LetIn na na' ρ t t' ty ty' codom codom' s s' s2 u u' :
      eq_binder_annot na na' ->
      eq_sort Σ s s' -> wf_sort Σ s' ->
      qtyping Σ Μ Γ MZero t ty ->
      qtyping Σ Μ Γ MZero ty (qSort s) ->
      Box (isSortRel s na.(binder_relevance)) ->
      qconv0 qtyping Σ Μ Γ t t' ty ->
      qconv0 qtyping Σ Μ Γ ty ty' (qSort s) ->
      qconv0 qtyping Σ Μ (qvdef na ρ s t ty :: Γ) codom codom' (qSort s2) ->
      qconv0 qtyping Σ Μ (qvdef na ρ s t ty :: Γ) u u' codom ->
      qconv0 qtyping Σ Μ Γ (qLetIn na ρ s t ty u codom) (qLetIn na' ρ s' t' ty' u' codom')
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

  | qconv_Proj p c c' u u' mdecl idecl cdecl pdecl args args' fm s s' qsc_ty qfty :
      declared_projection Σ p mdecl idecl cdecl pdecl ->
      eq_sort Σ s s' -> wf_sort Σ s' ->
      cmp_universe_instance (eq_universe Σ) u u' ->
      consistent_instance_ext Σ mdecl.(ind_universes) u ->
      consistent_instance_ext Σ mdecl.(ind_universes) u' ->
      #|args| = ind_npars mdecl ->
      typing Σ (forget_ctx Γ) (subst0 (forget c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s) ->
      conv_ctx_inst (fun Γ0 t1 t2 T => convSpec0 typing Σ Γ0 t1 t2 T) (forget_ctx Γ) args args'
        (List.rev (subst_instance u (ind_params mdecl : context))) ->
      qconv0 qtyping Σ Μ Γ c c' qsc_ty ->
      forget qsc_ty = tInd p.(proj_ind) u args ->
      eq_sort Σ (subst_instance_sort u pdecl.(proj_sort)) s ->
      forget qfty = subst0 (forget c :: List.rev args) pdecl.(proj_type)@[u] ->
      qconv0 qtyping Σ Μ Γ (qProj p u args fm s c) (qProj p u' args' fm s' c') qfty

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
        (qLetIn na ρ sA a A t B)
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

  | qconv_Iota ci mdecl idecl cdecl c u args p ps brs br indices qsc_ty qret :
      let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
      let ptm := case_motive predctx p in
      declared_inductive Σ ci.(ci_ind) mdecl idecl ->
      cmp_universe_instance (eq_universe Σ) u p.(puinst) ->
      idecl.(ind_relevance) = Relevant ->
      qtyping Σ Μ Γ MZero (qConstruct ci.(ci_ind) c u args) qsc_ty ->
      forget qsc_ty = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
      is_relevant typing Σ (forget_ctx Γ) (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
      nth_error idecl.(ind_ctors) c = Some cdecl ->
      ctx_inst (typing Σ) (forget_ctx Γ) (List.map forget args)
        (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
      cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) (List.map forget args)
        = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
      typing Σ (forget_ctx Γ ,,, predctx) p.(preturn) (tSort ps) ->
      case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ (forget_ctx Γ) ci p ps mdecl idecl indices predctx ->
      case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ (forget_ctx Γ) ci p ps mdecl idecl ptm
        (List.map (forget_branch forget) brs) ->
      typing Σ (forget_ctx Γ) (case_type predctx p indices (forget (qConstruct ci.(ci_ind) c u args))) (tSort ps) ->
      nth_error brs c = Some br ->
      context_no_lets br.(qb_ctx) = true ->
      #|args| = (ci.(ci_npar) + context_assumptions br.(qb_ctx))%nat ->
      forget qret = case_type predctx p indices (forget (qConstruct ci.(ci_ind) c u args)) ->
      qconv0 qtyping Σ Μ Γ
        (qCase ci p (qConstruct ci.(ci_ind) c u args) brs)
        (qiota_red ci.(ci_npar) args br)
        qret

  | qconv_Proj_red p u pars fm s mdecl idecl cdecl pdecl args u' arg T :
      qtyping Σ Μ Γ MZero (qProj p u pars fm s (qConstruct p.(proj_ind) 0 u' args)) T ->
      qtyping Σ Μ Γ MZero arg T ->
      nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
      declared_projection Σ p mdecl idecl cdecl pdecl ->
      ctx_inst (typing Σ) (forget_ctx Γ) (List.map forget args)
        (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) ->
      cstr_node_type p.(proj_ind) mdecl cdecl u (List.map forget args) = tInd p.(proj_ind) u pars ->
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

  (** ** Phase 1.5 QTT [{0, ω}] Typing Judgment: [qtyping Σ Μ Γ σ t T] *)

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

  (** Well-formed global QTT environment: every declared constant in [Σ] has its
      [qenv] type and (when defined) body well-typed at its declared multiplicity
      and universe-polymorphically instantiable. *)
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
    | i u u' args args' mdecl idecl Hwf Hdecl Hu Hu' Hcmp Hargs
    | i k u u' args args' mdecl idecl cdecl qret Hwf Hdecl Hu Hu' Hcmp Hargs Hret
    | na na' ρ a a' b b' s1 s1' s2 s2' Hna Hs1 Hwfs1 Hs2 Hwfs2 Ha Hrel Hca Hcb
    | na na' ρ ty ty' codom codom' s s' s2 s2' t t' Hna Hs Hwfs Hs2 Hwfs2 Hty Hrel Hcty Hcc Hct
    | na na' ρ t t' ty ty' codom codom' s s' s2 u u' Hna Hs Hwfs Ht Hty Hrel Hct Hcty Hcc Hcu
    | na na' ρ t t' u u' A A' B B' sA sA' sB sB' Hna HsA HwfsA HsB HwfsB HA Hrel HcA HcB Hct Hcu
    | p c c' u u' mdecl idecl cdecl pdecl args args' fm s s' qsc_ty qfty
        Hdecl Hs Hwfs Hcmp Hu Hu' Hlen Hsty Hpars Hcc Hsc_eq Heqs Hfty
    | na ρ A t a B sA sB na' A' B' sA' sB' HA Hrel HB Ht Ha Hlam
    | na ρ A t a B sA sB Ha HA Hrel Ht HB
    | i body decl Hwf Hnth Hbody
    | c decl body qbody qT u Hdecl Hcst Hft Hbd Hqbd Hfb
    | ci mdecl idecl cdecl c u args p ps brs br indices qsc_ty qret predctx ptm
        Hdecl Hcmp Hrel Hc Hsc_eq Hirr Hctor Hargs Hnode Hpret Hside Hbrs Hcty Hbr Hnl Hlen Hret
    | p u pars fm s mdecl idecl cdecl pdecl args u' arg T Hp Harg Hnth Hdecl Hargs Hnode
    | mfix idx args narg fn arg Targ T Hfix Hunf Hctor Hnth Harg Hrel
    | t u A Ht Hu Hirr
    | na ρ t u A B sA sB HA Hrel HB Ht Hu Heta
    | t u A s s' Htu HA Hs' Hleq
    | t u A s s' Htu HA Hs' Hleq
    | A A' s s' t t' Hs Hs' Ht Ht' Hst Hs't' Hleq1 Hleq2 HAA'
    | A s s' HA Hs' Heq
    | A s s' s'' HA Hs' Hs'' Hleq1 Hleq2
    ]; cbn.
    - (* qconv_Trans *) eapply conv_Trans; [exact Hcl | exact (IHc _ _ _ _ H1) | exact (IHc _ _ _ _ H2)].
    - (* qconv_Sym *) apply conv_Sym. exact (IHc _ _ _ _ H1).
    - (* qconv_Refl *) apply conv_Refl. exact (IHty _ _ _ _ Ht).
    - (* qconv_Conv *) eapply conv_Conv; [exact (IHc _ _ _ _ Htu) | exact (IHty _ _ _ _ HB) | exact (IHc _ _ _ _ HAB)].
    - (* qconv_Sort *) apply conv_Sort; [exact Hwf | exact Hs | exact Hs' | exact Heq].
    - (* qconv_Const *)
      rewrite forget_qsubst_instance, Hft.
      apply conv_Const; [exact Hwf | exact Hdecl | exact Hu | exact Hu' | exact Hcmp].
    - (* qconv_Ind *)
      eapply conv_Ind; [exact Hwf | exact Hdecl | exact Hu | exact Hu' | exact Hcmp |].
      eapply qconv_ctx_inst_forget; [exact Hargs |].
      intros x y T0 [qT' [Hxy Hfq]]. rewrite <- Hfq. exact (IHc _ _ _ _ Hxy).
    - (* qconv_Construct *)
      rewrite Hret.
      eapply conv_Construct; [exact Hwf | exact Hdecl | exact Hu | exact Hu' | exact Hcmp |].
      eapply qconv_ctx_inst_forget; [exact Hargs |].
      intros x y T0 [qT' [Hxy Hfq]]. rewrite <- Hfq. exact (IHc _ _ _ _ Hxy).
    - (* qconv_Prod *)
      eapply conv_Prod; try eassumption.
      + split; [exact tt | exists s1; split; [exact (IHty _ _ _ _ Ha) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHc _ _ _ _ Hca).
      + exact (IHc _ _ _ _ Hcb).
    - (* qconv_Lambda *)
      eapply conv_Lambda; try eassumption.
      + split; [exact tt | exists s; split; [exact (IHty _ _ _ _ Hty) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHc _ _ _ _ Hcty).
      + exact (IHc _ _ _ _ Hcc).
      + exact (IHc _ _ _ _ Hct).
    - (* qconv_LetIn *)
      rewrite forget_qsubst1.
      eapply conv_LetIn; try eassumption.
      + split; [exact (IHty _ _ _ _ Ht) | exists s; split; [exact (IHty _ _ _ _ Hty) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHc _ _ _ _ Hct).
      + exact (IHc _ _ _ _ Hcty).
      + exact (IHc _ _ _ _ Hcc).
      + exact (IHc _ _ _ _ Hcu).
    - (* qconv_App *)
      rewrite forget_qsubst1.
      eapply conv_App; try eassumption.
      + split; [exact tt | exists sA; split; [exact (IHty _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHc _ _ _ _ HcA).
      + exact (IHc _ _ _ _ HcB).
      + exact (IHc _ _ _ _ Hct).
      + exact (IHc _ _ _ _ Hcu).
    - (* qconv_Proj *)
      rewrite Hfty.
      eapply conv_Proj; try eassumption.
      rewrite <- Hsc_eq. exact (IHc _ _ _ _ Hcc).
    - (* qconv_Beta *)
      rewrite !forget_qsubst1.
      eapply conv_beta.
      + split; [exact tt | exists sA; split; [exact (IHty _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHty _ _ _ _ HB).
      + exact (IHty _ _ _ _ Ht).
      + exact (IHty _ _ _ _ Ha).
      + exact (IHty _ _ _ _ Hlam).
    - (* qconv_Zeta *)
      rewrite !forget_qsubst1.
      eapply conv_zeta.
      + split; [exact (IHty _ _ _ _ Ha) | exists sA; split; [exact (IHty _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHty _ _ _ _ Ht).
      + exact (IHty _ _ _ _ HB).
    - (* qconv_Rel *)
      rewrite !forget_qlift0.
      change (lift0 (S i) (forget decl.(qd_type))) with (lift0 (S i) (forget_decl decl).(decl_type)).
      eapply conv_rel; [exact Hwf | rewrite nth_error_forget_ctx, Hnth; reflexivity |].
      unfold forget_decl; cbn. rewrite Hbody. reflexivity.
    - (* qconv_Delta *)
      rewrite !forget_qsubst_instance, Hft, Hfb.
      eapply conv_delta; [exact Hdecl | | exact Hbd].
      pose proof (IHty _ _ _ _ Hcst) as Hcst'.
      cbn in Hcst'. rewrite forget_qsubst_instance, Hft in Hcst'. exact Hcst'.
    - (* qconv_Iota *)
      rewrite Hret, (forget_qiota_red ci.(ci_npar) p args br Hnl).
      eapply conv_iota_rel; try eassumption.
      + rewrite <- Hsc_eq. exact (IHty _ _ _ _ Hc).
      + rewrite nth_error_map, Hbr. reflexivity.
      + rewrite length_map. exact Hlen.
    - (* qconv_Proj_red *)
      eapply conv_proj; try eassumption.
      + exact (IHty _ _ _ _ Hp).
      + exact (IHty _ _ _ _ Harg).
      + rewrite nth_error_map, Hnth. reflexivity.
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
      eapply conv_η_fun.
      + split; [exact tt | exists sA; split; [exact (IHty _ _ _ _ HA) | exact (box_map (conj eq_refl) Hrel)]].
      + exact (IHty _ _ _ _ HB).
      + exact (IHty _ _ _ _ Ht).
      + exact (IHty _ _ _ _ Hu).
      + pose proof (IHc _ _ _ _ Heta) as Heta'.
        cbn in Heta'. rewrite !forget_qlift0, forget_qlift in Heta'. exact Heta'.
    - (* qconv_Raise *)
      eapply conv_Raise; [exact (IHc _ _ _ _ Htu) | exact (IHty _ _ _ _ HA) | exact Hs' | exact Hleq].
    - (* qconv_Lower *)
      eapply conv_Lower; [exact (IHc _ _ _ _ Htu) | exact (IHty _ _ _ _ HA) | exact Hs' | exact Hleq].
    - (* qconv_Up *)
      eapply conv_Up; try eassumption. exact (IHc _ _ _ _ HAA').
    - (* qconv_Up_refl *)
      eapply conv_up_refl; [exact (IHty _ _ _ _ HA) | exact Hs' | exact Heq].
    - (* qconv_Up_up *)
      eapply conv_up_up; [exact (IHty _ _ _ _ HA) | exact Hs' | exact Hs'' | exact Hleq1 | exact Hleq2].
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
      eapply type_Conv; [exact (IH _ _ _ _ Ht) | exact (IH _ _ _ _ HB) | exact (forget_qconv_gen IH _ _ _ _ Hconv)].
    - (* qtype_Up *)
      eapply type_Up; [exact (IH _ _ _ _ HA) | exact Hs' | exact Hleq].
    - (* qtype_Raise *)
      eapply type_Raise; [exact (IH _ _ _ _ Ht) | exact (IH _ _ _ _ HA) | exact Hs' | exact Hleq].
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
    - injection Heq as -> -> -> -> -> ->. split; assumption.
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
