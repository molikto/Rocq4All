(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Logical Consistency in Every Model of [IZFU]

    By composing [forget_typing] with Rocq4All's set-theoretic soundness
    ([MetaRocq.SetModel.Consistency]), we obtain FULL machine-checked logical
    consistency for [mytt] Phase 1.5 QTT [{0, ω}] across all four axiom tiers:
    1. [QTTConsistency] (axiom-free, in every model of [IZFU]):
       - [qtt_sprop_consistency]: no closed [qtyping] term of [forall P : SProp, P] (at ANY mode [σ] and domain multiplicity [ρ]).
       - [qtt_prop_consistency]: no closed [qtyping] term of [forall P : Prop, P].
       - [qtt_empty_inductive]: no closed [qtyping] inhabitant of any empty inductive type [False]/[Empty].
    2. [QTTConsistencyAxioms] (in every model of [IZFU], with [safe_axioms]:
       [proof_irrelevance], [uip], [uip_refl], [streicher_k], [propext],
       [funext], [quot_sound], [sprop_eq] — matching Option A [TTsEq]!).
    3. [QTTConsistencyEM] (in every model of [IZFU_EM], with Excluded Middle).
    4. [QTTConsistencyAC] (in every model of [IZFU_AC], with Excluded Middle + Choice).

    Zero [Admitted], zero extra axioms beyond Rocq4All's [IZFU] module signature. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory ConsistencySpec Consistency.
From MetaRocq.QTT Require Export QTTMult QTTSyntax QTTTyping QTTErasure.

Set Default Goal Selector "!".

(** ** 1. Axiom-Free Consistency in Every Model of [IZFU] *)

Module QTTConsistency (Z : IZFU).
  Module Import C := Consistency Z.

  Theorem qtt_sprop_consistency (Σ : global_env_ext) (Μ : qenv) na ρ σ t :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker)
      sprop_checker_flags structural_guard_checker Σ ->
    only_supported Σ.1 ->
    axiom_free Σ.1 ->
    @qtyping sprop_checker_flags structural_guard_checker Σ Μ [] σ
      t (qProd na ρ (Sort.super sSProp) sSProp (qSort sSProp) (qRel 0)) ->
    False.
  Proof.
    intros hretro hwf hni haf Hty.
    exact (C.sprop_consistency Σ na (forget t) hretro hwf hni haf
             (@forget_typing sprop_checker_flags structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

  Theorem qtt_prop_consistency (Σ : global_env_ext) (Μ : qenv) na ρ σ t :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker)
      prop_checker_flags structural_guard_checker Σ ->
    only_supported Σ.1 ->
    axiom_free Σ.1 ->
    @qtyping prop_checker_flags structural_guard_checker Σ Μ [] σ
      t (qProd na ρ (Sort.super sProp) sProp (qSort sProp) (qRel 0)) ->
    False.
  Proof.
    intros hretro hwf hni haf Hty.
    exact (C.prop_consistency Σ na (forget t) hretro hwf hni haf
             (@forget_typing prop_checker_flags structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

  Theorem qtt_empty_inductive {cf : checker_flags} (Σ : global_env_ext) (Μ : qenv)
      ind u args σ t mdecl idecl :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker)
      cf structural_guard_checker Σ ->
    only_supported Σ.1 ->
    axiom_free Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    @qtyping cf structural_guard_checker Σ Μ [] σ t (qInd ind u args) ->
    False.
  Proof.
    intros hretro hwf hni haf hdecl hctors Hty.
    exact (@C.empty_inductive cf Σ ind u (List.map forget args) (forget t) mdecl idecl
             hretro hwf hni haf hdecl hctors
             (@forget_typing cf structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

End QTTConsistency.

(** ** 2. Consistency with [safe_axioms] (FunExt, PropExt, UIP, ProofIrrel, Quot.sound, SProp Eq) *)

Module QTTConsistencyAxioms (Z : IZFU).
  Module Import CA := ConsistencyAxioms Z.

  Theorem qtt_sprop_consistency (Σ : global_env_ext) (Μ : qenv) na ρ σ t :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker)
      sprop_checker_flags structural_guard_checker Σ ->
    only_supported Σ.1 ->
    safe_axioms Σ.1 ->
    @qtyping sprop_checker_flags structural_guard_checker Σ Μ [] σ
      t (qProd na ρ (Sort.super sSProp) sSProp (qSort sSProp) (qRel 0)) ->
    False.
  Proof.
    intros hretro hwf hni hna Hty.
    exact (CA.sprop_consistency Σ na (forget t) hretro hwf hni hna
             (@forget_typing sprop_checker_flags structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

  Theorem qtt_prop_consistency (Σ : global_env_ext) (Μ : qenv) na ρ σ t :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker)
      prop_checker_flags structural_guard_checker Σ ->
    only_supported Σ.1 ->
    safe_axioms Σ.1 ->
    @qtyping prop_checker_flags structural_guard_checker Σ Μ [] σ
      t (qProd na ρ (Sort.super sProp) sProp (qSort sProp) (qRel 0)) ->
    False.
  Proof.
    intros hretro hwf hni hna Hty.
    exact (CA.prop_consistency Σ na (forget t) hretro hwf hni hna
             (@forget_typing prop_checker_flags structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

  Theorem qtt_empty_inductive {cf : checker_flags} (Σ : global_env_ext) (Μ : qenv)
      ind u args σ t mdecl idecl :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker)
      cf structural_guard_checker Σ ->
    only_supported Σ.1 ->
    safe_axioms Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    @qtyping cf structural_guard_checker Σ Μ [] σ t (qInd ind u args) ->
    False.
  Proof.
    intros hretro hwf hni hna hdecl hctors Hty.
    exact (@CA.empty_inductive cf Σ ind u (List.map forget args) (forget t) mdecl idecl
             hretro hwf hni hna hdecl hctors
             (@forget_typing cf structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

End QTTConsistencyAxioms.

(** ** 3. Consistency with Excluded Middle in Every Model of [IZFU_EM] *)

Module QTTConsistencyEM (Z : IZFU_EM).
  Module Import CEM := ConsistencyEM Z.

  Theorem qtt_sprop_consistency (Σ : global_env_ext) (Μ : qenv) na ρ σ t :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker)
      sprop_checker_flags structural_guard_checker Σ ->
    only_supported Σ.1 ->
    classical_safe_axioms Σ.1 ->
    @qtyping sprop_checker_flags structural_guard_checker Σ Μ [] σ
      t (qProd na ρ (Sort.super sSProp) sSProp (qSort sSProp) (qRel 0)) ->
    False.
  Proof.
    intros hretro hwf hni hna Hty.
    exact (CEM.sprop_consistency Σ na (forget t) hretro hwf hni hna
             (@forget_typing sprop_checker_flags structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

  Theorem qtt_prop_consistency (Σ : global_env_ext) (Μ : qenv) na ρ σ t :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker)
      prop_checker_flags structural_guard_checker Σ ->
    only_supported Σ.1 ->
    classical_safe_axioms Σ.1 ->
    @qtyping prop_checker_flags structural_guard_checker Σ Μ [] σ
      t (qProd na ρ (Sort.super sProp) sProp (qSort sProp) (qRel 0)) ->
    False.
  Proof.
    intros hretro hwf hni hna Hty.
    exact (CEM.prop_consistency Σ na (forget t) hretro hwf hni hna
             (@forget_typing prop_checker_flags structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

  Theorem qtt_empty_inductive {cf : checker_flags} (Σ : global_env_ext) (Μ : qenv)
      ind u args σ t mdecl idecl :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker)
      cf structural_guard_checker Σ ->
    only_supported Σ.1 ->
    classical_safe_axioms Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    @qtyping cf structural_guard_checker Σ Μ [] σ t (qInd ind u args) ->
    False.
  Proof.
    intros hretro hwf hni hna hdecl hctors Hty.
    exact (@CEM.empty_inductive cf Σ ind u (List.map forget args) (forget t) mdecl idecl
             hretro hwf hni hna hdecl hctors
             (@forget_typing cf structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

End QTTConsistencyEM.

(** ** 4. Consistency with Excluded Middle + Choice in Every Model of [IZFU_AC] *)

Module QTTConsistencyAC (Z : IZFU_AC).
  Module Import CAC := ConsistencyAC Z.

  Theorem qtt_sprop_consistency (Σ : global_env_ext) (Μ : qenv) na ρ σ t :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker)
      sprop_checker_flags structural_guard_checker Σ ->
    only_supported Σ.1 ->
    choice_safe_axioms Σ.1 ->
    @qtyping sprop_checker_flags structural_guard_checker Σ Μ [] σ
      t (qProd na ρ (Sort.super sSProp) sSProp (qSort sSProp) (qRel 0)) ->
    False.
  Proof.
    intros hretro hwf hni hna Hty.
    exact (CAC.sprop_consistency Σ na (forget t) hretro hwf hni hna
             (@forget_typing sprop_checker_flags structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

  Theorem qtt_prop_consistency (Σ : global_env_ext) (Μ : qenv) na ρ σ t :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion prop_checker_flags structural_guard_checker)
      prop_checker_flags structural_guard_checker Σ ->
    only_supported Σ.1 ->
    choice_safe_axioms Σ.1 ->
    @qtyping prop_checker_flags structural_guard_checker Σ Μ [] σ
      t (qProd na ρ (Sort.super sProp) sProp (qSort sProp) (qRel 0)) ->
    False.
  Proof.
    intros hretro hwf hni hna Hty.
    exact (CAC.prop_consistency Σ na (forget t) hretro hwf hni hna
             (@forget_typing prop_checker_flags structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

  Theorem qtt_empty_inductive {cf : checker_flags} (Σ : global_env_ext) (Μ : qenv)
      ind u args σ t mdecl idecl :
    Σ.1.(retroknowledge) = Retroknowledge.empty ->
    @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker)
      cf structural_guard_checker Σ ->
    only_supported Σ.1 ->
    choice_safe_axioms Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    @qtyping cf structural_guard_checker Σ Μ [] σ t (qInd ind u args) ->
    False.
  Proof.
    intros hretro hwf hni hna hdecl hctors Hty.
    exact (@CAC.empty_inductive cf Σ ind u (List.map forget args) (forget t) mdecl idecl
             hretro hwf hni hna hdecl hctors
             (@forget_typing cf structural_guard_checker _ _ _ _ _ _ Hty)).
  Qed.

End QTTConsistencyAC.
