(* Distributed under the terms of the MIT license. *)
(** Sort lifts must preserve the usage of their payload. A proof
    beta step can still discard a runtime obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICNormalForms PCUICDeepNormal PCUICConversionChain PCUICUsage
  PCUICUsageTyping PCUICGlobalUsage PCUICResultClassification PCUICResultSafety.

Module ResultTests.
Section Boundary.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Local Definition zero := mkBindAnnMult nAnon Relevant MZero.
Local Definition s := Sort.type0.
Local Definition A := tSort s.
Local Definition Γ := [vass zero (Sort.super s) A].
Local Definition lifted := tUp s s (tRel 0).

Example sort_lift_cannot_hide_zero_use :
  (check_lets Σ Γ = true) × graded_typing Σ Γ MZero lifted A ×
  (graded_typing Σ Γ MMany lifted A -> False) ×
  whred1 Σ Γ lifted (tRel 0) × result_grade (Σ := Σ) Γ A MZero ×
  graded_typing Σ Γ MZero (tRel 0) A × (graded_typing Σ Γ MMany (tRel 0) A -> False).
Proof.
  assert (hw : wf_local Σ Γ).
  { apply localenv_cons_abs; [constructor|]. split; [exact tt|].
    exists (Sort.super s). split; [apply type_Sort; [constructor|apply wf_sort_type0]|].
    constructor. split; reflexivity. }
  assert (ht : Σ ⨾ Γ ⊢ tRel 0 : A) by exact (type_Rel Σ Γ 0 _ hw eq_refl).
  split; [reflexivity|]. split.
  - split; [apply type_Up; [exact ht|apply wf_sort_type0|reflexivity]|reflexivity].
  - split; [intros [_ use]; discriminate|].
    split; [apply dn_up_refl, normal_sort_eqb_refl|]. split.
    + right. exists s. constructor.
    + split; [now apply graded_static|intros [_ use]; discriminate].
Qed.

Context (prop_ok : wf_sort Σ sSProp).
Local Definition proof_name := mkBindAnnMult nAnon Irrelevant MMany.
Local Definition P := tSort sSProp.
Local Definition Δ := [vass zero (Sort.super sSProp) P].
Local Definition Ξ := Δ ,, vass proof_name sSProp (tRel 0).
Local Definition idp := tLambda proof_name sSProp sSProp (tRel 1) (tRel 2) (tRel 0).
Local Definition applied := tApp proof_name sSProp sSProp (tRel 1) (tRel 2) idp (tRel 0).

Example proof_beta_loses_runtime_usage :
  (check_lets Σ Ξ = true) × graded_typing Σ Ξ MMany applied (tRel 1) ×
  whred1 Σ Ξ applied (tRel 0) × result_grade (Σ := Σ) Ξ (tRel 1) MZero ×
  graded_typing Σ Ξ MZero (tRel 0) (tRel 1) ×
  (graded_typing Σ Ξ MMany (tRel 0) (tRel 1) -> False).
Proof.
  assert (hw : wf_local Σ Δ).
  { apply localenv_cons_abs; [constructor|]. split; [exact tt|].
    exists (Sort.super sSProp). split; [apply type_Sort; [constructor|exact prop_ok]|].
    constructor. split; reflexivity. }
  assert (hx : wf_local Σ Ξ).
  { apply localenv_cons_abs; [exact hw|]. split; [exact tt|].
    exists sSProp. split; [exact (type_Rel Σ Δ 0 _ hw eq_refl)|].
    constructor. split; reflexivity. }
  assert (ha : Σ ⨾ Ξ ⊢ tRel 1 : P) by exact (type_Rel Σ Ξ 1 _ hx eq_refl).
  assert (hd : lift_typing typing Σ Ξ (j_vass_s proof_name (tRel 1) sSProp)).
  { split; [exact tt|]. exists sSProp. split; [exact ha|constructor; split; reflexivity]. }
  pose (Ω := Ξ ,, vass proof_name sSProp (tRel 1)).
  assert (he : wf_local Σ Ω) by (apply localenv_cons_abs; assumption).
  assert (hb : Σ ⨾ Ω ⊢ tRel 2 : P) by exact (type_Rel Σ Ω 2 _ he eq_refl).
  assert (ht : Σ ⨾ Ξ ⊢ tRel 0 : tRel 1) by exact (type_Rel Σ Ξ 0 _ hx eq_refl).
  split; [reflexivity|]. split.
  - split; [|reflexivity].
    refine (type_App Σ Ξ idp proof_name (tRel 1) (tRel 2) sSProp sSProp (tRel 0) hd hb _ ht).
    apply type_Lambda; [exact hd|exact hb|exact (type_Rel Σ Ω 0 _ he eq_refl)].
  - split; [apply dn_beta|]. split.
    + left. exists sSProp. exact (ha, eq_refl).
    + split; [now apply graded_static|intros [_ use]; discriminate].
Qed.
End Boundary.
End ResultTests.
