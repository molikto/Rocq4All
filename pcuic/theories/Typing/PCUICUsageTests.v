(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICUsage PCUICUsageTyping PCUICTyping PCUICNormalForms.

(** The comparator must distinguish products even when their names, relevance,
    sorts and children are identical. This statement needs no normalization. *)
Lemma normal_product_mult phi (na na' : aname) sa sb a b sa' sb' a' b' :
  normal_form_eqb phi
    (nfProd (binder_key na) sa sb a b)
    (nfProd (binder_key na') sa' sb' a' b') = true ->
  na.(binder_mult) = na'.(binder_mult).
Proof.
  cbn [normal_form_eqb].
  repeat rewrite Bool.andb_true_iff. intros [[[[[h _] _] _] _] _].
  apply eq_binder_mult. now apply eqb_eq in h.
Qed.

Module UsageTests.
Local Definition zero := mkBindAnnMult nAnon Relevant MZero.
Local Definition many := mkBindAnn nAnon Relevant.
Local Definition s := Sort.type0.
Local Definition A := tSort s.

Example rename_preserves_grade :
  eqb_binder_annot zero (mkBindAnnMult (nNamed "x") Relevant MZero) = true.
Proof. reflexivity. Qed.

Example compare_grades :
  eqb_binder_annot zero many = false.
Proof. reflexivity. Qed.

Example erased_identity_rejected :
  usage empty_global_env [] MMany (tLambda zero s s A A (tRel 0)) = false.
Proof. reflexivity. Qed.

Example unrestricted_identity :
  usage empty_global_env [] MMany (tLambda many s s A A (tRel 0)) = true.
Proof. reflexivity. Qed.

Example static_dependency :
  usage empty_global_env [] MMany (tProd zero s s A (tRel 0)) = true.
Proof. reflexivity. Qed.

Example erased_argument :
  usage empty_global_env [MZero; MMany] MMany (tApp zero s s A A (tRel 1) (tRel 0)) = true.
Proof. reflexivity. Qed.

Example runtime_argument :
  usage empty_global_env [MZero; MMany] MMany (tApp many s s A A (tRel 1) (tRel 0)) = false.
Proof. reflexivity. Qed.

Example erased_let_escape :
  usage empty_global_env [] MMany (tLetIn zero s A A (tRel 0) A) = false.
Proof. reflexivity. Qed.
Example sprop_argument_is_static :
  usage empty_global_env [MZero; MMany] MMany (tApp many sSProp s A A (tRel 1) (tRel 0)) = true.
Proof. reflexivity. Qed.

Example prop_argument_respects_annotation :
  usage empty_global_env [MZero; MMany] MMany (tApp many sProp s A A (tRel 1) (tRel 0)) = false.
Proof. reflexivity. Qed.

Example erased_let_static_only :
  usage empty_global_env [MZero] MMany (tLetIn zero s (tRel 0) A (tProd many s s (tRel 0) A) A) = true.
Proof. reflexivity. Qed.
End UsageTests.

(** A closed identity on propositions, tested against the actual typing
    judgment. Its input is a proposition, not an inhabitant of one. *)
Module TypedUsageTests.
Section Identity.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (prop_ok : wf_sort Σ sProp).

Local Definition ann ρ := mkBindAnnMult nAnon Relevant ρ.
Local Definition U := Sort.super sProp.
Local Definition P := tSort sProp.
Local Definition ident ρ := tLambda (ann ρ) U U P P (tRel 0).
Local Definition ident_ty ρ := tProd (ann ρ) U U P P.

Lemma ident_typed ρ : Σ ⨾ [] ⊢ ident ρ : ident_ty ρ.
Proof.
  assert (hd : lift_typing typing Σ [] (j_vass_s (ann ρ) P U)).
  { split; [exact tt|]. exists U. split.
    - apply type_Sort; [constructor|assumption].
    - constructor. split; reflexivity. }
  assert (hw : wf_local Σ [vass (ann ρ) U P]).
  { apply localenv_cons_abs; [constructor|exact hd]. }
  apply type_Lambda; [exact hd|now apply type_Sort|].
  exact (type_Rel Σ _ 0 _ hw eq_refl).
Qed.

Example static_ident : graded_typing Σ [] MZero (ident MZero) (ident_ty MZero).
Proof. apply graded_static, ident_typed. Qed.

Example runtime_ident : graded_typing Σ [] MMany (ident MMany) (ident_ty MMany).
Proof. split; [apply ident_typed|reflexivity]. Qed.

Example no_runtime_ident T : graded_typing Σ [] MMany (ident MZero) T -> False.
Proof. intros [_ hu]. discriminate hu. Qed.
End Identity.
End TypedUsageTests.
