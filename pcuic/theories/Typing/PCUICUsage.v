(* Distributed under the terms of the MIT license. *)
(** Zero and unrestricted use on the original annotated PCUIC syntax.
    The list is in de Bruijn order. The typing layer obtains it from the
    very same declarations as [typing]. *)
From Stdlib Require Import Lia Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.

Definition mult_mul (σ ρ : mult) :=
  match σ with MZero => MZero | MMany => ρ end.

Definition runtime_grade (na : aname) (s : sort) :=
  if Sort.is_sprop s then MZero else na.(binder_mult).

Definition at_grade (σ : mult) (check : bool) :=
  match σ with MZero => true | MMany => check end.

Definition available (γ : list mult) (i : nat) :=
  match nth_error γ i with Some MMany => true | _ => false end.

(** Type annotations and codes are static. A function into SProp or its
    application has no computational subterms. A let has no result sort on
    the node, so we conservatively keep the ambient mode for its body.
    Unsupported computational forms fail closed, including global calls
    until their bodies have a corresponding usage invariant. *)
Fixpoint runtime_usage (t : term) (γ : list mult) : bool :=
  match t with
  | tRel i => available γ i
  | tSort _ | tUp _ _ _ | tProd _ _ _ _ _ | tInd _ _ _ => true
  | tLambda na sA sB _ _ b =>
      if Sort.is_sprop sB then true
      else runtime_usage b (runtime_grade na sA :: γ)
  | tLetIn na s b _ t _ =>
      let ρ := runtime_grade na s in
      at_grade ρ (runtime_usage b γ) && runtime_usage t (ρ :: γ)
  | tApp na sA sB _ _ f a =>
      if Sort.is_sprop sB then true
      else runtime_usage f γ && at_grade (runtime_grade na sA) (runtime_usage a γ)
  | _ => false
  end.

Definition usage (γ : list mult) (σ : mult) (t : term) :=
  at_grade σ (runtime_usage t γ).

Lemma available_lift i (pre γ δ : list mult) :
  available (pre ++ γ) i = true ->
  available (pre ++ δ ++ γ) (if Nat.leb #|pre| i then #|δ| + i else i) = true.
Proof.
  unfold available. destruct (Nat.leb_spec0 #|pre| i).
  - rewrite !List.nth_error_app2 by lia.
    replace (#|δ| + i - #|pre| - #|δ|) with (i - #|pre|) by lia. trivial.
  - rewrite !List.nth_error_app1 by lia. trivial.
Qed.

Lemma runtime_usage_lift : forall t pre γ δ,
  runtime_usage t (pre ++ γ) = true ->
  runtime_usage (lift #|δ| #|pre| t) (pre ++ δ ++ γ) = true.
Proof.
  fix IH 1. destruct t; intros pre γ δ; cbn [runtime_usage lift];
    try discriminate; try reflexivity.
  - apply available_lift.
  - destruct (Sort.is_sprop sB); [reflexivity|].
    apply (IH _ (runtime_grade na sA :: pre)).
  - rewrite !Bool.andb_true_iff. intros [hb ht]. split.
    + destruct (runtime_grade na sB); [reflexivity|]. now apply IH.
    + now apply (IH _ (runtime_grade na sB :: pre)).
  - destruct (Sort.is_sprop sB); [reflexivity|].
    rewrite !Bool.andb_true_iff. intros [hf ha]. split.
    + now apply IH.
    + destruct (runtime_grade na sA); [reflexivity|]. now apply IH.
Qed.

Lemma usage_lift σ t pre γ δ :
  usage (pre ++ γ) σ t = true ->
  usage (pre ++ δ ++ γ) σ (lift #|δ| #|pre| t) = true.
Proof. destruct σ; [reflexivity|apply runtime_usage_lift]. Qed.

Lemma available_subst i pre γ ρ u :
  usage γ ρ u = true ->
  available (pre ++ ρ :: γ) i = true ->
  runtime_usage (subst [u] #|pre| (tRel i)) (pre ++ γ) = true.
Proof.
  intros hu. cbn [subst]. unfold available.
  destruct (Nat.leb_spec0 #|pre| i).
  - rewrite List.nth_error_app2 by lia.
    destruct (i - #|pre|) as [|j] eqn:e.
    + cbn. destruct ρ; [discriminate|].
      intros _. exact (runtime_usage_lift u [] γ pre hu).
    + cbn. replace (nth_error (@nil term) j) with (@None term) by (destruct j; reflexivity).
      cbn. unfold available. rewrite List.nth_error_app2 by lia.
      replace (i - 1 - #|pre|) with j by lia. trivial.
  - cbn. unfold available. rewrite !List.nth_error_app1 by lia. trivial.
Qed.

Lemma runtime_usage_subst : forall t pre γ ρ u,
  usage γ ρ u = true ->
  runtime_usage t (pre ++ ρ :: γ) = true ->
  runtime_usage (subst [u] #|pre| t) (pre ++ γ) = true.
Proof.
  fix IH 1. destruct t; intros pre γ ρ arg hu; cbn [runtime_usage subst];
    try discriminate; try reflexivity.
  - exact (available_subst _ pre γ ρ arg hu).
  - destruct (Sort.is_sprop sB); [reflexivity|].
    apply (IH _ (runtime_grade na sA :: pre) γ ρ arg hu).
  - rewrite !Bool.andb_true_iff. intros [hb ht]. split.
    + destruct (runtime_grade na sB); [reflexivity|]. now apply (IH _ pre γ ρ arg hu).
    + now apply (IH _ (runtime_grade na sB :: pre) γ ρ arg hu).
  - destruct (Sort.is_sprop sB); [reflexivity|].
    rewrite !Bool.andb_true_iff. intros [hf ha]. split.
    + now apply (IH _ pre γ ρ arg hu).
    + destruct (runtime_grade na sA); [reflexivity|]. now apply (IH _ pre γ ρ arg hu).
Qed.

Lemma usage_subst σ t pre γ ρ u :
  usage γ (mult_mul σ ρ) u = true ->
  usage (pre ++ ρ :: γ) σ t = true ->
  usage (pre ++ γ) σ (subst [u] #|pre| t) = true.
Proof. destruct σ; [reflexivity|apply runtime_usage_subst]. Qed.
