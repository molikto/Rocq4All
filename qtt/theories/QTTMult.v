(* Distributed under the terms of the MIT license. *)
(** * Phase 1.5 QTT [{0, ω}] Multiplicity Semiring and Mode Algebra

    Formalizes the 2-element computational erasure semiring [{0, ω}] used by
    [mytt] Phase 1.5 (see [mytt/docs/PHASE_1_5_QTT_ERASURE.md] and [src/core.rs]).
    - [MZero] ([@0]): erased at runtime, still proof-relevant in conversion.
    - [MMany] ([@ω]): retained at runtime (unrestricted usage).
    - [eff_mode σ s]: drops checking mode to [MZero] whenever sort [s] is
      propositional ([sSProp] or [sProp]). *)

From Stdlib Require Import Bool Lia.
From MetaRocq.Common Require Import Universes.

Set Default Goal Selector "!".

Inductive mult : Set :=
| MZero
| MMany.

Definition mult_eqb (a b : mult) : bool :=
  match a, b with
  | MZero, MZero => true
  | MMany, MMany => true
  | _, _ => false
  end.

Lemma mult_eq_dec (a b : mult) : {a = b} + {a <> b}.
Proof.
  decide equality.
Defined.

Lemma mult_eqb_spec (a b : mult) : reflect (a = b) (mult_eqb a b).
Proof.
  destruct a, b; constructor; congruence.
Qed.

(** Partial order: [MZero <= MZero], [MZero <= MMany], [MMany <= MMany].
    [mult_le usage avail] holds iff a binding with multiplicity [avail] may be
    used in a position requiring multiplicity [usage]. *)
Definition mult_le (usage avail : mult) : bool :=
  match usage, avail with
  | MZero, _ => true
  | MMany, MMany => true
  | MMany, MZero => false
  end.

(** Semiring multiplication: [0 * _ = _ * 0 = 0], [ω * ω = ω]. *)
Definition mult_mul (a b : mult) : mult :=
  match a, b with
  | MMany, MMany => MMany
  | _, _ => MZero
  end.

(** Sort-to-mode drop: checking a term in a propositional sort ([SProp]/[Prop])
    always drops the usage mode to [MZero], allowing [@0] variables inside proofs. *)
Definition eff_mode (σ : mult) (s : sort) : mult :=
  if Sort.is_propositional s then MZero else σ.

(* --- Algebraic & Order Properties --- *)

Lemma mult_le_refl (m : mult) : mult_le m m = true.
Proof. destruct m; reflexivity. Qed.

Lemma mult_le_trans (a b c : mult) :
  mult_le a b = true -> mult_le b c = true -> mult_le a c = true.
Proof. destruct a, b, c; simpl; congruence. Qed.

Lemma mult_le_antisym (a b : mult) :
  mult_le a b = true -> mult_le b a = true -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Lemma mult_le_zero_l (m : mult) : mult_le MZero m = true.
Proof. destruct m; reflexivity. Qed.

Lemma mult_le_many_r (m : mult) : mult_le m MMany = true.
Proof. destruct m; reflexivity. Qed.

Lemma mult_le_many_inv (m : mult) : mult_le MMany m = true -> m = MMany.
Proof. destruct m; simpl; congruence. Qed.

Lemma mult_mul_comm (a b : mult) : mult_mul a b = mult_mul b a.
Proof. destruct a, b; reflexivity. Qed.

Lemma mult_mul_assoc (a b c : mult) :
  mult_mul a (mult_mul b c) = mult_mul (mult_mul a b) c.
Proof. destruct a, b, c; reflexivity. Qed.

Lemma mult_mul_zero_l (m : mult) : mult_mul MZero m = MZero.
Proof. destruct m; reflexivity. Qed.

Lemma mult_mul_zero_r (m : mult) : mult_mul m MZero = MZero.
Proof. destruct m; reflexivity. Qed.

Lemma mult_mul_many_l (m : mult) : mult_mul MMany m = m.
Proof. destruct m; reflexivity. Qed.

Lemma mult_mul_many_r (m : mult) : mult_mul m MMany = m.
Proof. destruct m; reflexivity. Qed.

Lemma mult_mul_idem (m : mult) : mult_mul m m = m.
Proof. destruct m; reflexivity. Qed.

Lemma mult_mul_mono (a a' b b' : mult) :
  mult_le a a' = true -> mult_le b b' = true ->
  mult_le (mult_mul a b) (mult_mul a' b') = true.
Proof. destruct a, a', b, b'; simpl; congruence. Qed.

Lemma mult_mul_le_l (a b : mult) : mult_le (mult_mul a b) a = true.
Proof. destruct a, b; reflexivity. Qed.

Lemma mult_mul_le_r (a b : mult) : mult_le (mult_mul a b) b = true.
Proof. destruct a, b; reflexivity. Qed.

Lemma eff_mode_prop (σ : mult) (s : sort) :
  Sort.is_propositional s = true -> eff_mode σ s = MZero.
Proof. unfold eff_mode. intros H. rewrite H. reflexivity. Qed.

Lemma eff_mode_type (σ : mult) (s : sort) :
  Sort.is_propositional s = false -> eff_mode σ s = σ.
Proof. unfold eff_mode. intros H. rewrite H. reflexivity. Qed.

Lemma eff_mode_zero (s : sort) : eff_mode MZero s = MZero.
Proof. unfold eff_mode. destruct (Sort.is_propositional s); reflexivity. Qed.

Lemma eff_mode_le (σ : mult) (s : sort) : mult_le (eff_mode σ s) σ = true.
Proof. unfold eff_mode. destruct (Sort.is_propositional s); destruct σ; reflexivity. Qed.

Lemma eff_mode_mono (σ σ' : mult) (s : sort) :
  mult_le σ σ' = true -> mult_le (eff_mode σ s) (eff_mode σ' s) = true.
Proof.
  unfold eff_mode. destruct (Sort.is_propositional s); auto.
Qed.

Lemma eff_mode_idem (σ : mult) (s : sort) :
  eff_mode (eff_mode σ s) s = eff_mode σ s.
Proof. unfold eff_mode. destruct (Sort.is_propositional s); reflexivity. Qed.

Lemma eff_mode_mul_l (σ ρ : mult) (s : sort) :
  eff_mode (mult_mul σ ρ) s = mult_mul (eff_mode σ s) ρ.
Proof.
  unfold eff_mode. destruct (Sort.is_propositional s); destruct σ, ρ; reflexivity.
Qed.

Lemma eff_mode_mul_r (σ ρ : mult) (s : sort) :
  eff_mode (mult_mul σ ρ) s = mult_mul σ (eff_mode ρ s).
Proof.
  unfold eff_mode. destruct (Sort.is_propositional s); destruct σ, ρ; reflexivity.
Qed.

Lemma eff_mode_many_inv (σ : mult) (s : sort) :
  eff_mode σ s = MMany -> σ = MMany /\ Sort.is_propositional s = false.
Proof.
  unfold eff_mode. destruct (Sort.is_propositional s) eqn:Hp; destruct σ; simpl; intuition discriminate.
Qed.

Lemma eff_mode_le_zero_absurd (s : sort) :
  Sort.is_propositional s = false ->
  mult_le (eff_mode MMany s) MZero = true -> False.
Proof.
  unfold eff_mode. intros H. rewrite H. simpl. discriminate.
Qed.

Lemma eff_mode_subst_instance (σ : mult) (u : Instance.t) (s : sort) :
  eff_mode σ (subst_instance_sort u s) = eff_mode σ s.
Proof.
  unfold eff_mode. destruct s; reflexivity.
Qed.
