(* Distributed under the terms of the MIT license. *)
(** Admit only inductive blocks whose checked form is the original block.
    A change of a field grade, including inside a type, must be visible. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames UniversesDec Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalUsage.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Local Definition fields_eq {A B} `{ReflectEq B} (fields : A -> B)
    (inj : forall x y, fields x = fields y -> x = y) : ReflectEq A.
Proof.
  refine {| eqb := fun x y => eqb (fields x) (fields y) |}.
  intros x y. destruct (eqb_spec (fields x) (fields y)); constructor; [now apply inj|congruence].
Defined.

#[local] Instance decl_eq : ReflectEq E.context_decl.
Proof.
  refine (fields_eq (fun d : E.context_decl =>
    (d.(TB.decl_name), d.(TB.decl_body), d.(TB.decl_type))) _).
  intros [] [] H. inversion H. reflexivity.
Defined.

#[local] Instance ctor_eq : ReflectEq E.constructor_body.
Proof.
  refine (fields_eq (fun c : E.constructor_body =>
    (c.(E.cstr_name), c.(E.cstr_args), c.(E.cstr_indices), c.(E.cstr_type), c.(E.cstr_arity))) _).
  intros [] [] H. inversion H. reflexivity.
Defined.

#[local] Instance proj_eq : ReflectEq E.projection_body.
Proof.
  refine (fields_eq (fun p : E.projection_body =>
    (p.(E.proj_name), p.(E.proj_relevance), p.(E.proj_type))) _).
  intros [] [] H. inversion H. reflexivity.
Defined.

#[local] Instance body_eq : ReflectEq E.one_inductive_body.
Proof.
  refine (fields_eq (fun b : E.one_inductive_body =>
    (b.(E.ind_name), b.(E.ind_indices), b.(E.ind_sort), b.(E.ind_type),
     b.(E.ind_kelim), b.(E.ind_ctors), b.(E.ind_projs), b.(E.ind_relevance))) _).
  intros [] [] H. inversion H. reflexivity.
Defined.

#[local] Instance block_eq : ReflectEq E.mutual_inductive_body.
Proof.
  refine (fields_eq (fun m : E.mutual_inductive_body =>
    (m.(E.ind_finite), m.(E.ind_npars), m.(E.ind_npars_rec), m.(E.ind_params),
     m.(E.ind_bodies), m.(E.ind_universes), m.(E.ind_variance))) _).
  intros [] [] H. inversion H. reflexivity.
Defined.

Definition graded_block_equal (x y : E.mutual_inductive_body) := eqb x y.

Lemma graded_block_equal_spec x y : graded_block_equal x y = true <-> x = y.
Proof. unfold graded_block_equal. destruct (eqb_spec x y); intuition congruence. Qed.

(** The block checker does not reconstruct the annotated values of
    telescope lets. Require assumption-only telescopes until those values
    can themselves be checked for runtime usage. *)
Definition graded_assumptions (Δ : E.context) :=
  forallb (fun d => match d.(TB.decl_body) with None => true | Some _ => false end) Δ.

Definition graded_body_fields (id : E.one_inductive_body) :=
  graded_assumptions id.(E.ind_indices) &&
  forallb (fun cd => graded_assumptions cd.(E.cstr_args)) id.(E.ind_ctors).

Definition graded_block_fields (md : E.mutual_inductive_body) :=
  graded_assumptions md.(E.ind_params) && forallb graded_body_fields md.(E.ind_bodies).

Lemma graded_block_abstract kn n base u Δ :
  graded_assumptions (abstract_block_context kn n base u Δ) = graded_assumptions Δ.
Proof.
  unfold abstract_block_context, mapi, graded_assumptions.
  generalize #|Δ| 0. induction Δ as [|[na [b|] A] ds ih]; intros; cbn; auto.
Qed.

Lemma graded_assumptions_usage Σ Γ Δ :
  check_lets Σ Γ = true -> graded_assumptions (trans_local Δ) = true ->
  check_lets Σ (Γ ,,, Δ) = true.
Proof.
  intros ok. induction Δ as [|[na [b|] A s] ds ih]; cbn; [auto|discriminate|].
  intro tail. now rw (ih tail).
Qed.

Local Lemma graded_fields_map {X Y : Type} (f : X -> option Y) xs ys (p : X -> bool) (q : Y -> bool)
    (step : forall x y, f x = Some y -> q y = true -> p x = true) :
  map_option_out (map f xs) = Some ys -> forallb q ys = true -> forallb p xs = true.
Proof.
  induction xs as [|x xs ih] in ys |- *; [reflexivity|].
  cbn [map map_option_out]. destruct (f x) as [y|] eqn:head; [|discriminate].
  destruct (map_option_out _) as [tail|] eqn:rest; [|discriminate].
  intros [= <-]. cbn. move/andP => [first other]. apply/andP. split.
  - exact (step x y head first).
  - exact (ih tail eq_refl other).
Qed.

Lemma graded_block_fields_sound Σ kn md raw :
  trans_minductive_body kn md = Some raw -> graded_block_fields raw = true ->
  check_declaration_usage Σ (InductiveDecl md) = true.
Proof.
  unfold trans_minductive_body.
  destruct (map_option_out _) as [bodies|] eqn:erased; [|discriminate].
  intros [= <-]. cbn [graded_block_fields E.ind_params E.ind_bodies check_declaration_usage].
  move/andP => [params fields].
  pose proof (ok := graded_assumptions_usage Σ [] md.(ind_params) eq_refl params).
  rw (app_context_nil_l _) in ok.
  rw ok. cbn [andb]. eapply graded_fields_map; [|exact erased|exact fields].
  intros id rid. unfold trans_one_ind_body. destruct id.(ind_kelim); [|discriminate].
  intros [= <-]. cbn [graded_body_fields E.ind_indices E.ind_ctors].
  move/andP => [indices ctors]. apply/andP. split.
  - now apply graded_assumptions_usage.
  - apply List.forallb_forall. intros cd member.
    unfold is_true in ctors. rw List.forallb_forall in ctors. specialize (ctors _ (List.in_map _ _ _ member)).
    cbn [trans_constructor_body E.cstr_args] in ctors.
    rw graded_block_abstract in ctors. now apply graded_assumptions_usage.
Qed.
