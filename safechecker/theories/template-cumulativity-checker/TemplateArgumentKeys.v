(* Distributed under the terms of the MIT license. *)
(** Application arguments follow assumptions in declaration order. A let
    is substituted before the next argument and consumes no argument. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICContextSubst PCUICUnivSubst
  PCUICCumulativitySpec PCUICUnivSubstitutionConv.
Set Default Goal Selector "!".

Fixpoint argument_keys (tel : context) : list (relevance * mult) :=
  match tel with
  | [] => []
  | d :: tail =>
      match d.(decl_body) with
      | None => binder_key d.(decl_name) :: argument_keys tail
      | Some _ => argument_keys tail
      end
  end.

Lemma argument_keys_subst values k tel :
  argument_keys (subst_telescope values k tel) = argument_keys tel.
Proof.
  induction tel as [|[na [b|] A s] tel ih] in k |- *; [reflexivity| |].
  all: rewrite subst_telescope_cons; cbn; now rewrite ih.
Qed.

Lemma argument_keys_instance u tel :
  argument_keys (subst_instance u (tel : context)) = argument_keys tel.
Proof.
  induction tel as [|[na [b|] A s] tel ih]; [reflexivity| |].
  - exact ih.
  - exact (f_equal (cons (binder_key na)) ih).
Qed.

Lemma argument_keys_ind md id u v :
  argument_keys (List.rev (ind_telescope md id u)) =
  argument_keys (List.rev (ind_telescope md id v)).
Proof. unfold ind_telescope. now rewrite !rev_subst_instance, !argument_keys_instance. Qed.

Lemma argument_keys_cstr ind md cd u v :
  argument_keys (List.rev (cstr_telescope ind md cd u)) =
  argument_keys (List.rev (cstr_telescope ind md cd v)).
Proof.
  unfold cstr_telescope.
  now rewrite <- !subst_instance_app_ctx, !rev_subst_instance, !argument_keys_instance.
Qed.
