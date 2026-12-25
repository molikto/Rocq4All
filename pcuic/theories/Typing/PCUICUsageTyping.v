(* Distributed under the terms of the MIT license. *)
(** The computational judgment refines the original [typing]. In particular
    conversion, context formation and type annotations use that judgment
    directly. There is no second term language or translation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUsage.

Definition context_grades (Γ : context) :=
  map (fun d : context_decl => runtime_grade d.(decl_name) d.(decl_sort)) Γ.

Definition result_mode σ (s : sort) :=
  if Sort.is_sprop s then MZero else σ.

Section UsageTyping.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Definition graded_typing (Γ : context) σ t T :=
  ((Σ ⨾ Γ ⊢ t : T) * (usage (context_grades Γ) σ t = true))%type.

Lemma graded_static Γ t T :
  Σ ⨾ Γ ⊢ t : T -> graded_typing Γ MZero t T.
Proof. intro ht. split; [assumption|reflexivity]. Qed.

Lemma graded_rel Γ σ i d :
  wf_local Σ Γ -> nth_error Γ i = Some d ->
  (σ = MMany -> runtime_grade d.(decl_name) d.(decl_sort) = MMany) ->
  graded_typing Γ σ (tRel i) (lift0 (S i) d.(decl_type)).
Proof.
  intros wfΓ hi allowed. split.
  - now apply type_Rel.
  - destruct σ; [reflexivity|].
    change (available (context_grades Γ) i = true).
    unfold available, context_grades.
    rewrite List.nth_error_map, hi. cbn. now rewrite (allowed eq_refl).
Qed.

Lemma graded_lambda Γ σ na sA sB A B t :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
  graded_typing (Γ ,, vass na sA A) (result_mode σ sB) t B ->
  graded_typing Γ σ (tLambda na sA sB A B t) (tProd na sA sB A B).
Proof.
  intros hA hB [ht ut]. split.
  - now apply type_Lambda.
  - destruct σ; [reflexivity|]. unfold result_mode in ut.
    cbn [usage at_grade runtime_usage runtime_usage_in].
    destruct (Sort.is_sprop sB); [reflexivity|exact ut].
Qed.

Lemma graded_app Γ σ na sA sB A B f a :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
  graded_typing Γ (result_mode σ sB) f (tProd na sA sB A B) ->
  graded_typing Γ (mult_mul (result_mode σ sB) (runtime_grade na sA)) a A ->
  graded_typing Γ σ (tApp na sA sB A B f a) (B {0 := a}).
Proof.
  intros hA hB [hf uf] [ha ua]. split.
  - now apply type_App.
  - destruct σ; [reflexivity|]. unfold result_mode in uf, ua.
    cbn [usage at_grade runtime_usage runtime_usage_in].
    destruct (Sort.is_sprop sB); [reflexivity|].
    apply Bool.andb_true_iff. split; assumption.
Qed.

Lemma graded_let Γ σ na s sA b B t A :
  lift_typing typing Σ Γ (Judge (Some b) B (Some s) (Some na.(binder_relevance))) ->
  usage (context_grades Γ) (mult_mul σ (runtime_grade na s)) b = true ->
  Σ ⨾ Γ ,, vdef na s b B ⊢ A : tSort sA ->
  graded_typing (Γ ,, vdef na s b B) σ t A ->
  graded_typing Γ σ (tLetIn na s b B t A) (A {0 := b}).
Proof.
  intros hb ub hA [ht ut]. split.
  - now apply type_LetIn with sA.
  - destruct σ; [reflexivity|]. cbn [usage at_grade runtime_usage runtime_usage_in].
    apply Bool.andb_true_iff. split; assumption.
Qed.
End UsageTyping.

From MetaRocq.PCUIC Require Import PCUICLiftSubst PCUICWeakeningTyp PCUICSubslet PCUICSubstitution.

Lemma grades_app Γ Δ :
  context_grades (Γ ,,, Δ) = context_grades Δ ++ context_grades Γ.
Proof. apply List.map_app. Qed.

Lemma grades_lift_context n Γ :
  context_grades (lift_context n 0 Γ) = context_grades Γ.
Proof.
  induction Γ as [|d Γ IH]; [reflexivity|].
  rewrite lift_context_snoc0. unfold context_grades in *. cbn. now rewrite IH.
Qed.

Lemma grades_subst_context s Γ :
  context_grades (subst_context s 0 Γ) = context_grades Γ.
Proof.
  induction Γ as [|d Γ IH]; [reflexivity|].
  change (context_grades (subst_context s 0 (Γ ,, d)) = context_grades (d :: Γ)).
  rewrite subst_context_snoc0. unfold context_grades in *. cbn. now rewrite IH.
Qed.

Section Structural.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma graded_weakening Γ Δ Ξ σ t T :
  wf_local Σ (Γ ,,, Ξ) ->
  graded_typing Σ (Γ ,,, Δ) σ t T ->
  graded_typing Σ (Γ ,,, Ξ ,,, lift_context #|Ξ| 0 Δ) σ
    (lift #|Ξ| #|Δ| t) (lift #|Ξ| #|Δ| T).
Proof.
  intros wfext [ht ut]. split.
  - exact (weakening_typing (wfΣ := wfΣ) wfext ht).
  - rewrite !grades_app, grades_lift_context. rewrite grades_app in ut.
    pose proof (usage_lift σ t _ _ (context_grades Ξ) ut) as h.
    unfold context_grades in h. now rewrite !List.length_map in h.
Qed.

Lemma graded_substitution Γ Δ σ na sA a A t T :
  graded_typing Σ (Γ ,, vass na sA A ,,, Δ) σ t T ->
  graded_typing Σ Γ (mult_mul σ (runtime_grade na sA)) a A ->
  graded_typing Σ (Γ ,,, subst_context [a] 0 Δ) σ
    (subst [a] #|Δ| t) (subst [a] #|Δ| T).
Proof.
  intros [ht ut] [ha ua]. split.
  - eapply (substitution (wfΣ := wfΣ) (Γ' := [vass na sA A]) (Δ := Δ));
      [now apply subslet_ass_tip|exact ht].
  - rewrite grades_app, grades_subst_context. rewrite grades_app in ut.
    pose proof (usage_subst σ t (context_grades Δ) (context_grades Γ)
      (runtime_grade na sA) a ua ut) as h.
    unfold context_grades in h. now rewrite List.length_map in h.
Qed.

Corollary graded_substitution0 Γ σ na sA a A t T :
  graded_typing Σ (Γ ,, vass na sA A) σ t T ->
  graded_typing Σ Γ (mult_mul σ (runtime_grade na sA)) a A ->
  graded_typing Σ Γ σ (t {0 := a}) (T {0 := a}).
Proof. exact (graded_substitution Γ [] σ na sA a A t T). Qed.

Lemma graded_substitution_let Γ σ na sA a A t T :
  graded_typing Σ (Γ ,, vdef na sA a A) σ t T ->
  usage (context_grades Γ) (mult_mul σ (runtime_grade na sA)) a = true ->
  graded_typing Σ Γ σ (t {0 := a}) (T {0 := a}).
Proof.
  intros [ht ut] ua. split.
  - exact (substitution_let (wfΣ := wfΣ) ht).
  - exact (usage_subst σ t [] (context_grades Γ) (runtime_grade na sA) a ua ut).
Qed.
End Structural.
