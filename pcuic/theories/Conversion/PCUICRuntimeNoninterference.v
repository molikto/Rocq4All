(* Distributed under the terms of the MIT license. *)
(** Source-level noninterference for a dependent telescope. Agreement
    is required only on retained inputs. The result types and universe
    instances of the two executions may differ. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICSubslet PCUICDeepNormal PCUICNormalInjectivity PCUICUsage PCUICUsageTyping
  PCUICGlobalUsage PCUICGlobalTyping PCUICEvars PCUICGradedEval PCUICRuntimeErasure
  PCUICRuntimeGlobals PCUICRuntimeObservation PCUICRuntimeValues PCUICRecursiveSafety
  PCUICRuntimeSimulation PCUICRuntimeSoundness PCUICRecursiveSoundness.

Definition same_inputs Σ (Δ : context) (xs ys : list term) :=
  forall i, available (context_grades Δ) i = true ->
    option_map (erase_runtime Σ) (nth_error xs i) =
    option_map (erase_runtime Σ) (nth_error ys i).

Lemma erase_same_inputs Σ Δ xs ys b :
  #|Δ| = #|xs| -> #|Δ| = #|ys| -> same_inputs Σ Δ xs ys ->
  runtime_usage Σ b (context_grades Δ) = true ->
  erase_runtime Σ (subst0 xs b) = erase_runtime Σ (subst0 ys b).
Proof.
  intros lx ly agree use.
  assert (ex : #|context_grades Δ| = #|xs|) by
    (unfold context_grades; now rewrite List.length_map).
  assert (ey : #|context_grades Δ| = #|ys|) by congruence.
  assert (ub : runtime_usage Σ b ([] ++ context_grades Δ ++ []) = true).
  { cbn [List.app]. now rewrite List.app_nil_r. }
  pose proof (erase_parallel Σ _ _ ex b [] [] ub) as masked. cbn [List.length] in masked. rewrite masked.
  symmetry. refine (erase_parallel_with Σ _ _ _ ey _ _ b [] [] ub).
  - rewrite erased_args_length by exact ex. congruence.
  - intros i hi. rewrite (erased_args_nth Σ _ _ _ ex hi). exact (agree _ hi).
Qed.

Section Noninterference.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : Cert.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (globals : check_globals Σ = true).

Lemma reached_value_stable {t T v} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  whred Σ [] t v -> runtime_value v ->
  ∑ n, forall more, execute Σ (n + more) t = erase_runtime Σ v.
Proof.
  intros obs typed red val.
  pose proof (simulate_open_trace wfΣ hNorm hInj globals red eq_refl obs typed) as follow.
  pose proof (observed_preservation wfΣ hNorm hInj globals obs typed red).1 as tv.
  pose proof (erased_result wfΣ hNorm hInj obs tv val) as hv.
  exists (trace_length red). intro more. specialize (follow more).
  change (execute Σ (trace_length red + more) t = execute Σ more v) in follow. rewrite follow.
  destruct more; [reflexivity|].
  unfold execute. rewrite run_code_S. now rewrite (runtime_value_stops _ _ hv).
Qed.

Theorem result_noninterference {t T u U v w} :
  observable (Σ := Σ) [] T -> graded_typing Σ [] MMany t T ->
  observable (Σ := Σ) [] U -> graded_typing Σ [] MMany u U ->
  erase_runtime Σ t = erase_runtime Σ u ->
  whred Σ [] t v -> runtime_value v -> whred Σ [] u w -> runtime_value w ->
  erase_runtime Σ v = erase_runtime Σ w.
Proof.
  intros ot tt' ou tu eq tv hv uw hw.
  destruct (reached_value_stable ot tt' tv hv) as [n sn].
  destruct (reached_value_stable ou tu uw hw) as [m sm].
  rewrite <- (sn m), <- (sm n), Nat.add_comm. unfold execute. now rewrite eq.
Qed.

Definition runtime_inputs Δ xs :=
  (subslet Σ [] xs Δ × (spine_usage Σ [] MMany (context_grades Δ) xs = true))%type.

(** If two instantiations of an open program differ only at erased
    positions, they cannot select different constructors. All retained
    fields must agree after erasure as well. *)
Theorem constructor_noninterference {Δ b B xs ys ind k v fields ind' k' v' fields'} :
  graded_typing Σ Δ MMany b B ->
  runtime_inputs Δ xs -> runtime_inputs Δ ys -> same_inputs Σ Δ xs ys ->
  observable (Σ := Σ) [] (subst0 xs B) -> observable (Σ := Σ) [] (subst0 ys B) ->
  whred Σ [] (subst0 xs b) (tConstruct ind k v fields) ->
  whred Σ [] (subst0 ys b) (tConstruct ind' k' v' fields') ->
  ∑ δ, (ind = ind') × (k = k') × (runtime_constructor Σ ind k = Some δ) ×
    (erased_args Σ δ fields = erased_args Σ δ fields').
Proof.
  intros body [sx ux] [sy uy] agree ox oy rx ry.
  assert (hw : wf_local Σ []) by constructor.
  pose proof (graded_parallel wfΣ [] Δ MMany xs b B hw sx ux body) as tx.
  pose proof (graded_parallel wfΣ [] Δ MMany ys b B hw sy uy body) as ty.
  assert (eq : erase_runtime Σ (subst0 xs b) = erase_runtime Σ (subst0 ys b)).
  { apply (erase_same_inputs Σ Δ); [| |exact agree|exact body.2].
    - exact (eq_sym (subslet_length sx)).
    - exact (eq_sym (subslet_length sy)). }
  pose proof (result_noninterference ox tx oy ty eq rx (value_constructor _ _ _ _)
    ry (value_constructor _ _ _ _)) as same.
  pose proof (observed_preservation wfΣ hNorm hInj globals ox tx rx).1.2 as use.
  cbn [usage at_grade runtime_usage runtime_usage_in] in use. cbn [erase_runtime] in same.
  destruct (runtime_constructor Σ ind k) as [δ|] eqn:hd; [|discriminate].
  destruct (runtime_constructor Σ ind' k') as [δ'|] eqn:hd'; [|discriminate].
  injection same as ei ek fields_eq. subst ind' k'. rewrite hd in hd'. injection hd' as <-.
  exists δ. repeat split; assumption.
Qed.
End Noninterference.
