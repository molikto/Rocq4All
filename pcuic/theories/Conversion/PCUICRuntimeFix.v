(* Distributed under the terms of the MIT license. *)
(** Erasure of mutual blocks, their recursive substitutions, and the
    arguments inspected by the fixpoint machine. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICFixTyping
  PCUICUsage PCUICUsageFix PCUICGradedReduction PCUICRuntimeErasure.

Section Blocks.
Variable Σ : global_env.

Definition erase_block (m : mfixpoint) :=
  map (fun d => code_def d (erase_runtime Σ d.(dbody))) m.

Lemma erase_recursive_subst (m : mfixpoint) γ f g b :
  (forall i, erase_runtime Σ (f i) = g i) ->
  runtime_usage Σ b (List.rev (rec_grades m) ++ γ) = true ->
  erase_runtime Σ (subst0 (recursive_subst f #|m|) b) =
    subst0 (recursive_subst g #|erase_block m|) (erase_runtime Σ b).
Proof.
  intros eq use.
  assert (len : #|List.rev (rec_grades m)| = #|recursive_subst f #|m| |).
  { unfold rec_grades. now rewrite List.length_rev, List.length_map, recursive_subst_length. }
  assert (map_eq : recursive_subst g #|erase_block m| =
      map (erase_runtime Σ) (recursive_subst f #|m|)).
  { unfold erase_block. rewrite List.length_map. generalize #|m|. intro n.
    induction n; [reflexivity|]. cbn. now rewrite eq, IHn. }
  rewrite map_eq.
  eapply (erase_parallel_with Σ _ _ _ len (List.length_map _ _) _ b [] γ); exact use.
  Unshelve. intros i _. now rewrite List.nth_error_map.
Qed.

Lemma selected_body γ m i d :
  nth_error m i = Some d -> available (rec_grades m) i = true ->
  recursive_bodies Σ γ m = true ->
  rec_grade d = MMany /\ runtime_usage Σ d.(dbody) (List.rev (rec_grades m) ++ γ) = true.
Proof.
  intros hd sel bodies. unfold available, rec_grades in sel.
  rewrite List.nth_error_map, hd in sel. cbn [option_map] in sel.
  unfold recursive_bodies in bodies. rewrite List.forallb_forall in bodies.
  specialize (bodies d (List.nth_error_In _ _ hd)).
  destruct (rec_grade d); [discriminate|]. exact (conj eq_refl bodies).
Qed.

Lemma erase_unfold_fix γ m i k fn :
  unfold_fix m i = Some (k,fn) -> runtime_usage Σ (tFix m i) γ = true ->
  unfold_fix (erase_block m) i = Some (k, erase_runtime Σ fn).
Proof.
  unfold unfold_fix. unfold erase_block at 1. rewrite List.nth_error_map.
  destruct (nth_error m i) as [d|] eqn:hd; [|discriminate].
  intros e use. inversion e; subst. cbn [runtime_usage runtime_usage_in] in use.
  rewrite !Bool.andb_true_iff in use. destruct use as [[_ sel] all].
  destruct (selected_body γ m i d hd sel all) as [grade body].
  cbn [option_map code_def rarg dbody]. rewrite grade, !recursive_subst_fix.
  now rewrite (erase_recursive_subst m γ (tFix m) (tFix (erase_block m)) _ (fun _ => eq_refl) body).
Qed.

Lemma erase_unfold_cofix γ m i k fn :
  unfold_cofix m i = Some (k,fn) -> runtime_usage Σ (tCoFix m i) γ = true ->
  unfold_cofix (erase_block m) i = Some (k, erase_runtime Σ fn).
Proof.
  unfold unfold_cofix. unfold erase_block at 1. rewrite List.nth_error_map.
  destruct (nth_error m i) as [d|] eqn:hd; [|discriminate].
  intros e use. inversion e; subst. apply Bool.andb_true_iff in use as [sel all].
  destruct (selected_body γ m i d hd sel all) as [grade body].
  cbn [option_map code_def rarg dbody]. rewrite grade, !recursive_subst_cofix.
  now rewrite (erase_recursive_subst m γ (tCoFix m) (tCoFix (erase_block m)) _ (fun _ => eq_refl) body).
Qed.

Definition erase_node (a : app_annot) :=
  mk_app_annot anon Sort.type0 Sort.type0 blank blank
    (keep (runtime_grade a.(aa_name) a.(aa_sdom)) (erase_runtime Σ a.(aa_arg))).

Definition visible (args : list app_annot) :=
  forallb (fun a => negb (Sort.is_sprop a.(aa_scod))) args.

Lemma visible_erase args f :
  visible args = true ->
  erase_runtime Σ (mkApps f args) = mkApps (erase_runtime Σ f) (map erase_node args).
Proof.
  induction args as [|a args ih] in f |- *; [reflexivity|].
  intro ok. apply Bool.andb_true_iff in ok as [ns rest]. apply Bool.negb_true_iff in ns.
  cbn [mkApps map]. rewrite (ih _ rest). cbn [mkApp erase_runtime]. now rewrite ns.
Qed.

Lemma visible_usage γ args f :
  visible args = true -> runtime_usage Σ (mkApps f args) γ = true ->
  runtime_usage Σ f γ = true /\
  (forall a, In a args -> retained_argument a = true -> runtime_usage Σ a.(aa_arg) γ = true).
Proof.
  induction args as [|a args ih] in f |- *; [intros _ use; split; [exact use|contradiction]|].
  intros ok use. apply Bool.andb_true_iff in ok as [ns rest]. apply Bool.negb_true_iff in ns.
  destruct (ih _ rest use) as [call tail].
  cbn [mkApp runtime_usage runtime_usage_in] in call. rewrite ns in call.
  apply Bool.andb_true_iff in call as [head arg]. split; [exact head|].
  intros x [<-|hx]; [|exact (tail x hx)]. unfold retained_argument.
  destruct (runtime_grade (aa_name a) (aa_sdom a)); [discriminate|now intros].
Qed.

Lemma hidden_head args f g :
  visible args = false -> erase_runtime Σ (mkApps f args) = erase_runtime Σ (mkApps g args).
Proof.
  induction args as [|a args ih] in f, g |- *; [discriminate|].
  cbn [mkApps visible forallb] in *. destruct (Sort.is_sprop (aa_scod a)) eqn:e.
  - intros _. clear ih. induction args as [|x args ih] using rev_ind.
    + cbn [mkApps mkApp erase_runtime]. now rewrite e.
    + rewrite !mkApps_app. cbn [mkApps mkApp erase_runtime]. now rewrite ih.
  - apply ih.
Qed.

Lemma erase_guard γ args f k a :
  visible args = true -> runtime_usage Σ (mkApps f args) γ = true ->
  nth_error args k = Some a -> retained_argument a = true ->
  is_constructor k (map aa_arg args) = true ->
  is_constructor k (map aa_arg (map erase_node args)) = true.
Proof.
  intros vis use nth ret.
  pose proof ((proj2 (visible_usage γ args f vis use)) a (List.nth_error_In _ _ nth) ret) as arg.
  unfold is_constructor. rewrite !List.nth_error_map, nth. cbn [option_map erase_node aa_arg].
  unfold retained_argument in ret.
  destruct (runtime_grade (aa_name a) (aa_sdom a)); [discriminate|].
  destruct a as [na sa sb A B x]. cbn [aa_arg] in arg |- *. destruct x; try discriminate.
  cbn [runtime_usage runtime_usage_in] in arg. cbn [keep erase_runtime].
  match type of arg with context [runtime_constructor Σ ?i ?j] =>
    destruct (runtime_constructor Σ i j); [reflexivity|discriminate] end.
Qed.
End Blocks.
