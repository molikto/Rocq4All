(* Distributed under the terms of the MIT license. *)
(** Compile runtime constants and the code for computed constructor fields.
    The target environment contains neither source types nor a lookup back
    into the source environment. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICContextSubst
  PCUICUnivSubst PCUICUsage PCUICGlobalUsage PCUICGlobalTyping PCUICRuntimeErasure.

Inductive runtime_decl :=
| code_constant (body : option term)
| code_block (telescopes : list (list context)).

Definition runtime_env := list (kername * runtime_decl).

Fixpoint find_code (E : runtime_env) (kn : kername) :=
  match E with
  | [] => None
  | (k,d) :: rest => if kn == k then Some d else find_code rest kn
  end.

Definition constant_code E kn :=
  match find_code E kn with Some (code_constant b) => b | _ => None end.

Definition field_code E i k :=
  match find_code E i.(inductive_mind) with
  | Some (code_block inds) =>
      match nth_error inds i.(inductive_ind) with
      | Some ctors => nth_error ctors k
      | None => None
      end
  | _ => None
  end.

Lemma grade_count σ Δ :
  #|argument_grades σ Δ| = context_assumptions Δ.
Proof. induction Δ as [|[na [b|] A s] Δ ih]; cbn; congruence. Qed.

Lemma mask_app δ δ' l l' :
  #|δ| = #|l| -> mask (δ ++ δ') (l ++ l') = mask δ l ++ mask δ' l'.
Proof.
  induction δ as [|ρ δ ih] in l |- *; destruct l; try discriminate; [reflexivity|].
  cbn. intro e. f_equal. apply ih. now injection e.
Qed.

Section Compilation.
Variable Σ : global_env.

Definition erase_decl (d : context_decl) :=
  match d.(decl_body) with
  | None => vass anon Sort.type0 blank
  | Some b => vdef anon Sort.type0 (keep (declaration_grade d) (erase_runtime Σ b)) blank
  end.

Definition erase_telescope (Δ : context) := map erase_decl Δ.

Definition compile_decl d :=
  match d with
  | ConstantDecl cd =>
      code_constant (if runtime_definition cd
                     then option_map (erase_runtime Σ) cd.(cst_body) else None)
  | InductiveDecl md =>
      code_block (map (fun id => map
        (fun cd => erase_telescope (md.(ind_params) ,,, cd.(cstr_args)))
        id.(ind_ctors)) md.(ind_bodies))
  end.

Definition compile_globals : runtime_env :=
  map (fun entry => (fst entry, compile_decl (snd entry))) Σ.(declarations).

Lemma find_compiled kn :
  find_code compile_globals kn = option_map compile_decl (lookup_env Σ kn).
Proof.
  unfold compile_globals, lookup_env.
  induction (declarations Σ) as [|[k d] rest ih]; [reflexivity|].
  cbn [lookup_global map find_code fst snd]. destruct (kn == k); auto.
Qed.

Lemma erase_telescope_instance Δ u : erase_telescope Δ@[u] = erase_telescope Δ.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih]; [reflexivity| |];
    unfold erase_telescope, subst_instance, subst_instance_context, map_context_su in *;
    cbn [map]; rewrite ih; [|reflexivity].
  unfold erase_decl, declaration_grade. cbn. now rewrite grade_instance, erase_instance.
Qed.

Lemma erase_telescope_arity Δ :
  context_assumptions (erase_telescope Δ) = context_assumptions Δ.
Proof. unfold erase_telescope. induction Δ as [|[na [b|] A s] Δ ih]; cbn; now rewrite ?ih. Qed.

Lemma erased_args_app δ δ' l l' :
  #|δ| = #|l| ->
  erased_args Σ (δ ++ δ') (l ++ l') = erased_args Σ δ l ++ erased_args Σ δ' l'.
Proof.
  intro len. unfold erased_args. rewrite List.map_app. apply mask_app. now rewrite List.length_map.
Qed.

(** Explicit arguments are masked in application order. The expanded
    substitution is masked in de Bruijn order, including all computed
    fields. This is where the global let check is used. *)
Lemma erase_context_subst Δ args sub :
  context_subst Δ args sub -> check_lets Σ Δ = true ->
  context_subst (erase_telescope Δ)
    (erased_args Σ (argument_grades MMany (List.rev Δ)) args)
    (erased_args Σ (context_grades Δ) sub).
Proof.
  intro h. induction h as [|Δ args sub na s A a hs ih|Δ args sub na s b A hs ih];
    intro lets; [constructor| |].
  - apply Bool.andb_true_iff in lets as [ok _]. cbn [List.rev]. rewrite grades_append.
    rewrite erased_args_app by
      (rewrite grade_count, context_assumptions_rev; exact (context_subst_assumptions_length hs)).
    exact (context_subst_ass _ _ _ anon Sort.type0 blank
      (keep (runtime_grade na s) (erase_runtime Σ a)) (ih ok)).
  - apply Bool.andb_true_iff in lets as [ok body].
    apply Bool.andb_true_iff in body as [_ use].
    cbn [List.rev]. rewrite grades_append. cbn [argument_grades vdef decl_body].
    rewrite List.app_nil_r.
    assert (eq : keep (runtime_grade na s) (erase_runtime Σ (subst sub 0 b)) =
      subst (erased_args Σ (context_grades Δ) sub) 0
        (keep (runtime_grade na s) (erase_runtime Σ b))).
    { change (usage Σ (context_grades Δ) (runtime_grade na s) b = true) in use.
      destruct (runtime_grade na s); [reflexivity|].
      assert (len : #|context_grades Δ| = #|sub|).
      { unfold context_grades. rewrite List.length_map. exact (context_subst_length hs). }
      apply (erase_parallel Σ (context_grades Δ) sub len b [] []).
      cbn. now rewrite List.app_nil_r. }
    change (context_subst (vdef anon Sort.type0 (keep (runtime_grade na s)
      (erase_runtime Σ b)) blank :: erase_telescope Δ) (erased_args Σ (argument_grades MMany (List.rev Δ)) args)
      (keep (runtime_grade na s) (erase_runtime Σ (subst sub 0 b)) ::
        erased_args Σ (context_grades Δ) sub)).
    rewrite eq. constructor. exact (ih ok).
Qed.
End Compilation.

Lemma compile_context_subst Σ Δ args sub :
  context_subst Δ args sub -> check_lets Σ Δ = true ->
  mk_ctx_subst (erase_telescope Σ Δ)
    (erased_args Σ (argument_grades MMany (List.rev Δ)) args) =
  erased_args Σ (context_grades Δ) sub.
Proof.
  intros hs ok. pose proof (erase_context_subst Σ _ _ _ hs ok) as compiled.
  eapply context_subst_fun; [apply mk_ctx_subst_spec|exact compiled].
  exact (context_subst_assumptions_length compiled).
Qed.

Section Lookup.
Context {positivity_criterion : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma compiled_constant {kn cd b} :
  declared_constant Σ kn cd -> cd.(cst_body) = Some b -> runtime_constant Σ kn = true ->
  constant_code (compile_globals Σ) kn = Some (erase_runtime Σ b).
Proof.
  intros hd eb use. rewrite (declared_runtime_constant wfΣ hd) in use.
  pose proof (declared_constant_to_gen (wfΣ := wfΣ) hd) as hl.
  unfold declared_constant_gen in hl. unfold constant_code.
  rewrite find_compiled, hl. cbn [option_map compile_decl]. now rewrite use, eb.
Qed.

Lemma compiled_constructor {ind k md id cd} :
  declared_constructor Σ (ind, k) md id cd ->
  field_code (compile_globals Σ) ind k =
    Some (erase_telescope Σ (md.(ind_params) ,,, cd.(cstr_args))).
Proof.
  intro hd. destruct (declared_constructor_to_gen (wfΣ := wfΣ) hd) as [[hm hi] hc].
  unfold declared_minductive_gen in hm. cbn in hm, hi, hc.
  unfold field_code. rewrite find_compiled, hm. cbn [option_map compile_decl].
  rewrite List.nth_error_map, hi. cbn [option_map]. now rewrite List.nth_error_map, hc.
Qed.
End Lookup.
