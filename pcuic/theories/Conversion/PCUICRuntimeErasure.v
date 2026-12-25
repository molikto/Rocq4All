(* Distributed under the terms of the MIT license. *)
(** Runtime erasure for zero and unrestricted usage. We reuse the PCUIC
    representation and its capture-avoiding operations. The target is
    untyped. A closed inert marker occupies each dropped slot, so neither
    de Bruijn variables nor projection and guard indices need renumbering. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICUnivSubst
  PCUICUsage PCUICGlobalUsage.

Definition blank := tSort Sort.type0.
Definition anon := mkBindAnn nAnon Relevant.
Definition keep (ρ : mult) (t : term) :=
  match ρ with MMany => t | MZero => blank end.

Fixpoint mask (δ : list mult) (ts : list term) :=
  match δ, ts with
  | ρ :: δ, t :: ts => keep ρ t :: mask δ ts
  | _, _ => []
  end.

Definition slots (n : nat) := List.repeat (vass anon Sort.type0 blank) n.
Definition code_pred (args : list term) := mk_predicate args [] Sort.type0 [] [] blank.
Definition code_def (d : def sort term) (b : term) :=
  mkdef sort term anon blank (keep (rec_grade d) b) d.(rarg) Sort.type0.

Section Compile.
Variable Σ : global_env.

(** Branch caches retain only their scope length. The code for computed
    fields comes from the globally checked constructor telescope. *)
Fixpoint erase_runtime (t : term) : term :=
  match t with
  | tRel i => tRel i
  | tLambda _ _ s _ _ b =>
      if Sort.is_sprop s then blank else
      tLambda anon Sort.type0 Sort.type0 blank blank (erase_runtime b)
  | tLetIn na s b _ body _ =>
      tLetIn anon Sort.type0 (keep (runtime_grade na s) (erase_runtime b))
        blank (erase_runtime body) blank
  | tApp na sa sb _ _ f a =>
      if Sort.is_sprop sb then blank else
      tApp anon Sort.type0 Sort.type0 blank blank (erase_runtime f)
        (keep (runtime_grade na sa) (erase_runtime a))
  | tConst k _ => tConst k []
  | tConstruct i k _ args =>
      match runtime_constructor Σ i k with
      | Some δ => tConstruct i k [] (mask δ (map erase_runtime args))
      | None => blank
      end
  | tCase ci p c brs =>
      if Sort.is_sprop p.(psort) then blank else
      match runtime_case_parameters Σ ci.(ci_ind) with
      | Some δ =>
          tCase ci (code_pred (mask δ (map erase_runtime p.(pparams)))) (erase_runtime c)
            (map (fun br => mk_branch (slots #|br.(bcontext)|) (erase_runtime br.(bbody))) brs)
      | None => blank
      end
  | tProj p _ _ _ c => tProj p [] [] Sort.type0 (erase_runtime c)
  | tFix m i => tFix (map (fun d => code_def d (erase_runtime d.(dbody))) m) i
  | tCoFix m i => tCoFix (map (fun d => code_def d (erase_runtime d.(dbody))) m) i
  | _ => blank
  end.

Lemma mask_map δ ts f : f blank = blank ->
  map f (mask δ ts) = mask δ (map f ts).
Proof.
  intro hb. induction δ as [|[|] δ ih] in ts |- *; destruct ts; cbn; congruence.
Qed.

Lemma slots_length n : #|slots n| = n.
Proof. apply List.repeat_length. Qed.

Lemma erase_lift n : forall t k,
  erase_runtime (lift n k t) = lift n k (erase_runtime t).
Proof.
  fix IH 1. destruct t; intro k0; cbn [lift erase_runtime]; try reflexivity.
  - destruct (Sort.is_sprop sB); [reflexivity|]. cbn [lift]. now rewrite IH.
  - cbn [lift]. rewrite !IH. destruct (runtime_grade na sB); reflexivity.
  - destruct (Sort.is_sprop sB); [reflexivity|]. cbn [lift]. rewrite !IH.
    destruct (runtime_grade na sA); reflexivity.
  - destruct (runtime_constructor Σ ind n0); [|reflexivity]. cbn [lift].
    rewrite mask_map by reflexivity. f_equal. f_equal.
    induction args as [|x xs ih]; [reflexivity|]. cbn [map]. now rewrite IH, ih.
  - destruct p as [pars idx s u ctx ret]. cbn [map_predicate_k psort pparams].
    destruct (Sort.is_sprop s); [reflexivity|].
    destruct (runtime_case_parameters Σ (ci_ind indn)); [|reflexivity].
    cbn [lift map_predicate_k code_pred pparams]. rewrite IH.
    f_equal.
    + assert (eq : map erase_runtime (map (lift n k0) pars) =
                   map (lift n k0) (map erase_runtime pars)).
      { induction pars as [|a xs ih]; [reflexivity|]. cbn [map]. now rewrite IH, ih. }
      rewrite eq. unfold code_pred, map_predicate_k. cbn. now rewrite mask_map by reflexivity.
    + induction brs as [|[Δ b] brs ih]; [reflexivity|].
      cbn [map map_branch_k bcontext bbody id]. rewrite ih, IH. f_equal. unfold map_branch_k. cbn. now rewrite slots_length.
  - cbn [lift]. now rewrite IH.
  - cbn [lift]. rewrite List.length_map. f_equal.
    generalize (#|mfix| + k0)%nat as k'. induction mfix as [|d m ih]; intro k'; [reflexivity|].
    cbn [map map_def dbody]. rewrite IH, ih.
    unfold code_def, rec_grade. cbn. destruct (runtime_grade (dname d) (dsort d)); reflexivity.
  - cbn [lift]. rewrite List.length_map. f_equal.
    generalize (#|mfix| + k0)%nat as k'. induction mfix as [|d m ih]; intro k'; [reflexivity|].
    cbn [map map_def dbody]. rewrite IH, ih.
    unfold code_def, rec_grade. cbn. destruct (runtime_grade (dname d) (dsort d)); reflexivity.
Qed.

Definition erased_args δ ts := mask δ (map erase_runtime ts).

Lemma erased_args_length δ ts :
  #|δ| = #|ts| -> #|erased_args δ ts| = #|ts|.
Proof.
  unfold erased_args. induction δ in ts |- *; destruct ts; try discriminate; [reflexivity|].
  cbn. intro e. f_equal. apply IHδ. now injection e.
Qed.

Lemma erased_args_nth δ ts i :
  #|δ| = #|ts| -> available δ i = true ->
  nth_error (erased_args δ ts) i = option_map erase_runtime (nth_error ts i).
Proof.
  unfold erased_args, available. induction δ as [|ρ δ ih] in ts, i |- *;
    destruct ts; try discriminate; destruct i; try discriminate; cbn.
  - destruct ρ; [discriminate|reflexivity].
  - intros e. apply ih. now injection e.
Qed.

(** The target substitution can use any representation at zero slots.
    This covers both masked argument vectors and PCUIC's recursive
    substitution, which generates a reference for every sibling. *)
Lemma erase_parallel_with δ ts (vs : list term)
    (len : #|δ| = #|ts|) (size : #|vs| = #|ts|)
    (agree : forall i, available δ i = true ->
      nth_error vs i = option_map erase_runtime (nth_error ts i)) :
  forall t pre γ, runtime_usage Σ t (pre ++ δ ++ γ) = true ->
    erase_runtime (subst ts #|pre| t) = subst vs #|pre| (erase_runtime t).
Proof.
  fix IH 1. destruct t; intros pre γ;
    cbn [subst erase_runtime runtime_usage runtime_usage_in no_evars]; try discriminate; try reflexivity.
  - destruct (Nat.leb_spec0 #|pre| n); [|reflexivity].
    unfold available. rewrite List.nth_error_app2 by lia.
    destruct (Nat.lt_ge_cases (n - #|pre|) #|δ|) as [lt|ge].
    + rewrite List.nth_error_app1 by lia. intro a.
      rewrite (agree _ a), size.
      destruct (nth_error ts (n - #|pre|)); [apply erase_lift|reflexivity].
    + rewrite (proj2 (List.nth_error_None ts (n - #|pre|)) ltac:(lia) : nth_error ts (n - #|pre|) = None).
      rewrite (proj2 (List.nth_error_None vs (n - #|pre|)) ltac:(lia) :
        nth_error vs (n - #|pre|) = None).
      rewrite size. reflexivity.
  - destruct (Sort.is_sprop sB); [reflexivity|]. intro h.
    cbn [subst]. f_equal. exact (IH _ (runtime_grade na sA :: pre) γ h).
  - rewrite Bool.andb_true_iff. intros [arg body]. cbn [subst]. f_equal.
    + destruct (runtime_grade na sB); [reflexivity|]. exact (IH _ pre γ arg).
    + exact (IH _ (runtime_grade na sB :: pre) γ body).
  - destruct (Sort.is_sprop sB); [reflexivity|]. cbn [subst].
    rewrite Bool.andb_true_iff. intros [hf ha]. rewrite (IH _ pre γ hf).
    destruct (runtime_grade na sA); [reflexivity|]. now rewrite (IH _ pre γ ha).
  - destruct (runtime_constructor Σ ind n) as [grades|]; [|discriminate].
    cbn [subst]. rewrite mask_map by reflexivity. intro ok. f_equal.
    revert grades ok. induction args as [|x xs ih]; intros [|ρ grades];
      cbn [map mask check_spine]; try discriminate; try reflexivity.
    rewrite Bool.andb_true_iff. intros [arg tail]. rewrite (ih _ tail).
    destruct ρ; [reflexivity|]. now rewrite (IH _ pre γ arg).
  - destruct p as [pars idx s u ctx ret]. cbn [map_predicate_k psort pparams].
    destruct (Sort.is_sprop s); [reflexivity|].
    destruct (runtime_case_parameters Σ (ci_ind indn)) as [grades|]; [|discriminate].
    rewrite !Bool.andb_true_iff. intros [[params hc] branches].
    cbn [subst]. rewrite (IH _ pre γ hc). f_equal.
    + unfold code_pred, map_predicate_k. cbn. rewrite mask_map by reflexivity.
      f_equal. revert grades params. induction pars as [|x xs ih]; intros [|ρ grades];
        cbn [map mask check_spine]; try discriminate; try reflexivity.
      rewrite Bool.andb_true_iff. intros [arg tail]. rewrite (ih _ tail).
      destruct ρ; [reflexivity|]. now rewrite (IH _ pre γ arg).
    + induction brs as [|[Δ b] brs ih]; [reflexivity|].
      cbn [map forallb map_branch_k bcontext bbody id] in branches |- *.
      apply Bool.andb_true_iff in branches as [use tail]. rewrite (ih tail). f_equal.
      unfold map_branch_k. cbn. rewrite slots_length.
      pose proof (IH b (context_grades Δ ++ pre) γ) as hb.
      rewrite List.length_app, <- List.app_assoc in hb.
      unfold context_grades in hb. rewrite List.length_map in hb. now rewrite (hb use).
  - rewrite Bool.andb_true_iff. intros [_ use]. cbn [subst]. now rewrite (IH _ pre γ use).
  - rewrite !Bool.andb_true_iff. intros [_ bodies].
    cbn [subst]. rewrite List.length_map. f_equal.
    set (Δ := List.rev (rec_grades mfix)) in *.
    replace #|mfix| with #|Δ| by (unfold Δ, rec_grades; now rewrite List.length_rev, List.length_map).
    clearbody Δ. induction mfix as [|d m ih]; [reflexivity|].
    cbn [map forallb map_def dbody] in bodies |- *.
    apply Bool.andb_true_iff in bodies as [use rest]. rewrite (ih rest). f_equal.
    unfold code_def, rec_grade in *. cbn.
    destruct (runtime_grade (dname d) (dsort d)); [reflexivity|].
    pose proof (IH d.(dbody) (Δ ++ pre) γ) as hb.
    rewrite List.length_app, <- List.app_assoc in hb. now rewrite (hb use).
  - rewrite Bool.andb_true_iff. intros [_ bodies].
    cbn [subst]. rewrite List.length_map. f_equal.
    set (Δ := List.rev (rec_grades mfix)) in *.
    replace #|mfix| with #|Δ| by (unfold Δ, rec_grades; now rewrite List.length_rev, List.length_map).
    clearbody Δ. induction mfix as [|d m ih]; [reflexivity|].
    cbn [map forallb map_def dbody] in bodies |- *.
    apply Bool.andb_true_iff in bodies as [use rest]. rewrite (ih rest). f_equal.
    unfold code_def, rec_grade in *. cbn.
    destruct (runtime_grade (dname d) (dsort d)); [reflexivity|].
    pose proof (IH d.(dbody) (Δ ++ pre) γ) as hb.
    rewrite List.length_app, <- List.app_assoc in hb. now rewrite (hb use).
Qed.

Lemma erase_parallel δ ts (len : #|δ| = #|ts|) :
  forall t pre γ, runtime_usage Σ t (pre ++ δ ++ γ) = true ->
    erase_runtime (subst ts #|pre| t) =
    subst (erased_args δ ts) #|pre| (erase_runtime t).
Proof.
  apply erase_parallel_with; [exact len|now apply erased_args_length|].
  intros i. now apply erased_args_nth.
Qed.

Corollary erase_one ρ b a γ :
  runtime_usage Σ b (ρ :: γ) = true ->
  erase_runtime (b{0 := a}) = (erase_runtime b){0 := keep ρ (erase_runtime a)}.
Proof. exact (erase_parallel [ρ] [a] eq_refl b [] γ). Qed.

Corollary zero_irrelevance b a a' γ :
  runtime_usage Σ b (MZero :: γ) = true ->
  erase_runtime (b{0 := a}) = erase_runtime (b{0 := a'}).
Proof. intro use. now rewrite (erase_one _ _ a _ use), (erase_one _ _ a' _ use). Qed.

Lemma erase_instance u : forall t, erase_runtime t@[u] = erase_runtime t.
Proof.
  fix IH 1. destruct t; cbn [erase_runtime subst_instance subst_instance_constr]; try reflexivity.
  - rewrite IH. destruct sB; reflexivity.
  - now rewrite grade_instance, !IH.
  - rewrite grade_instance, !IH. destruct sB; reflexivity.
  - destruct (runtime_constructor Σ ind n); [|reflexivity]. f_equal. f_equal.
    induction args as [|x xs ih]; [reflexivity|]. cbn [map]. now rewrite IH, ih.
  - destruct p as [pars idx s inst ctx ret]. cbn [map_predicate psort pparams].
    assert (e : Sort.is_sprop (subst_instance_sort u s) = Sort.is_sprop s)
      by (destruct s; reflexivity).
    rewrite e. destruct (Sort.is_sprop s); [reflexivity|].
    destruct (runtime_case_parameters Σ (ci_ind indn)); [|reflexivity].
    rewrite IH. f_equal.
    + f_equal. f_equal. induction pars as [|x xs ih]; [reflexivity|].
      cbn [map]. now rewrite IH, ih.
    + induction brs as [|[Δ b] brs ih]; [reflexivity|].
      cbn [map map_branch bcontext bbody id]. now rewrite IH, ih.
  - now rewrite IH.
  - f_equal. induction mfix as [|d m ih]; [reflexivity|].
    cbn [map map_def_su dbody]. rewrite ih, IH. unfold code_def. now rewrite rec_grade_instance.
  - f_equal. induction mfix as [|d m ih]; [reflexivity|].
    cbn [map map_def_su dbody]. rewrite ih, IH. unfold code_def. now rewrite rec_grade_instance.
Qed.
End Compile.
