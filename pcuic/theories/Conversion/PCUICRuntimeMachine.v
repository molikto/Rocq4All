(* Distributed under the terms of the MIT license. *)
(** Weak-head machine for erased terms. A fixpoint consumes a constructor
    in its decreasing slot. Earlier arguments stay suspended. A cofixpoint
    unfolds only when forced by projection. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICUsage PCUICRuntimeErasure PCUICRuntimeGlobals PCUICRuntimeCases.

Definition replace_arg (a : app_annot) x :=
  mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) x.

Definition guarded_call f (a : app_annot) (next : unit -> option term) :=
  match decompose_app f with
  | (tFix m i, pre) =>
      match unfold_fix m i with
      | Some (n,fn) =>
          if Nat.eqb #|pre| n then
            if isConstruct_app a.(aa_arg) then Some (mkApp a (mkApps fn pre))
            else option_map (fun x => mkApp (replace_arg a x) f) (next tt)
          else None
      | None => None
      end
  | _ => None
  end.

Definition force_cofix p u pars s c :=
  match decompose_app c with
  | (tCoFix m i, args) =>
      option_map (fun pair => tProj p u pars s (mkApps (snd pair) args)) (unfold_cofix m i)
  | _ => None
  end.

(** A local definition is stored in its original scope. A static slot
    contains no code, even if the declaration has a body. *)
Definition runtime_locals := list (option term).
Definition compile_locals (Σ : global_env) (Γ : context) : runtime_locals :=
  map (fun d => match declaration_grade d with
       | MMany => option_map (erase_runtime Σ) d.(decl_body)
       | MZero => None
       end) Γ.

Definition local_code (L : runtime_locals) i :=
  match nth_error L i with
  | Some (Some b) => Some (lift0 (S i) b)
  | _ => None
  end.

Lemma compiled_local Σ Γ i b :
  available (context_grades Γ) i = true ->
  option_map decl_body (nth_error Γ i) = Some (Some b) ->
  local_code (compile_locals Σ Γ) i = Some (erase_runtime Σ (lift0 (S i) b)).
Proof.
  unfold available, context_grades, local_code, compile_locals.
  rewrite !List.nth_error_map. destruct (nth_error Γ i) as [d|]; [|discriminate].
  cbn [option_map]. destruct (declaration_grade d); [discriminate|].
  intros _ h. injection h as h. rewrite h. unfold lift0. now rewrite erase_lift.
Qed.

Fixpoint local_step (E : runtime_env) (L : runtime_locals) (t : term) : option term :=
  match t with
  | tRel i => local_code L i
  | tLetIn _ _ b _ body _ => Some (body{0 := b})
  | tConst kn _ => constant_code E kn
  | tApp na sa sb A B f a =>
      match local_step E L f with
      | Some g => Some (tApp na sa sb A B g a)
      | None =>
          match f with
          | tLambda _ _ _ _ _ b => Some (b{0 := a})
          | _ => guarded_call f (mk_app_annot na sa sb A B a) (fun _ => local_step E L a)
          end
      end
  | tCase ci p c brs =>
      match local_step E L c with
      | Some c' => Some (tCase ci p c' brs)
      | None =>
          match c with
          | tConstruct _ k _ args => code_iota E ci k p.(pparams) args brs
          | _ => None
          end
      end
  | tProj p u pars s c =>
      match local_step E L c with
      | Some c' => Some (tProj p u pars s c')
      | None =>
          match c with
          | tConstruct _ 0 _ args => nth_error args (p.(proj_npars) + p.(proj_arg))
          | _ => force_cofix p u pars s c
          end
      end
  | _ => None
  end.

Fixpoint run_local (E : runtime_env) (L : runtime_locals) (fuel : nat) (t : term) : term :=
  match fuel with
  | 0 => t
  | S n => match local_step E L t with Some u => run_local E L n u | None => t end
  end.

Definition code_step (E : runtime_env) := local_step E [].
Definition run_code (E : runtime_env) := run_local E [].

Lemma run_code_S E n t : run_code E (S n) t =
  match code_step E t with Some u => run_code E n u | None => t end.
Proof. reflexivity. Qed.

Section Machine.
Variable L : runtime_locals.
Variable E : runtime_env.

Lemma step_apps args f g :
  local_step E L f = Some g -> local_step E L (mkApps f args) = Some (mkApps g args).
Proof.
  induction args as [|a args ih] in f, g |- *; [trivial|].
  intro step. apply ih. cbn [mkApp local_step]. now rewrite step.
Qed.

Lemma guarded_frame f a :
  isLambda f = false -> local_step E L f = None ->
  local_step E L (mkApp a f) = guarded_call f a (fun _ => local_step E L a.(aa_arg)).
Proof.
  destruct a. intros shape done. cbn [mkApp local_step]. rewrite done.
  destruct f; try discriminate; reflexivity.
Qed.

Lemma fix_shape m i args : isLambda (mkApps (tFix m i) args) = false.
Proof.
  induction args using rev_ind; [reflexivity|]. rewrite mkApps_app. reflexivity.
Qed.

Lemma short_fix_done m i args n fn :
  unfold_fix m i = Some (n,fn) -> #|args| <= n ->
  local_step E L (mkApps (tFix m i) args) = None.
Proof.
  intro eq. induction args as [|a args ih] using rev_ind; [reflexivity|].
  rewrite List.length_app, mkApps_app. cbn [List.length mkApps]. intro len.
  rewrite guarded_frame; [|apply fix_shape|apply ih; lia].
  unfold guarded_call. rewrite decompose_app_mkApps by reflexivity. rewrite eq.
  destruct (Nat.eqb_spec #|args| n); [lia|reflexivity].
Qed.

Lemma machine_unfold m i args n fn :
  unfold_fix m i = Some (n,fn) -> is_constructor n (map aa_arg args) = true ->
  local_step E L (mkApps (tFix m i) args) = Some (mkApps fn args).
Proof.
  intros eq ctor. unfold is_constructor in ctor. rewrite List.nth_error_map in ctor.
  destruct (nth_error args n) as [a|] eqn:nth; [|discriminate].
  destruct (List.nth_error_split _ _ nth) as [pre [suf [-> len]]].
  rewrite !mkApps_app. cbn [mkApps]. apply step_apps.
  rewrite guarded_frame; [|apply fix_shape|eapply short_fix_done; [exact eq|lia]].
  unfold guarded_call. rewrite decompose_app_mkApps by reflexivity.
  cbn [option_map] in ctor. rewrite eq, len, Nat.eqb_refl.
  destruct a. cbn in ctor |- *. now rewrite ctor.
Qed.

Lemma machine_guard m i pre a suf n fn x :
  unfold_fix m i = Some (n,fn) -> #|pre| = n ->
  local_step E L a.(aa_arg) = Some x ->
  local_step E L (mkApps (tFix m i) (pre ++ a :: suf)) =
    Some (mkApps (tFix m i) (pre ++ replace_arg a x :: suf)).
Proof.
  intros eq len step. rewrite !mkApps_app. cbn [mkApps]. apply step_apps.
  rewrite guarded_frame; [|apply fix_shape|eapply short_fix_done; [exact eq|lia]].
  unfold guarded_call. rewrite decompose_app_mkApps by reflexivity.
  destruct a as [na sa sb A B y]. rewrite eq, len, Nat.eqb_refl. cbn in step |- *. rewrite step.
  destruct y; try discriminate; reflexivity.
Qed.

Lemma cofix_done m i args : local_step E L (mkApps (tCoFix m i) args) = None.
Proof.
  induction args as [|a args ih] using rev_ind; [reflexivity|].
  rewrite mkApps_app. cbn [mkApps].
  assert (shape : isLambda (mkApps (tCoFix m i) args) = false).
  { clear ih. induction args using rev_ind; [reflexivity|]. rewrite mkApps_app. reflexivity. }
  rewrite guarded_frame by assumption. unfold guarded_call.
  now rewrite decompose_app_mkApps by reflexivity.
Qed.

Lemma machine_cofix p u pars s m i args n fn :
  unfold_cofix m i = Some (n,fn) ->
  local_step E L (tProj p u pars s (mkApps (tCoFix m i) args)) =
    Some (tProj p u pars s (mkApps fn args)).
Proof.
  intro eq. cbn [local_step]. rewrite cofix_done.
  assert (h : isConstruct_app (mkApps (tCoFix m i) args) = false).
  { induction args using rev_ind; [reflexivity|]. rewrite mkApps_app. reflexivity. }
  pose proof (decompose_app_mkApps (tCoFix m i) args eq_refl) as decomp.
  assert (force : force_cofix p u pars s (mkApps (tCoFix m i) args) =
    Some (tProj p u pars s (mkApps fn args))).
  { unfold force_cofix. rewrite decomp, eq. reflexivity. }
  destruct (mkApps (tCoFix m i) args); try discriminate; exact force.
Qed.
End Machine.
