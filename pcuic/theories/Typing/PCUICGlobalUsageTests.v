(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICUsage PCUICGlobalUsage PCUICReflect.

Module GlobalUsageTests.
Local Definition zero := mkBindAnnMult nAnon Relevant MZero.
Local Definition many := mkBindAnn nAnon Relevant.
Local Definition s := Sort.type1.
Local Definition A := tSort Sort.type0.
Local Definition f : kername := (MPfile ["Usage"], "f").
Local Definition g : kername := (MPfile ["Usage"], "g").
Local Definition ident na := tLambda na s s A A (tRel 0).
Local Definition decl ρ na body : constant_body :=
  {| cst_type := tProd na s s A A; cst_body := body;
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant;
     cst_quot := None; cst_height := 0; cst_abbrev := false;
     cst_opaque := false; cst_mult := ρ |}.
Local Definition add Σ kn d := add_global_decl Σ (kn, ConstantDecl d).
Local Definition env ρ na := add empty_global_env f (decl ρ na (Some (ident na))).
Local Definition use_f Σ := add Σ g (decl MMany many (Some (tConst f []))).

Example constant_equality_sees_grade :
  eqb_constant_body (decl MZero many None) (decl MMany many None) = false.
Proof. vm_compute. reflexivity. Qed.

Example runtime_chain : check_globals (use_f (env MMany many)) = true.
Proof. vm_compute. reflexivity. Qed.

Example static_body : check_globals (env MZero zero) = true.
Proof. reflexivity. Qed.

Example bad_export : check_globals (env MMany zero) = false.
Proof. reflexivity. Qed.

Example static_leak : check_globals (use_f (env MZero many)) = false.
Proof. vm_compute. reflexivity. Qed.

Example missing_definition : check_globals (use_f empty_global_env) = false.
Proof. reflexivity. Qed.

Example axiom_has_no_runtime_code :
  runtime_usage (add empty_global_env f (decl MMany many None)) (tConst f []) [] = false.
Proof. vm_compute. reflexivity. Qed.

(** A shape fixture to exercise telescope order. One erased parameter,
    one erased field, a let and a runtime field. Global PCUIC typing of
    this fixture is not assumed by these executable checks. *)
Local Definition kn : kername := (MPfile ["Usage"], "Box").
Local Definition ind := mkInd kn 0.
Local Definition fields na := [vass many s (tRel 2);
  vdef na s (tRel 0) (tRel 1); vass zero s (tRel 0)].
Local Definition ctor na : constructor_body :=
  {| cstr_name := "box"; cstr_args := fields na; cstr_indices := [];
     cstr_type := tInd ind [] [tRel 3]; cstr_arity := 2 |}.
Local Definition box na : one_inductive_body :=
  {| ind_name := "Box"; ind_indices := []; ind_sort := s;
     ind_type := tSort s; ind_type_sort := Sort.super s;
     ind_kelim := Some IntoAny; ind_ctors := [ctor na]; ind_projs := [];
     ind_relevance := Relevant |}.
Local Definition block na : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass zero s A]; ind_bodies := [box na];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Local Definition boxes na := add_global_decl empty_global_env (kn, InductiveDecl (block na)).
Local Definition mkbox x := tConstruct ind 0 [] [tRel 0; tRel 0; x].
Local Definition γ := [MZero; MMany].

Example telescope_order :
  runtime_constructor (boxes zero) ind 0 = Some [MZero; MZero; MMany].
Proof. vm_compute. reflexivity. Qed.

Example valid_let : check_globals (boxes zero) = true.
Proof. reflexivity. Qed.

Example let_leak : check_globals (boxes many) = false.
Proof. reflexivity. Qed.

Example valid_fields : runtime_usage (boxes zero) (mkbox (tRel 1)) γ = true.
Proof. vm_compute. reflexivity. Qed.

Example runtime_leak : runtime_usage (boxes zero) (mkbox (tRel 0)) γ = false.
Proof. vm_compute. reflexivity. Qed.

Example extra_let_argument :
  runtime_usage (boxes zero) (tConstruct ind 0 [] [A; A; A; A]) γ = false.
Proof. vm_compute. reflexivity. Qed.

Example bad_constructor_index : runtime_usage (boxes zero) (tConstruct ind 1 [] []) γ = false.
Proof. vm_compute. reflexivity. Qed.

Example erased_projection :
  runtime_usage (boxes zero)
    (tProj (mkProjection ind 1 0) [] [tRel 0] s (mkbox (tRel 1))) γ = false.
Proof. vm_compute. reflexivity. Qed.

Example kept_projection :
  runtime_usage (boxes zero)
    (tProj (mkProjection ind 1 1) [] [tRel 0] s (mkbox (tRel 1))) γ = true.
Proof. vm_compute. reflexivity. Qed.
End GlobalUsageTests.
