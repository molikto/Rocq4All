(* Distributed under the terms of the MIT license. *)
(** The fast path must see grades even when the only surface change is
    an annotation. Names remain immaterial. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversionPartial TemplateConversionTwoContexts.

Local Definition zero := mkBindAnnMult nAnon Relevant MZero.
Local Definition many := mkBindAnn nAnon Relevant.
Local Definition renamed := mkBindAnnMult (nNamed "x") Relevant MZero.
Local Definition U := Ast.tSort Sort.type0.
Local Definition arr na := Ast.tProd na U U.
Local Definition ident na := Ast.tLambda na U (Ast.tRel 0).

Example syntax_distinguishes_grades : eqb (arr zero) (arr many) = false.
Proof. vm_compute. reflexivity. Qed.

Example product_shortcut_grades :
  template_partial_shortcut (arr zero) (arr many) = false.
Proof. vm_compute. reflexivity. Qed.

Example lambda_shortcut_grades :
  template_partial_shortcut (ident zero) (ident many) = false.
Proof. vm_compute. reflexivity. Qed.

Example shortcut_renaming :
  template_partial_shortcut (arr zero) (arr renamed) = true /\
  template_partial_shortcut (ident zero) (ident renamed) = true.
Proof. vm_compute. split; reflexivity. Qed.

Example context_grades :
  TemplateSplit.context_relevances [zero; many] [renamed; many] = true /\
  TemplateSplit.context_relevances [zero; many] [renamed; zero] = false.
Proof. vm_compute. split; reflexivity. Qed.
