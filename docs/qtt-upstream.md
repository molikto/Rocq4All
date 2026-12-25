# Zero and unrestricted use in PCUIC

This branch starts at `main` commit `e63fe9e`. The goal is to test how far
the original Rocq4All proofs carry through when the calculus itself records
multiplicity. The previous implementation remains on `mytt-phase-1.5`.

## What changed

[BasicAst.v](../common/theories/BasicAst.v) gives each binder an independent
multiplicity, either `MZero` or `MMany` (ω). Existing calls to `mkBindAnn`
default to ω. Use `mkBindAnnMult` to choose explicitly. Renaming preserves
the grade. Binder comparison ignores the name and compares both relevance
and multiplicity. A relevant type can have a zero-use binder.

The original PCUIC syntax, contexts, [typing rules](../pcuic/theories/PCUICTyping.v),
substitution and conversion derivations are shared. In particular an application
already requires the function to have the product type with the application's
binder. The [normal forms](../pcuic/theories/Conversion/PCUICNormalForms.v)
used to compare products, lambdas, applications, spines, local declarations
and recursive definitions now keep the same binder information.

[graded_typing](../pcuic/theories/Typing/PCUICUsageTyping.v) pairs an ordinary
typing derivation with a successful [usage check](../pcuic/theories/Typing/PCUICUsage.v)
on the same term and context. **Plain `typing` remains the static judgment.**
For example, the identity with a zero-use parameter is well typed statically.
Its body cannot return the parameter at runtime. A caller checking runtime
code must require `graded_typing Σ Γ MMany t T` and validate the global
environment. For a closed runtime term, `graded_program Σ t T` pairs the
two obligations in a monomorphic ambient universe context.

The proof reuse is visible in the diff. Of 213 original PCUIC theory files,
174 are unchanged. The other 39 have 172 added and 148 removed lines against
the base. Thirteen new PCUIC files contain the checks, proofs and tests. These
counts exclude changes to shared definitions, the guard checker, the set
model and build metadata. The first commit after the base isolates five
Rocq 9.4 compatibility changes.

## Global declarations and inductives

A constant now carries `cst_mult` in the original
[environment](../common/theories/Environment.v). Runtime use requires
ω, relevance and a body. Zero-use constants can still occur in types.
Bodyless constants, including axioms and primitives, supply no runtime
code. Opacity retains its upstream meaning.

[Global usage](../pcuic/theories/Typing/PCUICGlobalUsage.v) checks that
each runtime body is closed and passes the usage check in the empty
context. A term check alone looks up permissions and cannot establish
that a referenced body satisfies them. `graded_wf` requires both ordinary
PCUIC well-formedness and `check_globals`. The latter also checks local
definitions in parameters, indices and constructor fields.

Constructor arguments follow PCUIC's telescope order, parameters first.
A let occupies a slot in the substitution but consumes no argument.
For example, an erased parameter, an erased field, a let and a retained
field give the spine grades `[MZero; MZero; MMany]`. An SProp inductive
makes the whole spine static. Runtime projection checks the slot at
`proj_npars + proj_arg`, the index used by upstream conversion.

The [16 executable checks](../pcuic/theories/Typing/PCUICGlobalUsageTests.v)
include a static dependency in a runtime body, a let capturing an erased
field, and both projection outcomes. These exercise declaration shapes.
The [typed controls](../pcuic/theories/Typing/PCUICGlobalTypingTests.v)
derive ordinary PCUIC typing for the same open constructor in two
signatures. The zero-use variable is permitted in an erased field and
rejected in a retained field at runtime. These constructor controls prove
local typing and usage, leaving global well-formedness of the inductive
signatures unchecked.

In the same file, `GlobalProgramTests.identity_wf` proves **global**
well-formedness for a one-definition signature for every choice of
constant and binder grade. The unrestricted identity is a checked runtime
program. The identity with an erased binder can be declared static.
Exporting that identity as runtime code fails even though ordinary PCUIC
accepts the declaration.

## Pattern matching and iota

The [case rule](../pcuic/theories/Conversion/PCUICUsageIota.v) checks the
scrutinee and **every branch** of a runtime match. Each body sees the
grades in its cached branch context followed by the outer context. PCUIC
typing requires the cached context to agree with the constructor up to
names, including the binder multiplicities. `graded_case_branch` recovers
typing and usage under the actual instantiated branch context. It works
even when the scrutinee is a variable.

There are two lists of parameters. The constructor stores arguments and
the match stores parameters on its predicate. PCUIC conversion can relate
these lists without making their terms syntactically equal. When iota
computes a let field it uses the **predicate's** parameters. The usage
check therefore checks these parameters at their declared grades as well.
`iota_field_substitution` relates the resulting fields to PCUIC's
`expand_lets` and `subst` operations.

For a computational result, `graded_runtime_iota` requires a well-formed
environment, the global usage invariant, a selected branch and the typed
graded redex, together with upstream normalization and injectivity. It
derives the constructor arity, relevance and usage of the reduct. The
separate `selected_usage` proof needs neither comparison hypothesis.
A match returning `SProp` runs in static mode. Runtime elimination of an
irrelevant scrutinee is currently rejected, including singleton proofs.
`graded_irrelevant_iota` covers the upstream proof-field and conversion
guard in the static case.

The [13 case tests](../pcuic/theories/Conversion/PCUICUsageIotaTests.v)
include PCUIC derivations for predecessor with erased and retained
successor fields. Both are statically typed. Only the retained version
can return the field at runtime. The tests also cover an unselected
branch, metavariable resolution under the branch binder, forged grades,
and a let that returns the predicate parameter. As with the constructor
controls, the Nat fixtures prove local typing without certifying global
well-formedness of the example inductives.

## Contextual metavariables

[PCUICEvars.v](../pcuic/theories/Typing/PCUICEvars.v) uses the existing
`tEvar i args` constructor. Each declaration records a local context, a
mode and an expected type. The arguments instantiate that context, with
the newest entry first, including local definitions. For example, a hole
in the context `A : Prop` at grade zero and `x : A` at grade ω can return
`x`. Its occurrence has arguments `[x, A]`. The argument for `A` is
static even when the hole is used at runtime.

1. `declare_evar` allocates a stable index. `pending_evar` records the
   single-occurrence obligation before assignment. It requires a sorted
   target, a well-formed caller context, PCUIC's typed substitution
   `subslet`, and permission for the mode and argument grades.
2. `prepare_evar` expands prior assignments, checks scope and grades,
   rejects reassignment and requires a fully resolved candidate. This
   rules out cycles and also defers solutions that depend on pending
   holes. `solve_evar` additionally requires a PCUIC typing derivation at
   the declared type and returns a proof that the updated store is valid.
3. `instantiate_evars` traverses PCUIC terms, including binder annotations,
   case contexts, recursive definitions and primitives. `resolve_graded`
   checks open usage before expansion and rejects remaining holes or
   unresolved free names. The name `ground` here means free of `tVar`
   and `tEvar`. Terms may still refer to their local de Bruijn context.

The kernel continues to reject bare holes and named free variables, as in
[PCUICAlphaAdmissible.v](../pcuic/theories/PCUICAlphaAdmissible.v).
The raw functions `put_solution`, `fill_evar` and `resolve_evars` perform
syntactic operations. Their outputs alone are no typing certificate.
The development checks proposed solutions. Automatic unification,
constraint scheduling and inference of solutions are still open.

[PCUICEvarTests.v](../pcuic/theories/Typing/PCUICEvarTests.v) contains 21
examples including a dependent typing derivation, nested occurrences,
capture avoidance, blocked dependencies, an occurs check inside a type
annotation and rejection of static-to-runtime promotion.

## Proofs and assumptions

| Result | What Rocq checks |
| --- | --- |
| [Usage under binders](../pcuic/theories/Typing/PCUICUsage.v) | Lifting past an arbitrary prefix and capture-avoiding single substitution preserve the check. The argument is checked at the ambient mode multiplied by the binder's effective grade. |
| [Typed rules](../pcuic/theories/Typing/PCUICUsageTyping.v) | Variable, lambda, application and let rules, typed weakening, substitution under a dependent context extension, substitution at index zero and let substitution reuse PCUIC's structural theorems. |
| [Global rules](../pcuic/theories/Typing/PCUICGlobalTyping.v) | Graded constant, inductive, constructor and projection rules. `graded_constructor_inv` recovers a graded argument derivation at an arbitrary assigned type. `graded_constructor_substitution` relates the check to PCUIC's full typed telescope substitution, including computed lets. |
| [Global weakening](../pcuic/theories/Typing/PCUICGlobalWeakening.v) | `graded_weakening_env` transports typing across well-formed extensions. `graded_wf_add` requires ordinary well-formedness of the extended environment and a usage check of the new declaration there. Earlier declarations retain their permissions. |
| [Open terms](../pcuic/theories/Typing/PCUICEvars.v) | Open usage is stable under lifting and substitution. `graded_parallel` handles full telescopes. `assigned_evar` proves the instantiated solution has its occurrence type. `fill_head_lift` and `fill_head_subst` prove capture avoidance. |
| [Whole-term resolution](../pcuic/theories/Typing/PCUICEvars.v) | For a valid solution store, `resolve_graded_usage` proves successful resolution preserves usage and leaves no holes or free names. `resolve_graded_typing` combines this with ordinary kernel typing of the output. Whole-term typing still needs that check. |
| [Comparison and tests](../pcuic/theories/Typing/PCUICUsageTests.v) | Successful finite product comparison implies equal grades without a normalization hypothesis. Tests include a closed identity with actual PCUIC typing derivations, rejection of runtime zero use, and static dependencies. |
| [Chain collapse](../pcuic/theories/Conversion/PCUICChainCollapse.v) | `chain_product_mult` transports grade agreement across chains of conversions and explicit lifts under upstream normalization and constructor agreement hypotheses. |
| [Reduction](../pcuic/theories/Conversion/PCUICUsageReduction.v) | `conv_product_mult` projects grade agreement from upstream constructor injectivity. `beta_binders` derives agreement even when lambda and application have different annotations. `graded_beta` preserves the assigned type at the effective result mode. `graded_zeta` preserves the ambient mode. |
| [Global reduction](../pcuic/theories/Conversion/PCUICUsageReduction.v) | `graded_delta` preserves type and mode when unfolding a definition. `graded_program_delta` also derives the body's existence. `graded_proj` recovers the selected argument's type and mode from a typed redex, its field index and successful universe-instance comparison. |
| [Case typing and reduction](../pcuic/theories/Conversion/PCUICUsageIota.v) | `graded_case` and `graded_case_branch` connect branch usage to PCUIC typing. `graded_iota` preserves the assigned type at the effective result mode for relevant inductives. `graded_runtime_iota` preserves runtime use for computational results. |
| [Set model](../setmodel/theories/Consistency.v) | `graded_consistency_gen` and `graded_empty_inductive_gen` follow from the original model by projecting the typing derivation. They keep the model, environment, support and axiom assumptions of the original results. |

**The injectivity result is conditional.** In particular,
[DeepTypeCtorInjStatement](../pcuic/theories/Conversion/PCUICNormalInjectivity.v)
requires agreement of convertible weak-head type constructors. Its product
case now includes the grade through `eq_binder_annot`. The theorem
`conv_product_mult` uses this strengthened hypothesis directly. The
chain, beta, projection and relevant iota results also require `DeepNormalizationIn`.
Delta, zeta and the telescope substitution theorem use neither comparison
hypothesis. Recompiling the
[comparison equivalence](../pcuic/theories/Conversion/PCUICNormalComparisonEquivalence.v)
preserves its hypotheses, including declarative comparison injectivity.
Proving these hypotheses for graded PCUIC remains a separate obligation.
The set-model consistency corollaries do not need these comparison hypotheses.

## Limits of the experiment

* The computational fragment checks variables, lambdas, applications,
  lets, defined runtime constants, constructor spines, projections and
  relevant matches. Type codes and annotations are static. Recursion,
  primitives and arity lifts still fail in computational positions. Static mode
  permits any term with a PCUIC typing derivation.
* Only `SProp` triggers automatic proof erasure here. PCUIC distinguishes
  `SProp` by relevance, while `Prop` and `Type` can have the same relevance.
  The previous branch dropped both propositional sorts. The current proof
  uses exactly the relevance agreement available after product conversion.
  A let has no stored result sort, so its body keeps the ambient mode.
* A local context supplied by a caller can contain definitions. Unfolding
  them requires usage evidence for their values. The global telescope
  checks provide such evidence for constructor and branch substitution.
  Recursive argument selection still needs a graded rule.
* Beta, zeta, delta, projection and iota cover individual steps. There is
  no general graded subject reduction, runtime erasure simulation, extracted checker or
  end-to-end checker equivalence yet. The original annotation erasure used
  by conversion has a different purpose from erasing zero arguments.
* Other packages still contain binder and constant literals that lack
  the new multiplicity fields. Only the guard-checking and set-model
  dependencies listed below have been ported outside common and PCUIC.
  A repository-wide build is outside this milestone.

## Reproduce

Tested with Rocq 9.4+alpha and OCaml 4.14.2. From the repository root,
with the project's opam environment installed, run the following commands.

```sh
eval "$(opam env)"
./configure.sh local
make -C utils -j6
make -C common -j6
make -C pcuic -j7
make -C safechecker Makefile.safechecker
make -C safechecker -f Makefile.safechecker -j5 \
  theories/template-typechecker/PCUICNestedPositivitySyntax.vo \
  theories/template-typechecker/GuardChecker/PCUICStructuralGuardCorrect.vo
make -C setmodel Makefile.rocq
make -C setmodel -f Makefile.rocq -j5 theories/Consistency.vo
```

These are normal `.vo` targets with proof checking enabled. To inspect the
difference between theorem parameters and global assumptions, use both
`Check` and `Print Assumptions` in Rocq.

```coq
From MetaRocq.PCUIC Require Import PCUICUsageTyping PCUICUsageReduction PCUICUsageTests.
From MetaRocq.PCUIC Require Import PCUICEvars PCUICEvarTests.
Check conv_product_mult.
Check graded_beta.
Print Assumptions conv_product_mult.
Print Assumptions graded_beta.
Print Assumptions graded_zeta.
Print Assumptions graded_substitution.
Print Assumptions graded_weakening.
Print Assumptions normal_product_mult.
Print Assumptions open_usage_lift.
Print Assumptions open_usage_subst.
Print Assumptions graded_parallel.
Print Assumptions solve_evar.
Print Assumptions assigned_evar.
Print Assumptions resolve_evar_sound.
Print Assumptions fill_head_lift.
Print Assumptions fill_head_subst.
Print Assumptions resolve_graded_usage.
Print Assumptions resolve_graded_typing.
Print Assumptions EvarTests.typed_under_binder.
From MetaRocq.PCUIC Require Import PCUICGlobalUsage PCUICGlobalTyping
  PCUICGlobalWeakening PCUICGlobalUsageTests PCUICGlobalTypingTests.
Check graded_constructor_substitution.
Check graded_program_delta.
Check graded_proj.
Print Assumptions graded_constant.
Print Assumptions static_constant_unavailable.
Print Assumptions graded_constructor.
Print Assumptions graded_constructor_inv.
Print Assumptions graded_constructor_substitution.
Print Assumptions graded_projection.
Print Assumptions graded_weakening_env.
Print Assumptions graded_wf_add.
Print Assumptions graded_delta.
Print Assumptions graded_program_delta.
Print Assumptions graded_proj.
Print Assumptions GlobalTypingTests.erased_field.
Print Assumptions GlobalTypingTests.cannot_retain_field.
Check GlobalProgramTests.checked_identity.
Print Assumptions GlobalProgramTests.identity_wf.
Print Assumptions GlobalProgramTests.checked_identity.
Print Assumptions GlobalProgramTests.invalid_export.
From MetaRocq.PCUIC Require Import PCUICUsageIota PCUICUsageIotaTests.
Check graded_case_branch.
Check selected_usage.
Check graded_runtime_iota.
Check graded_irrelevant_iota.
Print Assumptions graded_case.
Print Assumptions graded_case_branch.
Print Assumptions selected_branch.
Print Assumptions iota_field_substitution.
Print Assumptions iota_field_usage.
Print Assumptions selected_usage.
Print Assumptions graded_iota.
Print Assumptions graded_runtime_iota.
Print Assumptions graded_irrelevant_iota.
Print Assumptions Predecessor.predecessor_typed.
Print Assumptions Predecessor.predecessor_runtime.
Print Assumptions Predecessor.cannot_read_erased.
Print Assumptions Predecessor.no_forged_branch.
Print Assumptions CaseParameters.parameter_source.
```

On this build the 47 assumption queries above reported only Rocq's
primitive integer, string and float modules and their specifications.
The type signatures still contain the explicit hypotheses described above.
An additional kernel recheck of the thirteen new modules can be run from
`pcuic/` after the build. The `-norec` options use already compiled
dependencies without recursively rechecking them.

```sh
rocq check -silent $(grep '^-R' _RocqProject) \
  -norec MetaRocq.PCUIC.Typing.PCUICUsage \
  -norec MetaRocq.PCUIC.Typing.PCUICUsageTyping \
  -norec MetaRocq.PCUIC.Typing.PCUICUsageTests \
  -norec MetaRocq.PCUIC.Typing.PCUICEvars \
  -norec MetaRocq.PCUIC.Typing.PCUICEvarTests \
  -norec MetaRocq.PCUIC.Typing.PCUICGlobalUsage \
  -norec MetaRocq.PCUIC.Typing.PCUICGlobalTyping \
  -norec MetaRocq.PCUIC.Typing.PCUICGlobalWeakening \
  -norec MetaRocq.PCUIC.Typing.PCUICGlobalUsageTests \
  -norec MetaRocq.PCUIC.Typing.PCUICGlobalTypingTests \
  -norec MetaRocq.PCUIC.Conversion.PCUICUsageIota \
  -norec MetaRocq.PCUIC.Conversion.PCUICUsageIotaTests \
  -norec MetaRocq.PCUIC.Conversion.PCUICUsageReduction
```
