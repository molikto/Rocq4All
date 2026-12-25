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
the base. Twenty new PCUIC files contain the checks, proofs and tests. These
counts exclude changes to shared definitions, the guard checker, the set
model and build metadata. The first commit after the base isolates five
Rocq 9.4 compatibility changes.

## Graded weak-head preservation

[PCUICGradedReduction.v](../pcuic/theories/Conversion/PCUICGradedReduction.v)
proves **`graded_whred`** for any finite trace of the upstream
[weak-head reduction relation](../pcuic/theories/Conversion/PCUICDeepNormal.v)
accepted by `runtime_path`. Given a graded source at type `T` and mode
`σ`, the theorem derives both a graded target at the same type and mode
and PCUIC conversion between source and target at `T`. There are no
typing or usage premises for intermediate terms or the final term.
`graded_whred1` is the single-step result. `graded_program_whred`
specializes preservation to closed runtime programs.

The theorem assumes ordinary global well-formedness, `check_globals`,
`check_lets` for the local context, the upstream guard and positivity
interfaces, `DeepNormalizationIn` and `DeepTypeCtorInjStatement`.
The closed corollary gets the environment checks from `graded_program`
and discharges the local check on the empty context.

| Trace rule | Scope of the proof |
| --- | --- |
| Beta, zeta, unfolding variables and constants | Beta requires a non-SProp codomain. Local definitions are checked in the context in which they were declared. |
| Case and projection | Relevant iota with a non-SProp result, constructor projection and unfolding a cofixpoint under projection. |
| Fixpoint | Unfolding and reducing the decreasing argument require a retained argument on the application node. |
| Congruence and composition | Reduction in function position, case and projection scrutinees, reflexivity and finite chains. Applications and cases require non-SProp results. |

The trace check examines rule tags and annotations. It does not run the
usage checker on the reduct. It excludes irrelevant iota, quotient, lift
and literal steps. The wider fragment, including recursion, still needs
progress and a proof that evaluation can follow accepted steps.

## Closed core safety and evaluation

**`core_safety` covers every finite PCUIC weak-head reduction from a
checked closed core program.** At the endpoint the term still has its
original graded type and is either a weak-head value or can take another
step of the same type. Callers supply no `runtime_path` proof. The result
uses the same environment, guard, positivity, normalization and constructor
injectivity assumptions as graded preservation, plus the syntactic
`core_globals` and `core_term` checks.

* [Progress](../pcuic/theories/Conversion/PCUICGradedProgress.v) first
  proves a one-step result. `computational_head` inspects only the path
  to the next redex. A lambda qualifies even if its body contains a fixpoint.
  `closed_head_progress` constructs an accepted step or proves the head is
  a value. For a match, the proof recovers the constructor and establishes
  the required universe comparison, including masked instances. For a
  projection it also proves the field index is in bounds.
* [Safety](../pcuic/theories/Conversion/PCUICGradedSafety.v) uses the
  stronger `core_term` check to keep progress available after substitution,
  constant unfolding and expansion of branch lets. Upstream determinism
  identifies the target of an arbitrary step with that of the accepted
  step constructed by progress. `core_whred` iterates this argument and
  proves conversion at the original type as well as preservation.
* [Evaluation](../pcuic/theories/Conversion/PCUICGradedEval.v) defines
  `run_head Σ fuel t`. Exhausting the budget returns the current term.
  `head_value` detects completion on checked inputs. For any fuel,
  `run_head_trace` constructs a PCUIC reduction and `run_head_sound`
  proves graded typing, core membership and conversion. This evaluator
  operates on annotated syntax and assumes the input has been checked.

The core includes functions, lets, defined runtime constants, constructors,
relevant matches and projections. It checks lambda bodies, application
arguments and constructor fields (including zero-use ones), case parameters,
branches and branch lets. Applications and matches must have non-`SProp`
result sorts. Fixpoints, cofixpoints, lifts and primitives are excluded in
checked positions. Type annotations and static constant bodies are exempt.
`core_globals` checks all runtime definition bodies, even unused ones.

**Convergence is conditional on upstream normalization.** Given a typing
derivation for the assigned type in a non-`SProp` sort, `run_head_converges`
derives a value and a fuel threshold beyond which the evaluator always
returns that value. The proof certifies each computational step and uses
determinism in the certified relation to follow the normalization witness.
For `SProp` the certificate may use proof irrelevance without reducing the
term. `run_inductive` and `run_function` specialize convergence to a
constructor of the assigned inductive and a lambda, respectively.

The [tests](../pcuic/theories/Conversion/PCUICGradedSafetyTests.v) include
a statically typed argument that reads a zero-use binder. Passing it to an
unrestricted parameter fails the usage check. Passing it to a zero-use
parameter succeeds, and `discard_safe` uses evaluator soundness to derive
the result's graded typing and conversion in one step.

## Recursion and corecursion

[PCUICUsageFix.v](../pcuic/theories/Conversion/PCUICUsageFix.v) checks a
mutual block in de Bruijn order. The selected definition must be retained.
Each retained body is checked under the grades of all its siblings, so it
cannot use a static sibling at runtime. A retained fixpoint must expose a
product telescope through its decreasing argument, and the argument must
be retained. A type requiring conversion to expose that product is
conservatively rejected. Cofixpoints have no decreasing argument.
PCUIC's existing guard and typing premises remain in force.

`graded_unfold_fix` and `graded_unfold_cofix` prove preservation under
substitution of the whole block, including any application spine, without
normalization or injectivity assumptions. These lemmas do not authorize
a reduction by themselves. The operational proof uses the upstream
reduction guard and checks the actual decreasing slot as well as the
declared slot. Agreement of those slots for every possible converted
application is not established here.

The [20 examples](../pcuic/theories/Conversion/PCUICGradedReductionTests.v)
include a closed, typed zeta-then-beta trace and an application of the
combined theorem under its stated hypotheses. The block fixtures test
the executable usage and trace checks separately from termination and
productivity. They cover mutual substitution order, an erased sibling,
the declared and applied decreasing argument, and a metavariable inside
a recursive definition.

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
| [Mutual blocks](../pcuic/theories/Conversion/PCUICUsageFix.v) | Graded introduction and unfolding for fixpoints and cofixpoints, and preservation for cofixpoint projection. |
| [Weak-head preservation](../pcuic/theories/Conversion/PCUICGradedReduction.v) | `graded_whred` composes the supported rules on PCUIC traces, preserving type, mode and conversion. |
| [Closed core safety](../pcuic/theories/Conversion/PCUICGradedSafety.v) | `core_progress` constructs a step or value. `core_safety` gives progress and graded typing at every reachable term. |
| [Executable evaluation](../pcuic/theories/Conversion/PCUICGradedEval.v) | `run_head_sound` covers every fuel budget. `run_head_converges` derives eventual stabilization at a value from non-`SProp` normalization. |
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
  relevant matches, fixpoints and cofixpoints. Type codes and annotations
  are static. Primitives and arity lifts still fail in computational
  positions. Static mode permits any term with a PCUIC typing derivation.
* Only `SProp` triggers automatic proof erasure here. PCUIC distinguishes
  `SProp` by relevance, while `Prop` and `Type` can have the same relevance.
  The previous branch dropped both propositional sorts. The current proof
  uses exactly the relevance agreement available after product conversion.
  A let has no stored result sort, so its body keeps the ambient mode.
* A local context supplied by a caller can contain definitions. Unfolding
  them requires usage evidence for their values. The global telescope
  checks provide such evidence for constructor and branch substitution.
  Weak-head preservation requires the corresponding local check.
* Outside the closed core, preservation still requires accepted traces.
  General subject reduction, runtime erasure simulation, an extracted checker and
  end-to-end checker equivalence remain open. The original annotation erasure used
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
From MetaRocq.PCUIC Require Import PCUICUsageFix PCUICGradedReduction PCUICGradedReductionTests.
Check graded_unfold_fix.
Check graded_whred.
Check graded_program_whred.
Print Assumptions graded_fix.
Print Assumptions graded_cofix.
Print Assumptions fix_decreasing_retained.
Print Assumptions unfold_fix_usage.
Print Assumptions unfold_cofix_usage.
Print Assumptions graded_unfold_fix.
Print Assumptions graded_unfold_cofix.
Print Assumptions graded_cofix_proj.
Print Assumptions checked_local_body.
Print Assumptions runtime_elementary.
Print Assumptions runtime_preservation.
Print Assumptions graded_whred1.
Print Assumptions graded_whred.
Print Assumptions graded_program_whred.
Print Assumptions GradedTraceTests.source_typed.
Print Assumptions GradedTraceTests.trace_preserves.
From MetaRocq.PCUIC Require Import PCUICGradedProgress PCUICGradedSafety
  PCUICGradedEval PCUICGradedSafetyTests.
Check closed_head_progress.
Check core_safety.
Check run_head_sound.
Check run_head_converges.
Check run_inductive.
Check run_function.
Print Assumptions canonical_function.
Print Assumptions canonical_constructor.
Print Assumptions case_progress.
Print Assumptions projection_progress.
Print Assumptions closed_head_progress.
Print Assumptions core_step.
Print Assumptions core_next.
Print Assumptions core_whred.
Print Assumptions core_progress.
Print Assumptions core_safety.
Print Assumptions core_inductive_canonicity.
Print Assumptions core_function_canonicity.
Print Assumptions head_step_spec.
Print Assumptions run_head_trace.
Print Assumptions run_head_sound.
Print Assumptions certify_core_step.
Print Assumptions run_certificate.
Print Assumptions run_head_converges.
Print Assumptions run_inductive.
Print Assumptions run_function.
Print Assumptions CoreTests.source_safe.
Print Assumptions CoreTests.source_converges.
Print Assumptions CoreTests.discard_typed.
Print Assumptions CoreTests.discard_safe.
```

On this build the 87 assumption queries above reported only Rocq's
primitive integer, string and float modules and their specifications.
The type signatures still contain the explicit hypotheses described above.
An additional kernel recheck of the twenty new modules can be run from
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
  -norec MetaRocq.PCUIC.Conversion.PCUICUsageFix \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedReduction \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedReductionTests \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedProgress \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedSafety \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedEval \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedSafetyTests \
  -norec MetaRocq.PCUIC.Conversion.PCUICUsageReduction
```
