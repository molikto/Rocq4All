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
code must require `graded_typing Σ Γ MMany t T`. Multiplicity in syntax alone
does not enforce usage.

The proof reuse is visible in the diff. Of 213 original PCUIC theory files,
177 are unchanged. The other 36 have 165 added and 141 removed lines against
the base. Four new PCUIC files contain the check, proofs and tests. These
counts exclude changes to shared definitions, the guard checker, the set
model and build metadata. The first commit after the base isolates five
Rocq 9.4 compatibility changes.

## Proofs and assumptions

| Result | What Rocq checks |
| --- | --- |
| [Usage under binders](../pcuic/theories/Typing/PCUICUsage.v) | Lifting past an arbitrary prefix and capture-avoiding single substitution preserve the check. The argument is checked at the ambient mode multiplied by the binder's effective grade. |
| [Typed rules](../pcuic/theories/Typing/PCUICUsageTyping.v) | Variable, lambda, application and let rules, typed weakening, substitution under a dependent context extension, substitution at index zero and let substitution reuse PCUIC's structural theorems. |
| [Comparison and tests](../pcuic/theories/Typing/PCUICUsageTests.v) | Successful finite product comparison implies equal grades without a normalization hypothesis. Tests include a closed identity with actual PCUIC typing derivations, rejection of runtime zero use, and static dependencies. |
| [Chain collapse](../pcuic/theories/Conversion/PCUICChainCollapse.v) | `chain_product_mult` transports grade agreement across chains of conversions and explicit lifts under upstream normalization and constructor agreement hypotheses. |
| [Reduction](../pcuic/theories/Conversion/PCUICUsageReduction.v) | `conv_product_mult` projects grade agreement from upstream constructor injectivity. `beta_binders` derives agreement even when lambda and application have different annotations. `graded_beta` preserves the assigned type at the effective result mode. `graded_zeta` preserves the ambient mode. |
| [Set model](../setmodel/theories/Consistency.v) | `graded_consistency_gen` and `graded_empty_inductive_gen` follow from the original model by projecting the typing derivation. They keep the model, environment, support and axiom assumptions of the original results. |

**The injectivity result is conditional.** In particular,
[DeepTypeCtorInjStatement](../pcuic/theories/Conversion/PCUICNormalInjectivity.v)
requires agreement of convertible weak-head type constructors. Its product
case now includes the grade through `eq_binder_annot`. The theorem
`conv_product_mult` uses this strengthened hypothesis directly. The
chain and beta results also require `DeepNormalizationIn`. Recompiling the
[comparison equivalence](../pcuic/theories/Conversion/PCUICNormalComparisonEquivalence.v)
preserves its hypotheses, including declarative comparison injectivity.
Proving these hypotheses for graded PCUIC remains a separate obligation.
The set-model consistency corollaries do not need these comparison hypotheses.

## Limits of the experiment

* The computational fragment checks variables, lambdas, applications and
  lets. Type codes and annotations are static. Other computational nodes
  fail the check, including constants, constructors, cases, projections,
  recursion, primitives and arity lifts. Static mode permits any term with
  a PCUIC typing derivation.
* Only `SProp` triggers automatic proof erasure here. PCUIC distinguishes
  `SProp` by relevance, while `Prop` and `Type` can have the same relevance.
  The previous branch dropped both propositional sorts. The current proof
  uses exactly the relevance agreement available after product conversion.
  A let has no stored result sort, so its body keeps the ambient mode.
* The local check reads declared grades. It does not certify the bodies of
  definitions in an arbitrary input environment. Let substitution requires
  the value's usage evidence. Global declarations, inductive telescopes and
  recursive argument selection still need corresponding invariants.
* Beta and zeta are the covered reduction steps. There is no general graded
  subject reduction, runtime erasure simulation, extracted checker or
  end-to-end checker equivalence yet. The original annotation erasure used
  by conversion has a different purpose from erasing zero arguments.
* Other packages still contain two-field binder literals and may fail to
  build against the new record. Only the guard-checking and set-model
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
Check conv_product_mult.
Check graded_beta.
Print Assumptions conv_product_mult.
Print Assumptions graded_beta.
Print Assumptions graded_zeta.
Print Assumptions graded_substitution.
Print Assumptions graded_weakening.
Print Assumptions normal_product_mult.
```

On this build the six assumption queries above reported only Rocq's
primitive integer, string and float modules and their specifications.
The type signatures still contain the explicit hypotheses described above.
An additional kernel recheck of the four new modules can be run from
`pcuic/` after the build. The `-norec` options use already compiled
dependencies without recursively rechecking them.

```sh
rocq check -silent $(grep '^-R' _RocqProject) \
  -norec MetaRocq.PCUIC.Typing.PCUICUsage \
  -norec MetaRocq.PCUIC.Typing.PCUICUsageTyping \
  -norec MetaRocq.PCUIC.Typing.PCUICUsageTests \
  -norec MetaRocq.PCUIC.Conversion.PCUICUsageReduction
```
