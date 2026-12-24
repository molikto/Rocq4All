# Audit 1 — Phase 1.5 QTT on Rocq4All

Reviewed `mytt-phase-1.5` at `62ed64e2ac8ba029aaf1d1266113db65320be826`
against upstream `main` at `e63fe9e` and the mytt Phase 1.5 erasure design.

**The branch does not establish full verification of the intended {0, ω} calculus.**
A projection can change how a function uses its argument. Separately, the
preservation theorem excludes direct case computation on data under the
branch's own conversion-soundness hypotheses. [Audit.v](Audit.v) checks both
findings in Rocq.

The two quantities are appropriate for the stated erasure goal. Linear usage
and ownership are outside this phase. The critical requirement is that an
argument marked `@0` can be discarded safely wherever a function is passed,
stored or retrieved.

## 1. Critical — a projection can change a function's argument multiplicity

The [projection typing rule](../qtt/theories/QTTTyping.v#L515) checks the
multiplicity of the field itself. It constrains the field's result type
`qfty` only through `forget qfty`. That operation discards multiplicities
inside the type. The following example uses a **retained field** throughout.

```text
record R { run : (@ω x : Nat) → Nat }
r = R { run = λ (@ω x : Nat). x }

f : (@0 x : Nat) → Nat = r.run
result : Nat = f(0)
```

The two function types have identical PCUIC images. The projection can be
assigned either type without using QTT conversion. The branch's product
disjointness theorem therefore cannot prevent this derivation.

| Checked fact | Evidence in [Audit.v](Audit.v) |
| --- | --- |
| A direct projection typing admits any result type with the same image under `forget`. | `proj_retag` |
| The same projection has both arrow types. | `RecordExample.get_both`, `both_types` |
| The closed erased-argument application has type `Nat` and passes `qcheck_mult`. | `closed_nat`, `checked` |
| Projection exposes an `@ω` lambda beneath an `@0` application. No further `qred1` step exists. | `source_step`, `source_stuck` |
| The erased application reduces to `eBox`, which differs from the erasure of zero. | `box_result`, `zero_result` |
| Retaining the argument yields a well-typed application whose erasure reduces to zero. | `retained_call_ty`, `retained_result` |
| The concrete multiplicity environment satisfies `wf_qenv_full`. | `metadata_wf` |

**Scope of the proof.** [bad_call](Audit.v#L214) works in any duplicate-free
signature with the specified declarations and multiplicities. The concrete
examples instantiate the typing, checker and reduction results. The audit
does not construct a full PCUIC global `wf` derivation for the example
signature `SG`. [fails_preservation](Audit.v#L205) proves the conditional
result for any such signature satisfying PCUIC well-formedness, `wf_qenv`,
`SortRelevanceUnique` and the guard and positivity hypotheses of conversion
soundness. The projection steps to the identity lambda, which cannot have
the erased-arrow type. Under those hypotheses the two assigned types also
violate uniqueness up to conversion and explicit lifts.

This finding concerns computation. Both types forget to the same PCUIC type,
so it does not contradict the logical consistency transfer.

**Related review targets.** [Inductive and constructor arguments](../qtt/theories/QTTTyping.v#L462),
constructor results and [case branches and motives](../qtt/theories/QTTTyping.v#L486)
also rely on equality after `forget`. These uses need a separate review for
loss of nested annotations. The executable counterexample here uses projections.

## 2. Critical — the coherent relation excludes ordinary data iota

[One-step preservation](../qtt/theories/QTTSubjectReduction.v#L1831) requires
`qred1_coherent`. [Multi-step preservation](../qtt/theories/QTTSubjectReduction.v#L2013)
and [multi-step erasure simulation](../qtt/theories/QTTSubjectReduction.v#L2351)
require `qred_star_coherent`.

The [qredc_iota_type premise](../qtt/theories/QTTSubjectReduction.v#L1725)
quantifies over **every** branch context of the requested length and
**every** branch type. It never requires that the branch actually has the
chosen type. The contradiction in [no_type_iota](Audit.v#L60) follows in
three steps.

1. Choose the result type itself for `qret`. Reflexivity supplies the required
   chain to the result. Choose any context with the required length.
2. Instantiate the branch type twice with closed products that differ only
   in their binder multiplicity. Substitution leaves both products unchanged.
   The premise supplies a `qsubty_chain` from each product to the same result.
3. [chain_join](Audit.v#L26) maps each chain to joinability in the branch's
   auxiliary calculus. Confluence and product discrimination force `MZero = MMany`.

Under the conversion-soundness hypotheses this rules out **every direct
coherent step** from a case on a constructor of a declared non-propositional
inductive, including ordinary matches on `Nat` and `Bool`. Thus the data
iota part of the general preservation theorem is vacuous. The argument
does not apply to singleton propositional transport.

The [single-step erasure theorem](../qtt/theories/QTTSubjectReduction.v#L2177)
does use ordinary `qred1` for runtime-typed terms under its environment
hypotheses. It needs a typing derivation at the next step to iterate.
The [core relation](../qtt/theories/QTTSubjectReduction.v#L2028) avoids the
coherence premise by leaving out case and projection computation.

## 3. Coverage compared with Rocq4All

| Area | Assessment at the audited revision |
| --- | --- |
| Structural results | [Weakening, substitution and inversion](../qtt/theories/QTTMetatheory.v) are substantial. For propositional binders, [qsubst_mode](../qtt/theories/QTTMetatheory.v#L2412) can require a stronger typing premise than the application rule supplies. |
| Typing and conversion boundaries | I found no QTT counterparts of the [upstream boundary results](../README.md#basic-properties) establishing that inferred types are well-formed and both endpoints of conversion have the stated QTT type. |
| Conversion | [qconv_sound](../qtt/theories/QTTConvSound.v#L4168) gives joinability in an auxiliary calculus. Its confluence theorem concerns that calculus. The QTT rules omit upstream case and fixpoint congruence, record η, irrelevant iota, quotient computation and several universe-lifting rules. Compare [qconv0](../qtt/theories/QTTTyping.v#L140) with [convSpec0](../pcuic/theories/PCUICCumulativitySpec.v#L1182). |
| Normalization and injectivity | [Upstream explicitly assumes both](../README.md#logical-relations) where needed. The [SProp specialization](../qtt/theories/QTTConvSound.v#L4312) requires `DeepNormalizationIn` and `DeepTypeCtorInjStatement` despite the [README's unconditional wording](../qtt/README.md#L46). The Prop specialization discharges the extra relevance hypothesis. |
| Executable checking | [qcheck_mult_sound](../qtt/theories/QTTChecker.v#L601) proves `qmult_ok`. [Completeness](../qtt/theories/QTTChecker.v#L937) goes from typing to acceptance under duplicate-free declarations. The branch lacks the corresponding [upstream suite](../README.md#safe-checkers) for QTT conversion, type checking and environment checking. The record example passes even the declarative typing judgment. |
| Static erasure | [Variable exclusion](../qtt/theories/QTTErasure.v#L733) and [substitution invariance](../qtt/theories/QTTErasure.v#L884) cover erased variables of non-propositional sort. These are useful syntactic guarantees. They do not ensure that a caller supplies the argument a projected function needs. |
| Logical consistency | [QTTConsistency.v](../qtt/theories/QTTConsistency.v) transfers the upstream relative consistency results through `forget_typing`, subject to the supported fragment, guard, model and axiom assumptions. |
| Runtime adequacy | I found no proof of progress, closed-data canonicity, evaluator termination, agreement of erased evaluation with source numerals, or correspondence to the Rust implementation. |

The [ordinary reduction relation](../qtt/theories/QTTSubjectReduction.v#L132)
also limits the coverage of simulation. Beta requires matching annotations
and non-propositional domain and codomain. Zeta excludes propositional
bindings. Data iota excludes constructor fields of propositional sort and
branch contexts with lets. Fix unfolding needs a retained structural argument.
Right application congruence requires syntactic equality of the two
substituted result types. A progress or adequacy proof would need to justify
these restrictions for the intended executable fragment.

## Repair priorities

1. Preserve QTT annotations in declaration telescopes, constructor results,
   projection types and case motives. Derive field types from the annotated
   declaration. Check agreement with PCUIC separately.
2. Establish QTT type regularity, conversion boundaries and uniqueness up to
   conversion and lifts. Turn the record example into a rejection test while
   retaining the positive identity example.
3. Derive preservation for ordinary reduction from typing and environment
   well-formedness. Use the actual branch typing witnesses for iota. Include
   a positive test reducing a match on a data constructor.
4. State the executable fragment and prove progress and evaluation adequacy.
   In particular, rule out observable `eBox` results for closed executable
   natural numbers.
5. Document the intended conversion rules and remaining hypotheses. Extend
   verified checking to QTT terms and environments, then establish the
   connection to the implementation.

## Reproducing the audit

The review used Rocq 9.4+alpha. All 11 QTT modules were rebuilt against the
existing upstream dependencies. The repository's admitted-proof scan passed.
Representative `Print Assumptions` checks showed primitive-library assumptions
and, for consistency, the expected abstract set-model assumptions. This was
a spot check of the reported assumption audit.

After [configuring and building the prerequisites](../qtt/README.md#building),
run from the repository root with the Rocq toolchain on `PATH`.

```bash
make -C qtt -j 4
(cd qtt && rocq compile $(sed -n '2,3p' _RocqProject) ../audit1/Audit.v)
bash checktodos.sh
```

A successful compile confirms the findings at the audited revision. A repair
that invalidates a counterexample should also update the corresponding test.
