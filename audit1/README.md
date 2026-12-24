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

## 4. How the intended calculus compares with QTT literature

**Keep the two-mode design.** The intended calculus is a reasonable
specialization of quantitative type theory for computational erasure. The
main gap is proving that the observable result survives erasure. Sections
1–3 describe the audited Rocq revision. The comparisons and proposed
theorems below concern the Phase 1.5 design and do not certify the Rust
implementation or subsequent changes to the Rocq rules.

### Quantities and conversion

[Atkey, *The Syntax and Semantics of Quantitative Type Theory*, §2](https://bentnib.org/quantitative-type-theory.pdf)
includes a Boolean semiring for tracking whether a resource is present.
Phase 1.5 can use that algebra with the present element written `ω`.
Addition is maximum under `0 ≤ ω`, multiplication is minimum, and `ω` is
the multiplicative identity. Combining two runtime uses still gives `ω`.
This explains why the implementation can check both subterms against the
same availability context without splitting a linear budget. The intended
judgment treats each binder's grade as an upper bound on use.

[QTTMult.v](../qtt/theories/QTTMult.v) implements the order, multiplication
and effective modes. Defining addition and proving the semiring laws would
make the relationship explicit. The shared algebra alone does not show
that the typing rules coincide with Atkey's.

The distinction between run-time erasure and definitional irrelevance
also matches [Agda's run-time irrelevance](https://agda.readthedocs.io/en/latest/language/runtime-irrelevance.html).
An erased length can still distinguish `Vec A 0` from `Vec A 1` during
conversion. A function's binder grade must likewise survive conversion
because it determines whether the caller supplies a value. Erasing proofs
automatically based on the result sort adds a separate obligation to
Phase 1.5.

### What a soundness proof needs to establish

[Choudhury et al., *Counting on Quantitative Type Theory*, §4](https://richarde.dev/papers/2020/quantitative/quantitative.pdf)
use a heap semantics that records resource consumption. Their proof connects
static allowances to actual execution and exposes a restriction on case
analysis. For Phase 1.5, an extraction theorem gives a more direct test of
the intended guarantee.

The closest benchmark is [Abel, Danielsson and Eriksson, *A Graded Modal
Dependent Type Theory with Erasure, Formalized*](https://arxiv.org/pdf/2603.29716).
Their language and assumptions differ from TTsEq. The following comparison
uses their theorem statements as proof targets.

| Benchmark | What it tests in Phase 1.5 | Evidence at the audited revision |
| --- | --- | --- |
| [Usage substitution, Thm. 5.3](https://arxiv.org/pdf/2603.29716#page=21) | Substitution charges the argument according to the binder grade. The premises for an application should suffice for beta substitution. | Substitution is proved with a stronger premise for some propositional arguments. |
| [Usage preservation, Thms. 5.4 and 8.1](https://arxiv.org/pdf/2603.29716#page=21) | A typed reduction preserves a valid usage assignment. | Preservation covers a restricted core. Section 2 shows why the coherent relation cannot cover ordinary data iota. |
| [Logical erasure soundness, Thm. 6.8](https://arxiv.org/pdf/2603.29716#page=29) | Every well-typed, usage-correct term is related to its extraction, including at function types. | Static variable exclusion and forward simulation provide partial evidence. Section 1 shows how a caller and a function can disagree. |
| [Operational erasure soundness, Thms. 6.9 and 8.2](https://arxiv.org/pdf/2603.29716#page=38) | Under the stated context and elimination hypotheses, the source and extracted program reduce to the same numeral. | No corresponding result. The audited record application admits an erased execution ending in `eBox`. |

Three guarantees should be tracked separately. Forgetting annotations
transfers **logical consistency** under the upstream model assumptions.
**Usage preservation** ensures computation respects declared grades.
**Evaluation correctness** connects the result of running the erased
program to the original term. A proof of the first cannot discriminate
between the two arrow types in Section 1 because their images coincide.
Even a forward simulation can say nothing further once the source is stuck.

## 5. Additional obligations for the TTsEq combination

### Make substitution match the application rule

For a runtime application with a propositional argument, the
[application rule](../qtt/theories/QTTTyping.v#L444) can check the argument
at mode `0`. [qsubst_mode](../qtt/theories/QTTMetatheory.v#L2412) instead
asks for the ambient mode `ω` when substituting for that binder. A proof
can contain a runtime-annotated let whose value mentions erased data.
Such a proof can pass at mode `0` and fail at mode `ω`.

One possible repair is to apply the sort-based mode drop uniformly to the
whole proof judgment. Prove that if `P` is propositional and `p` checks at
`P` in mode `0`, it also checks at `P` in ambient mode `ω` with its uses
still erased. This is a proposed rule and lemma. The decisive test is
whether beta and let substitution follow from the original typing premises.

### Specify which eliminations may inspect erased inputs

An erased natural number cannot select a runtime branch. For a retained
constructor with an erased recursive field, its induction hypothesis must
also be unavailable at runtime. For singleton transport, prove that the
retained value has the required interpretation at the destination type.
For accessibility recursion, justify termination after removing both the
accessibility proof and any erased measure. Quotient elimination needs its
own argument that the observable result respects the quotient relation.

[Abel et al., §7.2](https://arxiv.org/pdf/2603.29716#page=32) explain why
erased matches complicate extraction in open contexts. State the policy
for empty elimination and singleton matches explicitly, including which
assumptions on the context each rule needs.

### Define admissible axioms for execution

An axiom can affect computation even if its proof takes no runtime space.
Consider the following hypothetical inconsistent declaration.

```text
bad : Eq Type Nat (Nat → Nat)
f   = transport (λ X. X) bad 0
result = f 42
```

Removing the transport leaves an application of zero as a function.
An unjustified accessibility axiom can similarly invalidate a termination
argument. These are design tests, additional to the Rocq counterexamples
in [Audit.v](Audit.v). They do not establish that the Rust kernel accepts
these declarations. Define a checkable class of admissible dependencies or
require semantic evidence that the axioms preserve the evaluation theorem.
Scanning only for surviving axiom names cannot supply that evidence.

### Check agreement between separately stored declarations

The intended record rule computes the result from the declared field type,
instantiating parameters and earlier projections. A deterministic lookup
fixes the result of each projection. If constructor and projection types
are stored separately, environment well-formedness must also relate them
**before** applying `forget`. Test a retained constructor field containing
an `@ω` function paired with a projection declaration claiming an `@0`
function. Reject that signature even when both declarations separately
agree with PCUIC. This is a regression criterion for the declaration
redesign, which this audit has not reverified.

## 6. Proposed acceptance theorem for Phase 1.5

[Felicissimo et al., *Consolidating Equality in a Proof Irrelevant Universe*](https://popl27.sigplan.org/details/POPL-2027-popl-research-papers/67/Consolidating-Equality-in-a-Proof-Irrelevant-Universe)
use propositional canonicity to justify reflecting computations performed
after erasure. For TTsEq with transport, use propositional equality to
connect the source program to its result. The following is a proposed
statement in pseudocode.

```text
WF_QTT(Σ)    SafeForEvaluation(Σ, t)    Σ ⊢ω t : Nat    closed(t)
─────────────────────────────────────────────────────────────────
∃ n : ℕ.  eval(erase(Σ), erase(t)) ⇓ numeral(n)
        ∧ (∃ p. Σ ⊢ p : Eq Nat t (numeral(n)))
```

Here the second conjunct requires a proof in the source theory. The first
requires an actual numeral from the designated evaluator. It rules out
divergence, getting stuck and returning `eBox` for admitted inputs.
`SafeForEvaluation` must be defined independently of successful execution.
Prove that it includes ordinary closed programs and the intended safe uses
of ghost axioms. Otherwise the premise could exclude exactly the cases the
theorem is meant to cover.

One proof route is a logical relation between source terms and runtime
values. At function types, relate applications with a real argument for
`@ω` and a placeholder for `@0`. At records, require the relation field
by field at the instantiated types. At `Nat`, require the numeral and
equality above. Prove the fundamental theorem by induction on typing,
then specialize to closed natural-number programs.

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
