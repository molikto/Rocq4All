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
172 are unchanged. The other 41 have 229 added and 172 removed lines against
the base. Forty-five new PCUIC files contain the checks, proofs and tests. These
counts exclude changes to shared definitions, the guard checker, the set
model and build metadata. The first commit after the base isolates five
Rocq 9.4 compatibility changes.

## Typed conversion and checking an expected type

The original [typed comparator](../safechecker/theories/pcuic-typechecker/PCUICSafeConversionComplete.v)
now runs on graded PCUIC. Its public statements are unchanged.
`isconv_term_view_iff` says that for two terms typed at the same sorted
type, the answer is true exactly when they are definitionally equal there.
`isconv_term_view_rejection_iff` characterizes a false answer. This
comparison ignores binder names and checks grades. The rules for
proof irrelevance and reduction still apply.

The checker retains upstream's well-formedness, guard and positivity
interfaces and the explicit hypotheses `DeepNormalizationIn`,
`DeepTypeCtorInjStatement`, `DeclarativeNeutralInjectivity` and
`DeclarativeComparisonInjectivity`. It takes these proofs under squash.
There is no executable normalization function argument.

An [arity raise](../pcuic/theories/Conversion/PCUICArityRaise.v) may
change the final universe of a product. The old product rule only
related the domains by a chain. That recovers relevance but cannot
recover multiplicity. The product rules of `Raise` and `SynRaise` now
require `eq_binder_annot`. The proof `raise_prod_annot` recovers that
agreement between the endpoints, including through intermediate chains.
The Template checker's [certified normalizer](../safechecker/theories/template-cumulativity-checker/PCUICCertifiedNormalComputation.v)
retains the grade in product, application and lambda forms.
[`raise_conversion`](../safechecker/theories/template-cumulativity-checker/PCUICRaiseConversion.v)
transports conversion in both directions along a raise for typed terms
with matching annotation erasures.

Two boolean checks use this comparator after static inference.

* [`check_graded_type_iff`](../safechecker/theories/pcuic-typechecker/PCUICGradedCheck.v)
  starts with a typing of `t` at `A` and typings of `A` and `B` at the
  **same sort**. It checks usage of `t` in mode `σ` and compares `A` with
  `B`. Acceptance is equivalent to `∥ graded_typing Σ Γ σ t B ∥`.
  Completeness uses `typing_unique` and `chain_conversion_at_sort`.
* [`check_graded_program_iff`](../safechecker/theories/pcuic-typechecker/PCUICGradedProgramCheck.v)
  additionally checks global usage for closed runtime inputs in a
  monomorphic environment. Acceptance is equivalent to
  `∥ graded_program env t B ∥`. For observable `B`,
  `check_graded_program_machine_soundness` gives squashed machine safety
  at every fuel budget. `check_graded_program_guarantee` gives the
  complete classification and preservation statement under squash.

The [regression tests](../safechecker/theories/pcuic-typechecker/PCUICGradedCheckTests.v)
construct the typing derivations. They separate renaming from changing
a grade, test the zero-use identity in both modes, rule out raising ω
to zero, and reject an otherwise valid program when a global definition
violates its usage contract.

## Template conversion and direct inference

[Template constants](../template/theories/Ast.v) carry `cst_mult`.
Translation from PCUIC preserves it. Quotation of ordinary Rocq terms
defaults to ω. The plugin refuses to silently discard a zero binder
when unquoting into Rocq. The [quotation tests](../template/theories/QuoteTests.v)
cover these boundaries.

[Template JSON](../export/FORMAT.md) carries binder and constant grades
in an optional `mult` field. Old input defaults to ω. Use the graded
reader for files with zero annotations, since older readers may ignore
the field. The [term](../export/theories/ExportJsonTerm.v) and
[environment](../export/theories/ExportJsonEnv.v) round-trip theorems
cover this representation. The test `graded_environment_roundtrip`
distinguishes changing a constant permission from changing the permission
on an internal lambda. Translation from ungraded Lean uses ω.

* [Template cumulativity](../safechecker/theories/template-cumulativity-checker/TemplateConversionCumulSound.v)
  proves soundness of accepted plans for translated, sorted types.
  [Certified completeness and totality](../safechecker/theories/template-cumulativity-checker/TemplateConversionSplitInferred.v)
  give a plan for a `Raise` derivation and a defined answer for sorted inputs,
  respectively. The comparison proofs track the binder keys of the
  argument telescope through substitution and universe instantiation.
  Local definitions do not consume an argument.
* The [direct checker](../safechecker/theories/template-typechecker/TemplateDirectCheck.v)
  checks relevance and grade before checking a lambda against an exposed
  product. `direct_check_lambda_grade_mismatch` proves rejection independently
  of the body and fallback computations. `infer_template_direct_sound`
  recovers a squashed PCUIC typing whose term and type translate to the
  input and output.
* [Guarded inference](../safechecker/theories/template-typechecker/TemplateDirectCheckEliminations.v)
  allows the upstream `template_adaptation` relation on the input, including
  cast removal. [Guarded completeness](../safechecker/theories/template-typechecker/TemplateDirectCheckCompleteness.v)
  starts with a PCUIC typing, runs on its translation and returns the
  translation of a sorted type that raises to the assigned type.
* [Environment soundness](../safechecker/theories/template-typechecker/TemplateDirectEnvCheck.v)
  gives a well-formed PCUIC environment whose translation is the checked
  environment, together with an adaptation of the raw input. Adaptation
  preserves constant grades, including during cast removal and primitive
  reconstruction. [Environment completeness](../safechecker/theories/template-typechecker/TemplateDirectEnvCheckCompleteness.v)
  accepts the translation of a well-formed environment unchanged, assuming
  well-formed retroknowledge and complete recursive and inductive checks.
  Both theorems use `direct_environment_resources`, including normalization
  and injectivity for well-formed environment extensions.
* The [public kernel environment check](../safechecker/theories/environment-checker/TemplateDirectKernelEnvironment.v)
  derives well-formedness under the uniform comparison positivity criterion.
  [Its completeness proof](../safechecker/theories/environment-checker/TemplateDirectKernelCompleteness.v)
  requires ordinary positivity, the direct kernel assumptions and guard
  correspondence. The [sealed variant](../safechecker/theories/environment-checker/TemplateSealedKernel.v)
  keeps a constant's grade when dropping its opaque body.
* [Locally nameless comparison](../safechecker/theories/template-typechecker/TemplateLNKernelConversion.v)
  checks grades even when reusing cached results. The theorem
  `run_cached_sorted_cumul_exact_from_typed_oracle_accessibility`
  gives a defined Boolean answer for quoted, sorted PCUIC types in a
  common context. The answer is true exactly when the squashed `Raise`
  judgement holds. This requires accessibility of the stopped oracle's
  calls on typed inputs in addition to the section hypotheses.
* [Sealed environment checking](../safechecker/theories/environment-checker/TemplateLNSealedKernel.v)
  proves `run_template_ln_sealed_kernel_environment_full_sound` under
  guard stability and the direct kernel environment certificate. It gives
  a well-formed PCUIC witness for the checked output and relates it to
  the full declarations before opaque bodies were removed.

These theorems retain the upstream certificates, including well-formedness,
normalization, injectivity, universe checks and the corresponding backend
contracts. The direct result is **static typing**. A squashed existence
proof cannot supply executable annotations to the PCUIC usage check.

The [extracted pipeline](../pipeline/Inputs.v) tests two definitions
of a constant function on natural numbers. Both products specify zero.
The checker accepts the zero lambda and rejects the ω lambda. The
[incremental tests](../pipeline/test_incremental_rocq.py) also verify
that both paths preserve the grade of the constant itself and reject
an unknown grade. The
[context evidence](../pipeline/context_evidence.ml) and
[weak-head result](../pipeline/whnf_memo.ml) caches include multiplicity
when matching declarations. These OCaml optimizations are outside the
Rocq proof. The default command-line mode implements static checking.

[Direct identity tests](../safechecker/theories/template-typechecker/TemplateDirectUsageTests.v)
pin down the difference using a type variable in a well-formed context.
For either binder grade, `direct_identity_inference` computes the translation
of the expected product and `identity_static` proves static graded typing.
For the same annotated identity and product, `identity_runtime` proves
runtime typing **if and only if the binder grade is ω**.

To see the boundary in the executable, start with the accepted
`graded_nat` fixture after running the pipeline tests. Replace the zero
constructor in the lambda body by the bound variable. Both the product
and the lambda still have grade zero. The batch and incremental static
checkers accept this identity. The runtime checker accepts the original
constant function and rejects the identity.

```python
import json, subprocess, tempfile

checker = "pipeline/checker.exe"
fixture = "pipeline/tests/graded_nat.ndjson"
subprocess.run([checker, "--runtime", fixture], check=True)
with open(fixture) as source:
    rows = [json.loads(line) for line in source]
body = next(row["lam"]["body"] for row in rows if "lam" in row)
with tempfile.NamedTemporaryFile(mode="w") as example:
    for row in rows:
        if row.get("ie") == body:
            assert "construct" in row
            row = {"ie": body, "bvar": 0}
        print(json.dumps(row), file=example)
    example.flush()
    for flags in ([], ["--incremental"]):
        subprocess.run([checker, "--sprop", *flags, example.name], check=True)
    rejection = subprocess.run([checker, "--runtime", example.name], capture_output=True)
    assert (rejection.returncode, rejection.stdout.strip()) == (1, b"REJECT")
```

## Raw runtime checking

Run `pipeline/checker.exe --runtime INPUT.ndjson` on a rocq4all export.
The checker validates the declarations in dependency order and treats
the **last declaration** as the program entry. It checks a reference to
that constant with an empty universe instance. A zero-grade constant or
an axiom can appear earlier, but neither can serve as a runtime entry.
The command checks the program without executing it. Use `--prop` for
Prop instead of the default SProp. This mode takes no output path.

* [Raw term inference](../safechecker/theories/template-typechecker/TemplateDirectGraded.v)
  reuses the direct checker's certificate, sort checking, dependent
  substitution, head exposure and conversion. It receives a raw term and
  context. It never asks for the input's PCUIC typing derivation.
  `direct_local_grade` recovers the grade of a well-formed local declaration
  after translation drops its sort. `runtime_apply_correct` reads the slot
  from the exposed product and substitutes the argument into the codomain
  in both modes. A static slot uses the original cumulative checker.
  A retained slot first requires runtime inference. When ordinary
  conversion fails, [sort checking](../safechecker/theories/template-typechecker/TemplateDirectGradedSort.v)
  permits a cumulative universe lift of the already checked payload.
  This path can insert `tUp`. It cannot insert a general `tUpA` on a function.
* [Static inference](../safechecker/theories/template-typechecker/TemplateDirectGradedStatic.v)
  calls the original direct checker and compares its checked view to
  the input, rejecting adaptations that change the syntax. Products stay
  explicit so guard checking can recover their binder spine.
* [Constructor checking](../safechecker/theories/template-typechecker/TemplateDirectGradedArguments.v)
  traverses the declaration in application order. `direct_graded_arguments_correct`
  proves graded context instantiation with the same arguments used for
  dependent substitution. Inductive indices are static. A constructor in
  SProp erases its entire spine. Other constructors use the grades of the
  parameters and fields in the declared telescope.
* [Dependent matches](../safechecker/theories/template-typechecker/TemplateDirectGradedCase.v)
  use the original case checker in static positions. For a computational
  result, the runtime checker requires a relevant inductive outside SProp.
  It checks the scrutinee and **all** branch bodies, even when a known
  constructor makes a branch unreachable. The return predicate and the
  explicit inversion indices are static. Parameters follow the grades of
  the inductive telescope. The same substitution continues into the
  indices. `direct_graded_case_correct` recovers one annotated case for
  typing and usage.
* [Mutual recursion](../safechecker/theories/template-typechecker/TemplateDirectGradedFix.v)
  reuses the direct recursive type, body and guard checks.
  `static_retains_slots` follows products through static inference to
  establish that the decreasing slot exists on the actual annotated
  type. Translation alone forgets lifts. Every retained fixpoint in
  a mutual block needs a retained decreasing argument. A runtime entry
  must select a retained member. `direct_graded_recursive_correct` also
  handles cofixpoints for a guard that certifies them. The standalone
  `infer_template_direct_runtime` interface supplies no recursion
  certificate and still rejects recursive blocks.
* [Projections](../safechecker/theories/template-typechecker/TemplateDirectGradedProjection.v)
  use the upstream projection checker in static positions. At runtime,
  `direct_projection_allowed_sound` relates the permission read from a
  raw constructor telescope to `runtime_projection` in PCUIC. Parameters
  count toward the slot number, while local definitions consume no slot.
  `direct_runtime_projection_correct` checks usage on the same record
  value whose type is exposed to determine the projection result.
* [Inductive blocks](../safechecker/theories/template-typechecker/TemplateDirectGradedBlock.v)
  pass the upstream staged arity and constructor checks and the
  syntactic positivity test. [Definedness](../safechecker/theories/template-typechecker/TemplateDirectGradedInductive.v)
  follows from `graded_inductive_total` for any total positivity test.
  `nested_inductive_sound` supplies the upstream formation result.
  `direct_graded_block_correct` requires exact equality of the checked
  and input blocks, including binder grades. `graded_block_fields_sound`
  derives the global usage obligation for blocks whose parameter, index
  and field contexts contain only assumptions. The argument traversal
  handles local definitions, but the declaration check still rejects them
  because their annotated values need separate usage evidence.
* [Environment checking](../safechecker/theories/template-typechecker/TemplateDirectGradedEnv.v)
  reconstructs one annotated declaration for both typing and usage.
  `direct_graded_environment_correct` derives `graded_wf`, including
  `check_globals`, from accepted raw declarations. The proof extends
  earlier usage results using `graded_wf_add`. The closed program
  theorem `check_template_graded_program_sound` does not take a separate
  proof that the input satisfies the global usage policy.
* [The export entry point](../safechecker/theories/pipeline/TemplateGradedExportPipeline.v)
  proves `run_graded_main_total` and `run_graded_main_sound`. With the
  `graded_kernel_certificate`, acceptance gives a successful
  parse and a squashed witness. Its PCUIC environment, program and type
  translate to the parsed declarations, selected entry and inferred type.
  The same witness satisfies `graded_program` and `program_guarantee`.
  This gives preservation at the result grade, plus safety at every fuel
  budget and convergence for computational results. Classification and
  the inferred type live in the proof. The executable returns a verdict.
  The OCaml shell and extraction remain trusted.
* [The kernel theorems](../safechecker/theories/pipeline/TemplateGradedKernel.v)
  `graded_kernel_sound` and `graded_kernel_total` keep the checker flags
  fixed and take the staged guard resources of the direct checker.
  [The concrete executable](../safechecker/theories/pipeline/TemplateGradedElimGuard.v)
  specializes these to **ElimGuard** and syntactic positivity, the pair
  used by the upstream eliminator model. `graded_elim_sound`,
  `graded_elim_total`, `graded_elim_canonicity` and the
  [fragment completeness theorem](#environment-and-executable) take
  `direct_kernel_assumptions` for that pair. These are injectivity,
  normalization and comparison for every well-formed environment.
  The guard laws, typed correspondence and absence of additional guard
  obligations come from upstream proofs. The normal Rocq importer's
  shape-only compatibility guard is never used for `--runtime`.
* [Canonicity for exported data](../safechecker/theories/pipeline/TemplateGradedCanonicity.v)
  uses the same staged guard resources. `graded_kernel_entry` recovers a graded
  typing of the actual entry constant. The inferred PCUIC type translates
  to the declared Template type at the empty universe instance. For an accepted
  export whose entry type has an inductive head, `graded_kernel_canonicity`
  looks up the block and member in the parsed environment. If the block
  is not cofinite and the member has a non-SProp sort, the proof yields a
  source reduction to a constructor and a fuel threshold. At or above
  that threshold the erased machine returns that constructor tag with exactly
  the retained arguments. The theorem needs no extra observability or
  source reduction premise. The witness is squashed.
* [Exported constructor observations](../safechecker/theories/pipeline/TemplateGradedObservation.v)
  identify the tag in the parsed constructor list. Under the same shape,
  finiteness and sort conditions, `graded_export_constructor` proves
  the machine masks the fields according to the exported parameter and
  field grades. For a member with no constructors, `graded_empty_rejected`
  proves the checker returns `CheckRejected`. This negative verdict
  requires no set-model assumptions, even when the environment contains
  axioms.
* [Set-model interpretation](../setmodel/theories/GradedCheckerConsistency.v)
  connects the executable to `Instances.syntactic_elim`. For an accepted
  input, `graded_export_model` recovers a single graded program in the
  parsed environment. Given empty retroknowledge, `only_supported` and
  semantically valid axioms for the reconstructed environment, it gives
  an environment model and semantic typing of that very entry. It also
  rules out a closed proof of every proposition and a closed inhabitant
  of any declared constructor-free inductive. The theorem is parameterized
  by the upstream set theory and choice operation. The checker does not
  decide those semantic conditions.

Runtime terms include variables, sorts, products, lambdas, lets, constants,
fully applied inductive types and constructors, projections, dependent
matches with explicit inversion indices, closed eliminators and flattened
application spines. If runtime inference rejects a lambda or an ordinary
application, [`retry_proof`](../safechecker/theories/template-typechecker/TemplateDirectGradedProof.v)
tries static inference on the term and then checks the sort of the
inferred type. This fallback succeeds only for `SProp`. The public
certificate tests cover both forms and reject the corresponding `Prop`
examples that use an erased variable computationally.

**Rejection can mean unsupported syntax.** ElimGuard compares the whole
closed recursive block with the generated dependent eliminator up to
binder names. Ordinary structural programs such as a hand-written
recursive addition can fail this test. Both ElimGuards reject cofixpoints.
Partial constructor applications, quotient registrations, registered
primitives and Lean imports remain outside this entry point. Contextual
metavariables require resolution before this final program check.

The [Rocq tests](../safechecker/theories/template-typechecker/TemplateDirectUsageTests.v)
exercise grade-sensitive identity, application and let checking with the
same direct certificate. The [extracted tests](../pipeline/test_graded_runtime.py)
construct closed exports with and without runtime access. The two argument fixtures
below differ only in the grade of the inner lambda. Both pass static
checking. The outer parameter has grade zero, so passing it to an erased
slot succeeds and passing it to a retained slot fails. The constructor
tests vary the field and caller grades independently. The dependent
`Box` example uses an erased type parameter to check a retained field.
The closed `erased_axiom` entry returns a constructor whose erased field
contains an axiom. Retaining this field causes rejection. In the projection
fixture, the parameter is erased and the field is retained. The tests
vary the record and field permissions independently.

The match tests vary the field and scrutinee independently, then make
a forbidden branch unreachable. In the indexed `nbox` example,
`forget : (0 n : nat) -> nbox n -> nat` uses `n` as the inversion index.
Returning it in the branch fails, as does replacing the index by zero.
A separate test accepts an identity over an empty data type and rejects
a program that returns an axiom of the same empty type.

[The recursive fixture](../pipeline/fixtures/qtt/nat_eliminator.ndjson)
defines dependent natural-number elimination and applies it to copy one.
The negative control replaces the zero method by a recursive call on
zero. It passes the ordinary Rocq compatibility check and fails ElimGuard.

The generated `sort_poly_sprop_record` fixture ends in an irrelevant
constant. It is rejected as a runtime entry. Keeping the entire export
and appending a relevant entry succeeds. The generated Type and Prop
record examples and `record_eta` pass directly. To include these examples,
pass `pipeline/tests` as the second argument to the test script after
`export_tests.exe` has generated that directory.

Run these commands from the repository root after building the pipeline.

```sh
python3 pipeline/test_graded_runtime.py ./pipeline/checker.exe
pipeline/checker.exe --runtime pipeline/fixtures/qtt/erased_argument.ndjson    # ACCEPT
pipeline/checker.exe --runtime pipeline/fixtures/qtt/retained_argument.ndjson  # REJECT (exit 1)
pipeline/checker.exe --runtime pipeline/fixtures/qtt/erased_field.ndjson       # ACCEPT
pipeline/checker.exe --runtime pipeline/fixtures/qtt/dependent_box.ndjson      # ACCEPT
pipeline/checker.exe --runtime pipeline/fixtures/qtt/erased_axiom.ndjson       # ACCEPT
pipeline/checker.exe --runtime pipeline/fixtures/qtt/record_projection.ndjson  # ACCEPT
pipeline/checker.exe --runtime pipeline/fixtures/qtt/nat_eliminator.ndjson     # ACCEPT
```

## Runtime completeness from terms to exports

[Guarded runtime inference](../safechecker/theories/template-typechecker/TemplateDirectGradedGuarded.v)
takes the original `direct_guarded_certificate` for the environment,
universe checker, guard and local context. It runs on raw Template terms.
`graded_guarded_domain` proves definedness.
`infer_template_direct_runtime_guarded_sound` reconstructs an annotated
graded term with exactly the accepted translation and inferred type.
These statements require guard soundness.

The reverse theorem `infer_template_direct_runtime_guarded_complete`
starts with a graded PCUIC typing at `A` and a successful
[`runtime_fragment`](../safechecker/theories/template-typechecker/TemplateDirectGradedComplete.v)
test on the annotated syntax. It proves acceptance of the translation
and returns a sorted type `T` satisfying upstream `Raise Σ Γ T A`.
It uses the upstream complete guard hypothesis as well. The fragment
test describes where completeness is proved. The checker never asks
its caller for this test or a typing derivation.

* [References](../safechecker/theories/template-typechecker/TemplateDirectGradedLeaves.v)
  have an exact acceptance equivalence for arbitrary raw variables and
  constants in a well-formed context. `reference_inversion` accounts for
  alternate annotated terms that translate to the same reference.
* [Static subterms](../safechecker/theories/template-typechecker/TemplateDirectGradedAgreement.v)
  have **no extra syntax restriction**. `typed_static_agreement` uses
  upstream `direct_cast_view_typed_erasure` to prove equality of the two
  computations on every typed translation. This covers annotations,
  indices, motives, erased arguments and erased definitions.
* [Proof-valued lambdas and applications](../safechecker/theories/template-typechecker/TemplateDirectGradedProofComplete.v)
  may discard subterms that fail runtime checking. `proof_surface_chain`
  proves that two typed interpretations of the same translated proof have
  convertible types. `proof_runtime_complete` covers success on the first
  attempt and on the static retry. A flattened application can retry only
  at the end of the spine. `computational_prefix` proves a computational
  result could never have needed that retry at an intermediate application.
* [Retained inputs](../safechecker/theories/template-typechecker/TemplateDirectGradedDomains.v)
  use conversion at proof types, inductive types and products ending in
  an inductive type or an application of a locally bound type family.
  For example, `Π (X : Type), X → X` and `Π (P : Nat → Type) (n : Nat), P n`
  pass the test. A variable bound inside the product is an assumption.
  An outer variable could be a local definition that unfolds to a sort.
  `raise_nonarity_chain` proves that a proper arity raise cannot end at
  a type recognized by this test. Type codes can also check cumulatively
  at sorts. `classify_retained` uses the assigned domain or annotations
  recovered from the input. References and constructors work at arbitrary
  assigned types.
* [Data arguments](../safechecker/theories/template-typechecker/TemplateDirectGradedDataComplete.v)
  include computed telescope lets. Projections use `direct_projection_allowed_eq`
  to recover field permissions. [Dependent cases](../safechecker/theories/template-typechecker/TemplateDirectGradedCaseComplete.v)
  use graded parameters followed by static indices. Branch bodies are
  checked in their instantiated contexts. The test `field_input` requires
  enough information in a retained field, parameter or branch body itself
  to justify checking against its expected type.
* [Recursive blocks](../safechecker/theories/template-typechecker/TemplateDirectGradedRecursion.v)
  reuse the upstream mutual guard theorem. The generic result covers
  fixpoints and cofixpoints with a complete guard for the chosen calculus.
  The executable's ElimGuard calculus excludes cofixpoints.

[Regression proofs](../safechecker/theories/template-typechecker/TemplateDirectGradedCompleteTests.v)
include a retained let, a flattened call whose erased argument would fail
runtime checking, and an `SProp` application whose beta reduct uses a
zero-grade variable.

### Environment and executable

[Program completeness](../safechecker/theories/template-typechecker/TemplateDirectGradedEnvComplete.v)
starts with `graded_program`, a translation of its environment, and
fragment membership for the environment and entry. The public theorem
`check_template_graded_program_complete` returns a sorted type raising
to the assigned type. [Usage strengthening](../pcuic/theories/Conversion/PCUICUsageStrengthening.v)
proves that adding declarations leaves usage unchanged for a term
already typed in the smaller environment. This recovers each definition's
usage check in its own prefix from `check_globals` on the complete program.

The environment fragment excludes quotient constants and registered
primitive constants. Retained definitions must pass the term and
retained-input tests. Inductive blocks require the PCUIC syntactic
positivity certificate and assumption-only parameter, index and field
contexts. The proof uses the original nested inductive checker and its
positivity completeness theorem.

[Export completeness](../safechecker/theories/pipeline/TemplateGradedCompleteness.v)
specializes the result to the concrete ElimGuard and syntactic positivity
instances under `direct_kernel_assumptions`. Given a successful parse
of the translated environment and a selected constant with the empty
universe instance, `graded_elim_complete` proves that the executable
entry returns `CheckAccepted source` for a graded program in the fragment.
`graded_elim_accepts_definition` derives the entry typing from the declared
runtime definition, its valid universe instance and graded well-formedness.

These are sufficient conditions. A retained function requiring an arity
lift or an input whose type only reduces to an inductive head can fall
outside the theorem. A failed fragment test alone says nothing about
the verdict. Soundness covers every accepted input. The export theorem
starts after parsing and leaves extraction and the OCaml shell trusted.

## Runtime soundness

[`graded_program_guarantee`](../pcuic/theories/Conversion/PCUICResultSafety.v)
covers every closed `graded_program`. Both the typed checker and the raw
export checker carry this guarantee through to their acceptance proofs.
It gives a unique grade for the assigned result type, graded typing at
that grade and preservation along every PCUIC weak-head reduction.
For computational results it also gives safety at every fuel budget and
convergence at the exact length of a source reduction to a value. Mutual
recursion and corecursion are allowed.

[`classify_result`](../pcuic/theories/Conversion/PCUICResultClassification.v)
uses upstream normalization to distinguish two cases.

* **Static** (`MZero`) covers proofs whose type lives in `SProp`, and
  type codes whose assigned type is related to a sort by a PCUIC chain
  of conversions and arity lifts.
* **Observable** (`MMany`) means the assigned type lives in a non-`SProp`
  sort and none of its inhabitants can also be typed at a sort.
  [`observable_from_head`](../pcuic/theories/Conversion/PCUICRuntimeObservation.v)
  covers well-sorted products and inductive applications outside `SProp`.
  Classification also handles neutral type variables and types that
  reduce to a computational head. The original assigned type is preserved.

The proofs use the upstream positivity and guard interfaces, ordinary
well-formedness, global usage checking, `DeepNormalizationIn` and
`DeepTypeCtorInjStatement`. Even finite-step machine safety uses these
hypotheses. The theorem covering both grades also takes
`DeclarativeNeutralInjectivity` for upstream computational reduction
soundness in the static case.

| Question | Result |
| --- | --- |
| Can a closed program get stuck after a PCUIC step? | [`observed_safety`](../pcuic/theories/Conversion/PCUICRecursiveSafety.v) proves progress and graded preservation after any finite PCUIC weak-head reduction at an observable type. |
| Can the erased machine take a different step? | [`simulate_observed_step`](../pcuic/theories/Conversion/PCUICRuntimeSimulation.v) maps each source step to one machine step. [`machine_reflection`](../pcuic/theories/Conversion/PCUICRecursiveSoundness.v) recovers a typed PCUIC step from each machine step. |
| Does execution finish? | `machine_convergence` gives a fuel threshold and a source value. All larger budgets return its erasure. The proof uses the normalization hypothesis. |
| Which data does it return? | `machine_canonicity` gives the same constructor tag and erased field vector for a computational inductive whose block is not cofinite. A cofixpoint can be a suspended value. |
| Can changing a zero-use input change execution? | `machine_zero_input` proves identical target states at every budget for two statically typed inputs, with safety at both substituted result types. Those types may differ. |
| What happens to metavariables? | [`resolved_program_guarantee`](../pcuic/theories/Conversion/PCUICResolvedSafety.v) derives the same closed guarantee from a typed body and local hole obligations. For arbitrary raw syntax, `resolved_machine_soundness` requires kernel typing after resolution. |

[`constructor_noninterference`](../pcuic/theories/Conversion/PCUICRuntimeNoninterference.v)
compares two executions of the same open program after substitution of
two well-typed, usage-checked argument vectors. Only retained positions
must agree after erasure. If both instantiated result types are observable
and both source executions reach constructors, the inductive names and
constructor indices coincide, and the erased field vectors are equal.
The original types and universe instances may differ.

The [proof of progress](../pcuic/theories/Conversion/PCUICRuntimeCertificate.v)
reads an upstream normalization certificate and reconstructs a computational
trace. [Observation lemmas](../pcuic/theories/Conversion/PCUICRuntimeObservation.v)
propagate the result-type condition into function positions, scrutinees
and decreasing arguments. [Value classification](../pcuic/theories/Conversion/PCUICRuntimeValues.v)
excludes stuck neutral terms except a fixpoint that still awaits its
decreasing argument. Such a partial application cannot have an inductive
result.

### Open programs

[`open_progress`](../pcuic/theories/Conversion/PCUICOpenSoundness.v)
allows weak-head normal forms blocked on local variables. With
`check_lets` for the local context, the machine uses `compile_locals`
to retain the bodies of computational definitions. Lookup lifts a body
past newer entries, including erased slots. Closed execution uses an
empty local table.

For an observable result, `simulate_open_trace` follows any source trace.
`reflect_open_steps` recovers a source trace of exactly the requested
length whenever `advance` succeeds. `reflect_open_stop` recovers a
source weak-head normal form when the machine stops. These proofs count
transitions even when the erased syntax is unchanged.

`match_open_trace` compares prefixes across two environments whose
compiled globals, locals and input code agree. For two complete source
runs, `open_noninterference` gives equal erased results and identical
weak-head step counts. Neither running time nor allocation is measured.

## What runs after erasure

The [machine](../pcuic/theories/Conversion/PCUICRuntimeMachine.v) evaluates
`run_code (compile_globals Σ) fuel (erase_runtime Σ t)`. The abbreviation
`execute Σ fuel t` includes compilation. The target uses PCUIC term
constructors as untyped syntax and keeps a closed inert marker in dropped
slots. This preserves de Bruijn indices, arities and field offsets.
Types, universe instances and zero-use payloads are discarded. This is
weak-head evaluation. A constructor can still contain unevaluated fields.

* [Erasure](../pcuic/theories/Conversion/PCUICRuntimeErasure.v) commutes
  with lifting and parallel substitution. The target vector need only
  agree at retained positions. `zero_irrelevance` works for arbitrary
  replacements under a usage-checked binder without type or normalization
  assumptions.
* [Global compilation](../pcuic/theories/Conversion/PCUICRuntimeGlobals.v)
  produces a table of runtime bodies and erased constructor telescopes.
  The machine has no access to source declarations. [Matches](../pcuic/theories/Conversion/PCUICRuntimeCases.v)
  use the predicate's parameters for computed lets and the constructor's
  fields for explicit arguments. Projections preserve field offsets.
* [Mutual blocks](../pcuic/theories/Conversion/PCUICRuntimeFix.v) retain
  recursive indices and guard positions. The machine reduces the decreasing
  argument until it exposes a constructor and forces cofixpoints under
  projection.

The [runtime tests](../pcuic/theories/Conversion/PCUICRuntimeTests.v)
include a countdown that reaches zero in nine steps, guard evaluation,
cofixpoint forcing, field selection, a parameter-dependent branch let,
and pairs of erased and retained payloads. These are direct machine tests.
`MachineTests.checked_run` separately applies the soundness theorem to a
constant with a proved PCUIC typing derivation and well-formed signature.

## Graded weak-head preservation

[`classify_preservation`](../pcuic/theories/Conversion/PCUICResultSafety.v)
works in open contexts. Given `graded_typing Σ Γ σ t T`, it chooses
the result grade `ρ` before reduction and preserves the effective mode
`σ · ρ`, the assigned type `T` and conversion at `T`. Every finite
upstream `whred` trace is covered. In particular, an observable result
keeps the original mode. [`open_preservation`](../pcuic/theories/Conversion/PCUICOpenPreservation.v)
derives the trace check for the caller's exact reduction in runtime mode.

**Why the effective mode matters.** The [proof beta counterexample](../pcuic/theories/Conversion/PCUICResultTests.v)
shows that preserving `MMany` unconditionally would be false. A
proof-valued beta redex can expose a zero-use variable in one ordinary
PCUIC step. The source passes runtime usage. The reduct has static
typing and fails runtime usage.

**Sort lifts preserve usage.** Template drops `tUp` nodes, so inserting
a reflexive lift around a zero-use type variable must leave its usage
unchanged. The regression `sort_lift_cannot_hide_zero_use` checks this
on a typed redex. [`graded_up`](../pcuic/theories/Conversion/PCUICUsageReduction.v)
lifts a type code at its original mode. `graded_up_refl`, `graded_up_up`
and `graded_up_prod` preserve the assigned type and mode through the
three head contractions. The static judgment still permits dependencies
on erased variables.

The underlying [PCUICGradedReduction.v](../pcuic/theories/Conversion/PCUICGradedReduction.v)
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
and literal steps. At observable types `open_paths` proves that every
runtime trace passes. Static preservation uses the upstream theorem directly.

## Closed core safety and evaluation

**`core_safety` covers every finite PCUIC weak-head reduction from a
checked closed core program.** This alternative theorem also covers
results outside the observable types, including type codes.
At the endpoint the term still has its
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
  [`run_code_exact`](../pcuic/theories/Conversion/PCUICRuntimeSimulation.v)
  proves that erasing its result agrees with running erased code at the
  same fuel budget.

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
declared slot. [`fix_actual_retained`](../pcuic/theories/Conversion/PCUICRuntimeSpine.v)
derives retention at the application node from the checked block and
ordinary typing. It follows the product telescope through conversion and
substitution of preceding arguments.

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

[Store stability](../pcuic/theories/Typing/PCUICEvarStability.v)
covers extensions by declarations and assignments. Successful graded
resolution keeps its result. A prepared candidate stays ready while its
key remains unassigned. `solve_commutes` proves that two independently
ready, typed assignments at distinct keys can be installed in either
order. The resulting stores agree pointwise and produce the same
resolution answer, including failure.

[`resolve_telescope`](../pcuic/theories/Typing/PCUICEvarSubstitution.v)
starts with a ground graded body in a dependent telescope. At each
position, `hole_spine` supplies a ground argument or a contextual
occurrence with checked expanded arguments. Local definitions must
expand to the prescribed body. With a valid store, a well-formed caller
and the executable open usage check, the theorem proves that resolution
succeeds and derives graded typing at the substituted result type. It
requires no kernel typing premise for the expanded body. For arbitrary
raw terms outside this construction, `resolve_graded_typing` still needs
kernel typing of the output.

[`resolved_noninterference`](../pcuic/theories/Conversion/PCUICResolvedSafety.v)
compares two stores for the same raw instantiation. If the expanded
arguments agree after erasure at retained positions and both results
are observable, complete weak-head executions of the resolver outputs
have equal lengths and equal erased results.

[PCUICEvarTests.v](../pcuic/theories/Typing/PCUICEvarTests.v) contains 22
examples including a dependent typing derivation, nested occurrences,
capture avoidance, blocked dependencies, an occurs check inside a type
annotation and rejection of static-to-runtime promotion. The
`nested_under_binder` test uses the telescope theorem to keep a reference
to the outer variable beneath a new lambda.

## Proofs and assumptions

| Result | What Rocq checks |
| --- | --- |
| [Usage under binders](../pcuic/theories/Typing/PCUICUsage.v) | Lifting past an arbitrary prefix and capture-avoiding single substitution preserve the check. The argument is checked at the ambient mode multiplied by the binder's effective grade. |
| [Typed rules](../pcuic/theories/Typing/PCUICUsageTyping.v) | Variable, lambda, application and let rules, typed weakening, substitution under a dependent context extension, substitution at index zero and let substitution reuse PCUIC's structural theorems. |
| [Global rules](../pcuic/theories/Typing/PCUICGlobalTyping.v) | Graded constant, inductive, constructor and projection rules. `graded_constructor_inv` recovers a graded argument derivation at an arbitrary assigned type. `graded_constructor_substitution` relates the check to PCUIC's full typed telescope substitution, including computed lets. |
| [Global weakening](../pcuic/theories/Typing/PCUICGlobalWeakening.v) | `graded_weakening_env` transports typing across well-formed extensions. `graded_wf_add` requires ordinary well-formedness of the extended environment and a usage check of the new declaration there. Earlier declarations retain their permissions. |
| [Open terms](../pcuic/theories/Typing/PCUICEvars.v) | Open usage is stable under lifting and substitution. `graded_parallel` handles full telescopes. `assigned_evar` proves the instantiated solution has its occurrence type. `fill_head_lift` and `fill_head_subst` prove capture avoidance. |
| [Whole-term resolution](../pcuic/theories/Typing/PCUICEvars.v) | For a valid solution store, `resolve_graded_usage` proves successful resolution preserves usage and leaves no holes or free names. `resolve_graded_typing` combines this with ordinary kernel typing of the output. |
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
  occur freely in static positions. Sort lifts preserve the mode of the
  surrounding code. Primitives and arity lifts still fail in computational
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
* Preservation covers upstream weak-head reduction at the effective
  grade. Arbitrary strong reduction under binders and full equivalence
  for the raw checker remain open. Machine safety concerns observable
  results. The separate core evaluator restricts syntax. Conversion
  erases annotations for a different purpose from runtime erasure.
* The typed usage checks still require PCUIC derivations. The default
  static checker enforces grade agreement in conversion. Use the separate
  `--runtime` path for usage checking in the supported fragment. The set-model
  build below excludes the historical `Legacy` tree and its test suites.

## Inherited Rocq and Lean constructs not targeted by QTT

Because this branch threads `{0, ω}` through `Rocq4All`'s shared AST,
conversion relation and checkers rather than defining a separate QTT
kernel syntax, several Rocq- or Lean-specific constructs that a standalone
QTT language would omit still appear in the proofs. Each construct is
either handled in the PCUIC metatheory (because existing typing or
reduction rules can produce or traverse it) or fenced off at the
`--runtime` boundary so upstream static builds remain intact.

| Inherited construct | Origin | Treatment in PCUIC & erasure proofs | Treatment in `checker.exe --runtime` |
| --- | --- | --- | --- |
| Inline `let` definitions (`vdef`) inside `Inductive` / `Record` telescopes | Rocq records and constructors with computed fields (absent in Lean) | Handled in [`check_lets`](../pcuic/theories/Typing/PCUICGlobalUsage.v), [`PCUICUsageIota.v`](../pcuic/theories/Conversion/PCUICUsageIota.v) and [`PCUICRuntimeCases.v`](../pcuic/theories/Conversion/PCUICRuntimeCases.v); forces `runtime_usage` on `tCase` to check `p.(pparams)` because iota reduction recomputes branch `let` fields from the match predicate's parameters rather than the constructor's stored arguments | Fenced off at declaration checking: [`graded_block_fields`](../safechecker/theories/template-typechecker/TemplateDirectGradedBlock.v) requires assumption-only parameter, index and constructor telescopes |
| Coinductive blocks and `tCoFix` corecursion | Rocq `CoInductive` / `cofix` (absent in Lean and upstream `setmodel`) | Handled through [`PCUICUsageFix.v`](../pcuic/theories/Conversion/PCUICUsageFix.v), weak-head preservation, and projection-forced unfolding (`force_cofix` in [`PCUICRuntimeMachine.v`](../pcuic/theories/Conversion/PCUICRuntimeMachine.v)) | Rejected by `ElimGuard` ([`TemplateGradedElimGuard.v`](../safechecker/theories/pipeline/TemplateGradedElimGuard.v)) |
| Explicit Tarski universe and arity lifts (`tUp`, `tUpA`) and inductive variance | Rocq universe cumulativity (absent in non-cumulative kernels) | `tUp` is transparent to `runtime_usage` and preserved across `conv_up_refl`, `conv_up_up` and `conv_up_prod` ([`PCUICUsageReduction.v`](../pcuic/theories/Conversion/PCUICUsageReduction.v)) because `Template` erases `tUp`, so ignoring lifted payloads would smuggle `@0` variables; [`PCUICArityRaise.v`](../pcuic/theories/Conversion/PCUICArityRaise.v) enforces `eq_binder_annot` across `Raise`. `tUpA` fails closed in `@ω` positions | `tUp` sort cumulativity is recovered on retained type codes ([`TemplateDirectGradedSort.v`](../safechecker/theories/template-typechecker/TemplateDirectGradedSort.v)); computational `tUpA` lifts are rejected |
| Dual propositional sorts (`Prop` vs `SProp`) and relevance flags | Rocq's split between proof-relevant impredicative `Prop` and definitional-irrelevance `SProp` | Because PCUIC shares `Relevant` between `Prop` and `Type` and reserves `Irrelevant` for `SProp`, automatic sort-based erasure applies only to `SProp` (requiring the `result_grade` effective-mode split in [`PCUICResultSafety.v`](../pcuic/theories/Conversion/PCUICResultSafety.v)), while `Prop` binders follow explicit `MZero` / `MMany` grades | Same rule, plus [`retry_proof`](../safechecker/theories/template-typechecker/TemplateDirectGradedProof.v) static fallback for `SProp`-valued lambdas and calls |
| Kernel `tEvar` holes and `tVar` named section variables | Rocq interactive proofs and `Section` quoting | Bare `tEvar` and `tVar` fail closed (`false`) in `runtime_usage`; [`PCUICEvars.v`](../pcuic/theories/Typing/PCUICEvars.v) separately models a grade-checked hole store prior to kernel checking | Rejected unless already resolved before export |
| Raw `Ast.tCast` wrappers and `template_adaptation` syntax rewrites | Rocq `vm_compute` / `native_compute` cast nodes and partial-constructor adaptation | Absent from annotated PCUIC; lives in the `Template` static bridge | Syntax-changing adaptations are rejected in [`TemplateDirectGradedStatic.v`](../safechecker/theories/template-typechecker/TemplateDirectGradedStatic.v) and `@ω` runtime inference so checked terms match runtime guard slots |
| Hardware primitives (`tPrim`, retroknowledge), Lean quotients (`cst_quot`) and kernel literals (`tNat`, `tStr`) | Rocq `int63`/`float`/`string`/`array` and Lean `Quot` / literal nodes | Retained in static typing and conversion with `cst_mult` metadata; fail closed (`false`) in `@ω` `runtime_usage` | Excluded from `--runtime` and `environment_fragment` |

A standalone QTT compiler targeting `--runtime` as an external reference
verifier can omit all seven constructs above — sticking to assumption-only
inductives, explicit `@0` / `@ω` binder and constant grades (with or
without `SProp`), saturated constructors, eliminator recursion, and
resolved closed terms.

## Reproduce

Tested with Rocq 9.4+alpha and OCaml 4.14.2. From the repository root,
with the project's opam environment installed, run the following commands.

```sh
eval "$(opam env)"
./configure.sh local
make -C utils -j6
make -C common -j6
make -C pcuic -j7
export OCAMLPATH="$PWD/template:${OCAMLPATH:-}"
make -C template -j5
make -C export -j5
make -C safechecker -j6
make -C pipeline -j4 test
make -C setmodel Makefile.rocq
(cd setmodel && make -f Makefile.rocq -j5 \
  $(find theories -name '*.v' ! -path 'theories/Legacy/*' | sed 's/\.v$/.vo/'))
```

These are normal `.vo` targets with proof checking enabled. They cover
the full Template and export builds, all 528 safechecker modules and
115 current set-model modules, including `CheckerConsistency`, `Assumptions` and
`SetModelInstantiation`. The pipeline suite runs its optional external
Lean reader test only if a separate `lean4export` checkout is available.
That test was skipped here. The full pipeline suite passed with
`--runtime` enabled. The runtime tests passed for
85 standalone cases, 25 more cases using the generated corpus and four
conflicting options. All 449 streaming
cases matched the reference verdict, diagnostics and output. All 130
Rocq cases passed the batch and incremental checks, including exact
output agreement and replay of accepted outputs. The incremental verdict
suite also matched all 194 cases.

The following modules also passed independent kernel checking.

```sh
cd safechecker
rocq check -silent $(grep '^-R' _RocqProject) \
  -norec MetaRocq.SafeChecker.TemplateDirectCheck \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedLeaves \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedSort \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedDomains \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedRecursion \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedCaseComplete \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedProofComplete \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedEnvComplete \
  -norec MetaRocq.SafeChecker.TemplateGradedCompleteness \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedAgreement \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedDataComplete \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedComplete \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedGuarded \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedCompleteTests \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedProof \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedCase \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedFix \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedInductive \
  -norec MetaRocq.SafeChecker.TemplateGradedElimGuard \
  -norec MetaRocq.SafeChecker.TemplateGradedObservation \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedProjection \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedStatic \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedArguments \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedBlock \
  -norec MetaRocq.SafeChecker.TemplateDirectGraded \
  -norec MetaRocq.SafeChecker.TemplateDirectUsageTests \
  -norec MetaRocq.SafeChecker.TemplateDirectGradedEnv \
  -norec MetaRocq.SafeChecker.TemplateGradedExportPipeline \
  -norec MetaRocq.SafeChecker.TemplateGradedKernel \
  -norec MetaRocq.SafeChecker.TemplateGradedCanonicity
cd ../setmodel
rocq check -silent $(grep '^-R' _RocqProject) \
  -norec MetaRocq.SetModel.GradedCheckerConsistency
```

Additional `rocq check -norec` runs passed for the 24 typed-checker
modules, the 11 modules in the Template cumulativity group through
`PCUICRaiseConversion`, and
`PCUICArityRaise` and `PCUICRaiseJoin`. The following nine queries
reported only primitive integer, string and float modules and their
specifications. Run them with the load paths from `safechecker/_RocqProject`.

```coq
From MetaRocq.PCUIC.Conversion Require Import PCUICArityRaise PCUICRaiseJoin.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete PCUICGradedCheck PCUICGradedProgramCheck.
Print Assumptions raise_prod_annot.
Print Assumptions raise_join_prods.
Print Assumptions isconv_term_view_iff.
Print Assumptions isconv_term_view_rejection_iff.
Print Assumptions isconv_template_view_iff.
Print Assumptions check_graded_type_iff.
Print Assumptions check_graded_program_iff.
Print Assumptions check_graded_program_machine_soundness.
Print Assumptions check_graded_program_guarantee.
```

For the PCUIC modules below, use both `Check` and `Print Assumptions`
to distinguish theorem parameters from global assumptions.

```coq
From MetaRocq.PCUIC Require Import PCUICUsageTyping PCUICUsageReduction PCUICUsageTests.
From MetaRocq.PCUIC Require Import PCUICEvars PCUICEvarTests.
Check conv_product_mult.
Check graded_beta.
Print Assumptions conv_product_mult.
Print Assumptions graded_beta.
Print Assumptions graded_zeta.
Print Assumptions graded_up.
Print Assumptions graded_up_refl.
Print Assumptions graded_up_up.
Print Assumptions graded_up_prod.
From MetaRocq.PCUIC Require Import PCUICResultTests.
Print Assumptions ResultTests.sort_lift_cannot_hide_zero_use.
Print Assumptions ResultTests.proof_beta_loses_runtime_usage.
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
From MetaRocq.PCUIC Require Import PCUICUsageIota PCUICUsageIotaTests PCUICUsageStrengthening.
Print Assumptions runtime_usage_strengthening.
Print Assumptions constant_usage_strengthening.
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
From MetaRocq.PCUIC Require Import
  PCUICRuntimeErasure PCUICRuntimeGlobals PCUICRuntimeCases
  PCUICRuntimeMachine PCUICRuntimeFix PCUICRuntimeSpine
  PCUICRuntimeObservation PCUICRuntimeCertificate PCUICRuntimeValues
  PCUICRecursiveSafety PCUICRuntimeSimulation PCUICRuntimeSoundness
  PCUICRecursiveSoundness PCUICRuntimeTests.
Check erase_parallel.
Check zero_irrelevance.
Check observed_safety.
Check observed_canonicity.
Check machine_soundness.
Check machine_convergence.
Check machine_canonicity.
Check graded_program_machine_soundness.
Check resolved_machine_soundness.
Check machine_zero_input.
Print Assumptions erase_lift.
Print Assumptions erase_instance.
Print Assumptions erase_parallel.
Print Assumptions zero_irrelevance.
Print Assumptions compile_context_subst.
Print Assumptions compiled_constant.
Print Assumptions erase_iota.
Print Assumptions erase_projection.
Print Assumptions erase_unfold_fix.
Print Assumptions erase_unfold_cofix.
Print Assumptions fix_actual_retained.
Print Assumptions observe_guard.
Print Assumptions read_certificate.
Print Assumptions observed_reduction.
Print Assumptions classify_certificate.
Print Assumptions observed_progress.
Print Assumptions observed_preservation.
Print Assumptions observed_safety.
Print Assumptions observed_canonicity.
Print Assumptions code_step_exact.
Print Assumptions run_code_exact.
Print Assumptions runtime_soundness.
Print Assumptions zero_noninterference.
Print Assumptions simulate_observed_step.
Print Assumptions machine_reflection.
Print Assumptions machine_trace.
Print Assumptions machine_soundness.
Print Assumptions machine_convergence.
Print Assumptions machine_canonicity.
Print Assumptions graded_program_machine_soundness.
Print Assumptions resolved_machine_soundness.
Print Assumptions machine_zero_input.
Print Assumptions MachineTests.checked_run.
From MetaRocq.PCUIC Require Import PCUICRuntimeNoninterference.
Check constructor_noninterference.
Print Assumptions erase_same_inputs.
Print Assumptions result_noninterference.
Print Assumptions constructor_noninterference.
From MetaRocq.PCUIC Require Import PCUICEvarStability PCUICEvarSubstitution PCUICEvarTests
  PCUICOpenPreservation PCUICOpenSoundness PCUICResultClassification PCUICResultSafety
  PCUICResolvedSafety PCUICRuntimeSimulation.
Print Assumptions resolve_graded_stable.
Print Assumptions prepare_stable.
Print Assumptions solve_commutes.
Print Assumptions resolve_subst.
Print Assumptions resolve_telescope.
Print Assumptions EvarTests.nested_under_binder.
Print Assumptions open_preservation.
Print Assumptions simulate_open_trace.
Print Assumptions reflect_open_steps.
Print Assumptions reflect_open_stop.
Print Assumptions open_convergence.
Print Assumptions match_open_trace.
Print Assumptions open_noninterference.
Print Assumptions classify_result.
Print Assumptions result_grade_unique.
Print Assumptions result_preservation.
Print Assumptions classify_preservation.
Print Assumptions graded_program_guarantee.
Print Assumptions resolved_program_guarantee.
Print Assumptions resolved_noninterference.
```

On this build the 151 assumption queries above reported only Rocq's
primitive integer, string and float modules and their specifications.
The type signatures still contain the explicit hypotheses described above.
An additional kernel recheck of the 45 new modules can be run from
`pcuic/` after the build. The `-norec` options use already compiled
dependencies without recursively rechecking them.

```sh
rocq check -silent $(grep '^-R' _RocqProject) \
  -norec MetaRocq.PCUIC.Typing.PCUICEvarStability \
  -norec MetaRocq.PCUIC.Typing.PCUICEvarSubstitution \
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
  -norec MetaRocq.PCUIC.Conversion.PCUICOpenNormal \
  -norec MetaRocq.PCUIC.Conversion.PCUICOpenPreservation \
  -norec MetaRocq.PCUIC.Conversion.PCUICOpenSoundness \
  -norec MetaRocq.PCUIC.Conversion.PCUICResolvedSafety \
  -norec MetaRocq.PCUIC.Conversion.PCUICResultClassification \
  -norec MetaRocq.PCUIC.Conversion.PCUICResultSafety \
  -norec MetaRocq.PCUIC.Conversion.PCUICResultTests \
  -norec MetaRocq.PCUIC.Conversion.PCUICUsageStrengthening \
  -norec MetaRocq.PCUIC.Conversion.PCUICUsageIota \
  -norec MetaRocq.PCUIC.Conversion.PCUICUsageIotaTests \
  -norec MetaRocq.PCUIC.Conversion.PCUICUsageFix \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedReduction \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedReductionTests \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedProgress \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedSafety \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedEval \
  -norec MetaRocq.PCUIC.Conversion.PCUICGradedSafetyTests \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeErasure \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeGlobals \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeCases \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeMachine \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeFix \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeSpine \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeObservation \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeCertificate \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeValues \
  -norec MetaRocq.PCUIC.Conversion.PCUICRecursiveSafety \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeSimulation \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeSoundness \
  -norec MetaRocq.PCUIC.Conversion.PCUICRecursiveSoundness \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeNoninterference \
  -norec MetaRocq.PCUIC.Conversion.PCUICRuntimeTests \
  -norec MetaRocq.PCUIC.Conversion.PCUICUsageReduction
```

For Template I also checked the comparison, split comparison, direct
inference, declaration, direct environment, public kernel environment
and locally nameless conversion proofs with `rocq check -norec`. The
direct identity tests, locally nameless conversion tests, locally nameless
inference, sealed kernel and incremental Lean pipeline also passed. The same check passed for
`Consistency`, `CheckerConsistency`, `PCUICFixElimGuardSemanticsCorrect`
and `SetModelInstantiation` in the set model.

The proofs for identity typing, block usage and projection permissions
report only primitive types.

```coq
From MetaRocq.SafeChecker Require Import TemplateDirectUsageTests
  TemplateDirectGradedBlock TemplateDirectGradedProjection TemplateDirectGradedDomains
  TemplateDirectGradedRecursion.
Print Assumptions raise_data_chain.
Print Assumptions raise_nonarity_chain.
Print Assumptions direct_rec_guards_complete.
Print Assumptions direct_projection_allowed_sound.
Print Assumptions direct_projection_allowed_eq.
Print Assumptions graded_block_fields_sound.
Print Assumptions identity_static.
Print Assumptions identity_runtime.
```

The following queries additionally report
`ProofIrrelevance.proof_irrelevance`. The existing
[partial computations](../utils/partial/Partial.v) and
[partial fixpoints](../utils/partial/PFix.v) use that axiom to identify
proofs of definedness. This is a metatheoretic assumption in Rocq.

```coq
From MetaRocq.SafeChecker Require Import TemplateConversionCumulSound
  TemplateConversionSplitInferred TemplateDirectCheck
  TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectGradedProof
  TemplateDirectEnvCheck TemplateDirectEnvCheckCompleteness
  TemplateDirectUsageTests TemplateLNKernelConversion TemplateLNSealedKernel.
From MetaRocq.SafeChecker Require Import TemplateDirectGradedLeaves
  TemplateDirectGradedAgreement TemplateDirectGradedDataComplete
  TemplateDirectGradedComplete TemplateDirectGradedGuarded.
Print Assumptions retry_proof_correct.
Print Assumptions reference_iff.
From MetaRocq.SafeChecker Require Import TemplateDirectGradedSort
  TemplateDirectGradedDomains TemplateDirectGradedRecursion TemplateDirectGradedCaseComplete
  TemplateDirectGradedProofComplete TemplateDirectGradedEnvComplete TemplateGradedCompleteness.
Print Assumptions graded_static_complete.
Print Assumptions proof_runtime_complete.
Print Assumptions check_runtime_sort_correct.
Print Assumptions graded_case_accepts.
Print Assumptions direct_graded_constant_complete.
Print Assumptions direct_graded_block_complete.
Print Assumptions direct_graded_environment_complete.
Print Assumptions check_template_graded_program_complete.
Print Assumptions graded_elim_complete.
Print Assumptions graded_elim_accepts_definition.
Print Assumptions graded_arguments_complete.
Print Assumptions graded_constructor_complete.
Print Assumptions runtime_fragment_complete.
Print Assumptions infer_template_direct_runtime_guarded_sound.
Print Assumptions infer_template_direct_runtime_guarded_complete.
Print Assumptions direct_identity_inference.
Print Assumptions run_template_ln_sealed_kernel_environment_full_sound.
Print Assumptions template_cumul_sound.
Print Assumptions template_cumul_policy_sound.
Print Assumptions template_cumul_certified_complete.
Print Assumptions template_cumul_certified_total.
Print Assumptions direct_check_lambda_grade_mismatch.
Print Assumptions infer_template_direct_sound.
Print Assumptions infer_template_direct_guarded_sound.
Print Assumptions infer_template_direct_guarded_complete.
Print Assumptions check_template_direct_environment_sound.
Print Assumptions check_template_direct_environment_complete.
Print Assumptions TemplateLNKernelConversion.run_cached_sorted_cumul_exact_from_typed_oracle_accessibility.

From MetaRocq.SafeChecker Require Import TemplateDirectGradedStatic
  TemplateDirectGradedArguments TemplateDirectGradedProjection
  TemplateDirectGradedCase TemplateDirectGradedFix TemplateDirectGradedInductive
  TemplateDirectGraded TemplateDirectGradedEnv TemplateGradedElimGuard
  TemplateGradedExportPipeline TemplateGradedKernel TemplateGradedCanonicity TemplateGradedObservation.
Print Assumptions direct_graded_static_correct.
Print Assumptions direct_graded_data_correct.
Print Assumptions direct_runtime_projection_correct.
Print Assumptions direct_graded_case_correct.
Print Assumptions direct_graded_recursive_correct.
Print Assumptions graded_inductive_total.
Print Assumptions direct_graded_block_correct.
Print Assumptions infer_template_direct_runtime_sound.
Print Assumptions infer_template_direct_runtime_machine_sound.
Print Assumptions check_template_graded_program_sound.
Print Assumptions run_graded_main_sound.
Print Assumptions run_graded_main_total.
Print Assumptions graded_kernel_sound.
Print Assumptions graded_kernel_total.
Print Assumptions graded_kernel_entry.
Print Assumptions graded_kernel_canonicity.
Print Assumptions graded_elim_sound.
Print Assumptions graded_elim_total.
Print Assumptions graded_elim_canonicity.
Print Assumptions graded_empty_rejected.
```

For the model theorem, use the load paths from `setmodel/_RocqProject`.
Its assumptions additionally list the parameters of the upstream
`IZFU` and `ChoiceOp` interfaces.

```coq
From MetaRocq.SetModel Require Import SetTheory GradedCheckerConsistency.
Module Audit (Z : IZFU) (C : ChoiceOp Z).
Module G := GradedConsistency Z C.
Print Assumptions G.graded_export_model.
End Audit.
```
