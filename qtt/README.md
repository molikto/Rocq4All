# MetaRocq.QTT — Phase 1.5 QTT `{0, ω}` Verification over Rocq4All

Machine-checked formalization and verification of `mytt` **Phase 1.5** (Quantitative Type Theory `{0, ω}` computational erasure over Option A `TTsEq`) built directly on top of `MetaRocq/Rocq4All` (`PCUICTyping.typing`, `PCUICCumulativitySpec.convSpec0`, and `MetaRocq.SetModel.Consistency`), with **zero `Admitted`** and **zero extra axioms** beyond Rocq4All's `IZFU` module signature.

## Code Size: Added vs. Original `Rocq4All`

| Component | `.v` Files | Lines of Rocq (LOC) | Role |
| :--- | ---: | ---: | :--- |
| `utils/theories` | 51 | 13,791 | List/container/monad utilities |
| `common/theories` | 31 | 28,863 | Universes, loop checking, environments, `lift_typing` |
| `pcuic/theories` | 213 | 151,445 | Fully sort-annotated PCUIC syntax, typed conversion (`convSpec0`), typing (`PCUICTyping`), positivity |
| `safechecker` (`Consistency.vo` cone) | 14 | 10,892 | Structural guard checker & nested positivity syntax *(of 494 files / 327,920 LOC total)* |
| `setmodel` (`Consistency.vo` cone) | 75 | 50,288 | `IZFU` set-theoretic model, W-types/inductives, fixpoints, quotients, `SProp`/`Prop`, `safe_axioms` *(of 408 files / 242,047 LOC total)* |
| **Original `Rocq4All` active cone** | **384** | **255,279** | **Compiled & directly reused by `MetaRocq.QTT`** *(full repo: 1,271 files / 812,775 LOC including `template`, `export`, full `safechecker`, and `setmodel/Legacy`)* |
| **Upstream compatibility edits** | 5 (+`configure.sh`) | +17 / -13 | Minimal Rocq 9.4+alpha intro-pattern/precedence fixes + `qtt` config wiring |
| **`qtt/theories` (our Phase 1.5 extension)** | **6** | **2,676** | **~1.05% of the active cone (~0.33% of the full repo)** |

### Why Is `qtt/` Only 2,676 LOC? (Why `Rocq4All` Does ~99% of the Heavy Lifting)

**Yes — `Rocq4All` is doing ~99% of the metatheoretic heavy lifting, and that is intentional by mathematical design:**

1. **Consistency is the hard 255k-LOC problem, and QTT `{0, ω}` is a pure restriction of `TTsEq`:**
   Constructing a set-theoretic model in `IZFU` for predicative algebraic universes, impredicative proof-irrelevant `Prop`/`SProp`, indexed & nested inductives, structural guard-checked fixpoints, η-records, quotients, and `safe_axioms` (`funext`, `propext`, `UIP`, `proof_irrelevance`, `Quot.sound`, `EM`, `AC`) is what requires ~255k LOC in `Rocq4All`.
   Adding `{0, ω}` multiplicities can **never** make an uninhabited type newly inhabited — it only *rejects* terms that leak `@0` data into `@ω` runtime positions. Because `Rocq4All`'s `PCUICAst.term` is already fully sort-annotated, our `forget : qterm -> PCUICAst.term` strips only the `{0, ω}` tags, and `forget_typing` (~120 LOC) maps every `qtyping` derivation straight into `PCUICTyping.typing` in the exact same `Σ`. All four `IZFU` consistency theorems then transfer in a few lines each without rebuilding a single line of the set model.

2. **What our 2,676 LOC in `qtt/` genuinely proves from scratch (which `Rocq4All` does not have):**
   - The `{0, ω}` erasure semiring and `Prop`/`SProp` effective-mode collapse (`QTTMult.v`, 167 LOC).
   - Multiplicity-annotated `qterm` syntax and exact commutation of `forget` with lifting, substitution, and universe instantiation (`QTTSyntax.v`, 412 LOC).
   - The Phase 1.5 typing judgment `qtyping`, multiplicity-sensitive conversion `qconv` (`(@0 x : A) -> B` ≠ `(x : A) -> B`), forgetful soundness (`forget_typing`), mode monotonicity (`qtyping_mode_mono`), and all 5 anti-leakage theorems blocking `@0` variables, constants, projections, `Type`-eliminating `case` scrutinees, and `@ω` arguments at runtime (`QTTTyping.v`, 748 LOC).
   - The runtime erasure function `qerase`, erased operational machine `ered1`, static non-interference (`qtyping_erase_no_zero_var`), ghost substitution invariance (`qtyping_erase_subst_zero_invariant`), `@0`/`Prop` axiom independence (`qerase_no_zero_or_prop_const`), universe erasure (`qerase_subst_instance`), and single-step operational simulation (`beta` at `@ω`/`@0`, `zeta` at `@ω`/`@0`, `delta`, `proj`, and 0-step singleton `Prop`/`SProp` `transp`) (`QTTErasure.v`, 1,077 LOC).
   - The four `IZFU` / `IZFU_EM` / `IZFU_AC` consistency functors and assumption-audit instantiations (`QTTConsistency.v`, 246 LOC; `QTTAssumptions.v`, 26 LOC).

3. **Honest scope boundaries (what is *not* in these 2,676 LOC):**
   - **No QTT-native subject reduction / multi-step preservation yet:** We proved static non-interference, ghost substitution invariance, and single-step simulation (`beta`, `zeta`, `delta`, `proj`, 0-step `transp`), but not full multi-step typed reduction preservation inside `qtyping` (nor `qCase` iota / `qFix` unfolding simulation).
   - **No Rust implementation verification:** This proves the *metatheory* of Phase 1.5; it does not formally connect the Rust binary (`mytt/src/kernel.rs`, `mytt/src/erase.rs`) to the Rocq specification via extraction or translation validation.

## Structure

| File | LOC | Purpose & Main Verified Theorems |
| :--- | ---: | :--- |
| `theories/QTTMult.v` | 167 | 2-element erasure semiring `{MZero, MMany}`, `mult_le`, `mult_mul`, `eff_mode`, monotonicity, universe-substitution invariance (`eff_mode_subst_instance`). |
| `theories/QTTSyntax.v` | 412 | Multiplicity-annotated `qterm` syntax (`qProd`, `qLambda`, `qApp`, `qLetIn`, `qProj`, `qbranch`, `qenv`), `forget : qterm -> PCUICAst.term`, exact commutation (`forget_qlift`, `forget_qsubst`, `forget_qsubst_instance`). |
| `theories/QTTTyping.v` | 748 | Phase 1.5 `qtyping Σ Μ Γ σ t T` and `qconv`. Proves `forget_typing`, `qtyping_mode_mono`, `pi_mult_nonconvertible`, and all 5 anti-leakage theorems (`no_erased_var_at_runtime`, `no_erased_const_at_runtime`, `no_erased_proj_at_runtime`, `no_erased_case_at_runtime`, `no_erased_arg_at_runtime`). |
| `theories/QTTErasure.v` | 1,077 | Runtime erasure `qerase` and erased machine `ered1`. Proves `qerase_subst_instance`, `qerase_no_zero_or_prop_const`, `qtyping_erase_no_zero_var`, `qtyping_erase_subst_zero_invariant`, and operational simulation (`qerase_beta_sim_*`, `qerase_zeta_sim_*`, `qerase_delta_sim`, `qerase_transp_zero_steps`, `qerase_proj_sim`, `eBox_never_steps`, `ered1_never_unfolds_erased_const`). |
| `theories/QTTConsistency.v` | 246 | Four logical consistency functors over `MetaRocq.SetModel.Consistency`: `QTTConsistency (Z : IZFU)`, `QTTConsistencyAxioms (Z : IZFU)`, `QTTConsistencyEM (Z : IZFU_EM)`, `QTTConsistencyAC (Z : IZFU_AC)`. |
| `theories/QTTAssumptions.v` | 26 | Instantiations at abstract `IZFU` / `IZFU_EM` / `IZFU_AC` models for assumption auditing. |

## Building

Requires Rocq 9.4+alpha (`opam switch rocq-dev`) with `rocq-stdlib` and `rocq-equations`, after building `utils`, `common`, `pcuic`, the guard/positivity slice of `safechecker`, and `setmodel/theories/Consistency.vo`:

```bash
eval $(opam env --switch=rocq-dev)
./configure.sh local
make -C qtt -j 4
bash checktodos.sh
```
