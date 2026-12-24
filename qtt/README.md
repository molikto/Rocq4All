# MetaRocq.QTT — Full Phase 1.5 QTT `{0, ω}` Verification over Rocq4All

Machine-checked metatheoretic formalization and verification of `mytt` **Phase 1.5** (Quantitative Type Theory `{0, ω}` computational erasure over Option A `TTsEq`) built directly on top of `MetaRocq/Rocq4All` (`PCUICTyping.typing`, `PCUICCumulativitySpec.convSpec0`, and `MetaRocq.SetModel.Consistency`), with **zero `Admitted`** and **zero extra axioms** beyond Rocq's built-in primitive literal modules (`PrimInt63`/`PrimFloat`/`PrimString`) and `Rocq4All`'s abstract `IZFU` / `IZFU_EM` / `IZFU_AC` module signatures (audited via `Print Assumptions` across 66 exported theorems).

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
| **`qtt/theories` (our full Phase 1.5 suite)** | **11** | **16,160** | **~6.33% of the active cone (~1.99% of the full repo)** |

### How `Rocq4All` and `MetaRocq.QTT` Divide the Work

1. **Consistency is the 255k-LOC core (`Rocq4All`), transferred via `forget_typing`:**
   Constructing a set-theoretic model in `IZFU` for predicative algebraic universes, impredicative proof-irrelevant `Prop`/`SProp`, indexed & nested inductives, structural guard-checked fixpoints, η-records, quotients, and `safe_axioms` (`funext`, `propext`, `UIP`, `proof_irrelevance`, `Quot.sound`, `EM`, `AC`) requires ~255k LOC. Because `{0, ω}` multiplicities only *restrict* derivations, `forget : qterm -> PCUICAst.term` strips only the `{0, ω}` tags and `forget_typing` + `forget_qconv` embed every `qtyping` and `qconv0` derivation straight into `PCUICTyping.typing` and `convSpec0` in the exact same `Σ`, transferring all four `IZFU` consistency theorems cleanly.

2. **Full QTT `{0, ω}` metatheory proved from scratch (16,160 LOC across 11 modules):**
   - **Full inductive multiplicity-preserving conversion (`qconv0`) & deep disjointness (`QTTTyping.v`, `QTTConvSound.v`):** 27-constructor inductive `qconv0` mirroring `convSpec0` with exact `{0, ω}` tracking, Takahashi complete-development + Hindley–Rosen full confluence (`mred_confluent`) on an SProp-erasing multiplicity-preserving `mterm` calculus, soundness (`qconv_sound`), `qconv_prod_mult_eq`, `pi_mult_nonconvertible`, and deep nested disjointness `ind_arg_pi_mult_nonconvertible` (blocking `List ((@0 x : Nat) -> Nat) ≡ List ((x : Nat) -> Nat)`).
   - **Full structural QTT metatheory (`QTTMetatheory.v`):** Complete `qlift`/`qsubst` algebra, context multiplicity monotonicity (`qtyping_ctx_mono`, `qconv_ctx_mono`), weakening (`qlift_typing`, `qlift_qconv`), QTT semiring substitution (`qsubst_typing`, `qsubst_qconv`, `qsubst1_typing`, `qsubst1_let_typing`), and all 13 typing inversion lemmas (`qtype_{Rel,Sort,Prod,Lambda,LetIn,App,Const,Ind,Construct,Case,Proj,Fix,Up}_inv`).
   - **Full QTT subject reduction & multi-step runtime erasure (`QTTErasure.v`, `QTTErasureMulti.v`, `QTTSubjectReduction.v`):** Subject reduction for all 6 computational rules (`beta`, `zeta`, `delta`, `proj`, `iota` including singleton `transp`, `fix`) and all congruences (`qred1_subject_reduction`, `qred_star_subject_reduction`, witness-free `qred_core_star_subject_reduction`), static non-interference (`qtyping_erase_no_zero_var`), ghost substitution invariance (`qtyping_erase_subst_zero_invariant`), `@0`/`Prop` axiom independence (`qerase_no_zero_or_prop_const`), and full multi-step operational erasure preservation (`qerase_qred1_sim`, `qerase_qred_star_sim`, `qerase_qred_core_star_sim`, including `qCase` iota and `qFix` unfolding).
   - **Verified executable multiplicity checker (`QTTChecker.v`):** Computable `qcheck_mult` proven sound & complete (`qcheck_mult_iff`, `qcheck_mult_sound`, `qcheck_mult_reflect`, `qcheck_mult_complete`), directly implying runtime erasure non-interference (`qcheck_mult_erase_no_zero_var`) with 7 kernel-checked `eq_refl` tests.
   - **Logical consistency (`QTTConsistency.v`, `QTTAssumptions.v`):** Axiom-free, `safe_axioms`, `EM`, and `AC` consistency in every model of `IZFU`, `IZFU_EM`, `IZFU_AC`.

3. **Subtle metatheoretic findings uncovered during formalization:**
   - **Nested `qProd` conversion soundness:** A head-only multiplicity check on `qProd` leaves nested types like `List ((@0 x : Nat) -> Nat) ≡ List ((x : Nat) -> Nat)` unconstrained; replacing it with full inductive `qconv0` and proving confluence on SProp-erasing `mterm` (`QTTConvSound.v`) closes this permanently.
   - **Propositional-sort substitution mode (`qsubst_mode` in `QTTMetatheory.v`):** Because `qtype_Rel` permits referencing a propositional variable `y :@0 True` at mode `MMany` (`eff_mode MMany sProp = MZero`), while an arbitrary `MZero`-typed term `u : True` (e.g. `let x :@ω Nat := k in I` with `k :@0 Nat`) cannot be typed at `MMany` (`no_erased_var_at_runtime`), substitution uses `qsubst_mode σ ρ s := if Sort.is_propositional s then σ else mult_mul σ ρ` (matching `eff_mode (mult_mul σ ρ) s` on all non-propositional sorts and whenever `σ = MZero`).
   - **`forget`-bridge coherence for `qProj`/`qCase` SR (`QTTSubjectReduction.v`):** Because `qtype_Proj` and `qtype_Case` constrain `qfty`, `qbr_ctx`, `qbr_ty`, and `qret` through `forget` into plain PCUIC terms, `qred1_coherent` / `qred_star_coherent` isolate exactly those `forget`-bridge witnesses (plus `qconv` for `let_v`), whereas `qred_core1` / `qred_core_star` (`beta`, `zeta`, `delta`, `fix`, `app_l`, `app_r`) and 1-step `qerase_qred1_sim` (all 12 rules) are completely witness-free.

4. **Remaining scope boundary:**
   - **Rust implementation bridge:** This formally verifies the full Phase 1.5 *metatheory* and a certified Rocq multiplicity checker (`qcheck_mult`); it does not yet verify the Rust binary (`mytt/src/kernel.rs`, `mytt/src/erase.rs`) via extraction or translation validation.

## Structure

| File | LOC | Purpose & Main Verified Theorems |
| :--- | ---: | :--- |
| `theories/QTTMult.v` | 167 | 2-element erasure semiring `{MZero, MMany}`, `mult_le`, `mult_mul`, `eff_mode`, monotonicity, universe-substitution invariance (`eff_mode_subst_instance`). |
| `theories/QTTSyntax.v` | 644 | Multiplicity-annotated `qterm` syntax (`qProd`, `qLambda`, `qApp`, `qLetIn`, `qProj`, `qCase`, `qFix`, `qbranch`, `qenv`), `qmkApps`, `qunfold_fix`, `qiota_red`, `qlift_ctx`, `qsubst_ctx`, `forget` commutation lemmas. |
| `theories/QTTTyping.v` | 1,123 | Full 27-constructor inductive `qconv0`, typing judgment `qtyping`, `wf_qenv`, simultaneous `forget_typing` & `forget_qconv`, `qtyping_mode_mono`, and all 5 anti-leakage theorems (`no_erased_{var,const,proj,case,arg}_at_runtime`). |
| `theories/QTTMetatheory.v` | 4,018 | Complete `qlift`/`qsubst` algebra, `qtyping_ctx_mono`, `qconv_ctx_mono`, weakening (`qlift_typing`, `qlift_qconv`), QTT semiring substitution (`qsubst_typing`, `qsubst_qconv`, `qsubst1_typing`, `qsubst1_let_typing`), `qsubty_chain`, and all 13 typing inversion lemmas (`qtype_*_inv`). |
| `theories/QTTConvSound.v` | 4,353 | SProp-erasing multiplicity-preserving `mterm`, Takahashi + Hindley–Rosen confluence (`mred_confluent`), `qconv_sound`, `qconv_prod_mult_eq`, `pi_mult_nonconvertible`, and deep `ind_arg_pi_mult_nonconvertible` (general `SortRelevanceUnique`, unconditional `*_prop` and `*_sprop`). |
| `theories/QTTErasure.v` | 1,077 | Runtime erasure `qerase` and `ered1`, `qerase_subst_instance`, `qerase_no_zero_or_prop_const`, `qtyping_erase_no_zero_var`, `qtyping_erase_subst_zero_invariant`, and single-step `beta`/`zeta`/`delta`/`proj`/0-step `transp` simulations. |
| `theories/QTTErasureMulti.v` | 700 | Constructive `eterm_eq_dec`, multi-variable non-interference (`enoccur_esubst_many`), full erased operational semantics (`ered1_full`, `ered_star`), `eBox_never_steps_full`, `ered1_full_never_unfolds_erased_const`, `qerase_case_iota_sim`, and `qerase_fix_sim`. |
| `theories/QTTSubjectReduction.v` | 2,430 | `wf_qenv_proj`, `wf_qenv_full`, `qred1`, `qred_star`, individual SR for all 6 computational rules + congruences (`qred_{beta,zeta,delta,fix,proj,iota,iota_transp,let_v,app_l,app_r,case_c,proj_c}_sr`), unified `qred1_subject_reduction`, `qred_star_subject_reduction`, witness-free `qred_core_star_subject_reduction`, unconditional 1-step `qerase_qred1_sim`, and multi-step `qerase_qred_star_sim` / `qerase_qred_core_star_sim`. |
| `theories/QTTChecker.v` | 1,376 | Computable `qcheck_mult` + declarative `qmult_ok`, reflection (`qcheck_mult_iff`, `qcheck_mult_sound`, `qcheck_mult_reflect`), completeness from `qtyping` (`qcheck_mult_complete`), `qcheck_mult_erase_no_zero_var`, and 7 kernel-checked `eq_refl` tests. |
| `theories/QTTConsistency.v` | 246 | Four logical consistency functors over `MetaRocq.SetModel.Consistency`: `QTTConsistency (Z : IZFU)`, `QTTConsistencyAxioms (Z : IZFU)`, `QTTConsistencyEM (Z : IZFU_EM)`, `QTTConsistencyAC (Z : IZFU_AC)`. |
| `theories/QTTAssumptions.v` | 26 | Instantiations at abstract `IZFU` / `IZFU_EM` / `IZFU_AC` models (`QC`, `QCX`, `QCE`, `QCA`) for assumption auditing. |

## Building

Requires Rocq 9.4+alpha (`opam switch rocq-dev`) with `rocq-stdlib` and `rocq-equations`, after building `utils`, `common`, `pcuic`, the guard/positivity slice of `safechecker`, and `setmodel/theories/Consistency.vo`:

```bash
eval $(opam env --switch=rocq-dev)
./configure.sh local
make -C qtt -j 14
bash checktodos.sh
```
