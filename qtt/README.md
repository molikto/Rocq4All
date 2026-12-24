# MetaRocq.QTT — Phase 1.5 QTT `{0, ω}` Verification over Rocq4All

Machine-checked formalization and verification of `mytt` **Phase 1.5** (Quantitative Type Theory `{0, ω}` computational erasure over Option A `TTsEq`) built directly on top of `MetaRocq/Rocq4All` (`PCUICTyping.typing`, `PCUICCumulativitySpec.convSpec0`, and `MetaRocq.SetModel.Consistency`), with **zero `Admitted`** and **zero extra axioms** beyond Rocq4All's `IZFU` module signature.

## Structure

| File | Purpose & Main Verified Theorems |
| :--- | :--- |
| `theories/QTTMult.v` | 2-element erasure semiring `{MZero, MMany}`, `mult_le`, `mult_mul`, `eff_mode` (prop-erasing collapse `eff_mode σ s`), monotonicity, universe-substitution invariance (`eff_mode_subst_instance`). |
| `theories/QTTSyntax.v` | Multiplicity-annotated `qterm` syntax (`qProd`, `qLambda`, `qApp`, `qLetIn`, `qProj`, `qbranch`, `qenv`), forgetful translation `forget : qterm -> PCUICAst.term`, lifting/substitution/universe-instantiation, and exact commutation (`forget_qlift`, `forget_qsubst`, `forget_qsubst_instance`). |
| `theories/QTTTyping.v` | Phase 1.5 QTT typing judgment `qtyping Σ Μ Γ σ t T` and multiplicity-aware conversion `qconv`. Proves: `forget_typing` (sound embedding into `PCUICTyping.typing`), `qtyping_mode_mono`, `pi_mult_nonconvertible`, and all five anti-leakage theorems (`no_erased_var_at_runtime`, `no_erased_const_at_runtime`, `no_erased_proj_at_runtime`, `no_erased_case_at_runtime`, `no_erased_arg_at_runtime`). |
| `theories/QTTErasure.v` | Runtime erasure `qerase : global_env_ext -> qenv -> qterm -> eterm` and erased machine `ered1`. Proves: `qerase_subst_instance`, `qerase_no_zero_or_prop_const`, static non-interference (`qtyping_erase_no_zero_var`), ghost substitution invariance (`qtyping_erase_subst_zero_invariant`), and operational simulation (`qerase_beta_sim_many`, `qerase_beta_sim_zero`, `qerase_zeta_sim_many`, `qerase_zeta_sim_zero`, `qerase_delta_sim`, `qerase_transp_zero_steps`, `qerase_proj_sim`, `eBox_never_steps`, `ered1_never_unfolds_erased_const`). |
| `theories/QTTConsistency.v` | Four logical consistency functors over `MetaRocq.SetModel.Consistency`: `QTTConsistency (Z : IZFU)` (axiom-free), `QTTConsistencyAxioms (Z : IZFU)` (`safe_axioms`: FunExt, PropExt, UIP, ProofIrrel, Streicher K, Quot.sound, SProp Eq), `QTTConsistencyEM (Z : IZFU_EM)`, and `QTTConsistencyAC (Z : IZFU_AC)`. |
| `theories/QTTAssumptions.v` | Instantiations at abstract `IZFU` / `IZFU_EM` / `IZFU_AC` models for assumption auditing. |

## Building

Requires Rocq 9.4+alpha (`opam switch rocq-dev`) with `rocq-stdlib` and `rocq-equations`, after building `utils`, `common`, `pcuic`, the guard/positivity slice of `safechecker`, and `setmodel/theories/Consistency.vo`:

```bash
eval $(opam env --switch=rocq-dev)
./configure.sh local
make -C qtt -j 4
bash checktodos.sh
```
