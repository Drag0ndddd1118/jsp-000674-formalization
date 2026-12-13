# JSP-000674 / Erdős Problem #817 — Lean 4 Formalization

Complete, self-contained Lean 4 (`v4.34.0` + Mathlib `v4.34.0`) formalization of Simone Costa's negative answer to the Erdős–Sárközy question on 3-AP-free subset sums (**Erdős Problem #817**, Justin Sun Prize **JSP-000674**).

## Primary Mathematical Source

- **Simone Costa** (2026), *A negative answer to the Erdős–Sárkőzy question*, [arXiv:2609.06303](https://arxiv.org/abs/2609.06303) (DICATAM, Università degli Studi di Brescia).
- **Proposition 2.1 reference**: S. Korsky (2026), [arXiv:2606.24139](https://arxiv.org/abs/2606.24139), Corollary 4.2.
- **Target formal statement**: aligned with [FormalConjectures/ErdosProblems/817.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/817.lean).

## Main Formalized Results

| Paper Result (`arXiv:2609.06303`) | Lean 4 Declaration (`JSP674.lean`) | Description |
| --- | --- | --- |
| Proposition 2.1 (Korsky, Corollary 4.2) | `JSP674.proposition_2_1` | `H(A)` is 3-AP-free iff `ε ↦ ∑ ε_i b_i` is injective on `{0, 1, 2}^n` |
| Proposition 2.2 (Cyclic Lattice Family) | `Erdos1CyclicLatticeConstruction.low_determinant_family` (`JSP674/CyclicLattice.lean`) | Self-contained low-determinant cyclic lattice construction & stability bounds |
| Section 3 (Base-Three Expansion) | `JSP674.boxDistinct_ternary_expansion` | Transfers `BoxDistinct (3 ^ ℓ)` weights to ternary-distinct families of size `d * ℓ` |
| Theorem 1.1 | `JSP674.costa_theorem_1_1` | `∀ ε > 0, ∃ d ≥ 2, ∀ᶠ ℓ in atTop, (g 3 (d * ℓ) : ℝ) ≤ ε * 3 ^ (d * ℓ)` |
| Corollary 1.2 | `JSP674.costa_corollary_1_2` | `∀ c > 0, ∀ N₀, ∃ n ≥ N₀, (g 3 n : ℝ) < c * 3 ^ n` (i.e. `liminf g_3(n)/3^n = 0`) |
| Erdős Problem #817 | `JSP674.erdos_817` | `¬ (fun n => (3 ^ n : ℝ)) =O[atTop] fun n => (g 3 n : ℝ)` |
| Erdős Problem #817 (FC-verbatim) | `JSP674.erdos_817_fc` | Verbatim `IsAPOfLengthFreeFC` / `g_fc` mirror of `FormalConjectures/ErdosProblems/817.lean` |
| Non-vacuity sanity checks | `JSP674.g_fc_adm_nonempty`, `JSP674.le_g_fc_three`, `JSP674.g_fc_three_one` | Admissible set is nonempty for all $n$, $n \le g_{\mathrm{fc}}(3, n)$, and $g_{\mathrm{fc}}(3, 1) = 1$ |

## Verification & Axiom Hygiene

- **Toolchain**: `leanprover/lean4:v4.34.0` with Mathlib `v4.34.0` (`5ed2965256430c3649e86755f9576b54eca72435`).
- **Zero `sorry`, zero `admit`, zero custom `axiom`s**: all exported theorems depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

To verify locally:

```bash
lake build && lake env lean Proof.lean
```

## Prior Art & Related Work

- `FormalConjectures/ErdosProblems/817.lean` currently links an external Zenodo record ([zenodo.org/records/22638810](https://zenodo.org/records/22638810)) that was not submitted as a PR to `TheJustinSunPrize/awards`. This repository is an independent Lean `v4.34.0` formalization of Simone Costa's `arXiv:2609.06303`.

## Attribution & License

- `JSP674/CyclicLattice.lean` is adapted from [`tadamcz/erdos1`](https://github.com/tadamcz/erdos1) (Apache-2.0 License, Copyright 2026 The Formal Conjectures / FrontierMath Erdős Authors) and updated to Lean `v4.34.0` to provide a 100% self-contained proof of Proposition 2.2 without external axioms.
- This repository is released under the Apache-2.0 License (see `LICENSE` and `NOTICE`).
