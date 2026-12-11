# Negative Resolution of Oertel's Problem 2.4 on Non-Normable $\mathfrak{L}_2$ Product Ideals (`arXiv:0711.4132`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4725](https://img.shields.io/badge/unsolved--science-PR%20%234725-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4725)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990806.svg)](https://doi.org/10.5281/zenodo.24990806)
[![Verify Lean 4](https://github.com/sntntHb/non-normable-l2-product-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/non-normable-l2-product-lean4/actions/workflows/verify.yml)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) formalization disproving **Problem 2.4** (`source/main.tex`, Section 2, lines 312–314) of F. Oertel, *A Short Note on some open problems in the geometry of operator ideals* (`arXiv:0711.4132`; *Positivity* **13** (2009), 299–306).

> **Problem 2.4.** Is the product ideal $(\mathfrak{L}_1 \circ \mathfrak{L}_\infty)^{\ast\ast} \circ \mathfrak{L}_2$ normed?

**Answer: No.** We prove a general no-go theorem: for **every** maximal Banach ideal $(\mathfrak{A}, \mathbf{A})$ satisfying $\mathfrak{L}_2 \subseteq \mathfrak{A}^{\ast}$ (with embedding constant $C > 0$), the product quasi-Banach ideal $\mathfrak{A} \circ \mathfrak{L}_2$ is **not normable**, and fails local convexity already on $(c_0, \ell_1)$.

## Proof Architecture

For $T_n = \frac{1}{n}\mathrm{id} : \ell_\infty^n \to \ell_1^n$:
1. **Rank-one convex combination (`scaledId_ideal_one_norm_le_one`):** $T_n = \frac{1}{n}\sum_{i=1}^n (e_i \otimes e_i)$ satisfies $B(T_n) \le 1$ for any ideal 1-norm $B$.
2. **Factorization lower bound (`sum_normSq_le_of_sign_bound`, `dualTestOp_norm_le`, `trace_U_dualTestOp`, `holder_2_1`, `factorization_lower_bound`):** Combining Khintchine sign-averaging on $B_1$, trace duality via the explicit norm-1 test operator $L$, Cauchy–Schwarz, and a root-free polynomial Hölder $(2, 1)$ identity yields

$$
(A \circ L_2)(T_n) \ge \frac{\sqrt{n}}{C} \longrightarrow \infty.
$$

3. **Resolution of Problem 2.4 (`grothendieck_trace_bound`, `no_equivalent_ideal_norm_for_L2_product`, `scaled_identity_fails_triangle_inequality`, `grothendieck_L1_Linfty_L2_not_normable`):** For $\mathfrak{A} = (\mathfrak{L}_1 \circ \mathfrak{L}_\infty)^{\ast\ast}$, Grothendieck's inequality gives $C = K_G$, refuting normability (with strict triangle inequality failure already at $n = 4$ over $\mathbb{R}$ and $n = 3$ over $\mathbb{C}$) and showing that the hypothesis class of Theorem 2.3 of `arXiv:0711.4132` is empty.

## Repository Contents

- [`NonNormableL2Product.lean`](NonNormableL2Product.lean) — Standalone pure Lean `4.36.0` formalization (1,556 lines, 12 exported theorems, standard axioms only).
- [`REPORT.md`](REPORT.md) — Complete mathematical proof, problem inventory, and prior-art audit.
- [`verify_all.py`](verify_all.py) — Portable stdlib-only verification script (hygiene, Lean 4 compilation and `#print axioms` audit, and exact rational/numerical checks).

## Quick Verification

```bash
python verify_all.py
```

Expected result: exit code `0`, zero warnings, all 12 exported theorems verified with standard axioms only.
