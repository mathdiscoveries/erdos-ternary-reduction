# A Conditional Fourier Reduction for Erdős's Ternary-Digit Problem

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization of the conditional Fourier reduction for Erdős's ternary-digit problem on `2^n`, proving all six analytic and algebraic main theorems (including Vaaler's extremal Beurling–Selberg trigonometric polynomials from scratch, isolating Lagarias's `kappa = 13.3` bound as the sole atomic hypothesis `LagariasIrrationalityMeasure` on those specializations) plus exact finite witnesses through `n <= 1000`, `R_1..R_4`, `kappa_t(2) = Fib(t)`, Parseval, Riesz `6^m`, and 6-digit safe bounds.

- **Companion paper & verification archive:** https://mathdiscoveries.org/results/erdos-ternary-reduction
- **Coverage:** 6 of 7 main preprint results completely in pure-kernel Lean 4 + 1 of 7 (`prop:finite-verify`) by certificate with partial Lean (`47` compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`; `184` audited declarations in the companion verification archive; `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only). Hypothesis `Psi(c)` remains open.
- **Author & status:** Directed by Tyler B. Hughes; generated and mechanically checked by AI research agents. No human mathematician has yet refereed the proof.

## Build

```sh
lake build
```

## Prior Work and Antecedents

- **Jeffrey C. Lagarias**, *"Ternary expansions of powers of 2"* (`https://doi.org/10.1112/jlms/jdn080`) — Theorem 1.4 (E(X) <= 2 X^(log_3 2)) is proved independently in pure-kernel Lean 4 (lagarias_E_le_two_rpow_alpha); Lemma 2.2(1) (effective irrationality measure kappa = 13.3, c_0 = 1/1200) enters solely as the atomic hypothesis LagariasIrrationalityMeasure...
