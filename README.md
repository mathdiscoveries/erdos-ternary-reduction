# A Conditional Fourier Reduction for Erdős's Ternary-Digit Problem

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization of the conditional Fourier reduction for Erdős's ternary-digit problem on `2^n`, proving all six analytic and algebraic main theorems (including Vaaler's extremal Beurling–Selberg trigonometric polynomials from scratch, isolating Lagarias's `kappa = 13.3` bound as the sole atomic hypothesis `LagariasIrrationalityMeasure` on those specializations) plus exact finite witnesses through `n <= 1000`, `R_1..R_4`, `kappa_t(2) = Fib(t)`, Parseval, Riesz `6^m`, and 6-digit safe bounds.

- **Companion paper & verification archive:** https://mathdiscoveries.org/results/erdos-ternary-reduction
- **Coverage:** 6 of 7 main preprint results completely in pure-kernel Lean 4 + 1 of 7 (`prop:finite-verify`) by certificate with partial Lean (`44` compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`; `184` audited declarations in the companion verification archive; `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only). Hypothesis `Psi(c)` remains open.
- **Author & status:** Directed by Tyler B. Hughes; generated and mechanically checked by AI systems. No human mathematician has yet refereed the proof.

## Build

```sh
lake build
```

## Prior Work and Antecedents

- **Jeffrey C. Lagarias**, *"Ternary expansions of powers of 2"* ([arXiv:math/0512006](https://arxiv.org/abs/math/0512006), [doi:10.1112/jlms/jdn080](https://doi.org/10.1112/jlms/jdn080)) — Theorem 1.4 (E(X) <= 2 X^(log_3 2)) is proved independently in pure-kernel Lean 4 (lagarias_E_le_two_rpow_alpha); Lemma 2.2(1) (effective irrationality measure kappa = 13.3, c_0 = 1/1200) enters solely as the atomic hypothesis LagariasIrrationalityMeasure on the two concrete kappa = 13.3 specializations.
- **Vassil S. Dimitrov, Everett W. Howe**, *"Powers of 3 with few nonzero bits and a conjecture of Erdős"* ([arXiv:2105.06440](https://arxiv.org/abs/2105.06440), [doi:10.1216/rmj.2025.55.45](https://doi.org/10.1216/rmj.2025.55.45)) — Dimitrov and Howe (2025), Rocky Mountain J. Math. 55, 45-64 (DOI 10.1216/rmj.2025.55.45; arXiv:2105.06440), prove that the only powers of 2 equal to sums of at most 25 distinct powers of 3 are 2^0, 2^2, and 2^8.
- **Ruofan Li, Jiuzhou Zhao**, *"Non-Wieferich property of prime ideals and a conjecture of Erdős"* ([arXiv:2601.12753](https://arxiv.org/abs/2601.12753)) — Li and Zhao (2026, arXiv:2601.12753) study higher alpha-Wieferich properties of prime ideals in connection with Erdős's ternary digits conjecture.
- **William C. Abram and Jeffrey C. Lagarias** (2014), *"Intersections of multiplicative translates of 3-adic Cantor sets"* (`https://doi.org/10.4171/JFG/11`) — Full text read (arXiv v1 PDF). Background reference on 3-adic Cantor set intersections cited in the companion paper.
- **William C. Abram, Artem Bolshakov, and Jeffrey C. Lagarias** (2017), *"Intersections of multiplicative translates of 3-adic Cantor sets II: Two infinite families"* (`https://doi.org/10.1080/10586458.2016.1205532`) — Background reference on 3-adic Cantor set intersections cited in the companion paper.
- **James Maynard** (2019), *"Primes with restricted digits"* (`https://doi.org/10.1007/s00222-019-00865-6`) — Full text read (arXiv v2 PDF). Fourier L^1 Riesz-product background cited in the companion paper.
- **Robert I. Saye** (2022), *"On two conjectures concerning the ternary digits of powers of two"* (`https://arxiv.org/abs/2202.13256`) — Full text read (arXiv v2 PDF). Computational verification of Erdos's ternary-digit conjecture cited as background in the companion paper.
- **Christian Roettger and Xuyi Ren** (2025), *"Ternary digits of powers of two"* (`https://arxiv.org/abs/2511.03861`) — Full text read (arXiv v1 PDF). Leading-digit Benford statistics background cited in Section 6 of the companion paper.
- **Michael A. Idowu** (2026), *"Repunit coordinates for the Erdős ternary-digit problem"* (`https://arxiv.org/abs/2610.03789`) — Full text read (arXiv HTML). Base-4 repunit coordinate formulation cited as background in Section 6 of the companion paper.
- **Paul Erdős** (1979), *"Some unconventional problems in number theory"* (`https://doi.org/10.1080/0025570X.1979.11976756`) — Original article paywalled and not read; statement checked via Lagarias (2009), Saye (2022), Dimitrov-Howe (2025), and Li-Zhao (2026). Poses the conjecture that 2^n contains a ternary digit 2 for every n > 8.
- **Hugh L. Montgomery** (1994), *"Ten Lectures on the Interface Between Analytic Number Theory and Harmonic Analysis"* (`https://doi.org/10.1090/cbms/084`) — Original book gated and not read; cited solely as a standard textbook account of Beurling-Selberg majorants. Every bound used in this package is proved from scratch in BeurlingSelberg.lean.
- **Jeffrey D. Vaaler** (1985), *"Some extremal functions in Fourier analysis"* (`https://doi.org/10.1090/S0273-0979-1985-15349-2`) — Original article gated and not read; cited for Beurling-Selberg extremal trigonometric majorants and minorants. Every bound used in this package is proved from scratch in BeurlingSelberg.lean.
- **Han Yu** (2026), *"Ternary expansions of 2^n"* (`https://arxiv.org/abs/2611.35742`) — Abstract read (arXiv:2611.35742v1); unrefereed preprint, full text not read. The abstract states an unconditional power saving in the count of n for which 2^n has no ternary digit 2, with an exponent log_3 2 - delta for some delta > 0. Cited as background in Section 6 of the companion paper. Not formalized in this package.
