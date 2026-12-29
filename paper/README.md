# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic verifier for erdos-ternary-reduction (Draft 7). | Sections 1, 3, 4, 7 | 8 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 7: Empirical t, k <= 14 Fourier/Weyl tables, decimal constants computed with 60-digit working precision, and 4 planted-fault controls (compute.py); exact base-3 witnesses, n <= 1000, R_1..R_4, kappa_t(2) = Fib(t), Parseval, Riesz 6^m, and 6-digit safe bounds also proved in pure-kernel Lean 4 | The full claim relies on a certificate. Partial Lean result: `ErdosTernaryReduction.twoFree_exponents_le_1000`. Pure-kernel Lean 4 verifies all exact witnesses, n <= 1000, R_1..R_4, kappa_t(2) = Fib(t) (all t >= 1), Parseval, Riesz 6^m, and rational threshold bounds; empirical t, k <= 14 Fourier/Weyl tables (psi(k) falling from 0.4087 to 0.0493) and 4 planted-fault controls stay in compute.py. | `paper/compute.py` (Hermetic deterministic Python verifier (standard library only) for the empirical t, k <= 14 tables and planted-fault controls of Proposition 7; it recomputes the values typeset in the text, both tables and Box 1 and cross-checks Lean-proved identities.) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-28-v11 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `de534a332ad84d65140769eb0ec611818bc1929093651b2c5156be6da25b4d58`; of this copy: `c404cf26f0d584c9b7b229951230da6fda060275f7200c1d14fd762e3358a700`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `9b93412ff807f9534ce9848159274d37d081e09284ac2a73c674c40dbc379366`; of this copy: `fd841e3691116ea2b777365c7a9dbbc0b84d3a666b5fb56b97f3e9a94708bcd4`.
