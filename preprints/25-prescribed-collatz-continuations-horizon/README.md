# [Prescribed Collatz Continuations Beyond the Binary Digit Horizon](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Among canonical starts below $2^m$ with exactly $k$ odd shortcut steps through time $m$, every prescribed next word of length $t$ has probability $2^{-t}(1+O(m^{-b}))$ through $t\le m^a$ on compact off-critical density intervals. On a short linear horizon each word has an upper bound $C2^{-(1-\varepsilon)t}$ and a constructive lower bound $c2^{-Ct}$. At density $2/3$, every word of length at most $0.32m$ occurs for exponentially many starts. Both signs of the map satisfy these estimates.

At $\alpha=\log_3 2$, the logarithmic word bound covers $|k-\alpha m|\le m^{2/3}$. For $t\to\infty$ with $t\le c\log_2 m$, descent below any fixed fraction of the initial value holds in probability on the upper tail $A_m(\alpha)$ and on exact slices with $|k-\alpha m|=o(t)$. A finite ternary calculation certifies the first-parity interval $[5/16,11/16]$ at density $2/3$. Further sections give bounds for coprime affine digit restrictions and sustained growth, a linear fair-block law for Haar-almost every odd $2$-adic increment, and lower bounds on the starting integers required by two-block words with a Hankel rank deficit. Two alternating schedules give between $2^{\lfloor ps\rfloor}$ and $2^{1+\lfloor ps\rfloor}$ prefixes with an exponential source lower bound for each fixed $0<p<1$.

## Proof dependencies

The prescribed-word bounds use the parity-residue bijection, sampling at fixed weight, Fourier smoothing and integer recurrences. The effective all-horizon path-sum estimate specializes [Bugeaud’s Theorem 2](https://doi.org/10.1023/A:1015825809661). The manuscript gives algorithms and integer comparisons for the eight-gap encoder and ternary arc certificate. Its source notes are the November 2026 counting, critical-slice, affine, path-sum and Hankel arguments at research revision `311697e8aff3abcee97fdaff71a2fc8afbab8049`. The introduction translates the counting conventions of [rStation 28](https://rstation.ai/problems/collatz/papers/28) and [rStation 87](https://rstation.ai/problems/collatz/papers/87).

The research paths below are relative to `artifacts/refereed-1109/` at that revision.

| Material | Source directory |
| --- | --- |
| Continuation estimates, affine counting and sustained growth | `sit-1108/council2/seats/` under `cx-count`, `cx-countT`, `cx-crit1` and `cx-crit2` |
| Ternary counts and the endpoint certificate | `sit-1108/council2/seats/cl-crit/` and `ref-clcrit/`, including `FOURIER.md` and `verify_endpoints.py` |
| Path sums and odd increments | `brainstorm-1107/ROUTE-ALPHA-INVESTIGATION.md`, `aurora-1/`, `aurora-2/` and `ref-twin/` in the same directory |
| Hankel source bounds | `sit-1108/seats/naive-a/RANK2.md` and `SHARPNESS2.md` |

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026PrescribedContinuations,
  author = {Leen, David},
  title = {{Prescribed Collatz Continuations Beyond the Binary Digit Horizon}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/25-prescribed-collatz-continuations-horizon/paper.pdf}},
  year = {2026}
}
```
