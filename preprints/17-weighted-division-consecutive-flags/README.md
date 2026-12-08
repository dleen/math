# [Weighted Prefix Division and Consecutive Flag Telescoping: A Companion to Heisenberg Carrier Capacity](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

A companion to Paper 08 (`08-heisenberg-carrier-capacity`) keeping fixed the base field $F \supset \mu_3$, the full $3$-primary torsion field $T/F$, $B = T F^{\mathrm{ab}}$, the fixed outside-panel primes $\Sigma \supseteq \{2, 3, 5, 7, 13, 17, 19, 23, 29, 103\}$, the original plus marks $Q_{j,+}$, and the odd-exit and ordinary-division clocks. Contrasts two distinct aggregation operations on a single Collatz trajectory:

1. **Single ordinary division of the weighted prefix at natural depth $2t_J$:** Proves the two-displacement local discriminant lower bound $v(\mathfrak{d}_{E/F})/[E:F] \ge \frac{2}{3}(1 - 3^{-(4k-1)})$ ($k = n - w_{j(q)} - 1 \ge 1$) at every active good prime $q \notin \Sigma$ (including a prime first seen at the very last cut $J$, paying at least $52/81$, with repeated principal characters permitted), identifies the exact unavoidable good-prime support at every depth, derives the logarithmic savings budget $\sum_{J=J_0}^N e_J = O(1 + \log N)$ (transferring to global comparison points via the all-points division envelope), and tests the bound on the concrete control at seed $31$, $J = 11$, $n = 52$, prime $83$ (exponent $19$, sharpening $15$).
2. **Normalized first-division scalar sum of consecutive admitted flags vs. labelled flags:** Proves the chain telescope $\sum_{i=a}^b \omega_i = x_b \wedge x_{b+1} - x_{a-1} \wedge x_a$ and constructs—inside the original native compositum $Y_I$, with no $F$-abelian twist—a carrier of degree $\le 27$ (Galois degree $\le 243$) unramified above all outside-panel four-boundary-valuation interior primes (both strict and cube-neutral, via rational branch cycles, an integral owner-open model, purity of the branch locus, and local trimming + arithmetic gluing). Under $T$-independence of the $N+2$ state classes, proves the exact labelled-family minimum degree $3^{N + \lfloor(N+2)/2\rfloor}$ (Galois $3^{2N+2}$), the uniform row-$(2,2)$ ordinary point-sum degree $3^N$, and the actual-record-mask floor $3^{\lceil N_{\mathrm{rec}}/2\rceil + 1}$, tested on the $17$-flag block on $2^{20} - 1$ ($27/243$ vs. $3^9$ vs. $3^{17}$ vs. $3^{26}/3^{36}$).

All results are written deductions at their declared native and classical inputs (backed by scoped independent reviews recorded in Section 9); proving a restrictive upper bound for the weighted fibre or labelled family on one fixed escaping source remains open.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026WeightedDivisionConsecutiveFlags,
  author = {Leen, David},
  title = {{Weighted Prefix Division and Consecutive Flag Telescoping: A Companion to Heisenberg Carrier Capacity}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/17-weighted-division-consecutive-flags/paper.pdf}},
  year = {2026}
}
```
