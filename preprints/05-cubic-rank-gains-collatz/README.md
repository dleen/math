# [Independent Cubic Rank Gains and Exponential 3-Selmer Growth at Consecutive Collatz Records](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Proves that consecutive dyadic first crossings of the Syracuse map occur at most in pairs, constructs at least $X^{1-\varepsilon}$ odd starts in $[X/2, X]$ with $m \gg_\varepsilon \log X$ disjoint consecutive record pairs whose pure cubic fields are jointly independent over $\mathbb{Q}(\zeta_3)$, shows that the fixed non-CM elliptic curve $E : y^2 - 18xy + 1950y = x^3$ gains Mordell–Weil rank $\ge 4m$ over $\mathbb{Q}(\zeta_3)$ ($\ge 2m$ over $\mathbb{Q}$), determines the exact global root numbers $w(E, \tau_a) = +1 \iff 3 \nmid v_5(a)$ across the full $\mathbb{F}_3$-span $V$ of the $2m$ radicals (giving analytic rank $\ge 2$ at every $5$-ramified record), and deduces an unconditional exponential $3^\infty$-Selmer corank gain $\operatorname{rk}_3(E/L) - \operatorname{rk}_3(E/k) \ge 3^{2m-1} - 1 + 4m$.

The Mordell–Weil lower bound comes from the explicit points. The exponential estimate counts parity contributions to Selmer corank, which also includes the divisible part of the Tate–Shafarevich group. Paper 15 applies the sign calculation to a different family of mark fields on terminating trajectories and on finite prefixes with prime starts. [Companion paper](../15-cubic-brauer-weight-one-collatz/paper.pdf)

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026CubicRankGains,
  author = {Leen, David},
  title = {{Independent Cubic Rank Gains and Exponential 3-Selmer Growth at Consecutive Collatz Records}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/05-cubic-rank-gains-collatz/paper.pdf}},
  year = {2026}
}
```
