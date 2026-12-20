# [Independent Cubic Rank Gains and Exponential 3-Selmer Growth at Consecutive Collatz Records](paper.pdf)

David Leen

December 7, 2026 · Revised December 20, 2026 · Preprint · License: CC BY 4.0

## Summary

Proves that consecutive dyadic first crossings of the Syracuse map occur at most in pairs, constructs at least $X^{1-\varepsilon}$ odd starts in $[X/2, X]$ with $m \gg_\varepsilon \log X$ disjoint consecutive record pairs whose pure cubic fields are jointly independent over $\mathbb{Q}(\zeta_3)$, shows that the fixed non-CM elliptic curve $E : y^2 - 18xy + 1950y = x^3$ gains Mordell–Weil rank $\ge 4m$ over $\mathbb{Q}(\zeta_3)$ ($\ge 2m$ over $\mathbb{Q}$), determines the exact global root numbers $w(E, \tau_a) = +1 \iff 3 \nmid v_5(a)$ across the full $\mathbb{F}_3$-span $V$ of the $2m$ radicals (giving analytic rank $\ge 2$ at every $5$-ramified record), and deduces an unconditional exponential $3^\infty$-Selmer corank gain $\mathrm{rk}_3(E/L) - \mathrm{rk}_3(E/k) \ge 3^{2m-1} - 1 + 4m$.

The explicit points give the linear rank bound. **Corollary 3.3** assumes the [announced number-field corank equality](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md). It gives Mordell–Weil gain at least $3^{2m-1}-1+4m$ over $k$ and half that bound in the real compositum over $\mathbb Q$. A marked positive-sign pure cubic gains at least two independent directions. The argument uses no analytic rank formula over a cubic field.

[Paper 15](../15-cubic-brauer-weight-one-collatz/paper.pdf) uses the same curve on terminating paths. See the [field comparison](../../research/bsd-collatz/fields.md) for the role of the constants already in the base field.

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
