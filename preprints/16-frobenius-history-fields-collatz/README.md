# [Frobenius History Fields and an Exact Criterion for Reaching 1](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

For the shortcut Collatz map, the Frobenius history $W_n(z)=\sum_{j\ge0:\,T^j(n)\text{ odd}}z^{2^jT^j(n)}$ is algebraic over $K=\mathbb F_2(z)$ exactly when its orbit is eventually periodic, with degree $2^p$ for least eventual period $p$. The fixed Artin–Schreier element $A=\sum_{j\ge0}z^{2^j}$ belongs to $K_n=K(W_n)$ exactly when $n$ reaches $1$. A supplied polynomial relation has a sharp finite decision test. The first shortcut hit clock is exactly $\lfloor\log_2 h_{\min}\rfloor$, even when all relation degrees in $W_n$ are allowed. The joint theory identifies field intersection with orbit meeting and classifies edge-algebra endomorphisms as component flips.

The new written extensions establish:

- **Every central height band.** Paper 21's shortcut-clock local law transfers exactly to $2^k\le h_{\min}<2^{k+1}$ on the basin of $1$. The formula retains the exact periodic multiplier $\Omega_\lambda(k-\log_2X)$, $\lambda=\log_2 3$, and two-sided uniform relative $o(1)$ at every central integer $k$. No power rate or computable onset is asserted.
- **Arbitrary polynomial-state histories.** For every prime power $q$ and arbitrary $f_j\in\mathbb F_q[x]$, the series $\mathcal H=\sum_{j\ge0}z^{q^j}f_j(x)^{q^j}$ is algebraic over $\mathbb F_q(x,z)$ exactly when $(f_j)$ is eventually periodic. Slicing first at $z^{q^n+a}$ and then by $x$-exponents modulo $q^n$ yields a fixed finite-field recurrence; no degree bound on the sequence is assumed.
- **Divergence and the meeting boundary.** Paper 22's divisor-$x$ divergent orbit gives a transcendental history at every prime (negative Haar drift for odd primes, zero for this binary map). For $q>2$, the seeds $1+c(1-x)x^2$, $c\in\mathbb F_q^\times$, have pairwise disjoint divergent orbits, but their history fields satisfy $E_c\cap E_d=\mathbb F_q(x,z,H_1^q-H_1)$ for $c\ne d$. The identity $H_c=cH_1+(1-c)\sum_jz^{q^j}$ exhibits why injective polynomial coefficients do not replace the integer meeting theorem's injective odd-part monomial tags.

Section 6 gives the full formulas, proofs, hypotheses and source attributions, including Lagarias, Stérin–Woods, Albayrak–Bell, and Adamczewski–Bell–Smertnig. The analytic transfer uses [Paper 21, “Every central bin”](../21-pointwise-clock-laws-computability/paper.tex); the polynomial application uses [Paper 22, “The two-step induction over any field”](../22-polynomial-collatz-negative-drift/paper.tex).

## Formal Verification

The original classification, unit criterion, finite relation test, quartic clock and joint-structure results have a reported Lean 4 verification at companion source commit `c50b14b` (Lean `v4.33.1`, Mathlib `0df444a3`, zero `sorry`, standard axioms only). The manuscript maps these results to their declarations, including `HistoryClassification`, `HistoryUnitCriterion`, `HistoryRelationDecision`, `HistoryQuarticClock`, `UnitSubfield`, `JointFieldMeeting`, `JointPresentation`, and `JointAutomorphisms`. The collection now contains these modules under [`lean/Langlands/`](../../lean/Langlands/).

Section 6's height-band law, arbitrary polynomial-history criterion, divergent-history application, and exact scaling intersection are written proofs outside that verification. This revision claims no new Lean build or axiom audit.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026FrobeniusHistoryFields,
  author = {Leen, David},
  title = {{Frobenius History Fields and an Exact Criterion for Reaching 1}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/16-frobenius-history-fields-collatz/paper.pdf}},
  year = {2026}
}
```
