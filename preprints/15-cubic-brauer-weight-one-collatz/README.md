# [Cubic Brauer Classes and Weight-One Cusp Forms on Terminating Collatz Trajectories](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

For every finite number field $L$ containing $F_0=\mathbb Q(\zeta_3,\sqrt[3]2,\sqrt[3]3,\sqrt[3]5,\sqrt[3]7,\sqrt[3]{11})$, every $r\ge0$ and every $\varepsilon>0$, one positive first-hit Collatz trajectory reaching $1$ simultaneously realizes $r$ independent delayed cubic Brauer classes, nonzero full Haar Fourier coefficients in both inverse directions for its $r+1$ selected literal mark-ratio modes, normalized weight-one dihedral cusp forms for those exact rational radicands, and a complete terminal product whose every complex conjugate is within $\varepsilon$ of $1$.

The selected radicands $q_0,\ldots,q_r$ generate the **literal field** $M=L(\sqrt[3]{q_0},\ldots,\sqrt[3]{q_r})$ with $[M:L]=3^{r+1}$. For Paper 05's fixed curve $E:y^2-18xy+1950y=x^3$, the new written theorem proves

$$
\operatorname{corank}_{\mathbb Z_3}\operatorname{Sel}_{3^\infty}(E/M)-\operatorname{corank}_{\mathbb Z_3}\operatorname{Sel}_{3^\infty}(E/L)\ge3^{r+1}-1.
$$

The proof clears valuations at $2,3,5$, adjusts the $3$-adic unit by a power of $7$, and uses that all these multipliers are cubes in $L$. Paper 05's root-number proposition and completed global Artin induction give sign $-1$ for every normalized cubic character over $k=\mathbb Q(\zeta_3)$ and its inverse, on every projective line. This does not assert those signs for the unadjusted $q_i$ over $k$. Dokchitser–Dokchitser's unconditional $3$-isogeny parity and rational Selmer control give the corank bound, including for non-Galois $L/k$. This is a Selmer-corank theorem, without an asserted Mordell–Weil rank bound. For $r=0$, one extra delayed site is constructed and discarded; its nonzero Brauer symbol certifies that $q_0$ is a noncube, giving degree $3$ and relative corank at least $2$.

## Prime starts and termination

A **separate finite-prefix theorem** replaces the written source condition $n\equiv0\pmod3$ by $n\equiv1\pmod3$. Calibration needs only $n\not\equiv2\pmod3$, and the resulting steering CRT class is reduced. Dirichlet therefore gives infinitely many prime starts with the finite-prefix Brauer, literal-field, weight-one and Selmer conclusions. Their termination, complete terminal Fourier support and terminal proximity are not claimed. The terminating trajectories instead use the exact terminating-residue theorem and padded quiet connector. The two constructions do not establish simultaneous primality and termination.

## Verification and sources

The earlier joint Brauer–Fourier–theta theorem and the concrete $63$-step control at $n=1132923$ are recorded as Lean-verified in the companion archive (`Langlands.JointBrauerOccurrence.joint_occurrence`, `Langlands.TerminalHecke`, `Langlands.SeamBrauerTheorem`, `Langlands.BrauerExample21787`; commit `c50b14b`, Lean `v4.33.1`, Mathlib `0df444a3`). The new Selmer theorem, its $r=0$ argument, and the reduced-class prime-start variant are **written proofs**, outside that pinned formalization scope. The pinned Lean steering class remains $0\pmod3$. This revision inspected its exact dynamics and terminating-source definitions; it did not recompile Lean.

Published inputs are Deligne–Serre (1974, Theorems 4.1 and 4.6), Kani's *The space of binary theta series* (36 (2012), 501–534, published 2013), and Dokchitser–Dokchitser [0906.1815](https://arxiv.org/abs/0906.1815), Corollary 5.8, and [math/0610290](https://arxiv.org/abs/math/0610290), Lemma 4.14. The fixed-curve root-number formula is taken from [Paper 05](../05-cubic-rank-gains-collatz/paper.pdf) with its local-cube hypotheses explicitly enforced. Deligne–Serre supplies the eigenform-to-Artin comparison; the theta construction supplies modularity. No primitive conductor or bad-prime Euler-factor assertion is added to the earlier good-prime endpoint.

Cubic reciprocity adapts TauCeti (`37c29af415b0e53426f94a3fd8d7de6849a984c4`, Apache 2.0); the Brauer tensor law adapts Xie–Zhang's `BrauerGroup` (`cae7d35558aa7ab03424fcdb834cce6e389b8c15`, Apache 2.0). The separate written-results section on prime-square inertia and fixed-orbit cusp estimates retains its stated classical inputs and open opposing estimate.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026CubicBrauerWeightOne,
  author = {Leen, David},
  title = {{Cubic Brauer Classes and Weight-One Cusp Forms on Terminating Collatz Trajectories}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/15-cubic-brauer-weight-one-collatz/paper.pdf}},
  year = {2026}
}
```
