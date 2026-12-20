# [Cubic Brauer Classes and Weight-One Cusp Forms on Terminating Collatz Trajectories](paper.pdf)

David Leen

December 7, 2026 · Revised December 20, 2026 · Preprint · License: CC BY 4.0

## Summary

For every finite number field $L$ containing $F_0=\mathbb Q(\zeta_3,\sqrt[3]2,\sqrt[3]3,\sqrt[3]5,\sqrt[3]7,\sqrt[3]{11})$, every $r\ge0$ and every $\varepsilon>0$, one positive first-hit Collatz trajectory reaching $1$ simultaneously realizes $r$ independent delayed cubic Brauer classes, nonzero full Haar Fourier coefficients in both inverse directions for its $r+1$ selected literal mark-ratio modes, normalized weight-one dihedral cusp forms for those exact rational radicands, and a complete terminal product whose every complex conjugate is within $\varepsilon$ of $1$.

The selected radicands $q_0,\ldots,q_r$ generate the **literal field** $M=L(\sqrt[3]{q_0},\ldots,\sqrt[3]{q_r})$ with $[M:L]=3^{r+1}$. For Paper 05's fixed curve $E:y^2-18xy+1950y=x^3$, the new written theorem proves

$$
\mathrm{corank}_{\mathbb Z_3}\mathrm{Sel}_{3^\infty}(E/M)-\mathrm{corank}_{\mathbb Z_3}\mathrm{Sel}_{3^\infty}(E/L)\ge3^{r+1}-1.
$$

Theorem 1.2 obtains this estimate by normalizing at $2,3,5$ with constants that are cubes in $L$. **Proposition 6.6** counts every lift of a cubic line through the five constant classes. At least 111 of the 243 lifts have negative sign. This improves the relative Selmer bound to $111(3^{r+1}-1)$ without enlarging $M$ or requiring $L/k$ to be Galois. Under the [number-field Selmer corank equality](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) it also bounds the Mordell–Weil gain. The [63-step example](../../research/bsd-collatz/fields.md) from 1,132,923 gives a conditional gain of at least 888 over $F_0$.

## Repeated marks and rational ranks

Theorem 9.1 bounds the number of distinct middles using one second-mark twist of rank $a$ by $2^a$. For $m$ distinct middles, 3-descent gives rank $\gg\sqrt m\log m$ for the signed sums. Proposition 9.2 improves this to $\gg m$ assuming truncated Vojta on a product of three projective lines. Proposition 9.4 uses rational rank equality and elliptic RH to distinguish the three possible tails by [finite prime sums](../../research/bsd-collatz/README.md). Boundedness on a subsequence for every start remains open.

## Prime starts and termination

A **separate finite-prefix theorem** replaces the written source condition $n\equiv0\pmod3$ by $n\equiv1\pmod3$. Calibration needs only $n\not\equiv2\pmod3$, and the resulting steering CRT class is reduced. Dirichlet therefore gives infinitely many prime starts with the finite-prefix Brauer, literal-field, weight-one and Selmer conclusions. Their termination, complete terminal Fourier support and terminal proximity are not claimed. The terminating trajectories instead use the exact terminating-residue theorem and padded quiet connector. The two constructions do not establish simultaneous primality and termination.

## Verification and sources

The earlier joint Brauer–Fourier–theta theorem and the concrete $63$-step control at $n=1132923$ are recorded as Lean-verified in the companion archive (`Langlands.JointBrauerOccurrence.joint_occurrence`, `Langlands.TerminalHecke`, `Langlands.SeamBrauerTheorem`, `Langlands.BrauerExample21787`; commit `c50b14b`, Lean `v4.33.1`, Mathlib `0df444a3`). The new Selmer theorem, its $r=0$ argument, and the reduced-class prime-start variant are **written proofs**, outside that pinned formalization scope. The pinned Lean steering class remains $0\pmod3$. The separate [Lean 4.36 module](../../lean/Langlands/SeamTwistRank.lean) checks finite identities, sign counting and grid bounds with explicit hypotheses. Its [statement comparison](../../research/bsd-collatz/compare_statement.py) checks the rational BSD definitions only. The external proof and Comparator were not run.

Published inputs are Deligne–Serre (1974, Theorems 4.1 and 4.6), Kani's *The space of binary theta series* (36 (2012), 501–534, published 2013), and Dokchitser–Dokchitser [0906.1815](https://arxiv.org/abs/0906.1815), Corollary 5.8, and [math/0610290](https://arxiv.org/abs/math/0610290), Lemma 4.14. The fixed-curve root-number formula is taken from [Paper 05](../05-cubic-rank-gains-collatz/paper.pdf) with its local-cube hypotheses explicitly enforced in Theorem 1.2. Proposition 6.6 extends the calculation at two and allows arbitrary signs on noncube classes at three. Deligne–Serre supplies the eigenform-to-Artin comparison; the theta construction supplies modularity. No primitive conductor or bad-prime Euler-factor assertion is added to the earlier good-prime endpoint.

Cubic reciprocity adapts TauCeti (`37c29af415b0e53426f94a3fd8d7de6849a984c4`, Apache 2.0); the Brauer tensor law adapts Xie–Zhang's `BrauerGroup` (`cae7d35558aa7ab03424fcdb834cce6e389b8c15`, Apache 2.0). The separate written-results section on prime-square inertia and fixed-orbit cusp estimates retains its stated classical inputs and open opposing estimate.

The [research note](../../research/bsd-collatz/README.md#checks-and-scope) gives reproduction commands for the interval calculation, local sign count and Lean audit.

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
