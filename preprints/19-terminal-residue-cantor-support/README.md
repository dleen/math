# [Closed-Support Nullity, Critical Gauge, and Cantor Geometry of the Collatz Terminal Residue Law](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

The closed support of the root-one terminal residue law is a Lebesgue-null Cantor set of Hausdorff dimension one. An unused sibling pays for each residue increment through the reciprocal floor for safe predecessors. Every positive-mass minimum cell has a singular continuous law, a sigma-finite carrier at the gauge $t\sqrt{\log(1/t)}$, and a sharp fixed-mass bin count at every sufficiently fine scale. The paper proves a power bound for interval mass and for the minimum tail, constructs the boundary law on the predecessor tree, and derives qualitative shortcut teeth and the narrow-window empty-bin limit without an orbit census. It also proves unconditional reciprocal-sum caps and a located gap interval under Roosendaal's delay-record premise (DR).

For every positive-mass cell, the normalized terminal law folded modulo one is almost surely transcendental, absolutely normal with empirical digit and overlapping-word errors $O(\sqrt{\log n/n})$, and of irrationality exponent two. On one full-measure set, each member of any fixed countable family with $\sum_q qg_+(2\psi_j(q))<\infty$ has only finitely many closed approximations $|x-a/q|\le\psi_j(q)$, including zero-radius cases. Here $g_+(0)=0$ and any fixed positive nondecreasing extension is used beyond its small-scale formula. A self-contained heavy-bin covering proof gives both entropy dimensions one. Burton–Juschenko Theorem 0.1 then gives weak Haar convergence along a selected subsequence of each sublacunary multiplier set, including the primes.

A brief corollary cites [Paper 09](../09-dirichlet-cartier-basin-distance/paper.pdf)'s theorem “Normalized basin masses and terminal residues”: its critical projection sampler converges to cylinder masses $m_v/h$ and terminal law $\nu/h$, hence to the normalized folded root law after folding. The exceptional covers come from [Paper 02](../02-multiscale-preimage-rigidity/paper.pdf), distinct from the older Brownian-motion input called P02 in this manuscript.

## Proof and Verification

The proof of the harmonic reciprocal floor is included with its finite marked-reserve inputs stated explicitly. The Appendix A proof gives the Bernstein maximal good-prefix estimate, the uniform coarse comparison, and the compact range of source exponents. The preprint uses the stated P01–P03, P05, and Mazur inputs. The analytic deductions are written proofs. The reciprocal caps and the avoiding-$5$ maximum use exact finite calculations. The comparison of the delay at the record with all earlier starts remains an external premise. The existence of a carrier of positive finite Hausdorff measure at the critical gauge remains open.

## Sources and Scope

[Burton–Juschenko, arXiv:2610.07317](https://arxiv.org/abs/2610.07317), Theorem 0.1, requires a Borel probability measure on the circle and a sublacunary multiplier set; no invariance is required. The entropy proof applies to the actual folded cell measure: heavy dyadic bins have a gauge-null limsup, so their mass tends to zero. Gauge domination alone does not supply a Frostman interval cap. The subsequence may depend on the cell and multiplier set; no rate, full-sequence, pointwise, or total-variation convergence is claimed. These are written proofs, not new Lean verification.

[Nikzad–Frinkle–Bagherzadeh, Hexagon 2611.00033v1](https://hexagonmath.org/2611.00033v1), Corollary 2.21 and Theorem 2.22, give the sharp positive residue bound under published finite delay and residue records; [rStation 196](https://rstation.ai/problems/collatz/papers/196), Theorem 1, has an alternative positive proof assuming the strict delay record. These records were not independently certified here and are not needed for the new arithmetic or entropy theorem. The Hexagon identifier is not an arXiv identifier.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026TerminalResidueSupport,
  author = {Leen, David},
  title = {{Closed-Support Nullity, Critical Gauge, and Cantor Geometry of the Collatz Terminal Residue Law}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/19-terminal-residue-cantor-support/paper.pdf}},
  year = {2026}
}
```
