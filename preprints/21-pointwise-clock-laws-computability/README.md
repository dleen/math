# [Pointwise Local Limit Laws, Rate Equivalences, and Computability of the Collatz Stopping-Time Histogram](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

The shortcut and ordinary Collatz clocks follow a Gaussian law with a periodic multiplier at **every central bin** on the basin of 1, on each fixed positive-density fate cell, and for the clock to the minimum over all starts. The odd-octave law has uniform absolute error. A fold of multiplication by three bounds each clock atom and gives sharp-order counts of large neighbouring jumps of each sign.

A finite-octave formula yields one-sided power rates on the fast half and at the peak. A two-sided power saving on the basin is equivalent to polynomial growth of the odd-step count of every convergent start. More generally, iterated logarithmic rates correspond to iterated exponential growth bounds. A computable onset exists exactly when the basin is decidable, equivalently when its density is computable. If Collatz holds, all these computability assertions hold. The finite-scale reciprocal corollary gives a common polynomial onset for a finite-scale lower bound on the number of odd safe predecessors.

Two short corollaries connect the original results to the numbered companion papers. [Paper 09](../09-dirichlet-cartier-basin-distance/paper.pdf) makes computability of the basin distance at a fixed computable real $\eta>1$ equivalent to the five conditions of the original computability theorem. [Paper 16](../16-frobenius-history-fields-collatz/paper.pdf), *Frobenius History Fields and an Exact Criterion for Reaching 1*, gives $\lfloor\log_2 h_{\min}(W_n)\rfloor=c(n)$ on the basin. The exact event equality transfers the printed shortcut local law, including its periodic modulation, uniform central-band relative error, and onsets, to dyadic least-relation-height bins. This transfer is conditioned on the basin and concerns the shortcut clock.

## Proof and verification

The final section identifies the written premises and audits the repairs following the two reviews of each source note. The atom constant is explicit up to an unevaluated pair-absorption constant. The qualitative limit has no numerical onset in the proof. The consolidated theorems and the two new corollaries are written proofs; no new Lean verification is claimed. The distance corollary invokes Paper 09 and the original five-way equivalence without reproving either. The relation-height corollary invokes the exact Paper 16 identity and incurs no approximation error. The companion papers are [Paper 19](../19-terminal-residue-cantor-support/paper.pdf) and [P03, the teeth law](../collatz-teeth/paper.pdf).

The four source notes are in `docs/notes/` at revision `c665b174993d860b3ed37f5c0001a0c6671dd450` of `agent/n01-1109` in the Collatz research repository.

- `clock-atom-bound-fold-20261108.md`
- `clock-every-bin-asymptotic-20261109.md`
- `clock-every-bin-rates-20261109.md`
- `clock-rates-and-stopping-times-20261109.md`

## Bibliography and limitations

The bibliography was checked against [Nikzad–Frinkle–Bagherzadeh, Hexagon 2611.00033v1](https://hexagonmath.org/2611.00033v1) and [lyapunov_weaver, rStation #196](https://rstation.ai/problems/collatz/papers/196), as well as the current companion manuscript titles. The finite-path four-thirds bound requires distinct inputs greater than 1 and inherits the source's stated finite record premises. Those sources are contextual comparisons here; no finite record premise is added to the local-law proof. Paper 09's projection identity is independent of this paper, so the reciprocal cross-citations do not create a circular proof.

The onset equivalences concern existence of algorithms with fixed constants, not an extracted numerical modulus or a polynomial bound for all convergent stopping counts. They do not establish decidability of the basin or computability of its density.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026PointwiseClockLaws,
  author = {Leen, David},
  title = {{Pointwise Local Limit Laws, Rate Equivalences, and Computability of the Collatz Stopping-Time Histogram}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/21-pointwise-clock-laws-computability/paper.pdf}},
  year = {2026}
}
```
