# [Pointwise Local Limit Laws, Rate Equivalences, and Computability of the Collatz Stopping-Time Histogram](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

The shortcut and ordinary Collatz clocks follow a Gaussian law with a periodic multiplier at **every central bin** on the basin of 1, on each fixed positive-density fate cell, and for the clock to the minimum over all starts. The odd-octave law has uniform absolute error. A fold of multiplication by three bounds each clock atom and gives sharp-order counts of large neighbouring jumps of each sign.

A finite-octave formula yields one-sided power rates on the fast half and at the peak. A two-sided power saving on the basin is equivalent to polynomial growth of the odd-step count of every convergent start. More generally, iterated logarithmic rates correspond to iterated exponential growth bounds. A computable onset exists exactly when the basin is decidable, equivalently when its density is computable. If Collatz holds, all these computability assertions hold. Corollary 7 gives a common polynomial onset for a finite-scale lower bound on the number of odd safe predecessors.

## Proof and verification

Section 6 identifies the written premises and audits the repairs following the two reviews of each source note. The atom constant is explicit up to an unevaluated pair-absorption constant. The qualitative limit has no numerical onset in the proof. The consolidated theorems are written proofs. The companion papers are [Paper 19](../19-terminal-residue-cantor-support/paper.pdf) and [P03, the teeth law](../collatz-teeth/paper.pdf).

The four source notes are in `docs/notes/` at revision `c665b174993d860b3ed37f5c0001a0c6671dd450` of `agent/n01-1109` in the Collatz research repository.

- `clock-atom-bound-fold-20261108.md`
- `clock-every-bin-asymptotic-20261109.md`
- `clock-every-bin-rates-20261109.md`
- `clock-rates-and-stopping-times-20261109.md`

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
