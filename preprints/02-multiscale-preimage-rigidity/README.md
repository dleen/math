# [Multi-Scale Preimage Rigidity on Compact Abelian Groups: Polynomial-Logarithmic Gauges, Diophantine Genericity, Entropy Dimension, and Mahler Boundaries](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

The compact-group covering law gives full Hausdorff dimension on tori and a full-dimensional intersection with the simultaneous Diophantine and quantitative-normality generic set on the circle. A stationary fair backward path law strengthens the critical gauge to infinite Hausdorff measure for $k=|A|-1\ge1$ under the stated kernel-separation hypothesis. In the circle and function-field models it also yields divergence of $n^kN^{-n}N_n(B)$. Countable overlap with the kernel translate gives a central binomial occupancy bound and an atomless stationary marginal satisfying $D_*\mu=(\mu+E_*\mu)/2$.

The forward core gives circle witnesses of measures $7/18$ and $3/8$, with a shared fixed core of measure $53/144$. The exact certificates in the paper give a $117$-interval circle survivor of measure $23873/73728<1/3$, a function-field survivor of measure $3621/16384$, and forced return loops certifying $35$ full cylinders in every closed sub-survivor of the depth-$7$ example.

## Lean 4 Verification

The existing formal results are in [MultiScaleRigidityBook.lean](../../lean/DleenMath/MultiScale/MultiScaleRigidityBook.lean) and [MultiScaleDeepBook.lean](../../lean/DleenMath/MultiScale/MultiScaleDeepBook.lean). [ForwardCoreAndThin.lean](../../lean/DleenMath/MultiScale/ForwardCoreAndThin.lean) verifies closure, complement duality, the decreasing forward-core iterates and their survivor intersection, and the exact closed circle witnesses $B_{144}$ and $B_{288}$ with their measures. These modules use Mathlib and Lean `v4.33.1` with zero `sorry` and zero custom axioms.

The infinite-gauge and thin-survivor theorems and the forced-loop criterion have written proofs. The shared core, the smaller circle and function-field witnesses, and the depth-$7$ forced-loop certificate were checked by exact Python arithmetic.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026MultiScaleRigidity,
  author = {Leen, David},
  title = {{Multi-Scale Preimage Rigidity on Compact Abelian Groups: Polynomial-Logarithmic Gauges, Diophantine Genericity, Entropy Dimension, and Mahler Boundaries}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/02-multiscale-preimage-rigidity/paper.pdf}},
  year = {2026}
}
```
