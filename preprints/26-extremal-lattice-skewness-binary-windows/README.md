# [Extremal Lattice Skewness of Overlapping Binary Windows](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

For $N$ consecutive length-$\ell$ windows of one binary word, the smallest first dual minimum of the affine relation lattice satisfies $\log D(\ell,N)=-\tfrac12\ell\log\ell+(\log 2)\ell+o(\ell)$ uniformly for $N\ge\ell+2$. The same rate holds with full affine rank, pairwise distinct windows and no period below $N$ through $N=\exp(\ell^{1/3}/(16\log\ell))$. One infinite aperiodic word works along a common sequence of widths throughout this range. For $\ell\ge2$ at $N=2^\ell$, the distinct-window minimum is at least $1/2$.

## Proof dependencies

The proof is self-contained. It uses Hadamard's inequality for signed cofactors, quadratic Gauss sums, cyclotomic congruences, sparse periodic markers, and elementary prime counting. The provenance section identifies the refereed source constructions. The finite witness table can be reproduced with integer determinants and a gcd.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026ExtremalLatticeSkewness,
  author = {Leen, David},
  title = {{Extremal Lattice Skewness of Overlapping Binary Windows}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/26-extremal-lattice-skewness-binary-windows/paper.pdf}},
  year = {2026}
}
```
