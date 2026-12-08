# [Extremal Lattice Skewness of Overlapping Binary Windows](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

For $N$ consecutive length-$\ell$ windows of one binary word, the smallest first dual minimum of the affine relation lattice satisfies $\log D(\ell,N)=-\tfrac12\ell\log\ell+(\log 2)\ell+o(\ell)$ uniformly for $N\ge\ell+2$. The same rate holds with full affine rank, pairwise distinct windows and no period below $N$ through $N=\exp(\ell^{1/3}/(16\log\ell))$. One infinite aperiodic word works along a common sequence of widths throughout this range. For $\ell\ge2$ at $N=2^\ell$, the distinct-window minimum is at least $1/2$.

For every integer $d\ge1$ and odd prime $p$, the square Hankel corollary constructs a binary matrix of order $\ell=d(8p+1)$ with rational nullity exactly $d$ and $\|B\|_1\ge M=(p^{2p}-1)/(p^2-1)$ for every nonzero integral kernel vector. The complete proof appends one unmodified period to the once-flipped $4p$-bit block, interlaces zeros, and dilates at indices $dj+d-1$. It gives the full kernel and permits placement at any specified nonnegative start in an infinite binary word.

For $q=\ell/d=8p+1$, $\log M=(q/4)\log q-(q/4)\log8+O(\log q)$. This matches the order of Paper 25's Appendix A, Lemma A.1 bound when $\log(\ell/d)$ is comparable to $\log\ell$, including fixed $d$. It does not prove uniform sharpness when $d$ varies independently: for fixed $p$, dilation leaves the shortest integral kernel norm unchanged. No dynamical admissibility is asserted.

## Proof dependencies

The proof is self-contained. It uses Hadamard's inequality for signed cofactors, quadratic Gauss sums, cyclotomic congruences, sparse periodic markers, and elementary prime counting. The provenance section identifies the refereed source constructions. The finite witness table can be reproduced with integer determinants and a gcd. The literature comparison identifies Graham–Sloane Theorems 3 and 5 and Danesh–Bianchetti (2026), DOI [10.59973/ipil.433](https://doi.org/10.59973/ipil.433), on determinant extrema at orders 16 and 17; those results are background, not premises of the Hankel corollary.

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
