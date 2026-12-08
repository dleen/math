# [Archimedean Clustering and Exponential Growth of Elliptic Division Fields](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Proves that any $N$ physical plus marks at distinct dyadic levels in $[\lceil J/2 \rceil, J]$ generate a joint $3^n$-division field of degree at least $2^{N/12 - 1}$ over the fixed-derived base $K_\ell = T\operatorname{Fix}(G_F^{(\ell+1)})$ at exact logarithmic depth $n = C_\ell + c_1 + \lceil \frac{1}{2}\log_3(8\max(r,1)J/c_h)\rceil$ with halved derived delay $C_\ell = 2a(2^\ell - 1)$ (using a single common anchor and the Lean-4-verified open-ball packing theorem of Paper 03). The same exponential degree bound holds over the Kummer-paid base $T F^{\mathrm{ab}} F^{\mathrm{Kum}} \subseteq K_1$.

For one receiver point after any finite extension of $K_\ell$, the rank $R$ of an abelian source Kummer tower contained in its full division tower satisfies $R\le 2g$. The proof bounds the abelianization of the affine Galois Lie algebra. A simultaneous $\mathfrak{sl}_2^s$ quotient gives $R+2s\le 2g$ by the polarization pairing. Uniform admission and separation of distinct cubic characters yield $g\ge\lceil N/(60\cdot 3^{a_T})\rceil$ on all sufficiently high physical bands, with $a_T$ the dimension of the kernel on rational cubeclasses over $T$. A complete band requires $g\gg_F J$, and the product of the $N$ source curves realizes linear order.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026ClusteredDivisionFields,
  author = {Leen, David},
  title = {{Archimedean Clustering and Exponential Growth of Elliptic Division Fields}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/07-clustered-points-division-fields/paper.pdf}},
  year = {2026}
}
```
