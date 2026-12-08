# [Archimedean Clustering and Exponential Growth of Elliptic Division Fields](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Proves that any $N$ physical plus marks at distinct dyadic levels in $[\lceil J/2 \rceil, J]$ generate a joint $3^n$-division field of degree at least $2^{N/12 - 1}$ over the fixed-derived base $K_\ell = T\operatorname{Fix}(G_F^{(\ell+1)})$ at exact logarithmic depth $n = C_\ell + c_1 + \lceil \frac{1}{2}\log_3(8\max(r,1)J/c_h)\rceil$ with halved derived delay $C_\ell = 2a(2^\ell - 1)$ (using a single common anchor and the Lean-4-verified open-ball packing theorem of Paper 03). The same exponential degree bound holds over the Kummer-paid base $T F^{\mathrm{ab}} F^{\mathrm{Kum}} \subseteq K_1$. For one full division fibre on a receiver of dimension $g$, counting the affine Galois action gives $g\gg_F\sqrt{N/\log(NJ+2)}$. If the receiver's full $3$-power torsion has finite degree over the comparison field, the bound improves to $g\gg_F N/\log(NJ+2)$. On complete admitted bands the corresponding bounds are $g\gg_F\sqrt J$ and $g\gg_F J$ by common-cubeclass repulsion and separation of distinct character spaces.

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
