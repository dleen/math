# [Exceptional Cylinders, Multifractal Spectrum, and Clock-Resolved Moments of the 3-Adic Syracuse Law](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Sequel to Tao (2022) and Paper P12 (`tilted-syracuse-laws`), backed by the 19-module Lean 4 suite `SyracuseMeasureBook` (zero `sorry`, zero custom axioms): proves sharp peak scaling $\max \mu_r([x]_m) \asymp (1-r)^m$ across $0 < r \le 8/15$, identifies the positive-limsup locus with the countable dense-in-units orbit of $-1$ and the minimum-lower-dimension locus as a dense $G_\delta$ set of Hausdorff dimension $0$, establishes the exact fair multifractal spectrum $\dim_{\mathrm{H}} E_\alpha = q\alpha - \log_3(2^q-1)$ on $(\log_3 2, \frac{4}{3}\log_3 2]$ (including the pressure-transition corner $\alpha_c = \frac{4}{3}\log_3 2$), proves two-sided second-moment brackets $m \ll \mathbb{E}_U[f_m^2] \ll m^{3/2}$ and $\sqrt{m} \ll \mathbb{E}_U[H_m^2] \ll m$, derives the all-geometric sharp child floor $b(r) = \frac{3r^3}{1+r^2+r^4}$, and proves via a kernel-checked mod-$81$ certificate that no slow-periodic unit (mean gap $\le 51/50$) can be a record root.

## Lean 4 Verification

Formalized across the 19-module suite rooted at [`lean/Langlands/SyracuseMeasureBook.lean`](../../lean/Langlands/SyracuseMeasureBook.lean) (`Peak`, `Endpoint`, `LocalDimension`, `Hausdorff`, `Multifractal`, `LowerTail`, `ClockIndependence`, `SecondMoment`, `Renewal`, `Certificate`, `Blocks`, `Surplus`; Lean `v4.33.1`, zero `sorry`, zero custom axioms; audited in [`lean/AuditCollatzSuites.lean`](../../lean/AuditCollatzSuites.lean)).

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026SyracuseExceptionalMoments,
  author = {Leen, David},
  title = {{Exceptional Cylinders, Multifractal Spectrum, and Clock-Resolved Moments of the 3-Adic Syracuse Law}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/11-syracuse-measure-exceptional-moments/paper.pdf}},
  year = {2026}
}
```
