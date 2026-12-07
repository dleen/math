# [Residual Spherical Unitarity and Satake Containment for Exceptional Langlands–Shahidi L-Functions](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Verification

The exact rational-arithmetic verifier is embedded in the LaTeX source. It checks both determinant branches, all 27 root-line exclusions, the degree-56 contact and alcove bounds, the degree-64 witness, and all 23 gradings. The analytic arguments and the reduction to finite face representatives are in the paper.

```sh
awk '/^# BEGIN PAPER 14 VERIFIER$/ { code=1; next } code' paper.tex | python3 -B -
```

Related preprint [Paper 13 on the $E_7/A_6$ exterior cube and $G_2$](../13-gl7-g2-residual-unitarity/).

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026ExceptionalResidualUnitarity,
  author = {Leen, David},
  title = {{Residual Spherical Unitarity and Satake Containment for Exceptional Langlands–Shahidi L-Functions}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/14-exceptional-residual-unitarity/paper.pdf}},
  year = {2026}
}
```
