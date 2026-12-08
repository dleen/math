# [Gaussian but not locally Gaussian: the teeth of the Collatz stopping-time histogram](paper.pdf)

David Leen

Published on Zenodo: 2026-10-09 (v1) · DOI: [10.5281/zenodo.23252397](https://doi.org/10.5281/zenodo.23252397) · License: CC BY 4.0

Computational supplement: [DOI 10.5281/zenodo.23252399](https://doi.org/10.5281/zenodo.23252399).

## Summary

The terminal-residue law gives a periodic modulation of the Collatz first-arrival histogram. For the ordinary clock on the full convergent basin, the computation-free product bound $B_0=(10/9)e^{5/3}<6$ gives an asymptotic $\ell^1$ distance of at least $(\sqrt{6/B_0}-1)^2/5>1.9661\times10^{-5}$ from every slowly varying family. Every window $[X,(1+\delta)X)$ with $0<\delta<6/B_0-1\approx0.019928255$ has a positive limiting proportion of empty central ordinary bins.

The shortcut-clock estimates use the computational supplement. A computation-free uniform residue cap below $3$ remains open.

## Build

```sh
tectonic -X compile collatz-teeth.tex
mv collatz-teeth.pdf paper.pdf
```

## Citation

```bibtex
@misc{Leen2026_collatz_teeth,
  author = {Leen, David},
  title = {{Gaussian but not locally Gaussian: the teeth of the Collatz stopping-time histogram}},
  year = {2026},
  publisher = {Zenodo},
  doi = {10.5281/zenodo.23252397},
  url = {https://doi.org/10.5281/zenodo.23252397}
}
```
