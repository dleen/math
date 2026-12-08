# [Whole-Descent Benford's Law, Orbit Ergodicity, and Parity Genericity for the Collatz Map](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Stops each Collatz orbit immediately before its first attained minimum. In natural density, Syracuse valuation blocks satisfy the geometric product law for every square-integrable block test, and shortcut logarithmic mantissas and forward parity words jointly satisfy the product of Lebesgue and fair-coin measure in every fixed real base $B>1$. These limits hold in relative density on fixed arithmetic progressions and finite initial parity cylinders. The paper also gives a deterministic matched-base discrepancy bound $O(N^{-1/8.616}(\log N)^2)$ on distinct orbit segments and an exact base-$3$ log-floor identity for cycles.

## Proof dependencies

The density results use frequency-zero landing comparison, a tail bound for the orbit minimum, and finite-window geometric coupling from [P01](https://doi.org/10.5281/zenodo.23046896) and [P02](https://doi.org/10.5281/zenodo.23269488). The deterministic exponent uses Rhin's estimate for linear forms in $\log 2$ and $\log 3$.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026WholeDescentBenford,
  author = {Leen, David},
  title = {{Whole-Descent Benford's Law, Orbit Ergodicity, and Parity Genericity for the Collatz Map}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/23-whole-descent-benford-ergodicity/paper.pdf}},
  year = {2026}
}
```
