# [First-Passage Descent for Polynomial Collatz Starts at Integer and Prime Parameters](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Proves unconditional $O(\log M)$-step polylogarithmic ($< (\log M)^K$ outside $O_{P,A}((\log M)^{-A})$) and power-saving ($< P(m)^\varepsilon$ outside $O(M^{-c})$) first-passage descent on literal `Collatz.step` for every nonconstant polynomial $P \in \mathbb{Z}[x]$ with positive leading coefficient (including squares $m^2$) and for prime polynomials $P(p)$, via an abstract two-condition descent engine paired with self-contained Hensel fiber excision, Fejér localization, denominator-window Weyl differencing, and Chebyshev prime bounds (formally verified in Lean 4: `PassageDescentBook` + submodules, zero `sorry`, zero custom axioms). Includes uniform odd-progression short-interval descent, the nominal ballot survival bound $O(2^n n^{-3/2} 2^{-\kappa_* n})$, and the `TwoSquareSynchronization` companion.

## Lean 4 Verification

Formalized in [`lean/Langlands/PassageDescentBook.lean`](../../lean/Langlands/PassageDescentBook.lean), [`lean/Langlands/PassageDescentBook/WeylAndCorollaries.lean`](../../lean/Langlands/PassageDescentBook/WeylAndCorollaries.lean), [`lean/Langlands/PassageDescentBook/PolynomialCorollaries.lean`](../../lean/Langlands/PassageDescentBook/PolynomialCorollaries.lean), [`lean/Langlands/PassageDescentBook/Ballot.lean`](../../lean/Langlands/PassageDescentBook/Ballot.lean), and [`lean/Langlands/TwoSquareSynchronization.lean`](../../lean/Langlands/TwoSquareSynchronization.lean) (Lean `v4.33.1`, zero `sorry`, zero custom axioms; audited in [`lean/AuditCollatzSuites.lean`](../../lean/AuditCollatzSuites.lean)).

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026PolynomialPassageDescent,
  author = {Leen, David},
  title = {{First-Passage Descent for Polynomial Collatz Starts at Integer and Prime Parameters}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/10-polynomial-collatz-passage-descent/paper.pdf}},
  year = {2026}
}
```
