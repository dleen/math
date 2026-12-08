# [First-Passage Descent for Polynomial Collatz Starts at Integer and Prime Parameters](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Proves unconditional $O(\log M)$-step polylogarithmic ($< (\log M)^K$ outside $O_{P,A}((\log M)^{-A})$) and power-saving ($< P(m)^\varepsilon$ outside $O(M^{-c})$) first-passage descent on literal `Collatz.step` for every nonconstant polynomial $P \in \mathbb{Z}[x]$ with positive leading coefficient (including squares $m^2$) and for prime polynomials $P(p)$, via an abstract two-condition descent engine paired with self-contained Hensel fiber excision, Fejér localization, denominator-window Weyl differencing, and Chebyshev prime bounds (formally verified in Lean 4: `PassageDescentBook` + submodules, zero `sorry`, zero custom axioms). Includes uniform odd-progression short-interval descent, the nominal ballot survival bound $O(2^n n^{-3/2} 2^{-\kappa_* n})$, and the sharp two-square fibre cap.

For a fixed integer shift $D$ and radius $R$, the ordinary first-visit records of $P(m)$ and $P(m)+D$ on $[0,R]$ agree outside a fraction $O_{P,D,R}((\log M)^{-1/(2k_P)})$ on $[M,2M)$, where $k_P$ is the maximum local degree of $P$ on $\mathbb Z_2$. The exponent is $1/4$ for $m^2$ and $m^2+1$. The proof combines Paper P07's balanced-absorption tail with the sharp pullback bound $\lambda(P^{-1}E)\ll_P\lambda(E)^{1/k_P}$. [Paper P07](https://doi.org/10.5281/zenodo.23268755)

## Lean 4 Verification

Formalized in [`lean/Langlands/PassageDescentBook.lean`](../../lean/Langlands/PassageDescentBook.lean), [`lean/Langlands/PassageDescentBook/WeylAndCorollaries.lean`](../../lean/Langlands/PassageDescentBook/WeylAndCorollaries.lean), [`lean/Langlands/PassageDescentBook/PolynomialCorollaries.lean`](../../lean/Langlands/PassageDescentBook/PolynomialCorollaries.lean), [`lean/Langlands/PassageDescentBook/Ballot.lean`](../../lean/Langlands/PassageDescentBook/Ballot.lean), and [`lean/Langlands/TwoSquareSynchronization.lean`](../../lean/Langlands/TwoSquareSynchronization.lean) (Lean `v4.33.1`, zero `sorry`, zero custom axioms; audited in [`lean/AuditCollatzSuites.lean`](../../lean/AuditCollatzSuites.lean)).

The synchronization module verifies the conditional transport from balanced mergers to ordinary first-visit records, including the finite polynomial residue bound. The unconditional rate and the sharp critical-annulus estimate are proved in the manuscript using Paper P07's tail.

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
