# [All-Rank Acceptability for Spin(n), GSpin(n), and Exceptional Groups](paper.pdf)

David Leen

December 8, 2026 · Preprint 34 · License: CC BY 4.0

## Result

**Theorem A** computes the global classes in the elementwise conjugacy fiber of a fixed compact Spin or GSpin morphism as a quotient of parity and sign groups. For reductive closures in characteristic zero, the actual-conjugacy test uses odd Jordan blocks at the eigenvalues +1 and −1. An explicit nonsemisimple SO₆ element distinguishes conjugacy under exterior Pin reflection from conjugacy to the negative spin lift.

**Theorem B** gives stable discrete unacceptable compact spin Weil parameters in all dimensions at least seven over dyadic fields of either characteristic, and in dimension eight at every nonarchimedean local field. For odd residue cardinality q and a ≥ 3, dimension 2ᵃ + 1 admits such a parameter exactly when q ≢ 1 modulo 2ᵃ. The master existence table also gives sufficient conditions for other dimensions with an odd factor.

**Theorem C** gives weakly equivalent exceptional Weil parameters that are simultaneously conjugate on every pair and fail on a triple. The split SO₁₀ control has a common infinitesimal parameter λ and distinct one-dimensional \(H_\lambda\)-orbits in \(V_\lambda\). Their nonzero vectors lie in the same ambient SO₁₀ nilpotent orbit, exchanged by a proper Weyl element that moves λ.

## Companion preprints

- [Preprint 27](../27-dyadic-spin7-spin8-acceptability/paper.pdf) gives the characteristic-zero dyadic Spin(7) construction, the type-II analysis and the Spin(8) triality examples.
- [Preprint 29](../29-two-level-weight-structure-bzsv/paper.pdf) gives the Vogan orbit-dimension formula and strict adjoint-transfer examples.

## Python Verification

The [verifier](verify/verify_all.py) uses the Python 3.12 standard library and requires assertions. It checks finite Weyl and Clifford comparisons, monomial cycle and code conditions, the exceptional ordered pairs and the SO₁₀ root calculation. The discarded affine model at q = 7 is an intentional negative control. The alternate model passes all eight required cosets.

~~~sh
python3.12 -B verify/verify_all.py
~~~

## Build

~~~sh
tectonic -X compile paper.tex
~~~

## Citation

~~~bibtex
@misc{Leen2026AllRankAcceptability,
  author = {Leen, David},
  title = {{All-Rank Acceptability for $\mathrm{Spin}(n)$, $\mathrm{GSpin}(n)$, and Exceptional Groups}},
  howpublished = {Preprint 34, \url{https://github.com/dleen/math/blob/main/preprints/34-all-rank-spin-acceptability/paper.pdf}},
  year = {2026}
}
~~~
