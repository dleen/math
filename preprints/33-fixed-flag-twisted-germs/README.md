# [Fixed-Flag Twisted Character Germs, Bi-Torsor Wavefront Collapse, and the GL₅ Speh Quotient for Every Odd Residual Characteristic](paper.pdf)

David Leen

December 8, 2026 · Preprint 33 · License: CC BY 4.0

## Results

- **Theorem A.** The twisted induced character germ is a sum over rational fixed isotropic flags. The outer factors are paired by inverse-transpose, and the residual middle factor contributes its twisted character. For trivial middle data the summands are ordinary induced characters evaluated at the square. Split even symmetric points have two maximal-plane summands. Nonsplit even symmetric points have an empty maximal-plane sum.
- **Theorem B.** Liu–Shahidi Conjectures 1.2 and 1.3 hold for all admissible pure pairs, with a trivial middle singleton in odd degree, over characteristic-zero local fields of every odd residual characteristic. Nilpotent induction gives the partition collapse on the pinned stabilizer. [Liu–Shahidi, §1](https://arxiv.org/html/2603.13465v2)
- **Theorem C.** For the GL₅ Speh quotient U(ρ, 2) × 1, the maximal twisted partition is [3,1,1]. The standard module has subregular coefficient −2d(ρ)/d(St₂) on the unique rational orbit with split Springer fibre and zero on the other subregular orbits. A split Bessel coefficient and localized transfer distinguish its subregular germ from the tempered submodule's. [Huntsinger, Proposition 1](https://doi.org/10.1090/S0002-9939-96-03183-8), [Roberts–Schmidt](https://arxiv.org/abs/1501.00221), [Oi](https://arxiv.org/abs/1804.10901v2)

## Scope

The pinned chart for a standard lift of even degree is symplectic. An actual symmetric even expansion is treated separately. A quasi-split nonsplit even orthogonal source with nontrivial discriminant has no full-degree pure pair because the standard determinant is nontrivial. For parameters with a genuine middle block, the fixed-flag formula retains the twisted middle coefficients as inputs.

## Python verification

The standard-library verifier checks flags and subregular Springer fibres over F₃, F₅ and F₇. It also checks the two rank-two partition chains and dimensions and paired transposes and collapses through GL₁₅.

```sh
python3.12 -B verify/verify.py
```

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026FixedFlagTwistedGerms,
  author = {Leen, David},
  title = {{Fixed-Flag Twisted Character Germs, Bi-Torsor Wavefront Collapse, and the GL5 Speh Quotient for Every Odd Residual Characteristic}},
  howpublished = {Preprint 33, \url{https://github.com/dleen/math/blob/main/preprints/33-fixed-flag-twisted-germs/paper.pdf}},
  year = {2026}
}
```
