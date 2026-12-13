# [Weight Separation of Periods, Finite-Prime Detection of Habiro–Bloch–Wigner Regulator Transcendence, and Weight-One Cyclosyntomic Injectivity](paper.pdf)

David Leen · December 13, 2026 · Preprint 42 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[TeX](paper.tex) · [Metadata](zenodo.json) · [Exact checks](verify/verify_all.py)

## What is conditional?

The paper compares two measurements of the rational rank of complex-conjugation differences in the third K-group. A period argument gives a transcendence degree. An arithmetic argument recovers the rank from finitely many residue symbols. The two arguments have separate hypotheses.

| Result | Dependencies |
|---|---|
| Proposition 2.1, one-motives | Period orbit bound (O), compatible one-motives and the claimed Mumford–Tate comparison at two. André supplies the motivic upper bound. |
| Theorem A and Corollary 3.2 | (O) for joint sums with compatible framing and independent dyadic classes in each twist. Odd zeta values also use the path presentation and density claims. The smallest odd gap is six. |
| Theorem B | (O) and the explicit simultaneous presentation and regulator normalization (B) in §4. The dyadic cycle isomorphism alone does not establish (B). |
| Theorem C | ERH for finite-order Hecke characters suffices for the rank window. Theorem B is needed only for its transcendence interpretation. Exclude the primes dividing the CGZ integer, torsion order or saturation index in §6. |
| Theorem D | Bouis–Gazda’s relative syntomic realization at an unramified prime and Leopoldt give injectivity. With their discriminant localization the degree-one target vanishes at ramified primes. The separate single-embedding logarithm claim uses weak p-adic Schanuel at any prime, over the embedded algebraic numbers. |

All OpenAI inputs are conditional. The December 11, 2026 statements were checked in the six manuscripts linked in references 17–22. Their upstream proofs have not been audited here. No release or DOI is implied.

## Exact arithmetic

The local conductor calculation and the finite examples in §§5 and 7 need no transcendence assumption or ERH. The verifier uses integer and rational arithmetic only. It checks the symbol boundaries in the three quadratic fields, evaluates the normalized cyclic product and its conjugate on degree-one primes, and recomputes the dependent columns from inverse shapes. The printed rows attain the upper bounds, so further rows cannot change the ranks.

Each output line gives the positive discriminant magnitudes of the quadratic generators, the test prime, the three certified floors of the Wesolowski window, a splitting prime, the image of the root of unity, the least roots specifying the quadratic embeddings, and the residue matrix over all sign choices. The moduli for the three floors are $\operatorname{rad}(m\mathcal O_{E_m})^3$, $m^2\mathcal O_{E_m}$ and $m^3\mathcal O_{E_m}$, respectively. The local tests include extra ramification and actual conductor-three classes. The tame-kernel orders used for admissibility come from the [Belabas–Gangl tables, p. 24](https://www.maths.dur.ac.uk/users/herbert.gangl/K2.pdf#page=24).

## Reproduction

Use Python 3.10 or later with assertions enabled. Tectonic needs its usual LaTeX bundle.

```sh
python3 -B verify/verify_all.py
tectonic -X compile paper.tex
```

## Citation

David Leen. *Weight Separation of Periods, Finite-Prime Detection of Habiro–Bloch–Wigner Regulator Transcendence, and Weight-One Cyclosyntomic Injectivity*. Preprint 42, December 13, 2026.

