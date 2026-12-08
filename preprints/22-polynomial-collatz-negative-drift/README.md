# [Divergence for Polynomial Collatz Maps with Negative Haar Drift](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Constructs a Haar-preserving polynomial Collatz map of drift $2/q-1$ over every finite field $\mathbb F_q$, with an explicit orbit tending to infinity in degree. In odd characteristic $p$, the orbit of $1+x^2-x^3$ for the multiplier $1-x^2$ has degree at least $(\bar c_p/p)n-C_p$ at every step $n$, where $\bar c_p$ is the mean of the least positive residues in the doubling orbit of $1$ modulo $p$ and $C_p=2\operatorname{ord}_p(2)\bar c_p-3$. The sharp ternary bound is $n/2+3/2$, attained at $n=5,9$.

A separate ternary map has a six-step divergence-or-periodicity criterion. Over $\mathbb F_2$, the fixed-divisor $x^2$ map with multiplier $(1+x)^3$ has drift $-1/2$ and explicit divergent returns, beginning with an exact 224-step replay. The paper also includes the exact Python checks for $p=3,5,7,11,13$.

## Lean 4 Verification

The six-step identity `S_iterate_six_iota`, the abstract ternary partial-sum lemma and Frobenius periodicity for the ternary linear operator are kernel-checked in the Collatz Conjecture Challenge library. The full dichotomy, the general-field extension, the degree bounds and the binary return have written proofs. [Formalization and audit record](https://github.com/dleen/collatz-conjecture/blob/1df750329bb32b704b90d9585be2bd4c401d242f/docs/formalization/f3-twin-renormalization.md)

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026PolynomialNegativeHaarDrift,
  author = {Leen, David},
  title = {{Divergence for Polynomial Collatz Maps with Negative Haar Drift}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/22-polynomial-collatz-negative-drift/paper.pdf}},
  year = {2026}
}
```
