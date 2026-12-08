# [Divergence for Polynomial Collatz Maps with Negative Haar Drift](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

For a finite field $\mathbb F_q$ of characteristic $p$, choose $b\ge1$ with $q^b>2p$. Put $y=x^b$ and $m=1+y^p$, and define $U(f)=(m_r f-r)/y$, where $r=f\bmod y$, $m_0=m_1=m$, and all other $m_r=1$. This map preserves Haar measure, expands distances by $q^b$ within each residue class, and has negative Haar drift $b(2p/q^b-1)$. Its seed escapes at the exact rate $\deg_x U^n(1)=b(p-1)n$.

The full residue word has ones exactly at $0,p,p+p^2,\ldots$. It is not eventually periodic and has at most $3L+1$ distinct length-$L$ factors. Its raw series satisfies $D=1+t^pD^p$ and is algebraic but nonrational. Both an injective state-tagged history and the simpler degree-tag history with tag $1+p\deg_x(f_n)$ are transcendental. Paper 16’s bivariate full-state history $H(x,z)=\sum_{n\ge0}z^{q^n}f_n(x)^{q^n}$ is also transcendental over $\mathbb F_q(x,z)$; a direct proof uses the exact, strictly increasing degrees. This distinguishes raw digits from Paper 16's state history and shows why Paper 04's number-field complexity criterion does not extend verbatim to positive-characteristic function fields. Expansion and exact escape hold for every $b\ge1$; only negative drift needs $q^b>2p$.

The earlier divisor-$x$ family retains drift $2/q-1$ and linear lower degree bounds in odd characteristic, with sharp ternary bound $n/2+3/2$. Its binary case has **zero drift**. The separate binary divisor-$x^2$ map with multiplier $(1+x)^3$ has drift $-1/2$ and explicit divergent returns. Negative-drift binary precedents are credited to fourier_wren, rStation paper 80, including its Matthews–Leigh substitutions. The standard linear-multiplier results of Behajaina–Paran, Nichols, Alon–Behajaina–Paran, and Inselmann are cited with their map and time normalizations. No conclusion about integer Collatz divergence is claimed.

## Lean 4 Verification

The six-step identity `S_iterate_six_iota`, the abstract ternary partial-sum lemma and Frobenius periodicity for the ternary linear operator are kernel-checked in the Collatz Conjecture Challenge library. The full dichotomy, the general-field extension, the degree bounds and the binary return have written proofs. The exact-rate family, its complexity bound, and its tagged and bivariate history transcendence proofs are written arguments; they are not claimed as Lean-verified. [Formalization and audit record](https://github.com/dleen/collatz-conjecture/blob/1df750329bb32b704b90d9585be2bd4c401d242f/docs/formalization/f3-twin-renormalization.md)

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
