# [Exact Interval Endpoints for Fractional Parts of $\xi(p/q)^n$, Bounded-Error Near-Repetitions, and Sparse Odd Times in $\lceil5Y/2\rceil$](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Proves exact closed-arc nonconfinement at length $1/p$ for $p/q$ and $(1+\rho-\rho^2)/p$ for $-p/q$, where $\rho=q/p$, for all nonzero real multipliers and coprime $p>q\ge2$. A finite sparse congruence excludes boundedly many errors in local repetitions with moving starts. A second proof uses two return words without the Subspace Theorem. Uniform enlargement of the positive endpoint is equivalent to finding two unit carries at bounded distance in every unbounded binary-carry orbit. For every odd $p\ge5$ and fixed $K\ge1$, counting signed integer starts for $\lceil pY/2\rceil$ whose odd times are more than $K$ apart gives a power saving beyond the binary digit horizon. For $p=5$ and $K=1,2$, the count at length $(1+1/100)\log_2 X$ is at most $X^{\theta_K-1/2000}$ for $\log_2 X\ge10^8$, with $\theta_K$ the sparse shift entropy in bits. On shorter windows, each prescribed parity continuation has asymptotically its fair-coin probability conditional on the first $m$ parities being $K$-sparse. The manuscript includes the exact integer checks for the explicit constants. For $\lceil5Y/2\rceil$, every nonzero integer start has at least $c(\log N)^2/\log\log N$ odd terms before time $N$ for all sufficiently large $N$. Prescribed arithmetic-progression and Sturmian gaps force large initial height, and generalized Morse gaps are excluded for every odd numerator.

## Lean 4 Verification

The proofs are given in [the manuscript](paper.pdf). This preprint has no accompanying Lean 4 formalization.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026ExactIntervalEndpoints,
  author = {Leen, David},
  title = {{Exact Interval Endpoints for Fractional Parts of $\xi(p/q)^n$, Bounded-Error Near-Repetitions, and Sparse Odd Times in $\lceil5Y/2\rceil$}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/18-exact-interval-endpoints-near-repetitions/paper.pdf}},
  year = {2026}
}
```
