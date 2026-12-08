# [Factor Complexity of Greedy β-Expansions in Every Algebraic Base and Exact-Overlap Transcendence](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

For greedy expansions of algebraic seeds in every real algebraic base $\beta>1$, the digit word is eventually periodic or its factor complexity satisfies $p(n)/n\to\infty$. The underlying tail-height theorem shows that an algebraic value at one contracting place of a word with finite lower linear complexity is a common number-field value at all contracting places.

For every archimedean-hyperbolic algebraic $t$ and finite alphabet in $\mathcal O_K$, a finite carry graph decides the exact-overlap dichotomy. Closed carries are integral even when $t$ has denominators. Without an overlap, every aperiodic word of finite lower linear complexity has transcendental sums at all contracting places. An overlap gives an aperiodic word of linear complexity with a common value in $K$. The paper includes eight exact examples and proves that a unit-modulus conjugate can force a nonregular overlap language for a bounded integer alphabet.

The moving-start theorem applies to finite alphabets in $K$. If $C$ and $E$ are the total logarithmic contraction at places agreeing and disagreeing with the chosen value, respectively, then $C,E>0$ and $w>E/C$ exclude all but finitely many length-$\lceil wb\rceil$ matches at starts $a<b$ with any fixed number of errors. For an aperiodic greedy expansion it suffices that $w>[\mathbb Q(\beta,x):\mathbb Q(\beta)]\log M(\beta)/\log\beta-1$. The digit-change count satisfies $\mathrm{Ch}(N)/\log N\to\infty$. If $E=0$, bounded-error matches have length $O_D(\log(b+2))$ and $\mathrm{Ch}(N)\gg N/\log N$.

For bounded integer digits the zero-language regularity criterion is due to Akiyama–Thuswaldner–Zaïmi and Šíma–Savický. The manuscript gives the number-field carry box and relates exact overlaps to multi-place transcendence. [Akiyama–Thuswaldner–Zaïmi, Theorem 3](https://arxiv.org/abs/1403.7480) · [Šíma–Savický, Theorem 3 and (95)](https://doi.org/10.1016/j.tcs.2018.02.028)

## Lean 4 Verification

[`lean/DleenMath/AlgebraicBaseComplexity.lean`](../../lean/DleenMath/AlgebraicBaseComplexity.lean) verifies the rational carry criterion, both rational residue tests, periodicity from finite tails in the absence of overlap, the overlap witness construction, rational-base nonperiodicity, and the complexity bound under polynomial state separation (Mathlib-only, Lean `v4.33.1`, zero `sorry`, zero custom axioms). The number-field coherence theorem, hyperbolic carry graph, and neutral-place nonregularity are proved in the text.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026AlgebraicBaseComplexity,
  author = {Leen, David},
  title = {{Factor Complexity of Greedy β-Expansions in Every Algebraic Base and Exact-Overlap Transcendence}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/01-algebraic-base-complexity/paper.pdf}},
  year = {2026}
}
```
