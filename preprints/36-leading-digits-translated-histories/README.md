# [Leading Digits and the Support of Translated Collatz Histories](paper.pdf)

David Leen · December 12, 2026 · Preprint 36 · [CC BY 4.0](../LICENSE)

[LaTeX](paper.tex) · [Metadata](zenodo.json) · [Exact checks](verify/verify_all.py)

## Main results

Count the nonzero coefficients at multiples of three after translating a Frobenius history. The count stabilizes on a hit and grows logarithmically on any other cycle. On escape the lower bound has a power of log X approximately 1.115465 at all large cutoffs and 1.299988 along a subsequence, each with a positive power of log log X. A recursive bound for small states also gives power savings for growing ordinary and signed digit budgets on every segment of distinct odd visits.

Write $a=\log_2(3/2)$ and let $\xi$ be binary entropy at $1/\log_2 3$. A Diophantine lower bound $\|q\log_2 3\|\gg q^{-\tau}$ gives the exponent $1+a/(\tau+\xi)$ and a further factor $(\log\log X)^{a/(2(\tau+\xi))}$. The all-cutoff specialization uses [Bondareva, Luchin and Salikhov, Theorem 1](https://doi.org/10.22405/2226-8383-2018-19-1-15-25). The subsequence uses only irrationality. Section 8 gives a second, explicit logarithm input. The cycle comparison in §3 uses the degree formula from Paper 35. The proof of the support trichotomy is independent of that comparison.

The results are written proofs. No Lean verification of this manuscript or resolution of the Collatz conjecture is claimed.

## Related papers

- [Paper 16](../16-frobenius-history-fields-collatz/paper.pdf) develops the original history field.
- [Paper 35](../35-translations-frobenius-histories/paper.pdf) is the companion study. Exact relative transcendence degree on escape and an eventual formula for finite degrees on periodic tails.

## Verification and build

The verifier recomputes the table in §9, tests residue counts of binary subsets and nonadjacent signed digits, and checks the small-state recursion on finite trajectories. These checks cover finite examples only. Use Python 3.12 and Tectonic from this directory.

~~~sh
python3 -B verify/verify_all.py
tectonic -X compile paper.tex
~~~

## Citation

~~~bibtex
@misc{Leen2026LeadingDigits,
  author = {Leen, David},
  title = {{Leading Digits and the Support of Translated Collatz Histories}},
  howpublished = {Preprint 36, \url{https://github.com/dleen/math/blob/main/preprints/36-leading-digits-translated-histories/paper.pdf}},
  year = {2026}
}
~~~
