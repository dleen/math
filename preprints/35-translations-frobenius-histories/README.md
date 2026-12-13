# [Translations of Frobenius Histories and Separation of Collatz Orbits](paper.pdf)

David Leen · December 12, 2026 · Preprint 35 · [CC BY 4.0](../LICENSE)

[LaTeX](paper.tex) · [Metadata](zenodo.json) · [Exact checks](verify/verify_all.py)

## Main results

Over a field containing all binary selections of all positive Collatz histories, translation by a nonzero constant gives a membership criterion for reaching one. On escape, distinct triples of centers contribute independently and each full triple contributes transcendence degree two. For periodic tails, the binary logarithm of each finite joint degree has an eventual Smith normal form formula with a bounded periodic correction.

Theorem 2.1 proves linear disjointness for exponent sets with disjoint prime-to-characteristic parts in any positive characteristic. This separates the part of a translated history at multiples of three from the ordinary histories. In the periodic case, Theorem 6.2 reduces degree growth to fixed Laurent matrices, including repeated factors in characteristic two. The example with tag 7 is a formal periodic list used to test the calculation. The true orbit of 7 terminates.

The results are written proofs. No Lean verification of this manuscript or resolution of the Collatz conjecture is claimed.

## Related papers

- [Paper 16](../16-frobenius-history-fields-collatz/paper.pdf) develops the original history field.
- [Paper 36](../36-leading-digits-translated-histories/paper.pdf) is the companion study. Coefficient growth at multiples of three, a finite leading-digit estimate and power savings for growing signed and unsigned digit budgets.

## Verification and build

The verifier tests the submask witness and triple sum, then compares the Artin–Schreier character calculation with the cyclic matrix on finite tag lists over extension fields. The formal lists are algebraic test inputs. These checks cover finite examples only. Use Python 3.12 and Tectonic from this directory.

~~~sh
python3 -B verify/verify_all.py
tectonic -X compile paper.tex
~~~

## Citation

~~~bibtex
@misc{Leen2026Translations,
  author = {Leen, David},
  title = {{Translations of Frobenius Histories and Separation of Collatz Orbits}},
  howpublished = {Preprint 35, \url{https://github.com/dleen/math/blob/main/preprints/35-translations-frobenius-histories/paper.pdf}},
  year = {2026}
}
~~~
