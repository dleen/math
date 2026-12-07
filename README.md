# math

Standalone mathematical preprints, published Zenodo manuscripts, and self-contained Lean 4 formalizations by David Leen.

Each manuscript lives in its own directory under [`preprints/`](preprints/) with its compiled PDF, LaTeX source, and citation metadata, and the Lean 4 formalizations live in a single standalone Mathlib-only library under [`lean/`](lean/).

## Navigating the collection

The collection currently contains **16 manuscripts across 4 families**: 3 standalone monographs accompanied by Lean 4 formalizations, and 13 Zenodo preprints (plus 1 linked computational supplement).

- Use the [manuscript map](CONTENTS.md) to browse all papers, abstracts, Zenodo DOIs, and Lean links.
- The [`preprints/`](preprints/) directory holds compiled PDFs, LaTeX sources, build commands, and citation entries (plus structured metadata files).
- The [Lean 4 library](lean/README.md) and [formalization catalogue](lean/formalization.yaml) contain the standalone Mathlib-only formalizations for Papers 01–03 (`leanprover/lean4:v4.33.1`, zero `sorry`, zero `native_decide`, standard axioms only).

## Standalone monographs (Lean 4 verified)

| # | Manuscript | Lean 4 module |
|---|---|---|
| 01 | [Factor Complexity of Greedy $\beta$-Expansions in Every Algebraic Base and Exact-Overlap Transcendence](preprints/01-algebraic-base-complexity/paper.pdf) | [`DleenMath/AlgebraicBaseComplexity.lean`](lean/DleenMath/AlgebraicBaseComplexity.lean) |
| 02 | [Multi-Scale Preimage Rigidity on Compact Abelian Groups: Polynomial-Logarithmic Gauges, Diophantine Genericity, Entropy Dimension, and Mahler Boundaries](preprints/02-multiscale-preimage-rigidity/paper.pdf) | [`DleenMath/MultiScale/MultiScaleDeepBook.lean`](lean/DleenMath/MultiScale/MultiScaleDeepBook.lean) |
| 03 | [Exterior-Commutator Independence and Centered-Height Packing in Division Towers](preprints/03-elliptic-division-towers/paper.pdf) | [`DleenMath/DivisionTowerBook.lean`](lean/DleenMath/DivisionTowerBook.lean) |

## Verifying the Lean 4 formalizations

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean Audit.lean
```

## License

- Lean 4 code (`lean/`) and repository scaffolding: [Apache-2.0](LICENSE) (see also [`lean/LICENSE`](lean/LICENSE))
- Manuscripts and PDFs (`preprints/`): [CC BY 4.0](preprints/LICENSE)
