# math

Standalone mathematical preprints, published Zenodo manuscripts, and self-contained Lean 4 formalizations by David Leen.

Each manuscript lives in its own directory under [`preprints/`](preprints/) with its compiled PDF, LaTeX source, and citation metadata, and the Lean 4 formalizations live in a single standalone Mathlib-only library under [`lean/`](lean/).

## Navigating the collection

The collection currently contains **22 manuscripts across 5 families**: 3 standalone monographs accompanied by Lean 4 formalizations, 6 preprints on generalized Collatz complexity, elliptic division towers, and Heisenberg ramification capacity, and 13 Zenodo preprints (plus 1 linked computational supplement).

- Use the [manuscript map](CONTENTS.md) to browse all papers, abstracts, Zenodo DOIs, and Lean links.
- The [`preprints/`](preprints/) directory holds compiled PDFs, LaTeX sources, build commands, and citation entries (plus structured metadata files).
- The [Lean 4 library](lean/README.md) and [formalization catalogue](lean/formalization.yaml) contain the standalone Mathlib-only formalizations for Papers 01–03 (`leanprover/lean4:v4.33.1`, zero `sorry`, zero `native_decide`, standard axioms only).

## Standalone monographs (Lean 4 verified)

| # | Manuscript | Lean 4 module |
|---|---|---|
| 01 | [Factor Complexity of Greedy $\beta$-Expansions in Every Algebraic Base and Exact-Overlap Transcendence](preprints/01-algebraic-base-complexity/paper.pdf) | [`DleenMath/AlgebraicBaseComplexity.lean`](lean/DleenMath/AlgebraicBaseComplexity.lean) |
| 02 | [Multi-Scale Preimage Rigidity on Compact Abelian Groups: Polynomial-Logarithmic Gauges, Diophantine Genericity, Entropy Dimension, and Mahler Boundaries](preprints/02-multiscale-preimage-rigidity/paper.pdf) | [`DleenMath/MultiScale/MultiScaleDeepBook.lean`](lean/DleenMath/MultiScale/MultiScaleDeepBook.lean) |
| 03 | [Exterior-Commutator Independence and Centered-Height Packing in Division Towers](preprints/03-elliptic-division-towers/paper.pdf) | [`DleenMath/DivisionTowerBook.lean`](lean/DleenMath/DivisionTowerBook.lean) |

## Diophantine complexity, elliptic division towers, and Heisenberg ramification

| # | Manuscript | Scope |
|---|---|---|
| 04 | [Factor Complexity of Generalized Collatz Maps and Rational-Base Carry Words](preprints/04-generalized-collatz-complexity/paper.pdf) | Unified full limit under uniform block expansion, Stephan's $g_{3/2}$, mod-$30$/$330$ counterexamples |
| 05 | [Independent Cubic Rank Gains and Exponential $3$-Selmer Growth at Consecutive Collatz Records](preprints/05-cubic-rank-gains-collatz/paper.pdf) | Joint cubic independence, exact global root numbers, $\operatorname{rk}_3(E/L)-\operatorname{rk}_3(E/k) \ge 3^{2m-1}-1+4m$ |
| 06 | [Overlapping Kummer Data and Independent Division Towers at Collatz First Crossings](preprints/06-overlapping-kummer-towers/paper.pdf) | Order-$243$ division group $\mathbb{F}_3^4 \rtimes C_3$, all-depth exact products, quadratic $(\log N)^2$ bound |
| 07 | [Archimedean Clustering and Exponential Growth of Elliptic Division Fields](preprints/07-clustered-points-division-fields/paper.pdf) | Common-anchor $2^{N/12-1}$ degree floor, halved $2a(2^\ell-1)$ delay, optimal linear $g \gg_F J$ |
| 08 | [Exact Ramification Capacity and Heisenberg Carrier Bills for Class-Two Division Flags](preprints/08-heisenberg-carrier-capacity/paper.pdf) | Odd-prime exact conflict-graph minimum $\frac{p-1}{p}(U-\alpha_h)$, Artin factorization, $C_{p^2}\rtimes C_p$ witness |
| 09 | [Common Ramification Under Changes of Arithmetic Presentation](preprints/09-common-ramification-incoming-paths/paper.pdf) | Exact common prefix field, two-length elimination, support-plane recovery for relative flags |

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
