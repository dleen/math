# math

Standalone mathematical preprints, published Zenodo manuscripts, and self-contained Lean 4 formalizations by David Leen.

Each manuscript lives in its own directory under [`preprints/`](preprints/) with its compiled PDF, LaTeX source, and citation metadata, and the Lean 4 formalizations live in a single standalone Mathlib-only library under [`lean/`](lean/).

## Navigating the collection

The collection currently contains **30 manuscripts across 7 families**: 3 standalone monographs accompanied by Lean 4 formalizations in `lean/`, 6 preprints on generalized Collatz complexity, elliptic division towers, and Heisenberg ramification capacity (including the Paper 08 companion), 6 Lean-4-backed Collatz preprints (4 in `lean/` on Dirichlet transfer operators, polynomial descent, $3$-adic Syracuse measures, and open-path run bounds, plus 2 on cubic Brauer classes / weight-one cusp forms and Frobenius history fields backed by the companion research repository at commit `c50b14b`), 2 Lean-4-backed preprints on exceptional Langlands functoriality and residual spherical unitarity (`DleenMath`), and 13 Zenodo preprints (plus 1 linked computational supplement).

- Use the [manuscript map](CONTENTS.md) to browse all papers, abstracts, Zenodo DOIs, and Lean links.
- The [`preprints/`](preprints/) directory holds compiled PDFs, LaTeX sources, build commands, and citation entries (plus structured metadata files).
- The [Lean 4 library](lean/README.md) and [formalization catalogue](lean/formalization.yaml) contain standalone Mathlib-only formalizations for Papers 01–03, 08, 11, 13, and 14 (`DleenMath`, audited in [`lean/Audit.lean`](lean/Audit.lean)) and the self-contained 120-module formalizations for Papers 09–12 (`CollatzSuites`, audited in [`lean/AuditCollatzSuites.lean`](lean/AuditCollatzSuites.lean), `leanprover/lean4:v4.33.1`, zero `sorry`, zero `native_decide`, standard axioms only).

## Standalone monographs (Lean 4 verified)

| # | Manuscript | Lean 4 module |
|---|---|---|
| 01 | [Factor Complexity of Greedy $\beta$-Expansions in Every Algebraic Base and Exact-Overlap Transcendence](preprints/01-algebraic-base-complexity/paper.pdf) | [`DleenMath/AlgebraicBaseComplexity.lean`](lean/DleenMath/AlgebraicBaseComplexity.lean) |
| 02 | [Multi-Scale Preimage Rigidity on Compact Abelian Groups: Polynomial-Logarithmic Gauges, Diophantine Genericity, Entropy Dimension, and Mahler Boundaries](preprints/02-multiscale-preimage-rigidity/paper.pdf) | [`DleenMath/MultiScale/MultiScaleDeepBook.lean`](lean/DleenMath/MultiScale/MultiScaleDeepBook.lean), [`ForwardCoreAndThin.lean`](lean/DleenMath/MultiScale/ForwardCoreAndThin.lean) |
| 03 | [Exterior-Commutator Independence and Centered-Height Packing in Division Towers](preprints/03-elliptic-division-towers/paper.pdf) | [`DleenMath/DivisionTowerBook.lean`](lean/DleenMath/DivisionTowerBook.lean) |

## Diophantine complexity, elliptic division towers, and Heisenberg ramification

| # | Manuscript | Scope |
|---|---|---|
| 04 | [Factor Complexity of Generalized Collatz Maps and Rational-Base Carry Words](preprints/04-generalized-collatz-complexity/paper.pdf) | Adelic affine-IFS coherence unification, weighted Cramer argument, Stephan's $g_{3/2}$, mod-$30$/$330$ & $\mathbb{Z}[\sqrt{2}]$ obstructions |
| 05 | [Independent Cubic Rank Gains and Exponential $3$-Selmer Growth at Consecutive Collatz Records](preprints/05-cubic-rank-gains-collatz/paper.pdf) | Joint cubic independence, exact global root numbers, $\operatorname{rk}_3(E/L)-\operatorname{rk}_3(E/k) \ge 3^{2m-1}-1+4m$ |
| 06 | [Overlapping Kummer Data and Independent Division Towers at Collatz First Crossings](preprints/06-overlapping-kummer-towers/paper.pdf) | Order-$243$ division group $\mathbb{F}_3^4 \rtimes C_3$, all-depth exact products, quadratic $(\log N)^2$ bound |
| 07 | [Archimedean Clustering and Exponential Growth of Elliptic Division Fields](preprints/07-clustered-points-division-fields/paper.pdf) | Common-anchor $2^{N/12-1}$ degree floor, halved $2a(2^\ell-1)$ delay, unconditional $g \gg_F \sqrt{N/\log(NJ+2)}$ & torsion-paid linear $g \gg_F J$ |
| 08 | [Exact Ramification Capacity and Heisenberg Carrier Bills for Class-Two Division Flags](preprints/08-heisenberg-carrier-capacity/paper.pdf) | Arbitrary-class diagonal-subgroup capacity (all $p \ge 2$, Lean 4 [`CarrierCapacity.lean`](lean/DleenMath/CarrierCapacity.lean)), unconditional global number-field realizations (fixed-panel class $\le 2$ + enlarged-panel arbitrary class via Harpaz–Wittenberg), all-25 exceptional parabolic radical table ($D = h^\vee - 2 - \dim L\cdot[\mathfrak{g}_\alpha]$), Artin factorization, $3 \nmid y$ incoming-path invariance |
| 17 | [Weighted Prefix Division and Consecutive Flag Telescoping: A Companion to Heisenberg Carrier Capacity](preprints/17-weighted-division-consecutive-flags/paper.pdf) | Paper 08 companion: two-displacement weighted-fibre floor $\frac{2}{3}(1-3^{-(4k-1)})$ ($\ge 52/81$ at $2t_J$, seed $31$/prime $83$), native degree-$\le 27$/$243$ boundary carrier inside $Y_I$, exact labelled degree $3^{N+\lfloor(N+2)/2\rfloor}$ ($17$-flag control on $2^{20}-1$) |

## Lean-4-backed Collatz preprints: operators, descent, Syracuse measures, Brauer classes, and history fields

| # | Manuscript | Scope |
|---|---|---|
| 09 | [Range, Basin Distance, and Periodic Obstructions for the Collatz Transfer Operator on Weighted Dirichlet Spaces](preprints/09-dirichlet-cartier-basin-distance/paper.pdf) | Exact polynomial range, unconditional non-closedness, basin distance $M_\eta(B)^{-1}$, $p=1$ worst-lift rigidity $\lambda_{\max}(k,1)<1$ |
| 10 | [First-Passage Descent for Polynomial Collatz Starts at Integer and Prime Parameters](preprints/10-polynomial-collatz-passage-descent/paper.pdf) | Unconditional $O(\log M)$-step polylog & power-saving descent for every $P(m)$ and prime $P(p)$, unconditional polynomial synchronization $O((\log M)^{-1/(2k_P)})$ ($1/4$ for squares), ballot bound |
| 11 | [Exceptional Cylinders, Multifractal Spectrum, and Clock-Resolved Moments of the $3$-Adic Syracuse Law](preprints/11-syracuse-measure-exceptional-moments/paper.pdf) | Peak scaling on $0 < r \le 0.6548$ + $1/8$ phase diagram, $p(2/3) < 0.03208$ & endpoint non-continuity / $\widehat{\mu_{2/3}} \notin \ell^1$, exact non-concave spectrum $D(\alpha) < 2\alpha-1$ with jump $0.949956 \to 1$ at $\alpha=1$ (Lean 4 [`SyracuseSpectrumBridge.lean`](lean/DleenMath/SyracuseSpectrumBridge.lean)), two-sided $L^2$ brackets, mod-$81$ exclusion |
| 12 | [Open-Path First-Crossing Descent and Infinite Schedule Sieving for the Collatz Map](preprints/12-effective-collatz-run-bounds/paper.pdf) | Unconditional $r \le 5$ (Lean) & $r \le 12$ (Farey) open-path FIRST descent, $r \le 81, 91$ above-floor + $82, 92$ controls, $R \ge 4815$ sieve |
| 15 | [Cubic Brauer Classes and Weight-One Cusp Forms on Terminating Collatz Trajectories](preprints/15-cubic-brauer-weight-one-collatz/paper.pdf) | Joint occurrence (`JointBrauerOccurrence.joint_occurrence` at `c50b14b`): same-site vanishing, arbitrary delayed $\mathrm{Br}(L)[3]$ rank, full Haar Fourier support, $|\iota(\mathcal{P})-1|<\varepsilon$, normalized weight-one Eisenstein theta cusp forms ($p \nmid N$ trace & Hecke recurrence), $21787$ control |
| 16 | [Frobenius History Fields and an Exact Criterion for Reaching 1](preprints/16-frobenius-history-fields-collatz/paper.pdf) | Unconditional `A_mem_iff_ordinary_hits_one` (`c50b14b`): algebraicity $\iff$ eventual periodicity (exact degree $2^p$), $A \in K_n \iff$ hits $1$, sharp $\lfloor\log_2(2h)\rfloor$ relation decision, field intersection $\iff$ meeting, prime edge-ideal presentation, $|\mathrm{Aut}_K(\mathcal{A})|=2$ criterion |

## Exceptional Langlands functoriality and residual spherical unitarity

| # | Manuscript | Scope |
|---|---|---|
| 13 | [Unconditional Automorphic Descent from $\mathrm{GL}_7$ to $G_2$ via Residual Spherical Unitarity](preprints/13-gl7-g2-residual-unitarity/paper.pdf) | Unconditional Hundley–Liu Conjectures 1.0.3 & 1.0.1 over all number fields (every unramified finite place, no Ramanujan/Arthur); Lean 4 certificate [`DleenMath/E7UnitarityCertificate.lean`](lean/DleenMath/E7UnitarityCertificate.lean) (2,035 off-image exclusions, real cube coverage) |
| 14 | [Residual Spherical Unitarity and Satake Containment for Exceptional Langlands–Shahidi $L$-Functions](preprints/14-exceptional-residual-unitarity/paper.pdf) | Exact $E_8/A_7$ ($\mathrm{GL}_8$) residual spherical spectra, all-field regular $C$-algebraic $\wedge^3$ holomorphy at $s=1$, unequal-gap $\mathrm{PGL}_3$ obstructions & $\mathrm{SO}_8$ Galois attachment, $E_7/E_6$ ($F_4$) & $E_8/E_7$ ($E_6$) containment, minimal $\{V_R, \operatorname{Sym}^2 V_R, 15_q\}$ theorem on $E_8/A_7$, full non-tempered $E_8/D_7 \iff G_2 \times G_2$ classification without Ramanujan (Theorem E: 9,022 off-target exclusions, 498 unitary non-tempered faces, 636/636 rank-two agreement, Corollary 7.4 global residue), 25-labelled / 23-inequivalent parabolic survey; Lean 4 certificate [`DleenMath/ExceptionalUnitarityCertificate.lean`](lean/DleenMath/ExceptionalUnitarityCertificate.lean) |

## Verifying the Lean 4 formalizations

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean Audit.lean
lake env lean AuditCollatzSuites.lean
```

## License

- Lean 4 code (`lean/`) and repository scaffolding: [Apache-2.0](LICENSE) (see also [`lean/LICENSE`](lean/LICENSE))
- Manuscripts and PDFs (`preprints/`): [CC BY 4.0](preprints/LICENSE)
