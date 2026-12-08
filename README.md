# math

Standalone mathematical preprints, published Zenodo manuscripts, and self-contained Lean 4 formalizations by David Leen.

Each manuscript lives in its own directory under [`preprints/`](preprints/) with its compiled PDF, LaTeX source, and citation metadata, and the Lean 4 formalizations live in a single standalone Mathlib-only library under [`lean/`](lean/).

## Navigating the collection

The collection currently contains **39 manuscripts across 8 families**: 3 standalone monographs accompanied by Lean 4 formalizations in `lean/`, 6 preprints on generalized Collatz complexity, elliptic division towers, and Heisenberg ramification capacity (including the Paper 08 companion), 6 Lean-4-backed Collatz preprints (4 in `lean/` on Dirichlet transfer operators, polynomial descent, $3$-adic Syracuse measures, and open-path run bounds, plus 2 on cubic Brauer classes / weight-one cusp forms and Frobenius history fields backed by the companion research repository at commit `c50b14b`), 2 Lean-4-backed preprints on exceptional Langlands functoriality and residual spherical unitarity (`DleenMath`), 9 Book-sharpened preprints on Diophantine endpoints, Collatz dynamics, and binary-window skewness (Papers 18–26), and 13 Zenodo preprints (plus 1 linked computational supplement).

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
| 07 | [Archimedean Clustering and Exponential Growth of Elliptic Division Fields](preprints/07-clustered-points-division-fields/paper.pdf) | Common-anchor $2^{N/12-1}$ degree floor, halved $2a(2^\ell-1)$ delay, unconditional linear receiver bound $R \le 2g$ & $g \ge \lceil N/(60\cdot 3^{a_T})\rceil$ without finite receiver torsion, plus additive symplectic $R+2s \le 2g$ |
| 08 | [Exact Ramification Capacity and Heisenberg Carrier Bills for Class-Two Division Flags](preprints/08-heisenberg-carrier-capacity/paper.pdf) | Arbitrary-class diagonal-subgroup capacity (all $p \ge 2$, Lean 4 [`CarrierCapacity.lean`](lean/DleenMath/CarrierCapacity.lean)), unconditional global number-field realizations (fixed-panel class $\le 2$ + enlarged-panel arbitrary class via Harpaz–Wittenberg), all-27 labelled / 25 inequivalent split exceptional parabolic radical table (including $G_2$ at $p=2,3$) & $F_4/C_3$ char-$2$ conflict-graph bridge to Paper 14, Artin factorization, $3 \nmid y$ incoming-path invariance |
| 17 | [Weighted Prefix Division and Consecutive Flag Telescoping: A Companion to Heisenberg Carrier Capacity](preprints/17-weighted-division-consecutive-flags/paper.pdf) | Paper 08 companion: two-displacement weighted-fibre floor $\frac{2}{3}(1-3^{-(4k-1)})$ ($\ge 52/81$ at $2t_J$, seed $31$/prime $83$), native degree-$\le 27$/$243$ boundary carrier inside $Y_I$, exact labelled degree $3^{N+\lfloor(N+2)/2\rfloor}$ ($17$-flag control on $2^{20}-1$) |

## Lean-4-backed Collatz preprints: operators, descent, Syracuse measures, Brauer classes, and history fields

| # | Manuscript | Scope |
|---|---|---|
| 09 | [Range, Basin Distance, and Periodic Obstructions for the Collatz Transfer Operator on Weighted Dirichlet Spaces](preprints/09-dirichlet-cartier-basin-distance/paper.pdf) | Exact polynomial range, unconditional non-closedness, basin distance $M_\eta(B)^{-1}$ (critical $\eta\downarrow 1$ limit to Paper 19's boundary law & computability $\iff B$ decidable), $p=1$ worst-lift rigidity $\lambda_{\max}(k,1)<1$ |
| 10 | [First-Passage Descent for Polynomial Collatz Starts at Integer and Prime Parameters](preprints/10-polynomial-collatz-passage-descent/paper.pdf) | Unconditional $O(\log M)$-step polylog & power-saving descent for every $P(m)$ and prime $P(p)$, repaired two-depth Hensel excision matching Lean, first-window Brownian passage clock on $[0, 0.2075\ldots/\deg P)$ & whole-descent matched-base discrepancy, polynomial synchronization $O((\log M)^{-1/(2k_P)})$ |
| 11 | [Exceptional Cylinders, Multifractal Spectrum, and Clock-Resolved Moments of the $3$-Adic Syracuse Law](preprints/11-syracuse-measure-exceptional-moments/paper.pdf) | Peak scaling on $0 < r \le 0.6548$ + $1/8$ phase diagram, $p(2/3) < 0.03208$ & endpoint non-continuity / $\widehat{\mu_{2/3}} \notin \ell^1$, exact non-concave spectrum $D(\alpha) < 2\alpha-1$ with jump $0.949956 \to 1$ at $\alpha=1$ (Lean 4 [`SyracuseSpectrumBridge.lean`](lean/DleenMath/SyracuseSpectrumBridge.lean)), two-sided $L^2$ brackets, mod-$81$ exclusion |
| 12 | [Open-Path First-Crossing Descent and Infinite Schedule Sieving for the Collatz Map](preprints/12-effective-collatz-run-bounds/paper.pdf) | Unconditional $r \le 5$ (Lean) & self-contained $r \le 18$ (Farey, 2.46M-start replay; cycles $\ge 19$ runs) open-path FIRST descent, $r \le 81, 91$ above-floor, full $R \ge 64$ infinite schedule sieve, fixed-$m$ paradoxical pairs |
| 15 | [Cubic Brauer Classes and Weight-One Cusp Forms on Terminating Collatz Trajectories](preprints/15-cubic-brauer-weight-one-collatz/paper.pdf) | Joint occurrence (`JointBrauerOccurrence.joint_occurrence` at `c50b14b`): same-site vanishing, arbitrary delayed $\mathrm{Br}(L)[3]$ rank, full Haar Fourier support, $|\iota(\mathcal{P})-1|<\varepsilon$, normalized weight-one Eisenstein theta cusp forms, exponential relative $3^\infty$-Selmer growth $\ge 3^{r+1}-1$ on terminating & infinitely many Dirichlet prime starts, $21787$ control |
| 16 | [Frobenius History Fields and an Exact Criterion for Reaching 1](preprints/16-frobenius-history-fields-collatz/paper.pdf) | Unconditional `A_mem_iff_ordinary_hits_one` (`c50b14b`): algebraicity $\iff$ eventual periodicity (exact degree $2^p$), $A \in K_n \iff$ hits $1$, sharp $\lfloor\log_2(2h)\rfloor$ relation decision, field intersection $\iff$ meeting, dyadic $h_{\min}$ periodic-modulation law (via Paper 21), odd-char polynomial-state Frobenius history criterion & scaling counterexample |

## Exceptional Langlands functoriality and residual spherical unitarity

| # | Manuscript | Scope |
|---|---|---|
| 13 | [Unconditional Automorphic Descent from $\mathrm{GL}_7$ to $G_2$ via Residual Spherical Unitarity](preprints/13-gl7-g2-residual-unitarity/paper.pdf) | Unconditional Hundley–Liu Conjectures 1.0.3 & 1.0.1 over all number fields (every unramified finite place, plus explicit twist $\Pi\otimes\omega_\Pi^{-1}$ dropping self-duality, no Ramanujan/Arthur); Lean 4 certificate [`DleenMath/E7UnitarityCertificate.lean`](lean/DleenMath/E7UnitarityCertificate.lean) (2,035 off-image exclusions, real cube coverage) |
| 14 | [Residual Spherical Unitarity and Satake Containment for Exceptional Langlands–Shahidi $L$-Functions](preprints/14-exceptional-residual-unitarity/paper.pdf) | Exact $E_8/A_7$ ($\mathrm{GL}_8$) residual spherical spectra, all-field Satake-rational / regular $C$-algebraic $\wedge^3$ holomorphy at $s=1$, pole-free singular-weight $\mathrm{SO}_8$ Galois attachment, $\mathrm{GL}_n$ ($\mathrm{GL}_9$: $\Re s>2-3/164$) $\wedge^3$ convergence, $E_7/E_6$ ($F_4$) & $E_8/E_7$ ($E_6$) containment, minimal $\{V_R, \operatorname{Sym}^2 V_R, 15_q\}$ theorem on $E_8/A_7$, full non-tempered $E_8/D_7 \iff G_2 \times G_2$ classification without Ramanujan (Theorem E: 9,022 off-target exclusions, 498 unitary non-tempered faces, 636/636 rank-two agreement, Corollary 7.4 global residue), 25-labelled / 23-inequivalent parabolic survey; Lean 4 certificate [`DleenMath/ExceptionalUnitarityCertificate.lean`](lean/DleenMath/ExceptionalUnitarityCertificate.lean) |

## Fractional-part endpoints, terminal residue geometry, flat cycles, pointwise clock laws, fibre equidistribution, continuations beyond the digit horizon, and window skewness

| # | Manuscript | Scope |
|---|---|---|
| 18 | [Exact Interval Endpoints for Fractional Parts of $\xi(p/q)^n$, Bounded-Error Near-Repetitions, and Sparse Odd Times in $\lceil 5Y/2 \rceil$](preprints/18-exact-interval-endpoints-near-repetitions/paper.pdf) | Open Dubickas $p>q^2$ transcendental $\xi$ ($1/p$) & negative-base ($(1+\rho-\rho^2)/p$) endpoints via moving-start $D$-mismatch Subspace & Subspace-free two-return-tower proofs, all-real Gao–Yip upgrade, uniform-improvement equivalence, beyond-horizon power saving for every positive-entropy proper SFT in every rational base $p/q$ (incl. $3/2$ & explicit $K$-sparse $5/2$), radical-base $\beta^k=p/q$ endpoints, $m(N) \gg (\log N)^2/\log\log N$ at $5/2$, all-odd-$p$ Morse gap exclusion |
| 19 | [Closed-Support Nullity, Critical Gauge, and Cantor Geometry of the Collatz Terminal Residue Law](preprints/19-terminal-residue-cantor-support/paper.pdf) | Sequel to P03: $\operatorname{Leb}(\mathcal S)=0$ Cantor set of $\dim_H=1$ (resolving rStation 175's open question), critical log-gauge $s_*=1/2$, power modulus ($z^{-\sigma+\varepsilon}$ minimum tail), qualitative census-free shortcut teeth ($\operatorname{TV}(\Omega)=2\log 3$), self-contained safe-predecessor reciprocal floor & cycle budget, boundary harmonic transform, a.e. transcendence/normality/irrationality-exponent-$2$ & Burton–Juschenko prime-subsequence equidistribution, directed gaps, hardened Appendix A |
| 20 | [Odd Amplitude, Exact Strip Entropy, and Sparse Defects in Positive Collatz Cycles](preprints/20-flat-collatz-cycles-amplitude/paper.pdf) | Floor-free odd amplitude $>2.43$ at every period, exact finite-length strip word count & entropy $(B-1)\log 2$, spacing-$7$ defect exclusion (all-height Salikhov–Hanson + 4 passing exact replays), global critical cycle-period packing $o(q^{\rho/(1+\rho)})$ |
| 21 | [Pointwise Local Limit Laws, Rate Equivalences, and Computability of the Collatz Stopping-Time Histogram](preprints/21-pointwise-clock-laws-computability/paper.pdf) | Companion to Paper 19 & P03: uniform two-sided relative asymptotic at every central bin (both clocks), $O(X/\sqrt{\log X})$ atom bounds & large jumps, finite-octave power formula & fast-half rates, exact rate $\iff J(P)\le H P^\kappa$ hierarchy, computable onset $\iff B$ decidable $\iff h$ computable $\iff$ Paper 09 basin distance computable; dyadic $h_{\min}$ relation-height law |
| 22 | [Divergence for Polynomial Collatz Maps with Negative Haar Drift](preprints/22-polynomial-collatz-negative-drift/paper.pdf) | Explicit negative-drift divergence over every $\mathbb F_p[x]$ ($2/p-1$) & $\mathbb F_q[x]$, Book-grade all-odd-prime linear degree bound $\ge (\bar c_p/p)n - (2d\bar c_p-3)$ & sharp ternary $n/2+3/2$, negative-drift linear-escape $P(L)\le 3L+1$ counterexample over every $\mathbb F_q[x]$, ternary 6-step dichotomy, binary divisor-$x^2$ ($-1/2$-drift) construction |
| 23 | [Whole-Descent Benford's Law, Orbit Ergodicity, and Parity Genericity for the Collatz Map](preprints/23-whole-descent-benford-ergodicity/paper.pdf) | Unified stopped-window transfer (no $h>0$ or Brownian invariance): whole-descent $L^2$ valuation-block ergodicity, joint mantissa–parity equidistribution in every base $B>1$, unconditional whole-descent Benford's law, joint mantissa–parity & $L^2$ valuation ergodicity on primes (no RH!) and $E_2$ semiprimes, progressions/cylinders, deterministic matched-base $O(N^{-1/8.616}(\log N)^2)$ bound |
| 24 | [Collatz Fibre Equidistribution, Ternary Moduli, Primes and Semiprimes, and Explicit Excursion Exponents](preprints/24-collatz-fibre-equidistribution-primes/paper.pdf) | Pair-absorption-free & Mazur-free prime-shell joint fibre equidistribution ($\theta=0.1718555\ldots$) and individual ternary-residue equidistribution through $\rho_*=0.0344351\ldots$, every-octave basin excursion $M(n)\ge n^{1.0128725946756107\ldots}(3/2)^{s(X)}$ & fixed root-$1$ node visit transfer, sharpened $O_E(A^{1+E})$ basin witnesses, unconditional $E_2$ semiprime Brownian descent (Evans), RH primes & Brun–Titchmarsh domination |
| 25 | [Prescribed Collatz Continuations Beyond the Binary Digit Horizon](preprints/25-prescribed-collatz-continuations-horizon/paper.pdf) | Off-critical all-word fair-coin asymptotics $2^{-t}(1+O(m^{-b}))$ on $t\le m^a$ & $0.32m$ occurrence ($3n\pm 1$), computable $3$-adic $c_0(2/3)=0.3347\ldots$ & certified $[5/16,11/16]$, reversed-gap peak bound slashing critical long-tail exponent to $0.225455\ldots$ & giving $O_\eta(2^{-0.419220\ldots t})$ through $\eta<0.6916$, critical $c\log m/\log\log m$ fairness (Bugeaud) & Haar-a.e. odd-$q$ linear fair blocks, affine/mixed counting, Hankel appendix with two-schedule $0<p<1$ families, square-Hankel filter sharpness & exact $2^{2r}$ count |
| 26 | [Extremal Lattice Skewness of Overlapping Binary Windows](preprints/26-extremal-lattice-skewness-binary-windows/paper.pdf) | Non-Collatz combinatorics: Hadamard-sharp $\log D(\ell,N)=-\tfrac12\ell\log\ell+(\log 2)\ell+o(\ell)$ uniformly for $N\ge\ell+2$, distinct-window aperiodic attainment through $N=\exp(\ell^{1/3}/(16\log\ell))$ ($1/M$ cyclotomic-marker bound), single infinite aperiodic word, $D_{\rm dist}(\ell,2^\ell)\ge 1/2$ obstruction, and square binary Hankel kernel-norm sharpness |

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
