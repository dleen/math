# Lean 4 Formalizations (`DleenMath`)

This directory contains clean, standalone **Mathlib-only** Lean 4 (`v4.33.1`) formalizations accompanying Papers 01–03, 08, 11, 13, and 14 (with the self-contained 120-module `CollatzSuites` library covering Papers 09–12).

Every module builds with `lake --wfail build`, zero `sorry`, zero `native_decide`, zero custom axioms, and depends strictly on Lean's standard axioms `{propext, Classical.choice, Quot.sound}`.

## Modules

| Paper | Lean module(s) | Scope |
|---|---|---|
| [01 — Greedy $\beta$-Expansions & Exact-Overlap Transcendence](../preprints/01-algebraic-base-complexity/paper.pdf) | `DleenMath/AlgebraicBaseComplexity.lean` | Finite carry-graph criterion, mod-$P$/mod-$Q$ overlap criteria, unconditional overlap dichotomy, rational-base non-periodicity, exponential complexity from polynomial separation |
| [02 — Multi-Scale Preimage Rigidity on Compact Abelian Groups](../preprints/02-multiscale-preimage-rigidity/paper.pdf) | `DleenMath/MultiScale/MultiScaleRigidityBook.lean`, `DleenMath/MultiScale/MultiScaleDeepBook.lean`, `DleenMath/MultiScale/ForwardCoreAndThin.lean` (+ 4 core support files) | Universal compact-group covering law, $\dim_H(B) = r$ on $\mathbb{T}^r$, $h_k$-null transfer ($\mathcal{G}_k$, quantitative normality, $\mu(x)=2$, Beurling–Carleson), sub-polynomial Shannon entropy dimension $=1$, backward preimage chains, coset-free $E^n B \subseteq D^n B$, closure & complement duality, forward-core monotonicity/intersection, and verified circle witnesses $B_{24}$ ($5/12$), $B_{144}$ ($7/18$), $B_{288}$ ($3/8$) & $[1/4,3/4]$ |
| [03 — Exterior Commutators & Centered-Height Packing in Division Towers](../preprints/03-elliptic-division-towers/paper.pdf) | `DleenMath/DivisionTowerBook.lean` | Evaluation duality, stable-endomorphism Nakayama + 2D counterexample, $\mathbb{F}_q$ greedy direct-sum subspaces, lacunary sign-sum separation + sharpness, open-ball centered averaging, finite-group rank-$d$ character bound, packing bound $2^{r-1} \le |G|^d$ |
| [08 — Exact Ramification Capacity & Exceptional Parabolic Radicals](../preprints/08-heisenberg-carrier-capacity/paper.pdf) | `DleenMath/CarrierCapacity.lean` | Arbitrary-class finite-group carrier-capacity lower bound, exact diagonal-subgroup fixed-coset counts without assuming joint surjectivity, simply-laced radical exponent identities, and Kneser $KG(n,3)$ EKR capacities |
| [11 — 3-Adic Syracuse Law: Spectrum & Peak Scaling](../preprints/11-syracuse-measure-exceptional-moments/paper.pdf) | `DleenMath/SyracuseSpectrumBridge.lean` (+ `CollatzSuites` / `SyracuseMeasureBook`) | Strict concavity of $D(\alpha)$, exact corner $D(\alpha_c)=2\alpha_c-1$, disproof of the linear chord $D(\alpha) < 2\alpha-1$ on $(\alpha_c, 1]$, endpoint jump gap $D(1) < 0.96 < 1$, and exact scalar peak-scaling inequalities for $r \le 13/20$ and depth-8 $r \le 3/5$ |
| [13 — Unconditional Automorphic Descent from GL₇ to G₂ via Residual Spherical Unitarity](../preprints/13-gl7-g2-residual-unitarity/paper.pdf) | `DleenMath/E7UnitarityCertificate.lean` | Root and face data, real cube coverage, reduced reflection words, and exact negative quadratic witnesses. The paper supplies the automorphic and Hecke-theoretic deductions. |
| [14 — Residual Spherical Unitarity and Satake Containment for Exceptional Langlands–Shahidi L-Functions](../preprints/14-exceptional-residual-unitarity/paper.pdf) | `DleenMath/ExceptionalUnitarityCertificate.lean` (+ 7 submodules) | All 120 `E₈` roots & 141 active systems, all 2,269 inner & 531 outer `E₈/A₇` exclusions (reflection + 27 root-line), bypass showcase, all 23 maximal gradings, `E₆`/`E₇` alcove bounds, degree-56 contact roots & Example 5.1, and `E₈/D₇` half-spin control. The paper and embedded cell enumerator supply simplex coverage, compact $E_8/D_7$ classification, and automorphic/arithmetic deductions. |

## Building and Auditing Axioms

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean Audit.lean
lake env lean AuditCollatzSuites.lean
```

See [`formalization.yaml`](formalization.yaml) for the machine-readable catalog.
