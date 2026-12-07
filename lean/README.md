# Lean 4 Formalizations (`DleenMath`)

This directory contains clean, standalone **Mathlib-only** Lean 4 (`v4.33.1`) formalizations accompanying Papers 01–03, 13, and 14.

Every module builds with `lake --wfail build`, zero `sorry`, zero `native_decide`, zero custom axioms, and depends strictly on Lean's standard axioms `{propext, Classical.choice, Quot.sound}`.

## Modules

| Paper | Lean module(s) | Scope |
|---|---|---|
| [01 — Greedy $\beta$-Expansions & Exact-Overlap Transcendence](../preprints/01-algebraic-base-complexity/paper.pdf) | `DleenMath/AlgebraicBaseComplexity.lean` | Finite carry-graph criterion, mod-$P$/mod-$Q$ overlap criteria, unconditional overlap dichotomy, rational-base non-periodicity, exponential complexity from polynomial separation |
| [02 — Multi-Scale Preimage Rigidity on Compact Abelian Groups](../preprints/02-multiscale-preimage-rigidity/paper.pdf) | `DleenMath/MultiScale/MultiScaleRigidityBook.lean`, `DleenMath/MultiScale/MultiScaleDeepBook.lean` (+ 4 core support files) | Universal compact-group covering law, $\dim_H(B) = r$ on $\mathbb{T}^r$, $h_k$-null transfer ($\mathcal{G}_k$, quantitative normality, $\mu(x)=2$, Beurling–Carleson), sub-polynomial Shannon entropy dimension $=1$, backward preimage chains, coset-free $E^n B \subseteq D^n B$, $B_{24}$ & $[1/4,3/4]$ |
| [03 — Exterior Commutators & Centered-Height Packing in Division Towers](../preprints/03-elliptic-division-towers/paper.pdf) | `DleenMath/DivisionTowerBook.lean` | Evaluation duality, stable-endomorphism Nakayama + 2D counterexample, $\mathbb{F}_q$ greedy direct-sum subspaces, lacunary sign-sum separation + sharpness, open-ball centered averaging, finite-group rank-$d$ character bound, packing bound $2^{r-1} \le |G|^d$ |
| [13 — Unconditional Automorphic Descent from GL₇ to G₂ via Residual Spherical Unitarity](../preprints/13-gl7-g2-residual-unitarity/paper.pdf) | `DleenMath/E7UnitarityCertificate.lean` | Root and face data, real cube coverage, reduced reflection words, and exact negative quadratic witnesses. The paper supplies the automorphic and Hecke-theoretic deductions. |
| [14 — Residual Spherical Unitarity and Satake Containment for Exceptional Langlands–Shahidi L-Functions](../preprints/14-exceptional-residual-unitarity/paper.pdf) | `DleenMath/ExceptionalUnitarityCertificate.lean` (+ 7 submodules) | All 120 `E₈` roots & 141 active systems, all 2,269 inner & 531 outer `E₈/A₇` exclusions (reflection + 27 root-line), bypass showcase, all 23 maximal gradings, `E₆`/`E₇` alcove bounds, degree-56 contact roots & Example 5.1, and `E₈/D₇` half-spin control. The paper and embedded cell enumerator supply simplex coverage and automorphic/arithmetic deductions. |

## Building and Auditing Axioms

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean Audit.lean
```

See [`formalization.yaml`](formalization.yaml) for the machine-readable catalog.
