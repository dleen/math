# [Frobenius History Fields and an Exact Criterion for Reaching 1](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Attaches to every positive integer $n$ the characteristic-$2$ Frobenius history series $W_n(z) = \sum_{j \ge 0:\, T^j(n)\text{ odd}} z^{2^j T^j(n)} \in \mathbb{F}_2((z))$ and embedded history field $K_n = \mathbb{F}_2(z, W_n) \subset \mathbb{F}_2((z))$ over $K = \mathbb{F}_2(z)$, together with the fixed Artin–Schreier element $A(z) = \sum_{j \ge 0} z^{2^j}$ ($A^2 + A = z$). Proves two unconditional classifications discharging every classification hypothesis left open in earlier detector modules: (1) $W_n$ is algebraic over $K$ if and only if the shortcut orbit of $n$ is eventually periodic, with exact minimal polynomial $Y^{2^p} + Y + B_{n,t,p}(z)$ and exact degree $[K_n : K] = 2^p$ for least eventual shortcut period $p$; and (2) $A \in K_n$ if and only if $n$ reaches $1$ under the ordinary unaccelerated Collatz map, equivalently $K_n \cap K_1 \neq K$. Establishes the sharp finite decision test for any supplied nonzero polynomial relation $P(z, W_n) = 0$ (horizon $\lfloor \log_2(2\deg_z P)\rfloor$ for $n > 1$), the exact quartic-clock relation height $2^t \le h_{\min} < 2^{t+1}$, the arbitrary-pair field-intersection criterion $K_n \cap K_m \neq K \iff \mathrm{Meet}(n, m)$, the prime edge-ideal presentation of the abstract quotient algebra $\mathcal{A} = K[X_n : n \ge 1]/I_{\mathrm{edge}} \hookrightarrow \mathbb{F}_2((z))$, and the involutive component-flip classification of $\mathrm{End}_K(\mathcal{A}) = \mathrm{Aut}_K(\mathcal{A})$, giving $(\forall n \ge 1,\; n\text{ reaches }1) \iff |\mathrm{Aut}_K(\mathcal{A})| = 2$.

## Formal Verification

Every main theorem is formally verified in Lean 4 (`Langlands.History.A_mem_iff_ordinary_hits_one`, `HistoryClassification`, `HistoryUnitCriterion`, `HistoryRelationDecision`, `HistoryQuarticClock`, `UnitSubfield`, `JointFieldMeeting`, `JointPresentation`, `JointAutomorphisms`; Lean `v4.33.1`, Mathlib `0df444a3`, zero `sorry`, standard axioms only) in the companion research repository at commit `c50b14b`, discharging the explicit imports of [`lean/Langlands/History.lean`](../../lean/Langlands/History.lean) and [`lean/Langlands/HistoryDetector.lean`](../../lean/Langlands/HistoryDetector.lean) (note that `lean/Langlands/` already ships `HistoryClassification.lean` and `JointOrbitAlgebra.lean`). Porting the remaining unconditional endpoints into `lean/` is a separately scoped follow-through.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026FrobeniusHistoryFields,
  author = {Leen, David},
  title = {{Frobenius History Fields and an Exact Criterion for Reaching 1}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/16-frobenius-history-fields-collatz/paper.pdf}},
  year = {2026}
}
```
