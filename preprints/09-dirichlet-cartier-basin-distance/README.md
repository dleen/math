# [Range, Basin Distance, and Periodic Obstructions for the Collatz Transfer Operator on Weighted Dirichlet Spaces](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Develops the Lean-4-verified Hilbert-space operator theory of the shortcut Collatz transfer operator $Q_\eta$ on weighted Dirichlet spaces $\mathcal{D}_\eta$ ($w_\eta(m) = m(1+\log m)^\eta$) and the iterated-log space $\mathcal{D}_*$: exact polynomial-range characterization ($\eta \ge -1$ and $\mathcal{D}_*$), monomial omission, Collatz return equivalence, unconditional non-closedness of range across all $\eta \in \mathbb{R}$, conditional critical trichotomy on $[-1, 1]$, exact supercritical basin distance $\operatorname{dist}_{\mathcal{D}_\eta}(e_1, \overline{\operatorname{ran}(I - Q_\eta)})^2 = (\sum_{n \in B} w_\eta(n)^{-1})^{-1}$ for $\eta > 1$ with Abelian density limit $1/\delta$ and trial-vector criterion, four finite-level periodic obstructions (the $3/4$ stationarity defect, strict finite-level worst-lift endpoint rigidity $\lambda_{\max}(k, 1) < 1$ at $p = 1$, the $\Lambda(2)=1$ second-order obstruction, and the nonuniform periodic variational defect with minimizer $\phi_a = q d_a/\delta$), circle-weight positivity, and rational-IFS exclusions.

## Lean 4 Verification

Formalized in [`lean/Langlands/DirichletCartierRange.lean`](../../lean/Langlands/DirichletCartierRange.lean), [`lean/Langlands/DirichletCartierSharp.lean`](../../lean/Langlands/DirichletCartierSharp.lean), [`lean/Langlands/CartierBasinDistance.lean`](../../lean/Langlands/CartierBasinDistance.lean), [`lean/Langlands/CartierObstructions.lean`](../../lean/Langlands/CartierObstructions.lean), [`lean/Langlands/CartierFluxCost.lean`](../../lean/Langlands/CartierFluxCost.lean), and [`lean/Langlands/ComponentDensity85.lean`](../../lean/Langlands/ComponentDensity85.lean) (Lean `v4.33.1`, zero `sorry`, zero custom axioms; audited in [`lean/AuditCollatzSuites.lean`](../../lean/AuditCollatzSuites.lean)).

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026DirichletCartierBasin,
  author = {Leen, David},
  title = {{Range, Basin Distance, and Periodic Obstructions for the Collatz Transfer Operator on Weighted Dirichlet Spaces}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/09-dirichlet-cartier-basin-distance/paper.pdf}},
  year = {2026}
}
```
