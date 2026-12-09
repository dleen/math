# [Range, Basin Distance, and Periodic Obstructions for the Collatz Transfer Operator on Weighted Dirichlet Spaces](paper.pdf)

David Leen

December 8, 2026 · Preprint · License: CC BY 4.0

## Summary

Develops the Lean-4-verified Hilbert-space operator theory of the shortcut Collatz transfer operator $Q_\eta$ on weighted Dirichlet spaces $\mathcal{D}_\eta$ ($w_\eta(m) = m(1+\log m)^\eta$) and the iterated-log space $\mathcal{D}_*$: exact polynomial-range characterization ($\eta \ge -1$ and $\mathcal{D}_*$), monomial omission, Collatz return equivalence, unconditional non-closedness of range across all $\eta \in \mathbb{R}$, conditional critical trichotomy on $[-1, 1]$, exact supercritical basin distance $\operatorname{dist}_{\mathcal{D}_\eta}(e_1, \overline{\operatorname{ran}(I - Q_\eta)})^2 = (\sum_{n \in B} w_\eta(n)^{-1})^{-1}$ for $\eta > 1$ with Abelian density limit $1/\delta$ and trial-vector criterion, four finite-level periodic obstructions (the $3/4$ stationarity defect, strict finite-level worst-lift endpoint rigidity $\lambda_{\max}(k, 1) < 1$ at $p = 1$, the $\Lambda(2)=1$ second-order obstruction, and the nonuniform periodic variational defect with minimizer $\phi_a = q d_a/\delta$), circle-weight positivity, and rational-IFS exclusions.

## Finite-Support Variational Duality and Predecessor-Subtree Flow (Lean 4 verified)

For every finite support $S \subset \mathbb{N}_+$ containing $\{1, 2\}$, `Langlands.CartierFiniteFlowDuality` (7 audited theorems in `lean/AuditCollatzSuites.lean`) proves the exact finite-support infimum $\inf_{\operatorname{supp}(u) \subseteq S} \|e_1 - (I - Q_\eta)u\|_{\mathcal{D}_\eta}^2 = M_S(\eta)^{-1}$, uniquely realized on $B_S \setminus \{1\}$ by the predecessor-subtree mass-flow vector $\phi_S^*$. Consequently, the limits $S \uparrow \mathbb{N}_+$ and $\eta \downarrow 1$ do not commute, and any $S$-supported trial achieving normalized energy $\le B$ must capture staying mass $(\eta - 1)M_S(\eta) \ge B^{-1}$. Companion numerical diagnostics illustrate why nine non-periodic analytic/Krylov trial families (435 columns at $N = 30{,}000$, $\eta = 1.05$) remain $30.14\%$ above the exact finite optimum and exhibit $314.514\times$ subtree-mass dispersion at identical $(v_2, \bmod 27, \tau, \text{octave})$.

## Boundary law, regular part, and computability

For each real $\eta>1$, the probability $\pi_\eta(n)=\mathbf1_B(n)/(M_\eta(B)w_\eta(n))$ is the squared orthonormal-coordinate distribution of the normalized basin projection of $e_1$. As $\eta\downarrow1$, its visit-cylinder masses tend to $m_v/h$, and its terminal-residue pushforwards converge weakly to $\nu/h$. Paper 19's $M$ is denoted $\mathfrak M$ here to distinguish the boundary measure from reciprocal mass; $m_v,h,\nu,\Pi$ keep their Paper 19 meanings. Paper 19's critical-projection cross-link currently calls this same sampler $\kappa_\eta$; here $\pi_\eta=\kappa_\eta$.

P01's bound $\#(B\cap[1,x])=hx+O_\gamma(x(1+\log x)^{-\gamma})$, for $0<\gamma<5/143$, makes $F_B(\eta)=M_\eta(B)-h/(\eta-1)$ holomorphic on $\Re\eta>1-\gamma$. With $\kappa_B=F_B(1)$ and $\epsilon=\eta-1$, the squared distance is $\epsilon/h-\kappa_B\epsilon^2/h^2+O(\epsilon^3)$. The shifted weight contributes a necessary $h$ term to the finite-part integral.

At any fixed **computable** real $\eta>1$, the distance is computable if and only if $B$ is decidable. The proof uses positive computable summable weights and enumeration of the basin; no density premise is needed. [Paper 21](../21-pointwise-clock-laws-computability/paper.pdf) links this to computability of $h$ and of a central-bin onset under its analytic premises. [Paper 19](../19-terminal-residue-cantor-support/paper.pdf) supplies the predecessor densities, boundary measure, and residue law.

## Source and assurance checks

The new boundary, holomorphic-continuation, second-order, and computability results are written proofs. They have not been newly formalized or subjected to a Lean audit here. The residue convergence is weak, not total-variation convergence, and the proofs do not compute $h$, decide the basin, or establish the Collatz conjecture. P01's constants and the finite part are not numerically evaluated.

Bibliographic checks use James C. Hateley's [version 6, Lemma 3.2](https://www.preprints.org/manuscript/202511.1440/v6), Naoufal El Jaouhari's [actual title and Zenodo record](https://zenodo.org/records/23025918), and Maxwell C. Siegel's [dissertation](https://arxiv.org/abs/2412.02902) and [Hydra/numen paper, version 5](https://arxiv.org/abs/2601.17030v5). Hateley's branch-weighted ordinary-map operator is distinguished from this paper's shortcut operator; no spectral-gap claim is imported from it. The decisive Paper 19 boundary-measure proof and P01 density-rate proof were read at source level.

## Lean 4 Verification

Formalized in [`lean/Langlands/DirichletCartierRange.lean`](../../lean/Langlands/DirichletCartierRange.lean), [`lean/Langlands/DirichletCartierSharp.lean`](../../lean/Langlands/DirichletCartierSharp.lean), [`lean/Langlands/CartierBasinDistance.lean`](../../lean/Langlands/CartierBasinDistance.lean), [`lean/Langlands/CartierObstructions.lean`](../../lean/Langlands/CartierObstructions.lean), [`lean/Langlands/CartierFluxCost.lean`](../../lean/Langlands/CartierFluxCost.lean), [`lean/Langlands/CartierFiniteFlowDuality.lean`](../../lean/Langlands/CartierFiniteFlowDuality.lean), and [`lean/Langlands/ComponentDensity85.lean`](../../lean/Langlands/ComponentDensity85.lean) (Lean `v4.36.0`, zero `sorry`, zero custom axioms; audited in [`lean/AuditCollatzSuites.lean`](../../lean/AuditCollatzSuites.lean)).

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
