# [Cubic Brauer Classes and Weight-One Cusp Forms on Terminating Collatz Trajectories](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Proves the complete joint-occurrence theorem for cubic Brauer classes and normalized weight-one dihedral cusp forms attached to completed $\mathtt{110}$ seams on terminating shortcut Collatz trajectories. Over any finite number field $L$ containing $F_0 = \mathbb{Q}(\zeta_3, \sqrt[3]{2}, \sqrt[3]{3}, \sqrt[3]{5}, \sqrt[3]{7}, \sqrt[3]{11})$, the same-site cyclic-algebra pairing $(t_1/t_3, t_1/t_2)_3 \in \mathrm{Br}(L)[3]$ vanishes identically via an explicit fractional linear norm identity. By contrast, for every rank $r \ge 0$ and tolerance $\varepsilon > 0$, a single positive first-hit trajectory $n \to \cdots \to 1$ with strictly increasing later seam clocks realizes $r$ $\mathbb{F}_3$-linearly independent delayed cross-site Brauer classes in $\mathrm{Br}(L)[3]$, places every complex embedding of the complete terminal product within $\varepsilon$ of $1$, keeps both inverse directions of every selected full Haar Fourier coefficient nonzero, and attaches to the exact same rational radicands normalized weight-one cusp forms $f \in S_1(\Gamma_1(N))$ (satisfying the good-prime Hecke coefficient recurrence away from the level) via binary Eisenstein theta series with exact cubic root-count prime traces and good-prime Hecke recurrences. Also records the concrete $63$-step control at $n = 1132923$ ($p = 21787$), the written generic two-block criterion ($13, 53 \in E^{\times 3}$), and a separate written-results section on the prime-square inertia readout, single-cusp conductor measurement, and open fixed-orbit opposing target.

## Formal Verification and Provenance

The main theorem and concrete control are formally verified in Lean 4 (`Langlands.JointBrauerOccurrence.joint_occurrence`, `Langlands.TerminalHecke`, `Langlands.SeamBrauerTheorem`, `Langlands.BrauerExample21787`; Lean `v4.33.1`, Mathlib `0df444a3`, zero `sorry`, standard axioms only) in the companion research repository at commit `c50b14b`. Cubic reciprocity uses an adapted subset of TauCeti (commit `37c29af415b0e53426f94a3fd8d7de6849a984c4`, Apache 2.0 license), and the Brauer tensor group law adapts Xie and Zhang's `BrauerGroup` (commit `cae7d35558aa7ab03424fcdb834cce6e389b8c15`, Apache 2.0 license). Porting the Lean import closure into `lean/` is a separately scoped follow-through.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026CubicBrauerWeightOne,
  author = {Leen, David},
  title = {{Cubic Brauer Classes and Weight-One Cusp Forms on Terminating Collatz Trajectories}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/15-cubic-brauer-weight-one-collatz/paper.pdf}},
  year = {2026}
}
```
