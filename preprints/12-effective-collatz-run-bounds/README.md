# [Open-Path First-Crossing Descent and Infinite Schedule Sieving for the Collatz Map](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Targets two directions beyond finite closed-cycle run counts (such as Hercher's $m \le 91$), using only an in-tree formalized Rhin (1987) Padé estimate (Lean 4: `TwoTorusCircuit`, `SimonsTwoCircuit`, `OpenCircuitDescent`, `FareyOpenDescent`, `ConditionalRunEnvelope`, `TwoSidedCycleSieve`, `UniversalCycleBounds`; zero `sorry`, zero custom axioms): proves unconditional zero-Barina open-path partial-drop FIRST strict descent for $1 \le r \le 5$ in Lean 4 and extends this to $1 \le r \le 12$ via three unimodular Farey brackets and an exact replay of all $10{,}246$ odd starts up to $20{,}493$; proves unconditional above-floor open-path descent for $1 \le r \le 81$ ($n > 2.8\cdot 10^{19}$) and $1 \le r \le 91$ ($n > 2^{71}$) with formalized sharpness controls at $r = 82, 92$ (recovering Hercher's $m \le 91$ closed-cycle bound as a conditional corollary); and proves an infinite two-sided single-schedule cycle exclusion for every $R \ge 4815$, $4 \le q \le R/16$ (Lean-verified at $R \ge 8192$), minimum-neighborhood prefix expansion, $2^{820}$ telescoping Rhin height caps, and strict Jensen bounds.

## Lean 4 Verification

Formalized in [`lean/Langlands/TwoTorusCircuit.lean`](../../lean/Langlands/TwoTorusCircuit.lean), [`lean/Langlands/SimonsTwoCircuit.lean`](../../lean/Langlands/SimonsTwoCircuit.lean), [`lean/Langlands/OpenCircuitDescent.lean`](../../lean/Langlands/OpenCircuitDescent.lean), [`lean/Langlands/FareyOpenDescent.lean`](../../lean/Langlands/FareyOpenDescent.lean), [`lean/Langlands/ConditionalRunEnvelope.lean`](../../lean/Langlands/ConditionalRunEnvelope.lean), [`lean/Langlands/TwoSidedCycleSieve.lean`](../../lean/Langlands/TwoSidedCycleSieve.lean), [`lean/Langlands/UniversalCycleBounds.lean`](../../lean/Langlands/UniversalCycleBounds.lean), and [`lean/Langlands/SubLog3ClockExcess.lean`](../../lean/Langlands/SubLog3ClockExcess.lean) (Lean `v4.33.1`, zero `sorry`, zero custom axioms; audited in [`lean/AuditCollatzSuites.lean`](../../lean/AuditCollatzSuites.lean)).

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026OpenPathCycleSieve,
  author = {Leen, David},
  title = {{Open-Path First-Crossing Descent and Infinite Schedule Sieving for the Collatz Map}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/12-effective-collatz-run-bounds/paper.pdf}},
  year = {2026}
}
```
