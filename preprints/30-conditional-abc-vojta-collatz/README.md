# [Conditional abc and Vojta Consequences for Collatz Orbits and Cycles: Circuit Base Collapse, Visible Prime Floors, Gap-Chain Doubling, and Finite-Horizon Barriers](paper.pdf)

David Leen

December 8, 2026 · Preprint · License: CC BY 4.0

## Result

Establishes a self-contained Lean 4--verified suite (53 audited declarations across four modules, zero `sorry`, zero `native_decide`, standard axioms only) mapping exactly what the effective rational `abc` inequality and multi-term Vojta inequalities imply—and provably fail to imply—for Collatz orbits and cycles:

1. **Two-run circuit base collapse and radical floors (`Langlands.AbcCircuitBounds`):** Exact gcd cancellation $d = \gcd(u \cdot 3^p, 2^\ell - 1) \mid m$ in the two-run transition equation $u \cdot 3^p + (2^\ell - 1) = 2^{q+\ell} m$ collapses the two-run rise slope from $1 + \log_2 3 \approx 2.585$ to $1 + (1 + \alpha)\varepsilon$ and the per-circuit growth base from $\log_2 3 \approx 1.58496$ to $\beta(\varepsilon) = \sqrt{\alpha + (\alpha^2-1)\varepsilon} \to \sqrt{\log_2 3} \approx 1.25895 < 1.3$, propagating to all-start clock excess, open-circuit $K$-bounds, positive window emptiness, bounded-radical escape/cycle exclusion, and a conic three-circuit height bound. An exact extremal sequence (`abc_sqrt_alpha_sharp_control`) certifies that pairwise/block `abc` hits a hard floor at $\sqrt{\log_2 3} > 1$.
2. **Complete elimination of the cycle cube-power loophole (`Langlands.AbcCycleCubeAndVojta`, Part I):** Using $\mathrm{rad}(m)^3 \mathrm{cube}(m)^2 \mid m^3$ and the $4/3 > 1$ double-entry threshold around a cycle, proves $B_3(C) \le \frac{3(1+2\varepsilon)}{4(1+\varepsilon)} B(C) + \frac{3}{4}r(\log 6 + \log K)$ and $|P_{\mathrm{vis}}(C)| \ge \frac{1-2\varepsilon}{16(1+\varepsilon)}\log M - O(1)$ (explicitly $\frac{1}{22}\log M - O(1)$ under `AbcInequality`) for **every** positive odd Syracuse cycle without any near-extremal or bounded-height hypothesis.
3. **Multi-circuit Vojta hierarchy and linear-drift barrier (`Langlands.AbcCycleCubeAndVojta`, Part II):** Exact $(r+2)$-term $r$-circuit telescoping identity canceling all $2r$ prime-power exponents from the radical, driving the per-circuit growth base to $\alpha^{1/(r+1)} + \varepsilon \to 1^+$, paired with the certified linear-drift survival barrier (`linear_logHeight_growth_survives_all_finite_r`) showing why no fixed finite-$r$ Vojta/ABC bound excludes linear log-height escape.
4. **Height-1 gap-chain doubling and $p \ge 5$ integrality sensitivity (`Langlands.AbcHeight1GapChain`):** Exact transition gcd $\gcd(2^Q m', 3^{L+1}m) = |u|$ for $|u| \in \{1, 2, 3\}$ yields $2^s 3^{(1+2\varepsilon)r} \le K_\varepsilon^E (X/E)^{(1+2\varepsilon)E}$, strictly doubling the unconditional height-1 gap-chain constant from $1$ to $2 + 2\varepsilon$ and extending verbatim to positive second-order mixed differences ($|F_{j,m}| \le 8$), while incurring a $\chi^{1+2\varepsilon}\mathrm{rad}(\chi)^{1+\varepsilon}$ penalty per transition on rational laps of reduced denominator $\chi > 1$.

## Conditional Scope & Lean 4 Verification

5. **Existential-$K$ `ClassicalAbcStatement` wrappers and $r=2$ four-term exceptional-locus analysis (`Langlands.AbcExistentialWrappers`, `verify/check_r2.py`):** Decouples all four $abc$ consequences from the hard-coded `tower 3 (12n+90)` constants via `ClassicalAbcStatement`, bridges verbatim from the pairwise-coprime shape of `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`, and isolates the exact $r=2$ four-term obstruction: all four terms are positive with no vanishing proper subsum and $g = \gcd(T_0,T_1,T_2,T_3) \mid u_2$, so off the four-term exceptional locus $Z_\varepsilon$ the projective inequality is verbatim `MultiCircuitRadicalBound`; however, the rational conic $Q : X_1(X_0+X_1) = X_0 X_2 \subset Z_\varepsilon$ is hit by integer starts $y_0 \in \{1, 195, 293\}$ (only hits for odd $y_0 < 4\cdot 10^6$, checked by `verify/check_r2.py`) and is recovered by `conic_threeCircuit_height_bound`, while the remaining unlisted curves of $Z_\varepsilon$ keep universal $\alpha^{1/3}$ collapse conditional outside $S_\varepsilon \cup Q$ (`threeCircuit_logHeight_bound_of_fourTerm`).

## Conditional Scope & Lean 4 Verification

All `abc` and Vojta theorems explicitly take `NaturalInequalityAt`, `ClassicalAbcStatement`, `AbcInequality`, or the stated $(r+2)$-term Vojta inequality as a hypothesis; no proof of `abc` or Vojta is claimed. Formalized in [`lean/Langlands/AbcCircuitBounds.lean`](../../lean/Langlands/AbcCircuitBounds.lean), [`lean/Langlands/AbcCycleCubeAndVojta.lean`](../../lean/Langlands/AbcCycleCubeAndVojta.lean), [`lean/Langlands/AbcHeight1GapChain.lean`](../../lean/Langlands/AbcHeight1GapChain.lean), and [`lean/Langlands/AbcExistentialWrappers.lean`](../../lean/Langlands/AbcExistentialWrappers.lean) (53 declarations, Lean `v4.36.0`, zero `sorry`, zero `native_decide`, zero custom axioms; audited separately from unconditional suites in [`lean/AuditConditionalAbc.lean`](../../lean/AuditConditionalAbc.lean)), plus exact integer checks in [`verify/check_r2.py`](verify/check_r2.py).

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026ConditionalAbcVojtaCollatz,
  author = {Leen, David},
  title = {{Conditional abc and Vojta Consequences for Collatz Orbits and Cycles: Circuit Base Collapse, Visible Prime Floors, Gap-Chain Doubling, and Finite-Horizon Barriers}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/30-conditional-abc-vojta-collatz/paper.pdf}},
  year = {2026}
}
```
