import Langlands.ExteriorCubeConverse.Shapes
import Langlands.ExteriorCubeConverse.PoleCalculus
import Langlands.ExteriorCubeConverse.FourPlanes
import Langlands.ExteriorCubeConverse.Hessian
import Langlands.ExteriorCubeConverse.Attainment
import Langlands.ExteriorCubeConverse.Converses
import Langlands.ExteriorCubeConverse.Roots
import Langlands.ExteriorCubeConverse.Satake

/-!
# Preprint 28: Exterior-cube pole bounds for `GL_8`, converse characterization of
`Ad(GL_3)`, and proper twisted endoscopic transfer to `PGSO_8`

Umbrella module.  Map to the paper:

* **Theorem A** — `Shapes` (Table 1, all 22 partitions of 8, bound `≤ r`, equality exactly
  on `8, 2+6, 3+5, 4+4, 2+3+3, 2^4`, conditional `theoremA_le`/`theoremA_equality` from the
  analytic per-shape bounds packaged in `ExteriorCubePoleInput`), `PoleCalculus`
  (decomposition (2.1), Newton identities, the quadratic-character triple bounds of
  Section 3), `Attainment` (exact character certificates on all six equality shapes).
* **Theorem B** — `FourPlanes` (shape `2^4`: saturation and four-plane rigidity, unique
  fourfold saturation in `(ℤ/9)²`, `𝔽₃²` converse and controls), `Hessian` (shape `4+4`:
  quarter-turn lemma, `H_36 = C_3² ⋊ C_4`, characters, clock/shift/Fourier realization),
  `Converses` (shapes `2+3+3`, `2+6` determinant bookkeeping), `Satake.theoremB_automorphy`
  (Lapid step, conditional).
* **Theorem C** — `Roots` (folded `D_4`, `G_2`, `SL_3`, `SO_4` classification over all
  rational phases, isogeny indices, cubic and quadratic Weil actions, Spin character,
  `Spin_8` block kernel), `Satake.theoremC` (conditional on `TransferInputs`).
* **Theorem D** — `Converses.theoremD` (compact step, conditional on
  `ThreeFiveCompactData`).
* **Corollary 10.1** — `Satake.corollary_exponent_bound` (`|a| ≤ 1/4 - 1/130`, conditional on
  `WeakAdjointInputs`), with all exponent arithmetic proved.
-/
