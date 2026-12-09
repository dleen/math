import Langlands.HypersurfaceConstant.Bounds
import Langlands.HypersurfaceConstant.Geometry
import Langlands.HypersurfaceConstant.Cubic
import Langlands.HypersurfaceConstant.Minimum
import Langlands.HypersurfaceConstant.Witness

/-! Formalization of Paper 32, *Two-Sided Sharpening of Chenevier's Hypersurface
Constant via Reshaped Weil Windows, Rankin–Selberg Positivity, and Level-One
Symplectic Witnesses*.

`Bounds` proves the lower-bound deductions from the stated explicit-formula,
Gaussian-comparison and numerical enclosure hypotheses. `Cubic` treats the two
direct cubic controls. `Witness` checks the integer profile against the
Jacobian-ring coefficients and the logarithmic-derivative recurrence.
-/
