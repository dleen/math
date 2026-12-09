import Mathlib

/-!
# Exact arithmetic for the explicit 5/2 estimates in Paper 18

These are the rational comparisons in `thm:sparse-explicit` and
`thm:gaps-sturmian`. They do not assert the Fourier or Mahler estimates from
which the full counting theorems require additional arguments.
-/
namespace DleenMath.IntervalEndpoints

/-- The nine-block fit in `thm:sparse-explicit`. -/
theorem nine_block_constants :
    (25 / 9 : ℚ) * (16 / 9 : ℚ) ^ 6 < 88 ∧ (16 / 9 : ℚ) ^ 6 < 32 := by
  norm_num

/-- The search ratio `log_(5/2) 2 < 7/9`, in denominator-free form. -/
theorem search_ratio_certificate : (2 : ℕ) ^ 16 < 5 ^ 7 := by norm_num

/-- The moment-exponent comparisons for `K=1` in `thm:sparse-explicit`. -/
theorem moment_constants_one :
    (536 / 441 : ℚ) ^ 14 < (5 / 2 : ℚ) ^ 3 ∧ (536 / 441 : ℚ) ^ 8 < 5 := by
  norm_num

/-- The moment-exponent comparisons for `K=2` in `thm:sparse-explicit`. -/
theorem moment_constants_two :
    (11 / 8 : ℚ) ^ 20 < (5 / 2 : ℚ) ^ 7 ∧ (11 / 8 : ℚ) ^ 5 < 5 ∧
    (620 * (8 / 11) : ℚ) < (85 / 58 : ℚ) ^ 16 := by
  norm_num

/-- The root and entropy comparison for `K=2`. -/
theorem entropy_constants_two :
    (147 / 100 : ℚ) ^ 16 < 2 ^ 9 ∧
    (85 / 58 : ℚ) ^ 3 < (85 / 58 : ℚ) ^ 2 + 1 ∧
    (147 / 100 : ℚ) ^ 2 + 1 < (147 / 100 : ℚ) ^ 3 := by norm_num

/-- Both displayed lower bounds for the saving exponent exceed `1/20+1/2000`. -/
theorem explicit_delta_margins :
    (1 / 20 + 1 / 2000 : ℚ) < 7 / 46 - 13 / 128 ∧
    (1 / 20 + 1 / 2000 : ℚ) < 17 / 320 := by norm_num

/-- Converting the entropy bounds and the moment exponents to the two
explicit lower bounds for `Delta` in `thm:sparse-explicit`. -/
theorem explicit_delta_bounds (theta : ℝ) :
    (theta < 16 / 23 → 7 / 46 - 13 / 128 <
      (1 - theta) / 2 - (7 * (3 / 14) + 1 / 8) / 16) ∧
    (theta < 9 / 16 → 17 / 320 <
      (1 - theta) / 2 - (7 * (7 / 20) + 1 / 5) / 16) := by
  constructor <;> intro h <;> linarith

/-- Absorption of the factor `2^165` at `log_2 X ≥ 10^8`, the final
arithmetic step in `thm:sparse-explicit`. -/
theorem explicit_exponent_absorption (N theta delta : ℝ)
    (hN : 10 ^ 8 ≤ N) (hd : 1 / 20 + 1 / 2000 ≤ delta) :
    165 + theta * N - delta / 100 * N ≤ (theta - 1 / 2000) * N := by
  have h0 : 0 ≤ N := by linarith
  have hmul := mul_le_mul_of_nonneg_right hd h0
  nlinarith

/-- Positivity of the coefficient used for Sturmian prescribed gaps,
`thm:gaps-sturmian`, proved as an exact integer comparison. -/
theorem sturmian_gap_constant : (5 : ℚ) ^ 71 < 2 ^ 171 := by norm_num

/-- Positive determinant gain in `thm:gaps-ap`. -/
theorem progression_gain_positive : 0 < Real.log ((128 : ℝ) / 125) := by
  apply Real.log_pos
  norm_num

/-- The elementary envelope for error positions used in
`thm:canonical-shift-errors`. This proves the induction on the two parities
once the preceding two-target estimates have produced their inequalities. -/
theorem error_positions_bound (theta r : ℝ) (htheta : 0 ≤ theta) (_hr : 0 ≤ r)
    (t : ℕ → ℝ) (hzero : t 0 ≤ 0) (hone : t 1 ≤ theta * r)
    (hstep : ∀ k, t (k + 2) ≤ theta * r + (1 + theta) * t k) (k : ℕ) :
    t k ≤ ((1 + theta) ^ ((k + 1) / 2) - 1) * r := by
  have hbase : 0 ≤ 1 + theta := by linarith
  induction k using Nat.twoStepInduction with
  | zero => simpa using hzero
  | one => simpa using hone
  | more k ih _ =>
    have hm := mul_le_mul_of_nonneg_left ih hbase
    have hpow : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
    rw [hpow, pow_succ]
    nlinarith [hstep k]

/-- The zero- and one-error thresholds both simplify to `theta`. -/
theorem one_error_threshold (theta : ℝ) :
    (1 + theta) ^ ((0 + 2) / 2 : ℕ) - 1 = theta ∧
    (1 + theta) ^ ((1 + 2) / 2 : ℕ) - 1 = theta := by
  constructor <;> norm_num

end DleenMath.IntervalEndpoints
