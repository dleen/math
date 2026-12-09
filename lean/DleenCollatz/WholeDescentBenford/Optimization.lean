import Mathlib

/-! # Exponent-parametric cutoff optimization

The exponent-ten certificate and a future sharp 7.616 input use the same
optimization. The latter is never obtained by weakening or renaming ten.
-/

namespace Collatz.WholeDescentBenford

/-- Optimize a real-cutoff estimate at any nonnegative Diophantine exponent. -/
theorem discrepancy_rate_of_exponent (η D C N : ℝ) (hη : 0 ≤ η) (hC : 0 ≤ C) (hN : 2 ≤ N)
    (hcut : ∀ H : ℝ, 1 ≤ H →
      D ≤ C * (1 / H + H ^ η * (1 + Real.log N) ^ 2 / N)) :
    D ≤ (2 * C * (1 + 1 / Real.log 2) ^ 2) *
      N ^ (-(1 / (η + 1))) * (Real.log N) ^ 2 := by
  have hNp : 0 < N := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  have hlogN0 : 0 ≤ Real.log N := by linarith
  have hr : 0 ≤ (1 / (η + 1)) := by positivity
  have hH : 1 ≤ N ^ (1 / (η + 1)) := Real.one_le_rpow (by linarith) hr
  have hpow : (N ^ (1 / (η + 1))) ^ η / N = N ^ (-(1 / (η + 1))) := by
    calc
      (N ^ (1 / (η + 1))) ^ η / N =
          N ^ ((1 / (η + 1)) * η) / N := by rw [Real.rpow_mul hNp.le]
      _ = N ^ ((1 / (η + 1)) * η - 1) := by
        rw [Real.rpow_sub hNp, Real.rpow_one]
      _ = N ^ (-(1 / (η + 1))) := by
        congr 1
        field_simp [ne_of_gt (by linarith : 0 < η + 1)]
        ; ring
  have hinv : 1 / N ^ (1 / (η + 1)) = N ^ (-(1 / (η + 1))) := by
    rw [Real.rpow_neg hNp.le, one_div]
  have hb := hcut (N ^ (1 / (η + 1))) hH
  have hrearr : (N ^ (1 / (η + 1))) ^ η * (1 + Real.log N) ^ 2 / N =
      (N ^ (-(1 / (η + 1)))) * (1 + Real.log N) ^ 2 := by
    rw [mul_div_right_comm, hpow]
  rw [hinv, hrearr] at hb
  have hsq : 1 ≤ (1 + Real.log N) ^ 2 := by nlinarith
  have hpow0 : 0 ≤ N ^ (-(1 / (η + 1))) := (Real.rpow_pos_of_pos hNp _).le
  have hfirst : D ≤ 2 * C * N ^ (-(1 / (η + 1))) * (1 + Real.log N) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC hpow0)
    nlinarith
  have hratio : 1 ≤ Real.log N / Real.log 2 := (one_le_div hlog2).mpr hlogN
  have hlin : 1 + Real.log N ≤ (1 + 1 / Real.log 2) * Real.log N := by
    have heq : Real.log N / Real.log 2 = (1 / Real.log 2) * Real.log N := by ring
    rw [heq] at hratio
    nlinarith
  have hsq' := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log N) hlin 2
  have hm := mul_le_mul_of_nonneg_left hsq' (mul_nonneg (by positivity : 0 ≤ 2 * C) hpow0)
  calc
    D ≤ 2 * C * N ^ (-(1 / (η + 1))) * (1 + Real.log N) ^ 2 := hfirst
    _ ≤ 2 * C * N ^ (-(1 / (η + 1))) *
        ((1 + 1 / Real.log 2) * Real.log N) ^ 2 := hm
    _ = (2 * C * (1 + 1 / Real.log 2) ^ 2) *
        N ^ (-(1 / (η + 1))) * (Real.log N) ^ 2 := by ring

end Collatz.WholeDescentBenford
