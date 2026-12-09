import DleenMath.LatticeSkewness.CofactorLower

/-!
# Uniform lower half of Theorem 1.1

The cofactor bound has precisely the paper's leading and linear terms. Its
error divided by the width tends to zero, independently of the start count.
-/

namespace DleenMath.LatticeSkewness

open Filter
open scoped Topology

noncomputable section

theorem log_cofactorLower (n : ℕ) : Real.log (cofactorLower n) =
    (n : ℝ) * Real.log 2 -
      (Real.log (n + 2) + (n + 1 : ℝ) * Real.log (n + 1)) / 2 := by
  rw [cofactorLower, Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

def cofactorLogError (n : ℕ) : ℝ :=
  Real.log (cofactorLower n) + (n : ℝ) / 2 * Real.log n - Real.log 2 * n

theorem cofactorLogError_eq (n : ℕ) : cofactorLogError n =
    -Real.log (n + 2) / 2 - Real.log (n + 1) / 2 -
      (n : ℝ) * (Real.log (n + 1) - Real.log n) / 2 := by
  rw [cofactorLogError, log_cofactorLower]
  ring

/-- An explicit logarithmic error bound for the lower estimate. -/
theorem cofactorLogError_bounds {n : ℕ} (hn : 1 ≤ n) :
    -Real.log (n + 2) - 1 / 2 ≤ cofactorLogError n ∧ cofactorLogError n ≤ 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog₁ : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  have hlog₂ : 0 ≤ Real.log (n + 2) := Real.log_nonneg (by linarith)
  have hdiff : 0 ≤ Real.log (n + 1) - Real.log n :=
    sub_nonneg.mpr (Real.log_le_log hn' (by linarith))
  have hlogle : Real.log (n + 1) ≤ Real.log (n + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hratio := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < n + 1) hn')
  rw [Real.log_div (by positivity) hn'.ne'] at hratio
  have hmul := mul_le_mul_of_nonneg_left hratio hn'.le
  have heq : (n : ℝ) * ((n + 1 : ℝ) / n - 1) = 1 := by field_simp; ring
  rw [heq] at hmul
  have hnonneg := mul_nonneg hn'.le hdiff
  rw [cofactorLogError_eq]
  constructor <;> nlinarith

/-- The logarithmic cofactor error is `o(n)`. -/
theorem cofactorLogError_div_tendsto :
    Tendsto (fun n : ℕ => cofactorLogError n / n) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hnat
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hdiff (c : ℝ) :
      Tendsto (fun n : ℕ => Real.log (n + c) - Real.log n) atTop (𝓝 0) :=
    (Real.tendsto_log_comp_add_sub_log c).comp hnat
  have hlog (c : ℝ) : Tendsto (fun n : ℕ => Real.log (n + c) / n) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => Real.log (n + c) / n) =
        (fun n : ℕ => Real.log n / n + (Real.log (n + c) - Real.log n) * (n : ℝ)⁻¹) := by
      funext n
      simp only [div_eq_mul_inv]
      ring
    rw [heq]
    simpa only [zero_mul, zero_add] using hbase.add ((hdiff c).mul hinv)
  have hlim := (((hlog 2).div_const 2).neg.sub ((hlog 1).div_const 2)).sub ((hdiff 1).div_const 2)
  simp only [zero_div, neg_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [cofactorLogError_eq]
  field_simp

/-- The lower half of the paper's uniform asymptotic, with a single error
function valid for every admissible start count. -/
theorem uniform_lower_asymptotic :
    ∃ error : ℕ → ℝ, Tendsto (fun n : ℕ => error n / n) atTop (𝓝 0) ∧
      ∀ ℓ N : ℕ, ℓ + 2 ≤ N →
        ENNReal.ofReal (Real.exp (-(ℓ : ℝ) / 2 * Real.log ℓ + Real.log 2 * ℓ + error ℓ)) ≤
          extremalDistance ℓ N := by
  refine ⟨cofactorLogError, cofactorLogError_div_tendsto, fun ℓ N hN => ?_⟩
  have heq : -(ℓ : ℝ) / 2 * Real.log ℓ + Real.log 2 * ℓ + cofactorLogError ℓ =
      Real.log (cofactorLower ℓ) := by unfold cofactorLogError; ring
  rw [heq, Real.exp_log (cofactorLower_pos ℓ)]
  exact extremalDistance_lower_bound hN

end

end DleenMath.LatticeSkewness
