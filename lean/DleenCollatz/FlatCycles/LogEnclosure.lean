import Mathlib

/-! # Dyadic logarithm enclosures with a proved rounding and series error -/

namespace Collatz.FlatCycles.LogEnclosure
open scoped BigOperators

/-- Outward rounding is done term by term, using only natural-number division. -/
def term (bits d i : ℕ) : ℕ := 2^(bits+1)/((2*i+1)*d^(2*i+1))

def dyadicSum (bits d n : ℕ) : ℕ := ∑ i ∈ Finset.range n, term bits d i

theorem term_bounds (bits : ℕ) {d : ℕ} (hd : 0 < d) (i : ℕ) :
    (term bits d i : ℝ) ≤ (2 : ℝ)^bits*(2*(1/(d : ℝ))^(2*i+1)/(2*i+1)) ∧
      (2 : ℝ)^bits*(2*(1/(d : ℝ))^(2*i+1)/(2*i+1)) ≤ term bits d i+1 := by
  let k := 2*i+1
  have hden : 0 < k*d^k := by dsimp [k]; positivity
  have hlo := Nat.div_mul_le_self (2^(bits+1)) (k*d^k)
  have hhi : 2^(bits+1) < (2^(bits+1)/(k*d^k)+1)*(k*d^k) :=
    by simpa only [Nat.mul_comm] using Nat.lt_mul_div_succ (2^(bits+1)) hden
  have he : (2 : ℝ)^bits*(2*(1/(d : ℝ))^k/(k : ℝ)) =
      (2 : ℝ)^(bits+1)/((k : ℝ)*(d : ℝ)^k) := by
    rw [pow_succ, one_div_pow]
    ring
  change (term bits d i : ℝ) ≤ _ ∧ _ ≤ _
  have hk : 2*(i : ℝ)+1 = (k : ℝ) := by dsimp [k]; push_cast; ring
  rw [show 2*i+1 = k from rfl, hk, he]
  have hdenR : (0 : ℝ) < (k : ℝ)*(d : ℝ)^k := by positivity
  constructor
  · apply (le_div_iff₀ hdenR).mpr
    exact_mod_cast hlo
  · apply (div_le_iff₀ hdenR).mpr
    exact_mod_cast hhi.le

/-- A reusable analytic enclosure: the only numerical premise bounds the geometric tail. -/
theorem log_bounds (bits : ℕ) {d : ℕ} (hd : 1 < d) (n : ℕ)
    (htail : (2 : ℝ)^bits*(2*(1/(d : ℝ))^(2*n+1)/(1-(1/(d : ℝ))^2)) ≤ 1) :
    (dyadicSum bits d n : ℝ) ≤
      (2 : ℝ)^bits*Real.log ((1+1/(d : ℝ))/(1-1/(d : ℝ))) ∧
    (2 : ℝ)^bits*Real.log ((1+1/(d : ℝ))/(1-1/(d : ℝ))) ≤
      dyadicSum bits d n+n+1 := by
  have hdR : (1 : ℝ) < d := by exact_mod_cast hd
  have hx0 : (0 : ℝ) ≤ 1/(d : ℝ) := by positivity
  have hx1 : 1/(d : ℝ) < 1 := by exact (div_lt_one (by positivity)).mpr (by linarith)
  have hlo := Real.sum_range_le_log_div hx0 hx1 n
  have hhi := Real.log_div_le_sum_range_add hx0 hx1 n
  have hslo := Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => (term_bounds bits (by omega : 0 < d) i).1)
  have hshi := Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => (term_bounds bits (by omega : 0 < d) i).2)
  have hscale : (0 : ℝ) ≤ (2 : ℝ)^bits := by positivity
  have hlo' := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2*(2 : ℝ)^bits by positivity)
  have hhi' := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 2*(2 : ℝ)^bits by positivity)
  simp only [mul_div_assoc, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hslo hshi
  simp only [dyadicSum, Nat.cast_sum]
  simp only [mul_div_assoc] at htail hlo' hhi'
  constructor <;> nlinarith only [hslo, hshi, hlo', hhi', htail]

end Collatz.FlatCycles.LogEnclosure
