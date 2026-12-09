import DleenMath.NegativeHaarDrift.Linear

/-! # The finite branch averages called Haar drift in Paper 22

This module computes the integral of the branch degree increment against
uniform residue weights. It does not assert measure preservation or an
itinerary conjugacy; those are separate claims in the manuscript.
-/
namespace DleenMath.NegativeHaarDrift
open scoped BigOperators
open Polynomial

/-- Equation `drift`, with a finite residue alphabet. -/
noncomputable def haarDrift {R : Type*} [Fintype R] (b : ℕ) (degree : R → ℕ) : ℝ :=
  (∑ r, ((degree r : ℝ) - b)) / Fintype.card R

/-- The average when a single residue has a quadratic multiplier. -/
theorem single_quadratic_drift {R : Type*} [Fintype R] [DecidableEq R] (a : R) :
    haarDrift 1 (fun r => if r = a then 2 else 0) = 2 / Fintype.card R - 1 := by
  have hc : (Fintype.card R : ℝ) ≠ 0 := by
    have : Nonempty R := ⟨a⟩
    exact_mod_cast Fintype.card_ne_zero
  unfold haarDrift
  simp only [Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_one, mul_one]
  field_simp

/-- Two whole residue classes carry the same degree-`bp` multiplier. -/
theorem two_branch_drift {R : Type*} [Fintype R] [DecidableEq R] (r₀ r₁ : R)
    (h : r₀ ≠ r₁) (b p : ℕ) :
    haarDrift b (fun r => if r = r₀ ∨ r = r₁ then b * p else 0) =
      (b : ℝ) * (2 * p / Fintype.card R - 1) := by
  have hc : (Fintype.card R : ℝ) ≠ 0 := by
    have : Nonempty R := ⟨r₀⟩
    exact_mod_cast Fintype.card_ne_zero
  have hs : (∑ r : R, ((if r = r₀ ∨ r = r₁ then b * p else 0 : ℕ) : ℝ)) =
      2 * (b : ℝ) * p := by
    have he (r : R) : ((if r = r₀ ∨ r = r₁ then b * p else 0 : ℕ) : ℝ) =
        (if r = r₀ then (b : ℝ) * p else 0) +
        (if r = r₁ then (b : ℝ) * p else 0) := by
      by_cases h₀ : r = r₀ <;> by_cases h₁ : r = r₁ <;> simp_all
    simp_rw [he]
    simp [Finset.sum_add_distrib]
    ring
  unfold haarDrift
  rw [Finset.sum_sub_distrib, hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The exact-rate family's numerical drift is negative precisely in the
parameter range stated in Theorem `exact`. -/
theorem exact_drift_neg_iff (b p Q : ℕ) (hb : 0 < b) (hQ : 0 < Q) :
    (b : ℝ) * (2 * p / Q - 1) < 0 ↔ 2 * p < Q := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hm : (b : ℝ) * (2 * p / Q - 1) < 0 ↔ (2 * p / Q - 1 : ℝ) < 0 := by
    constructor
    · intro h
      by_contra hn
      have : 0 ≤ (2 * p / Q - 1 : ℝ) := le_of_not_gt hn
      nlinarith
    · intro h
      nlinarith
  rw [hm, sub_neg, div_lt_one hQ']
  norm_cast

/-- A divisor exponent with strictly negative drift exists over every
finite field; this is the final existence assertion of Theorem `exact`. -/
theorem exists_negative_drift_exponent (q p : ℕ) (hq : 1 < q) :
    ∃ b : ℕ, 0 < b ∧ 2 * p < q ^ b := by
  refine ⟨2 * p + 1, by omega, ?_⟩
  exact lt_trans (by omega : 2 * p < 2 * p + 1) (Nat.lt_pow_self hq)

/-- The cubic binary divisor-`x²` example, §8. -/
theorem binary_cubic_drift :
    haarDrift 2 (fun r : Fin 4 => if r.val % 2 = 1 then 3 else 0) = -(1 / 2 : ℝ) := by
  norm_num [haarDrift, Fin.sum_univ_succ]


/-- Theorem `prime`: the finite-field branch average. -/
theorem prime_field_drift (p : ℕ) [Fact p.Prime] :
    haarDrift 1 (fun r : ZMod p => if r = 1 then 2 else 0) = 2 / (p : ℝ) - 1 := by
  simpa using single_quadratic_drift (1 : ZMod p)

theorem prime_field_drift_negative (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    haarDrift 1 (fun r : ZMod p => if r = 1 then 2 else 0) < 0 := by
  rw [prime_field_drift, sub_neg, div_lt_one (by exact_mod_cast (by omega : 0 < p))]
  exact_mod_cast hp

theorem prime_field_binary_drift_zero :
    haarDrift 1 (fun r : ZMod 2 => if r = 1 then 2 else 0) = 0 := by
  rw [prime_field_drift]
  norm_num

end DleenMath.NegativeHaarDrift
