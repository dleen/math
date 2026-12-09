import Mathlib

/-!
# Paper 25: finite counting consequences and exponent comparisons

The analytic off-critical slice law is not assumed as a global constant or
axiom here. Bounds that consume it take the particular pointwise inequalities
as arguments. The exponent identities and the finite counting steps are
unconditional.
-/

namespace Collatz.PrescribedContinuations

open Finset

noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1-p) * Real.log (1-p)) / Real.log 2

/-- Remark `off:deletion-comparison`: the exact gain in the coefficient of
the excess horizon is `log₂(2p) - ξ`. -/
theorem deletion_coefficient_gap {p : ℝ} (hp : 0 < p) (hp' : p < 1) (ξ : ℝ) :
    (1-p) * (Real.log (p/(1-p)) / Real.log 2) - (binaryEntropy p - 1 + ξ) =
      Real.log (2*p) / Real.log 2 - ξ := by
  rw [Real.log_div (ne_of_gt hp) (ne_of_gt (sub_pos.mpr hp')),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hp)]
  unfold binaryEntropy
  field_simp
  ring

theorem continuation_improves_deletion_iff {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ξ : ℝ) :
    binaryEntropy p - 1 + ξ < (1-p) * (Real.log (p/(1-p))/Real.log 2) ↔
      ξ < Real.log (2*p)/Real.log 2 := by
  have h := deletion_coefficient_gap hp hp' ξ
  constructor <;> intro h' <;> linarith

/-- The continuation term in `off:whole-upper`, with `N = h+d`. -/
theorem beyond_horizon_exponent (H ξ h d : ℝ) :
    H*(h+d) - (1-ξ)*d = H*h + (H-1+ξ)*d := by ring

/-- The explicit loss conversion after `off:quant-upper`. The two hypotheses
are exactly the prefactor and horizon budgets specified in the paper. -/
theorem pointwise_loss_conversion {P C ε t q : ℝ} (hC : 0 < C)
    (ht : 0 ≤ t) (hP : P ≤ C * Real.exp (-t*Real.log 2 + C*t*q))
    (hfront : Real.log C ≤ ε*t*Real.log 2/2)
    (hhorizon : C*q ≤ ε*Real.log 2/2) :
    P ≤ (2 : ℝ)^(-(1-ε)*t) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  calc
    P ≤ C * Real.exp (-t*Real.log 2 + C*t*q) := hP
    _ = Real.exp (Real.log C + (-t*Real.log 2 + C*t*q)) := by
      rw [Real.exp_add (Real.log C), Real.exp_log hC]
    _ ≤ Real.exp (Real.log 2 * (-(1-ε)*t)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hhorizon ht]

/-- A pointwise atom upper bound passes to any accepted collection in one
application, including a decision rule padded to a common final depth. -/
theorem accepted_mass_le {α : Type*} (S : Finset α) (mass : α → ℝ) (U : ℝ)
    (h : ∀ w ∈ S, mass w ≤ U) :
    ∑ w ∈ S, mass w ≤ S.card * U := by
  simpa using Finset.sum_le_sum h

/-- Relative errors remain relative after summing even a very rare event
(`off:future-relative` and the projection argument in `path:typical-block`). -/
theorem relative_error_sum {α : Type*} (S : Finset α) (mass : α → ℝ) (u ε : ℝ)
    (h : ∀ w ∈ S, |mass w-u| ≤ ε*u) :
    |(∑ w ∈ S, mass w) - S.card*u| ≤ ε*(S.card*u) := by
  calc
    _ = |∑ w ∈ S, (mass w-u)| := by rw [sum_sub_distrib]; simp
    _ ≤ ∑ w ∈ S, |mass w-u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ S, ε*u := sum_le_sum h
    _ = _ := by simp; ring

/-- Exponent one is optimal for any law on the `2^t` parity words. -/
theorem exists_heavy_word (t : ℕ) (mass : (Fin t → Bool) → ℝ)
    (htotal : ∑ w, mass w = 1) : ∃ w, (2 : ℝ)^(-(t : ℤ)) ≤ mass w := by
  by_contra h
  push Not at h
  have hs := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin t → Bool)))
    (by simp) (fun w _ => h w)
  rw [htotal, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity : (2 : ℝ)^t ≠ 0)] at hs
  exact lt_irrefl _ hs

noncomputable def ternaryComplementExponent (θ : ℝ) : ℝ :=
  Real.log (3-3*θ+θ^2) / Real.log 3

theorem ternary_complement_polynomial {θ : ℝ} (hθ : 0 < θ) :
    θ / (1-(1-θ)^3) = 1 / (3-3*θ+θ^2) := by
  have hp : 0 < 3-3*θ+θ^2 := by nlinarith [sq_nonneg (θ-3/2)]
  have hd : 1-(1-θ)^3 = θ*(3-3*θ+θ^2) := by ring
  rw [hd]
  field_simp

theorem ternary_complement_exponent_pos {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    0 < ternaryComplementExponent θ := by
  unfold ternaryComplementExponent
  have h : 1 < 3-3*θ+θ^2 := by nlinarith [mul_pos (sub_pos.mpr hθ') (by linarith : 0 < 2-θ)]
  exact div_pos (Real.log_pos h) (Real.log_pos (by norm_num))

theorem ternary_complement_two_thirds :
    ternaryComplementExponent (2/3) = Real.log (13/9) / Real.log 3 := by
  norm_num [ternaryComplementExponent]

theorem ternary_refinement_prefactor {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    (1-ρ^3)/(1-ρ^2) ≤ 3/2 := by
  have hd : 0 < 1-ρ^2 := by nlinarith [mul_pos (sub_pos.mpr hρ') (by linarith : 0 < 1+ρ)]
  apply (div_le_iff₀ hd).mpr
  have h := mul_nonneg (sq_nonneg (1-ρ)) (by linarith : 0 ≤ 1+2*ρ)
  nlinarith

/-- Vandermonde at a fixed total: no separate threshold is imposed on the
prefix and the continuation. -/
theorem whole_weight_convolution (m t j : ℕ) :
    ∑ a ∈ antidiagonal j, (m.choose a.1 : ℝ) * t.choose a.2 =
      (m+t).choose j := by
  exact_mod_cast (Nat.add_choose_eq m t j).symm

end Collatz.PrescribedContinuations
