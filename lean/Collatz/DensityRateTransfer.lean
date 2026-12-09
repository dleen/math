import Collatz.RelativePassageTransfer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# A rate from two-sided summable transport

The source comparison and convergence are explicit hypotheses. The theorem
retains the limiting mass in the error; it does not assert an analytic Collatz
passage estimate or a Gaussian approximation rate.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace Collatz.DensityRateTransfer

open Collatz.RelativePassageTransfer

/-- Run discrete Grönwall from the terminal value back to the initial value. -/
theorem reverse_recurrence_bound {u a b : ℕ → ℝ}
    (hu : ∀ j, 0 ≤ u j) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hback : ∀ j, u j ≤ (1 + a j) * u (j + 1) + b j) (N : ℕ) :
    u 0 ≤ (u N + ∑ j ∈ Finset.range N, b j) *
      Real.exp (∑ j ∈ Finset.range N, a j) := by
  have hs (j : ℕ) : u (N - (j + 1)) ≤
      (1 + a (N - 1 - j)) * u (N - j) + b (N - 1 - j) := by
    by_cases hj : j < N
    · have he : N - 1 - j + 1 = N - j := by omega
      simpa only [he, show N - (j + 1) = N - 1 - j by omega] using
        hback (N - 1 - j)
    · have h1 : N - (j + 1) = 0 := by omega
      have h2 : N - j = 0 := by omega
      rw [h1, h2]
      nlinarith [mul_nonneg (ha (N - 1 - j)) (hu 0), hb (N - 1 - j)]
  have h := recurrence_bound (u := fun j => u (N - j))
    (a := fun j => a (N - 1 - j)) (b := fun j => b (N - 1 - j))
    (by simpa using hu N) (fun j => ha _) (fun j => hb _) hs N
  simpa only [Nat.sub_self, Nat.sub_zero, Finset.sum_range_reflect] using h

/-- Two-sided summable transport controls error relative to the limiting mass.
There is no positivity requirement on that limit and no division by its mass. -/
theorem relative_limit_error {u a b : ℕ → ℝ} {d : ℝ}
    (hu : ∀ j, 0 ≤ u j) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hsa : Summable a) (hsb : Summable b) (hlim : Tendsto u atTop (𝓝 d))
    (hforward : ∀ j, u (j + 1) ≤ (1 + a j) * u j + b j)
    (hback : ∀ j, u j ≤ (1 + a j) * u (j + 1) + b j) :
    |u 0 - d| ≤ (Real.exp (∑' j, a j) - 1) * d +
      (∑' j, b j) * Real.exp (∑' j, a j) := by
  have hf : d ≤ (u 0 + ∑' j, b j) * Real.exp (∑' j, a j) :=
    le_of_tendsto' hlim (recurrence_summable (hu 0) ha hb hsa hsb hforward)
  have hbN (N : ℕ) : u 0 ≤
      (u N + ∑' j, b j) * Real.exp (∑' j, a j) := by
    have haN := hsa.sum_le_tsum (Finset.range N) (fun j _ => ha j)
    have hbN := hsb.sum_le_tsum (Finset.range N) (fun j _ => hb j)
    have htotal : 0 ≤ u N + ∑' j, b j := add_nonneg (hu N) (tsum_nonneg hb)
    calc
      u 0 ≤ (u N + ∑ j ∈ Finset.range N, b j) *
          Real.exp (∑ j ∈ Finset.range N, a j) :=
        reverse_recurrence_bound hu ha hb hback N
      _ ≤ (u N + ∑' j, b j) * Real.exp (∑' j, a j) := by gcongr
  have hr : u 0 ≤ (d + ∑' j, b j) * Real.exp (∑' j, a j) :=
    ge_of_tendsto' ((hlim.add_const _).mul_const _) hbN
  have he : 1 ≤ Real.exp (∑' j, a j) :=
    Real.one_le_exp_iff.mpr (tsum_nonneg ha)
  apply abs_le.mpr
  constructor
  · by_cases hud : u 0 ≤ d
    · nlinarith [mul_nonneg (by linarith : 0 ≤ Real.exp (∑' j, a j) - 1)
        (sub_nonneg.mpr hud)]
    · have hd : 0 ≤ d := ge_of_tendsto' hlim hu
      have hB : 0 ≤ ∑' j, b j := tsum_nonneg hb
      have hE := Real.exp_pos (∑' j, a j)
      nlinarith [mul_nonneg (by linarith : 0 ≤ Real.exp (∑' j, a j) - 1) hd,
        mul_nonneg hB hE.le]
  · nlinarith [hr]

/-- Apply the two-sided theorem to comparisons with a common landing mass. -/
theorem common_mass_limit_error {u H ε b : ℕ → ℝ} {d : ℝ}
    (hu : ∀ j, 0 ≤ u j) (hb : ∀ j, 0 ≤ b j)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1 / 2)
    (hsε : Summable ε) (hsb : Summable b) (hlim : Tendsto u atTop (𝓝 d))
    (hp : ∀ j, |u j - H j| ≤ ε j * H j + b j)
    (hq : ∀ j, |u (j + 1) - H j| ≤ ε j * H j + b j) :
    |u 0 - d| ≤ (Real.exp (4 * ∑' j, ε j) - 1) * d +
      (4 * ∑' j, b j) * Real.exp (4 * ∑' j, ε j) := by
  have h := relative_limit_error hu
    (fun j => mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hε0 j))
    (fun j => mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hb j))
    (hsε.mul_left 4) (hsb.mul_left 4) hlim
    (fun j => common_mass_step (hu j) (hb j) (hε0 j) (hε1 j) (hp j) (hq j))
    (fun j => common_mass_step (hu (j+1)) (hb j) (hε0 j) (hε1 j) (hq j) (hp j))
  simpa only [tsum_mul_left] using h

/-- Absolute summable increments are the zero-multiplicative-error case. -/
theorem summable_increment_error {u b : ℕ → ℝ} {d : ℝ}
    (hu : ∀ j, 0 ≤ u j) (hb : ∀ j, 0 ≤ b j)
    (hsb : Summable b) (hlim : Tendsto u atTop (𝓝 d))
    (hstep : ∀ j, |u (j + 1) - u j| ≤ b j) :
    |u 0 - d| ≤ ∑' j, b j := by
  have h := relative_limit_error (a := fun _ => 0) hu (fun _ => le_rfl) hb
    (by simp) hsb hlim
    (fun j => by have := (abs_le.mp (hstep j)).2; linarith)
    (fun j => by have := (abs_le.mp (hstep j)).1; linarith)
  simpa using h

/-- Geometric-scale increments give an explicit geometric-series constant. -/
theorem geometric_increment_error {u : ℕ → ℝ} {d C r : ℝ}
    (hu : ∀ j, 0 ≤ u j) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hlim : Tendsto u atTop (𝓝 d))
    (hstep : ∀ j, |u (j + 1) - u j| ≤ C * r^j) :
    |u 0 - d| ≤ C / (1-r) := by
  have h := summable_increment_error hu
    (fun j => mul_nonneg hC (pow_nonneg hr0 j))
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C) hlim hstep
  simpa only [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv] using h

end Collatz.DensityRateTransfer
