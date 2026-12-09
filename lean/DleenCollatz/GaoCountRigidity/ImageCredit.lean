import DleenCollatz.GaoCountRigidity.Residual
import DleenCollatz.GaoCountRigidity.Charging

open scoped BigOperators

namespace Collatz.GaoCountRigidity

open Collatz.Terras

/-- Reciprocal mass of the actual one- or two-time image interval. -/
noncomputable def sourceImageMass (u : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (chargeLength u), (accelerated^[sourceScale u + j] u : ℝ)⁻¹

theorem sourceImageMass_nonneg (u : ℕ) : 0 ≤ sourceImageMass u := by
  unfold sourceImageMass
  positivity

theorem chargedTime_state (n i j : ℕ) :
    accelerated^[chargedTime n i j] n = accelerated^[sourceScale (accelerated^[i] n) + j] (accelerated^[i] n) := by
  unfold chargedTime sourceScale
  rw [show i + (dyadicSize (accelerated^[i] n)).toNat + j =
    ((dyadicSize (accelerated^[i] n)).toNat + j) + i by omega, Function.iterate_add_apply]

theorem chargeLength_nat {u : ℕ} (hu : 18 ≤ u) (ho : ¬Even u) :
    chargeLength u = if u < 12 * 2 ^ sourceScale u then 1 else 2 := by
  have hk := dyadicSize_high hu
  have hcast : (sourceScale u : ℤ) = dyadicSize u := Int.toNat_of_nonneg (by omega)
  have he : (u : ℝ) < 12 * (2 : ℝ) ^ dyadicSize u ↔ u < 12 * 2 ^ sourceScale u := by
    rw [← hcast, zpow_natCast]
    norm_cast
  simp only [chargeLength, ite_eq_left (show 18 ≤ u ∧ ¬Even u from ⟨hu, ho⟩), he]

theorem two_image_credit {v : ℕ} (hv : 5 ≤ v) :
    (if Even v then (3 : ℝ) else 13 / 8) / (v : ℝ) ≤
      (v : ℝ)⁻¹ + (accelerated v : ℝ)⁻¹ := by
  have hvpos : 0 < v := by omega
  have hvR : (0 : ℝ) < v := by exact_mod_cast hvpos
  have hyR : (0 : ℝ) < accelerated v := by exact_mod_cast shortcut_pos hvpos
  have hcoef : (if Even v then (3 : ℝ) else 13 / 8) ≤ 1 + (v : ℝ) / (accelerated v : ℝ) := by
    split_ifs with he
    · have hh : (2 : ℝ) * (accelerated v : ℝ) = v := by exact_mod_cast two_mul_accelerated_eq_of_even he
      have hr : (v : ℝ) / (accelerated v : ℝ) = 2 := (div_eq_iff hyR.ne').mpr (by linarith)
      rw [hr]
      norm_num
    · have hh : (2 : ℝ) * (accelerated v : ℝ) = 3 * v + 1 := by exact_mod_cast two_mul_accelerated_eq_of_not_even he
      have hv5 : (5 : ℝ) ≤ v := by exact_mod_cast hv
      have hr : (5 / 8 : ℝ) ≤ (v : ℝ) / (accelerated v : ℝ) :=
        (le_div_iff₀ hyR).mpr (by linarith)
      linarith
  calc
    _ = (if Even v then (3 : ℝ) else 13 / 8) * (v : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (1 + (v : ℝ) / (accelerated v : ℝ)) * (v : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by field_simp

/-- Quarter of the actual charged interval pays for the source, up to its
nonnegative residual. No formal word mass replaces actual image mass. -/
theorem source_mass_charge {u : ℕ} (hu : 18 ≤ u) (ho : ¬Even u) :
    (u : ℝ)⁻¹ ≤ sourceImageMass u / 4 + actualResidual u := by
  have hlen := chargeLength_nat hu ho
  have hpos : 0 < chargeLength u := by rw [hlen]; split_ifs <;> omega
  have hv : 18 ≤ accelerated^[sourceScale u] u := by
    have hh := charged_image_high (n := u) (i := 0) (j := 0) (by simpa using hpos)
    simpa [chargedTime, sourceScale] using hh
  have hcredit : residualCredit (sourceScale u) u / (accelerated^[sourceScale u] u : ℝ) ≤ sourceImageMass u := by
    unfold sourceImageMass residualCredit
    rw [hlen]
    split_ifs with hband he
    · simp [one_div]
    · have hh := two_image_credit (show 5 ≤ accelerated^[sourceScale u] u by omega)
      simpa [Finset.sum_range_succ, he, Function.iterate_succ_apply'] using hh
    · have hh := two_image_credit (show 5 ≤ accelerated^[sourceScale u] u by omega)
      simpa [Finset.sum_range_succ, he, Function.iterate_succ_apply'] using hh
  have hres := le_max_left ((u : ℝ)⁻¹ - residualCredit (sourceScale u) u /
    (4 * (accelerated^[sourceScale u] u : ℝ))) (0 : ℝ)
  change (u : ℝ)⁻¹ ≤ sourceImageMass u / 4 +
    max ((u : ℝ)⁻¹ - residualCredit (sourceScale u) u / (4 * (accelerated^[sourceScale u] u : ℝ))) 0
  have he : residualCredit (sourceScale u) u / (4 * (accelerated^[sourceScale u] u : ℝ)) =
      (residualCredit (sourceScale u) u / (accelerated^[sourceScale u] u : ℝ)) / 4 := by ring
  rw [he] at hres ⊢
  linarith

theorem actual_image_budget_source {n τ : ℕ} (hn : 0 < n) (hend : accelerated^[τ] n = 1) :
    (∑ i ∈ Finset.range τ, sourceImageMass (accelerated^[i] n)) ≤
      ∑ t ∈ Finset.range τ, if 18 ≤ accelerated^[t] n then (accelerated^[t] n : ℝ)⁻¹ else 0 := by
  have hh := actual_image_budget hn hend
  simpa only [chargedTime_state, sourceImageMass] using hh

end Collatz.GaoCountRigidity
