import Langlands.RecordPivotSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic consequence of the finite affine sieve

A `3/4` lower power for interval width and a `5/4` upper power for the state
ceiling give a uniform `1/8` power gap for the prime-power residue errors.
The logarithmic terms need only the fixed quadratic growth bound for the
log of the collision modulus.
-/

namespace Langlands.RecordPivotSieve

open Filter
open scoped Topology

private theorem cast_nat_log_two_le_log_div {V : ℕ} (hV : V ≠ 0) :
    (Nat.log 2 V : ℝ) ≤ Real.log V / Real.log 2 := by
  have hp : (2 : ℝ) ^ Nat.log 2 V ≤ (V : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hV
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 V) hp
  rw [Real.log_pow] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr h

private theorem exists_cutoff {Y : ℝ} (hY : 1 ≤ Y) :
    ∃ K : ℕ, 0 < K ∧ Y ^ 2 ≤ (K : ℝ) ∧
      Real.log K * (1 + Real.log K) ≤ 90 * Y ^ (1 / 2 : ℝ) := by
  let K : ℕ := ⌈Y ^ 2⌉₊
  let R := Y ^ (1 / 4 : ℝ)
  have hYpos : 0 < Y := by linarith
  have hYsq : 1 ≤ Y ^ 2 := by nlinarith only [hY, sq_nonneg (Y - 1)]
  have hKlo : Y ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hKpos : (0 : ℝ) < K := by linarith only [hYsq, hKlo]
  have hKhi : (K : ℝ) ≤ 2 * Y ^ 2 := by
    have hceil : (K : ℝ) < Y ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg Y)
    linarith only [hYsq, hceil]
  have hR : 1 ≤ R := Real.one_le_rpow hY (by norm_num)
  have hlogY : Real.log Y ≤ 4 * R := by
    have h : Real.log Y ≤ R / (1 / 4 : ℝ) := Real.log_le_rpow_div hYpos.le (by norm_num)
    linarith only [h]
  have hlogK : Real.log (K : ℝ) ≤ 9 * R := calc
    _ ≤ Real.log (2 * Y ^ 2) := Real.log_le_log hKpos hKhi
    _ = Real.log 2 + 2 * Real.log Y := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    _ ≤ _ := by
      have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [htwo, hlogY, hR]
  have hRsq : R ^ 2 = Y ^ (1 / 2 : ℝ) := by
    dsimp [R]
    rw [← Real.rpow_two, ← Real.rpow_mul hYpos.le, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
  refine ⟨K, Nat.cast_pos.mp hKpos, hKlo, ?_⟩
  calc
    _ ≤ (9 * R) * (10 * R) := mul_le_mul hlogK (by linarith only [hlogK, hR])
      (by positivity) (by positivity)
    _ = 90 * Y ^ (1 / 2 : ℝ) := by rw [← hRsq]; ring

private noncomputable def mainCoeff (C : ℝ) : ℝ := 90 + C + squareMassConstant

private noncomputable def errorCoeff (C : ℝ) : ℝ :=
  2 * C * (Real.log C + 5 / 4) ^ 2 / Real.log 2

private theorem normalised_budget_le {M V U : ℕ} {C X : ℝ} (hC : 1 ≤ C)
    (hX : 4 ≤ X) (hY : 1 ≤ Real.log X) (hU : X ^ (3 / 4 : ℝ) ≤ C * (U : ℝ))
    (hVpos : 0 < V) (hV : (V : ℝ) ≤ C * X ^ (5 / 4 : ℝ))
    (hM : Real.log (M : ℝ) ≤ C * (Real.log X) ^ 2) :
    finiteBudget M V U / ((U : ℝ) * Real.log (X / 2)) ≤
      2 * mainCoeff C * ((Real.log X) ^ (1 / 2 : ℝ) / Real.log X) +
      2 * C * (C * (Real.log X / X ^ (3 / 4 : ℝ))) +
      2 * errorCoeff C * (C * (Real.log X / X ^ (1 / 8 : ℝ))) := by
  let Y := Real.log X
  let D := Real.log C + 5 / 4
  have hXp : 0 < X := by linarith
  have hCp : 0 < C := by linarith
  have hYp : 0 < Y := by change 1 ≤ Y at hY; linarith
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hUp : (0 : ℝ) < U := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hCp.le hn))
      ((Real.rpow_pos_of_pos hXp (3 / 4 : ℝ)).trans_le hU)
  have hInvU : (U : ℝ)⁻¹ ≤ C / X ^ (3 / 4 : ℝ) := calc
    _ = C / (C * (U : ℝ)) := by field_simp [hCp.ne', hUp.ne']
    _ ≤ _ := div_le_div_of_nonneg_left hCp.le (Real.rpow_pos_of_pos hXp _) hU
  have hW : Y / 2 ≤ Real.log (X / 2) := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hX
    rw [h4] at h
    rw [Real.log_div hXp.ne' (by norm_num)]
    change 2 * Real.log 2 ≤ Y at h
    change Y / 2 ≤ Y - Real.log 2
    linarith only [h]
  have hD : 0 ≤ D := add_nonneg (Real.log_nonneg hC) (by norm_num)
  have hVlog : Real.log (V : ℝ) ≤ D * Y := calc
    _ ≤ Real.log (C * X ^ (5 / 4 : ℝ)) := Real.log_le_log (Nat.cast_pos.mpr hVpos) hV
    _ = Real.log C + (5 / 4 : ℝ) * Y := by
      rw [Real.log_mul hCp.ne' (Real.rpow_pos_of_pos hXp _).ne', Real.log_rpow hXp]
    _ ≤ D * Y := by
      change 1 ≤ Y at hY
      dsimp [D]
      nlinarith only [mul_nonneg (Real.log_nonneg hC) (sub_nonneg.mpr hY)]
  have hroot : (V.sqrt : ℝ) ≤ C * X ^ (5 / 8 : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      (V.sqrt : ℝ) ^ 2 ≤ (V : ℝ) := by exact_mod_cast Nat.sqrt_le' V
      _ ≤ C * X ^ (5 / 4 : ℝ) := hV
      _ ≤ (C * X ^ (5 / 8 : ℝ)) ^ 2 := by
        have hs : (X ^ (5 / 8 : ℝ)) ^ 2 = X ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hXp.le, show (5 / 8 : ℝ) * 2 = 5 / 4 by norm_num]
        rw [mul_pow, hs]
        have hCC : C ≤ C ^ 2 := by
          simpa only [pow_two] using le_mul_of_one_le_left hCp.le hC
        exact mul_le_mul_of_nonneg_right hCC (by positivity)
  obtain ⟨K, hKp, hKlo, hK⟩ := exists_cutoff hY
  have hMdiv : Real.log (M : ℝ) / (K : ℝ) ≤ C := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hKp)).mpr
    exact hM.trans (mul_le_mul_of_nonneg_left hKlo hCp.le)
  have hMain : Real.log (K : ℝ) * (1 + Real.log K) + Real.log M / (K : ℝ) +
      squareMassConstant ≤ mainCoeff C * Y ^ (1 / 2 : ℝ) := calc
    _ ≤ 90 * Y ^ (1 / 2 : ℝ) + C + squareMassConstant := add_le_add (add_le_add hK hMdiv) le_rfl
    _ ≤ _ := by
      have hS : 1 ≤ Y ^ (1 / 2 : ℝ) := Real.one_le_rpow hY (by norm_num)
      have hCS : 0 ≤ C + squareMassConstant := add_nonneg hCp.le squareMassConstant_nonneg
      unfold mainCoeff
      nlinarith only [mul_nonneg hCS (sub_nonneg.mpr hS)]
  have hErr : (V.sqrt : ℝ) * (2 * (Nat.log 2 V : ℝ) * Real.log V) ≤
      errorCoeff C * X ^ (5 / 8 : ℝ) * Y ^ 2 := calc
    _ ≤ (C * X ^ (5 / 8 : ℝ)) * (2 * (Real.log V / Real.log 2) * Real.log V) := by
      apply mul_le_mul hroot _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg V)
      exact mul_le_mul_of_nonneg_left (cast_nat_log_two_le_log_div hVpos.ne') (by norm_num)
    _ ≤ (C * X ^ (5 / 8 : ℝ)) * (2 * ((D * Y) / Real.log 2) * (D * Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hVlog hlog2.le)
        (by norm_num)) hVlog (Real.log_natCast_nonneg V)
        (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hD hYp.le) hlog2.le))
    _ = _ := by
      dsimp [D, errorCoeff]
      simp only [div_eq_mul_inv]
      ring
  have hC₁ : Y / (U : ℝ) ≤ C * (Y / X ^ (3 / 4 : ℝ)) := calc
    _ = Y * (U : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ Y * (C / X ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hInvU hYp.le
    _ = _ := by simp only [div_eq_mul_inv]; ring
  have hC₂ : (X ^ (5 / 8 : ℝ) * Y) / (U : ℝ) ≤ C * (Y / X ^ (1 / 8 : ℝ)) := calc
    _ = (X ^ (5 / 8 : ℝ) * Y) * (U : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (X ^ (5 / 8 : ℝ) * Y) * (C / X ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hInvU (by positivity)
    _ = _ := by
      have he : X ^ (3 / 4 : ℝ) = X ^ (5 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hXp, show (5 / 8 : ℝ) + 1 / 8 = 3 / 4 by norm_num]
      rw [he]
      field_simp [(Real.rpow_pos_of_pos hXp (5 / 8 : ℝ)).ne',
        (Real.rpow_pos_of_pos hXp (1 / 8 : ℝ)).ne']
  have hEb : 0 ≤ errorCoeff C := by unfold errorCoeff; positivity
  calc
    _ ≤ finiteBudget M V U / ((U : ℝ) * (Y / 2)) :=
      div_le_div_of_nonneg_left (finiteBudget_nonneg M V U) (by positivity)
        (mul_le_mul_of_nonneg_left hW hUp.le)
    _ ≤ ((U : ℝ) * (mainCoeff C * Y ^ (1 / 2 : ℝ)) + C * Y ^ 2 +
        errorCoeff C * X ^ (5 / 8 : ℝ) * Y ^ 2) / ((U : ℝ) * (Y / 2)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (finiteBudget_le M V U hKp).trans
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hMain hUp.le) hM) hErr)
    _ = 2 * mainCoeff C * (Y ^ (1 / 2 : ℝ) / Y) + 2 * C * (Y / (U : ℝ)) +
        2 * errorCoeff C * ((X ^ (5 / 8 : ℝ) * Y) / (U : ℝ)) := by
      field_simp [hUp.ne', hYp.ne']
    _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hC₁ (by positivity)))
      (mul_le_mul_of_nonneg_left hC₂ (mul_nonneg (by norm_num) hEb))

/-- If the interval width grows at least as `X^(3/4)`, the state bound grows
at most as `X^(5/4)`, and the excluded modulus has log-size `O(log² X)`, the
bound on the fraction of bad states at each fixed prefix index tends to zero. -/
theorem tendsto_finiteBudget_ratio (M V U : ℝ → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hU : ∀ᶠ X in atTop, X ^ (3 / 4 : ℝ) ≤ C * (U X : ℝ))
    (hV : ∀ᶠ X in atTop, 0 < V X ∧ (V X : ℝ) ≤ C * X ^ (5 / 4 : ℝ))
    (hM : ∀ᶠ X in atTop, Real.log (M X : ℝ) ≤ C * (Real.log X) ^ 2) :
    Tendsto (fun X => finiteBudget (M X) (V X) (U X) /
      ((U X : ℝ) * Real.log (X / 2))) atTop (𝓝 0) := by
  have hm : Tendsto (fun X : ℝ => (Real.log X) ^ (1 / 2 : ℝ) / Real.log X) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp
      Real.tendsto_log_atTop).congr' ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with X hX
    change (Real.log X) ^ (-(1 / 2) : ℝ) = (Real.log X) ^ (1 / 2 : ℝ) / Real.log X
    calc
      _ = (Real.log X) ^ ((1 / 2 : ℝ) - 1) := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
      _ = _ := by rw [Real.rpow_sub hX, Real.rpow_one]
  have h₁ := (isLittleO_log_rpow_atTop (by norm_num : 0 < (3 / 4 : ℝ))).tendsto_div_nhds_zero
  have h₂ := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ))).tendsto_div_nhds_zero
  refine squeeze_zero' (g := fun X : ℝ =>
    2 * mainCoeff C * ((Real.log X) ^ (1 / 2 : ℝ) / Real.log X) +
    2 * C * (C * (Real.log X / X ^ (3 / 4 : ℝ))) +
    2 * errorCoeff C * (C * (Real.log X / X ^ (1 / 8 : ℝ)))) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with X hX
    refine div_nonneg (finiteBudget_nonneg _ _ _) (mul_nonneg (by positivity) (Real.log_nonneg ?_))
    linarith
  · filter_upwards [eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hU, hV, hM] with X hX hY hUX hVX hMX
    exact normalised_budget_le hC hX hY hUX hVX.1 hVX.2 hMX
  · simpa only [mul_zero, add_zero] using
      (((hm.const_mul (2 * mainCoeff C)).add ((h₁.const_mul C).const_mul (2 * C))).add
        ((h₂.const_mul C).const_mul (2 * errorCoeff C)))

end Langlands.RecordPivotSieve
