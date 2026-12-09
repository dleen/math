import Collatz.ShortcutPairMoments
import Collatz.ShortcutPairHolding

/-!
# A bounded source correction and return-moment superharmonic function

The geometric Poisson potential pays level changes, and the actual valuation
holding potential pays steps that preserve level. Adding this correction to
the verified weighted half-moment gives a pointwise superharmonic function
on every positive-level state of the actual two-label kernel.
-/

namespace Collatz.ShortcutPair.ReturnMoment

/-- The explicit source correction, stopped at level zero. -/
noncomputable def sourceCorrection (p : State) : ℝ :=
  if p.level = 0 then 0
  else Geometric.potential p.level +
    (Holding.holdingPotential p - Holding.levelWeight p.level) * Geometric.rho ^ (p.level - 1)

/-- The return-moment comparison function for the actual shortcut-pair kernel. -/
noncomputable def returnMoment (p : State) : ℝ :=
  Moments.weightedMoment p + sourceCorrection p

theorem levelWeight_le_linear {s : ℕ} (hs : 0 < s) :
    Holding.levelWeight s ≤ (s : ℝ) + 4 := by
  have h := Valuation.levelExponent_le_linear hs
  have hr : (Valuation.levelExponent s : ℝ) ≤ (s : ℝ) + 2 := by exact_mod_cast h
  unfold Holding.levelWeight
  linarith

theorem sourceCorrection_of_zero_level {p : State} (hp : p.level = 0) :
    sourceCorrection p = 0 := by simp [sourceCorrection, hp]

@[simp]
theorem sourceCorrection_zero_level (D : ℤ) : sourceCorrection ⟨0, D⟩ = 0 := by
  simp [sourceCorrection]

theorem sourceCorrection_of_positive {p : State} (hp : 0 < p.level) :
    sourceCorrection p = Geometric.potential p.level +
      (Holding.holdingPotential p - Holding.levelWeight p.level) * Geometric.rho ^ (p.level - 1) := by
  simp [sourceCorrection, ne_of_gt hp]

theorem sourceCorrection_nonneg (p : State) : 0 ≤ sourceCorrection p := by
  by_cases hp : p.level = 0
  · rw [sourceCorrection_of_zero_level hp]
  · have hs : 0 < p.level := Nat.pos_of_ne_zero hp
    rw [sourceCorrection_of_positive hs]
    have hg := Geometric.holding_correction_nonneg hs
    have hr := pow_nonneg Geometric.rho_nonneg (p.level - 1)
    have hweight := mul_le_mul_of_nonneg_right (levelWeight_le_linear hs) hr
    have hhold := mul_nonneg (Holding.holdingPotential_nonneg p) hr
    nlinarith

/-- The holding correction never increases the geometric potential. -/
theorem sourceCorrection_le_potential (p : State) :
    sourceCorrection p ≤ Geometric.potential p.level := by
  by_cases hp : p.level = 0
  · rw [sourceCorrection_of_zero_level hp, hp, Geometric.potential_zero]
  · rw [sourceCorrection_of_positive (Nat.pos_of_ne_zero hp)]
    have h := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Holding.holdingPotential_le p))
      (pow_nonneg Geometric.rho_nonneg (p.level - 1))
    linarith

theorem sourceCorrection_le_bound (p : State) : sourceCorrection p ≤ 34400 :=
  le_trans (sourceCorrection_le_potential p) (Geometric.potential_le_bound p.level)

/-- Every positive-level physical step is paid by the source correction. -/
theorem sourceCorrection_drift {p : State} (hp : 0 < p.level) :
    Geometric.rho ^ (p.level - 1) +
      (sourceCorrection (advance p false) + sourceCorrection (advance p true)) / 2 ≤
        sourceCorrection p := by
  have hr := pow_nonneg Geometric.rho_nonneg (p.level - 1)
  by_cases hD : p.offset % 2 = 0
  · have hf := Holding.advance_level_even hD false
    have ht := Holding.advance_level_even hD true
    rw [sourceCorrection_of_positive (by omega : 0 < (advance p false).level),
      sourceCorrection_of_positive (by omega : 0 < (advance p true).level),
      sourceCorrection_of_positive hp, hf, ht]
    have hhold := mul_le_mul_of_nonneg_right (Holding.holdingPotential_even hp hD) hr
    nlinarith
  · have hf := Holding.advance_level_odd_false hD
    have ht := Holding.advance_level_odd_true hp hD
    have hnextF := sourceCorrection_le_potential (advance p false)
    have hnextT := sourceCorrection_le_potential (advance p true)
    rw [hf] at hnextF
    rw [ht] at hnextT
    have hg := Geometric.potential_laplacian hp
    have hweight := mul_le_mul_of_nonneg_right (levelWeight_le_linear hp) hr
    rw [sourceCorrection_of_positive hp, Holding.holdingPotential_of_odd hp hD]
    nlinarith

theorem returnMoment_nonneg (p : State) : 0 ≤ returnMoment p :=
  add_nonneg (Moments.weightedMoment_nonneg p) (sourceCorrection_nonneg p)

@[simp]
theorem returnMoment_zero_level (D : ℤ) : returnMoment ⟨0, D⟩ = Real.sqrt |(D : ℝ)| := by
  simp [returnMoment]

theorem returnMoment_le_normalized (p : State) :
    returnMoment p ≤ Moments.normalizedMoment p + 34400 := by
  have hw := Moments.weightedMoment_le_normalizedMoment p
  have hs := sourceCorrection_le_bound p
  unfold returnMoment
  linarith

/-- The explicit return potential is superharmonic at each positive-level state. -/
theorem returnMoment_superharmonic {p : State} (hp : 0 < p.level) :
    (returnMoment (advance p false) + returnMoment (advance p true)) / 2 ≤ returnMoment p := by
  have hw := Moments.weightedMoment_mean_positive p hp
  have hs := sourceCorrection_drift hp
  unfold returnMoment
  linarith

/-- The actual odd-boundary return estimate retains an explicit affine bound. -/
theorem returnMoment_mean_odd_boundary (D : ℤ) (hD : D % 2 ≠ 0) :
    (returnMoment (advance ⟨0, D⟩ false) + returnMoment (advance ⟨0, D⟩ true)) / 2 ≤
      (2 / 3 : ℝ) * Real.sqrt |(D : ℝ)| + 34401 := by
  have hw := Moments.weightedMoment_mean_odd_boundary D hD
  have hf := sourceCorrection_le_bound (advance ⟨0, D⟩ false)
  have ht := sourceCorrection_le_bound (advance ⟨0, D⟩ true)
  unfold returnMoment
  linarith

@[simp]
theorem returnMoment_absorbed : returnMoment absorbed = 0 := by
  simp [absorbed]

#print axioms levelWeight_le_linear
#print axioms sourceCorrection_of_zero_level
#print axioms sourceCorrection_zero_level
#print axioms sourceCorrection_of_positive
#print axioms sourceCorrection_nonneg
#print axioms sourceCorrection_le_potential
#print axioms sourceCorrection_le_bound
#print axioms sourceCorrection_drift
#print axioms returnMoment_nonneg
#print axioms returnMoment_zero_level
#print axioms returnMoment_le_normalized
#print axioms returnMoment_superharmonic
#print axioms returnMoment_mean_odd_boundary
#print axioms returnMoment_absorbed

end Collatz.ShortcutPair.ReturnMoment
