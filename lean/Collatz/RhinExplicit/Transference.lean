/-
The proofs below restate, without the final `H^13 ≤ H^(133/10)` weakening,
`GroupedGeometricSimultaneousLogApproximationCertificate.denominator_le_at_scale`,
`.toScaleAligned` and `largeHeightBound_of_simultaneousLogApproximation` from
`Collatz/PositiveDensityArchive/Erdos1135/NumberTheory/Rhin/LargeHeight.lean`
(ported from ProofAtlas positive-original snapshot 84c8dc7727b8, Apache-2.0;
see Collatz/PositiveDensityArchive/LICENSE).  The archive file is not edited;
its private helpers `transformed_*` are restated here.
-/
import Collatz.PositiveDensityArchive.Erdos1135.NumberTheory.Rhin.LargeHeight

/-!
# Integer-exponent transference with an explicit constant

The ported `largeHeightBound_of_groupedGeometricSimultaneousLogApproximation`
hides its constant (`1 / (2 * scaleFactor)`) and threshold (`2`) behind
`LargeHeightBound`'s existentials and weakens `H^exponent` to `H^(133/10)`.
This module keeps both explicit:

* `grouped_denominator_le_at_scale_pow`: the denominator at the least
  geometric scale is at most `scaleFactor * H^exponent`;
* `grouped_one_le_explicit`: for every certificate and every
  `u₀, u₁, u₂` with height `H ≥ 2`,
  `1 ≤ 2 * scaleFactor * H^exponent * |u₀ + u₁ log 2 + u₂ log 3|`.

No numeral enters here; the consumers instantiate a certificate.
-/

namespace Collatz
namespace RhinExplicit

open Erdos1135.NumberTheory.Rhin

noncomputable section

/-- The archive's `denominator_le_at_scale`, stopped before the rpow
weakening: the integer exponent survives. -/
theorem grouped_denominator_le_at_scale_pow
    (h : GroupedGeometricSimultaneousLogApproximationCertificate)
    (H : ℕ) (hH : 2 ≤ H) {k : ℕ}
    (hPrevious :
      k = 0 ∨
        1 / (2 * (H : ℝ)) <
          h.errorFactor * h.decay ^ (h.start + (k - 1)))
    (j : Fin 3) :
    |((h.rows (h.start + k) j).denominator : ℝ)| ≤
      h.scaleFactor * (H : ℝ) ^ h.exponent := by
  have hGrowthPos : 0 < h.growth :=
    lt_of_lt_of_le zero_lt_one h.one_le_growth
  have hHOne : (1 : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast (show 1 ≤ H by omega)
  have hHPos : 0 < (H : ℝ) := zero_lt_one.trans_le hHOne
  have hPowOne : (1 : ℝ) ≤ (H : ℝ) ^ h.exponent := one_le_pow₀ hHOne
  by_cases hkZero : k = 0
  · subst k
    calc
      |((h.rows (h.start + 0) j).denominator : ℝ)| ≤
          h.denominatorFactor * h.growth ^ h.start := by
        simpa only [Nat.add_zero] using h.denominator_le h.start (by rfl) j
      _ ≤ h.scaleFactor := le_max_left _ _
      _ = h.scaleFactor * 1 := (mul_one _).symm
      _ ≤ h.scaleFactor * (H : ℝ) ^ h.exponent :=
        mul_le_mul_of_nonneg_left hPowOne h.scaleFactor_pos.le
  · have hPrevious := hPrevious.resolve_left hkZero
    let p : ℕ := h.start + (k - 1)
    have hTPos : 0 < (1 / (2 * (H : ℝ)) : ℝ) := by positivity
    have hGrowthP :
        h.growth ^ p ≤
          (h.errorFactor / (1 / (2 * (H : ℝ)))) ^ h.exponent :=
      geometric_growth_le_of_decay_lower
        h.errorFactor_pos hTPos hGrowthPos h.decay_pos hPrevious h.growth_decay
    have hRatio :
        h.errorFactor / (1 / (2 * (H : ℝ))) =
          (2 * h.errorFactor) * (H : ℝ) := by
      field_simp
    calc
      |((h.rows (h.start + k) j).denominator : ℝ)| ≤
          h.denominatorFactor * h.growth ^ (h.start + k) :=
        h.denominator_le (h.start + k) (by omega) j
      _ = (h.denominatorFactor * h.growth) * h.growth ^ p := by
        rw [show h.start + k = p + 1 by dsimp only [p]; omega, pow_succ]
        ring
      _ ≤ (h.denominatorFactor * h.growth) *
          (h.errorFactor / (1 / (2 * (H : ℝ)))) ^ h.exponent :=
        mul_le_mul_of_nonneg_left hGrowthP
          (mul_nonneg h.denominatorFactor_pos.le hGrowthPos.le)
      _ = (h.denominatorFactor * h.growth *
          (2 * h.errorFactor) ^ h.exponent) * (H : ℝ) ^ h.exponent := by
        rw [hRatio, mul_pow]
        ring
      _ ≤ h.scaleFactor * (H : ℝ) ^ h.exponent :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hHPos.le _)

theorem transformed_coefficients_nonzero'
    {u₁ u₂ : ℤ} (h : u₁ ≠ 0 ∨ u₂ ≠ 0) :
    -u₁ - 2 * u₂ ≠ 0 ∨ u₁ + u₂ ≠ 0 := by
  by_contra hzero
  push Not at hzero
  rcases hzero with ⟨h₁, h₂⟩
  rcases h with h | h <;> omega

theorem transformed_first_abs_le'
    (u₁ u₂ : ℤ) :
    |((-u₁ - 2 * u₂ : ℤ) : ℝ)| ≤
      3 * (linearFormHeight u₁ u₂ : ℝ) := by
  have hu₁Nat : u₁.natAbs ≤ linearFormHeight u₁ u₂ :=
    le_max_left _ _
  have hu₂Nat : u₂.natAbs ≤ linearFormHeight u₁ u₂ :=
    le_max_right _ _
  have hu₁ : |(u₁ : ℝ)| ≤ (linearFormHeight u₁ u₂ : ℝ) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using
      (Nat.cast_le.mpr hu₁Nat :
        (u₁.natAbs : ℝ) ≤ (linearFormHeight u₁ u₂ : ℝ))
  have hu₂ : |(u₂ : ℝ)| ≤ (linearFormHeight u₁ u₂ : ℝ) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using
      (Nat.cast_le.mpr hu₂Nat :
        (u₂.natAbs : ℝ) ≤ (linearFormHeight u₁ u₂ : ℝ))
  calc
    |((-u₁ - 2 * u₂ : ℤ) : ℝ)| ≤
        |(u₁ : ℝ)| + 2 * |(u₂ : ℝ)| := by
          push_cast
          calc
            |-((u₁ : ℝ)) - 2 * (u₂ : ℝ)| ≤
                |-((u₁ : ℝ))| + |2 * (u₂ : ℝ)| :=
              by
                simpa only [sub_eq_add_neg, abs_neg] using
                  abs_add_le (-(u₁ : ℝ)) (-(2 * (u₂ : ℝ)))
            _ = |(u₁ : ℝ)| + 2 * |(u₂ : ℝ)| := by
              rw [abs_neg, abs_mul]
              norm_num
    _ ≤ 3 * (linearFormHeight u₁ u₂ : ℝ) := by linarith

theorem transformed_second_abs_le'
    (u₁ u₂ : ℤ) :
    |((u₁ + u₂ : ℤ) : ℝ)| ≤
      2 * (linearFormHeight u₁ u₂ : ℝ) := by
  have hu₁Nat : u₁.natAbs ≤ linearFormHeight u₁ u₂ :=
    le_max_left _ _
  have hu₂Nat : u₂.natAbs ≤ linearFormHeight u₁ u₂ :=
    le_max_right _ _
  have hu₁ : |(u₁ : ℝ)| ≤ (linearFormHeight u₁ u₂ : ℝ) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using
      (Nat.cast_le.mpr hu₁Nat :
        (u₁.natAbs : ℝ) ≤ (linearFormHeight u₁ u₂ : ℝ))
  have hu₂ : |(u₂ : ℝ)| ≤ (linearFormHeight u₁ u₂ : ℝ) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using
      (Nat.cast_le.mpr hu₂Nat :
        (u₂.natAbs : ℝ) ≤ (linearFormHeight u₁ u₂ : ℝ))
  calc
    |((u₁ + u₂ : ℤ) : ℝ)| ≤ |(u₁ : ℝ)| + |(u₂ : ℝ)| := by
      push_cast
      exact abs_add_le _ _
    _ ≤ 2 * (linearFormHeight u₁ u₂ : ℝ) := by linarith

/-- **Explicit transference.**  Every grouped geometric certificate gives,
for every `u₀, u₁, u₂` of height `H ≥ 2`,
`1 ≤ 2 * scaleFactor * H^exponent * |u₀ + u₁ log 2 + u₂ log 3|`.
Same argument as the archive's `toScaleAligned` and
`largeHeightBound_of_simultaneousLogApproximation`, with the integer exponent
kept and the constant displayed. -/
theorem grouped_one_le_explicit
    (h : GroupedGeometricSimultaneousLogApproximationCertificate)
    (u₀ u₁ u₂ : ℤ) (hHeight : 2 ≤ linearFormHeight u₁ u₂) :
    1 ≤ 2 * h.scaleFactor * (linearFormHeight u₁ u₂ : ℝ) ^ h.exponent *
      |linearForm u₀ u₁ u₂| := by
  have hNonzero : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    rcases hzero with ⟨rfl, rfl⟩
    have h0 : linearFormHeight 0 0 = 0 := by
      simp only [linearFormHeight, Int.natAbs_zero, max_self]
    rw [h0] at hHeight
    omega
  set H : ℕ := linearFormHeight u₁ u₂
  have hHPos : 0 < (H : ℝ) := by
    exact_mod_cast (show 0 < H by omega)
  have hTargetPos : 0 < (1 / (2 * (H : ℝ)) : ℝ) := by positivity
  obtain ⟨shift, hScale, hPrevious⟩ :=
    exists_least_geometric_scale h.start h.errorFactor_pos h.decay_pos
      h.decay_lt_one hTargetPos
  set n : ℕ := h.start + shift
  have hStart : h.start ≤ n := by omega
  have hDenominator : ∀ j : Fin 3,
      |((h.rows n j).denominator : ℝ)| ≤
        h.scaleFactor * (H : ℝ) ^ h.exponent := fun j =>
    grouped_denominator_le_at_scale_pow h H hHeight hPrevious j
  have hError : ∀ j : Fin 3,
      3 * (H : ℝ) *
            |((h.rows n j).denominator : ℝ) * logTwoDivThree -
              ((h.rows n j).numerator23 : ℝ)| +
          2 * (H : ℝ) *
            |((h.rows n j).denominator : ℝ) * logFourDivThree -
              ((h.rows n j).numerator34 : ℝ)| ≤ 1 / 2 := by
    intro j
    have hRawError := h.error_le n hStart j
    calc
      3 * (H : ℝ) *
              |((h.rows n j).denominator : ℝ) * logTwoDivThree -
                ((h.rows n j).numerator23 : ℝ)| +
            2 * (H : ℝ) *
              |((h.rows n j).denominator : ℝ) * logFourDivThree -
                ((h.rows n j).numerator34 : ℝ)| =
          (H : ℝ) *
            (3 *
                |((h.rows n j).denominator : ℝ) * logTwoDivThree -
                  ((h.rows n j).numerator23 : ℝ)| +
              2 *
                |((h.rows n j).denominator : ℝ) * logFourDivThree -
                  ((h.rows n j).numerator34 : ℝ)|) := by
        ring
      _ ≤ (H : ℝ) * (h.errorFactor * h.decay ^ n) :=
        mul_le_mul_of_nonneg_left hRawError hHPos.le
      _ ≤ (H : ℝ) * (1 / (2 * (H : ℝ))) :=
        mul_le_mul_of_nonneg_left hScale hHPos.le
      _ = 1 / 2 := by field_simp
  have hSeparate :=
    rows_separate_of_det_ne_zero (h.rows n) (h.determinant_ne n hStart)
  let v₂₃ : ℤ := -u₁ - 2 * u₂
  let v₃₄ : ℤ := u₁ + u₂
  have hvNonzero : u₀ ≠ 0 ∨ v₂₃ ≠ 0 ∨ v₃₄ ≠ 0 := by
    right
    dsimp only [v₂₃, v₃₄]
    exact transformed_coefficients_nonzero' hNonzero
  rcases hSeparate u₀ v₂₃ v₃₄ hvNonzero with ⟨j, hInteger⟩
  let q : ℤ := (h.rows n j).denominator
  let p₂₃ : ℤ := (h.rows n j).numerator23
  let p₃₄ : ℤ := (h.rows n j).numerator34
  let integerCombination : ℤ := q * u₀ + p₂₃ * v₂₃ + p₃₄ * v₃₄
  let error₂₃ : ℝ := (q : ℝ) * logTwoDivThree - (p₂₃ : ℝ)
  let error₃₄ : ℝ := (q : ℝ) * logFourDivThree - (p₃₄ : ℝ)
  have hIntegerNe : integerCombination ≠ 0 := by
    simpa only [integerCombination, q, p₂₃, p₃₄,
      SimultaneousLogApproximationRow.pair] using hInteger
  have hIntegerOne : (1 : ℝ) ≤ |(integerCombination : ℝ)| := by
    have hIntegerOneInt : (1 : ℤ) ≤ |integerCombination| := by
      have := abs_pos.mpr hIntegerNe
      omega
    exact_mod_cast hIntegerOneInt
  have hFormIdentity :
      (integerCombination : ℝ) =
        (q : ℝ) * linearForm u₀ u₁ u₂ -
          ((v₂₃ : ℝ) * error₂₃ + (v₃₄ : ℝ) * error₃₄) := by
    dsimp only [integerCombination, error₂₃, error₃₄,
      v₂₃, v₃₄, logTwoDivThree, logFourDivThree, linearForm]
    push_cast
    ring
  have hFirstCoefficient : |(v₂₃ : ℝ)| ≤ 3 * (H : ℝ) := by
    simpa only [v₂₃, H] using transformed_first_abs_le' u₁ u₂
  have hSecondCoefficient : |(v₃₄ : ℝ)| ≤ 2 * (H : ℝ) := by
    simpa only [v₃₄, H] using transformed_second_abs_le' u₁ u₂
  have hErrorBudget :
      3 * (H : ℝ) * |error₂₃| + 2 * (H : ℝ) * |error₃₄| ≤ 1 / 2 := by
    simpa only [error₂₃, error₃₄, q, p₂₃, p₃₄] using hError j
  have hCombinedError :
      |(v₂₃ : ℝ) * error₂₃ + (v₃₄ : ℝ) * error₃₄| ≤ 1 / 2 := by
    calc
      |(v₂₃ : ℝ) * error₂₃ + (v₃₄ : ℝ) * error₃₄| ≤
          |(v₂₃ : ℝ) * error₂₃| + |(v₃₄ : ℝ) * error₃₄| :=
        abs_add_le _ _
      _ = |(v₂₃ : ℝ)| * |error₂₃| + |(v₃₄ : ℝ)| * |error₃₄| := by
        rw [abs_mul, abs_mul]
      _ ≤ 3 * (H : ℝ) * |error₂₃| + 2 * (H : ℝ) * |error₃₄| := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hFirstCoefficient (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hSecondCoefficient (abs_nonneg _))
      _ ≤ 1 / 2 := hErrorBudget
  have hHalf :
      (1 / 2 : ℝ) ≤ |(q : ℝ)| * |linearForm u₀ u₁ u₂| := by
    have hUpper :
        |(integerCombination : ℝ)| ≤
          |(q : ℝ) * linearForm u₀ u₁ u₂| + 1 / 2 := by
      rw [hFormIdentity]
      calc
        |(q : ℝ) * linearForm u₀ u₁ u₂ -
            ((v₂₃ : ℝ) * error₂₃ + (v₃₄ : ℝ) * error₃₄)| ≤
            |(q : ℝ) * linearForm u₀ u₁ u₂| +
              |(v₂₃ : ℝ) * error₂₃ + (v₃₄ : ℝ) * error₃₄| :=
          abs_sub _ _
        _ ≤ |(q : ℝ) * linearForm u₀ u₁ u₂| + 1 / 2 :=
          add_le_add_right hCombinedError _
    rw [abs_mul] at hUpper
    linarith
  have hQ : |(q : ℝ)| ≤ h.scaleFactor * (H : ℝ) ^ h.exponent := by
    simpa only [q] using hDenominator j
  have hProd :
      |(q : ℝ)| * |linearForm u₀ u₁ u₂| ≤
        (h.scaleFactor * (H : ℝ) ^ h.exponent) * |linearForm u₀ u₁ u₂| :=
    mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
  calc
    (1 : ℝ) = 2 * (1 / 2) := by norm_num
    _ ≤ 2 * ((h.scaleFactor * (H : ℝ) ^ h.exponent) *
          |linearForm u₀ u₁ u₂|) := by linarith
    _ = 2 * h.scaleFactor * (H : ℝ) ^ h.exponent *
          |linearForm u₀ u₁ u₂| := by ring

end

end RhinExplicit
end Collatz
