import Collatz.N04ActualEpochNormalizer
import Collatz.N04LazyEpochFourier

/-!
# Fourier occupation estimates for the actual chronological epochs

Signed bounded level tests are transported through the exact extracted level
row. The denominator is the actual expected total occupation. No independence
of offsets, refreshed level law, or fixed-cylinder convergence is assumed.
-/

namespace Collatz.N04ActualEpochFourier

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04ExcursionProcess Collatz.N04EpochExtraction
open Collatz.N04ClockMartingale
open Collatz.N04EpochRestartLaw Collatz.N04EpochLevelLaw
open Collatz.N04ActualEpochNormalizer Collatz.N04LazyEpochNormalizer
open Collatz.N04LazyEpochFourier
open scoped ENNReal BigOperators Topology

local instance actualFourierMeasurableState : MeasurableSpace State := ⊤

local instance finite_epochStateLaw (p : State) (v : ℕ) : IsFiniteMeasure (epochStateLaw p v) :=
  ⟨by rw [epochStateLaw_mass]; exact measure_lt_top clockTapeLaw _⟩

theorem integrable_epoch_level (p : State) (v : ℕ) (f : ℕ → ℝ) (B : ℝ)
    (hf : ∀ j, |f j| ≤ B) :
    Integrable (fun y => f (epochIndex y)) (epochStateLaw p v) := by
  apply Integrable.of_bound (measurable_from_top (f := fun y => f (epochIndex y))).aestronglyMeasurable B
  exact Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using hf (epochIndex y))

theorem actual_real_level_expectation_nonneg (D : ℤ) (hD : D % 2 ≠ 0)
    (v : ℕ) (f : ℕ → ℝ) (B : ℝ) (hf : ∀ j, |f j| ≤ B) (hf0 : ∀ j, 0 ≤ f j) :
    (∫ y, f (epochIndex y) ∂epochStateLaw ⟨1, D⟩ v) = levelExpect v f 0 := by
  have hp : integerEpoch (⟨1, D⟩ : State) :=
    (integerEpoch_iff _).mpr ⟨by change (1 : ℕ) % 2 = 1; decide, hD⟩
  have h := actual_epoch_level_expectation (⟨1, D⟩ : State) hp v
    (fun j => ENNReal.ofReal (f j))
  have hi : epochIndex (⟨1, D⟩ : State) = 0 := by simp [epochIndex]
  rw [hi, ← ofReal_levelExpect hf0] at h
  have hr := ofReal_integral_eq_lintegral_ofReal
    (integrable_epoch_level (⟨1, D⟩ : State) v f B hf)
    (Eventually.of_forall (fun y => hf0 (epochIndex y)))
  have heq := congrArg ENNReal.toReal (hr.trans h)
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun y => hf0 (epochIndex y))),
    ENNReal.toReal_ofReal (levelExpect_nonneg hf0 v 0)] at heq
  exact heq

/-- The actual killed epoch law has all signed bounded level expectations of
the exact discrete recursion, uniformly in its signed odd initial offset. -/
theorem actual_real_level_expectation (D : ℤ) (hD : D % 2 ≠ 0)
    (v : ℕ) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ j, |f j| ≤ B) :
    (∫ y, f (epochIndex y) ∂epochStateLaw ⟨1, D⟩ v) = levelExpect v f 0 := by
  have hg0 (j : ℕ) : 0 ≤ f j + B := by linarith [(abs_le.mp (hf j)).1]
  have hg (j : ℕ) : |f j + B| ≤ 2 * B := by
    have h := abs_add_le (f j) B
    rw [abs_of_nonneg hB] at h
    linarith [hf j]
  have hc (j : ℕ) : |B| ≤ B := by rw [abs_of_nonneg hB]
  have hsum := actual_real_level_expectation_nonneg D hD v (fun j => f j + B) (2 * B) hg hg0
  have hconst := actual_real_level_expectation_nonneg D hD v (fun _ => B) B hc (fun _ => hB)
  rw [integral_add (integrable_epoch_level _ v f B hf) (integrable_const B), levelExpect_add] at hsum
  linarith

def actualLevelPayment (p : State) (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ v ∈ Finset.range m, ∫ y, f (epochIndex y) ∂epochStateLaw p v

theorem actualLevelPayment_eq (D : ℤ) (hD : D % 2 ≠ 0)
    (m : ℕ) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ j, |f j| ≤ B) :
    actualLevelPayment ⟨1, D⟩ m f = testPayment f m := by
  unfold actualLevelPayment testPayment
  apply Finset.sum_congr rfl
  intro v _
  exact actual_real_level_expectation D hD v f B hB hf

theorem actual_normalized_cosine_limit (D : ℤ) (hD : D % 2 ≠ 0)
    (q k : ℕ) (hk : 0 < k) (hkq : k < 2 ^ q) :
    Tendsto (fun m => actualLevelPayment ⟨1, D⟩ m (cosineTest (dyadicAngle q k)) /
      epochNormalizer ⟨1, D⟩ m) atTop (𝓝 0) := by
  have hpay (m : ℕ) := actualLevelPayment_eq D hD m (cosineTest (dyadicAngle q k)) 1
    (by norm_num) (fun j => Real.abs_cos_le_one _)
  simpa only [hpay, actual_epochNormalizer_eq D hD] using normalized_dyadic_cosine q k hk hkq

theorem actual_normalized_sine_limit (D : ℤ) (hD : D % 2 ≠ 0)
    (q k : ℕ) (hk : 0 < k) (hkq : k < 2 ^ q) :
    Tendsto (fun m => actualLevelPayment ⟨1, D⟩ m (sineTest (dyadicAngle q k)) /
      epochNormalizer ⟨1, D⟩ m) atTop (𝓝 0) := by
  have hpay (m : ℕ) := actualLevelPayment_eq D hD m (sineTest (dyadicAngle q k)) 1
    (by norm_num) (fun j => Real.abs_sin_le_one _)
  simpa only [hpay, actual_epochNormalizer_eq D hD] using normalized_dyadic_sine q k hk hkq

end
end Collatz.N04ActualEpochFourier
