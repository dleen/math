import Collatz.N04EpochLevelLaw
import Collatz.N04LazyEpochNormalizer

/-!
# The actual expected epoch denominator diverges

The exact chronological successor row identifies all nonnegative ordinary
level tests with its finite killed-level recursion. In particular, its
surviving mass and expected occupation denominator are the literal ones
used in the source argument; no transition-law supplier is assumed.
-/

namespace Collatz.N04ActualEpochNormalizer

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04ExcursionProcess Collatz.N04EpochRestartLaw
open Collatz.N04EpochLevelLaw Collatz.N04LazyEpochNormalizer
open scoped ENNReal BigOperators Topology

local instance actualNormalizerMeasurableState : MeasurableSpace State := ⊤

def levelExpectENN : ℕ → (ℕ → ℝ≥0∞) → ℕ → ℝ≥0∞
  | 0, g => g
  | n + 1, g => levelRowENN (levelExpectENN n g)

theorem levelExpectENN_row (n : ℕ) (g : ℕ → ℝ≥0∞) (j : ℕ) :
    levelExpectENN n (levelRowENN g) j = levelExpectENN (n + 1) g j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      cases j with
      | zero => simp only [levelExpectENN, levelRowENN, ih]
      | succ j => simp only [levelExpectENN, levelRowENN, ih]

/-- Exact arbitrary nonnegative level statistics of actual consecutive epochs. -/
theorem actual_epoch_level_expectation (p : State) (hp : integerEpoch p)
    (v : ℕ) (g : ℕ → ℝ≥0∞) :
    (∫⁻ y, g (epochIndex y) ∂epochStateLaw p v) = levelExpectENN v g (epochIndex p) := by
  induction v generalizing g with
  | zero =>
      rw [epochStateLaw_initial p hp, lintegral_dirac]
      rfl
  | succ v ih =>
      rw [actual_consecutive_level_row, ih, levelExpectENN_row]

theorem ofReal_levelRow {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (j : ℕ) :
    ENNReal.ofReal (levelRow f j) = levelRowENN (fun i => ENNReal.ofReal (f i)) j := by
  cases j with
  | zero =>
      have h0 := hf 0
      have h1 := hf 1
      rw [levelRow, levelRowENN,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num)]
      simp only [ENNReal.ofReal_ofNat, div_eq_mul_inv]
      ac_rfl
  | succ j =>
      have h0 := hf j
      have h1 := hf (j + 1)
      have h2 := hf (j + 2)
      rw [levelRow, levelRowENN,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num)]
      simp only [ENNReal.ofReal_ofNat, div_eq_mul_inv]
      ac_rfl

theorem ofReal_levelExpect {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (n j : ℕ) :
    ENNReal.ofReal (levelExpect n f j) =
      levelExpectENN n (fun i => ENNReal.ofReal (f i)) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      rw [levelExpect, ofReal_levelRow (levelExpect_nonneg hf n)]
      simp_rw [ih]
      rfl

/-- The actual v-th epoch mass has the exact killed-level survival value. -/
theorem actual_epoch_mass (D : ℤ) (hD : D % 2 ≠ 0) (v : ℕ) :
    epochLaw ⟨1, D⟩ v univ = ENNReal.ofReal (levelSurvival v) := by
  have hp : integerEpoch (⟨1, D⟩ : State) :=
    (Collatz.N04EpochExtraction.integerEpoch_iff _).mpr
      ⟨by change (1 : ℕ) % 2 = 1; decide, hD⟩
  have h := actual_epoch_level_expectation (⟨1, D⟩ : State) hp v (fun _ => 1)
  rw [lintegral_const, one_mul] at h
  have hm : epochLaw ⟨1, D⟩ v univ = epochStateLaw ⟨1, D⟩ v univ := by
    rw [epochLaw_mass, epochStateLaw_mass]
  rw [hm, h]
  have hi : epochIndex (⟨1, D⟩ : State) = 0 := by simp [epochIndex]
  rw [hi]
  simpa only [levelSurvival, ENNReal.ofReal_one] using
    (ofReal_levelExpect (f := fun _ => (1 : ℝ)) (fun _ => by norm_num) v 0).symm

/-- The source expected-count denominator is precisely the divergent discrete
normalizer, for every signed odd initial epoch offset. -/
theorem actual_epochNormalizer_eq (D : ℤ) (hD : D % 2 ≠ 0) (m : ℕ) :
    epochNormalizer ⟨1, D⟩ m = levelNormalizer m := by
  unfold epochNormalizer epochOccupation levelNormalizer
  rw [sum_apply]
  simp_rw [actual_epoch_mass D hD]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · apply ENNReal.toReal_ofReal
    exact Finset.sum_nonneg (fun n _ => levelExpect_nonneg (fun _ => by norm_num) n 0)
  · intro n _
    exact levelExpect_nonneg (fun _ => by norm_num) n 0

theorem actual_epochNormalizer_tendsto_atTop (D : ℤ) (hD : D % 2 ≠ 0) :
    Tendsto (epochNormalizer ⟨1, D⟩) atTop atTop := by
  apply levelNormalizer_tendsto_atTop.congr'
  exact Eventually.of_forall (fun m => (actual_epochNormalizer_eq D hD m).symm)

end
end Collatz.N04ActualEpochNormalizer
