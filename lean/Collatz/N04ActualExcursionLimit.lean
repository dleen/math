import Collatz.N04SmallWalkBudget
import Collatz.N04CanonicalTailAssembly

/-!
# Actual walk-to-physical-clock limit

The exact reflection law and small-walk moment are actual conclusions.
The remaining premise is solely the rare long-excursion clock error;
it is stated explicitly for the same literal direction count and clock.
-/

namespace Collatz.N04ActualExcursionLimit

noncomputable section

open Set MeasureTheory Filter
open Collatz.N04ClockMartingale Collatz.N04DeparturePayloads
open Collatz.N04DirectionExtraction Collatz.N04SmallWalkBudget
open Collatz.N04CanonicalTailAssembly Collatz.N04ExcursionTail
open scoped Topology

def ActualJointClockError : Prop :=
  ∀ (x : OddOffset) (q η : ℝ), 0 < q → 0 < η →
    Tendsto (fun t : ℝ => Real.sqrt t * clockTapeLaw.real
      (clockError (fun W => (K x W : ℝ)) (excursionLength x) q (η * t))) atTop (𝓝 0)

def accuracy (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)
def cutoff (m : ℕ) : ℝ := accuracy m / 4

theorem accuracy_pos (m : ℕ) : 0 < accuracy m := by unfold accuracy; positivity

theorem accuracy_le_half (m : ℕ) : accuracy m ≤ 1 / 2 := by
  unfold accuracy
  apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 2)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem accuracy_tendsto : Tendsto accuracy atTop (𝓝 0) := by
  have ht := (tendsto_one_div_atTop_nhds_zero_nat :
    Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0)).comp (tendsto_add_atTop_nat 2)
  change Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using ht

theorem cutoff_pos (m : ℕ) : 0 < cutoff m := div_pos (accuracy_pos m) (by norm_num)

theorem cutoff_tendsto : Tendsto cutoff atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ => accuracy m / 4) atTop (𝓝 0)
  simpa only [zero_div] using accuracy_tendsto.div_const 4

theorem actual_deadline (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, cutoff m * t + 1 ≤ t / (2 - accuracy m) := by
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with t ht
  have hq := accuracy_pos m
  have hqhalf := accuracy_le_half m
  have hη := cutoff_pos m
  have hηhalf : cutoff m ≤ 1 / 8 := by unfold cutoff; linarith
  have hηt := mul_le_mul_of_nonneg_right hηhalf (show 0 ≤ t by linarith)
  have hb : cutoff m * t + 1 ≤ t / 2 := by linarith
  apply (le_div_iff₀ (show 0 < 2 - accuracy m by linarith)).mpr
  have hp := mul_le_mul_of_nonneg_left (show 2 - accuracy m ≤ 2 by linarith)
    (show 0 ≤ cutoff m * t + 1 by positivity)
  nlinarith

/-- The only remaining assumption is the exact long-clock error. The
physical small-direction payment and the walk coefficient are proved. -/
theorem actual_one_excursion_limit (hclock : ActualJointClockError) : PhysicalOneExcursionLimit := by
  intro x
  have h := excursion_tail_limit clockTapeLaw (fun W => (K x W : ℝ))
    (excursionLength x) accuracy cutoff 1701 (Real.sqrt (2 / Real.pi))
    (fun m => by have := accuracy_pos m; linarith)
    (fun m => by have := accuracy_le_half m; linarith)
    actual_deadline (actual_shifted_walk_tail_limit x)
    (fun m => hclock x (accuracy m) (cutoff m) (accuracy_pos m) (cutoff_pos m))
    (fun m => by
      filter_upwards [eventually_ge_atTop (max (1 : ℝ) (1 / cutoff m))] with t ht
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have hη := cutoff_pos m
      have hcut : 1 ≤ cutoff m * t := by
        have hh := (div_le_iff₀ hη).mp ((le_max_right _ _).trans ht)
        simpa only [mul_comm] using hh
      exact actual_smallClock_scaled x (by linarith) hη.le hcut)
    accuracy_tendsto cutoff_tendsto
  rw [Collatz.N04WalkTail.mean_two_coefficient] at h
  exact h

end
end Collatz.N04ActualExcursionLimit
