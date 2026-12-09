import Collatz.N04ExcursionUniformCost
import Collatz.N04EpochExtraction

/-!
# Offset-uniform expected finite positive-excursion clock

An independent finite-horizon discount controls the undiscounted truncated
clock. The paid clock is the actual chronological positive excursion before
its level-zero arrival. No physical first-return moment is assumed.
-/

namespace Collatz.N04ExcursionTruncatedBudget

noncomputable section

open Collatz.ShortcutPair Collatz.N04ExcursionUniformCost
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction Collatz.N04ClockMartingale
open MeasureTheory
open scoped Classical

theorem discounted_dominates_finite_cost {S : Type*} (step : S → Bool → S)
    (stop : S → Prop) [DecidablePred stop] {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (N : ℕ) (p : S) :
    (1 - β) * β ^ N * Binary.cost step stop (fun _ => 1) N p ≤
      Binary.discountCost step stop β (fun _ => 1 - β) N p := by
  have hc : 0 ≤ 1 - β := by linarith
  induction N generalizing p with
  | zero => simp [Binary.cost, Binary.discountCost]
  | succ N ih =>
      by_cases hp : stop p
      · simp [Binary.cost, Binary.discountCost, hp]
      · have haverage := Binary.avg_mono step ih p
        rw [Binary.avg_mul] at haverage
        have hterm : (1 - β) * β ^ (N + 1) ≤ 1 - β := by
          exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hβ0 hβ1) hc).trans_eq (mul_one _)
        have hfuture := mul_le_mul_of_nonneg_left haverage hβ0
        simp only [Binary.cost, Binary.discountCost, hp, ite_false]
        rw [pow_succ] at hterm ⊢
        nlinarith

theorem finite_positive_cost_bound (n : ℕ) (hn : 0 < n) (D : ℤ) :
    Binary.cost advance ZeroLevel (fun _ => 1) n ⟨1, D⟩ ≤
      42 * Real.sqrt (2 * (n : ℝ)) := by
  have hβ0 := Binary.tailDiscount_nonneg hn
  have hβ1 := Binary.tailDiscount_lt_one hn
  have hc := discounted_dominates_finite_cost advance ZeroLevel hβ0 hβ1.le n (⟨1, D⟩ : State)
  have hb := excursion_discount_le_sqrt hβ0 hβ1 n (⟨1, D⟩ : State)
  have hp := Binary.tailDiscount_pow_lower hn
  have hcost0 := Binary.cost_nonneg advance ZeroLevel (fun _ : State => by norm_num : ∀ _ : State, 0 ≤ (1 : ℝ))
    n (⟨1, D⟩ : State)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hδ : 1 - Binary.tailDiscount n = 1 / (2 * (n : ℝ)) := by
    unfold Binary.tailDiscount
    ring
  have hδ0 : 0 < (1 : ℝ) / (2 * (n : ℝ)) := by positivity
  have hscale := mul_le_mul_of_nonneg_right hp
    (mul_nonneg hδ0.le hcost0)
  rw [hδ] at hc hb
  simp only [Nat.cast_one, mul_one] at hb
  have hpaid : (1 / (2 * (n : ℝ))) * Binary.cost advance ZeroLevel (fun _ => 1) n ⟨1, D⟩ ≤
      42 * Real.sqrt (1 / (2 * (n : ℝ))) := by nlinarith
  have hroot : 0 < Real.sqrt (2 * (n : ℝ)) := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * (n : ℝ) by positivity)
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at hpaid
  have hbound := (div_le_iff₀ (show 0 < 2 * (n : ℝ) by positivity)).mp
    (show Binary.cost advance ZeroLevel (fun _ => 1) n ⟨1, D⟩ / (2 * (n : ℝ)) ≤
      42 / Real.sqrt (2 * (n : ℝ)) by convert hpaid using 1 <;> ring)
  apply (mul_le_mul_iff_right₀ hroot).mp
  rw [mul_comm (Real.sqrt (2 * (n : ℝ))) _,
    mul_comm (Real.sqrt (2 * (n : ℝ))) _]
  calc
    _ ≤ (42 / Real.sqrt (2 * (n : ℝ)) * (2 * (n : ℝ))) *
        Real.sqrt (2 * (n : ℝ)) := mul_le_mul_of_nonneg_right hbound hroot.le
    _ = (42 * Real.sqrt (2 * (n : ℝ))) * Real.sqrt (2 * (n : ℝ)) := by
      field_simp [ne_of_gt hroot]
      nlinarith [hsq]

def positiveTimeReward (p : State) : ℝ := if p.level = 0 then 0 else 1

theorem positiveTimeReward_bounds (p : State) :
    0 ≤ positiveTimeReward p ∧ positiveTimeReward p ≤ 1 := by
  unfold positiveTimeReward
  split_ifs <;> norm_num

theorem finite_clock_cost_eq (N : ℕ) (p : State) :
    Binary.cost advance (fun q => q.level = 0) positiveTimeReward N p =
      Binary.cost advance ZeroLevel (fun _ => 1) N p := by
  induction N generalizing p with
  | zero => rfl
  | succ N ih =>
      by_cases hp : p.level = 0
      · simp only [Binary.cost, ZeroLevel, hp, ite_true]
      · simp only [Binary.cost, ZeroLevel, hp, ite_false, positiveTimeReward, Binary.avg, ih]

/-- The actual finite positive raw clock has an offset-uniform square-root
expectation. Its cap precedes coasts and new departures. -/
theorem finite_actual_positive_clock (n : ℕ) (hn : 0 < n) (D : ℤ) :
    (∫ Z, pathCount positiveTimeReward n ⟨1, D⟩ Z ∂clockTapeLaw) ≤
      42 * Real.sqrt (2 * (n : ℝ)) := by
  rw [integral_pathCount_eq_cost positiveTimeReward_bounds
    (fun p hp => by simp [positiveTimeReward, hp]), finite_clock_cost_eq]
  exact finite_positive_cost_bound n hn D

end
end Collatz.N04ExcursionTruncatedBudget
