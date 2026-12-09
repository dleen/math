import Collatz.N04SmallWalkBudget
import Collatz.N04EpochStartup

/-!
# A square-root upper budget for the actual epoch normalizer

Two killed simple-walk steps have exactly the lazy killed epoch row. A
subsample of its survival sum is bounded by the full direction budget,
which the existing raw-clock barrier already controls. The loose universal
constant suffices for dyadic payments and leaves the final coefficient intact.
-/

namespace Collatz.N04NormalizerUpper

noncomputable section

open Collatz.ShortcutPair Collatz.N04DirectionExtraction
open Collatz.N04LazyEpochNormalizer Collatz.N04SmallWalkBudget
open Collatz.N04EpochStartup Collatz.N04ExcursionProcess
open scoped BigOperators

theorem double_walk_row (n j : ℕ) :
    walkSurvival (n + 2) (2 * j + 1) =
      levelRow (fun i => walkSurvival n (2 * i + 1)) j := by
  cases j with
  | zero =>
    rw [show n + 2 = (n + 1) + 1 by omega,
      walkSurvival_succ, walkSurvival_zero, walkSurvival_succ]
    simp only [levelRow]
    ring
  | succ j =>
    simp only [levelRow, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    rw [show n + 2 = (n + 1) + 1 by omega,
      walkSurvival_succ, walkSurvival_succ, walkSurvival_succ]
    ring

theorem level_expect_one_eq_walk (v j : ℕ) :
    levelExpect v (fun _ => 1) j = walkSurvival (2 * v) (2 * j + 1) := by
  induction v generalizing j with
  | zero => simp [levelExpect, walkSurvival, Binary.survival]
  | succ v ih =>
    rw [levelExpect, show 2 * (v + 1) = 2 * v + 2 by omega, double_walk_row]
    cases j <;> simp only [levelRow, ih]

theorem level_survival_eq_walk (v : ℕ) :
    levelSurvival v = walkSurvival (2 * v) 1 := by
  exact level_expect_one_eq_walk v 0

theorem level_normalizer_le_walkBudget (m : ℕ) :
    levelNormalizer m ≤ walkBudget (2 * m) 1 := by
  induction m with
  | zero => simp [levelNormalizer, walkBudget]
  | succ m ih =>
    have hb : walkBudget (2 * (m + 1)) 1 = walkBudget (2 * m) 1 +
        walkSurvival (2 * m) 1 + walkSurvival (2 * m + 1) 1 := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        walkBudget_succ, walkBudget_succ]
    rw [levelNormalizer, Finset.sum_range_succ]
    change levelNormalizer m + levelSurvival m ≤ _
    rw [hb, level_survival_eq_walk]
    linarith [(walkSurvival_bounds (2 * m + 1) 1).1]

theorem level_normalizer_sqrt_upper (m : ℕ) :
    levelNormalizer m ≤ 84 * Real.sqrt (m : ℝ) := by
  by_cases hm : m = 0
  · subst m
    simp [levelNormalizer]
  · have h := (level_normalizer_le_walkBudget m).trans
      (walkBudget_sqrt (2 * m) (by omega))
    have hscale : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt (m : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, show 2 * (2 * (m : ℝ)) = 4 * (m : ℝ) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [hscale] at h
    linarith

theorem actual_epochNormalizer_sqrt_upper (D : ℤ) (m : ℕ) :
    epochNormalizer ⟨1, D⟩ m ≤ 84 * Real.sqrt (m : ℝ) := by
  rw [all_offset_epochNormalizer_eq]
  exact level_normalizer_sqrt_upper m

end
end Collatz.N04NormalizerUpper
