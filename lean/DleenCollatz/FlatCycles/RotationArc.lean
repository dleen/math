import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring

/-!
# Exact remainder for a rotation arc

The length `fract (-k * β)` gives an exact finite sum for the discrepancy of
visits by the rotation `x ↦ x + β`. Both half-open endpoint conventions used
in the amplitude argument are recorded. The arithmetic bound on the oscillation
for the particular rotation and `k = 32` is separate.
-/

namespace Collatz.FlatCycles.RotationArc

open scoped BigOperators

noncomputable section

/-- The sum of fractional parts along the first `k` points of the rotation. -/
def rotationSum (β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, Int.fract (x + (i : ℝ) * β)

/-- Count of visits to `[1 - γ, 1)` from phase `x`, including its left endpoint. -/
def rightArcVisitCount (β γ x : ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun (i : ℕ) => 1 - γ ≤ Int.fract (x + (i : ℝ) * β)).card

/-- Count of visits to `[0, γ)` from phase `x`, excluding its right endpoint. -/
def leftArcVisitCount (β γ x : ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun (i : ℕ) => Int.fract (x + (i : ℝ) * β) < γ).card

private theorem fract_fract_add (x a : ℝ) :
    Int.fract (Int.fract x + a) = Int.fract (x + a) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨-⌊x⌋, ?_⟩
  rw [Int.cast_neg, Int.fract]
  ring

/-- The exact centered indicator of the right arc, for every real phase. -/
theorem rightArc_step (x γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (if 1 - γ ≤ Int.fract x then (1 : ℝ) else 0) - γ =
      Int.fract x - Int.fract (x + γ) := by
  rw [← fract_fract_add x γ]
  have hx0 := Int.fract_nonneg x
  have hx1 := Int.fract_lt_one x
  by_cases h : 1 - γ ≤ Int.fract x
  · have hwrap : Int.fract (Int.fract x + γ) = Int.fract x + γ - 1 := by
      rw [← Int.fract_sub_one (Int.fract x + γ)]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [ite_eq_left h, hwrap]
    ring
  · have hnowrap : Int.fract (Int.fract x + γ) = Int.fract x + γ :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [ite_eq_right h, hnowrap]
    ring

/-- The exact centered indicator of the left arc, for every real phase. -/
theorem leftArc_step (x γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (if Int.fract x < γ then (1 : ℝ) else 0) - γ =
      Int.fract (x - γ) - Int.fract x := by
  have heq : Int.fract (Int.fract x - γ) = Int.fract (x - γ) := by
    simpa only [sub_eq_add_neg] using fract_fract_add x (-γ)
  rw [← heq]
  have hx0 := Int.fract_nonneg x
  have hx1 := Int.fract_lt_one x
  by_cases h : Int.fract x < γ
  · have hwrap : Int.fract (Int.fract x - γ) = Int.fract x - γ + 1 := by
      rw [← Int.fract_add_one (Int.fract x - γ)]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [ite_eq_left h, hwrap]
    ring
  · have hnowrap : Int.fract (Int.fract x - γ) = Int.fract x - γ :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [ite_eq_right h, hnowrap]
    ring

private theorem fract_add_fract (x a : ℝ) :
    Int.fract (x + Int.fract a) = Int.fract (x + a) := by
  simpa only [add_comm] using fract_fract_add a x

private theorem fract_sub_fract (x a : ℝ) :
    Int.fract (x - Int.fract a) = Int.fract (x - a) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨⌊a⌋, ?_⟩
  rw [Int.fract]
  ring

/-- Shifting the finite sum by one rotation replaces its first term by its next term. -/
theorem rotationSum_step (β : ℝ) (k : ℕ) (x : ℝ) :
    rotationSum β k (x + β) - rotationSum β k x =
      Int.fract (x + (k : ℝ) * β) - Int.fract x := by
  unfold rotationSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range k,
        (Int.fract (x + ((i + 1 : ℕ) : ℝ) * β) - Int.fract (x + (i : ℝ) * β)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show x + β + (i : ℝ) * β = x + ((i + 1 : ℕ) : ℝ) * β by
        push_cast
        ring]
    _ = _ := by
      simpa only [Nat.cast_zero, zero_mul, add_zero] using
        (Finset.sum_range_sub (fun i => Int.fract (x + (i : ℝ) * β)) k)

private theorem sum_rotationSum_step (β : ℝ) (k m : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range m,
        (Int.fract (x + (i : ℝ) * β + (k : ℝ) * β) -
          Int.fract (x + (i : ℝ) * β))) =
      rotationSum β k (x + (m : ℝ) * β) - rotationSum β k x := by
  calc
    _ = ∑ i ∈ Finset.range m,
        (rotationSum β k (x + ((i + 1 : ℕ) : ℝ) * β) -
          rotationSum β k (x + (i : ℝ) * β)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show x + ((i + 1 : ℕ) : ℝ) * β = x + (i : ℝ) * β + β by
        push_cast
        ring]
      exact (rotationSum_step β k (x + (i : ℝ) * β)).symm
    _ = _ := by
      simpa only [Nat.cast_zero, zero_mul, add_zero] using
        (Finset.sum_range_sub (fun i => rotationSum β k (x + (i : ℝ) * β)) m)

/-- Exact discrepancy on the right arc of length `fract (-k * β)`, including
the empty arc and every initial phase. -/
theorem rightArcVisitCount_sub_expected (β x : ℝ) (k m : ℕ) :
    let γ := Int.fract (-(k : ℝ) * β)
    (rightArcVisitCount β γ x m : ℝ) - (m : ℝ) * γ =
      rotationSum β k (x + (m : ℝ) * β - (k : ℝ) * β) -
        rotationSum β k (x - (k : ℝ) * β) := by
  let γ := Int.fract (-(k : ℝ) * β)
  change (rightArcVisitCount β γ x m : ℝ) - (m : ℝ) * γ = _
  calc
    _ = ∑ i ∈ Finset.range m,
        ((if 1 - γ ≤ Int.fract (x + (i : ℝ) * β) then (1 : ℝ) else 0) - γ) := by
      simp [rightArcVisitCount, Finset.sum_sub_distrib, nsmul_eq_mul]
    _ = ∑ i ∈ Finset.range m,
        (Int.fract ((x - (k : ℝ) * β) + (i : ℝ) * β + (k : ℝ) * β) -
          Int.fract ((x - (k : ℝ) * β) + (i : ℝ) * β)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [rightArc_step _ _ (Int.fract_nonneg _) (Int.fract_lt_one _)]
      rw [fract_add_fract,
        show x - (k : ℝ) * β + (i : ℝ) * β + (k : ℝ) * β = x + (i : ℝ) * β by ring,
        show x + (i : ℝ) * β + -(k : ℝ) * β = x - (k : ℝ) * β + (i : ℝ) * β by ring]
    _ = _ := by
      rw [sum_rotationSum_step,
        show x - (k : ℝ) * β + (m : ℝ) * β = x + (m : ℝ) * β - (k : ℝ) * β by ring]

/-- Exact discrepancy on the left arc of length `fract (-k * β)`. Its two
endpoint sums start at the original phase and the phase after `m` rotations. -/
theorem leftArcVisitCount_sub_expected (β x : ℝ) (k m : ℕ) :
    let γ := Int.fract (-(k : ℝ) * β)
    (leftArcVisitCount β γ x m : ℝ) - (m : ℝ) * γ =
      rotationSum β k (x + (m : ℝ) * β) - rotationSum β k x := by
  let γ := Int.fract (-(k : ℝ) * β)
  change (leftArcVisitCount β γ x m : ℝ) - (m : ℝ) * γ = _
  calc
    _ = ∑ i ∈ Finset.range m,
        ((if Int.fract (x + (i : ℝ) * β) < γ then (1 : ℝ) else 0) - γ) := by
      simp [leftArcVisitCount, Finset.sum_sub_distrib, nsmul_eq_mul]
    _ = ∑ i ∈ Finset.range m,
        (Int.fract (x + (i : ℝ) * β + (k : ℝ) * β) -
          Int.fract (x + (i : ℝ) * β)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [leftArc_step _ _ (Int.fract_nonneg _) (Int.fract_lt_one _)]
      rw [fract_sub_fract,
        show x + (i : ℝ) * β - -(k : ℝ) * β = x + (i : ℝ) * β + (k : ℝ) * β by ring]
    _ = _ := sum_rotationSum_step β k m x

end

end Collatz.FlatCycles.RotationArc
