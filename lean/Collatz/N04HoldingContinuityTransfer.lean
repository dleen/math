import Collatz.N04IntegerHoldingTransfer

/-!
# Exact finite-digit transfer of the literal holding cost

The stopped holding recursion reads finitely many joint digits. A level
outside a fixed dyadic ideal therefore has a positive integer lift with the
same stopped holding cost and the same valuation guard. The integer-source
bound then transfers uniformly in the compact offset and the horizon.
-/

namespace Collatz.N04HoldingContinuityTransfer

noncomputable section

open Collatz.ShortcutPair Collatz.ShortcutPair.Valuation Collatz.N04RawCompact
open Collatz.N04OddHolding Collatz.N04IntegerHoldingTransfer

/-- The literal finite-horizon cost is nonnegative at every compact state. -/
theorem holdingCost_nonneg (n : ℕ) (z : RawState) : 0 ≤ holdingCost n z := by
  induction n generalizing z with
  | zero => exact le_refl 0
  | succ n ih =>
    cases hp : parityP z.2
    · have h0 := ih (raw0 z)
      have h1 := ih (raw1 z)
      simp only [holdingCost, hp, Bool.false_eq_true, ite_false]
      linarith
    · simp only [holdingCost, hp, ite_true, le_refl]

/-- Adding one allowed raw step cannot decrease the stopped holding cost. -/
theorem holdingCost_le_succ (n : ℕ) (z : RawState) :
    holdingCost n z ≤ holdingCost (n + 1) z := by
  induction n generalizing z with
  | zero => exact holdingCost_nonneg 1 z
  | succ n ih =>
    cases hp : parityP z.2
    · have h0 := ih (raw0 z)
      have h1 := ih (raw1 z)
      rw [holdingCost, holdingCost]
      simp only [hp, Bool.false_eq_true, ite_false]
      linarith
    · simp only [holdingCost, hp, ite_true, le_refl]

/-- The increasing horizons can be used to define the actual holding mean. -/
theorem holdingCost_mono (z : RawState) : Monotone (fun n => holdingCost n z) :=
  monotone_nat_of_le_succ (fun n => holdingCost_le_succ n z)

/-- Equality of one offset digit is equality of the literal parity selector. -/
theorem parityP_eq_of_jointResidue_eq {z z' : RawState}
    (h : jointResidue 1 z = jointResidue 1 z') : parityP z.2 = parityP z'.2 := by
  have hd := congrArg Prod.snd h
  change dyadicResidue 1 z.2 = dyadicResidue 1 z'.2 at hd
  rw [residue_one_eq_parity] at hd
  simp only [parityP, hd]

/-- The actual horizon-n recursion factors through n+1 joint input digits. -/
theorem holdingCost_jointPrecision (n : ℕ) :
    ∀ z z' : RawState, jointResidue (n + 1) z = jointResidue (n + 1) z' →
      holdingCost n z = holdingCost n z' := by
  induction n with
  | zero => intro z z' _; rfl
  | succ n ih =>
    intro z z' h
    have hp := parityP_eq_of_jointResidue_eq
      (jointResidue_refine (by omega : 1 ≤ n + 1 + 1) h)
    have h0 := ih _ _ (jointResidue_rawStep (n + 1) false h)
    have h1 := ih _ _ (jointResidue_rawStep (n + 1) true h)
    simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at h0 h1
    simp only [holdingCost, hp, h0, h1]

/-- A strict integer valuation guard sharpens the uniform source bound. -/
theorem holdingCost_integer_guard_le (n r j : ℕ) (D : ℤ)
    (hj : 0 < j) (hguard : ¬(2 : ℕ) ^ r ∣ j) :
    holdingCost n ((j : Z2), (D : Z2)) ≤ (r : ℝ) + 2 := by
  have hv : padicValNat 2 j < r := by
    by_contra hle
    have hdvd : 2 ^ padicValNat 2 j ∣ j :=
      ⟨Nat.divMaxPow j 2, by rw [Nat.mul_comm]; exact (Nat.divMaxPow_mul_pow_padicValNat 2 j).symm⟩
    exact hguard ((Nat.pow_dvd_pow 2 (by omega : r ≤ padicValNat 2 j)).trans hdvd)
  have he := levelExponent_le hj
  have her : (levelExponent j : ℝ) + 1 ≤ (r : ℝ) + 2 := by
    have hn : levelExponent j + 1 ≤ r + 2 := by omega
    exact_mod_cast hn
  exact (holdingCost_integer_uniform n j D hj).trans her

/-- All compact offsets and all horizons obey the strict finite-level guard. -/
theorem holdingCost_compact_guard_le (n r : ℕ) (s D : Z2)
    (hs : ¬(2 : Z2) ^ r ∣ s) : holdingCost n (s, D) ≤ (r : ℝ) + 2 := by
  let q : ℕ := max r (n + 1)
  let a : ResiduePair q := jointResidue q (s, D)
  let j : ℕ := a.1.val
  let d : ℤ := a.2.val
  have hlift : jointResidue q ((j : Z2), (d : Z2)) = jointResidue q (s, D) := by
    simpa only [jointLift, Int.cast_natCast, j, d, a] using jointResidue_jointLift q a
  have hlevel : dyadicResidue r (j : Z2) = dyadicResidue r s := by
    exact congrArg Prod.fst (jointResidue_refine (Nat.le_max_left _ _) hlift)
  have hguard : ¬(2 : ℕ) ^ r ∣ j := by
    intro hj
    have hjp : (2 : Z2) ^ r ∣ (j : Z2) := by
      rcases hj with ⟨k, hk⟩
      refine ⟨(k : Z2), ?_⟩
      exact_mod_cast hk
    have hjzero := (dyadicResidue_eq_iff_dvd r (j : Z2) 0).mpr
      (by simpa only [sub_zero] using hjp)
    have hszero : dyadicResidue r s = dyadicResidue r 0 := by
      rw [← hlevel]
      exact hjzero
    have hdiv := (dyadicResidue_eq_iff_dvd r s 0).mp hszero
    exact hs (by simpa only [sub_zero] using hdiv)
  have hj : 0 < j := by
    by_contra hn
    have hz : j = 0 := by omega
    exact hguard (by simp only [hz, dvd_zero])
  have hcost : holdingCost n ((j : Z2), (d : Z2)) = holdingCost n (s, D) :=
    holdingCost_jointPrecision n _ _
      (jointResidue_refine (Nat.le_max_right _ _) hlift)
  rw [← hcost]
  exact holdingCost_integer_guard_le n r j d hj hguard

/-- In the non-strict valuation convention v₂(s)≤r, the bound is r+3. -/
theorem holdingCost_compact_valuation_le (n r : ℕ) (s D : Z2)
    (hs : ¬(2 : Z2) ^ (r + 1) ∣ s) : holdingCost n (s, D) ≤ (r : ℝ) + 3 := by
  have h := holdingCost_compact_guard_le n (r + 1) s D hs
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
    show (1 : ℝ) + 2 = 3 by norm_num] using h

end
end Collatz.N04HoldingContinuityTransfer
