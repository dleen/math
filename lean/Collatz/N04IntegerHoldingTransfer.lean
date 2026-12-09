import Collatz.N04OddHolding

/-!
# Integer-source bound for the literal compact holding recursion

The previously checked integer valuation potential pays each raw even-offset
step. Its bound is independent of the integer offset and of the horizon.
-/

namespace Collatz.N04IntegerHoldingTransfer

noncomputable section

open Collatz.ShortcutPair Collatz.ShortcutPair.Valuation Collatz.N04RawCompact
open Collatz.N04CompactHolding Collatz.N04OddHolding

theorem holdingCost_integer_le (n s : ℕ) (D : ℤ) (hs : 0 < s) :
    holdingCost n ((s : Z2), (D : Z2)) ≤ (holdingBound (levelExponent s) D : ℝ) - 1 := by
  induction n generalizing s D with
  | zero =>
    have he : 0 < levelExponent s := lt_of_lt_of_le Nat.zero_lt_one (levelExponent_pos hs)
    have hpos : (1 : ℝ) ≤ (holdingBound (levelExponent s) D : ℝ) := by
      exact_mod_cast holdingBound_pos he D
    simp only [holdingCost]
    linarith
  | succ n ih =>
    have he : 0 < levelExponent s := lt_of_lt_of_le Nat.zero_lt_one (levelExponent_pos hs)
    by_cases hd : D % 2 = 0
    · have hEven : Even D := Int.even_iff.mpr hd
      have hParity : parityP (D : Z2) = false := by
        rw [parityP_intCast]
        exact parityZ_eq_false hd
      let A : ℤ := 1 - (3 : ℤ) ^ s
      have hAne : A ≠ 0 := levelCoefficient_ne_zero hs
      have hAval : v A = levelExponent s := v_levelCoefficient hs
      have hAEven : Even A := by
        apply even_iff_two_dvd.mpr
        have hdiv : (2 : ℤ) ^ 1 ∣ A :=
          (pow_dvd_iff 1 A).mpr (Or.inr (by rw [hAval]; exact levelExponent_pos hs))
        simpa only [pow_one] using hdiv
      have hBEven : Even (3 * D + A) := (hEven.mul_left 3).add hAEven
      have hc0 : raw0 ((s : Z2), (D : Z2)) =
          ((s : Z2), ((D / 2 : ℤ) : Z2)) := by
        simpa only [halfP_intCast_of_even hEven] using raw0_even (s : Z2) (D : Z2) hParity
      have hnum : 3 * (D : Z2) + 1 - threePow (s : Z2) = ((3 * D + A : ℤ) : Z2) := by
        dsimp [A]
        push_cast
        rw [threePow_natCast]
        ring
      have hc1 : raw1 ((s : Z2), (D : Z2)) =
          ((s : Z2), (((3 * D + A) / 2 : ℤ) : Z2)) := by
        rw [raw1_even (s : Z2) (D : Z2) hParity, hnum, halfP_intCast_of_even hBEven]
      have h0 := ih s (D / 2) hs
      have h1 := ih s ((3 * D + A) / 2) hs
      have hp := holding_inequality he hAne hAval hEven
      have hpR : (holdingBound (levelExponent s) (D / 2) : ℝ) +
          (holdingBound (levelExponent s) ((3 * D + A) / 2) : ℝ) + 2 ≤
            2 * (holdingBound (levelExponent s) D : ℝ) := by exact_mod_cast hp
      simp only [holdingCost, hParity, Bool.false_eq_true, ite_false, hc0, hc1]
      linarith
    · have hParity : parityP (D : Z2) = true := by
        rw [parityP_intCast]
        exact parityZ_eq_true hd
      have hpos : (1 : ℝ) ≤ (holdingBound (levelExponent s) D : ℝ) := by
        exact_mod_cast holdingBound_pos he D
      simp only [holdingCost, hParity, ite_true]
      linarith

theorem holdingCost_integer_uniform (n s : ℕ) (D : ℤ) (hs : 0 < s) :
    holdingCost n ((s : Z2), (D : Z2)) ≤ (levelExponent s : ℝ) + 1 := by
  have h := holdingCost_integer_le n s D hs
  have hb : (holdingBound (levelExponent s) D : ℝ) ≤ (levelExponent s : ℝ) + 2 := by
    exact_mod_cast holdingBound_le (levelExponent s) D
  linarith

end
end Collatz.N04IntegerHoldingTransfer
