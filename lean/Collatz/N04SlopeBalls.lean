import Collatz.N04RawCompact
import Collatz.N04WordSignature
import Collatz.ShortcutPairBinary
import Mathlib

/-!
# Exact dyadic-ball transport for the N04 signed slope kernel

The literal slope branches are `B/2` and `(3B-1)/2` on the two-adic field.
This module supplies arithmetic norm and parity identities used to prove
the exact finite-ball escape law. It concerns fresh equal branch averages,
and makes no claim about a prescribed integer selecting its integral branch.
-/

namespace Collatz.N04SlopeBalls

noncomputable section

open Collatz.ShortcutPair
open Collatz.N04RawCompact
open Collatz.N04WordSignature

def slopeStep (B : Padic 2) (b : Bool) : Padic 2 := affineMinusStep b B

def ballIndicator (k : ℕ) (B : Padic 2) : ℝ :=
  if ‖B‖ ≤ (2 : ℝ) ^ k then 1 else 0

lemma norm_three : ‖(3 : Padic 2)‖ = 1 := by
  change ‖((3 : ℕ) : Padic 2)‖ = 1
  exact Padic.norm_natCast_eq_one_iff.mpr (by decide)

lemma norm_two : ‖(2 : Padic 2)‖ = (2 : ℝ)⁻¹ := Padic.norm_p

lemma norm_half (B : Padic 2) : ‖B / 2‖ = 2 * ‖B‖ := by
  rw [norm_div, norm_two, div_inv_eq_mul, mul_comm]

lemma norm_slopeStep_false (B : Padic 2) : ‖slopeStep B false‖ = 2 * ‖B‖ := by
  simpa only [slopeStep, affineMinusStep, Bool.false_eq_true, ite_false] using norm_half B

lemma norm_slopeStep_outside {B : Padic 2} (hB : 1 < ‖B‖) (b : Bool) :
    ‖slopeStep B b‖ = 2 * ‖B‖ := by
  cases b
  · exact norm_slopeStep_false B
  · have hm : ‖(3 : Padic 2) * B‖ = ‖B‖ := by rw [norm_mul, norm_three, one_mul]
    have hn : ‖(3 : Padic 2) * B‖ ≠ ‖(-1 : Padic 2)‖ := by
      rw [hm, norm_neg, norm_one]
      exact ne_of_gt hB
    have hs : ‖(3 : Padic 2) * B - 1‖ = ‖B‖ := by
      rw [sub_eq_add_neg, Padic.add_eq_max_of_ne hn, hm, norm_neg, norm_one,
        max_eq_left (le_of_lt hB)]
    simp only [slopeStep, affineMinusStep, ite_true]
    rw [norm_half, hs]

lemma norm_slopeStep_inside {B : Padic 2} (hB : ‖B‖ ≤ 1) (b : Bool) :
    ‖slopeStep B b‖ ≤ 2 := by
  cases b
  · rw [norm_slopeStep_false]
    linarith
  · have hs : ‖(3 : Padic 2) * B - 1‖ ≤ 1 := by
      calc
        ‖(3 : Padic 2) * B - 1‖ ≤ max ‖(3 : Padic 2) * B‖ ‖(-1 : Padic 2)‖ := by
          simpa only [sub_eq_add_neg] using Padic.nonarchimedean ((3 : Padic 2) * B) (-1)
        _ ≤ 1 := by
          rw [norm_mul, norm_three, one_mul, norm_neg, norm_one]
          exact max_le hB le_rfl
    simp only [slopeStep, affineMinusStep, ite_true]
    rw [norm_half]
    linarith

/-- Each literal branch pulls an outer dyadic ball back to the preceding ball. -/
theorem slopeStep_ball_succ_iff (k : ℕ) (B : Padic 2) (b : Bool) :
    ‖slopeStep B b‖ ≤ (2 : ℝ) ^ (k + 1) ↔ ‖B‖ ≤ (2 : ℝ) ^ k := by
  have hp : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  by_cases hB : ‖B‖ ≤ 1
  · have hleft : ‖slopeStep B b‖ ≤ (2 : ℝ) ^ (k + 1) := by
      have hstep := norm_slopeStep_inside hB b
      rw [pow_succ]
      linarith
    exact iff_of_true hleft (hB.trans hp)
  · rw [norm_slopeStep_outside (lt_of_not_ge hB), pow_succ]
    constructor <;> intro h <;> nlinarith

theorem avg_ball_succ (k : ℕ) (B : Padic 2) :
    Binary.avg slopeStep (ballIndicator (k + 1)) B = ballIndicator k B := by
  simp only [Binary.avg, ballIndicator, slopeStep_ball_succ_iff]
  split_ifs <;> norm_num

lemma norm_odd_coe (x : Z2) (hx : parityP x = true) : ‖(x : Padic 2)‖ = 1 := by
  apply le_antisymm x.2
  apply le_of_not_gt
  intro hlt
  have hlt' : ‖x‖ < 1 := by simpa only [PadicInt.norm_def] using hlt
  have hd : (2 : Z2) ∣ x := (PadicInt.norm_lt_one_iff_dvd x).mp hlt'
  have hzero := (two_dvd_iff_parityHom x).mp hd
  rw [(parityP_true_iff x).mp hx] at hzero
  norm_num at hzero

lemma norm_half_coe_iff (x : Z2) :
    ‖(x : Padic 2) / 2‖ ≤ 1 ↔ parityP x = false := by
  cases hx : parityP x
  · have hd := even_numerator_zero hx
    have hle : ‖(x : Padic 2) / 2‖ ≤ 1 := by
      rw [← coe_halfP_of_dvd hd]
      exact (halfP x).2
    exact iff_of_true hle rfl
  · rw [norm_half, norm_odd_coe x hx]
    simp

lemma parityP_three_mul_sub_one (x : Z2) :
    parityP (3 * x - 1) = !(parityP x) := by
  cases hx : parityP x
  · apply (parityP_true_iff _).mpr
    rw [map_sub, map_mul, (parityP_false_iff x).mp hx, map_ofNat, map_one]
    decide
  · apply (parityP_false_iff _).mpr
    rw [map_sub, map_mul, (parityP_true_iff x).mp hx, map_ofNat, map_one]
    decide

/-- On the unit ball exactly one signed branch remains integral. -/
theorem avg_unit_ball (B : Padic 2) :
    Binary.avg slopeStep (ballIndicator 0) B = ballIndicator 0 B / 2 := by
  by_cases hB : ‖B‖ ≤ 1
  · let x : Z2 := ⟨B, hB⟩
    have h0 : ‖slopeStep B false‖ ≤ 1 ↔ parityP x = false := by
      exact norm_half_coe_iff x
    have hc : (3 * B - 1 : Padic 2) = ((3 * x - 1 : Z2) : Padic 2) := by
      have h3 : ((3 : Z2) : Padic 2) = 3 := map_ofNat PadicInt.Coe.ringHom 3
      push_cast
      rw [h3]
    have h1 : ‖slopeStep B true‖ ≤ 1 ↔ parityP x = true := by
      simp only [slopeStep, affineMinusStep, ite_true, hc, norm_half_coe_iff,
        parityP_three_mul_sub_one]
      cases parityP x <;> decide
    simp only [Binary.avg, ballIndicator, pow_zero, hB, ite_true, h0, h1]
    cases parityP x <;> norm_num
  · have ho : 1 < ‖B‖ := lt_of_not_ge hB
    have h0 : ¬‖slopeStep B false‖ ≤ 1 := by rw [norm_slopeStep_outside ho]; linarith
    have h1 : ¬‖slopeStep B true‖ ≤ 1 := by rw [norm_slopeStep_outside ho]; linarith
    simp only [Binary.avg, ballIndicator, pow_zero, h0, h1, hB, ite_false]
    norm_num

theorem ballIndicator_le_one (k : ℕ) (B : Padic 2) : ballIndicator k B ≤ 1 := by
  unfold ballIndicator
  split_ifs <;> norm_num

/-- Exact survival of the integral slope branch under every finite fair word average. -/
theorem expect_unit_ball (n : ℕ) (B : Padic 2) :
    Binary.expect slopeStep n (ballIndicator 0) B =
      (1 / 2 : ℝ) ^ n * ballIndicator 0 B := by
  induction n generalizing B with
  | zero => simp only [Binary.expect_zero, pow_zero, one_mul]
  | succ n ih =>
      rw [Binary.expect_succ]
      unfold Binary.avg
      rw [ih, ih, pow_succ]
      have hstep := avg_unit_ball B
      unfold Binary.avg at hstep
      linear_combination (1 / 2 : ℝ) ^ n * hstep

theorem expect_ball_prefix (k : ℕ) (B : Padic 2) :
    Binary.expect slopeStep k (ballIndicator k) B = ballIndicator 0 B := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih =>
      have havg : Binary.expect slopeStep 1 (ballIndicator (k + 1)) = ballIndicator k := by
        funext x
        exact avg_ball_succ k x
      calc
        Binary.expect slopeStep (k + 1) (ballIndicator (k + 1)) B =
            Binary.expect slopeStep k
              (Binary.expect slopeStep 1 (ballIndicator (k + 1))) B :=
          Binary.expect_add_time slopeStep k 1 _ B
        _ = Binary.expect slopeStep k (ballIndicator k) B := by rw [havg]
        _ = ballIndicator 0 B := ih B

/-- The complete exact dyadic-ball escape formula, uniformly in every initial slope. -/
theorem expect_ball_after (k m : ℕ) (B : Padic 2) :
    Binary.expect slopeStep (k + m) (ballIndicator k) B =
      (1 / 2 : ℝ) ^ m * ballIndicator 0 B := by
  have hp : Binary.expect slopeStep k (ballIndicator k) = ballIndicator 0 :=
    funext (expect_ball_prefix k)
  calc
    Binary.expect slopeStep (k + m) (ballIndicator k) B =
        Binary.expect slopeStep m (Binary.expect slopeStep k (ballIndicator k)) B := by
      rw [Nat.add_comm k m, Binary.expect_add_time]
    _ = Binary.expect slopeStep m (ballIndicator 0) B := by rw [hp]
    _ = (1 / 2 : ℝ) ^ m * ballIndicator 0 B := expect_unit_ball m B

theorem expect_ball_after_le (k m : ℕ) (B : Padic 2) :
    Binary.expect slopeStep (k + m) (ballIndicator k) B ≤ (1 / 2 : ℝ) ^ m := by
  rw [expect_ball_after]
  exact mul_le_of_le_one_right (by positivity) (ballIndicator_le_one 0 B)

end
end Collatz.N04SlopeBalls
