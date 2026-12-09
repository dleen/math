import DleenMath.NegativeHaarDrift.SharpOdd
import Collatz.F3Twin.Renormalization

/-! # The sharp ternary specialization of the odd-prime rate theorem -/
namespace DleenMath.NegativeHaarDrift
open Polynomial Finset
open scoped Classical

theorem twoOrder_three : twoOrder 3 = 2 := by
  change orderOf (2 : ZMod 3) = 2
  apply (orderOf_eq_iff (by decide : 0 < 2)).mpr
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  have he : m = 1 := by omega
  subst m
  decide

theorem residueSum_three : residueSum 3 = 3 := by
  norm_num [residueSum, twoOrder_three, Finset.sum_range_succ]

theorem alpha_three : alpha 3 = (1 / 2 : ℝ) := by norm_num [alpha, residueSum_three, twoOrder_three]

theorem sharpIntercept_three : sharpIntercept 3 (by decide) = (3 / 2 : ℝ) := by
  have h0 : phaseIntercept 3 0 = -(3 / 2 : ℝ) := by
    norm_num [phaseIntercept, phaseDebt, meanClimbs, residueSum_three, alpha_three]
  have h1 : phaseIntercept 3 1 = -(3 / 2 : ℝ) := by
    norm_num [phaseIntercept, phaseDebt, meanClimbs, residueSum_three, alpha_three, twoOrder_three, Finset.sum_range_succ]
  have hset : (range 2).image (phaseIntercept 3) = {-(3 / 2 : ℝ)} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      interval_cases j <;> simp [h0, h1]
    · intro hx
      exact ⟨0, by decide, by rw [h0, hx]⟩
  unfold sharpIntercept
  simp only [twoOrder_three, hset, Finset.min'_singleton]
  norm_num

/-- The sharp lower bound in Theorem `rate` at characteristic three. -/
theorem ternary_linear_degree_bound (n : ℕ) :
    (n : ℝ) / 2 + 3 / 2 ≤
      (((T (1 : ZMod 3) (-1))^[n] (1 + X ^ 2 - X ^ 3)).natDegree : ℝ) := by
  have hh := odd_prime_sharp_bound 3 (by decide) (1 : ZMod 3) (μ := -1) (by simp) n
  have hs : (C (1 : ZMod 3) + (1 - X) * X ^ 2 : (ZMod 3)[X]) = 1 + X ^ 2 - X ^ 3 := by
    rw [C_1]
    ring
  rw [hs, alpha_three, sharpIntercept_three] at hh
  nlinarith

namespace TernaryRateReplay
open Collatz.F3Twin (ofList addL)

def step : List (ZMod 3) → List (ZMod 3)
  | [] => []
  | c :: l => addL [c] (if c = 1 then addL l (0 :: 0 :: l.map Neg.neg) else l)

theorem ofList_neg (l : List (ZMod 3)) : ofList (l.map Neg.neg) = -ofList l := by
  induction l with
  | nil => simp [ofList]
  | cons a l ih => simp only [List.map_cons, ofList, C_neg, ih]; ring

theorem T_ofList (l : List (ZMod 3)) : T (1 : ZMod 3) (-1) (ofList l) = ofList (step l) := by
  cases l with
  | nil => simp [T, ofList, step]
  | cons c l =>
    have hcoeff : (ofList (c :: l)).coeff 0 = c := by simp [Collatz.F3Twin.coeff_zero_ofList]
    have hd : divX (ofList (c :: l)) = ofList l := by simp [ofList, divX_add]
    simp only [T, hcoeff, hd, step, Collatz.F3Twin.ofList_addL]
    by_cases hc : c = 1 <;> simp [hc, Collatz.F3Twin.ofList_addL, ofList_neg, ofList] <;> ring

theorem T_iterate_ofList (n : ℕ) (l : List (ZMod 3)) :
    (T (1 : ZMod 3) (-1))^[n] (ofList l) = ofList (step^[n] l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, T_ofList, ih, Function.iterate_succ_apply]

theorem seed : ofList [1, 0, 1, 2] = (1 + X ^ 2 - X ^ 3 : (ZMod 3)[X]) := by
  simp only [ofList, C_0, C_1, C_ofNat, mul_zero, add_zero, zero_add]
  linear_combination X ^ 3 * Collatz.F3Twin.three_eq_zero

theorem step_5 : step^[5] [1, 0, 1, 2] = [1, 0, 0, 2, 1] := by decide

theorem degree_5 : (((T (1 : ZMod 3) (-1))^[5] (1 + X ^ 2 - X ^ 3)).natDegree) = 4 := by
  rw [← seed, T_iterate_ofList, step_5]
  simp only [ofList, C_0, C_1, C_ofNat, mul_zero, add_zero, zero_add]
  compute_degree!

theorem step_9 : step^[9] [1, 0, 1, 2] = [1, 0, 0, 0, 0, 1, 2] := by decide

theorem degree_9 : (((T (1 : ZMod 3) (-1))^[9] (1 + X ^ 2 - X ^ 3)).natDegree) = 6 := by
  rw [← seed, T_iterate_ofList, step_9]
  simp only [ofList, C_0, C_1, C_ofNat, mul_zero, add_zero, zero_add]
  compute_degree!

end TernaryRateReplay

end DleenMath.NegativeHaarDrift
