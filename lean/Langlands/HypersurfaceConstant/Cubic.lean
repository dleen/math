import Langlands.HypersurfaceConstant.Bounds

namespace Langlands.HypersurfaceConstant

open Finset
open scoped BigOperators

theorem cubic_coefficient (n k : ℕ) :
    (jacobian n 2).coeff k = (n.choose k : ℤ) := by
  rw [jacobian, sum_range_succ, sum_range_succ, sum_range_zero]
  simp only [pow_zero, pow_one, zero_add]
  rw [add_comm]
  simpa using Polynomial.coeff_X_add_C_pow (1 : ℤ) n k

/-- The binomial row of a cubic. Keep exactly the indices with doubled weight
`(n - 2*k)/3` integral. -/
def cubicRows (n : ℕ) : ℕ → ℕ → ℕ → List (ℤ × ℕ)
  | 0, _, _ => []
  | remaining + 1, k, c =>
    let w : ℤ := n - 2 * (k : ℤ)
    let tail := cubicRows n remaining (k + 1) (c * (n - k) / (k + 1))
    if w % 3 = 0 then (w / 3, c) :: tail else tail

def cubicBins (n : ℕ) := cubicRows n (n+1) 0 1

private theorem cubic_row_entries (n remaining k : ℕ) :
    cubicRows n remaining k (n.choose k) =
      ((List.range' k remaining).filterMap fun (j : ℕ) =>
        let w : ℤ := n - 2 * (j : ℤ)
        if w % 3 = 0 then some (w / 3, n.choose j) else none) := by
  induction remaining generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [cubicRows, List.range'_succ, List.filterMap_cons,
      ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _), ih]
    split <;> simp_all

theorem cubic_bins_exact (n : ℕ) :
    cubicBins n = ((List.range' 0 (n + 1)).filterMap fun (j : ℕ) =>
      let w : ℤ := n - 2 * (j : ℤ)
      if w % 3 = 0 then some (w / 3, n.choose j) else none) := by
  rw [← cubic_row_entries, Nat.choose_zero_right, cubicBins]

def cubicRank (n : ℕ) : ℕ := ((cubicBins n).map Prod.snd).sum

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cubic_rank_controls :
    cubicRank 2577 = primitiveRank 2577 3 ∧ cubicRank 2250 = primitiveRank 2250 3 := by
  decide +kernel

def tensorBins (bins : List (ℤ × ℕ)) : List (ℤ × ℕ) :=
  bins.flatMap fun (i,a) => bins.map fun (j,b) => (i - j, a * b)

private theorem tensor_rows_rank (a : ℕ) (i : ℤ) (ys : List (ℤ × ℕ)) :
    ((ys.map fun (j,b) => (i-j,a*b)).map Prod.snd).sum = a * (ys.map Prod.snd).sum := by
  induction ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨j,b⟩ := x
    simp only [List.map_cons, List.sum_cons, mul_add]
    rw [ih]

theorem tensor_bins_rank (bins : List (ℤ × ℕ)) :
    ((tensorBins bins).map Prod.snd).sum = ((bins.map Prod.snd).sum)^2 := by
  have h (xs : List (ℤ × ℕ)) :
      ((xs.flatMap (fun (i,a) => bins.map fun (j,b) => (i-j,a*b))).map Prod.snd).sum =
        (xs.map Prod.snd).sum * (bins.map Prod.snd).sum := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      obtain ⟨i,a⟩ := p
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, add_mul]
      rw [tensor_rows_rank, ih]
  simpa [tensorBins, pow_two] using h bins

def cubicPole (n : ℕ) : ℕ :=
  ((cubicBins n).filterMap fun (i,a) =>
    if 0 ≤ i ∧ (if n % 2 = 0 then i = 0 ∨ 22 ≤ i else 11 ≤ i ∧ i ≠ 13)
    then some (a^2) else none).sum

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cubic_pole_controls :
    10 ^ 10 * cubicPole 2577 < 54826318 * (cubicRank 2577)^2 ∧
    10 ^ 10 * cubicPole 2250 < 36167611 * (cubicRank 2250)^2 := by
  decide +kernel

noncomputable section

attribute [irreducible] cubicRank cubicPole

@[irreducible] def meanJ (w : Window) (bins : List (ℤ × ℕ)) (rank : ℕ) (omitZero : Bool) : ℝ :=
  ((bins.filter fun (i, _) => !omitZero || i != 0).map fun (i,a) =>
    (a : ℝ) * J w |(i : ℝ)|).sum / rank

@[irreducible] def cubicStandard (n : ℕ) (k : Schedule) : ℝ :=
  meanJ k.window (cubicBins n) (cubicRank n) true

@[irreducible] def cubicTensor (n : ℕ) : ℝ :=
  meanJ tensorWindow (tensorBins (cubicBins n)) ((cubicRank n)^2) false

def cubicRemoved (n : ℕ) : ℝ :=
  ((cubicBins n).filter fun (i,_) => i == 0).map (fun (_,a) => (a : ℝ)) |>.sum

@[irreducible] def cubicDeficit (n : ℕ) (k : Schedule) : ℝ :=
  cubicStandard n k - cubicRemoved n / cubicRank n * charge k.window

@[irreducible] def cubicPoleRatio (n : ℕ) : ℝ := (cubicPole n : ℝ) / (cubicRank n : ℝ)^2

@[irreducible] def cubicMargin (n : ℕ) (k : Schedule) : ℝ :=
  cubicTensor n + (cubicDeficit n k)^2 / jointDenominator k.window -
    poleFactor * cubicPoleRatio n

/-- Ball enclosures for the direct finite sums in `check_tensor.py`. -/
structure CubicEnclosure (n : ℕ) (k : Schedule)
    (e tLower tUpper deficit den lowerF lowerU lowerP : ℤ) : Prop where
  standard : endpoint e ≤ cubicStandard n k
  tensorLo : endpoint tLower ≤ cubicTensor n
  tensorHi : cubicTensor n ≤ endpoint tUpper
  deficitLower : endpoint deficit ≤ cubicDeficit n k
  denominator_pos : 0 < jointDenominator k.window
  denominatorUpper : jointDenominator k.window ≤ endpoint den
  gaussianStandardUpper : standardLower k.window k.even ((n : ℝ) / 9) ((n : ℝ) / 9) ≤ endpoint lowerF
  gaussianTensorUpper : tensorLower ((n : ℝ) / 9) ((n : ℝ) / 9) ≤ endpoint lowerU
  gaussianPoleLower : endpoint lowerP ≤ poleUpper k.even ((n : ℝ) / 9) ((n : ℝ) / 9)

private theorem cubic_margin_from_endpoints {n : ℕ} {k : Schedule}
    {t d b p a m : ℝ} (ht : t ≤ cubicTensor n) (hd : d ≤ cubicDeficit n k) (hpos : 0 ≤ d)
    (hb : 0 < jointDenominator k.window) (hden : jointDenominator k.window ≤ b)
    (ha : poleFactor ≤ a) (hap : 0 ≤ a) (hp : cubicPoleRatio n ≤ p)
    (hpp : 0 ≤ cubicPoleRatio n) (hm : m < t + d ^ 2 / b - a * p) :
    m < cubicMargin n k := by
  have hpow : d^2 ≤ (cubicDeficit n k)^2 := by gcongr
  have hdiv := (div_le_div_of_nonneg_left (sq_nonneg d) hb hden).trans
    (div_le_div_of_nonneg_right hpow hb.le)
  have hmul := mul_le_mul ha hp hpp hap
  unfold cubicMargin
  linarith

private theorem cubicPoleRatio_le {n p : ℕ} (hpos : 0 < cubicRank n)
    (h : 10^10 * cubicPole n < p * (cubicRank n)^2) : cubicPoleRatio n < endpoint p := by
  have hpos' : (0 : ℝ) < cubicRank n := by exact_mod_cast hpos
  have h' : (10 : ℝ)^10 * cubicPole n < p * (cubicRank n : ℝ)^2 := by exact_mod_cast h
  have h₁ : (cubicPole n : ℝ) < endpoint p * (cubicRank n : ℝ)^2 := by
    unfold endpoint
    push_cast
    nlinarith
  unfold cubicPoleRatio
  exact (div_lt_iff₀ (sq_pos_of_pos hpos')).2 h₁

private theorem cubic_rank_positive_odd : 0 < cubicRank 2577 := by
  rw [cubic_rank_controls.1]
  decide +kernel

private theorem cubic_rank_positive_even : 0 < cubicRank 2250 := by
  rw [cubic_rank_controls.2]
  decide +kernel

theorem cubic_control_2577
    (h : CubicEnclosure 2577 .oddTensorEnd 556611846 (-638475320) (-638475311)
      556611846 257731812 555870394 (-641847065) 57155720)
    (hf : poleFactor ≤ endpoint 95444486353) :
    standardLower Schedule.oddTensorEnd.window false (859 / 3) (859 / 3) <
      cubicStandard 2577 .oddTensorEnd ∧
    tensorLower (859 / 3) (859 / 3) < cubicTensor 2577 ∧
    cubicPoleRatio 2577 < poleUpper false (859 / 3) (859 / 3) ∧
    -(63848 / 10^6) < cubicTensor 2577 ∧ cubicTensor 2577 < -(63847 / 10^6) ∧
    403 / 10^5 < cubicMargin 2577 .oddTensorEnd := by
  have hp := cubicPoleRatio_le cubic_rank_positive_odd cubic_pole_controls.1
  have hr : (2577 : ℝ) / 9 = 859 / 3 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by simpa [hr, Schedule.even] using h.gaussianStandardUpper :
      standardLower Schedule.oddTensorEnd.window false (859 / 3) (859 / 3) ≤ _).trans_lt
      ((show endpoint 555870394 < endpoint 556611846 by norm_num [endpoint]).trans_le h.standard)
  · exact (by simpa [hr] using h.gaussianTensorUpper :
      tensorLower (859 / 3) (859 / 3) ≤ _).trans_lt
      ((show endpoint (-641847065) < endpoint (-638475320) by norm_num [endpoint]).trans_le h.tensorLo)
  · exact hp.trans ((show endpoint 54826318 < endpoint 57155720 by norm_num [endpoint]).trans_le
      (by simpa [hr, Schedule.even] using h.gaussianPoleLower))
  · exact (show -(63848 / 10^6 : ℝ) < endpoint (-638475320) by norm_num [endpoint]).trans_le h.tensorLo
  · exact h.tensorHi.trans_lt (by norm_num [endpoint])
  · exact cubic_margin_from_endpoints h.tensorLo h.deficitLower (by norm_num [endpoint])
      h.denominator_pos h.denominatorUpper hf (by norm_num [endpoint]) hp.le
      (by unfold cubicPoleRatio; positivity) (by norm_num [endpoint])

theorem cubic_control_2250
    (h : CubicEnclosure 2250 .evenTensor 480737780 3073376 3073385
      387875829 378979463 479042095 (-792337) 38846733)
    (hf : poleFactor ≤ endpoint 95444486353) :
    standardLower Schedule.evenTensor.window true 250 250 < cubicStandard 2250 .evenTensor ∧
    tensorLower 250 250 < cubicTensor 2250 ∧
    cubicPoleRatio 2250 < poleUpper true 250 250 ∧
    548 / 10^5 < cubicMargin 2250 .evenTensor := by
  have hp := cubicPoleRatio_le cubic_rank_positive_even cubic_pole_controls.2
  have hr : (2250 : ℝ) / 9 = 250 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (by simpa [hr, Schedule.even] using h.gaussianStandardUpper :
      standardLower Schedule.evenTensor.window true 250 250 ≤ _).trans_lt
      ((show endpoint 479042095 < endpoint 480737780 by norm_num [endpoint]).trans_le h.standard)
  · exact (by simpa [hr] using h.gaussianTensorUpper : tensorLower 250 250 ≤ _).trans_lt
      ((show endpoint (-792337) < endpoint 3073376 by norm_num [endpoint]).trans_le h.tensorLo)
  · exact hp.trans ((show endpoint 36167611 < endpoint 38846733 by norm_num [endpoint]).trans_le
      (by simpa [hr, Schedule.even] using h.gaussianPoleLower))
  · exact cubic_margin_from_endpoints h.tensorLo h.deficitLower (by norm_num [endpoint])
      h.denominator_pos h.denominatorUpper hf (by norm_num [endpoint]) hp.le
      (by unfold cubicPoleRatio; positivity) (by norm_num [endpoint])

end

end Langlands.HypersurfaceConstant
