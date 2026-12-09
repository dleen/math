import Collatz.N04DepartureCountControl
import Collatz.N04DeparturePayloads
import Collatz.ShortcutPairAbsorption

/-!
# Raw-time departure and boundary-reward moment suppliers

The artificial discount applies to the number of all departures, including
departures inside compact trial words. It is independent of physical-time
discounts. Compact absorbing words supply a linear count-discount bound;
finite polynomial continuity at zero then supplies a mean-count bound.
The boundary reward telescope pays coasts and second count moments.
-/

namespace Collatz.N04DepartureMoments

noncomputable section

open Set Filter MeasureTheory
open Collatz.ShortcutPair Collatz.ShortcutPair.Absorption
open Collatz.N04DepartureLawTransfer Collatz.N04AEDepartureLawTransfer
open Collatz.N04ClockMartingale Collatz.N04StoppedHoldingMoments
open scoped Topology BigOperators Classical

def departureReward (p : State) : ℝ := (canonicalDeparture p : ℝ)

theorem departureReward_nonneg (p : State) : 0 ≤ departureReward p := Nat.cast_nonneg _

theorem departureReward_zero_or_one (p : State) :
    departureReward p = 0 ∨ departureReward p = 1 := by
  unfold departureReward canonicalDeparture
  split_ifs <;> simp

theorem departureReward_positive_level (p : State) (hp : 0 < p.level) : departureReward p = 0 := by
  simp [departureReward, canonicalDeparture, ne_of_gt hp]

theorem departureReward_odd_boundary (D : ℤ) (hD : D % 2 ≠ 0) : departureReward ⟨0, D⟩ = 1 := by
  simp [departureReward, canonicalDeparture, hD]

@[simp] theorem departureReward_absorbed : departureReward absorbed = 0 := by
  simp [departureReward, canonicalDeparture, absorbed]

/-- Scaled count-discount polynomial; at c=0 it becomes the finite mean. -/
def scaledCountDiscount (c : ℝ) : ℕ → State → ℝ
  | 0, _ => 0
  | n + 1, p => departureReward p + (1 - c * departureReward p) *
      Binary.avg advance (scaledCountDiscount c n) p

def countDiscount (c : ℝ) (n : ℕ) (p : State) : ℝ := c * scaledCountDiscount c n p
def meanCount (n : ℕ) (p : State) : ℝ := scaledCountDiscount 0 n p

theorem countDiscount_succ (c : ℝ) (n : ℕ) (p : State) :
    countDiscount c (n + 1) p = c * departureReward p +
      (1 - c * departureReward p) * Binary.avg advance (countDiscount c n) p := by
  change c * (departureReward p + (1 - c * departureReward p) *
    ((scaledCountDiscount c n (advance p false) + scaledCountDiscount c n (advance p true)) / 2)) =
      c * departureReward p + (1 - c * departureReward p) *
        ((c * scaledCountDiscount c n (advance p false) + c * scaledCountDiscount c n (advance p true)) / 2)
  ring

theorem countDiscount_bounds {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) (p : State) :
    0 ≤ countDiscount c n p ∧ countDiscount c n p ≤ 1 := by
  induction n generalizing p with
  | zero => simp [countDiscount, scaledCountDiscount]
  | succ n ih =>
    have hf := ih (advance p false)
    have ht := ih (advance p true)
    rw [countDiscount_succ]
    rcases departureReward_zero_or_one p with he | he
    · rw [he]
      dsimp [Binary.avg]
      constructor <;> nlinarith
    · rw [he]
      dsimp [Binary.avg]
      constructor <;> nlinarith

theorem countDiscount_mono {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) (p : State) :
    countDiscount c n p ≤ countDiscount c (n + 1) p := by
  induction n generalizing p with
  | zero => simpa [countDiscount, scaledCountDiscount] using (countDiscount_bounds hc0 hc1 1 p).1
  | succ n ih =>
    rw [countDiscount_succ, countDiscount_succ]
    have ha := Binary.avg_mono advance (fun q => ih q) p
    have he : 0 ≤ 1 - c * departureReward p := by
      rcases departureReward_zero_or_one p with h | h <;> rw [h] <;> nlinarith
    exact add_le_add_right (mul_le_mul_of_nonneg_left ha he) _

theorem countDiscount_absorbed (c : ℝ) (n : ℕ) : countDiscount c n absorbed = 0 := by
  induction n with
  | zero => simp [countDiscount, scaledCountDiscount]
  | succ n ih => simp [countDiscount_succ, Binary.avg, ih]

theorem countDiscount_subsolution {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) :
    IsSubsolution c (countDiscount c n) := by
  refine ⟨fun p => (countDiscount_bounds hc0 hc1 n p).1,
    fun p => (countDiscount_bounds hc0 hc1 n p).2, countDiscount_absorbed c n, ?_⟩
  intro p
  have h := countDiscount_mono hc0 hc1 n p
  rw [countDiscount_succ] at h
  have havg := Binary.avg_nonneg advance (fun q => (countDiscount_bounds hc0 hc1 n q).1) p
  have havg1 : Binary.avg advance (countDiscount c n) p ≤ 1 := by
    simpa only [Binary.avg_const] using
      Binary.avg_mono advance (fun q => (countDiscount_bounds hc0 hc1 n q).2) p
  rcases departureReward_zero_or_one p with he | he <;> rw [he] at h <;> nlinarith

theorem countDiscount_no_departure {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (n : ℕ) (p : State) (he : departureReward p = 0) :
    countDiscount c n p ≤ Binary.avg advance (countDiscount c n) p := by
  have h := countDiscount_mono hc0 hc1 n p
  rw [countDiscount_succ, he] at h
  simpa using h

/-- Count subsolutions carry the stronger no-reward inequality away from
odd boundary departures. The existing compact slope is reused. -/
structure CountSubsolution (c : ℝ) (u : State → ℝ) : Prop where
  bounded : IsSubsolution c u
  no_departure : ∀ p, departureReward p = 0 → u p ≤ Binary.avg advance u p

theorem countDiscount_isCountSubsolution {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) :
    CountSubsolution c (countDiscount c n) :=
  ⟨countDiscount_subsolution hc0 hc1 n, countDiscount_no_departure hc0 hc1 n⟩

theorem global_count_comparison {c : ℝ} {u : State → ℝ}
    (hu : CountSubsolution c u) (p : State) :
    u p ≤ compactMaximum u + boundarySlope u * ReturnMoment.returnMoment p := by
  apply N04DepartureCountControl.positive_no_cost_majorant u _ _
    (compactMaximum_nonneg hu.bounded) (boundarySlope_nonneg hu.bounded) hu.bounded.le_one
    (fun q hq => hu.no_departure q (departureReward_positive_level q hq))
  intro D
  exact boundary_bound hu.bounded D

theorem odd_count_boundary {c : ℝ} {u : State → ℝ} (hc : 0 ≤ c)
    (hu : CountSubsolution c u) (D : ℤ) (hD : D % 2 ≠ 0) :
    u ⟨0, D⟩ - compactMaximum u ≤ c + boundarySlope u *
      ((2 / 3 : ℝ) * boundaryMoment D + 34401) := by
  have hs := hu.bounded.undiscounted hc ⟨0, D⟩
  have hf := global_count_comparison hu (advance ⟨0, D⟩ false)
  have ht := global_count_comparison hu (advance ⟨0, D⟩ true)
  have hm := ReturnMoment.returnMoment_mean_odd_boundary D hD
  have hb := mul_le_mul_of_nonneg_left hm (boundarySlope_nonneg hu.bounded)
  dsimp [Binary.avg, boundaryMoment] at hs ⊢
  nlinarith

/-- The even-boundary row is included in the supremum. Its existing
99/100 coast contraction gives a safe 199/200 slope contraction. -/
theorem count_quotient_contraction {c : ℝ} {u : State → ℝ} (hc : 0 ≤ c)
    (hu : CountSubsolution c u) (D : ℤ) :
    boundaryQuotient u D ≤ c + (199 / 200 : ℝ) * boundarySlope u := by
  have hB := boundarySlope_nonneg hu.bounded
  have hR : 0 ≤ c + (199 / 200 : ℝ) * boundarySlope u := by positivity
  by_cases hD : D ∈ compactOffsets
  · have hm := le_compactMaximum u hD
    simpa [boundaryQuotient, max_eq_left (sub_nonpos.mpr hm)] using hR
  · have hV : 206406 < boundaryMoment D := by
      have hh := mt (mem_compactOffsets_iff D).mpr hD
      linarith
    have hV1 : 1 ≤ boundaryMoment D := by linarith
    have hcV := mul_le_mul_of_nonneg_left hV1 hc
    apply (div_le_iff₀ (by linarith : 0 < boundaryMoment D)).2
    apply max_le
    · exact mul_nonneg hR (boundaryMoment_nonneg D)
    · by_cases he : D % 2 = 0
      · have hs := even_boundary_step hc hu.bounded D he
        have hm : (99 / 100 : ℝ) * boundaryMoment D + 1 ≤
            (199 / 200 : ℝ) * boundaryMoment D := by linarith
        have hb := mul_le_mul_of_nonneg_left hm hB
        nlinarith
      · have hs := odd_count_boundary hc hu D he
        have hm : (2 / 3 : ℝ) * boundaryMoment D + 34401 ≤
            (199 / 200 : ℝ) * boundaryMoment D := by linarith
        have hb := mul_le_mul_of_nonneg_left hm hB
        nlinarith

theorem count_boundarySlope_le {c : ℝ} {u : State → ℝ} (hc : 0 ≤ c)
    (hu : CountSubsolution c u) : boundarySlope u ≤ 200 * c := by
  have hh : boundarySlope u ≤ c + (199 / 200 : ℝ) * boundarySlope u := by
    apply csSup_le (Set.range_nonempty _)
    rintro x ⟨D, rfl⟩
    exact count_quotient_contraction hc hu D
  linarith

def countGrowth (p : State) : ℝ := 200 * ReturnMoment.returnMoment p
def meanMajorant (p : State) : ℝ := compactCoefficient + countGrowth p

theorem countGrowth_nonneg (p : State) : 0 ≤ countGrowth p := by
  have h := ReturnMoment.returnMoment_nonneg p
  unfold countGrowth
  positivity

theorem countGrowth_le_growth (p : State) : countGrowth p ≤ growth p := by
  have hf := ReturnMoment.returnMoment_nonneg p
  have hs : (0 : ℝ) ≤ p.level := Nat.cast_nonneg _
  unfold countGrowth growth
  nlinarith

theorem count_global_growth {c : ℝ} {u : State → ℝ} (hc : 0 ≤ c)
    (hu : CountSubsolution c u) (p : State) : u p ≤ compactMaximum u + c * countGrowth p := by
  have h := global_count_comparison hu p
  have hb := mul_le_mul_of_nonneg_right (count_boundarySlope_le hc hu)
    (ReturnMoment.returnMoment_nonneg p)
  unfold countGrowth
  nlinarith

theorem count_compactMaximum_le {c : ℝ} {u : State → ℝ} (hc : 0 ≤ c)
    (hu : CountSubsolution c u) : compactMaximum u ≤ c * compactCoefficient := by
  have hpow : 0 ≤ (2 : ℝ) ^ compactLength := by positivity
  have hmem := compactMaximizer_mem u
  have hg : ∀ p, 0 ≤ compactMaximum u + c * countGrowth p - u p :=
    fun p => sub_nonneg.2 (count_global_growth hc hu p)
  have hpath := Binary.path_le_expect advance hg (paddedWord (compactMaximizer u))
    (⟨0, compactMaximizer u⟩ : State)
  rw [paddedWord_absorbs, paddedWord_length hmem, hu.bounded.at_absorbed] at hpath
  simp only [countGrowth, ReturnMoment.returnMoment_absorbed, mul_zero, add_zero,
    sub_zero, Binary.expect_sub, Binary.expect_add, Binary.expect_const,
    Binary.expect_smul] at hpath
  have hi := Binary.subsolution_iterate advance (hu.bounded.undiscounted hc)
    compactLength (⟨0, compactMaximizer u⟩ : State)
  change compactMaximum u ≤ (compactLength : ℝ) * c +
    Binary.expect advance compactLength u ⟨0, compactMaximizer u⟩ at hi
  have him := mul_le_mul_of_nonneg_left hi hpow
  have he := (Binary.expect_mono advance countGrowth_le_growth compactLength
    (⟨0, compactMaximizer u⟩ : State)).trans (expect_le_compactExpectation hmem)
  change Binary.expect advance compactLength
    (fun q => 200 * ReturnMoment.returnMoment q) ⟨0, compactMaximizer u⟩ ≤ compactExpectation at he
  rw [Binary.expect_smul] at he
  have hem := mul_le_mul_of_nonneg_left he (mul_nonneg hpow hc)
  unfold compactCoefficient
  nlinarith only [hpath, him, hem]

theorem countDiscount_le_linear {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) (p : State) :
    countDiscount c n p ≤ c * meanMajorant p := by
  have hu := countDiscount_isCountSubsolution hc0 hc1 n
  have hg := count_global_growth hc0 hu p
  have hm := count_compactMaximum_le hc0 hu
  unfold meanMajorant
  nlinarith

theorem continuous_scaledCountDiscount (n : ℕ) (p : State) :
    Continuous (fun c : ℝ => scaledCountDiscount c n p) := by
  induction n generalizing p with
  | zero => exact continuous_const
  | succ n ih =>
    dsimp [scaledCountDiscount, Binary.avg]
    fun_prop

theorem meanCount_le (n : ℕ) (p : State) : meanCount n p ≤ meanMajorant p := by
  have hc : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlim := (continuous_scaledCountDiscount n p).tendsto 0 |>.comp hc
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro m
  have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
  have hone : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hh := countDiscount_le_linear hpos.le hone n p
  exact (mul_le_mul_iff_right₀ hpos).1 hh

theorem meanCount_succ (n : ℕ) (p : State) :
    meanCount (n + 1) p = departureReward p + Binary.avg advance (meanCount n) p := by
  change scaledCountDiscount 0 (n + 1) p = departureReward p +
    Binary.avg advance (scaledCountDiscount 0 n) p
  rw [scaledCountDiscount]
  simp

theorem meanCount_nonneg (n : ℕ) (p : State) : 0 ≤ meanCount n p := by
  induction n generalizing p with
  | zero => simp [meanCount, scaledCountDiscount]
  | succ n ih =>
    rw [meanCount_succ]
    exact add_nonneg (departureReward_nonneg p) (Binary.avg_nonneg advance ih p)

def boundaryReward (p : State) : ℝ :=
  if p.level = 0 ∧ p.offset ≠ 0 then ReturnMoment.returnMoment p else 0

def coastReward (p : State) : ℝ :=
  if p.level = 0 ∧ p.offset ≠ 0 ∧ p.offset % 2 = 0 then 1 else 0

theorem boundaryReward_at_nonzero (D : ℤ) (hD : D ≠ 0) :
    boundaryReward ⟨0, D⟩ = Real.sqrt |(D : ℝ)| := by
  change (if (0 : ℕ) = 0 ∧ D ≠ 0 then ReturnMoment.returnMoment ⟨0, D⟩ else 0) = _
  rw [ite_eq_left ⟨rfl, hD⟩, ReturnMoment.returnMoment_zero_level]

theorem departureReward_eq_one_iff (p : State) :
    departureReward p = 1 ↔ p.level = 0 ∧ p.offset % 2 ≠ 0 := by
  unfold departureReward canonicalDeparture
  split_ifs with h
  · constructor
    · intro _
      exact h
    · intro _
      norm_num
  · constructor
    · intro heq
      norm_num at heq
    · intro hh
      exact (h hh).elim

def rewardCost (reward : State → ℝ) : ℕ → State → ℝ
  | 0, _ => 0
  | n + 1, p => reward p + Binary.avg advance (rewardCost reward n) p

theorem rewardCost_nonneg (reward : State → ℝ) (hr : ∀ p, 0 ≤ reward p) (n : ℕ) (p : State) :
    0 ≤ rewardCost reward n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact add_nonneg (hr p) (Binary.avg_nonneg advance ih p)

theorem boundaryReward_nonneg (p : State) : 0 ≤ boundaryReward p := by
  unfold boundaryReward
  split_ifs
  · exact ReturnMoment.returnMoment_nonneg p
  · exact le_rfl

theorem coastReward_nonneg (p : State) : 0 ≤ coastReward p := by
  unfold coastReward
  split_ifs <;> norm_num

theorem coastReward_le_boundaryReward (p : State) : coastReward p ≤ boundaryReward p := by
  by_cases hs : p.level = 0
  · rcases p with ⟨s, D⟩
    change s = 0 at hs
    subst s
    by_cases hD : D = 0
    · simp [coastReward, boundaryReward, hD]
    · by_cases he : D % 2 = 0
      · simpa [coastReward, boundaryReward, hD, he,
          ReturnMoment.returnMoment_zero_level, boundaryMoment] using boundaryMoment_ge_one hD
      · simp [coastReward, boundaryReward, hD, he]
  · simp [coastReward, boundaryReward, hs]

/-- Exact even-boundary coast contraction, including the absorbed zero. -/
theorem returnMoment_even_boundary_contract (D : ℤ) (hD : D % 2 = 0) :
    Binary.avg advance ReturnMoment.returnMoment ⟨0, D⟩ ≤
      (49 / 50 : ℝ) * boundaryMoment D := by
  let k : ℤ := D / 2
  have hk : 2 * k = D := by dsimp [k]; omega
  have hf := advance_even_false 0 D hD
  have ht := advance_even_true 0 D hD
  have htrue : (3 * D + 1 - (3 : ℤ) ^ 0) / 2 = 3 * k := by norm_num; dsimp [k]; omega
  rw [Binary.avg, hf, ht, htrue, ReturnMoment.returnMoment_zero_level,
    ReturnMoment.returnMoment_zero_level]
  change (Real.sqrt |(k : ℝ)| + Real.sqrt |((3 * k : ℤ) : ℝ)|) / 2 ≤
    (49 / 50 : ℝ) * Real.sqrt |(D : ℝ)|
  have hDreal : (D : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk.symm
  rw [hDreal]
  push_cast
  rw [abs_mul, abs_mul]
  norm_num
  have hthree : Real.sqrt 3 ≤ (7 / 4 : ℝ) := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have htwo : (141 / 100 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hcoef : (1 + Real.sqrt 3) / 2 ≤ (49 / 50 : ℝ) * Real.sqrt 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg |(k : ℝ)|)
  nlinarith only [hmul]

/-- Each even nonzero boundary visit pays its moment; odd departures
may replenish it by the checked affine return constant. -/
theorem boundary_drift (p : State) :
    (1 / 50 : ℝ) * boundaryReward p + Binary.avg advance ReturnMoment.returnMoment p ≤
      ReturnMoment.returnMoment p + 34401 * departureReward p := by
  by_cases hs : p.level = 0
  · rcases p with ⟨s, D⟩
    change s = 0 at hs
    subst s
    by_cases he : D % 2 = 0
    · have hm := returnMoment_even_boundary_contract D he
      have hdep : departureReward ⟨0, D⟩ = 0 := by simp [departureReward, canonicalDeparture, he]
      rw [hdep, mul_zero, add_zero, ReturnMoment.returnMoment_zero_level]
      by_cases hD : D = 0
      · simpa [boundaryReward, hD, boundaryMoment] using hm
      · rw [boundaryReward_at_nonzero D hD]
        dsimp [boundaryMoment] at hm
        nlinarith
    · have hm := ReturnMoment.returnMoment_mean_odd_boundary D he
      have hD : D ≠ 0 := by intro h; simp [h] at he
      rw [departureReward_odd_boundary D he, mul_one, ReturnMoment.returnMoment_zero_level]
      rw [boundaryReward_at_nonzero D hD]
      dsimp [Binary.avg]
      nlinarith [Real.sqrt_nonneg |(D : ℝ)|]
  · have hm := ReturnMoment.returnMoment_superharmonic (Nat.pos_of_ne_zero hs)
    simp only [boundaryReward, hs, false_and, ite_false,
      departureReward_positive_level p (Nat.pos_of_ne_zero hs), mul_zero, add_zero, zero_add]
    exact hm

theorem boundary_telescope (n : ℕ) (p : State) :
    (1 / 50 : ℝ) * rewardCost boundaryReward n p +
      Binary.expect advance n ReturnMoment.returnMoment p ≤
        ReturnMoment.returnMoment p + 34401 * meanCount n p := by
  induction n generalizing p with
  | zero => simp [rewardCost, meanCount, scaledCountDiscount]
  | succ n ih =>
    have hf := ih (advance p false)
    have ht := ih (advance p true)
    have hd := boundary_drift p
    rw [rewardCost, Binary.expect_succ, meanCount_succ]
    dsimp [Binary.avg] at hd ⊢
    nlinarith

def boundaryMajorant (p : State) : ℝ :=
  50 * (ReturnMoment.returnMoment p + 34401 * meanMajorant p)

theorem boundaryCost_le (n : ℕ) (p : State) : rewardCost boundaryReward n p ≤ boundaryMajorant p := by
  have ht := boundary_telescope n p
  have he := Binary.expect_nonneg advance ReturnMoment.returnMoment_nonneg n p
  have hm := meanCount_le n p
  unfold boundaryMajorant
  nlinarith

theorem rewardCost_mono (f g : State → ℝ) (h : ∀ p, f p ≤ g p) (n : ℕ) (p : State) :
    rewardCost f n p ≤ rewardCost g n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    exact add_le_add (h p) (Binary.avg_mono advance ih p)

theorem coastCost_le (n : ℕ) (p : State) : rewardCost coastReward n p ≤ boundaryMajorant p :=
  (rewardCost_mono coastReward boundaryReward coastReward_le_boundaryReward n p).trans
    (boundaryCost_le n p)

def secondCount : ℕ → State → ℝ
  | 0, _ => 0
  | n + 1, p => departureReward p +
      2 * departureReward p * Binary.avg advance (meanCount n) p +
      Binary.avg advance (secondCount n) p

def secondCoefficient : ℝ := 1 + 2 * compactCoefficient + 400 * 34401
def secondMajorant (p : State) : ℝ := secondCoefficient * meanMajorant p + 267 * boundaryMajorant p

theorem second_increment_le (n : ℕ) (p : State) :
    departureReward p + 2 * departureReward p * Binary.avg advance (meanCount n) p ≤
      secondCoefficient * departureReward p + 267 * boundaryReward p := by
  rcases departureReward_zero_or_one p with he | he
  · rw [he]
    simp only [mul_zero, zero_mul, zero_add]
    exact mul_nonneg (by norm_num) (boundaryReward_nonneg p)
  · have hp : p.level = 0 ∧ p.offset % 2 ≠ 0 := (departureReward_eq_one_iff p).1 he
    rcases p with ⟨s, D⟩
    change s = 0 ∧ D % 2 ≠ 0 at hp
    rcases hp with ⟨rfl, hD⟩
    have hD0 : D ≠ 0 := by intro h; simp [h] at hD
    have hf := meanCount_le n (advance ⟨0, D⟩ false)
    have ht := meanCount_le n (advance ⟨0, D⟩ true)
    have hret := ReturnMoment.returnMoment_mean_odd_boundary D hD
    rw [he]
    rw [boundaryReward_at_nonzero D hD0]
    simp only [mul_one]
    dsimp [meanMajorant, countGrowth] at hf ht
    dsimp [secondCoefficient, Binary.avg]
    nlinarith [Real.sqrt_nonneg |(D : ℝ)|]

theorem secondCount_reward_bound (n : ℕ) (p : State) :
    secondCount n p ≤ secondCoefficient * meanCount n p + 267 * rewardCost boundaryReward n p := by
  induction n generalizing p with
  | zero => simp [secondCount, meanCount, scaledCountDiscount, rewardCost]
  | succ n ih =>
    have hf := ih (advance p false)
    have ht := ih (advance p true)
    have hi := second_increment_le n p
    rw [secondCount, meanCount_succ, rewardCost]
    dsimp [Binary.avg] at hi ⊢
    nlinarith

theorem secondCount_le (n : ℕ) (p : State) : secondCount n p ≤ secondMajorant p := by
  have hs := secondCount_reward_bound n p
  have hm := meanCount_le n p
  have hb := boundaryCost_le n p
  have hK : 0 ≤ secondCoefficient := by
    have h := compactCoefficient_nonneg
    unfold secondCoefficient
    positivity
  have hKm := mul_le_mul_of_nonneg_left hm hK
  unfold secondMajorant
  nlinarith

def rewardStep (reward : State → ℝ) (q : State × ℝ) (b : Bool) : State × ℝ :=
  (advance q.1 b, q.2 + reward q.1)

def finiteReward (reward : State → ℝ) (n : ℕ) (p : State) (Z : Tape) : ℝ :=
  (driverRun (rewardStep reward) n (p, 0) Z).2

theorem rewardRun_state (reward : State → ℝ) (n : ℕ) (p : State) (a : ℝ) (Z : Tape) :
    (driverRun (rewardStep reward) n (p, a) Z).1 = driverRun advance n p Z := by
  induction n generalizing p a Z with
  | zero => rfl
  | succ n ih =>
    exact ih (advance p (Z 0)) (a + reward p) (N04StoppedFreshTape.shift 1 Z)

theorem finiteReward_succ (reward : State → ℝ) (n : ℕ) (p : State) (Z : Tape) :
    finiteReward reward (n + 1) p Z = finiteReward reward n p Z +
      reward (driverRun advance n p Z) := by
  unfold finiteReward
  rw [driverRun_succ_end]
  change (driverRun (rewardStep reward) n (p, 0) Z).2 +
    reward (driverRun (rewardStep reward) n (p, 0) Z).1 = _
  rw [rewardRun_state]

theorem finiteReward_eq_sum (reward : State → ℝ) (n : ℕ) (p : State) (Z : Tape) :
    finiteReward reward n p Z = ∑ k ∈ Finset.range n, reward (driverRun advance k p Z) := by
  induction n with
  | zero => simp [finiteReward, driverRun]
  | succ n ih => rw [finiteReward_succ, Finset.sum_range_succ, ih]

theorem measurable_finiteReward (reward : State → ℝ) (n : ℕ) (p : State) :
    Measurable (finiteReward reward n p) :=
  measurable_driverReward (rewardStep reward) n (p, 0) Prod.snd

theorem integrable_finiteReward (reward : State → ℝ) (n : ℕ) (p : State) :
    Integrable (finiteReward reward n p) clockTapeLaw :=
  integrable_driverReward (rewardStep reward) n (p, 0) Prod.snd

theorem expect_reward_counter (reward : State → ℝ) (n : ℕ) (p : State) (a : ℝ) :
    Binary.expect (rewardStep reward) n Prod.snd (p, a) = a + rewardCost reward n p := by
  induction n generalizing p a with
  | zero => simp [rewardCost]
  | succ n ih =>
    simp only [Binary.expect_succ, Binary.avg, rewardStep, ih, rewardCost]
    ring

theorem integral_finiteReward (reward : State → ℝ) (n : ℕ) (p : State) :
    (∫ Z, finiteReward reward n p Z ∂clockTapeLaw) = rewardCost reward n p := by
  unfold finiteReward
  rw [integral_driverRun, expect_reward_counter]
  simp

theorem rewardCost_departure_eq_meanCount (n : ℕ) (p : State) :
    rewardCost departureReward n p = meanCount n p := by
  induction n generalizing p with
  | zero => simp [rewardCost, meanCount, scaledCountDiscount]
  | succ n ih =>
    rw [rewardCost, meanCount_succ]
    dsimp [Binary.avg]
    rw [ih, ih]

theorem departureReward_sq (p : State) : departureReward p ^ 2 = departureReward p := by
  rcases departureReward_zero_or_one p with h | h <;> simp [h]

theorem expect_count_counter_square (n : ℕ) (p : State) (a : ℝ) :
    Binary.expect (rewardStep departureReward) n (fun q => q.2 ^ 2) (p, a) =
      a ^ 2 + 2 * a * meanCount n p + secondCount n p := by
  induction n generalizing p a with
  | zero => simp [meanCount, scaledCountDiscount, secondCount]
  | succ n ih =>
    simp only [Binary.expect_succ, Binary.avg, rewardStep, ih]
    rw [meanCount_succ, secondCount]
    dsimp [Binary.avg]
    nlinarith only [departureReward_sq p]

theorem integrable_finite_count_square (n : ℕ) (p : State) :
    Integrable (fun Z => finiteReward departureReward n p Z ^ 2) clockTapeLaw :=
  integrable_driverReward (rewardStep departureReward) n (p, 0) (fun q => q.2 ^ 2)

theorem integral_finite_count_square (n : ℕ) (p : State) :
    (∫ Z, finiteReward departureReward n p Z ^ 2 ∂clockTapeLaw) = secondCount n p := by
  unfold finiteReward
  change (∫ Z, (fun q : State × ℝ => q.2 ^ 2)
    (driverRun (rewardStep departureReward) n (p, 0) Z) ∂clockTapeLaw) = secondCount n p
  rw [integral_driverRun (rewardStep departureReward) n (p, 0)
    (fun q : State × ℝ => q.2 ^ 2), expect_count_counter_square]
  simp

def initial : State := ⟨0, 1⟩

theorem finiteReward_departure_eq_count (n : ℕ) (Z : Tape) :
    finiteReward departureReward n initial Z = (canonicalDepartureCount n Z : ℝ) := by
  rw [finiteReward_eq_sum]
  simp only [departureReward, initial, ← canonicalPath_eq_driverRun,
    canonicalDepartureCount, Nat.cast_sum]

theorem count_eventually_final : ∀ᵐ Z ∂clockTapeLaw,
    ∀ᶠ n : ℕ in atTop, finiteReward departureReward n initial Z =
      (canonicalFiniteDepartureCount Z : ℝ) := by
  filter_upwards [canonicalAbsorbs_ae] with Z hZ
  filter_upwards [eventually_ge_atTop (canonicalAbsorptionTime Z)] with n hn
  rw [finiteReward_departure_eq_count]
  have heq : n = canonicalAbsorptionTime Z + (n - canonicalAbsorptionTime Z) := by omega
  rw [heq, canonicalDepartureCount_absorbed_add _ _ Z (canonicalAbsorptionTime_hits Z hZ)]
  rfl

def totalCoast (Z : Tape) : ℝ := finiteReward coastReward (canonicalAbsorptionTime Z) initial Z

theorem measurable_totalCoast : Measurable totalCoast := by
  have hm : Measurable (fun p : Tape × ℕ => finiteReward coastReward p.2 initial p.1) :=
    measurable_from_prod_countable_left (fun n =>
      (show Measurable (fun Z : Tape => finiteReward coastReward n initial Z) from
        measurable_finiteReward _ n _))
  exact hm.comp (measurable_id.prodMk measurable_canonicalAbsorptionTime)

theorem finiteReward_nonneg (reward : State → ℝ) (hr : ∀ p, 0 ≤ reward p)
    (n : ℕ) (p : State) (Z : Tape) : 0 ≤ finiteReward reward n p Z := by
  rw [finiteReward_eq_sum]
  exact Finset.sum_nonneg (fun k _ => hr _)

theorem totalCoast_nonneg (Z : Tape) : 0 ≤ totalCoast Z :=
  finiteReward_nonneg coastReward coastReward_nonneg _ _ _

theorem finiteReward_absorbed_add (reward : State → ℝ) (hr : reward absorbed = 0)
    (n m : ℕ) (Z : Tape) (hn : canonicalPath n Z = absorbed) :
    finiteReward reward (n + m) initial Z = finiteReward reward n initial Z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega, finiteReward_succ, ih]
    rw [show driverRun advance (n + m) initial Z = canonicalPath (n + m) Z from
      (canonicalPath_eq_driverRun (n + m) Z).symm,
      canonicalPath_absorbed_add n m Z hn, hr, add_zero]

theorem coast_eventually_final : ∀ᵐ Z ∂clockTapeLaw,
    ∀ᶠ n : ℕ in atTop, finiteReward coastReward n initial Z = totalCoast Z := by
  filter_upwards [canonicalAbsorbs_ae] with Z hZ
  filter_upwards [eventually_ge_atTop (canonicalAbsorptionTime Z)] with n hn
  have heq : n = canonicalAbsorptionTime Z + (n - canonicalAbsorptionTime Z) := by omega
  rw [heq, finiteReward_absorbed_add coastReward (by simp [coastReward, absorbed]) _ _ Z
    (canonicalAbsorptionTime_hits Z hZ)]
  rfl

/-- Fatou supplies integrability from uniform finite-horizon integrals.
There is no assumed integrable limit or count moment in this implication. -/
theorem integrable_of_eventually_constant_bounds (f : ℕ → Tape → ℝ) (g : Tape → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hfmeas : ∀ n, Measurable (f n)) (hfi : ∀ n, Integrable (f n) clockTapeLaw)
    (hf0 : ∀ n Z, 0 ≤ f n Z) (hgmeas : Measurable g) (hg0 : ∀ Z, 0 ≤ g Z)
    (hbound : ∀ n, (∫ Z, f n Z ∂clockTapeLaw) ≤ K)
    (hfinal : ∀ᵐ Z ∂clockTapeLaw, ∀ᶠ n : ℕ in atTop, f n Z = g Z) :
    Integrable g clockTapeLaw ∧ (∫ Z, g Z ∂clockTapeLaw) ≤ K := by
  have hlim : ∀ᵐ Z ∂clockTapeLaw, Tendsto (fun n => ENNReal.ofReal (f n Z)) atTop
      (𝓝 (ENNReal.ofReal (g Z))) := by
    filter_upwards [hfinal] with Z hZ
    apply tendsto_const_nhds.congr'
    exact hZ.mono (fun n hn => congrArg ENNReal.ofReal hn.symm)
  have hb : ∀ n, (∫⁻ Z, ENNReal.ofReal (f n Z) ∂clockTapeLaw) ≤ ENNReal.ofReal K := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (ae_of_all _ (hf0 n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hle : (∫⁻ Z, ENNReal.ofReal (g Z) ∂clockTapeLaw) ≤ ENNReal.ofReal K := by
    calc
      _ = ∫⁻ Z, liminf (fun n => ENNReal.ofReal (f n Z)) atTop ∂clockTapeLaw :=
        lintegral_congr_ae (hlim.mono (fun Z hZ => hZ.liminf_eq.symm))
      _ ≤ liminf (fun n => ∫⁻ Z, ENNReal.ofReal (f n Z) ∂clockTapeLaw) atTop :=
        lintegral_liminf_le (fun n => (hfmeas n).ennreal_ofReal)
      _ ≤ ENNReal.ofReal K := liminf_le_of_frequently_le' (Frequently.of_forall hb)
  have hgi : Integrable g clockTapeLaw := ⟨hgmeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hgi, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hK).1
  rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)]
  exact hle

theorem meanMajorant_nonneg (p : State) : 0 ≤ meanMajorant p :=
  add_nonneg compactCoefficient_nonneg (countGrowth_nonneg p)

theorem boundaryMajorant_nonneg (p : State) : 0 ≤ boundaryMajorant p := by
  have hF := ReturnMoment.returnMoment_nonneg p
  have hM := meanMajorant_nonneg p
  unfold boundaryMajorant
  positivity

theorem secondMajorant_nonneg (p : State) : 0 ≤ secondMajorant p := by
  have hK : 0 ≤ secondCoefficient := by
    have h := compactCoefficient_nonneg
    unfold secondCoefficient
    positivity
  exact add_nonneg (mul_nonneg hK (meanMajorant_nonneg p))
    (mul_nonneg (by norm_num) (boundaryMajorant_nonneg p))

/-- Genuine canonical mean-count supplier, counting compact-word departures. -/
theorem canonical_count_integrable :
    Integrable (fun Z => (canonicalFiniteDepartureCount Z : ℝ)) clockTapeLaw ∧
      (∫ Z, (canonicalFiniteDepartureCount Z : ℝ) ∂clockTapeLaw) ≤ meanMajorant initial := by
  apply integrable_of_eventually_constant_bounds
    (fun n Z => finiteReward departureReward n initial Z) _ _ (meanMajorant_nonneg initial)
    (fun n => measurable_finiteReward _ n _) (fun n => integrable_finiteReward _ n _)
    (fun n Z => finiteReward_nonneg _ departureReward_nonneg n initial Z)
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_canonicalFiniteDepartureCount)
    (fun Z => Nat.cast_nonneg _)
  · intro n
    rw [integral_finiteReward, rewardCost_departure_eq_meanCount]
    exact meanCount_le n initial
  · exact count_eventually_final

/-- Genuine canonical M² supplier. Almost-sure absorption enters only
after the independent uniform finite second-moment estimate is proved. -/
theorem canonical_count_square_integrable :
    Integrable (fun Z => (canonicalFiniteDepartureCount Z : ℝ) ^ 2) clockTapeLaw ∧
      (∫ Z, (canonicalFiniteDepartureCount Z : ℝ) ^ 2 ∂clockTapeLaw) ≤ secondMajorant initial := by
  apply integrable_of_eventually_constant_bounds
    (fun n Z => finiteReward departureReward n initial Z ^ 2) _ _ (secondMajorant_nonneg initial)
    (fun n => (measurable_finiteReward _ n _).pow_const 2)
    (fun n => integrable_finite_count_square n initial) (fun _ _ => sq_nonneg _)
    (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      measurable_canonicalFiniteDepartureCount).pow_const 2) (fun _ => sq_nonneg _)
  · intro n
    rw [integral_finite_count_square]
    exact secondCount_le n initial
  · filter_upwards [count_eventually_final] with Z hZ
    exact hZ.mono (fun n hn => congrArg (fun x : ℝ => x ^ 2) hn)

/-- Genuine canonical total-coast supplier at the whole absorption clock. -/
theorem canonical_totalCoast_integrable :
    Integrable totalCoast clockTapeLaw ∧
      (∫ Z, totalCoast Z ∂clockTapeLaw) ≤ boundaryMajorant initial := by
  apply integrable_of_eventually_constant_bounds
    (fun n Z => finiteReward coastReward n initial Z) _ _ (boundaryMajorant_nonneg initial)
    (fun n => measurable_finiteReward _ n _) (fun n => integrable_finiteReward _ n _)
    (fun n Z => finiteReward_nonneg _ coastReward_nonneg n initial Z)
    measurable_totalCoast totalCoast_nonneg
  · intro n
    rw [integral_finiteReward]
    exact coastCost_le n initial
  · exact coast_eventually_final

theorem canonical_count_at_least_one :
    ∀ᵐ Z ∂clockTapeLaw, 1 ≤ canonicalFiniteDepartureCount Z := by
  filter_upwards [canonicalAbsorbs_ae] with Z hZ
  have hm := canonicalCount_le_final 1 Z hZ
  have hone : canonicalDepartureCount 1 Z = 1 := by
    rw [canonicalDepartureCount, Finset.sum_range_one]
    change canonicalDeparture (⟨0, 1⟩ : State) = 1
    decide
  rw [hone] at hm
  exact hm

theorem canonical_count_mean_at_least_one :
    1 ≤ ∫ Z, (canonicalFiniteDepartureCount Z : ℝ) ∂clockTapeLaw := by
  have hle := integral_mono_ae (integrable_const (1 : ℝ)) canonical_count_integrable.1
    (canonical_count_at_least_one.mono (fun Z hZ => by
      change (1 : ℝ) ≤ (canonicalFiniteDepartureCount Z : ℝ)
      exact_mod_cast hZ))
  simpa using hle

/-- Actual canonical suppliers, with the first departure and all
compact-trial departures retained. No integrability field is assumed. -/
theorem canonical_departure_moments :
    1 ≤ (∫ Z, (canonicalFiniteDepartureCount Z : ℝ) ∂clockTapeLaw) ∧
    Integrable (fun Z => (canonicalFiniteDepartureCount Z : ℝ)) clockTapeLaw ∧
    Integrable (fun Z => (canonicalFiniteDepartureCount Z : ℝ) ^ 2) clockTapeLaw ∧
    Integrable totalCoast clockTapeLaw :=
  ⟨canonical_count_mean_at_least_one, canonical_count_integrable.1,
    canonical_count_square_integrable.1, canonical_totalCoast_integrable.1⟩

end
end Collatz.N04DepartureMoments
