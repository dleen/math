import Collatz.N04ActualClockEndpoints
import Collatz.N04ValuationTailRareLimit

/-! Actual complete odd/even compensated holding exceptions are
o(n^(-1/2)). Direction shells retain the literal return time and count;
the only probability inputs are the proved all-raw clock maximal bounds. -/

namespace Collatz.N04HoldingClockRareLimits

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04ClockMartingale
open Collatz.N04DeparturePayloads Collatz.N04DirectionExtraction
open Collatz.N04StoppedClockMartingale Collatz.N04EvenClockControl
open Collatz.N04ActualClockEndpoints Collatz.N04LaggedBiasControl
open Collatz.N04DyadicRarePayment Collatz.N04ValuationTailProfile
open Collatz.N04ValuationTailRareLimit
open scoped BigOperators NNReal ENNReal Topology Classical

def holdingCompensation (odd : Bool) (x : OddOffset) (W : Tape) : ℝ :=
  if odd then (rawCount oddHold x W (firstReturn (x, W)) : ℝ) - (T x W : ℝ)
  else (rawCount evenHold x W (firstReturn (x, W)) : ℝ) -
    rawSum evenPredictable x W (firstReturn (x, W))

def holdingBudget (odd : Bool) (m : ℕ) : ℝ := if odd then 2 else entrySecondBudget m

def holdingClock (odd : Bool) (m : ℕ) (d : ℤ) (n : ℕ) (W : Tape) : ℝ :=
  if odd then oddClock m d n W else evenClock m d n W

def holdingEvent (odd : Bool) (n : ℕ) (x : OddOffset) (delta : ℝ) : Set Tape :=
  {W | returns x W ∧ n ≤ K x W ∧
    delta * ((K x W : ℝ) + 1) < |holdingCompensation odd x W|}

theorem complete_holding_clock (odd : Bool) (m : ℕ) (x : OddOffset) (W : Tape)
    (hret : returns x W) (hK : K x W < m) :
    holdingCompensation odd x W = holdingClock odd m (x : ℤ) (firstReturn (x, W)) W := by
  have hT : T x W < m := by have hn := K_add_one_eq_two_T x W hret; omega
  cases odd
  · exact (evenClock_firstReturn_centered m x W hret hT).symm
  · exact (oddClock_firstReturn_centered m x W hret hT).symm

theorem complete_holding_squared_bound (odd : Bool) (m : ℕ) (x : OddOffset) (eps : ℝ≥0) :
    (eps ^ 2) * clockTapeLaw {W | returns x W ∧ K x W < m ∧
      (eps : ℝ) ≤ |holdingCompensation odd x W|} ≤
      ENNReal.ofReal (holdingBudget odd m * (m : ℝ)) := by
  have hsub : {W | returns x W ∧ K x W < m ∧
      (eps : ℝ) ≤ |holdingCompensation odd x W|} ⊆
      {W | ∃ n, (eps : ℝ) ≤ |holdingClock odd m (x : ℤ) n W|} := by
    rintro W ⟨hret, hK, hbad⟩
    refine ⟨firstReturn (x, W), ?_⟩
    rwa [← complete_holding_clock odd m x W hret hK]
  have hm := mul_le_mul_left (measure_mono (μ := clockTapeLaw) hsub) (eps ^ 2 : ℝ≥0∞)
  have hb : (eps ^ 2) * clockTapeLaw {W | ∃ n, (eps : ℝ) ≤ |holdingClock odd m (x : ℤ) n W|} ≤
      ENNReal.ofReal (holdingBudget odd m * (m : ℝ)) := by
    cases odd
    · exact evenClock_squared_maximal_all_raw m (x : ℤ) eps
    · exact oddClock_squared_maximal_all_raw m (x : ℤ) eps
  have hm' : (eps ^ 2) * clockTapeLaw {W | returns x W ∧ K x W < m ∧
      (eps : ℝ) ≤ |holdingCompensation odd x W|} ≤
      (eps ^ 2) * clockTapeLaw {W | ∃ n, (eps : ℝ) ≤ |holdingClock odd m (x : ℤ) n W|} := by
    simpa only [mul_comm] using hm
  exact hm'.trans hb

theorem holdingBudget_le_incrementBudget_square (odd : Bool) (m : ℕ) :
    holdingBudget odd m ≤ incrementBudget 0 m ^ 2 := by
  have hL : Nat.log 2 (2 * m + 2) = Nat.log 2 (m + 1) + 1 := by
    rw [show 2 * m + 2 = (m + 1) * 2 by omega,
      Nat.log_mul_base (by decide : 1 < 2) (by omega : m + 1 ≠ 0)]
  cases odd
  · simp only [holdingBudget, Bool.false_eq_true, ite_false, entrySecondBudget, hL,
      Nat.cast_add, Nat.cast_one, incrementBudget, Nat.cast_zero, mul_zero, zero_add]
    have hnon : 0 ≤ (Nat.log 2 (m + 1) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · simp only [holdingBudget, ite_true, incrementBudget, Nat.cast_zero, mul_zero, zero_add]
    have hnon : 0 ≤ (Nat.log 2 (m + 1) : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem eventually_holdingBudget_le (odd : Bool) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, holdingBudget odd m ≤ C * Real.sqrt (m : ℝ) := by
  filter_upwards [eventually_incrementBudget_square_le 0 C hC] with m hm
  exact (holdingBudget_le_incrementBudget_square odd m).trans hm

theorem holding_dyadic_bound (odd : Bool) (x : OddOffset) (delta : ℝ)
    (hdelta : 0 < delta) (n : ℕ) (hn : 0 < n) :
    clockTapeLaw (holdingEvent odd n x delta) ≤
      ∑' i : ℕ, ENNReal.ofReal
        (holdingBudget odd (2 ^ (i + 1) * n) * ((2 ^ (i + 1) * n : ℕ) : ℝ)) /
        ENNReal.ofReal ((delta * ((2 ^ i * n : ℕ) : ℝ)) ^ 2) := by
  let A (i : ℕ) : Set Tape := {W | returns x W ∧ K x W < 2 ^ (i + 1) * n ∧
    delta * ((2 ^ i * n : ℕ) : ℝ) ≤ |holdingCompensation odd x W|}
  have hsub : holdingEvent odd n x delta ⊆ ⋃ i, A i := by
    intro W hW
    obtain ⟨i, hlo, hup⟩ := exists_dyadic_bracket n (K x W) hn hW.2.1
    have hloR : ((2 ^ i * n : ℕ) : ℝ) ≤ K x W := by exact_mod_cast hlo
    have ht := mul_le_mul_of_nonneg_left
      (show ((2 ^ i * n : ℕ) : ℝ) ≤ (K x W : ℝ) + 1 by linarith) hdelta.le
    exact Set.mem_iUnion.mpr ⟨i, hW.1, hup, ht.trans hW.2.2.le⟩
  apply (measure_mono hsub).trans (le_trans (measure_iUnion_le A) ?_)
  apply tsum_le_tsum
  intro i
  have ha : 0 < delta * ((2 ^ i * n : ℕ) : ℝ) := by
    have hm : 0 < 2 ^ i * n := Nat.mul_pos (by positivity) hn
    exact mul_pos hdelta (by exact_mod_cast hm)
  let eps : ℝ≥0 := ⟨delta * ((2 ^ i * n : ℕ) : ℝ), ha.le⟩
  have hb := complete_holding_squared_bound odd (2 ^ (i + 1) * n) x eps
  have he : (eps ^ 2 : ℝ≥0∞) = ENNReal.ofReal ((delta * ((2 ^ i * n : ℕ) : ℝ)) ^ 2) := by
    rw [ENNReal.ofReal_pow ha.le, ENNReal.ofReal_eq_coe_nnreal ha.le]
    rfl
  rw [he] at hb
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha))))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact hb

theorem holding_eventual_coefficient_bound (odd : Bool) (x : OddOffset)
    (delta C : ℝ) (hdelta : 0 < delta) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      clockTapeLaw (holdingEvent odd n x delta) ≤
        ENNReal.ofReal (16 * C / (delta ^ 2 * Real.sqrt (n : ℝ))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_holdingBudget_le odd C hC)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn0 : 0 < n := by omega
  apply (holding_dyadic_bound odd x delta hdelta n hn0).trans
  have hseries := dyadic_sqrt_series_le n (C := 2 * C) (δ := delta ^ 2)
    (by positivity) (sq_pos_of_pos hdelta) hn0
  rw [show 8 * (2 * C) = 16 * C by ring] at hseries
  apply le_trans (tsum_le_tsum (fun i => ?_)) hseries
  let a : ℕ := 2 ^ i * n
  let m : ℕ := 2 ^ (i + 1) * n
  have hm : m = 2 * a := by dsimp [m, a]; rw [pow_succ]; ring
  have hapos : 0 < (a : ℝ) := by dsimp [a]; positivity
  have hmn : n ≤ m := by
    have hp : 1 ≤ 2 ^ (i + 1) := Nat.one_le_pow _ _ (by omega)
    dsimp [m]
    nlinarith
  have hb := hN m (by omega)
  have ht : 0 < (delta * (a : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos hdelta hapos)
  have ht' : 0 < delta ^ 2 * (a : ℝ) := mul_pos (sq_pos_of_pos hdelta) hapos
  rw [← ENNReal.ofReal_div_of_pos ht, ← ENNReal.ofReal_div_of_pos ht']
  apply ENNReal.ofReal_le_ofReal
  change (holdingBudget odd m * (m : ℝ)) / (delta * (a : ℝ)) ^ 2 ≤
    (2 * C * Real.sqrt (m : ℝ)) / (delta ^ 2 * (a : ℝ))
  apply (div_le_iff₀ ht).mpr
  have hmul := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)
  have heq : ((2 * C * Real.sqrt (m : ℝ)) / (delta ^ 2 * (a : ℝ))) *
      (delta * (a : ℝ)) ^ 2 = C * Real.sqrt (m : ℝ) * (m : ℝ) := by
    rw [hm]
    push_cast
    field_simp [ne_of_gt hdelta, ne_of_gt hapos]
  rw [heq]
  exact hmul

theorem holding_compensation_rare_limit (odd : Bool) (x : OddOffset)
    (delta : ℝ) (hdelta : 0 < delta) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) *
      clockTapeLaw.real (holdingEvent odd n x delta)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le
      (mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg))
  · intro b hb
    let C : ℝ := b * delta ^ 2 / 32
    have hC : 0 < C := by dsimp [C]; positivity
    filter_upwards [holding_eventual_coefficient_bound odd x delta C hdelta hC,
      eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hs : 0 < Real.sqrt (n : ℝ) := by positivity
    have hvar : 0 ≤ 16 * C / (delta ^ 2 * Real.sqrt (n : ℝ)) := by positivity
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    rw [ENNReal.toReal_ofReal hvar] at hreal
    change clockTapeLaw.real (holdingEvent odd n x delta) ≤ _ at hreal
    have hmul := mul_le_mul_of_nonneg_left hreal hs.le
    have heq : Real.sqrt (n : ℝ) * (16 * C / (delta ^ 2 * Real.sqrt (n : ℝ))) = b / 2 := by
      dsimp [C]
      field_simp [ne_of_gt hdelta, ne_of_gt hs]
      ring
    rw [heq] at hmul
    exact hmul.trans_lt (by linarith)

theorem odd_compensation_rare_limit (x : OddOffset) (delta : ℝ) (hdelta : 0 < delta) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * clockTapeLaw.real
      {W | returns x W ∧ n ≤ K x W ∧ delta * ((K x W : ℝ) + 1) <
        |(rawCount oddHold x W (firstReturn (x, W)) : ℝ) - (T x W : ℝ)|}) atTop (𝓝 0) :=
  holding_compensation_rare_limit true x delta hdelta

theorem even_compensation_rare_limit (x : OddOffset) (delta : ℝ) (hdelta : 0 < delta) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * clockTapeLaw.real
      {W | returns x W ∧ n ≤ K x W ∧ delta * ((K x W : ℝ) + 1) <
        |(rawCount evenHold x W (firstReturn (x, W)) : ℝ) -
          rawSum evenPredictable x W (firstReturn (x, W))|}) atTop (𝓝 0) :=
  holding_compensation_rare_limit false x delta hdelta

end
end Collatz.N04HoldingClockRareLimits
