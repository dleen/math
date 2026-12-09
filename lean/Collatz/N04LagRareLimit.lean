import Collatz.N04ActualLagPayment
import Collatz.N04DyadicRarePayment

/-! Fixed-cap, fixed-lag complete bias exceptions are o(n^(-1/2)). The
bounded resolvent endpoint is retained before the cutoff is selected. The
only probability input is the literal complete lag squared payment. -/

namespace Collatz.N04LagRareLimit

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04ClockMartingale
open Collatz.N04DeparturePayloads Collatz.N04DirectionExtraction
open Collatz.N04ActualClockEndpoints Collatz.N04ActualLagPayment
open Collatz.N04SmallWalkBudget Collatz.N04LaggedBiasControl Collatz.N04DyadicRarePayment
open scoped BigOperators NNReal ENNReal Topology Classical

def lagEndpoint (k L : ℕ) : ℝ := 4 * (L : ℝ) * ((k : ℝ) + 1)

def lagVarianceCoefficient (k L : ℕ) : ℝ := 240 * (2 * (L : ℝ) * ((k : ℝ) + 1)) ^ 2

def lagEvent (k L n : ℕ) (x : OddOffset) (delta : ℝ) : Set Tape :=
  {W | returns x W ∧ n ≤ K x W ∧ delta * ((K x W : ℝ) + 1) < |lagBias k L x W|}

theorem walkBudget_le_cap (m : ℕ) : walkBudget m 1 ≤ (m : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => (walkSurvival_bounds i 1).2)
    _ = (m : ℝ) := by simp

theorem postdeparture_payment_le (x : OddOffset) (b : Bool) :
    payment (advance ⟨0, (x : ℤ)⟩ b) ≤ 20 := by
  have hl : (advance ⟨0, (x : ℤ)⟩ b).level = 1 := by cases b <;> simp [x.property]
  have hform (p : State) (hp : p.level = 1) : p = ⟨1, p.offset⟩ := by
    rcases p with ⟨s, D⟩
    change s = 1 at hp
    subst s
    rfl
  have hp : advance ⟨0, (x : ℤ)⟩ b =
      ⟨1, (advance ⟨0, (x : ℤ)⟩ b).offset⟩ := hform _ hl
  rw [hp]
  exact payment_level_one _

/-- A deliberately loose linear cap numerator, retaining the fixed endpoint. -/
theorem complete_lag_squared_linear (k L m : ℕ) (hm : 0 < m) (x : OddOffset)
    (eps : ℝ≥0) :
    (eps ^ 2) * clockTapeLaw {W | returns x W ∧ K x W < m ∧
      (eps : ℝ) + lagEndpoint k L ≤ |lagBias k L x W|} ≤
      ENNReal.ofReal (lagVarianceCoefficient k L * (m : ℝ)) := by
  have hs : {W | returns x W ∧ K x W < m ∧
      (eps : ℝ) + lagEndpoint k L ≤ |lagBias k L x W|} ⊆ lagBad k L m eps x := by
    rintro W ⟨hret, hK, hbad⟩
    have hT : T x W < m := by have hn := K_add_one_eq_two_T x W hret; omega
    exact ⟨hret, hT, hbad⟩
  have hmono := mul_le_mul_left (measure_mono (μ := clockTapeLaw) hs) (eps ^ 2 : ℝ≥0∞)
  have hstart : (eps ^ 2) * clockTapeLaw {W | returns x W ∧ K x W < m ∧
      (eps : ℝ) + lagEndpoint k L ≤ |lagBias k L x W|} ≤
      (eps ^ 2) * clockTapeLaw (lagBad k L m eps x) := by
    simpa only [mul_comm] using hmono
  apply (hstart.trans (lagBias_complete_squared_payment k L m eps x)).trans
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hw : walkBudget (2 * m) 1 ≤ 2 * (m : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using walkBudget_le_cap (2 * m)
  have hb (b : Bool) :
      4 * (2 * (L : ℝ) * ((k : ℝ) + 1)) ^ 2 *
        (payment (advance ⟨0, (x : ℤ)⟩ b) + 20 * walkBudget (2 * m) 1) ≤
      lagVarianceCoefficient k L * (m : ℝ) := by
    have hp := postdeparture_payment_le x b
    have hh : payment (advance ⟨0, (x : ℤ)⟩ b) + 20 * walkBudget (2 * m) 1 ≤
        60 * (m : ℝ) := by linarith
    have ht := mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ 4 * (2 * (L : ℝ) * ((k : ℝ) + 1)) ^ 2)
    calc
      _ ≤ 4 * (2 * (L : ℝ) * ((k : ℝ) + 1)) ^ 2 * (60 * (m : ℝ)) := ht
      _ = _ := by unfold lagVarianceCoefficient; ring
  have hpair := add_le_add (ENNReal.ofReal_le_ofReal (hb false))
    (ENNReal.ofReal_le_ofReal (hb true))
  have hh := mul_le_mul_left hpair ((2 : ℝ≥0∞)⁻¹)
  have hh' : (2 : ℝ≥0∞)⁻¹ *
      (ENNReal.ofReal (4 * (2 * (L : ℝ) * ((k : ℝ) + 1)) ^ 2 *
        (payment (advance ⟨0, (x : ℤ)⟩ false) + 20 * walkBudget (2 * m) 1)) +
       ENNReal.ofReal (4 * (2 * (L : ℝ) * ((k : ℝ) + 1)) ^ 2 *
        (payment (advance ⟨0, (x : ℤ)⟩ true) + 20 * walkBudget (2 * m) 1))) ≤
      (2 : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal (lagVarianceCoefficient k L * (m : ℝ)) +
         ENNReal.ofReal (lagVarianceCoefficient k L * (m : ℝ))) := by
    simpa only [mul_comm] using hh
  have heq (a : ℝ≥0∞) : (2 : ℝ≥0∞)⁻¹ * (a + a) = a := by
    rw [mul_add, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  rw [heq] at hh'
  exact hh'

theorem eventually_lag_coefficient_le (k L : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, lagVarianceCoefficient k L ≤ C * Real.sqrt (m : ℝ) := by
  have ht : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (lagVarianceCoefficient k L / C)] with m hm
  simpa only [mul_comm] using (div_le_iff₀ hC).mp hm

/-- The endpoint is fixed before the cutoff. Each shell retains half of
its lower direction threshold for the martingale fluctuation. -/
theorem lag_dyadic_bound (k L : ℕ) (x : OddOffset) (delta : ℝ) (hdelta : 0 < delta)
    (n : ℕ) (hn : 0 < n) (hend : lagEndpoint k L ≤ (delta / 2) * (n : ℝ)) :
    clockTapeLaw (lagEvent k L n x delta) ≤
      ∑' i : ℕ, ENNReal.ofReal
        (lagVarianceCoefficient k L * ((2 ^ (i + 1) * n : ℕ) : ℝ)) /
        ENNReal.ofReal (((delta / 2) * ((2 ^ i * n : ℕ) : ℝ)) ^ 2) := by
  let A (i : ℕ) : Set Tape := {W | returns x W ∧ K x W < 2 ^ (i + 1) * n ∧
    (delta / 2) * ((2 ^ i * n : ℕ) : ℝ) + lagEndpoint k L ≤ |lagBias k L x W|}
  have hsub : lagEvent k L n x delta ⊆ ⋃ i, A i := by
    intro W hW
    obtain ⟨i, hlo, hup⟩ := exists_dyadic_bracket n (K x W) hn hW.2.1
    have hloR : ((2 ^ i * n : ℕ) : ℝ) ≤ K x W := by exact_mod_cast hlo
    have hnR : (n : ℝ) ≤ ((2 ^ i * n : ℕ) : ℝ) := by
      have hp : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast (show n ≤ 2 ^ i * n by nlinarith)
    have hbound : lagEndpoint k L ≤ (delta / 2) * ((2 ^ i * n : ℕ) : ℝ) :=
      hend.trans (mul_le_mul_of_nonneg_left hnR (half_pos hdelta).le)
    have hthr : (delta / 2) * ((2 ^ i * n : ℕ) : ℝ) + lagEndpoint k L ≤
        delta * ((K x W : ℝ) + 1) := by nlinarith
    exact Set.mem_iUnion.mpr ⟨i, hW.1, hup, hthr.trans hW.2.2.le⟩
  apply (measure_mono hsub).trans (le_trans (measure_iUnion_le A) ?_)
  apply tsum_le_tsum
  intro i
  have hcap : 0 < 2 ^ (i + 1) * n := Nat.mul_pos (by positivity) hn
  have ha : 0 < (delta / 2) * ((2 ^ i * n : ℕ) : ℝ) := by positivity
  let eps : ℝ≥0 := ⟨(delta / 2) * ((2 ^ i * n : ℕ) : ℝ), ha.le⟩
  have hb := complete_lag_squared_linear k L (2 ^ (i + 1) * n) hcap x eps
  have he : (eps ^ 2 : ℝ≥0∞) = ENNReal.ofReal (((delta / 2) * ((2 ^ i * n : ℕ) : ℝ)) ^ 2) := by
    rw [ENNReal.ofReal_pow ha.le, ENNReal.ofReal_eq_coe_nnreal ha.le]
    rfl
  rw [he] at hb
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha))))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact hb

theorem lag_eventual_coefficient_bound (k L : ℕ) (x : OddOffset)
    (delta C : ℝ) (hdelta : 0 < delta) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, clockTapeLaw (lagEvent k L n x delta) ≤
      ENNReal.ofReal (16 * C / ((delta / 2) ^ 2 * Real.sqrt (n : ℝ))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lag_coefficient_le k L C hC)
  have hcut : ∀ᶠ n : ℕ in atTop, lagEndpoint k L ≤ (delta / 2) * (n : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (lagEndpoint k L / (delta / 2))] with n hn
    simpa only [mul_comm] using (div_le_iff₀ (half_pos hdelta)).mp hn
  filter_upwards [eventually_ge_atTop (max N 1), hcut] with n hn hend
  have hn0 : 0 < n := by omega
  apply (lag_dyadic_bound k L x delta hdelta n hn0 hend).trans
  have hseries := dyadic_sqrt_series_le n (C := 2 * C) (δ := (delta / 2) ^ 2)
    (by positivity) (sq_pos_of_pos (half_pos hdelta)) hn0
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
  have ht : 0 < ((delta / 2) * (a : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos (half_pos hdelta) hapos)
  have ht' : 0 < (delta / 2) ^ 2 * (a : ℝ) := mul_pos (sq_pos_of_pos (half_pos hdelta)) hapos
  rw [← ENNReal.ofReal_div_of_pos ht, ← ENNReal.ofReal_div_of_pos ht']
  apply ENNReal.ofReal_le_ofReal
  change (lagVarianceCoefficient k L * (m : ℝ)) / ((delta / 2) * (a : ℝ)) ^ 2 ≤
    (2 * C * Real.sqrt (m : ℝ)) / ((delta / 2) ^ 2 * (a : ℝ))
  apply (div_le_iff₀ ht).mpr
  have hmul := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)
  have heq : ((2 * C * Real.sqrt (m : ℝ)) / ((delta / 2) ^ 2 * (a : ℝ))) *
      ((delta / 2) * (a : ℝ)) ^ 2 = C * Real.sqrt (m : ℝ) * (m : ℝ) := by
    rw [hm]
    push_cast
    field_simp [ne_of_gt hdelta, ne_of_gt hapos]
  rw [heq]
  exact hmul

/-- Fixed k and L are chosen before the direction cutoff tends to infinity. -/
theorem actual_lag_rare_limit (k L : ℕ) (x : OddOffset) (delta : ℝ) (hdelta : 0 < delta) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * clockTapeLaw.real
      {W | returns x W ∧ n ≤ K x W ∧ delta * ((K x W : ℝ) + 1) < |lagBias k L x W|})
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le
      (mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg))
  · intro b hb
    let C : ℝ := b * (delta / 2) ^ 2 / 32
    have hC : 0 < C := by dsimp [C]; positivity
    filter_upwards [lag_eventual_coefficient_bound k L x delta C hdelta hC,
      eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hs : 0 < Real.sqrt (n : ℝ) := by positivity
    have hvar : 0 ≤ 16 * C / ((delta / 2) ^ 2 * Real.sqrt (n : ℝ)) := by positivity
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    rw [ENNReal.toReal_ofReal hvar] at hreal
    change clockTapeLaw.real (lagEvent k L n x delta) ≤ _ at hreal
    have hmul := mul_le_mul_of_nonneg_left hreal hs.le
    have heq : Real.sqrt (n : ℝ) * (16 * C / ((delta / 2) ^ 2 * Real.sqrt (n : ℝ))) = b / 2 := by
      dsimp [C]
      field_simp [ne_of_gt hdelta, ne_of_gt hs]
      ring
    rw [heq] at hmul
    exact hmul.trans_lt (by linarith)

end
end Collatz.N04LagRareLimit
