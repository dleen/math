import Collatz.N04ValuationTailConcentration
import Collatz.N04DyadicRarePayment
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rare complete centered valuation tails on the actual tape

Dyadic shells cap the actual direction count, without replacing its law.
The logarithmic increment budget is smaller than every positive power.
Consequently the complete centered profile exception is o(n^(-1/2)).
The uncentered profile and its vanishing mean remain separate consumers.
-/

namespace Collatz.N04ValuationTailRareLimit

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open Collatz.N04ClockMartingale Collatz.N04DeparturePayloads
open Collatz.N04DirectionExtraction Collatz.N04ValuationTailControl
open Collatz.N04ValuationTailProfile Collatz.N04ValuationTailConcentration
open Collatz.N04LaggedBiasControl Collatz.N04DyadicRarePayment
open scoped BigOperators NNReal ENNReal Topology Classical

def centeredTailEvent (k n : ℕ) (x : OddOffset) (delta : ℝ) : Set Tape :=
  {W | returns x W ∧ n ≤ K x W ∧
    delta * ((K x W : ℝ) + 1) < |completedReward (tailReward k) x W|}

/-- A literal shell is covered by the complete cap event at its upper
endpoint; its lower endpoint supplies the deterministic threshold. -/
theorem centeredTail_dyadic_bound (k : ℕ) (hk : 3 ≤ k) (x : OddOffset)
    (delta : ℝ) (hdelta : 0 < delta) (n : ℕ) (hn : 0 < n) :
    clockTapeLaw (centeredTailEvent k n x delta) ≤
      ∑' i : ℕ, ENNReal.ofReal
        (incrementBudget k (2 ^ (i + 1) * n) ^ 2 * ((2 ^ (i + 1) * n : ℕ) : ℝ)) /
        ENNReal.ofReal ((delta * ((2 ^ i * n : ℕ) : ℝ)) ^ 2) := by
  let A (i : ℕ) : Set Tape := {W | returns x W ∧ K x W < 2 ^ (i + 1) * n ∧
    delta * ((2 ^ i * n : ℕ) : ℝ) ≤ |completedReward (tailReward k) x W|}
  have hsub : centeredTailEvent k n x delta ⊆ ⋃ i, A i := by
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
  have hb := completedTail_squared_bound k (2 ^ (i + 1) * n) hk x eps
  have he : (eps : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((delta * ((2 ^ i * n : ℕ) : ℝ)) ^ 2) := by
    rw [ENNReal.ofReal_pow ha.le, ENNReal.ofReal_eq_coe_nnreal ha.le]
    rfl
  rw [he] at hb
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha))))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact hb

/-- The actual increment budget has square negligible relative to the
square root of its direction horizon. This is an analytic fact, with no
probability or stopping-law assumption. -/
theorem incrementBudget_square_div_sqrt_succ_tendsto_zero (k : ℕ) :
    Tendsto (fun m : ℕ => incrementBudget k m ^ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  let A : ℝ := 8 * k + 12
  let D : ℝ := 4 / Real.log 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hnat : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hroot : Tendsto (fun m : ℕ => Real.sqrt ((m + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Function.comp_def] using Real.tendsto_sqrt_atTop.comp hnat
  have hlog : Tendsto (fun m : ℕ => Real.log ((m + 1 : ℕ) : ℝ) ^ 2 /
      Real.sqrt ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp hnat
    simpa only [Function.comp_def, Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  have hu : Tendsto (fun m : ℕ =>
      2 * A ^ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) +
      2 * D ^ 2 * (Real.log ((m + 1 : ℕ) : ℝ) ^ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hroot.const_div_atTop (2 * A ^ 2)).add
        (hlog.const_mul (2 * D ^ 2))
  apply squeeze_zero' (Eventually.of_forall (fun m => by positivity)) _ hu
  exact Eventually.of_forall (fun m => by
    have hL := Real.natLog_le_logb (m + 1) 2
    have hlog0 : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 1 by omega))
    have hB : incrementBudget k m ≤ A + D * Real.log ((m + 1 : ℕ) : ℝ) := by
      unfold Real.logb at hL
      norm_num only [Nat.cast_ofNat] at hL
      calc
        incrementBudget k m = A + 4 * (Nat.log 2 (m + 1) : ℝ) := by
          dsimp [incrementBudget, A]
          ring
        _ ≤ A + 4 * (Real.log ((m + 1 : ℕ) : ℝ) / Real.log 2) :=
          by simpa only [add_comm] using
            add_le_add_left (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 4)) A
        _ = A + D * Real.log ((m + 1 : ℕ) : ℝ) := by dsimp [D]; ring
    have hU : 0 ≤ A + D * Real.log ((m + 1 : ℕ) : ℝ) := by positivity
    have hs := (sq_le_sq₀ (incrementBudget_nonneg k m) hU).mpr hB
    have hmajor : incrementBudget k m ^ 2 ≤
        2 * A ^ 2 + 2 * D ^ 2 * Real.log ((m + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (A - D * Real.log ((m + 1 : ℕ) : ℝ))]
    calc
      incrementBudget k m ^ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
          (2 * A ^ 2 + 2 * D ^ 2 * Real.log ((m + 1 : ℕ) : ℝ) ^ 2) /
            Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hmajor (Real.sqrt_nonneg _)
      _ = 2 * A ^ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) +
          2 * D ^ 2 * (Real.log ((m + 1 : ℕ) : ℝ) ^ 2 /
            Real.sqrt ((m + 1 : ℕ) : ℝ)) := by ring)

/-- Every positive coefficient eventually pays the exact squared budget. -/
theorem eventually_incrementBudget_square_le (k : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, incrementBudget k m ^ 2 ≤ C * Real.sqrt (m : ℝ) := by
  have ht := (incrementBudget_square_div_sqrt_succ_tendsto_zero k).eventually_lt_const
    (half_pos hC)
  filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hs : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
  have hb := (div_lt_iff₀ hs).mp hm
  have hroot : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have h0 := Real.sqrt_nonneg (m : ℝ)
    have h1 := Real.sqrt_nonneg ((m + 1 : ℕ) : ℝ)
    have hs0 := Real.sq_sqrt (Nat.cast_nonneg m)
    have hs1 := Real.sq_sqrt (Nat.cast_nonneg (m + 1))
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    nlinarith
  have hc := mul_le_mul_of_nonneg_left hroot (half_pos hC).le
  nlinarith

/-- Evaluated dyadic concentration once the analytic budget is small.
The coefficient can be arbitrarily small before taking the cutoff limit. -/
theorem centeredTail_eventual_coefficient_bound (k : ℕ) (hk : 3 ≤ k) (x : OddOffset)
    (delta C : ℝ) (hdelta : 0 < delta) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      clockTapeLaw (centeredTailEvent k n x delta) ≤
        ENNReal.ofReal (16 * C / (delta ^ 2 * Real.sqrt (n : ℝ))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_incrementBudget_square_le k C hC)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn0 : 0 < n := by omega
  apply (centeredTail_dyadic_bound k hk x delta hdelta n hn0).trans
  have hseries := dyadic_sqrt_series_le n (C := 2 * C) (δ := delta ^ 2)
    (by positivity) (sq_pos_of_pos hdelta) hn0
  rw [show 8 * (2 * C) = 16 * C by ring] at hseries
  apply le_trans (tsum_le_tsum (fun i => ?_)) hseries
  let a : ℕ := 2 ^ i * n
  let m : ℕ := 2 ^ (i + 1) * n
  have hm : m = 2 * a := by dsimp [m, a]; rw [pow_succ]; ring
  have hapos : 0 < (a : ℝ) := by dsimp [a]; positivity
  have hmn : n ≤ m := by
    have hpos : 0 < (2 : ℕ) ^ (i + 1) := by positivity
    have hp : 1 ≤ (2 : ℕ) ^ (i + 1) := by omega
    dsimp [m]
    nlinarith
  have hb := hN m (by omega)
  have ht : 0 < (delta * (a : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos hdelta hapos)
  have ht' : 0 < delta ^ 2 * (a : ℝ) := mul_pos (sq_pos_of_pos hdelta) hapos
  rw [← ENNReal.ofReal_div_of_pos ht, ← ENNReal.ofReal_div_of_pos ht']
  apply ENNReal.ofReal_le_ofReal
  change (incrementBudget k m ^ 2 * (m : ℝ)) / (delta * (a : ℝ)) ^ 2 ≤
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

/-- Actual complete centered high-tail exceptions are negligible at the
critical square-root scale, uniformly with respect to the deterministic
signed starting offset chosen for this theorem. -/
theorem centeredTail_rare_limit (k : ℕ) (hk : 3 ≤ k) (x : OddOffset)
    (delta : ℝ) (hdelta : 0 < delta) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) *
      clockTapeLaw.real (centeredTailEvent k n x delta)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le
      (mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg))
  · intro b hb
    let C : ℝ := b * delta ^ 2 / 32
    have hC : 0 < C := by dsimp [C]; positivity
    filter_upwards [centeredTail_eventual_coefficient_bound k hk x delta C hdelta hC,
      eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn0 : 0 < n := by omega
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
    have hvar : 0 ≤ 16 * C / (delta ^ 2 * Real.sqrt (n : ℝ)) := by positivity
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    rw [ENNReal.toReal_ofReal hvar] at hreal
    change clockTapeLaw.real (centeredTailEvent k n x delta) ≤ _ at hreal
    have hmul := mul_le_mul_of_nonneg_left hreal hs.le
    have heq : Real.sqrt (n : ℝ) * (16 * C / (delta ^ 2 * Real.sqrt (n : ℝ))) = b / 2 := by
      dsimp [C]
      field_simp [ne_of_gt hdelta, ne_of_gt hs]
      ring
    rw [heq] at hmul
    exact hmul.trans_lt (by linarith)

end
end Collatz.N04ValuationTailRareLimit
