import Collatz.N04HaarCesaroBias
import Collatz.N04StoppedClockMartingale

/-!
# Actual finite epoch observations and their conditional martingale payment

The scanner is driven by successive actual tape bits and stops at the
requested later odd-level/odd-offset epoch. If the fixed physical horizon
expires first, the reward is zero. Its expectation is the existing exact
`finiteEpochReward`, not a supplied future-conditional holding law.

The conditional martingale here belongs to a fixed actual finite epoch
reward. Summing the source's lagged arrays in its epoch filtration and the
replica stopping-coset decay remain separate adapters.
-/

namespace Collatz.N04LaggedBiasControl

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockTypicality
open Collatz.N04ClockMartingale Collatz.N04StoppedHoldingMoments Collatz.N04StoppedClockMartingale
open Collatz.N04ClockControl
open Collatz.N04ExcursionProcess Collatz.N04EpochRestartLaw
open scoped BigOperators NNReal ENNReal Classical

local instance laggedBiasMeasurableState : MeasurableSpace State := ⊤

structure EpochScanner where
  state : RawState
  lag : ℕ
  value : ℝ

def scannerInitial (f : RawState → ℝ) (ell : ℕ) (z : RawState) : EpochScanner :=
  ⟨z, ell, if ell = 0 then f z else 0⟩

def scannerStep (f : RawState → ℝ) (c : EpochScanner) (b : Bool) : EpochScanner :=
  if c.lag = 0 then c else
    scannerInitial f (if isEpoch (rawStep b c.state) then c.lag - 1 else c.lag) (rawStep b c.state)

theorem scanner_stopped_expect (f : RawState → ℝ) (n : ℕ) (c : EpochScanner) (hc : c.lag = 0) :
    Binary.expect (scannerStep f) n EpochScanner.value c = c.value := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Binary.expect_succ, Binary.avg, scannerStep, hc, ite_true, ih]; ring

theorem scannerStep_initial (f : RawState → ℝ) (ell : ℕ) (z : RawState) (b : Bool)
    (he : ell ≠ 0) :
    scannerStep f (scannerInitial f ell z) b = if isEpoch (rawStep b z) then
      scannerInitial f (ell - 1) (rawStep b z) else scannerInitial f ell (rawStep b z) := by
  simp only [scannerStep, scannerInitial, he, ite_false]
  split_ifs <;> rfl

/-- Literal fair-tree expectation of the scanner agrees with the existing
finite-clock source observer for every cap and requested lag. -/
theorem scanner_expect_eq_finiteEpochReward (f : RawState → ℝ) (H ell : ℕ) (z : RawState) :
    Binary.expect (scannerStep f) H EpochScanner.value (scannerInitial f ell z) =
      finiteEpochReward f H ell z := by
  induction H generalizing ell z with
  | zero => simp only [Binary.expect_zero, scannerInitial, finiteEpochReward]
  | succ H ih =>
    by_cases he : ell = 0
    · subst ell
      rw [scanner_stopped_expect f (H + 1) _ rfl, finiteEpochReward_zero_lag]
      rfl
    · rw [Binary.expect_succ, Binary.avg, scannerStep_initial f ell z false he,
        scannerStep_initial f ell z true he]
      have h0 : rawStep false z = raw0 z := rfl
      have h1 : rawStep true z = raw1 z := rfl
      rw [h0, h1]
      by_cases hE0 : isEpoch (raw0 z) <;> by_cases hE1 : isEpoch (raw1 z) <;>
        simp only [hE0, hE1, ite_true, ite_false, ih, finiteEpochReward, he]

def actualFiniteEpochReward (f : RawState → ℝ) (H ell : ℕ) (z : RawState) (Z : Tape) : ℝ :=
  (driverRun (scannerStep f) H (scannerInitial f ell z) Z).value

theorem measurable_actualFiniteEpochReward (f : RawState → ℝ) (H ell : ℕ) (z : RawState) :
    Measurable (actualFiniteEpochReward f H ell z) :=
  measurable_driverReward (scannerStep f) H (scannerInitial f ell z) EpochScanner.value

theorem integrable_actualFiniteEpochReward (f : RawState → ℝ) (H ell : ℕ) (z : RawState) :
    Integrable (actualFiniteEpochReward f H ell z) clockTapeLaw :=
  integrable_driverReward (scannerStep f) H (scannerInitial f ell z) EpochScanner.value

theorem integral_actualFiniteEpochReward (f : RawState → ℝ) (H ell : ℕ) (z : RawState) :
    (∫ Z, actualFiniteEpochReward f H ell z Z ∂clockTapeLaw) = finiteEpochReward f H ell z := by
  unfold actualFiniteEpochReward
  rw [integral_driverRun, scanner_expect_eq_finiteEpochReward]

theorem scannerInitial_abs_le {f : RawState → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ z, |f z| ≤ B) (ell : ℕ) (z : RawState) : |(scannerInitial f ell z).value| ≤ B := by
  by_cases he : ell = 0
  · simpa only [scannerInitial, he, ite_true] using hf z
  · simpa only [scannerInitial, he, ite_false, abs_zero] using hB

theorem scannerStep_abs_le {f : RawState → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ z, |f z| ≤ B) (c : EpochScanner) (hc : |c.value| ≤ B) (b : Bool) :
    |(scannerStep f c b).value| ≤ B := by
  by_cases he : c.lag = 0
  · simpa only [scannerStep, he, ite_true] using hc
  · simp only [scannerStep, he, ite_false]
    exact scannerInitial_abs_le hB hf _ _

theorem actualFiniteEpochReward_abs_le {f : RawState → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ z, |f z| ≤ B) (H ell : ℕ) (z : RawState) (Z : Tape) :
    |actualFiniteEpochReward f H ell z Z| ≤ B := by
  have h (H : ℕ) (c : EpochScanner) (hc : |c.value| ≤ B) (Z : Tape) :
      |(driverRun (scannerStep f) H c Z).value| ≤ B := by
    induction H generalizing c Z with
    | zero => exact hc
    | succ H ih =>
      rw [driverRun]
      exact ih _ (scannerStep_abs_le hB hf c hc (Z 0)) (Collatz.N04StoppedFreshTape.shift 1 Z)
  exact h H _ (scannerInitial_abs_le hB hf ell z) Z

def actualTruncatedCesaroBias (k L H : ℕ) (z : RawState) (Z : Tape) : ℝ :=
  (∑ i ∈ Finset.range (L + 1), actualFiniteEpochReward (cappedBias k) H (L + i) z Z) / (L + 1 : ℕ)

theorem integral_actualTruncatedCesaroBias (k L H : ℕ) (z : RawState) :
    (∫ Z, actualTruncatedCesaroBias k L H z Z ∂clockTapeLaw) = truncatedCesaroBias k L H z := by
  unfold actualTruncatedCesaroBias truncatedCesaroBias
  rw [integral_div, integral_finsetSum _ (fun i _ =>
    integrable_actualFiniteEpochReward (cappedBias k) H (L + i) z)]
  simp only [integral_actualFiniteEpochReward]

def epochRewardDoob (f : RawState → ℝ) (H ell : ℕ) (z : RawState) (j : ℕ) : Tape → ℝ :=
  clockTapeLaw[actualFiniteEpochReward f H ell z | clockFiltration j]

theorem epochRewardDoob_martingale (f : RawState → ℝ) (H ell : ℕ) (z : RawState) :
    Martingale (epochRewardDoob f H ell z) clockFiltration clockTapeLaw :=
  martingale_condExp (actualFiniteEpochReward f H ell z) clockFiltration clockTapeLaw

theorem epochRewardDoob_abs_le {f : RawState → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ z, |f z| ≤ B) (H ell : ℕ) (z : RawState) (j : ℕ) :
    ∀ᵐ Z ∂clockTapeLaw, |epochRewardDoob f H ell z j Z| ≤ B := by
  have hb := actualFiniteEpochReward_abs_le hB hf H ell z
  have hlo := condExp_mono (m := clockFiltration j) (integrable_const (-B))
    (integrable_actualFiniteEpochReward f H ell z)
    (Eventually.of_forall (fun Z => (abs_le.mp (hb Z)).1))
  have hhi := condExp_mono (m := clockFiltration j)
    (integrable_actualFiniteEpochReward f H ell z) (integrable_const B)
    (Eventually.of_forall (fun Z => (abs_le.mp (hb Z)).2))
  rw [condExp_const (clockFiltration.le j)] at hlo hhi
  filter_upwards [hlo, hhi] with Z hz0 hz1
  exact abs_le.mpr ⟨hz0, hz1⟩

theorem epochRewardDoob_increment_abs_le {f : RawState → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ z, |f z| ≤ B) (H ell : ℕ) (z : RawState) (j : ℕ) :
    ∀ᵐ Z ∂clockTapeLaw,
      |epochRewardDoob f H ell z (j + 1) Z - epochRewardDoob f H ell z j Z| ≤ 2 * B := by
  filter_upwards [epochRewardDoob_abs_le hB hf H ell z (j + 1),
    epochRewardDoob_abs_le hB hf H ell z j] with Z h1 h0
  have ht := abs_sub_le (epochRewardDoob f H ell z (j + 1) Z) 0
    (epochRewardDoob f H ell z j Z)
  simp only [sub_zero, zero_sub, abs_neg] at ht
  exact (ht.trans (add_le_add h1 h0)).trans_eq (by ring)

theorem epochRewardDoob_increment_conditional_zero (f : RawState → ℝ) (H ell : ℕ) (z : RawState) (j : ℕ) :
    clockTapeLaw[(fun Z => epochRewardDoob f H ell z (j + 1) Z - epochRewardDoob f H ell z j Z) |
      clockFiltration j] =ᵐ[clockTapeLaw] (fun _ => (0 : ℝ)) := by
  have hX := epochRewardDoob_martingale f H ell z
  have hs := condExp_sub (hX.integrable (j + 1)) (hX.integrable j) (clockFiltration j)
  have hnext := hX.condExp_ae_eq (Nat.le_succ j)
  have hcur := condExp_of_stronglyMeasurable (clockFiltration.le j) (hX.1 j) (hX.integrable j)
  rw [hcur] at hs
  change clockTapeLaw[(fun Z => epochRewardDoob f H ell z (j + 1) Z -
    epochRewardDoob f H ell z j Z) | clockFiltration j] =ᵐ[clockTapeLaw]
    (fun Z => clockTapeLaw[epochRewardDoob f H ell z (j + 1) | clockFiltration j] Z -
      epochRewardDoob f H ell z j Z) at hs
  filter_upwards [hs, hnext] with Z hZ heq
  rw [hZ, heq, sub_self]

/-- Exact finite-lag telescoping of the actual conditional reward. -/
theorem epochRewardDoob_lag_telescope (f : RawState → ℝ) (H ell : ℕ) (z : RawState)
    (j L : ℕ) (Z : Tape) :
    (∑ i ∈ Finset.range L,
      (epochRewardDoob f H ell z (j + i + 1) Z - epochRewardDoob f H ell z (j + i) Z)) =
      epochRewardDoob f H ell z (j + L) Z - epochRewardDoob f H ell z j Z := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show j + (L + 1) = j + L + 1 by omega]
    ring

/-- Nonnegative source Cesaro-prefix score, with actual low-level deletion.
The physical horizon remains fixed before taking the occupation limit. -/
def predictableScore (k L H : ℕ) (p : State) : ℝ≥0∞ :=
  if 2 * L < (p.level - 1) / 2 then ENNReal.ofReal |truncatedCesaroBias k L H (rawEmbed p)| else 0

def actualEpochScore (k L H : ℕ) (p : State) (v : ℕ) (Z : Tape) : ℝ≥0∞ :=
  ∑' r : ℕ, (epochCut p v r).indicator
    (fun W => predictableScore k L H (excursionState r p W)) Z

def actualPredictablePrefix (k L H : ℕ) (p : State) (m : ℕ) (Z : Tape) : ℝ≥0∞ :=
  ∑ v ∈ Finset.range m, actualEpochScore k L H p v Z

theorem measurable_actualEpochScore (k L H : ℕ) (p : State) (v : ℕ) :
    Measurable (actualEpochScore k L H p v) := by
  apply Measurable.tsum
  intro r
  exact ((measurable_from_top (f := predictableScore k L H)).comp
    (measurable_excursionState r p)).indicator (measurableSet_epochCut p v r)

theorem measurable_actualPredictablePrefix (k L H : ℕ) (p : State) (m : ℕ) :
    Measurable (actualPredictablePrefix k L H p m) :=
  Finset.measurable_sum _ (fun v _ => measurable_actualEpochScore k L H p v)

theorem actualPredictablePrefix_mono (k L H : ℕ) (p : State) (Z : Tape) :
    Monotone (fun m => actualPredictablePrefix k L H p m Z) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [actualPredictablePrefix, actualPredictablePrefix, Finset.sum_range_succ]
  exact le_self_add

/-- Exact actual expected-count occupation identity for the prefix score.
This supplies the dyadic consumer's numerator with its literal epoch laws,
retaining nonarrival and the source's ratio of expected counts. -/
theorem integral_actualPredictablePrefix (k L H : ℕ) (p : State) (m : ℕ) :
    (∫⁻ Z, actualPredictablePrefix k L H p m Z ∂clockTapeLaw) =
      ∑ v ∈ Finset.range m, ∫⁻ q, predictableScore k L H q ∂epochStateLaw p v := by
  unfold actualPredictablePrefix
  rw [lintegral_finsetSum _
    (fun v _ => measurable_actualEpochScore k L H p v)]
  apply Finset.sum_congr rfl
  intro v _
  unfold actualEpochScore
  change (∫⁻ Z, ∑' r : ℕ, (epochCut p v r).indicator
    (predictableScore k L H ∘ excursionState r p) Z ∂clockTapeLaw) = _
  rw [lintegral_tsum (fun r =>
    (((measurable_from_top (f := predictableScore k L H)).comp
      (measurable_excursionState r p)).indicator (measurableSet_epochCut p v r)).aemeasurable),
    epochStateLaw_eq_sum, lintegral_sum_measure]
  apply tsum_congr
  intro r
  rw [lintegral_indicator (measurableSet_epochCut p v r),
    lintegral_map (measurable_from_top (f := predictableScore k L H)) (measurable_excursionState r p)]
  rfl

theorem predictableScore_le (k L H : ℕ) (p : State) :
    predictableScore k L H p ≤ ENNReal.ofReal ((k : ℝ) + 1) := by
  unfold predictableScore
  split_ifs
  · exact ENNReal.ofReal_le_ofReal (truncatedCesaroBias_abs_le k L H _)
  · exact bot_le

theorem actualEpochScore_le (k L H : ℕ) (p : State) (v : ℕ) (Z : Tape) :
    actualEpochScore k L H p v Z ≤ ENNReal.ofReal ((k : ℝ) + 1) := by
  by_cases h : ∃ r, Z ∈ epochCut p v r
  · obtain ⟨r, hr⟩ := h
    have hzero (s : ℕ) (hs : s ≠ r) :
        (epochCut p v s).indicator (fun W => predictableScore k L H (excursionState s p W)) Z = 0 := by
      have hnot : Z ∉ epochCut p v s := by
        intro hz
        exact (Set.disjoint_left.mp (epochCut_pairwise_disjoint p v hs)) hz hr
      exact Set.indicator_of_notMem hnot _
    unfold actualEpochScore
    rw [tsum_eq_single r (fun s hs => hzero s hs), Set.indicator_of_mem hr]
    exact predictableScore_le k L H _
  · have hnot (r : ℕ) : Z ∉ epochCut p v r := fun hz => h ⟨r, hz⟩
    simp only [actualEpochScore, Set.indicator_of_notMem (hnot _), tsum_zero]
    exact bot_le

/-- Inclusive versus exclusive epoch cutoff costs exactly one bounded score,
with the existing expected-count normalizer still to be applied by consumers. -/
theorem actualPredictablePrefix_endpoint_payment (k L H : ℕ) (p : State) (m : ℕ) (Z : Tape) :
    actualPredictablePrefix k L H p (m + 1) Z ≤
      actualPredictablePrefix k L H p m Z + ENNReal.ofReal ((k : ℝ) + 1) := by
  rw [actualPredictablePrefix, Finset.sum_range_succ]
  exact add_le_add le_rfl (actualEpochScore_le k L H p m Z)

/-- The genuine finite source prefix is integrable in the nonnegative
moment sense, with all nonarrival weights retained. No survival conditioning. -/
theorem integral_actualPredictablePrefix_le (k L H : ℕ) (p : State) (m : ℕ) :
    (∫⁻ Z, actualPredictablePrefix k L H p m Z ∂clockTapeLaw) ≤
      (m : ℝ≥0∞) * ENNReal.ofReal ((k : ℝ) + 1) := by
  rw [integral_actualPredictablePrefix]
  calc
    _ ≤ ∑ v ∈ Finset.range m, ENNReal.ofReal ((k : ℝ) + 1) * epochStateLaw p v Set.univ := by
      apply Finset.sum_le_sum
      intro v _
      exact (lintegral_mono (fun q => predictableScore_le k L H q)).trans_eq (lintegral_const _)
    _ ≤ ∑ _v ∈ Finset.range m, ENNReal.ofReal ((k : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro v _
      have hmass : epochStateLaw p v Set.univ ≤ 1 := by
        rw [epochStateLaw_mass]
        exact prob_le_one
      exact (mul_le_mul_of_nonneg_left hmass bot_le).trans_eq (mul_one _)
    _ = _ := by simp

/-- The sharper prefix budget keeps the actual expected-count normalizer,
including every defective epoch mass, rather than replacing it by `m`. -/
theorem integral_actualPredictablePrefix_normalizer_le (k L H : ℕ) (p : State) (m : ℕ) :
    (∫⁻ Z, actualPredictablePrefix k L H p m Z ∂clockTapeLaw) ≤
      ENNReal.ofReal ((k : ℝ) + 1) * ENNReal.ofReal (epochNormalizer p m) := by
  have hmass (v : ℕ) : epochStateLaw p v Set.univ = epochLaw p v Set.univ := by
    rw [epochStateLaw_mass, epochLaw_mass]
  have hfinite : epochOccupation p m Set.univ ≠ ∞ :=
    ne_of_lt ((epochOccupation_mass_le p m).trans_lt (by simp))
  rw [epochNormalizer, ENNReal.ofReal_toReal hfinite, integral_actualPredictablePrefix]
  calc
    _ ≤ ∑ v ∈ Finset.range m,
        ENNReal.ofReal ((k : ℝ) + 1) * epochStateLaw p v Set.univ := by
      apply Finset.sum_le_sum
      intro v _
      exact (lintegral_mono (fun q => predictableScore_le k L H q)).trans_eq
        (lintegral_const _)
    _ = _ := by
      simp only [hmass, epochOccupation, sum_apply, Finset.mul_sum]

theorem epochRewardDoob_second_moment_le {f : RawState → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ z, |f z| ≤ B) (H ell : ℕ) (z : RawState) (j : ℕ) :
    (∫ Z, (epochRewardDoob f H ell z j Z - epochRewardDoob f H ell z 0 Z) ^ 2
      ∂clockTapeLaw) ≤ 4 * B ^ 2 := by
  have hb : ∀ᵐ Z ∂clockTapeLaw,
      (epochRewardDoob f H ell z j Z - epochRewardDoob f H ell z 0 Z) ^ 2 ≤ 4 * B ^ 2 := by
    filter_upwards [epochRewardDoob_abs_le hB hf H ell z j,
      epochRewardDoob_abs_le hB hf H ell z 0] with Z hj h0
    have htriangle := abs_sub_le (epochRewardDoob f H ell z j Z) 0
      (epochRewardDoob f H ell z 0 Z)
    simp only [sub_zero, zero_sub, abs_neg] at htriangle
    have hs := htriangle.trans (add_le_add hj h0)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hsq
    nlinarith
  have hX := epochRewardDoob_martingale f H ell z
  have hj := (hX.1 j).mono (clockFiltration.le j)
  have h0 := (hX.1 0).mono (clockFiltration.le 0)
  have hi : Integrable (fun Z => (epochRewardDoob f H ell z j Z -
      epochRewardDoob f H ell z 0 Z) ^ 2) clockTapeLaw := by
    apply Integrable.of_bound ((hj.sub h0).pow 2).aestronglyMeasurable (4 * B ^ 2)
    filter_upwards [hb] with Z hz
    change |(epochRewardDoob f H ell z j Z - epochRewardDoob f H ell z 0 Z) ^ 2| ≤ 4 * B ^ 2
    rwa [abs_of_nonneg (sq_nonneg _)]
  have h := integral_mono_ae hi (integrable_const (4 * B ^ 2)) hb
  simpa using h

theorem capped_epoch_reward_squared_maximal (k H ell : ℕ) (z : RawState) (eps : ℝ≥0) (N : ℕ) :
    (eps ^ 2) * clockTapeLaw {Z | ∃ j ≤ N, (eps : ℝ) ≤
      |epochRewardDoob (cappedBias k) H ell z j Z - epochRewardDoob (cappedBias k) H ell z 0 Z|} ≤
      ENNReal.ofReal (4 * ((k : ℝ) + 1) ^ 2) := by
  have hb := epochRewardDoob_abs_le (by positivity : 0 ≤ (k : ℝ) + 1)
    (cappedBias_abs_le k) H ell z
  have hmax := Collatz.N04MartingaleTools.bounded_martingale_squared_maximal
    (epochRewardDoob_martingale (cappedBias k) H ell z)
    (fun j => (hb j).mono (fun Z hz => by simpa only [Real.norm_eq_abs] using hz)) eps N
  exact hmax.trans (ENNReal.ofReal_le_ofReal (epochRewardDoob_second_moment_le
    (by positivity) (cappedBias_abs_le k) H ell z N))

theorem exists_dyadic_bracket (n v : ℕ) (hn : 0 < n) (hv : n ≤ v) :
    ∃ i : ℕ, 2 ^ i * n ≤ v ∧ v < 2 ^ (i + 1) * n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hvR : (n : ℝ) ≤ v := by exact_mod_cast hv
  have hx : (1 : ℝ) ≤ (v : ℝ) / n := (le_div_iff₀ hnR).mpr (by simpa using hvR)
  obtain ⟨i, hlo, hup⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  refine ⟨i, ?_, ?_⟩
  · have h := (le_div_iff₀ hnR).mp hlo
    exact_mod_cast h
  · have h := (div_lt_iff₀ hnR).mp hup
    exact_mod_cast h

/-- Source dyadic predictable-sum payment, before its expectation asymptotic
is inserted. Only monotonicity/nonnegativity and finite-prefix expectations
are premises; no relative-clock exceptional-event estimate is assumed. -/
theorem dyadic_predictable_prefix_payment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V : Ω → ℕ) (S : ℕ → Ω → ℝ)
    (hSmeas : ∀ m, Measurable (S m)) (hSint : ∀ m, Integrable (S m) μ)
    (hS0 : ∀ m w, 0 ≤ S m w) (hSmono : ∀ w, Monotone (fun m => S m w))
    (delta : ℝ) (hdelta : 0 < delta) (n : ℕ) (hn : 0 < n) :
    μ {w | n ≤ V w ∧ delta * ((V w : ℝ) + 1) < S (V w) w} ≤
      ∑' i : ℕ,
        ENNReal.ofReal (∫ w, S (2 ^ (i + 1) * n) w ∂μ) /
          ENNReal.ofReal (delta * ((2 ^ i * n : ℕ) : ℝ)) := by
  let A (i : ℕ) : Set Ω :=
    {w | delta * ((2 ^ i * n : ℕ) : ℝ) ≤ S (2 ^ (i + 1) * n) w}
  have hsub : {w | n ≤ V w ∧ delta * ((V w : ℝ) + 1) < S (V w) w} ⊆ ⋃ i, A i := by
    intro w hw
    obtain ⟨i, hlo, hup⟩ := exists_dyadic_bracket n (V w) hn hw.1
    have hmon := hSmono w (Nat.le_of_lt hup)
    have hloR : ((2 ^ i * n : ℕ) : ℝ) ≤ V w := by exact_mod_cast hlo
    have hd := mul_le_mul_of_nonneg_left (show ((2 ^ i * n : ℕ) : ℝ) ≤ (V w : ℝ) + 1 by linarith) hdelta.le
    exact Set.mem_iUnion.mpr ⟨i, hd.trans (hw.2.le.trans hmon)⟩
  apply (measure_mono hsub).trans
  apply (measure_iUnion_le A).trans
  apply tsum_le_tsum
  intro i
  let t : ℝ := delta * ((2 ^ i * n : ℕ) : ℝ)
  have ht : 0 < t := by
    unfold t
    have hp : 0 < 2 ^ i * n := Nat.mul_pos (by positivity) hn
    exact mul_pos hdelta (by exact_mod_cast hp)
  have hsubA : A i ⊆ {w | ENNReal.ofReal t ≤ ENNReal.ofReal (S (2 ^ (i + 1) * n) w)} := by
    intro w hw
    exact ENNReal.ofReal_le_ofReal hw
  have hmarkov := meas_ge_le_lintegral_div (μ := μ)
    ((hSmeas (2 ^ (i + 1) * n)).ennreal_ofReal.aemeasurable)
    (ne_of_gt (ENNReal.ofReal_pos.mpr ht)) ENNReal.ofReal_ne_top
  have hI := ofReal_integral_eq_lintegral_ofReal (hSint (2 ^ (i + 1) * n))
    (Eventually.of_forall (fun w => hS0 (2 ^ (i + 1) * n) w))
  rw [← hI] at hmarkov
  exact (measure_mono hsubA).trans hmarkov

/-- Nonnegative form of the same dyadic payment. This form directly consumes
the literal cut-sum prefix without a real-valued conversion or an integrability
supplier; its numerator is the actual nonnegative expectation. -/
theorem dyadic_nonnegative_prefix_payment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V : Ω → ℕ) (S : ℕ → Ω → ℝ≥0∞)
    (hSmeas : ∀ m, Measurable (S m))
    (hSmono : ∀ w, Monotone (fun m => S m w))
    (delta : ℝ) (hdelta : 0 < delta) (n : ℕ) (hn : 0 < n) :
    μ {w | n ≤ V w ∧ ENNReal.ofReal (delta * ((V w : ℝ) + 1)) < S (V w) w} ≤
      ∑' i : ℕ, (∫⁻ w, S (2 ^ (i + 1) * n) w ∂μ) /
        ENNReal.ofReal (delta * ((2 ^ i * n : ℕ) : ℝ)) := by
  let A (i : ℕ) : Set Ω :=
    {w | ENNReal.ofReal (delta * ((2 ^ i * n : ℕ) : ℝ)) ≤
      S (2 ^ (i + 1) * n) w}
  have hsub : {w | n ≤ V w ∧
      ENNReal.ofReal (delta * ((V w : ℝ) + 1)) < S (V w) w} ⊆ ⋃ i, A i := by
    intro w hw
    obtain ⟨i, hlo, hup⟩ := exists_dyadic_bracket n (V w) hn hw.1
    have hloR : ((2 ^ i * n : ℕ) : ℝ) ≤ V w := by exact_mod_cast hlo
    have hd := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (show ((2 ^ i * n : ℕ) : ℝ) ≤ (V w : ℝ) + 1 by linarith) hdelta.le)
    exact Set.mem_iUnion.mpr ⟨i, hd.trans (hw.2.le.trans
      (hSmono w (Nat.le_of_lt hup)))⟩
  apply (measure_mono hsub).trans
  apply (measure_iUnion_le A).trans
  apply tsum_le_tsum
  intro i
  have ht : 0 < delta * ((2 ^ i * n : ℕ) : ℝ) := by
    have hp : 0 < 2 ^ i * n := Nat.mul_pos (by positivity) hn
    exact mul_pos hdelta (by exact_mod_cast hp)
  exact meas_ge_le_lintegral_div (μ := μ) (hSmeas (2 ^ (i + 1) * n)).aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr ht)) ENNReal.ofReal_ne_top

/-- Actual chronological prefix payment with its exact epoch-state-law
numerators. No FC, Haar refresh, survival conditioning, or asymptotic clock
estimate is a premise. The lifetime adapter can substitute the actual `V`. -/
theorem actual_predictable_prefix_dyadic_payment (k L H : ℕ) (p : State)
    (V : Tape → ℕ) (delta : ℝ) (hdelta : 0 < delta) (n : ℕ) (hn : 0 < n) :
    clockTapeLaw {Z | n ≤ V Z ∧ ENNReal.ofReal (delta * ((V Z : ℝ) + 1)) <
      actualPredictablePrefix k L H p (V Z) Z} ≤
      ∑' i : ℕ,
        (∑ v ∈ Finset.range (2 ^ (i + 1) * n),
          ∫⁻ q, predictableScore k L H q ∂epochStateLaw p v) /
          ENNReal.ofReal (delta * ((2 ^ i * n : ℕ) : ℝ)) := by
  have h := dyadic_nonnegative_prefix_payment clockTapeLaw V
    (actualPredictablePrefix k L H p) (measurable_actualPredictablePrefix k L H p)
    (actualPredictablePrefix_mono k L H p) delta hdelta n hn
  simpa only [integral_actualPredictablePrefix] using h

end
end Collatz.N04LaggedBiasControl
