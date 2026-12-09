import Collatz.N04CanonicalClockDecomposition
import Collatz.N04PhysicalExcursionBudget

/-!
# Canonical physical tail assembly with an explicit one-excursion premise

The count is modified only outside the full-measure chronology event.
Lengths, deadlines, offsets and coasts remain the literal observables. The
assembled clock is transferred back by the actual AE clock decomposition.
No pointwise decomposition on exceptional tapes is asserted.
-/

namespace Collatz.N04CanonicalTailAssembly

noncomputable section

open Set Filter MeasureTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale
open Collatz.N04StoppedFreshTape Collatz.N04StoppedHoldingMoments
open Collatz.N04ExcursionProcess Collatz.N04ExcursionTruncatedBudget
open Collatz.N04DepartureLawTransfer Collatz.N04AEDepartureLawTransfer
open Collatz.N04DeparturePayloads Collatz.N04DepartureMoments
open Collatz.N04PhysicalExcursionBudget Collatz.N04CanonicalClockDecomposition
open Collatz.N04RandomSumComposition
open scoped Classical BigOperators Topology

/-- The literal physical ONE-excursion tail limit, for every fixed signed
odd integer. This is the remaining upstream premise, not the final tail. -/
def PhysicalOneExcursionLimit : Prop :=
  ∀ x : OddOffset,
    Tendsto (fun t => Real.sqrt t * N04AEDepartureLawTransfer.tailProbability excursionLength t x) atTop
      (𝓝 (2 / Real.sqrt Real.pi))

set_option maxHeartbeats 1000000 in
/-- The finite positive-clock budget controls the literal first-return tail.
This avoids assuming any uniform onset for the one-excursion limit. -/
theorem physical_tail_bound : ∀ t x,
    Real.sqrt t * N04AEDepartureLawTransfer.tailProbability excursionLength t x ≤ 85 := by
  intro t x
  have hp1 : N04AEDepartureLawTransfer.tailProbability excursionLength t x ≤ 1 :=
    (N04AEDepartureLawTransfer.tailProbability_bounds excursionLength t x).2
  by_cases ht1 : 1 ≤ t
  · have ht : 0 < t := by linarith
    let E : Set Tape := {W | t < excursionLength x W}
    have hE : MeasurableSet E := measurableSet_lt measurable_const
      (measurable_excursionLength.comp (measurable_const.prodMk measurable_id))
    have hpay : ∀ᵐ W ∂clockTapeLaw,
        E.indicator (fun _ => t) W ≤ departedPositiveClock (Nat.ceil t) x W := by
      filter_upwards [returns_ae x] with W hret
      by_cases hW : W ∈ E
      · rw [Set.indicator_of_mem hW]
        have hr := firstReturn_ge_two x W hret
        have hspec := firstReturn_spec x W hret
        have hsub : firstReturn (x, W) - 1 + 1 = firstReturn (x, W) := by omega
        have hzero : (excursionState (firstReturn (x, W) - 1)
            (departedState (x : ℤ) W) (shift 1 W)).level = 0 := by
          rw [departed_state_matches_first_return x W _ (by omega), hsub]
          exact hspec.2
        have hpos : ∀ k < firstReturn (x, W) - 1,
            0 < (excursionState k (departedState (x : ℤ) W) (shift 1 W)).level := by
          intro k hk
          rw [departed_state_matches_first_return x W k (by omega)]
          exact firstReturn_intermediate_positive x W (by omega) (by omega)
        unfold departedPositiveClock
        rw [positive_clock_eq_min _ _ _ _ hzero hpos, Nat.cast_min]
        have hrt : t < (firstReturn (x, W) : ℝ) := hW
        have hcast : ((firstReturn (x, W) - 1 : ℕ) : ℝ) + 1 =
            (firstReturn (x, W) : ℝ) := by exact_mod_cast hsub
        have hc := Nat.le_ceil t
        rcases le_total (Nat.ceil t : ℝ) ((firstReturn (x, W) - 1 : ℕ) : ℝ) with h | h
        · rw [min_eq_left h]
          linarith
        · rw [min_eq_right h]
          linarith
      · rw [Set.indicator_of_notMem hW]
        exact departedPositiveClock_nonneg _ _ _
    have hpayInt := integral_mono_ae ((integrable_const t).indicator hE)
      (integrable_departedPositiveClock (Nat.ceil t) x) hpay
    rw [integral_indicator hE, integral_const, integral_departedPositiveClock] at hpayInt
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hpayInt
    have hn : 0 < Nat.ceil t := Nat.ceil_pos.mpr ht
    have hb (b : Bool) :
        (∫ W, pathCount positiveTimeReward (Nat.ceil t)
          (advance ⟨0, (x : ℤ)⟩ b) W ∂clockTapeLaw) ≤
          42 * Real.sqrt (2 * (Nat.ceil t : ℝ)) := by
      have hl : (advance ⟨0, (x : ℤ)⟩ b).level = 1 := by
        cases b <;> simp [advance, x.property]
      have heq : advance ⟨0, (x : ℤ)⟩ b =
          ⟨1, (advance ⟨0, (x : ℤ)⟩ b).offset⟩ := by
        cases hq : advance ⟨0, (x : ℤ)⟩ b
        simp only [hq] at hl
        simp [hl]
      rw [heq]
      exact finite_actual_positive_clock _ hn _
    have hs : Real.sqrt (2 * (Nat.ceil t : ℝ)) ≤ 2 * Real.sqrt t := by
      have hc := Nat.ceil_lt_add_one ht.le
      have h := Real.sqrt_le_sqrt (show 2 * (Nat.ceil t : ℝ) ≤ 4 * t by linarith)
      have heq : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      exact h.trans_eq heq
    have hs1 : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht1
    have htp : t * N04AEDepartureLawTransfer.tailProbability excursionLength t x ≤ 85 * Real.sqrt t := by
      change clockTapeLaw.real E * t ≤ _ at hpayInt
      change t * clockTapeLaw.real E ≤ _
      nlinarith [hb false, hb true]
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hpaid : Real.sqrt t * (Real.sqrt t *
        N04AEDepartureLawTransfer.tailProbability excursionLength t x) ≤ Real.sqrt t * 85 := by
      calc
        _ = t * N04AEDepartureLawTransfer.tailProbability excursionLength t x := by
          rw [← mul_assoc, Real.mul_self_sqrt ht.le]
        _ ≤ 85 * Real.sqrt t := htp
        _ = _ := mul_comm _ _
    exact (mul_le_mul_iff_right₀ hs0).mp hpaid
  · have hs : Real.sqrt t ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show t ≤ 1 by linarith)
    have h := mul_le_mul_of_nonneg_left hp1 (Real.sqrt_nonneg t)
    nlinarith

/-- Increasing the uniform constant changes only the truncated finite test. -/
theorem finiteDepartureLaw_mono {Ω D : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → ℕ) (R B : ℕ → Ω → ℝ) (d : ℕ → Ω → D)
    (φ : ℝ → D → ℝ) {C C' : ℝ} (h : FiniteDepartureLaw μ M R B d φ C)
    (hCC : C ≤ C') : FiniteDepartureLaw μ M R B d φ C' := by
  refine ⟨h.big, h.gated, h.marked, ?_⟩
  intro n t ht
  apply (h.small n t ht).trans
  have hmi : 0 ≤ ∫ ω, ((min (M ω) n : ℕ) : ℝ) ∂μ :=
    integral_nonneg (fun _ => Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : 2 * C ≤ 2 * C') (Real.sqrt_nonneg t)) hmi

/-- Finite departure identities are unchanged by an AE equal count. In
particular this transport does not postselect the predeparture source. -/
theorem finiteDepartureLaw_count_congr {Ω D : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M M' : Ω → ℕ) (R B : ℕ → Ω → ℝ) (d : ℕ → Ω → D)
    (φ : ℝ → D → ℝ) (C : ℝ) (hM : M' =ᵐ[μ] M)
    (h : FiniteDepartureLaw μ M R B d φ C) :
    FiniteDepartureLaw μ M' R B d φ C := by
  have hp (f : ℕ → Ω → ℝ) (n : ℕ) :
      (∫ ω, prefixSum M' f n ω ∂μ) = ∫ ω, prefixSum M f n ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [hM] with ω hω
    simp only [prefixSum, hω]
  have ha (i : ℕ) (t : ℝ) : μ.real (activeLong M' R i t) = μ.real (activeLong M R i t) := by
    apply measureReal_congr
    filter_upwards [hM] with ω hω
    change (i < M' ω ∧ t < R i ω) ↔ (i < M ω ∧ t < R i ω)
    rw [hω]
  have hg (i : ℕ) (t : ℝ) : μ.real (gatedLong M' R B i t) = μ.real (gatedLong M R B i t) := by
    apply measureReal_congr
    filter_upwards [hM] with ω hω
    change (i < M' ω ∧ B i ω ≤ t ∧ t < R i ω) ↔
      (i < M ω ∧ B i ω ≤ t ∧ t < R i ω)
    rw [hω]
  have hl (i : ℕ) (t : ℝ) : μ.real (laterLong M' R i t) = μ.real (laterLong M R i t) := by
    apply measureReal_congr
    filter_upwards [hM] with ω hω
    change (i < M' ω ∧ earlierLong R i t ω ∧ t < R i ω) ↔
      (i < M ω ∧ earlierLong R i t ω ∧ t < R i ω)
    rw [hω]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n t ht
    simp_rw [ha, hp]
    exact h.big n t ht
  · intro n t ht
    simp_rw [hg, hp]
    exact h.gated n t ht
  · intro n t ht
    simp_rw [hl, hp]
    exact h.marked n t ht
  · intro n t ht
    rw [hp]
    have hc : (∫ ω, ((min (M' ω) n : ℕ) : ℝ) ∂μ) =
        ∫ ω, ((min (M ω) n : ℕ) : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hM] with ω hω
      rw [hω]
    rw [hc]
    exact h.small n t ht

def goodChronology : Set Tape := {Z | ∀ i j, i < j → j < canonicalFiniteDepartureCount Z →
  departureDeadline i Z + actualExcursionLength i Z ≤ departureDeadline j Z}

theorem measurableSet_goodChronology : MeasurableSet goodChronology := by
  have heq : goodChronology = ⋂ i : ℕ, ⋂ j : ℕ,
      {Z | i < j → j < canonicalFiniteDepartureCount Z →
        departureDeadline i Z + actualExcursionLength i Z ≤ departureDeadline j Z} := by
    ext Z
    simp only [goodChronology, mem_ofPred_eq, mem_iInter]
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases hij : i < j
  · have heq : {Z | i < j → j < canonicalFiniteDepartureCount Z →
        departureDeadline i Z + actualExcursionLength i Z ≤ departureDeadline j Z} =
      {Z | j < canonicalFiniteDepartureCount Z}ᶜ ∪
        {Z | departureDeadline i Z + actualExcursionLength i Z ≤ departureDeadline j Z} := by
      ext Z
      simp only [hij, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or,
        not_true_eq_false, false_or]
    rw [heq]
    exact (measurableSet_lt measurable_const measurable_canonicalFiniteDepartureCount).compl.union
      (measurableSet_le ((measurable_departureDeadline i).add (measurable_actualExcursionLength i))
        (measurable_departureDeadline j))
  · simp only [hij, false_implies, ofPred_true]
    exact MeasurableSet.univ

theorem goodChronology_ae : ∀ᵐ Z ∂clockTapeLaw, Z ∈ goodChronology :=
  canonical_departure_chronology

def assembledCount (Z : Tape) : ℕ :=
  if Z ∈ goodChronology then canonicalFiniteDepartureCount Z else 0

theorem assembledCount_ae : assembledCount =ᵐ[clockTapeLaw] canonicalFiniteDepartureCount := by
  filter_upwards [goodChronology_ae] with Z hZ
  simp only [assembledCount, hZ, ite_true]

theorem measurable_assembledCount : Measurable assembledCount :=
  Measurable.ite measurableSet_goodChronology measurable_canonicalFiniteDepartureCount measurable_const

def assembledClock (Z : Tape) : ℝ :=
  stoppedSum assembledCount actualExcursionLength Z + totalCoast Z

theorem assembledClock_ae : assembledClock =ᵐ[clockTapeLaw]
    (fun Z => (canonicalAbsorptionTime Z : ℝ)) := by
  filter_upwards [assembledCount_ae, canonical_clock_decomposition] with Z hM hA
  simpa only [assembledClock, stoppedSum, hM] using hA.symm

theorem assembled_chronology (i j : ℕ) (Z : Tape) (hij : i < j) (hj : j < assembledCount Z) :
    departureDeadline i Z + actualExcursionLength i Z ≤ departureDeadline j Z := by
  by_cases hZ : Z ∈ goodChronology
  · have hcount : assembledCount Z = canonicalFiniteDepartureCount Z := by
      simp only [assembledCount, hZ, ite_true]
    exact hZ i j hij (by simpa only [hcount] using hj)
  · simp only [assembledCount, hZ, ite_false] at hj
    omega

theorem measurable_markedSquare (t : ℝ) :
    Measurable (N04RandomSumTail.markedSquare assembledCount actualExcursionLength t) := by
  have hE : MeasurableSet {Z | ∃ i < assembledCount Z, t < actualExcursionLength i Z} := by
    have heq : {Z | ∃ i < assembledCount Z, t < actualExcursionLength i Z} =
        ⋃ i : ℕ, {Z | i < assembledCount Z ∧ t < actualExcursionLength i Z} := by
      ext Z
      simp only [mem_ofPred_eq, mem_iUnion]
    rw [heq]
    exact MeasurableSet.iUnion (fun i =>
      (measurableSet_lt measurable_const measurable_assembledCount).inter
        (measurableSet_lt measurable_const (measurable_actualExcursionLength i)))
  exact Measurable.ite hE
    (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_assembledCount).pow_const 2)
    measurable_const

/-- All random-sum obligations are supplied by actual canonical source
theorems. Only the named one-excursion asymptotic remains explicit. -/
theorem canonical_assembly (hlim : PhysicalOneExcursionLimit) :
    AssemblyPremises clockTapeLaw assembledCount actualExcursionLength departureDeadline
      departureOffset assembledClock totalCoast (N04AEDepartureLawTransfer.tailProbability excursionLength)
      (2 / Real.sqrt Real.pi) 85 := by
  have hm : (fun Z => (assembledCount Z : ℝ)) =ᵐ[clockTapeLaw]
      (fun Z => (canonicalFiniteDepartureCount Z : ℝ)) := by
    filter_upwards [assembledCount_ae] with Z hZ
    rw [hZ]
  have hm2 : (fun Z => (assembledCount Z : ℝ) ^ 2) =ᵐ[clockTapeLaw]
      (fun Z => (canonicalFiniteDepartureCount Z : ℝ) ^ 2) := by
    filter_upwards [hm] with Z hZ
    rw [hZ]
  refine {
    law := finiteDepartureLaw_count_congr clockTapeLaw canonicalFiniteDepartureCount assembledCount
      actualExcursionLength departureDeadline departureOffset (N04AEDepartureLawTransfer.tailProbability excursionLength) 85
      assembledCount_ae (finiteDepartureLaw_mono _ _ _ _ _ _ canonical_finiteDepartureLaw (by norm_num))
    measurableCount := measurable_assembledCount
    meanCount := (integrable_congr hm).mpr canonical_count_integrable.1
    secondCount := (integrable_congr hm2).mpr canonical_count_square_integrable.1
    measurableExcursion := measurable_actualExcursionLength
    measurableDeadline := measurable_departureDeadline
    measurableTail := fun t i =>
      (N04AEDepartureLawTransfer.measurable_tailProbability measurable_excursionLength t).comp
        (measurable_departureOffset i)
    measurableMark := fun t => (measurable_markedSquare t).aestronglyMeasurable
    excursionNonneg := actualExcursionLength_nonneg
    deadlineNonneg := departureDeadline_nonneg
    chronology := assembled_chronology
    coastNonneg := totalCoast_nonneg
    meanCoast := canonical_totalCoast_integrable.1
    totalClock := fun _ => rfl
    constantNonneg := by norm_num
    tailNonneg := fun _ _ => measureReal_nonneg
    tailBound := physical_tail_bound
    excursionLimit := hlim }

/-- Canonical physical coefficient, conditional ONLY on the literal
ONE-excursion limit. M/M², coasts, finite tests and chronology are discharged. -/
theorem canonical_physical_coefficient (hlim : PhysicalOneExcursionLimit) :
    Tendsto (fun t => Real.sqrt t * clockTapeLaw.real
      {Z | t < (canonicalAbsorptionTime Z : ℝ)}) atTop
      (𝓝 (2 * (∫ Z, (canonicalFiniteDepartureCount Z : ℝ) ∂clockTapeLaw) /
        Real.sqrt Real.pi)) := by
  have h := physical_coefficient_from_finite_laws clockTapeLaw assembledCount
    actualExcursionLength departureDeadline departureOffset assembledClock totalCoast
    (N04AEDepartureLawTransfer.tailProbability excursionLength) 85 (canonical_assembly hlim)
  have hm : (∫ Z, (assembledCount Z : ℝ) ∂clockTapeLaw) =
      ∫ Z, (canonicalFiniteDepartureCount Z : ℝ) ∂clockTapeLaw := by
    apply integral_congr_ae
    filter_upwards [assembledCount_ae] with Z hZ
    rw [hZ]
  rw [hm] at h
  apply h.congr'
  apply Eventually.of_forall
  intro t
  dsimp only
  congr 1
  apply measureReal_congr
  filter_upwards [assembledClock_ae] with Z hZ
  rw [hZ]

end
end Collatz.N04CanonicalTailAssembly
