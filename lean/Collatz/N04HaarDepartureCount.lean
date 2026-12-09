import Collatz.N04CanonicalHaarTail
import Collatz.N04DepartureMoments

/-!
# Literal Haar all-departure count and the canonical tail coefficient

The observable sums the actual departure indicator over every raw state of
the Haar seed process from `(0,1)`. It counts departures inside compact
trial words as well. The extended count is defined on every seed, including
nonabsorbing seeds; its real version is used only after proving almost-sure
finite integer interpretation and finite expectation.

This binds the Haar `E[M]` of written source 12ee49db to the accepted finite
Haar/tape state law and the existing canonical tape departure moment. It
introduces no new departure law or count-moment supplier.
-/

namespace Collatz.N04HaarDepartureCount

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockMartingale
open Collatz.N04StoppedHoldingMoments Collatz.N04CanonicalTapeLaw
open Collatz.N04DepartureLawTransfer Collatz.N04AEDepartureLawTransfer
open Collatz.N04DepartureMoments Collatz.N04CanonicalHaarTail
open scoped BigOperators ENNReal Topology Classical

local instance haarCountMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance haarCountBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

/-- Literal Haar departures before the deterministic raw horizon. -/
def haarPrefixDepartureCount (N : ℕ) (x : Z2) : ℕ :=
  ∑ r ∈ Finset.range N, canonicalDeparture (stateAt 0 1 x r)

/-- All raw departures of the canonical Haar seed process. An infinite
count is retained as infinity, before the almost-sure finiteness proof. -/
def haarAllDepartureCount (x : Z2) : ℝ≥0∞ :=
  ∑' r : ℕ, ENNReal.ofReal (departureReward (stateAt 0 1 x r))

/-- Real-valued version of the literal all-departure count. Its exceptional
infinity-to-zero totalization is discharged by `haarCount_integer_ae`. -/
def haarDepartureCount (x : Z2) : ℝ := (haarAllDepartureCount x).toReal

def tapeAllDepartureCount (Z : Tape) : ℝ≥0∞ :=
  ∑' r : ℕ, ENNReal.ofReal (departureReward (canonicalPath r Z))

/-- The definition is exactly the sum of actual natural departure marks. -/
theorem haarAllDepartureCount_eq_tsum (x : Z2) :
    haarAllDepartureCount x =
      ∑' r : ℕ, (canonicalDeparture (stateAt 0 1 x r) : ℝ≥0∞) := by
  simp only [haarAllDepartureCount, departureReward, ENNReal.ofReal_natCast]

theorem measurable_haarDepartureTerm (r : ℕ) :
    Measurable (fun x : Z2 => departureReward (stateAt 0 1 x r)) := by
  simp_rw [stateAt_eq_residue]
  exact (measurable_of_finite (fun a : ZMod (2 ^ r) =>
    departureReward (integerStateAt 0 1 (a.val : ℤ) r))).comp
      (continuous_toZModPow r).measurable

theorem integrable_haarDepartureTerm (r : ℕ) :
    Integrable (fun x : Z2 => departureReward (stateAt 0 1 x r)) haar := by
  apply Integrable.of_bound (measurable_haarDepartureTerm r).aestronglyMeasurable 1
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (departureReward_nonneg _)]
    unfold departureReward
    exact_mod_cast canonicalDeparture_le_one (stateAt 0 1 x r))

theorem measurable_tapeDepartureTerm (r : ℕ) :
    Measurable (fun Z : Tape => departureReward (canonicalPath r Z)) := by
  simpa only [canonicalPath_eq_driverRun] using
    measurable_driverReward advance r (⟨0, 1⟩ : State) departureReward

theorem integrable_tapeDepartureTerm (r : ℕ) :
    Integrable (fun Z : Tape => departureReward (canonicalPath r Z)) clockTapeLaw := by
  simpa only [canonicalPath_eq_driverRun] using
    integrable_driverReward advance r (⟨0, 1⟩ : State) departureReward

theorem measurable_haarAllDepartureCount : Measurable haarAllDepartureCount :=
  Measurable.tsum (fun r => (measurable_haarDepartureTerm r).ennreal_ofReal)

theorem measurable_haarDepartureCount : Measurable haarDepartureCount :=
  measurable_haarAllDepartureCount.ennreal_toReal

theorem haar_departures_after_absorption_zero (x : Z2) (N r : ℕ)
    (hN : stateAt 0 1 x N = absorbed) (hr : N ≤ r) :
    canonicalDeparture (stateAt 0 1 x r) = 0 := by
  have hstate := stateAt_absorbed_add 0 1 x N (r - N) hN
  rw [Nat.add_sub_of_le hr] at hstate
  simp [hstate, canonicalDeparture, absorbed]

/-- At any genuine absorption horizon, the all-departure sum is precisely
the natural raw prefix count. Every later departure mark is zero. -/
theorem haarAllDepartureCount_at_absorption (x : Z2) (N : ℕ)
    (hN : stateAt 0 1 x N = absorbed) :
    haarAllDepartureCount x = (haarPrefixDepartureCount N x : ℝ≥0∞) := by
  rw [haarAllDepartureCount_eq_tsum,
    tsum_eq_sum (s := Finset.range N) (fun r hr => by
      have hrN : N ≤ r := Nat.le_of_not_gt (fun h => hr (Finset.mem_range.mpr h))
      rw [haar_departures_after_absorption_zero x N r hN hrN]
      simp)]
  simp only [haarPrefixDepartureCount, Nat.cast_sum]

theorem haarDepartureCount_at_absorption (x : Z2) (N : ℕ)
    (hN : stateAt 0 1 x N = absorbed) :
    haarDepartureCount x = (haarPrefixDepartureCount N x : ℝ) := by
  rw [haarDepartureCount, haarAllDepartureCount_at_absorption x N hN]
  simp

/-- The actual Haar count is almost everywhere finite and integer-valued,
with its integer equal to all departures before an actual absorption time. -/
theorem haarCount_integer_ae :
    ∀ᵐ x : Z2 ∂haar, ∃ N : ℕ, stateAt 0 1 x N = absorbed ∧
      haarAllDepartureCount x = (haarPrefixDepartureCount N x : ℝ≥0∞) ∧
      haarDepartureCount x = (haarPrefixDepartureCount N x : ℝ) := by
  filter_upwards [haar_absorption 0 1] with x hx
  obtain ⟨N, hN⟩ := hx
  exact ⟨N, hN, haarAllDepartureCount_at_absorption x N hN,
    haarDepartureCount_at_absorption x N hN⟩

theorem haarAllDepartureCount_lt_top_ae : ∀ᵐ x : Z2 ∂haar, haarAllDepartureCount x < ∞ := by
  filter_upwards [haarCount_integer_ae] with x hx
  obtain ⟨N, _, hN, _⟩ := hx
  rw [hN]
  finiteness

theorem tapeAllDepartureCount_ae :
    tapeAllDepartureCount =ᵐ[clockTapeLaw]
      (fun Z => ENNReal.ofReal (canonicalFiniteDepartureCount Z : ℝ)) := by
  filter_upwards [canonicalAbsorbs_ae] with Z hZ
  have hN := canonicalAbsorptionTime_hits Z hZ
  unfold tapeAllDepartureCount
  rw [tsum_eq_sum (s := Finset.range (canonicalAbsorptionTime Z)) (fun r hr => by
    have hrN : canonicalAbsorptionTime Z ≤ r := by
      exact Nat.le_of_not_gt (fun h => hr (Finset.mem_range.mpr h))
    have hs := canonicalPath_absorbed_add (canonicalAbsorptionTime Z)
      (r - canonicalAbsorptionTime Z) Z hN
    rw [Nat.add_sub_of_le hrN] at hs
    simp only [hs, departureReward_absorbed, ENNReal.ofReal_zero])]
  simp only [departureReward, ENNReal.ofReal_natCast]
  simp only [canonicalFiniteDepartureCount, canonicalDepartureCount, Nat.cast_sum]

/-- Exact one-time law for the actual departure mark, before Tonelli. -/
theorem lintegral_haarDepartureTerm_eq_tape (r : ℕ) :
    (∫⁻ x : Z2, ENNReal.ofReal (departureReward (stateAt 0 1 x r)) ∂haar) =
      ∫⁻ Z, ENNReal.ofReal (departureReward (canonicalPath r Z)) ∂clockTapeLaw := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_haarDepartureTerm r)
    (Eventually.of_forall (fun x => departureReward_nonneg (stateAt 0 1 x r))),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_tapeDepartureTerm r)
    (Eventually.of_forall (fun Z => departureReward_nonneg (canonicalPath r Z)))]
  congr 1
  simpa only [canonicalPath_eq_driverRun] using
    integral_haar_eq_tape r (⟨0, 1⟩ : State) departureReward

/-- Tonelli transfers the whole literal count, without a finite-mean Haar
count premise and without replacing a selected-departure law. -/
theorem lintegral_haarAllDepartureCount_eq_tape :
    (∫⁻ x : Z2, haarAllDepartureCount x ∂haar) =
      ∫⁻ Z, tapeAllDepartureCount Z ∂clockTapeLaw := by
  unfold haarAllDepartureCount tapeAllDepartureCount
  rw [lintegral_tsum (fun r => (measurable_haarDepartureTerm r).ennreal_ofReal.aemeasurable),
    lintegral_tsum (fun r => (measurable_tapeDepartureTerm r).ennreal_ofReal.aemeasurable)]
  exact tsum_congr lintegral_haarDepartureTerm_eq_tape

theorem lintegral_haarAllDepartureCount_eq_tape_mean :
    (∫⁻ x : Z2, haarAllDepartureCount x ∂haar) =
      ENNReal.ofReal (∫ Z, (canonicalFiniteDepartureCount Z : ℝ) ∂clockTapeLaw) := by
  rw [lintegral_haarAllDepartureCount_eq_tape, lintegral_congr_ae tapeAllDepartureCount_ae]
  exact (ofReal_integral_eq_lintegral_ofReal canonical_departure_moments.2.1
    (Eventually.of_forall (fun Z => Nat.cast_nonneg (canonicalFiniteDepartureCount Z)))).symm

theorem integrable_haarDepartureCount : Integrable haarDepartureCount haar := by
  apply integrable_toReal_of_lintegral_ne_top measurable_haarAllDepartureCount.aemeasurable
  rw [lintegral_haarAllDepartureCount_eq_tape_mean]
  exact ENNReal.ofReal_ne_top

/-- Named coefficient bridge: Haar E[M] equals the already established
tape E[M] for the all-departure observer. -/
theorem integral_haarDepartureCount_eq_tape :
    (∫ x : Z2, haarDepartureCount x ∂haar) =
      ∫ Z, (canonicalFiniteDepartureCount Z : ℝ) ∂clockTapeLaw := by
  change (∫ x : Z2, (haarAllDepartureCount x).toReal ∂haar) = _
  rw [integral_toReal measurable_haarAllDepartureCount.aemeasurable
    haarAllDepartureCount_lt_top_ae, lintegral_haarAllDepartureCount_eq_tape_mean,
    ENNReal.toReal_ofReal (integral_nonneg (fun Z => Nat.cast_nonneg (canonicalFiniteDepartureCount Z)))]

theorem haar_departure_mean_at_least_one : 1 ≤ ∫ x : Z2, haarDepartureCount x ∂haar := by
  rw [integral_haarDepartureCount_eq_tape]
  exact canonical_departure_moments.1

/-- Canonical physical Haar survival with the coefficient expressed as
the expectation of the literal Haar all-departure count. -/
theorem canonical_haar_tail_with_haar_departure_mean :
    Tendsto (fun t => Real.sqrt t * haar.real
      {x : Z2 | stateAt 0 1 x (Nat.floor t) ≠ absorbed}) atTop
      (𝓝 (2 * (∫ x : Z2, haarDepartureCount x ∂haar) / Real.sqrt Real.pi)) := by
  rw [integral_haarDepartureCount_eq_tape]
  exact canonical_haar_absorption_tail

end
end Collatz.N04HaarDepartureCount
