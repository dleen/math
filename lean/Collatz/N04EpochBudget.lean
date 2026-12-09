import Collatz.N04EpochOccupation
import Mathlib

/-!
# Finite-horizon budgets for literal epoch occupation

The live measures and killed kernel are the concrete objects of
`N04EpochOccupation`. A measurable nonnegative potential with one-step drift
on the complement of the section controls their entire occupation sum. No
finite-return or target-stationarity premise is assumed in the drift adapter.

The final arithmetic potential constructor still takes horizontal holding
drift and the odd-level holding cap as explicit supplier hypotheses. These
are separate from the exact finite-horizon integration argument.
-/

namespace Collatz.N04EpochOccupation

noncomputable section

open Set MeasureTheory ProbabilityTheory Function Filter
open Collatz.ShortcutPair Collatz.N04RawCompact
open scoped ENNReal ProbabilityTheory

local instance budgetMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance budgetBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

/-- The killed one-step expectation of a nonnegative potential. -/
def killedPotential (V : RawState → ℝ≥0∞) (z : RawState) : ℝ≥0∞ :=
  ∫⁻ y, V y ∂killedKernel z

/-- Exactly the stopped unit drift needed away from the epoch section. -/
def KilledUnitDrift (V : RawState → ℝ≥0∞) : Prop :=
  ∀ z, z ∉ epochSection → 1 + killedPotential V z ≤ V z

theorem alive_succ_eq_killed_comp (η : Measure RawState) (n : ℕ) :
    alive η (n + 1) = killedKernel ∘ₘ alive η n := by
  rw [killedKernel, restrict_comp]
  rfl

theorem ae_alive_succ_outside (η : Measure RawState) (n : ℕ) :
    ∀ᵐ z ∂alive η (n + 1), z ∉ epochSection := by
  change ∀ᵐ z ∂(rawKernel ∘ₘ alive η n).restrict epochSectionᶜ,
    z ∈ epochSectionᶜ
  exact self_mem_ae_restrict measurableSet_epochSection.compl

theorem lintegral_alive_succ (η : Measure RawState) (V : RawState → ℝ≥0∞)
    (hV : Measurable V) (n : ℕ) :
    (∫⁻ z, V z ∂alive η (n + 1)) =
      ∫⁻ z, killedPotential V z ∂alive η n := by
  rw [alive_succ_eq_killed_comp]
  exact Measure.lintegral_bind killedKernel.aemeasurable hV.aemeasurable

/-- An integrated drift step retains the complete terminal potential. -/
theorem alive_step_budget (η : Measure RawState) (V : RawState → ℝ≥0∞)
    (hV : Measurable V) (hdrift : KilledUnitDrift V) (n : ℕ) :
    alive η (n + 1) univ + (∫⁻ z, V z ∂alive η (n + 2)) ≤
      ∫⁻ z, V z ∂alive η (n + 1) := by
  have hnext := lintegral_alive_succ η V hV (n + 1)
  have hsum : (∫⁻ z, (1 : ℝ≥0∞) + killedPotential V z ∂alive η (n + 1)) =
      alive η (n + 1) univ + (∫⁻ z, killedPotential V z ∂alive η (n + 1)) := by
    rw [lintegral_add_left measurable_const]
    simp only [lintegral_const, one_mul]
  rw [hnext, ← hsum]
  exact lintegral_mono_ae ((ae_alive_succ_outside η n).mono fun z hz => hdrift z hz)

/-- Every finite horizon is paid before passing to the countable occupation.
This theorem allows infinite potentials and needs no a priori integrability. -/
theorem finite_horizon_budget (η : Measure RawState) (V : RawState → ℝ≥0∞)
    (hV : Measurable V) (hdrift : KilledUnitDrift V) (N : ℕ) :
    (∑ i ∈ Finset.range N, alive η (i + 1) univ) +
      (∫⁻ z, V z ∂alive η (N + 1)) ≤ ∫⁻ z, V z ∂alive η 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      calc
        (∑ i ∈ Finset.range N, alive η (i + 1) univ) +
            alive η (N + 1) univ + (∫⁻ z, V z ∂alive η (N + 1 + 1)) =
            (∑ i ∈ Finset.range N, alive η (i + 1) univ) +
              (alive η (N + 1) univ + (∫⁻ z, V z ∂alive η (N + 2))) := by
                rw [add_assoc]
        _ ≤ (∑ i ∈ Finset.range N, alive η (i + 1) univ) +
              (∫⁻ z, V z ∂alive η (N + 1)) :=
            add_le_add le_rfl (alive_step_budget η V hV hdrift N)
        _ ≤ ∫⁻ z, V z ∂alive η 1 := ih

theorem occupation_tail_budget (η : Measure RawState) (V : RawState → ℝ≥0∞)
    (hV : Measurable V) (hdrift : KilledUnitDrift V) :
    (∑' n : ℕ, alive η (n + 1) univ) ≤ ∫⁻ z, V z ∂alive η 1 := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  exact le_self_add.trans (finite_horizon_budget η V hV hdrift N)

/-- The first step pays the special initial-section visit; all later live
steps are controlled by the killed drift. -/
theorem occupationMass_le_budget (η : Measure RawState) (V : RawState → ℝ≥0∞)
    (hV : Measurable V) (hdrift : KilledUnitDrift V) :
    occupationMass η ≤ η univ + ∫⁻ z, V z ∂alive η 1 := by
  change occupation η univ ≤ _
  rw [occupation_eq_initial_add_tail, add_apply,
    Measure.sum_apply _ MeasurableSet.univ]
  exact add_le_add le_rfl (occupation_tail_budget η V hV hdrift)

theorem occupationMass_finite_of_budget (η : Measure RawState) (V : RawState → ℝ≥0∞)
    (hV : Measurable V) (hdrift : KilledUnitDrift V)
    (hη : η univ < ∞) (hbudget : (∫⁻ z, V z ∂alive η 1) < ∞) :
    occupationMass η < ∞ :=
  (occupationMass_le_budget η V hV hdrift).trans_lt (ENNReal.add_lt_top.mpr ⟨hη, hbudget⟩)

/-- In particular a probability's first-step budget eight gives mean at most
nine for the defined literal positive return, without assuming its finiteness. -/
theorem occupationMass_le_nine_of_budget (η : Measure RawState) [IsProbabilityMeasure η]
    (V : RawState → ℝ≥0∞) (hV : Measurable V) (hdrift : KilledUnitDrift V)
    (hbudget : (∫⁻ z, V z ∂alive η 1) ≤ 8) : occupationMass η ≤ 9 := by
  calc
    occupationMass η ≤ η univ + ∫⁻ z, V z ∂alive η 1 :=
      occupationMass_le_budget η V hV hdrift
    _ ≤ 1 + 8 := by rw [measure_univ]; exact add_le_add le_rfl hbudget
    _ = 9 := by norm_num

/-- Finite occupation makes the literal endpoint law preserve initial total
mass. This conclusion does not require return invariance. -/
theorem returnLaw_univ_of_finite_occupation (η : Measure RawState)
    (hfinite : occupationMass η < ∞) : returnLaw η univ = η univ := by
  have h := congrArg (fun μ : Measure RawState => μ univ) (occupation_balance η)
  simp only [add_apply, Measure.comp_apply_univ] at h
  change occupationMass η + η univ = occupationMass η + returnLaw η univ at h
  exact le_antisymm
    (ENNReal.le_of_add_le_add_left hfinite.ne h.symm.le)
    (ENNReal.le_of_add_le_add_left hfinite.ne h.le)

theorem returnLaw_probability_of_finite_occupation (η : Measure RawState)
    [IsProbabilityMeasure η] (hfinite : occupationMass η < ∞) :
    IsProbabilityMeasure (returnLaw η) := by
  constructor
  rw [returnLaw_univ_of_finite_occupation η hfinite, measure_univ]

/-- Remaining holding cost plus one even-level direction and an odd-level
holding budget two. The holding cost must vanish at odd offsets. -/
def epochPotential (H : RawState → ℝ≥0∞) (z : RawState) : ℝ≥0∞ :=
  if parityP z.1 then H z else H z + 3

theorem measurable_epochPotential (H : RawState → ℝ≥0∞) (hH : Measurable H) :
    Measurable (epochPotential H) := by
  exact Measurable.ite
    (((clopen_parityP true).preimage continuous_fst).isClosed.measurableSet)
    hH (hH.add measurable_const)

theorem epochPotential_on_section (H : RawState → ℝ≥0∞)
    (hodd : ∀ z, parityP z.2 = true → H z = 0) :
    ∀ z, z ∈ epochSection → epochPotential H z = 0 := by
  intro z hz
  simp only [epochSection, Set.mem_ofPred_eq] at hz
  simp [epochPotential, hz.1, hodd z hz.2]

theorem killedPotential_eq_fair_average (V : RawState → ℝ≥0∞)
    (hzero : ∀ z, z ∈ epochSection → V z = 0) (z : RawState) :
    killedPotential V z = (2 : ℝ≥0∞)⁻¹ * V (raw0 z) +
      (2 : ℝ≥0∞)⁻¹ * V (raw1 z) := by
  have hi : epochSectionᶜ.indicator V = V := by
    funext y
    by_cases hy : y ∈ epochSection
    · simp [hy, hzero y hy]
    · simp [hy]
  rw [killedPotential, killedKernel, Kernel.restrict_apply,
    ← lintegral_indicator measurableSet_epochSection.compl, hi, lintegral_rawKernel]

theorem parityP_add_one_of_even (s : Z2) (hs : parityP s = false) :
    parityP (s + 1) = true := by
  apply (parityP_true_iff _).mpr
  rw [map_add, (parityP_false_iff s).mp hs, map_one, zero_add]

theorem parityP_sub_one_of_even (s : Z2) (hs : parityP s = false) :
    parityP (s - 1) = true := by
  apply (parityP_true_iff _).mpr
  rw [map_sub, (parityP_false_iff s).mp hs, map_one]
  exact (by decide : (0 : ZMod 2) - 1 = 1)

/-- The correct two-stage epoch potential supplies the full killed drift.
Its horizontal holding drift and odd-level cap are explicit supplier facts;
the direction/holding composition is proved for the actual raw rows. -/
theorem epochPotential_unitDrift (H : RawState → ℝ≥0∞)
    (hodd : ∀ z, parityP z.2 = true → H z = 0)
    (hhold : ∀ z, parityP z.2 = false →
      1 + ((2 : ℝ≥0∞)⁻¹ * H (raw0 z) + (2 : ℝ≥0∞)⁻¹ * H (raw1 z)) ≤ H z)
    (hcap : ∀ z, parityP z.1 = true → H z ≤ 2) :
    KilledUnitDrift (epochPotential H) := by
  intro z hz
  rw [killedPotential_eq_fair_average _ (epochPotential_on_section H hodd)]
  cases hD : parityP z.2
  · have hlevel₀ : (raw0 z).1 = z.1 := by simp [raw0, hD]
    have hlevel₁ : (raw1 z).1 = z.1 := by simp [raw1, hD]
    cases hs : parityP z.1
    · simp only [epochPotential, hlevel₀, hlevel₁, hs, Bool.false_eq_true, ite_false]
      have hthree : (2 : ℝ≥0∞)⁻¹ * 3 + (2 : ℝ≥0∞)⁻¹ * 3 = 3 := by
        rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      calc
        1 + ((2 : ℝ≥0∞)⁻¹ * (H (raw0 z) + 3) +
            (2 : ℝ≥0∞)⁻¹ * (H (raw1 z) + 3)) =
            (1 + ((2 : ℝ≥0∞)⁻¹ * H (raw0 z) +
              (2 : ℝ≥0∞)⁻¹ * H (raw1 z))) +
                ((2 : ℝ≥0∞)⁻¹ * 3 + (2 : ℝ≥0∞)⁻¹ * 3) := by
                simp only [mul_add]
                ac_rfl
        _ = (1 + ((2 : ℝ≥0∞)⁻¹ * H (raw0 z) +
              (2 : ℝ≥0∞)⁻¹ * H (raw1 z))) + 3 := by rw [hthree]
        _ ≤ H z + 3 := add_le_add (hhold z hD) le_rfl
    · simpa only [epochPotential, hlevel₀, hlevel₁, hs, ite_true] using hhold z hD
  · have hs : parityP z.1 = false := by
      cases hs : parityP z.1
      · rfl
      · exact False.elim (hz ⟨hs, hD⟩)
    have hlevel₀ : parityP (raw0 z).1 = true := by
      simpa only [raw0, hD, ite_true] using parityP_add_one_of_even z.1 hs
    have hlevel₁ : parityP (raw1 z).1 = true := by
      simpa only [raw1, hD, ite_true] using parityP_sub_one_of_even z.1 hs
    have h₀ : H (raw0 z) ≤ 2 := hcap _ hlevel₀
    have h₁ : H (raw1 z) ≤ 2 := hcap _ hlevel₁
    simp only [epochPotential, hlevel₀, hlevel₁, hs, hodd z hD,
      Bool.false_eq_true, ite_true, ite_false, zero_add]
    calc
      1 + ((2 : ℝ≥0∞)⁻¹ * H (raw0 z) + (2 : ℝ≥0∞)⁻¹ * H (raw1 z)) ≤
          1 + ((2 : ℝ≥0∞)⁻¹ * 2 + (2 : ℝ≥0∞)⁻¹ * 2) := by
            gcongr
      _ = 3 := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]; norm_num

/-- A holding supplier and first-step budget discharge the literal finite
occupation obligation; target return invariance remains independent. -/
theorem finite_occupation_of_holding_budget (η : Measure RawState) [IsProbabilityMeasure η]
    (H : RawState → ℝ≥0∞) (hH : Measurable H)
    (hodd : ∀ z, parityP z.2 = true → H z = 0)
    (hhold : ∀ z, parityP z.2 = false →
      1 + ((2 : ℝ≥0∞)⁻¹ * H (raw0 z) + (2 : ℝ≥0∞)⁻¹ * H (raw1 z)) ≤ H z)
    (hcap : ∀ z, parityP z.1 = true → H z ≤ 2)
    (hbudget : (∫⁻ z, epochPotential H z ∂alive η 1) < ∞) :
    occupationMass η < ∞ :=
  occupationMass_finite_of_budget η (epochPotential H)
    (measurable_epochPotential H hH) (epochPotential_unitDrift H hodd hhold hcap)
    (by simp) hbudget

theorem parityP_add_one_of_odd (s : Z2) (hs : parityP s = true) :
    parityP (s + 1) = false := by
  apply (parityP_false_iff _).mpr
  rw [map_add, (parityP_true_iff s).mp hs, map_one]
  exact (by decide : (1 : ZMod 2) + 1 = 0)

theorem parityP_sub_one_of_odd (s : Z2) (hs : parityP s = true) :
    parityP (s - 1) = false := by
  apply (parityP_false_iff _).mpr
  rw [map_sub, (parityP_true_iff s).mp hs, map_one, sub_self]

/-- The first direction exposes only the two translated even-level holding
envelopes, followed by the exact remaining direction/odd-holding payment three. -/
theorem epochPotential_first_step_bound (H : RawState → ℝ≥0∞)
    (hodd : ∀ z, parityP z.2 = true → H z = 0)
    (B : Z2 → ℝ≥0∞) (hbound : ∀ z, H z ≤ B z.1)
    (z : RawState) (hz : z ∈ epochSection) :
    killedPotential (epochPotential H) z ≤
      3 + ((2 : ℝ≥0∞)⁻¹ * B (z.1 + 1) + (2 : ℝ≥0∞)⁻¹ * B (z.1 - 1)) := by
  have hsz : parityP z.1 = true := hz.1
  have hDz : parityP z.2 = true := hz.2
  have hs₀ : parityP (raw0 z).1 = false := by
    simpa only [raw0, hDz, ite_true] using parityP_add_one_of_odd z.1 hsz
  have hs₁ : parityP (raw1 z).1 = false := by
    simpa only [raw1, hDz, ite_true] using parityP_sub_one_of_odd z.1 hsz
  have h₀ : H (raw0 z) ≤ B (z.1 + 1) := by
    simpa only [raw0, hDz, ite_true] using hbound (raw0 z)
  have h₁ : H (raw1 z) ≤ B (z.1 - 1) := by
    simpa only [raw1, hDz, ite_true] using hbound (raw1 z)
  rw [killedPotential_eq_fair_average _ (epochPotential_on_section H hodd)]
  simp only [epochPotential, hs₀, hs₁, Bool.false_eq_true, ite_false]
  have hthree : (2 : ℝ≥0∞)⁻¹ * 3 + (2 : ℝ≥0∞)⁻¹ * 3 = 3 := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  calc
    (2 : ℝ≥0∞)⁻¹ * (H (raw0 z) + 3) + (2 : ℝ≥0∞)⁻¹ * (H (raw1 z) + 3) ≤
        (2 : ℝ≥0∞)⁻¹ * (B (z.1 + 1) + 3) +
          (2 : ℝ≥0∞)⁻¹ * (B (z.1 - 1) + 3) := by gcongr
    _ = ((2 : ℝ≥0∞)⁻¹ * 3 + (2 : ℝ≥0∞)⁻¹ * 3) +
          ((2 : ℝ≥0∞)⁻¹ * B (z.1 + 1) +
            (2 : ℝ≥0∞)⁻¹ * B (z.1 - 1)) := by
              simp only [mul_add]
              ac_rfl
    _ = 3 + ((2 : ℝ≥0∞)⁻¹ * B (z.1 + 1) +
          (2 : ℝ≥0∞)⁻¹ * B (z.1 - 1)) := by rw [hthree]

/-- A raw initial-section law pays its first-step budget by its level marginal
alone. No offset distribution or independence premise is present. -/
theorem first_step_budget_le_level_envelope (η : Measure RawState)
    (hsection : η.restrict epochSection = η)
    (H : RawState → ℝ≥0∞) (hH : Measurable H)
    (hodd : ∀ z, parityP z.2 = true → H z = 0)
    (B : Z2 → ℝ≥0∞) (hbound : ∀ z, H z ≤ B z.1) :
    (∫⁻ z, epochPotential H z ∂alive η 1) ≤
      3 * η univ + ∫⁻ z, ((2 : ℝ≥0∞)⁻¹ * B (z.1 + 1) +
        (2 : ℝ≥0∞)⁻¹ * B (z.1 - 1)) ∂η := by
  have hae : ∀ᵐ z ∂η, z ∈ epochSection := by
    rw [← hsection]
    exact self_mem_ae_restrict measurableSet_epochSection
  rw [lintegral_alive_succ η _ (measurable_epochPotential H hH) 0, alive_zero]
  have h := lintegral_mono_ae
    (hae.mono fun z hz => epochPotential_first_step_bound H hodd B hbound z hz)
  have heq : (∫⁻ z, (3 : ℝ≥0∞) + ((2 : ℝ≥0∞)⁻¹ * B (z.1 + 1) +
      (2 : ℝ≥0∞)⁻¹ * B (z.1 - 1)) ∂η) =
      3 * η univ + ∫⁻ z, ((2 : ℝ≥0∞)⁻¹ * B (z.1 + 1) +
        (2 : ℝ≥0∞)⁻¹ * B (z.1 - 1)) ∂η := by
    rw [lintegral_add_left measurable_const, lintegral_const]
  exact h.trans_eq heq

end
end Collatz.N04EpochOccupation
