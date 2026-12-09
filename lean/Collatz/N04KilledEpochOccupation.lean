import Collatz.N04FiniteReturnContinuity
import Collatz.N04EpochFiniteMean
import Collatz.ShortcutPairHolding
import Collatz.ShortcutPairStopping

/-!
# Point-start return budgets and literal killed-raw truncation payments

This is the raw-return part of the killed-epoch occupation argument. It proves
the uniform good-level mean and tail budget from the actual holding potential.
The finite-horizon Green bound is also produced for the actual canonical
`State.advance`, killed on reaching level zero, by a level-only potential.
The epoch-cutoff normalizer and periodic-corrector limit remain separate
producers; no arbitrary lazy-walk kernel is used in their place here.
-/

namespace Collatz.N04KilledEpochOccupation

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04EpochOccupation
open Collatz.N04HoldingMean Collatz.N04FiniteReturnContinuity
open scoped ENNReal ProbabilityTheory BigOperators
open scoped Classical

local instance killedOccupationMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance killedOccupationBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

/-- The half-line Green potential for visits to an ordinary positive level. -/
def halfLineGreen (j s : ℕ) : ℝ := 2 * ((min s j : ℕ) : ℝ)

theorem halfLineGreen_nonneg (j s : ℕ) : 0 ≤ halfLineGreen j s := by
  unfold halfLineGreen
  positivity

/-- The elementary half-line Poisson identity, including its diagonal. -/
theorem halfLineGreen_laplacian (j s : ℕ) (hs : 0 < s) :
    halfLineGreen j s -
      (halfLineGreen j (s - 1) + halfLineGreen j (s + 1)) / 2 =
        if s = j then 1 else 0 := by
  have hpred : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsucc : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; rfl
  rcases lt_trichotomy s j with hsj | hsj | hjs
  · simp only [halfLineGreen, min_eq_left (by omega : s ≤ j),
      min_eq_left (by omega : s - 1 ≤ j), min_eq_left (by omega : s + 1 ≤ j),
      ite_eq_right (ne_of_lt hsj), hpred, hsucc]
    ring
  · subst j
    simp only [halfLineGreen, min_self, min_eq_left (by omega : s - 1 ≤ s),
      min_eq_right (by omega : s ≤ s + 1), hpred]
    norm_num
    ring
  · simp only [halfLineGreen, min_eq_right (by omega : j ≤ s),
      min_eq_right (by omega : j ≤ s - 1), min_eq_right (by omega : j ≤ s + 1),
      ite_eq_right (ne_of_gt hjs)]
    ring

/-- A visit is counted only at an odd-offset direction state. -/
def canonicalVisitReward (j : ℕ) (p : State) : ℝ :=
  if p.level = j ∧ p.offset % 2 ≠ 0 then 1 else 0

/-- Physical-time expected visits for the actual canonical excursion, with
zero level killing before any coast or new departure can be counted. -/
def canonicalVisits (j n : ℕ) (p : State) : ℝ :=
  Binary.cost advance (fun q => q.level = 0) (canonicalVisitReward j) n p

theorem canonicalVisitReward_nonneg (j : ℕ) (p : State) :
    0 ≤ canonicalVisitReward j p := by
  unfold canonicalVisitReward
  split_ifs <;> norm_num

/-- Offset holdings do not change the level potential. Odd-offset direction
steps supply exactly the half-line Green drift, with the actual raw clock. -/
theorem canonical_visit_unit_drift (j : ℕ) (p : State)
    (hp : p.level ≠ 0) :
    canonicalVisitReward j p +
      Binary.avg advance (fun q => halfLineGreen j q.level) p =
        halfLineGreen j p.level := by
  by_cases hD : p.offset % 2 = 0
  · simp only [canonicalVisitReward, hD, ne_eq, not_true_eq_false, and_false,
      ite_false, Binary.avg, Holding.advance_level_even hD, zero_add]
    ring
  · have hG := halfLineGreen_laplacian j p.level (Nat.pos_of_ne_zero hp)
    have hreward : canonicalVisitReward j p = if p.level = j then 1 else 0 := by
      by_cases hsj : p.level = j
      · rw [canonicalVisitReward, ite_eq_left ⟨hsj, hD⟩, ite_eq_left hsj]
      · rw [canonicalVisitReward, ite_eq_right (fun h => hsj h.1), ite_eq_right hsj]
    change canonicalVisitReward j p +
      (halfLineGreen j (advance p false).level + halfLineGreen j (advance p true).level) / 2 = _
    rw [hreward, Holding.advance_level_odd_false hD,
      Holding.advance_level_odd_true (Nat.pos_of_ne_zero hp) hD]
    rw [add_comm (halfLineGreen j (p.level - 1)) (halfLineGreen j (p.level + 1))] at hG
    linarith only [hG]

/-- The Green upper bound is an actual canonical producer, uniform in the
signed offset and physical horizon. No epoch transition law is assumed. -/
theorem canonicalVisits_le_halfLineGreen (j : ℕ)
    (n : ℕ) (p : State) : canonicalVisits j n p ≤ halfLineGreen j p.level := by
  apply Binary.cost_le_of_super advance (fun q => q.level = 0)
    (fun q => halfLineGreen_nonneg j q.level) (canonicalVisitReward_nonneg j)
  intro q hq
  exact (canonical_visit_unit_drift j q hq).le

/-- Every fixed ordinary epoch level costs at most two expected visits in a
single actual positive-level excursion, before any fixed physical horizon. -/
theorem canonical_epoch_visits_le_two (j n : ℕ) (D : ℤ) :
    canonicalVisits (2 * j + 1) n ⟨1, D⟩ ≤ 2 := by
  have h := canonicalVisits_le_halfLineGreen (2 * j + 1) n ⟨1, D⟩
  simpa only [halfLineGreen, min_eq_left (by omega : 1 ≤ 2 * j + 1),
    Nat.cast_one, mul_one] using h

/-- The finite ordinary boundary payment, in the actual physical-horizon law. -/
theorem canonical_epoch_low_visits_le (C n : ℕ) (D : ℤ) :
    (∑ j ∈ Finset.range (C + 1), canonicalVisits (2 * j + 1) n ⟨1, D⟩) ≤
      2 * ((C + 1 : ℕ) : ℝ) := by
  calc
    (∑ j ∈ Finset.range (C + 1), canonicalVisits (2 * j + 1) n ⟨1, D⟩) ≤
        ∑ _j ∈ Finset.range (C + 1), (2 : ℝ) := by
          exact Finset.sum_le_sum (fun j _ => canonical_epoch_visits_le_two j n D)
    _ = 2 * ((C + 1 : ℕ) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- Both possible intermediate even levels avoid the prescribed dyadic ideal. -/
def GoodRawEpoch (r : ℕ) (z : RawState) : Prop :=
  z ∈ epochSection ∧
    ¬(2 : Z2) ^ (r + 1) ∣ z.1 + 1 ∧ ¬(2 : Z2) ^ (r + 1) ∣ z.1 - 1

theorem goodRawEpoch_epochEmbed (r : ℕ) (J D : Z2)
    (hD : parityP D = true) (hJ : ¬(2 : Z2) ^ r ∣ J)
    (hJ1 : ¬(2 : Z2) ^ r ∣ J + 1) :
    GoodRawEpoch r (epochEmbed (J, D)) := by
  refine ⟨⟨parityP_two_mul_add_one J, hD⟩, ?_, ?_⟩
  · change ¬(2 : Z2) ^ (r + 1) ∣ 2 * J + 1 + 1
    rw [show 2 * J + 1 + 1 = 2 * (J + 1) by ring, twoPow_dvd_double_iff]
    exact hJ1
  · change ¬(2 : Z2) ^ (r + 1) ∣ 2 * J + 1 - 1
    rw [show 2 * J + 1 - 1 = 2 * J by ring, twoPow_dvd_double_iff]
    exact hJ

/-- First-step potential budget on the source's actual good-level corridor. -/
theorem killedPotential_epoch_le (r : ℕ) (z : RawState) (hz : GoodRawEpoch r z) :
    killedPotential (epochPotential holdingMean) z ≤ (r : ℝ≥0∞) + 6 := by
  have hs : parityP z.1 = true := hz.1.1
  have hD : parityP z.2 = true := hz.1.2
  have hs0 : parityP (raw0 z).1 = false := by
    simpa only [raw0, hD, ite_true] using parityP_add_one_of_odd z.1 hs
  have hs1 : parityP (raw1 z).1 = false := by
    simpa only [raw1, hD, ite_true] using parityP_sub_one_of_odd z.1 hs
  have h0 : holdingMean (raw0 z) ≤ (r : ℝ≥0∞) + 3 := by
    have h := holdingMean_compact_guard_le (r + 1) (z.1 + 1) (raw0 z).2 hz.2.1
    simpa only [raw0, hD, ite_true, Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ≥0∞) + 2 = 3 by norm_num] using h
  have h1 : holdingMean (raw1 z) ≤ (r : ℝ≥0∞) + 3 := by
    have h := holdingMean_compact_guard_le (r + 1) (z.1 - 1) (raw1 z).2 hz.2.2
    simpa only [raw1, hD, ite_true, Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ≥0∞) + 2 = 3 by norm_num] using h
  rw [killedPotential_eq_fair_average _ (epochPotential_on_section _ holdingMean_of_odd)]
  simp only [epochPotential, hs0, hs1, Bool.false_eq_true, ite_false]
  calc
    (2 : ℝ≥0∞)⁻¹ * (holdingMean (raw0 z) + 3) +
        (2 : ℝ≥0∞)⁻¹ * (holdingMean (raw1 z) + 3) ≤
        (2 : ℝ≥0∞)⁻¹ * ((r : ℝ≥0∞) + 3 + 3) +
          (2 : ℝ≥0∞)⁻¹ * ((r : ℝ≥0∞) + 3 + 3) := by gcongr
    _ = (r : ℝ≥0∞) + 6 := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul, add_assoc]
      norm_num

/-- Actual raw positive return mean at an arbitrary good epoch point. -/
theorem point_occupationMass_le (r : ℕ) (z : RawState) (hz : GoodRawEpoch r z) :
    occupationMass (Measure.dirac z) ≤ (r : ℝ≥0∞) + 7 := by
  have h := occupationMass_le_budget (Measure.dirac z) (epochPotential holdingMean)
    (measurable_epochPotential _ measurable_holdingMean) holdingMean_epoch_unitDrift
  have hb : (∫⁻ y, epochPotential holdingMean y ∂alive (Measure.dirac z) 1) ≤
      (r : ℝ≥0∞) + 6 := by
    rw [lintegral_alive_succ _ _ (measurable_epochPotential _ measurable_holdingMean) 0,
      alive_zero, lintegral_dirac]
    exact killedPotential_epoch_le r z hz
  calc
    occupationMass (Measure.dirac z) ≤ 1 +
        (∫⁻ y, epochPotential holdingMean y ∂alive (Measure.dirac z) 1) := by
          simpa only [measure_univ] using h
    _ ≤ 1 + ((r : ℝ≥0∞) + 6) := add_le_add le_rfl hb
    _ = (r : ℝ≥0∞) + 7 := by ring

theorem point_occupationMass_finite (r : ℕ) (z : RawState) (hz : GoodRawEpoch r z) :
    occupationMass (Measure.dirac z) < ∞ :=
  (point_occupationMass_le r z hz).trans_lt (by finiteness)

/-- There is no lost endpoint mass at a good-level point. -/
theorem point_returnLaw_probability (r : ℕ) (z : RawState) (hz : GoodRawEpoch r z) :
    IsProbabilityMeasure (returnLaw (Measure.dirac z)) :=
  returnLaw_probability_of_finite_occupation _ (point_occupationMass_finite r z hz)

theorem alive_mass_succ_le (η : Measure RawState) (n : ℕ) :
    alive η (n + 1) univ ≤ alive η n univ := by
  change ((rawKernel ∘ₘ alive η n).restrict epochSectionᶜ) univ ≤ _
  calc
    ((rawKernel ∘ₘ alive η n).restrict epochSectionᶜ) univ ≤
        (rawKernel ∘ₘ alive η n) univ := Measure.restrict_le_self _
    _ = alive η n univ := Measure.comp_apply_univ

theorem alive_mass_antitone (η : Measure RawState) : Antitone (fun n => alive η n univ) :=
  antitone_nat_of_succ_le (alive_mass_succ_le η)

/-- Markov's tail payment, proved directly from occupation and surviving mass. -/
theorem mul_alive_mass_le_occupationMass (η : Measure RawState) (H : ℕ) :
    (H : ℝ≥0∞) * alive η H univ ≤ occupationMass η := by
  calc
    (H : ℝ≥0∞) * alive η H univ =
        ∑ n ∈ Finset.range H, alive η H univ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.range H, alive η n univ := by
      apply Finset.sum_le_sum
      intro n hn
      exact alive_mass_antitone η (Nat.le_of_lt (Finset.mem_range.mp hn))
    _ ≤ ∑' n : ℕ, alive η n univ := sum_le_tsum (Finset.range H)
    _ = occupationMass η := by
      rw [occupationMass, occupation, Measure.sum_apply _ MeasurableSet.univ]

theorem point_alive_mass_le (r H : ℕ) (z : RawState) (hz : GoodRawEpoch r z)
    (hH : H ≠ 0) :
    alive (Measure.dirac z) H univ ≤ ((r : ℝ≥0∞) + 7) / (H : ℝ≥0∞) := by
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (by exact_mod_cast hH)) (Or.inl (by finiteness))).mpr
  rw [mul_comm]
  exact (mul_alive_mass_le_occupationMass _ H).trans (point_occupationMass_le r z hz)

/-- Truncated endpoint law under any initial measure. -/
def truncatedReturnLaw (η : Measure RawState) (H : ℕ) : Measure RawState :=
  ∑ n ∈ Finset.range H, returnAt η n

theorem truncatedReturnLaw_eq_comp (η : Measure RawState) (H : ℕ) :
    truncatedReturnLaw η H = finiteReturnKernel H ∘ₘ η := by
  rw [finiteReturnKernel_eq_sum]
  have hrow (n : ℕ) :
      returnAt η n = (terminalKernel ∘ₖ (killedKernel ^ n)) ∘ₘ η := by
    rw [← Measure.comp_assoc, ← alive_eq_killed_pow, terminalKernel, restrict_comp]
    rfl
  unfold truncatedReturnLaw
  simp_rw [hrow]
  induction H with
  | zero => simp
  | succ H ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Measure.add_comp, ih]

/-- Endpoint mass through `H` plus survivors at `H` is the initial mass. -/
theorem truncatedReturnLaw_mass_balance (η : Measure RawState) (H : ℕ) :
    truncatedReturnLaw η H univ + alive η H univ = η univ := by
  induction H with
  | zero => simp [truncatedReturnLaw, alive_zero]
  | succ H ih =>
      have hs := congrArg (fun μ : Measure RawState => μ univ) (step_split η H)
      rw [Measure.comp_apply_univ, add_apply] at hs
      rw [truncatedReturnLaw, Finset.sum_range_succ, add_apply]
      change truncatedReturnLaw η H univ + returnAt η H univ +
        alive η (H + 1) univ = _
      rw [add_assoc, add_comm (returnAt η H univ), ← hs]
      exact ih

theorem alive_add (η : Measure RawState) (H n : ℕ) :
    alive η (H + n) = alive (alive η H) n := by
  induction n with
  | zero => simp only [Nat.add_zero, alive_zero]
  | succ n ih => rw [Nat.add_succ, alive, alive, ih]

theorem returnAt_add (η : Measure RawState) (H n : ℕ) :
    returnAt η (H + n) = returnAt (alive η H) n := by
  simp only [returnAt, alive_add]

/-- All unreturned endpoint mass is itself the literal return from survivors. -/
theorem returnLaw_split (η : Measure RawState) (H : ℕ) :
    returnLaw η = truncatedReturnLaw η H + returnLaw (alive η H) := by
  apply Measure.ext
  intro B hB
  have hfinite : truncatedReturnLaw η H B = ∑ n ∈ Finset.range H, returnAt η n B :=
    sum_apply (Finset.range H) (returnAt η) B
  have htail : returnLaw (alive η H) B = ∑' n, returnAt η (n + H) B := by
    rw [returnLaw, Measure.sum_apply _ hB]
    apply tsum_congr
    intro n
    rw [Nat.add_comm n H, returnAt_add]
  calc
    returnLaw η B = ∑' n, returnAt η n B := Measure.sum_apply (returnAt η) hB
    _ = (∑ n ∈ Finset.range H, returnAt η n B) + ∑' n, returnAt η (n + H) B :=
      (Summable.sum_add_tsum_nat_add' (f := fun n => returnAt η n B) (k := H)
        CompleteLattice.summable).symm
    _ = truncatedReturnLaw η H B + returnLaw (alive η H) B := by rw [hfinite, htail]
    _ = (truncatedReturnLaw η H + returnLaw (alive η H)) B := (add_apply ..).symm

/-- The residual return mass is at most the current survivor mass, even if
return mean is infinite. This uses the finite stopped mass balance. -/
theorem returnLaw_mass_le (η : Measure RawState) : returnLaw η univ ≤ η univ := by
  rw [returnLaw, Measure.sum_apply _ MeasurableSet.univ]
  apply ENNReal.tsum_le_of_sum_range_le
  intro H
  have h := truncatedReturnLaw_mass_balance η H
  have hle : truncatedReturnLaw η H univ ≤ η univ := by
    rw [← h]
    exact le_self_add
  simpa only [truncatedReturnLaw, sum_apply] using hle

/-- The entire missing endpoint reward is paid by survivor mass. -/
theorem returnLaw_reward_truncation_le {f : RawState → ℝ≥0∞} {M : ℝ≥0∞}
    (hf : ∀ y, f y ≤ M) (η : Measure RawState) (H : ℕ) :
    (∫⁻ y, f y ∂returnLaw η) ≤
      (∫⁻ y, f y ∂truncatedReturnLaw η H) + M * alive η H univ := by
  rw [returnLaw_split η H, lintegral_add_measure]
  apply add_le_add le_rfl
  calc
    (∫⁻ y, f y ∂returnLaw (alive η H)) ≤
        ∫⁻ _, M ∂returnLaw (alive η H) := lintegral_mono hf
    _ = M * returnLaw (alive η H) univ := lintegral_const M
    _ ≤ M * alive η H univ := by
      have hmass : returnLaw (alive η H) univ ≤ alive η H univ := returnLaw_mass_le _
      exact mul_le_mul' le_rfl hmass

end
end Collatz.N04KilledEpochOccupation
