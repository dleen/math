import Collatz.N04ExcursionProcess
import Collatz.N04KilledEpochOccupation

/-!
# Actual tape expectations and extraction of killed epoch occupation

The driver is the chronological IID tape and the path is the canonical integer
excursion frozen at level zero. Finite reward expectations are identified with
the binary cost recursion; the extracted epoch laws keep nonarrival mass.
-/

namespace Collatz.N04EpochExtraction

noncomputable section

open Set MeasureTheory ProbabilityTheory Function Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockMartingale
open Collatz.N04ExcursionProcess Collatz.N04StoppedFreshTape
open Collatz.N04KilledEpochOccupation Collatz.N04ClockControl Collatz.N04ClockTypicality
open scoped ENNReal BigOperators
open scoped Classical

local instance extractionMeasurableState : MeasurableSpace State := ⊤
local instance extractionMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance extractionBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

def bitEvent (b : Bool) : Set Tape := {Z | Z 0 = b}

theorem measurableSet_bitEvent (b : Bool) : MeasurableSet (bitEvent b) := by
  change MeasurableSet ((fun Z : Tape => Z 0) ⁻¹' {b})
  exact (measurable_pi_apply (X := fun _ : ℕ => Bool) 0) (measurableSet_singleton b)

theorem bitEvent_mass (b : Bool) : clockTapeLaw (bitEvent b) = (2 : ℝ≥0∞)⁻¹ := by
  have hm : Measure.map (fun Z : Tape => Z 0) clockTapeLaw = fairBitLaw :=
    Measure.infinitePi_map_eval (fun _ : ℕ => fairBitLaw) 0
  have heq : bitEvent b = (fun Z : Tape => Z 0) ⁻¹' {b} := rfl
  rw [heq, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b), hm]
  exact fairBitLaw_singleton b

/-- Conditioning on the first bit leaves the entire future tape with its
original law, multiplied by the exact unconditioned bit probability. -/
theorem map_shift_restrict_bit (b : Bool) :
    Measure.map (shift 1) (clockTapeLaw.restrict (bitEvent b)) =
      (2 : ℝ≥0∞)⁻¹ • clockTapeLaw := by
  let C : Set (Fin 1 → Bool) := {w | w 0 = b}
  have hC : MeasurableSet C := (Set.toFinite C).measurableSet
  have hpre : prefixEvent 1 C = bitEvent b := by
    ext Z
    simp only [prefixEvent, C, bitEvent, Set.mem_preimage, Set.mem_ofPred_eq, tapePrefix,
      Fin.val_zero]
  ext E hE
  rw [Measure.map_apply (measurable_shift 1) hE,
    Measure.restrict_apply ((measurable_shift 1) hE), smul_apply, smul_eq_mul,
    Set.inter_comm]
  have h := prefix_event_factorization fairBitLaw 1 C hC E hE
  rw [hpre] at h
  change clockTapeLaw (bitEvent b ∩ shift 1 ⁻¹' E) =
    clockTapeLaw (bitEvent b) * clockTapeLaw E at h
  rw [bitEvent_mass] at h
  exact h

theorem integral_future_on_bit (b : Bool) {F : Tape → ℝ} (hF : StronglyMeasurable F) :
    (∫ Z in bitEvent b, F (shift 1 Z) ∂clockTapeLaw) =
      (∫ Z, F Z ∂clockTapeLaw) / 2 := by
  rw [← integral_map_of_stronglyMeasurable (measurable_shift 1) hF,
    map_shift_restrict_bit, integral_smul_measure]
  norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The actual finite tape count has the exact fair two-row recursion. -/
theorem integral_pathCount_succ {reward : State → ℝ}
    (hr : ∀ p, 0 ≤ reward p ∧ reward p ≤ 1) (N : ℕ) (p : State) :
    (∫ Z, pathCount reward (N + 1) p Z ∂clockTapeLaw) = reward p +
      ((∫ Z, pathCount reward N (excursionStep p false) Z ∂clockTapeLaw) +
        (∫ Z, pathCount reward N (excursionStep p true) Z ∂clockTapeLaw)) / 2 := by
  let F (b : Bool) : Tape → ℝ := pathCount reward N (excursionStep p b)
  have hFm (b : Bool) : Measurable (F b) := measurable_pathCount reward N _
  have hFi (b : Bool) : Integrable (fun Z => F b (shift 1 Z)) clockTapeLaw := by
    apply Integrable.of_bound ((hFm b).comp (measurable_shift 1)).aestronglyMeasurable
      (N : ℝ)
    exact Eventually.of_forall (fun Z => by
      change ‖pathCount reward N (excursionStep p b) (shift 1 Z)‖ ≤ (N : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (pathCount_nonneg_le hr N _ _).1]
      exact (pathCount_nonneg_le hr N _ _).2)
  have heq : pathCount reward (N + 1) p = fun Z => reward p +
      ((bitEvent false).indicator (fun Y => F false (shift 1 Y)) Z +
        (bitEvent true).indicator (fun Y => F true (shift 1 Y)) Z) := by
    funext Z
    cases h : Z 0 <;> simp [pathCount, bitEvent, h, F]
  have hIf := (hFi false).indicator (measurableSet_bitEvent false)
  have hIt := (hFi true).indicator (measurableSet_bitEvent true)
  rw [heq]
  have hadd := integral_add (integrable_const (reward p)) (hIf.add hIt)
  change (∫ Z, reward p +
    ((bitEvent false).indicator (fun Y => F false (shift 1 Y)) Z +
      (bitEvent true).indicator (fun Y => F true (shift 1 Y)) Z) ∂clockTapeLaw) = _ at hadd
  rw [hadd, integral_const]
  simp only [Pi.add_apply]
  rw [integral_add hIf hIt,
    integral_indicator (measurableSet_bitEvent false),
    integral_indicator (measurableSet_bitEvent true),
    integral_future_on_bit false (hFm false).stronglyMeasurable,
    integral_future_on_bit true (hFm true).stronglyMeasurable]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, F]
  ring

theorem pathCount_boundary {reward : State → ℝ}
    (hzero : ∀ p, p.level = 0 → reward p = 0) (N : ℕ) (p : State)
    (hp : p.level = 0) (Z : Tape) : pathCount reward N p Z = 0 := by
  induction N generalizing Z with
  | zero => rfl
  | succ N ih => simp only [pathCount, hzero p hp, excursionStep, hp, ite_true, zero_add, ih]

/-- An equality of the actual finite expectation with the existing stopping
recursion, without a supplied random-walk or stopping-law assumption. -/
theorem integral_pathCount_eq_cost {reward : State → ℝ}
    (hr : ∀ p, 0 ≤ reward p ∧ reward p ≤ 1)
    (hzero : ∀ p, p.level = 0 → reward p = 0) (N : ℕ) (p : State) :
    (∫ Z, pathCount reward N p Z ∂clockTapeLaw) =
      Binary.cost advance (fun q => q.level = 0) reward N p := by
  induction N generalizing p with
  | zero => simp [pathCount, Binary.cost]
  | succ N ih =>
    by_cases hp : p.level = 0
    · have heq : pathCount reward (N + 1) p = fun _ => 0 :=
        funext (pathCount_boundary hzero (N + 1) p hp)
      rw [heq]
      simp [Binary.cost, hp]
    · rw [integral_pathCount_succ hr, ih, ih]
      simp only [excursionStep, hp, ite_false, Binary.cost, Binary.avg]

theorem canonicalVisitReward_bounds (j : ℕ) (p : State) :
    0 ≤ canonicalVisitReward j p ∧ canonicalVisitReward j p ≤ 1 := by
  unfold canonicalVisitReward
  split_ifs <;> norm_num

theorem integral_canonicalVisits (j N : ℕ) (p : State) (hj : j ≠ 0) :
    (∫ Z, pathCount (canonicalVisitReward j) N p Z ∂clockTapeLaw) =
      canonicalVisits j N p := by
  apply integral_pathCount_eq_cost (canonicalVisitReward_bounds j)
  intro q hq
  simp [canonicalVisitReward, hq, Ne.symm hj]

/-- The actual chronological fair tape inherits the two-visit Green bound. -/
theorem integral_epoch_level_visits_le_two (j N : ℕ) (D : ℤ) :
    (∫ Z, pathCount (canonicalVisitReward (2 * j + 1)) N ⟨1, D⟩ Z ∂clockTapeLaw) ≤ 2 := by
  rw [integral_canonicalVisits _ _ _ (by omega)]
  exact canonical_epoch_visits_le_two j N D

theorem integerEpoch_iff (p : State) :
    integerEpoch p ↔ p.level % 2 = 1 ∧ p.offset % 2 ≠ 0 := by
  have hcast : ((p.level : ℤ) : Z2) = (p.level : Z2) := by simp
  have hlevel : parityP (p.level : Z2) = true ↔ p.level % 2 = 1 := by
    rw [← hcast, parityP_intCast]
    simp only [parityZ, decide_eq_true_eq]
    omega
  simp only [integerEpoch, isEpoch, rawEmbed, hlevel, parityP_intCast, parityZ,
    decide_eq_true_eq]
  omega

def levelCell (j : ℕ) : Set RawState := {z | z.1 = (j : Z2)}

theorem measurableSet_levelCell (j : ℕ) : MeasurableSet (levelCell j) :=
  measurable_fst (measurableSet_singleton (j : Z2))

/-- The extracted natural chart is the exact odd raw level coordinate. -/
theorem epochCoordinate_level_iff (p : State) (j : ℕ) :
    integerEpoch p ∧ epochCoordinate p ∈ levelCell j ↔
      p.level = 2 * j + 1 ∧ p.offset % 2 ≠ 0 := by
  rw [integerEpoch_iff]
  change ((p.level % 2 = 1 ∧ p.offset % 2 ≠ 0) ∧
    (((p.level - 1) / 2 : ℕ) : Z2) = (j : Z2)) ↔ _
  constructor
  · rintro ⟨⟨hodd, hD⟩, hJ⟩
    have hnat : (p.level - 1) / 2 = j := Nat.cast_injective hJ
    exact ⟨by omega, hD⟩
  · rintro ⟨hs, hD⟩
    refine ⟨⟨by omega, hD⟩, ?_⟩
    congr 1
    omega

def visitEvent (j n : ℕ) (p : State) : Set Tape :=
  {Z | (excursionState n p Z).level = 2 * j + 1 ∧
    (excursionState n p Z).offset % 2 ≠ 0}

theorem measurableSet_visitEvent (j n : ℕ) (p : State) :
    MeasurableSet (visitEvent j n p) :=
  (show MeasurableSet {q : State | q.level = 2 * j + 1 ∧ q.offset % 2 ≠ 0} from trivial).preimage
    (measurable_excursionState n p)

theorem epochLaw_levelCell_apply (p : State) (v j : ℕ) :
    epochLaw p v (levelCell j) =
      ∑' n, clockTapeLaw (visitEvent j n p ∩ {Z | epochCount n p Z = v}) := by
  rw [epochLaw, Measure.sum_apply _ (measurableSet_levelCell j)]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (measurable_epochCoordinate n p) (measurableSet_levelCell j),
    Measure.restrict_apply ((measurableSet_levelCell j).preimage (measurable_epochCoordinate n p))]
  have heq : (fun Z => epochCoordinate (excursionState n p Z)) ⁻¹' levelCell j ∩
      epochCut p v n = visitEvent j n p ∩ {Z | epochCount n p Z = v} := by
    ext Z
    change (epochCoordinate (excursionState n p Z) ∈ levelCell j ∧
      (integerEpoch (excursionState n p Z) ∧ epochCount n p Z = v)) ↔
      (((excursionState n p Z).level = 2 * j + 1 ∧
        (excursionState n p Z).offset % 2 ≠ 0) ∧ epochCount n p Z = v)
    constructor
    · rintro ⟨hJ, hEpoch, hcount⟩
      exact ⟨(epochCoordinate_level_iff _ _).mp ⟨hEpoch, hJ⟩, hcount⟩
    · rintro ⟨hvisit, hcount⟩
      have h := (epochCoordinate_level_iff _ _).mpr hvisit
      exact ⟨h.2, h.1, hcount⟩
  rw [heq]

/-- Summing extracted epochs counts precisely all pre-step raw visits.
Only the bookkeeping partition is used; no recurrence law is assumed. -/
theorem tsum_epochLaw_levelCell (p : State) (j : ℕ) :
    (∑' v, epochLaw p v (levelCell j)) = ∑' n, clockTapeLaw (visitEvent j n p) := by
  simp_rw [epochLaw_levelCell_apply]
  rw [tsum_comm]
  apply tsum_congr
  intro n
  have hd : Pairwise (fun v w => Disjoint
      (visitEvent j n p ∩ {Z | epochCount n p Z = v})
      (visitEvent j n p ∩ {Z | epochCount n p Z = w})) := by
    intro v w hvw
    apply Set.disjoint_left.mpr
    intro Z hv hw
    exact hvw (hv.2.symm.trans hw.2)
  have hm (v : ℕ) : MeasurableSet (visitEvent j n p ∩ {Z | epochCount n p Z = v}) :=
    (measurableSet_visitEvent j n p).inter
      ((measurable_epochCount n p) (measurableSet_singleton v))
  have hu : (⋃ v, visitEvent j n p ∩ {Z | epochCount n p Z = v}) = visitEvent j n p := by
    ext Z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, _⟩
      exact hv
    · intro hz
      exact ⟨epochCount n p Z, hz, rfl⟩
  rw [← measure_iUnion hd hm, hu]

theorem visitEvent_mass_eq_lintegral (j n : ℕ) (p : State) :
    clockTapeLaw (visitEvent j n p) =
      ∫⁻ Z, ENNReal.ofReal (canonicalVisitReward (2 * j + 1) (excursionState n p Z))
        ∂clockTapeLaw := by
  rw [← lintegral_indicator_one (measurableSet_visitEvent j n p)]
  apply lintegral_congr
  intro Z
  by_cases hz : (excursionState n p Z).level = 2 * j + 1 ∧
      (excursionState n p Z).offset % 2 ≠ 0
  · rw [Set.indicator_of_mem (show Z ∈ visitEvent j n p from hz),
      canonicalVisitReward, ite_eq_left hz]
    simp only [Pi.one_apply, ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem (show Z ∉ visitEvent j n p from hz),
      canonicalVisitReward, ite_eq_right hz, ENNReal.ofReal_zero]

theorem sum_visitEvent_mass_eq (j N : ℕ) (p : State) :
    (∑ n ∈ Finset.range N, clockTapeLaw (visitEvent j n p)) =
      ENNReal.ofReal (∫ Z, pathCount (canonicalVisitReward (2 * j + 1)) N p Z
        ∂clockTapeLaw) := by
  simp_rw [visitEvent_mass_eq_lintegral]
  have hmeas (n : ℕ) : Measurable (fun Z =>
      ENNReal.ofReal (canonicalVisitReward (2 * j + 1) (excursionState n p Z))) := by
    exact ((measurable_from_top (f := canonicalVisitReward (2 * j + 1))).comp
      (measurable_excursionState n p)).ennreal_ofReal
  have hsum := lintegral_finsetSum (μ := clockTapeLaw) (Finset.range N)
    (f := fun n Z => ENNReal.ofReal (canonicalVisitReward (2 * j + 1) (excursionState n p Z)))
    (fun n _ => hmeas n)
  rw [← hsum]
  have heq : (fun Z => ∑ n ∈ Finset.range N,
      ENNReal.ofReal (canonicalVisitReward (2 * j + 1) (excursionState n p Z))) =
      fun Z => ENNReal.ofReal (pathCount (canonicalVisitReward (2 * j + 1)) N p Z) := by
    funext Z
    rw [pathCount_eq_sum, ENNReal.ofReal_sum_of_nonneg
      (fun n _ => canonicalVisitReward_nonneg _ _)]
  rw [heq]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_pathCount (canonicalVisitReward_bounds _) N p)
    (Eventually.of_forall (fun Z => (pathCount_nonneg_le (canonicalVisitReward_bounds _) N p Z).1))).symm

/-- The source Green payment now belongs to the actual extracted epoch laws,
uniformly in the signed post-departure offset. -/
theorem tsum_epochLaw_levelCell_le_two (j : ℕ) (D : ℤ) :
    (∑' v, epochLaw ⟨1, D⟩ v (levelCell j)) ≤ 2 := by
  rw [tsum_epochLaw_levelCell]
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  rw [sum_visitEvent_mass_eq]
  have h := ENNReal.ofReal_le_ofReal (integral_epoch_level_visits_le_two j N D)
  simpa only [ENNReal.ofReal_ofNat] using h

theorem epochOccupation_levelCell_le_two (m j : ℕ) (D : ℤ) :
    epochOccupation ⟨1, D⟩ m (levelCell j) ≤ 2 := by
  rw [epochOccupation, sum_apply]
  exact (sum_le_tsum (Finset.range m)).trans (tsum_epochLaw_levelCell_le_two j D)

def lowLevelCells (C : ℕ) : Set RawState := ⋃ j ∈ Finset.range (C + 1), levelCell j

/-- Boundary occupation uses the expected-count measure with its epoch cap. -/
theorem epochOccupation_lowLevelCells_le (m C : ℕ) (D : ℤ) :
    epochOccupation ⟨1, D⟩ m (lowLevelCells C) ≤ 2 * ((C + 1 : ℕ) : ℝ≥0∞) := by
  calc
    epochOccupation ⟨1, D⟩ m (lowLevelCells C) ≤
        ∑ j ∈ Finset.range (C + 1), epochOccupation ⟨1, D⟩ m (levelCell j) :=
      measure_biUnion_finset_le (Finset.range (C + 1)) levelCell
    _ ≤ ∑ _j ∈ Finset.range (C + 1), (2 : ℝ≥0∞) :=
      Finset.sum_le_sum (fun j _ => epochOccupation_levelCell_le_two m j D)
    _ = 2 * ((C + 1 : ℕ) : ℝ≥0∞) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem epochOccupation_mass_ne_top (p : State) (m : ℕ) :
    epochOccupation p m univ ≠ ∞ :=
  ne_of_lt ((epochOccupation_mass_le p m).trans_lt (by finiteness))

theorem ofReal_epochNormalizer (p : State) (m : ℕ) :
    ENNReal.ofReal (epochNormalizer p m) = epochOccupation p m univ :=
  ENNReal.ofReal_toReal (epochOccupation_mass_ne_top p m)

/-- The source's finite boundary payment with its own actual expected-count
normalizer. No conditioning on survival or pathwise ratio is introduced. -/
theorem normalizedEpochOccupation_lowLevelCells_le (m C : ℕ) (D : ℤ) :
    normalizedEpochOccupation ⟨1, D⟩ m (lowLevelCells C) ≤
      (2 * ((C + 1 : ℕ) : ℝ≥0∞)) / ENNReal.ofReal (epochNormalizer ⟨1, D⟩ m) := by
  rw [normalizedEpochOccupation, smul_apply, smul_eq_mul,
    ofReal_epochNormalizer, div_eq_mul_inv, mul_comm (2 * ((C + 1 : ℕ) : ℝ≥0∞))]
  exact mul_le_mul' le_rfl (epochOccupation_lowLevelCells_le m C D)

end
end Collatz.N04EpochExtraction
