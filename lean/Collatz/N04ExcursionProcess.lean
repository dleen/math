import Collatz.N04ClockMartingale

/-!
# The chronological canonical excursion and its raw epoch cuts

The path uses the actual integer `advance` rows, freezes at first level zero,
and reads one successive tape bit per raw step. A departure from level zero
is taken separately before freezing starts. Finite epoch counts retain the
pre-step visit convention used by the expected-occupation source.
-/

namespace Collatz.N04ExcursionProcess

noncomputable section

open Set MeasureTheory Function
open Collatz.ShortcutPair Collatz.N04ClockMartingale
open Collatz.N04StoppedFreshTape Collatz.N04ClockControl Collatz.N04ClockTypicality
open Collatz.N04RawCompact
open scoped BigOperators
open scoped ENNReal
open scoped Classical

local instance processMeasurableState : MeasurableSpace State := ⊤
local instance processMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance processBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

/-- State after `n` chronological positive-excursion raw steps. -/
def excursionState : ℕ → State → Tape → State
  | 0, p, _ => p
  | n + 1, p, Z => excursionState n (excursionStep p (Z 0)) (shift 1 Z)

@[simp] theorem excursionState_zero (p : State) (Z : Tape) :
    excursionState 0 p Z = p := rfl

theorem excursionState_succ_end (n : ℕ) (p : State) (Z : Tape) :
    excursionState (n + 1) p Z = excursionStep (excursionState n p Z) (Z n) := by
  induction n generalizing p Z with
  | zero => rfl
  | succ n ih =>
    rw [excursionState, ih, excursionState]
    simp only [shift, Nat.add_comm 1 n]

theorem excursionState_add (n m : ℕ) (p : State) (Z : Tape) :
    excursionState (n + m) p Z =
      excursionState m (excursionState n p Z) (shift n Z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, excursionState_succ_end, ih, excursionState_succ_end]
    rfl

theorem excursionState_zero_level (n : ℕ) (p : State) (Z : Tape) (hp : p.level = 0) :
    excursionState n p Z = p := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih =>
    simp only [excursionState, excursionStep, hp, ite_true]
    exact ih (shift 1 Z)

theorem excursionState_zero_level_persist (n m : ℕ) (p : State) (Z : Tape)
    (hn : (excursionState n p Z).level = 0) :
    excursionState (n + m) p Z = excursionState n p Z := by
  rw [excursionState_add]
  exact excursionState_zero_level m _ _ hn

/-- Every fixed raw state and reward reads only the exposed prefix. -/
theorem excursionState_prefix (n : ℕ) (p : State) (Z Z' : Tape)
    (hZ : ∀ i < n, Z i = Z' i) : excursionState n p Z = excursionState n p Z' := by
  induction n generalizing p Z Z' with
  | zero => rfl
  | succ n ih =>
    have h0 := hZ 0 (by omega)
    simp only [excursionState, h0]
    apply ih
    intro i hi
    exact hZ (1 + i) (by omega)

theorem measurable_excursionState (n : ℕ) (p : State) :
    Measurable (excursionState n p) := by
  induction n generalizing p with
  | zero => exact measurable_const
  | succ n ih =>
    have htrue := (ih (excursionStep p true)).comp (measurable_shift 1)
    have hfalse := (ih (excursionStep p false)).comp (measurable_shift 1)
    have hset : MeasurableSet {Z : Tape | Z 0 = true} := by
      change MeasurableSet ((fun Z : Tape => Z 0) ⁻¹' ({true} : Set Bool))
      exact (measurable_pi_apply 0) (measurableSet_singleton true)
    have heq : excursionState (n + 1) p = fun Z =>
        if Z 0 = true then excursionState n (excursionStep p true) (shift 1 Z)
          else excursionState n (excursionStep p false) (shift 1 Z) := by
      funext Z
      cases hb : Z 0 <;> simp [excursionState, hb]
    rw [heq]
    exact Measurable.ite hset htrue hfalse

theorem pathCount_eq_sum (reward : State → ℝ) (N : ℕ) (p : State) (Z : Tape) :
    pathCount reward N p Z =
      ∑ n ∈ Finset.range N, reward (excursionState n p Z) := by
  induction N generalizing p Z with
  | zero => simp [pathCount]
  | succ N ih =>
    rw [pathCount, ih, Finset.sum_range_succ']
    rw [add_comm]
    rfl

/-- Exactly the positive raw section, evaluated on the integer state. -/
def integerEpoch (p : State) : Prop := isEpoch (rawEmbed p)

def epochIndicator (p : State) : ℕ := if integerEpoch p then 1 else 0

def epochCount (N : ℕ) (p : State) (Z : Tape) : ℕ :=
  ∑ n ∈ Finset.range N, epochIndicator (excursionState n p Z)

theorem epochIndicator_le_one (p : State) : epochIndicator p ≤ 1 := by
  unfold epochIndicator
  split_ifs <;> omega

@[simp] theorem epochCount_zero (p : State) (Z : Tape) : epochCount 0 p Z = 0 := by
  simp only [epochCount, Finset.range_zero, Finset.sum_empty]

theorem epochCount_succ (N : ℕ) (p : State) (Z : Tape) :
    epochCount (N + 1) p Z = epochCount N p Z + epochIndicator (excursionState N p Z) :=
  Finset.sum_range_succ _ _

theorem epochCount_mono (p : State) (Z : Tape) : Monotone (fun N => epochCount N p Z) := by
  apply monotone_nat_of_le_succ
  intro N
  rw [epochCount_succ]
  omega

theorem epochCount_le (N : ℕ) (p : State) (Z : Tape) : epochCount N p Z ≤ N := by
  unfold epochCount
  calc
    _ ≤ ∑ _n ∈ Finset.range N, 1 :=
      Finset.sum_le_sum (fun n _ => epochIndicator_le_one _)
    _ = N := by simp

theorem measurable_epochCount (N : ℕ) (p : State) : Measurable (epochCount N p) := by
  unfold epochCount
  exact Finset.measurable_sum _ (fun n _ =>
    (measurable_from_top (f := epochIndicator)).comp (measurable_excursionState n p))

theorem epochCount_cast_eq_pathCount (N : ℕ) (p : State) (Z : Tape) :
    (epochCount N p Z : ℝ) =
      pathCount (fun q => (epochIndicator q : ℝ)) N p Z := by
  rw [pathCount_eq_sum]
  simp only [epochCount, Nat.cast_sum]

theorem epochCount_prefix (N : ℕ) (p : State) (Z Z' : Tape)
    (hZ : ∀ i < N, Z i = Z' i) : epochCount N p Z = epochCount N p Z' := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [excursionState_prefix n p Z Z' (fun i hi => hZ i
    (hi.trans (Finset.mem_range.mp hn)))]

/-- The m-th pre-step epoch occurs at raw time n, if it occurs at all. -/
def epochCut (p : State) (m n : ℕ) : Set Tape :=
  {Z | integerEpoch (excursionState n p Z) ∧ epochCount n p Z = m}

theorem measurableSet_epochCut (p : State) (m n : ℕ) : MeasurableSet (epochCut p m n) := by
  have hs : MeasurableSet {q : State | integerEpoch q} := trivial
  exact (hs.preimage (measurable_excursionState n p)).inter
    ((measurable_epochCount n p) (measurableSet_singleton m))

theorem epochCut_prefix (p : State) (m n : ℕ) (Z Z' : Tape)
    (hZ : ∀ i < n, Z i = Z' i) : Z ∈ epochCut p m n ↔ Z' ∈ epochCut p m n := by
  simp only [epochCut, Set.mem_ofPred_eq,
    excursionState_prefix n p Z Z' hZ, epochCount_prefix n p Z Z' hZ]

theorem epochCut_pairwise_disjoint (p : State) (m : ℕ) :
    Pairwise (fun n n' => Disjoint (epochCut p m n) (epochCut p m n')) := by
  intro n n' hne
  apply Set.disjoint_left.mpr
  intro Z hn hn'
  change integerEpoch (excursionState n p Z) ∧ epochCount n p Z = m at hn
  change integerEpoch (excursionState n' p Z) ∧ epochCount n' p Z = m at hn'
  have hi : epochIndicator (excursionState n p Z) = 1 := ite_eq_left hn.1
  have hi' : epochIndicator (excursionState n' p Z) = 1 := ite_eq_left hn'.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc := epochCount_mono p Z (show n + 1 ≤ n' by omega)
    change epochCount (n + 1) p Z ≤ epochCount n' p Z at hc
    rw [epochCount_succ, hi, hn.2, hn'.2] at hc
    omega
  · have hc := epochCount_mono p Z (show n' + 1 ≤ n by omega)
    change epochCount (n' + 1) p Z ≤ epochCount n p Z at hc
    rw [epochCount_succ, hi', hn'.2, hn.2] at hc
    omega

/-- A finite prefix is filled with zeros only to evaluate its determined
past event; no future bit of an actual path is replaced. -/
def extendPrefix (n : ℕ) (w : Fin n → Bool) : Tape :=
  fun i => if h : i < n then w ⟨i, h⟩ else false

def epochCutCylinder (p : State) (m n : ℕ) : Set (Fin n → Bool) :=
  {w | extendPrefix n w ∈ epochCut p m n}

theorem measurableSet_epochCutCylinder (p : State) (m n : ℕ) :
    MeasurableSet (epochCutCylinder p m n) := (Set.toFinite _).measurableSet

theorem epochCut_eq_prefixEvent (p : State) (m n : ℕ) :
    epochCut p m n = prefixEvent n (epochCutCylinder p m n) := by
  ext Z
  change (Z ∈ epochCut p m n) ↔
    extendPrefix n (tapePrefix n Z) ∈ epochCut p m n
  apply epochCut_prefix
  intro i hi
  simp only [extendPrefix, dite_eq_left hi, tapePrefix]

/-- The m-th actual epoch exposes a fresh future tape, with nonarrival
mass retained explicitly by the disjoint cut family. -/
theorem epochCut_future_factorization (p : State) (m : ℕ)
    (E : Set Tape) (hE : MeasurableSet E) :
    clockTapeLaw (⋃ n, epochCut p m n ∩ shift n ⁻¹' E) =
      clockTapeLaw (⋃ n, epochCut p m n) * clockTapeLaw E := by
  have hd : Pairwise (Disjoint on fun n => prefixEvent n (epochCutCylinder p m n)) := by
    simpa only [← epochCut_eq_prefixEvent] using epochCut_pairwise_disjoint p m
  have h := stopped_cylinder_factorization fairBitLaw (epochCutCylinder p m)
    (measurableSet_epochCutCylinder p m) hd E hE
  simpa only [← epochCut_eq_prefixEvent, tapeLaw, clockTapeLaw] using h

/-- The ordinary epoch coordinate, used only on the actual odd raw section. -/
def epochCoordinate (p : State) : RawState :=
  ((((p.level - 1) / 2 : ℕ) : Z2), (p.offset : Z2))

theorem measurable_epochCoordinate (n : ℕ) (p : State) :
    Measurable (fun Z => epochCoordinate (excursionState n p Z)) :=
  (measurable_from_top (f := epochCoordinate)).comp (measurable_excursionState n p)

/-- Law of the m-th actual epoch; nonarrival contributes no mass. -/
def epochLaw (p : State) (m : ℕ) : Measure RawState :=
  Measure.sum (fun n => Measure.map (fun Z => epochCoordinate (excursionState n p Z))
    (clockTapeLaw.restrict (epochCut p m n)))

theorem epochLaw_mass (p : State) (m : ℕ) :
    epochLaw p m univ = clockTapeLaw (⋃ n, epochCut p m n) := by
  rw [epochLaw, Measure.sum_apply _ MeasurableSet.univ,
    measure_iUnion (epochCut_pairwise_disjoint p m) (measurableSet_epochCut p m)]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (measurable_epochCoordinate n p) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]

theorem epochLaw_mass_le_one (p : State) (m : ℕ) : epochLaw p m univ ≤ 1 := by
  rw [epochLaw_mass]
  exact prob_le_one

/-- Expected total epoch occupation through m visits; its normalization is
the mass of this sum, never the average of pathwise proportions. -/
def epochOccupation (p : State) (m : ℕ) : Measure RawState :=
  ∑ v ∈ Finset.range m, epochLaw p v

def epochNormalizer (p : State) (m : ℕ) : ℝ := (epochOccupation p m univ).toReal

def normalizedEpochOccupation (p : State) (m : ℕ) : Measure RawState :=
  (epochOccupation p m univ)⁻¹ • epochOccupation p m

theorem epochOccupation_mass_le (p : State) (m : ℕ) :
    epochOccupation p m univ ≤ (m : ℝ≥0∞) := by
  rw [epochOccupation, sum_apply]
  calc
    _ ≤ ∑ _v ∈ Finset.range m, (1 : ℝ≥0∞) :=
      Finset.sum_le_sum (fun v _ => epochLaw_mass_le_one p v)
    _ = (m : ℝ≥0∞) := by simp

/-- The zero-level departure precedes the positive excursion freezing rule. -/
def departedState (d : ℤ) (Z : Tape) : State := advance ⟨0, d⟩ (Z 0)

theorem departedState_level (d : ℤ) (hd : d % 2 ≠ 0) (Z : Tape) :
    (departedState d Z).level = 1 := by
  cases hb : Z 0 <;> simp [departedState, hb, advance, hd]

def departedExcursionState (d : ℤ) (n : ℕ) (Z : Tape) : State :=
  excursionState n (departedState d Z) (shift 1 Z)

/-- Departure is counted once; all following raw observations are positive
steps and freeze at the first boundary arrival, before coasts. -/
def departedPhysicalClock (d : ℤ) (N : ℕ) (Z : Tape) : ℝ :=
  physicalClock N (departedState d Z) (shift 1 Z)

theorem departedPhysicalClock_sum (d : ℤ) (N : ℕ) (Z : Tape) :
    departedPhysicalClock d N Z =
      1 + ∑ n ∈ Finset.range N,
        if 0 < (departedExcursionState d n Z).level then (1 : ℝ) else 0 := by
  rw [departedPhysicalClock, physicalClock, pathCount_eq_sum]
  rfl

end
end Collatz.N04ExcursionProcess
