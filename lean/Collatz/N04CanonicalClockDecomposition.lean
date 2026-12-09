import Collatz.N04DepartureMoments

/-!
# Literal canonical raw clock partition

Every preabsorption raw step is either a departure/positive-excursion
step or a nonabsorbed zero-level coast. The departure index used by each
excursion step is the count AFTER that step's initial state is inspected.
The first return includes its departure and excludes coasts.
-/

namespace Collatz.N04CanonicalClockDecomposition

noncomputable section

open Set Filter MeasureTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale
open Collatz.N04DepartureLawTransfer Collatz.N04AEDepartureLawTransfer
open Collatz.N04DeparturePayloads Collatz.N04DepartureMoments
open Collatz.N04StoppedHoldingMoments Collatz.N04RandomSumComposition
open Collatz.N04StoppedFreshTape
open scoped BigOperators Classical

def excursionStepReward (p : State) : ℝ :=
  if canonicalDeparture p = 1 ∨ 0 < p.level then 1 else 0

def charge (j k : ℕ) (Z : Tape) : ℝ :=
  if canonicalDepartureCount (k + 1) Z = j + 1 ∧
    (canonicalDeparture (canonicalPath k Z) = 1 ∨ 0 < (canonicalPath k Z).level)
  then 1 else 0

theorem pastExcursion_succ (N j : ℕ) (Z : Tape) :
    canonicalPastExcursionLength (N + 1) j Z = canonicalPastExcursionLength N j Z + charge j N Z :=
  Finset.sum_range_succ _ _

theorem departure_zero_positive (p : State) (hp : 0 < p.level) : canonicalDeparture p = 0 := by
  simp [canonicalDeparture, ne_of_gt hp]

theorem zero_level_no_departure_stays (p : State) (b : Bool)
    (hp : p.level = 0) (hd : canonicalDeparture p = 0) : (advance p b).level = 0 := by
  have he : p.offset % 2 = 0 := by
    by_contra h
    simp [canonicalDeparture, hp, h] at hd
  simpa only [Holding.advance_level_even he b] using hp

theorem charge_before_cut (j m k : ℕ) (Z : Tape)
    (hm : Z ∈ canonicalDepartureCut j m) (hk : k < m) : charge j k Z = 0 := by
  have hmono := canonicalDepartureCount_mono Z (show k + 1 ≤ m by omega)
  dsimp only at hmono
  have hc : canonicalDepartureCount m Z = j := hm.1
  have hne : canonicalDepartureCount (k + 1) Z ≠ j + 1 := by omega
  simp [charge, hne]

theorem pastExcursion_before_cut (j m : ℕ) (Z : Tape) (hm : Z ∈ canonicalDepartureCut j m) :
    canonicalPastExcursionLength m j Z = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  exact charge_before_cut j m k Z hm (Finset.mem_range.1 hk)

theorem raw_future_agreement (j m r : ℕ) (Z : Tape) (hm : Z ∈ canonicalDepartureCut j m) :
    rawFutureState (departureOffset j Z) r (shift m Z) = canonicalPath (m + r) Z := by
  unfold rawFutureState
  rw [← canonical_state_at_cut j m Z hm, ← canonicalPath_add]

theorem count_during_excursion (j m r : ℕ) (Z : Tape)
    (hm : Z ∈ canonicalDepartureCut j m)
    (hr : r ≤ firstReturn (departureOffset j Z, shift m Z)) (hrpos : 0 < r) :
    canonicalDepartureCount (m + r) Z = j + 1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      rw [Nat.add_one, canonicalDepartureCount_succ, hm.1, hm.2]
    · have hr0 : 0 < r := by omega
      have hp := firstReturn_intermediate_positive (departureOffset j Z) (shift m Z) hr0 (by omega)
      rw [raw_future_agreement j m r Z hm] at hp
      rw [Nat.add_succ, canonicalDepartureCount_succ,
        ih (by omega) hr0, departure_zero_positive _ hp]

theorem charge_during_excursion (j m r : ℕ) (Z : Tape)
    (hm : Z ∈ canonicalDepartureCut j m)
    (hr : r < firstReturn (departureOffset j Z, shift m Z)) : charge j (m + r) Z = 1 := by
  have hc := count_during_excursion j m (r + 1) Z hm (by omega) (by omega)
  have hclock : canonicalDeparture (canonicalPath (m + r) Z) = 1 ∨
      0 < (canonicalPath (m + r) Z).level := by
    by_cases hz : r = 0
    · subst r
      exact Or.inl (by simpa using hm.2)
    · have hp := firstReturn_intermediate_positive (departureOffset j Z) (shift m Z)
        (by omega) hr
      rw [raw_future_agreement j m r Z hm] at hp
      exact Or.inr hp
  have heq : canonicalDepartureCount (m + r + 1) Z = j + 1 := by simpa [Nat.add_assoc] using hc
  simp [charge, heq, hclock]

theorem pastExcursion_through_return (j m r : ℕ) (Z : Tape)
    (hm : Z ∈ canonicalDepartureCut j m)
    (hr : r ≤ firstReturn (departureOffset j Z, shift m Z)) :
    canonicalPastExcursionLength (m + r) j Z = (r : ℝ) := by
  induction r with
  | zero => simpa using pastExcursion_before_cut j m Z hm
  | succ r ih =>
    rw [Nat.add_succ, pastExcursion_succ, ih (by omega),
      charge_during_excursion j m r Z hm (by omega), Nat.cast_add, Nat.cast_one]

/-- Once excursion j has returned, either the count has increased or the
state remains at zero level. Hence no later step is charged to j. -/
theorem no_later_charge (j e r : ℕ) (Z : Tape)
    (hc : canonicalDepartureCount e Z = j + 1) (he : (canonicalPath e Z).level = 0) :
    charge j (e + r) Z = 0 ∧
      (j + 2 ≤ canonicalDepartureCount (e + r) Z ∨
        (canonicalDepartureCount (e + r) Z = j + 1 ∧ (canonicalPath (e + r) Z).level = 0)) := by
  have hinv : ∀ r, j + 2 ≤ canonicalDepartureCount (e + r) Z ∨
      (canonicalDepartureCount (e + r) Z = j + 1 ∧ (canonicalPath (e + r) Z).level = 0) := by
    intro r
    induction r with
    | zero => exact Or.inr (by simpa using And.intro hc he)
    | succ r ih =>
      rcases ih with hbig | ⟨hcount, hlevel⟩
      · have hm := canonicalDepartureCount_mono Z (show e + r ≤ e + (r + 1) by omega)
        dsimp only at hm
        exact Or.inl (by omega)
      · by_cases hd : canonicalDeparture (canonicalPath (e + r) Z) = 0
        · apply Or.inr
          constructor
          · rw [Nat.add_succ, canonicalDepartureCount_succ, hcount, hd]
          · rw [Nat.add_succ, canonicalPath]
            exact zero_level_no_departure_stays _ _ hlevel hd
        · have hone : canonicalDeparture (canonicalPath (e + r) Z) = 1 := by
            have hb := canonicalDeparture_le_one (canonicalPath (e + r) Z)
            omega
          apply Or.inl
          rw [show e + (r + 1) = (e + r) + 1 by omega,
            canonicalDepartureCount_succ, hcount, hone]
  refine ⟨?_, hinv r⟩
  rcases hinv r with hbig | ⟨hcount, hlevel⟩
  · have hm := canonicalDepartureCount_mono Z (show e + r ≤ e + r + 1 by omega)
    dsimp only at hm
    have hne : canonicalDepartureCount (e + r + 1) Z ≠ j + 1 := by omega
    simp [charge, hne]
  · by_cases hd : canonicalDeparture (canonicalPath (e + r) Z) = 0
    · simp [charge, hd, hlevel]
    · have hone : canonicalDeparture (canonicalPath (e + r) Z) = 1 := by
        have hb := canonicalDeparture_le_one (canonicalPath (e + r) Z)
        omega
      have hne : canonicalDepartureCount (e + r + 1) Z ≠ j + 1 := by
        rw [canonicalDepartureCount_succ, hcount, hone]
        omega
      simp [charge, hne]

theorem pastExcursion_after_return (j m r N : ℕ) (Z : Tape)
    (hm : Z ∈ canonicalDepartureCut j m) (hret : returns (departureOffset j Z) (shift m Z))
    (hr : r = firstReturn (departureOffset j Z, shift m Z)) (hN : m + r ≤ N) :
    canonicalPastExcursionLength N j Z = (r : ℝ) := by
  have hs := firstReturn_spec (departureOffset j Z) (shift m Z) hret
  rw [← hr] at hs
  have hc := count_during_excursion j m r Z hm (by omega) hs.1
  have he : (canonicalPath (m + r) Z).level = 0 := by
    rw [← raw_future_agreement j m r Z hm]
    exact hs.2
  have hbase := pastExcursion_through_return j m r Z hm (by omega)
  have heq : N = (m + r) + (N - (m + r)) := by omega
  rw [heq]
  generalize N - (m + r) = q
  induction q with
  | zero => simpa using hbase
  | succ q ih =>
    rw [Nat.add_succ, pastExcursion_succ, ih, (no_later_charge j (m + r) q Z hc he).1, add_zero]

/-- Completed actual R_j equals its entire raw attributed cost by any
absorbing horizon. This retains the whole first-return interval. -/
theorem actual_length_eq_past_at_absorption (j N : ℕ) (Z : Tape)
    (hN : canonicalPath N Z = absorbed) (hj : j < canonicalDepartureCount N Z) :
    actualExcursionLength j Z = canonicalPastExcursionLength N j Z := by
  obtain ⟨m, hm, hcut⟩ := canonical_cut_exists_before N j Z hj
  have hstate : rawFutureState (departureOffset j Z) (N - m) (shift m Z) = absorbed := by
    rw [raw_future_agreement j m (N - m) Z hcut]
    have heq : m + (N - m) = N := by omega
    rw [heq, hN]
  have hret : returns (departureOffset j Z) (shift m Z) :=
    ⟨N - m, by omega, by rw [hstate]; rfl⟩
  have hrle : firstReturn (departureOffset j Z, shift m Z) ≤ N - m :=
    Nat.find_min' _ (Or.inl ⟨by omega, by rw [hstate]; rfl⟩)
  rw [actualExcursionLength_at_cut j m Z hcut]
  change (firstReturn (departureOffset j Z, shift m Z) : ℝ) = _
  exact (pastExcursion_after_return j m _ N Z hcut hret rfl (by omega)).symm

theorem positive_level_count_nonzero (k : ℕ) (Z : Tape) :
    0 < (canonicalPath k Z).level → 0 < canonicalDepartureCount k Z := by
  induction k with
  | zero => simp [canonicalPath]
  | succ k ih =>
    intro hp
    by_cases hc : 0 < canonicalDepartureCount k Z
    · rw [canonicalDepartureCount_succ]
      omega
    · have hl : (canonicalPath k Z).level = 0 := by
        by_contra h
        have hh := ih (Nat.pos_of_ne_zero h)
        omega
      have hd : canonicalDeparture (canonicalPath k Z) ≠ 0 := by
        intro hd
        rw [canonicalPath] at hp
        have hz := zero_level_no_departure_stays (canonicalPath k Z) (Z k) hl hd
        omega
      rw [canonicalDepartureCount_succ]
      omega

theorem charge_sum_at_step (N k : ℕ) (Z : Tape) (hk : k < N) :
    (∑ j ∈ Finset.range (canonicalDepartureCount N Z), charge j k Z) =
      excursionStepReward (canonicalPath k Z) := by
  classical
  by_cases hclock : canonicalDeparture (canonicalPath k Z) = 1 ∨ 0 < (canonicalPath k Z).level
  · have hpos : 0 < canonicalDepartureCount (k + 1) Z := by
      rcases hclock with hd | hp
      · rw [canonicalDepartureCount_succ, hd]
        omega
      · have hc := positive_level_count_nonzero k Z hp
        rw [canonicalDepartureCount_succ]
        omega
    let j := canonicalDepartureCount (k + 1) Z - 1
    have hj : j + 1 = canonicalDepartureCount (k + 1) Z := by dsimp [j]; omega
    have hmono := canonicalDepartureCount_mono Z (show k + 1 ≤ N by omega)
    dsimp only at hmono
    have hjmem : j ∈ Finset.range (canonicalDepartureCount N Z) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single j]
    · simp [charge, hj, hclock, excursionStepReward]
    · intro i _ hij
      have hne : canonicalDepartureCount (k + 1) Z ≠ i + 1 := by omega
      simp [charge, hne]
    · intro h
      exact (h hjmem).elim
  · have hz : ∀ j, charge j k Z = 0 := fun j => by simp [charge, hclock]
    simp [hz, excursionStepReward, hclock]

theorem total_past_excursion_cost (N : ℕ) (Z : Tape) :
    (∑ j ∈ Finset.range (canonicalDepartureCount N Z), canonicalPastExcursionLength N j Z) =
      ∑ k ∈ Finset.range N, excursionStepReward (canonicalPath k Z) := by
  unfold canonicalPastExcursionLength
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  exact charge_sum_at_step N k Z (Finset.mem_range.1 hk)

theorem raw_step_partition (p : State) (hp : p ≠ absorbed) :
    excursionStepReward p + coastReward p = 1 := by
  by_cases hs : p.level = 0
  · have hD : p.offset ≠ 0 := by
      intro h
      apply hp
      cases p
      simp_all [absorbed]
    by_cases he : p.offset % 2 = 0
    · have hd : canonicalDeparture p = 0 := by simp [canonicalDeparture, he]
      simp [excursionStepReward, coastReward, hs, hD, he, hd]
    · have hd : canonicalDeparture p = 1 := by simp [canonicalDeparture, hs, he]
      simp [excursionStepReward, coastReward, hs, he, hd]
  · have hspos : 0 < p.level := Nat.pos_of_ne_zero hs
    simp [excursionStepReward, coastReward, hs, hspos]

theorem preabsorption_nonabsorbed (Z : Tape) {k : ℕ} (hk : k < canonicalAbsorptionTime Z) :
    canonicalPath k Z ≠ absorbed := by
  intro h
  have hn := Nat.find_min (absorptionCandidate_exists Z) hk
  exact hn (Or.inl h)

/-- The actual absorption clock is exactly all completed physical
excursions plus the total level-zero coast, almost surely. -/
theorem canonical_clock_decomposition : ∀ᵐ Z ∂clockTapeLaw,
    (canonicalAbsorptionTime Z : ℝ) =
      stoppedSum canonicalFiniteDepartureCount actualExcursionLength Z + totalCoast Z := by
  filter_upwards [canonicalAbsorbs_ae] with Z hZ
  let N := canonicalAbsorptionTime Z
  have habs : canonicalPath N Z = absorbed := canonicalAbsorptionTime_hits Z hZ
  have hexc : stoppedSum canonicalFiniteDepartureCount actualExcursionLength Z =
      ∑ k ∈ Finset.range N, excursionStepReward (canonicalPath k Z) := by
    calc
      _ = ∑ j ∈ Finset.range (canonicalDepartureCount N Z), canonicalPastExcursionLength N j Z := by
        apply Finset.sum_congr rfl
        intro j hj
        exact actual_length_eq_past_at_absorption j N Z habs (Finset.mem_range.1 hj)
      _ = _ := total_past_excursion_cost N Z
  have hcoast : totalCoast Z = ∑ k ∈ Finset.range N, coastReward (canonicalPath k Z) := by
    rw [totalCoast, finiteReward_eq_sum]
    simp only [initial, ← canonicalPath_eq_driverRun]
    rfl
  rw [hexc, hcoast, ← Finset.sum_add_distrib]
  calc
    (N : ℝ) = ∑ _k ∈ Finset.range N, (1 : ℝ) := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (raw_step_partition _ (preabsorption_nonabsorbed Z (Finset.mem_range.1 hk))).symm

/-- The predeparture deadline retains previous excursions AND coasts.
Each preceding excursion has finished before a later active departure. -/
theorem canonical_departure_chronology : ∀ᵐ Z ∂clockTapeLaw,
    ∀ i j, i < j → j < canonicalFiniteDepartureCount Z →
      departureDeadline i Z + actualExcursionLength i Z ≤ departureDeadline j Z := by
  filter_upwards [canonicalAbsorbs_ae] with Z hZ
  intro i j hij hj
  obtain ⟨n, _, hcut⟩ := canonical_cut_exists_before (canonicalAbsorptionTime Z) j Z hj
  obtain ⟨m, _, hm, hret, hle⟩ := earlier_return_before_cut j i n Z hcut hij
  rw [actualExcursionLength_at_cut i m Z hm]
  unfold departureDeadline excursionLength
  rw [departureTime_at_cut i m Z hm, departureTime_at_cut j n Z hcut]
  have hnat : m + firstReturn (departureOffset i Z, shift m Z) ≤ n := by omega
  exact_mod_cast hnat

theorem measurable_absorptionClock :
    Measurable (fun Z => (canonicalAbsorptionTime Z : ℝ)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_canonicalAbsorptionTime

theorem departureDeadline_nonneg (i : ℕ) (Z : Tape) : 0 ≤ departureDeadline i Z := Nat.cast_nonneg _

end
end Collatz.N04CanonicalClockDecomposition
