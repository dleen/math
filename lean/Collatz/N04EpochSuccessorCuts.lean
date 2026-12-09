import Collatz.N04ExcursionProcess

/-!
# Reindexing consecutive chronological epoch cuts

The next epoch is counted from the actual state and suffix at the current
epoch. These are pathwise identities of the killed canonical process; they
are the event-level adapter needed before integrating a consecutive-epoch
recurrence. No transition or stationary-law premise is inserted.
-/

namespace Collatz.N04EpochSuccessorCuts

noncomputable section

open Set
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess
open scoped BigOperators
open scoped Classical

theorem epochCount_add (n k : ℕ) (p : State) (Z : Tape) :
    epochCount (n + k) p Z = epochCount n p Z +
      epochCount k (excursionState n p Z) (shift n Z) := by
  unfold epochCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [excursionState_add]

/-- On the current epoch event, the following global cut is precisely the
first subsequent epoch cut of the restarted path. The initial epoch itself
has restarted label zero, so this equality retains the positive-return convention. -/
theorem epochCut_successor_shift (p : State) (m n k : ℕ) (Z : Tape)
    (hcurrent : Z ∈ epochCut p m n) :
    Z ∈ epochCut p (m + 1) (n + k) ↔
      shift n Z ∈ epochCut (excursionState n p Z) 1 k := by
  have hm : epochCount n p Z = m := hcurrent.2
  change (integerEpoch (excursionState (n + k) p Z) ∧
      epochCount (n + k) p Z = m + 1) ↔
    (integerEpoch (excursionState k (excursionState n p Z) (shift n Z)) ∧
      epochCount k (excursionState n p Z) (shift n Z) = 1)
  rw [excursionState_add, epochCount_add, hm]
  simp only [Nat.add_left_cancel_iff]

theorem successor_cut_has_positive_gap (p : State) (m n : ℕ) (Z : Tape)
    (hcurrent : Z ∈ epochCut p m n) :
    Z ∉ epochCut p (m + 1) n := by
  intro hnext
  have hm : epochCount n p Z = m := hcurrent.2
  have hn : epochCount n p Z = m + 1 := hnext.2
  omega

/-- Every positive epoch count has a literal preceding labelled epoch;
there is no missing predecessor event in the successor-law reindexing. -/
theorem epochCount_successor_has_cut (p : State) (m t : ℕ) (Z : Tape)
    (hcount : epochCount t p Z = m + 1) :
    ∃ n < t, Z ∈ epochCut p m n := by
  induction t with
  | zero => simp only [epochCount_zero] at hcount; omega
  | succ t ih =>
    rw [epochCount_succ] at hcount
    by_cases h : integerEpoch (excursionState t p Z)
    · have hc : epochCount t p Z = m := by
        simp only [epochIndicator, ite_eq_left h] at hcount
        omega
      exact ⟨t, by omega, h, hc⟩
    · have hc : epochCount t p Z = m + 1 := by
        simpa only [epochIndicator, ite_eq_right h, Nat.add_zero] using hcount
      obtain ⟨n, hn, hcut⟩ := ih hc
      exact ⟨n, by omega, hcut⟩

/-- The global successor cut is a union of actual prefix cuts followed by
their first-return suffix event. The observed state is preserved inside each
event; it is not replaced by a fresh offset law. -/
theorem epochCut_successor_union (p : State) (m t : ℕ) :
    epochCut p (m + 1) t = ⋃ n ∈ Finset.range t,
      {Z : Tape | Z ∈ epochCut p m n ∧
        shift n Z ∈ epochCut (excursionState n p Z) 1 (t - n)} := by
  ext Z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hnext
    obtain ⟨n, hn, hcurrent⟩ := epochCount_successor_has_cut p m t Z hnext.2
    refine ⟨n, Finset.mem_range.mpr hn, hcurrent, ?_⟩
    apply (epochCut_successor_shift p m n (t - n) Z hcurrent).mp
    simpa only [Nat.add_sub_of_le (Nat.le_of_lt hn)] using hnext
  · rintro ⟨n, hn, hcurrent, hfuture⟩
    have hnext := (epochCut_successor_shift p m n (t - n) Z hcurrent).mpr hfuture
    simpa only [Nat.add_sub_of_le (Nat.le_of_lt (Finset.mem_range.mp hn))] using hnext

end
end Collatz.N04EpochSuccessorCuts
