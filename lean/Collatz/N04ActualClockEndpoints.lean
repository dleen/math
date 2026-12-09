import Collatz.N04RelativeClockAssembly
import Collatz.N04DirectionExtraction
import Collatz.N04CanonicalClockDecomposition

/-! Literal first-return endpoint bindings for the compensated odd and even
clocks. The cap is strictly above the complete number of entries, so neither
augmented clock can stop early. Departure is included exactly once; the
terminal killing direction is included and has a zero even holding. -/

namespace Collatz.N04ActualClockEndpoints

noncomputable section

open Set Filter MeasureTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction
open Collatz.N04StoppedHoldingMoments Collatz.N04StoppedClockMartingale
open Collatz.N04EvenClockControl Collatz.N04DirectionExtraction
open Collatz.N04DeparturePayloads Collatz.N04RelativeClockAssembly
open scoped BigOperators Classical

def rawCount (f : State → ℕ) (x : OddOffset) (W : Tape) (n : ℕ) : ℕ :=
  ∑ r ∈ Finset.range n, f (rawFutureState x r W)

def rawSum (f : State → ℝ) (x : OddOffset) (W : Tape) (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range n, f (rawFutureState x r W)

theorem rawCount_succ (f : State → ℕ) (x : OddOffset) (W : Tape) (n : ℕ) :
    rawCount f x W (n + 1) = rawCount f x W n + f (rawFutureState x n W) :=
  Finset.sum_range_succ _ _

theorem rawSum_succ (f : State → ℝ) (x : OddOffset) (W : Tape) (n : ℕ) :
    rawSum f x W (n + 1) = rawSum f x W n + f (rawFutureState x n W) :=
  Finset.sum_range_succ _ _

theorem rawCount_mono (f : State → ℕ) (x : OddOffset) (W : Tape)
    {n N : ℕ} (hn : n ≤ N) : rawCount f x W n ≤ rawCount f x W N := by
  unfold rawCount
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hn)

theorem rawFutureState_succ (x : OddOffset) (W : Tape) (n : ℕ) :
    rawFutureState x (n + 1) W = advance (rawFutureState x n W) (W n) :=
  driverRun_succ_end advance n _ W

/-- Exact augmented odd-clock state while the complete entry cap is inactive. -/
theorem oddClock_binding (m : ℕ) (x : OddOffset) (W : Tape) (n : ℕ)
    (hn : n ≤ firstReturn (x, W))
    (hm : rawCount oddLanding x W (firstReturn (x, W)) < m) :
    driverRun (oddClockStep m) n (oddClockInitial (x : ℤ)) W =
      ⟨rawFutureState x n W, rawCount oddHold x W n,
        rawCount oddLanding x W n, decide (n = 0)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hnR : n < firstReturn (x, W) := by omega
      have hcap : rawCount oddLanding x W n < m :=
        lt_of_le_of_lt (rawCount_mono oddLanding x W (by omega)) hm
      have hdone : ¬oddClockDone m
          ⟨rawFutureState x n W, rawCount oddHold x W n,
            rawCount oddLanding x W n, decide (n = 0)⟩ := by
        intro hd
        change ((decide (n = 0) = false ∧ (rawFutureState x n W).level = 0) ∨
          (m ≤ rawCount oddLanding x W n ∧ oddRemaining (rawFutureState x n W) = 0)) at hd
        rcases hd with ⟨hdep, hlevel⟩ | ⟨hentry, _⟩
        · by_cases hz : n = 0
          · subst n
            simp at hdep
          · have hp := firstReturn_intermediate_positive x W (Nat.pos_of_ne_zero hz) hnR
            omega
        · omega
      rw [driverRun_succ_end, ih (by omega), oddClockStep, ite_eq_right hdone,
        rawFutureState_succ, rawCount_succ, rawCount_succ]
      simp only [Nat.succ_ne_zero, decide_false]

/-- Exact augmented even-clock state, including every predictable grant. -/
theorem evenClock_binding (m : ℕ) (x : OddOffset) (W : Tape) (n : ℕ)
    (hn : n ≤ firstReturn (x, W))
    (hm : rawCount evenEntryCount x W (firstReturn (x, W)) < m) :
    driverRun (evenClockStep m) n (evenClockInitial (x : ℤ)) W =
      ⟨rawFutureState x n W, rawCount evenHold x W n,
        rawSum evenPredictable x W n, rawCount evenEntryCount x W n,
        rawSum evenVariation x W n, decide (n = 0)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hnR : n < firstReturn (x, W) := by omega
      have hcap : rawCount evenEntryCount x W n < m :=
        lt_of_le_of_lt (rawCount_mono evenEntryCount x W (by omega)) hm
      have hdone : ¬evenClockDone m
          ⟨rawFutureState x n W, rawCount evenHold x W n,
            rawSum evenPredictable x W n, rawCount evenEntryCount x W n,
            rawSum evenVariation x W n, decide (n = 0)⟩ := by
        intro hd
        change ((decide (n = 0) = false ∧ (rawFutureState x n W).level = 0) ∨
          (m ≤ rawCount evenEntryCount x W n ∧ evenRemaining (rawFutureState x n W) = 0)) at hd
        rcases hd with ⟨hdep, hlevel⟩ | ⟨hentry, _⟩
        · by_cases hz : n = 0
          · subst n
            simp at hdep
          · have hp := firstReturn_intermediate_positive x W (Nat.pos_of_ne_zero hz) hnR
            omega
        · omega
      rw [driverRun_succ_end, ih (by omega), evenClockStep, ite_eq_right hdone,
        rawFutureState_succ, rawCount_succ, rawCount_succ, rawSum_succ, rawSum_succ]
      simp only [Nat.succ_ne_zero, decide_false]

theorem firstReturn_remaining_zero (x : OddOffset) (W : Tape) (hret : returns x W) :
    oddRemaining (rawFutureState x (firstReturn (x, W)) W) = 0 ∧
      evenRemaining (rawFutureState x (firstReturn (x, W)) W) = 0 ∧
      remainingMean (rawFutureState x (firstReturn (x, W)) W) = 0 := by
  have hz := (firstReturn_spec x W hret).2
  exact ⟨oddRemaining_even_level _ (by simp only [hz, Nat.zero_mod]),
    by simp only [evenRemaining, hz, Nat.zero_mod, ite_true, remainingMean_boundary _ hz],
    remainingMean_boundary _ hz⟩

theorem oddClock_firstReturn (m : ℕ) (x : OddOffset) (W : Tape) (hret : returns x W)
    (hm : rawCount oddLanding x W (firstReturn (x, W)) < m) :
    oddClock m (x : ℤ) (firstReturn (x, W)) W =
      (rawCount oddHold x W (firstReturn (x, W)) : ℝ) -
        (rawCount oddLanding x W (firstReturn (x, W)) : ℝ) := by
  rw [oddClock, oddClock_binding m x W _ le_rfl hm, oddClockValue,
    (firstReturn_remaining_zero x W hret).1, add_zero]

theorem evenClock_firstReturn (m : ℕ) (x : OddOffset) (W : Tape) (hret : returns x W)
    (hm : rawCount evenEntryCount x W (firstReturn (x, W)) < m) :
    evenClock m (x : ℤ) (firstReturn (x, W)) W =
      (rawCount evenHold x W (firstReturn (x, W)) : ℝ) -
        rawSum evenPredictable x W (firstReturn (x, W)) := by
  rw [evenClock, evenClock_binding m x W _ le_rfl hm, evenClockValue,
    (firstReturn_remaining_zero x W hret).2.1, add_zero]

/-- The raw first departure is an odd landing; subsequent rewards are the
literal postdeparture frozen excursion. -/
theorem rawCount_postdeparture (f : State → ℕ) (x : OddOffset) (W : Tape)
    (N : ℕ) (hN : N + 1 ≤ firstReturn (x, W)) :
    rawCount f x W (N + 1) = f ⟨0, (x : ℤ)⟩ +
      ∑ r ∈ Finset.range N, f (excursionState r (start x W) (shift 1 W)) := by
  unfold rawCount
  rw [Finset.sum_range_succ']
  have heq : (∑ r ∈ Finset.range N, f (rawFutureState x (r + 1) W)) =
      ∑ r ∈ Finset.range N, f (excursionState r (start x W) (shift 1 W)) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [excursionState_before_firstReturn x W r (by
      have := Finset.mem_range.mp hr; omega)]
  rw [heq]
  exact Nat.add_comm _ _

/-- Odd direction entries are precisely the actual integer epoch tests. -/
theorem evenEntryCount_eq_epochIndicator (p : State) :
    evenEntryCount p = epochIndicator p := by
  unfold evenEntryCount evenEntry epochIndicator
  rw [integerEpoch_iff]

/-- Number of literal odd-level direction entries, including the killer. -/
def T (x : OddOffset) (W : Tape) : ℕ :=
  rawCount evenEntryCount x W (firstReturn (x, W))

theorem T_eq_actual_epochs (x : OddOffset) (W : Tape) (hret : returns x W) :
    T x W = epochCount (firstReturn (x, W) - 1) (start x W) (shift 1 W) := by
  have hr := firstReturn_ge_two x W hret
  have hR : firstReturn (x, W) = (firstReturn (x, W) - 1) + 1 := by omega
  unfold T
  conv_lhs => rw [hR]
  rw [rawCount_postdeparture evenEntryCount x W _ (by omega)]
  have hz : evenEntryCount (⟨0, (x : ℤ)⟩ : State) = 0 := by
    simp [evenEntryCount, evenEntry]
  rw [hz, zero_add]
  simp only [evenEntryCount_eq_epochIndicator, epochCount]

/-- A finite exact parity balance counts odd and even pre-direction
states. Starting at odd level and ending at zero leaves one more odd entry. -/
theorem direction_epoch_balance (N : ℕ) (p : State) (Z : Tape) :
    directionCount N p Z + (if p.level % 2 = 1 then 1 else 0) =
      2 * epochCount N p Z + (if (excursionState N p Z).level % 2 = 1 then 1 else 0) := by
  induction N with
  | zero =>
      change (0 : ℕ) + (if p.level % 2 = 1 then 1 else 0) =
        2 * 0 + (if p.level % 2 = 1 then 1 else 0)
      omega
  | succ N ih =>
      let q := excursionState N p Z
      change directionCount N p Z + (if p.level % 2 = 1 then 1 else 0) =
        2 * epochCount N p Z + (if q.level % 2 = 1 then 1 else 0) at ih
      have hlocal : directionIndicator q +
          (if q.level % 2 = 1 then 1 else 0) =
          2 * epochIndicator q +
            (if (excursionStep q (Z N)).level % 2 = 1 then 1 else 0) := by
        by_cases hz : q.level = 0
        · have he : ¬integerEpoch q := by rw [integerEpoch_iff]; simp [hz]
          simp [directionIndicator, epochIndicator, excursionStep, hz, he]
        · by_cases hd : q.offset % 2 = 0
          · have he : ¬integerEpoch q := by rw [integerEpoch_iff]; simp [hd]
            simp only [directionIndicator, hd, ne_eq, not_true_eq_false, and_false,
              ite_false, epochIndicator, he, excursionStep, hz, advance, ite_true,
              zero_add, mul_zero]
          · have hdi : directionIndicator q = 1 := by simp [directionIndicator, hz, hd]
            have he : integerEpoch q ↔ q.level % 2 = 1 := by
              rw [integerEpoch_iff]; simp [hd]
            cases hbit : Z N
            · rw [excursionStep, ite_eq_right hz, Holding.advance_level_odd_false hd]
              simp only [hdi, epochIndicator, he]
              have hmod := Nat.mod_lt q.level (by decide : 0 < 2)
              split_ifs <;> omega
            · rw [excursionStep, ite_eq_right hz,
                Holding.advance_level_odd_true (Nat.pos_of_ne_zero hz) hd]
              simp only [hdi, epochIndicator, he]
              have hmod := Nat.mod_lt q.level (by decide : 0 < 2)
              split_ifs <;> omega
      rw [directionCount_succ_end, epochCount_succ, excursionState_succ_end]
      change directionCount N p Z + directionIndicator q +
        (if p.level % 2 = 1 then 1 else 0) =
        2 * (epochCount N p Z + epochIndicator q) +
          (if (excursionStep q (Z N)).level % 2 = 1 then 1 else 0)
      omega

/-- Source normalization; departure is excluded from K and included in K+1. -/
theorem K_add_one_eq_two_T (x : OddOffset) (W : Tape) (hret : returns x W) :
    K x W + 1 = 2 * T x W := by
  have hb := direction_epoch_balance (firstReturn (x, W) - 1) (start x W) (shift 1 W)
  rw [at_firstReturn_zero x W hret, start_level] at hb
  norm_num at hb
  rw [← T_eq_actual_epochs x W hret] at hb
  exact hb

theorem directionIndicator_partition (p : State) (hp : 0 < p.level) :
    directionIndicator p = epochIndicator p + oddLanding p := by
  unfold directionIndicator epochIndicator oddLanding
  rw [integerEpoch_iff]
  have hmod := Nat.mod_lt p.level (by decide : 0 < 2)
  by_cases hd : p.offset % 2 = 0
  · simp [hd]
  · by_cases hs : p.level % 2 = 1
    · simp [hp, hd, hs]
    · simp [hp, hd, show p.level % 2 = 0 by omega]

/-- Departure contributes the additional odd landing; the killer is an odd
epoch direction and contributes no odd landing. -/
theorem oddLandings_eq_T (x : OddOffset) (W : Tape) (hret : returns x W) :
    rawCount oddLanding x W (firstReturn (x, W)) = T x W := by
  let N := firstReturn (x, W) - 1
  have hr := firstReturn_ge_two x W hret
  have hR : firstReturn (x, W) = N + 1 := by dsimp [N]; omega
  have hpart : K x W = T x W +
      ∑ r ∈ Finset.range N, oddLanding (excursionState r (start x W) (shift 1 W)) := by
    rw [K, directionCount_sum, T_eq_actual_epochs x W hret, epochCount]
    change (∑ r ∈ Finset.range N, directionIndicator
      (excursionState r (start x W) (shift 1 W))) = _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hrmem
    have hpos : 0 < (excursionState r (start x W) (shift 1 W)).level := by
      rw [excursionState_before_firstReturn x W r (by
        have := Finset.mem_range.mp hrmem; dsimp [N] at this; omega)]
      exact firstReturn_intermediate_positive x W (by omega) (by
        have := Finset.mem_range.mp hrmem; dsimp [N] at this; omega)
    exact directionIndicator_partition _ hpos
  have hland : rawCount oddLanding x W (firstReturn (x, W)) = 1 +
      ∑ r ∈ Finset.range N, oddLanding (excursionState r (start x W) (shift 1 W)) := by
    rw [hR, rawCount_postdeparture oddLanding x W N (by omega)]
    simp [oddLanding, x.property]
  have hnorm := K_add_one_eq_two_T x W hret
  omega

theorem oddClock_firstReturn_centered (m : ℕ) (x : OddOffset) (W : Tape)
    (hret : returns x W) (hm : T x W < m) :
    oddClock m (x : ℤ) (firstReturn (x, W)) W =
      (rawCount oddHold x W (firstReturn (x, W)) : ℝ) - (T x W : ℝ) := by
  rw [oddClock_firstReturn m x W hret (by rw [oddLandings_eq_T x W hret]; exact hm),
    oddLandings_eq_T x W hret]

theorem evenClock_firstReturn_centered (m : ℕ) (x : OddOffset) (W : Tape)
    (hret : returns x W) (hm : T x W < m) :
    evenClock m (x : ℤ) (firstReturn (x, W)) W =
      (rawCount evenHold x W (firstReturn (x, W)) : ℝ) -
        rawSum evenPredictable x W (firstReturn (x, W)) :=
  evenClock_firstReturn m x W hret hm

/-- Every pre-step after departure is positive until the true first return. -/
theorem raw_firstReturn_partition (x : OddOffset) (W : Tape) (hret : returns x W) :
    (firstReturn (x, W) : ℝ) = (K x W : ℝ) + 1 +
      (rawCount oddHold x W (firstReturn (x, W)) : ℝ) +
      (rawCount evenHold x W (firstReturn (x, W)) : ℝ) := by
  let N := firstReturn (x, W) - 1
  have hr := firstReturn_ge_two x W hret
  have hR : firstReturn (x, W) = N + 1 := by dsimp [N]; omega
  have hhold (f : State → ℕ) (hf : f ⟨0, (x : ℤ)⟩ = 0) :
      (rawCount f x W (firstReturn (x, W)) : ℝ) =
        ∑ r ∈ Finset.range N, (f (excursionState r (start x W) (shift 1 W)) : ℝ) := by
    rw [hR, rawCount_postdeparture f x W N (by omega), hf, zero_add, Nat.cast_sum]
  have hodd := hhold oddHold (by simp [oddHold])
  have heven := hhold evenHold (by simp [evenHold])
  have hK : (K x W : ℝ) = ∑ r ∈ Finset.range N,
      positiveDirection (excursionState r (start x W) (shift 1 W)) := by
    rw [K, directionCount_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp only [directionIndicator, positiveDirection, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have hp : (N : ℝ) = ∑ r ∈ Finset.range N,
      (positiveDirection (excursionState r (start x W) (shift 1 W)) +
        (oddHold (excursionState r (start x W) (shift 1 W)) : ℝ) +
        (evenHold (excursionState r (start x W) (shift 1 W)) : ℝ)) := by
    calc
      _ = ∑ _r ∈ Finset.range N, (1 : ℝ) := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hrmem
        have hpos : 0 < (excursionState r (start x W) (shift 1 W)).level := by
          rw [excursionState_before_firstReturn x W r (by
            have := Finset.mem_range.mp hrmem; dsimp [N] at this; omega)]
          exact firstReturn_intermediate_positive x W (by omega) (by
            have := Finset.mem_range.mp hrmem; dsimp [N] at this; omega)
        simpa only [hpos, ite_true] using actual_positive_step_partition
          (excursionState r (start x W) (shift 1 W))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hK, ← hodd, ← heven] at hp
  conv_lhs => rw [hR, Nat.cast_add, Nat.cast_one]
  linarith only [hp]

/-- Exact actual physical-clock identity with compensated endpoints. -/
theorem actual_clock_centered_endpoint (m : ℕ) (x : OddOffset) (W : Tape)
    (hret : returns x W) (hm : T x W < m) :
    (firstReturn (x, W) : ℝ) - 2 * ((K x W : ℝ) + 1) =
      oddClock m (x : ℤ) (firstReturn (x, W)) W +
      evenClock m (x : ℤ) (firstReturn (x, W)) W +
      (rawSum evenPredictable x W (firstReturn (x, W)) - (T x W : ℝ)) := by
  rw [oddClock_firstReturn_centered m x W hret hm,
    evenClock_firstReturn_centered m x W hret hm, raw_firstReturn_partition x W hret]
  have hn : (K x W : ℝ) + 1 = 2 * (T x W : ℝ) := by
    exact_mod_cast K_add_one_eq_two_T x W hret
  linarith only [hn]

theorem actual_clock_centered_endpoint_four_T (m : ℕ) (x : OddOffset) (W : Tape)
    (hret : returns x W) (hm : T x W < m) :
    (firstReturn (x, W) : ℝ) - 4 * (T x W : ℝ) =
      oddClock m (x : ℤ) (firstReturn (x, W)) W +
      evenClock m (x : ℤ) (firstReturn (x, W)) W +
      (rawSum evenPredictable x W (firstReturn (x, W)) - (T x W : ℝ)) := by
  have h := actual_clock_centered_endpoint m x W hret hm
  have hn : (K x W : ℝ) + 1 = 2 * (T x W : ℝ) := by
    exact_mod_cast K_add_one_eq_two_T x W hret
  rw [hn] at h
  convert h using 1
  ring

/-- The killing direction lands at zero, hence its actual even slot is zero. -/
theorem killing_even_slot_zero (x : OddOffset) (W : Tape) (hret : returns x W) :
    evenRemaining (rawFutureState x (firstReturn (x, W)) W) = 0 ∧
      ∀ n Z, horizontalCount n (rawFutureState x (firstReturn (x, W)) W) Z = 0 := by
  refine ⟨(firstReturn_remaining_zero x W hret).2.1, ?_⟩
  intro n Z
  exact congrArg Prod.snd (integerHoldingStep_stopped n _ 0
    (Or.inl (firstReturn_spec x W hret).2) Z)

end
end Collatz.N04ActualClockEndpoints
