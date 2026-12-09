import Collatz.FiniteSyracuseEntrance
import Langlands.HistoryFirstCollision
import Mathlib.Data.Nat.Log

/-!
# The actual positive odd Syracuse path and its clock budget

The states use `TargetPredecessorSeed.syracuse`, and each clock is the exact
2-adic valuation of `3*x+1`. The charge at index `i` uses the *next* state
`oddState n (i+1)` together with the incoming clock `oddClock n i`.

The fifth-power estimates express the cycle height and clock bounds entirely
over the naturals. The hypotheses on a cycle minimum are supplied separately
by the certified shortcut-cycle results.
-/

open scoped BigOperators

namespace Langlands.Collision

open Collatz.TargetPredecessorSeed

def oddState (n i : ℕ) : ℕ := (syracuse^[i]) n

def oddClock (n i : ℕ) : ℕ := padicValNat 2 (3 * oddState n i + 1)

def clockSum (n N : ℕ) : ℕ := ∑ i ∈ Finset.range N, oddClock n i

@[simp] theorem oddState_zero (n : ℕ) : oddState n 0 = n := rfl

@[simp] theorem oddState_succ (n i : ℕ) :
    oddState n (i + 1) = syracuse (oddState n i) := by
  exact Function.iterate_succ_apply' _ _ _

theorem oddState_add (n i j : ℕ) :
    oddState n (i + j) = oddState (oddState n j) i :=
  Function.iterate_add_apply _ _ _ _

@[simp] theorem syracuse_unit : syracuse 1 = 1 := by
  change oddPart (2 ^ 2 * 1) = 1
  rw [oddPart_two_pow_mul]
  exact Nat.divMaxPow_one_left 2

@[simp] theorem oddState_unit (i : ℕ) : oddState 1 i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [oddState_succ, ih, syracuse_unit]

@[simp] theorem oddClock_unit (i : ℕ) : oddClock 1 i = 2 := by
  rw [oddClock, oddState_unit, Nat.padicValNat_def]
  exact Nat.multiplicity_prime_pow (p := 2) 2

theorem oddState_after_hit_one {n t : ℕ} (ht : oddState n t = 1) (i : ℕ) :
    oddState n (i + t) = 1 := by
  rw [oddState_add, ht, oddState_unit]

theorem oddState_pos {n : ℕ} (hn : Odd n) (i : ℕ) : 0 < oddState n i :=
  (Collatz.FiniteSyracuseEntrance.syracuse_iterate_pos_odd n i hn.pos hn).1

theorem oddState_odd {n : ℕ} (hn : Odd n) (i : ℕ) : Odd (oddState n i) :=
  (Collatz.FiniteSyracuseEntrance.syracuse_iterate_pos_odd n i hn.pos hn).2

theorem oddClock_pos {n : ℕ} (hn : Odd n) (i : ℕ) : 0 < oddClock n i := by
  have hx := oddState_odd hn i
  have heven : Even (3 * oddState n i + 1) := by
    obtain ⟨a, ha⟩ := hx
    exact ⟨3 * a + 2, by omega⟩
  apply Nat.pos_of_ne_zero
  rw [oddClock, Nat.padicValNat_def]
  exact (dvd_iff_multiplicity_ne_zero (by omega : 3 * oddState n i + 1 ≠ 0)).mp
    (even_iff_two_dvd.mp heven)

theorem odd_edge (n i : ℕ) :
    2 ^ oddClock n i * oddState n (i + 1) = 3 * oddState n i + 1 := by
  rw [oddState_succ]
  exact oddPart_factorization _

/-- Every interior shortcut state of one odd edge is a positive dyadic
multiple of the next odd state. -/
theorem shortcut_inside_odd_edge {n i r : ℕ} (hn : Odd n)
    (hr : r < oddClock n i) :
    (Collatz.shortcutStep^[r + 1]) (oddState n i) =
      2 ^ (oddClock n i - (r + 1)) * oddState n (i + 1) := by
  apply Collatz.FiniteSyracuseEntrance.shortcut_iterate_of_edge
    (oddState_odd hn i) (by omega : 0 < r + 1)
  rw [← odd_edge n i, ← Nat.mul_assoc, ← pow_add,
    show r + 1 + (oddClock n i - (r + 1)) = oddClock n i by omega]

theorem oddState_next_le_shortcut_inside {n i r : ℕ} (hn : Odd n)
    (hr : r < oddClock n i) :
    oddState n (i + 1) ≤ (Collatz.shortcutStep^[r + 1]) (oddState n i) := by
  rw [shortcut_inside_odd_edge hn hr]
  exact Nat.le_mul_of_pos_left _ (by positivity)

@[simp] theorem clockSum_zero (n : ℕ) : clockSum n 0 = 0 := by
  simp [clockSum]

@[simp] theorem clockSum_succ (n N : ℕ) :
    clockSum n (N + 1) = clockSum n N + oddClock n N := by
  simp [clockSum, Finset.sum_range_succ]

theorem clockSum_le_succ {n : ℕ} (hn : Odd n) (N : ℕ) :
    clockSum n N < clockSum n (N + 1) := by
  rw [clockSum_succ]
  exact Nat.lt_add_of_pos_right (oddClock_pos hn N)

theorem clockSum_strictMono {n : ℕ} (hn : Odd n) : StrictMono (clockSum n) :=
  strictMono_nat_of_lt_succ (clockSum_le_succ hn)

theorem le_clockSum {n : ℕ} (hn : Odd n) (N : ℕ) : N ≤ clockSum n N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have := oddClock_pos hn N
      rw [clockSum_succ]
      omega

theorem oddState_periodic {n s : ℕ} (hret : oddState n s = n) (i : ℕ) :
    oddState n (i + s) = oddState n i := by
  rw [oddState_add, hret]

theorem oddClock_periodic {n s : ℕ} (hret : oddState n s = n) (i : ℕ) :
    oddClock n (i + s) = oddClock n i := by
  simp only [oddClock, oddState_periodic hret]

/-- The cumulative odd clock is a literal shortcut time. -/
theorem shortcut_at_clockSum {n : ℕ} (hn : Odd n) (N : ℕ) :
    (Collatz.shortcutStep^[clockSum n N]) n = oddState n N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [clockSum_succ, Nat.add_comm, Function.iterate_add_apply, ih]
      exact Collatz.FiniteSyracuseEntrance.shortcut_iterate_of_edge
        (oddState_odd hn N) (oddClock_pos hn N) (odd_edge n N).symm

/-- The finite telescoping budget keeps the actual terminal state. -/
theorem clockSum_power_mul_state {n : ℕ} (hn : Odd n) (N : ℕ) :
    2 ^ clockSum n N * oddState n N ≤ 2 ^ (2 * N) * n := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hx := oddState_pos hn N
      calc
        2 ^ clockSum n (N + 1) * oddState n (N + 1) =
            2 ^ clockSum n N * (3 * oddState n N + 1) := by
          rw [clockSum_succ, pow_add, Nat.mul_assoc, odd_edge]
        _ ≤ 2 ^ clockSum n N * (4 * oddState n N) := by
          exact Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (2 ^ clockSum n N * oddState n N) := by ring
        _ ≤ 4 * (2 ^ (2 * N) * n) := Nat.mul_le_mul_left 4 ih
        _ = 2 ^ (2 * (N + 1)) * n := by
          rw [show 2 * (N + 1) = 2 * N + 2 by omega, pow_add]
          ring

/-- The integer logarithm gives the advertised prefix clock bound. -/
theorem clockSum_le {n : ℕ} (hn : Odd n) (N : ℕ) :
    clockSum n N ≤ 2 * N + Nat.log2 n := by
  have hp : 2 ^ clockSum n N ≤ 2 ^ (2 * N) * n := by
    calc
      _ ≤ 2 ^ clockSum n N * oddState n N := by
        exact Nat.le_mul_of_pos_right _ (oddState_pos hn N)
      _ ≤ _ := clockSum_power_mul_state hn N
  have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlt : 2 ^ clockSum n N < 2 ^ (2 * N + Nat.log 2 n + 1) := by
    calc
      _ ≤ 2 ^ (2 * N) * n := hp
      _ < 2 ^ (2 * N) * 2 ^ (Nat.log 2 n + 1) :=
        Nat.mul_lt_mul_of_pos_left hlog (by positivity)
      _ = _ := by simp only [← pow_add, Nat.add_assoc]
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  rw [Nat.log2_eq_log_two]
  omega

theorem clockSum_counting_budget {n : ℕ} (hn : Odd n) (N : ℕ) :
    2 * clockSum n N - N ≤ 3 * N + 2 * Nat.log2 n := by
  have h := clockSum_le hn N
  omega

/-- An actual Syracuse path either has no repeated states or has a first
collision, with a finite head and a primitive periodic tail. -/
theorem oddState_dichotomy (n : ℕ) :
    Function.Injective (oddState n) ∨
      ∃ t s, History.FirstCollision syracuse n t s := by
  by_cases h : History.EventuallyPeriodic syracuse n
  · exact Or.inr (History.exists_firstCollision h)
  · exact Or.inl (History.orbit_injective_of_not_eventuallyPeriodic syracuse n h)

/-- The unit event is exposed separately from the two nonunit alternatives. -/
theorem oddState_trichotomy (n : ℕ) :
    (∃ i, oddState n i = 1) ∨
      ((∀ i, oddState n i ≠ 1) ∧ Function.Injective (oddState n)) ∨
      ((∀ i, oddState n i ≠ 1) ∧
        ∃ t s, History.FirstCollision syracuse n t s) := by
  by_cases hu : ∃ i, oddState n i = 1
  · exact Or.inl hu
  · have hne : ∀ i, oddState n i ≠ 1 := by simpa only [not_exists] using hu
    rcases oddState_dichotomy n with h | h
    · exact Or.inr (Or.inl ⟨hne, h⟩)
    · exact Or.inr (Or.inr ⟨hne, h⟩)

theorem reachesOne_of_oddState_eq_one {n i : ℕ} (hn : Odd n)
    (hi : oddState n i = 1) : History.ReachesOne n := by
  exact ⟨clockSum n i, (shortcut_at_clockSum hn i).trans hi⟩

/-- A convenient exact rational bound: `(3+1/256)^5 < 2^8`. -/
theorem fifth_ratio_bound : (769 : ℕ) ^ 5 < 256 * 256 ^ 5 := by decide

/-- Every actual step above 256 pays at most eight fifth-clock units. -/
theorem odd_edge_fifth_le {n i : ℕ} (hx : 256 ≤ oddState n i) :
    2 ^ (5 * oddClock n i) * oddState n (i + 1) ^ 5 ≤
      2 ^ 8 * oddState n i ^ 5 := by
  have hl : 256 * (3 * oddState n i + 1) ≤ 769 * oddState n i := by omega
  have hp := Nat.pow_le_pow_left hl 5
  have he := congrArg (fun a : ℕ => a ^ 5) (odd_edge n i)
  have hc := Nat.mul_le_mul_right (oddState n i ^ 5) fifth_ratio_bound.le
  simp only [mul_pow, ← pow_mul] at hp he
  rw [Nat.mul_comm (oddClock n i) 5] at he
  have hcancel :
      256 ^ 5 * (2 ^ (5 * oddClock n i) * oddState n (i + 1) ^ 5) ≤
        256 ^ 5 * (2 ^ 8 * oddState n i ^ 5) := by
    rw [he]
    norm_num only [show (2 : ℕ) ^ 8 = 256 by decide]
    nlinarith only [hp, hc]
  exact Nat.le_of_mul_le_mul_left hcancel (by positivity)

/-- The same estimate bounds the fifth power of the next height by eight. -/
theorem oddState_succ_fifth_le {n i : ℕ} (hn : Odd n)
    (hx : 256 ≤ oddState n i) :
    oddState n (i + 1) ^ 5 ≤ 8 * oddState n i ^ 5 := by
  have hk : 5 ≤ 5 * oddClock n i := by have := oddClock_pos hn i; omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hm := Nat.mul_le_mul_right (oddState n (i + 1) ^ 5) hp
  have he := odd_edge_fifth_le hx
  have hscaled : 32 * oddState n (i + 1) ^ 5 ≤
      32 * (8 * oddState n i ^ 5) := by
    calc
      _ = 2 ^ 5 * oddState n (i + 1) ^ 5 := by norm_num
      _ ≤ 2 ^ (5 * oddClock n i) * oddState n (i + 1) ^ 5 := hm
      _ ≤ 2 ^ 8 * oddState n i ^ 5 := he
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hscaled (by decide)

/-- Starting at a minimum, every finite odd position has the required height
bound, written without fractional real powers. -/
theorem oddState_fifth_le {n : ℕ} (hn : Odd n) (N : ℕ)
    (hfloor : ∀ i < N, 256 ≤ oddState n i) :
    oddState n N ^ 5 ≤ n ^ 5 * 2 ^ (3 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hi := ih (fun i hi => hfloor i (by omega))
      calc
        oddState n (N + 1) ^ 5 ≤ 8 * oddState n N ^ 5 :=
          oddState_succ_fifth_le hn (hfloor N (by omega))
        _ ≤ 8 * (n ^ 5 * 2 ^ (3 * N)) := Nat.mul_le_mul_left 8 hi
        _ = n ^ 5 * 2 ^ (3 * (N + 1)) := by
          rw [show 3 * (N + 1) = 3 * N + 3 by omega, pow_add]
          ring

/-- The finite fifth-clock budget before imposing a return. -/
theorem fifth_clockSum_mul_state_le (n N : ℕ)
    (hfloor : ∀ i < N, 256 ≤ oddState n i) :
    2 ^ (5 * clockSum n N) * oddState n N ^ 5 ≤ 2 ^ (8 * N) * n ^ 5 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hi := ih (fun i hi => hfloor i (by omega))
      calc
        2 ^ (5 * clockSum n (N + 1)) * oddState n (N + 1) ^ 5 =
            2 ^ (5 * clockSum n N) *
              (2 ^ (5 * oddClock n N) * oddState n (N + 1) ^ 5) := by
          rw [clockSum_succ, Nat.mul_add, pow_add, Nat.mul_assoc]
        _ ≤ 2 ^ (5 * clockSum n N) * (2 ^ 8 * oddState n N ^ 5) :=
          Nat.mul_le_mul_left _ (odd_edge_fifth_le (hfloor N (by omega)))
        _ = 2 ^ 8 * (2 ^ (5 * clockSum n N) * oddState n N ^ 5) := by ring
        _ ≤ 2 ^ 8 * (2 ^ (8 * N) * n ^ 5) := Nat.mul_le_mul_left _ hi
        _ = 2 ^ (8 * (N + 1)) * n ^ 5 := by
          rw [show 8 * (N + 1) = 8 * N + 8 by omega, pow_add]
          ring

/-- A literal odd return above the certified head has `5*d ≤ 8*s`, where
`d` is the sum of its exact shortcut clocks. -/
theorem cycle_clockSum_le {n s : ℕ} (hn : Odd n)
    (hret : oddState n s = n) (hfloor : ∀ i < s, 256 ≤ oddState n i) :
    5 * clockSum n s ≤ 8 * s := by
  have h := fifth_clockSum_mul_state_le n s hfloor
  rw [hret] at h
  have hc : 2 ^ (5 * clockSum n s) ≤ 2 ^ (8 * s) :=
    Nat.le_of_mul_le_mul_right h (pow_pos hn.pos 5)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

/-- The maximum over a period is bounded by the `(s-1)` growth exponent. -/
theorem cycle_height_fifth_le {n s : ℕ} (hn : Odd n)
    (hfloor : ∀ i < s, 256 ≤ oddState n i) {j : ℕ} (hj : j < s) :
    oddState n j ^ 5 ≤ n ^ 5 * 2 ^ (3 * (s - 1)) := by
  apply (oddState_fifth_le hn j (fun i hi => hfloor i (by omega))).trans
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

end Langlands.Collision
