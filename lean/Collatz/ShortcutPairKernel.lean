import Collatz.Corridor

/-!
# The canonical shortcut-pair kernel

The six transitions of the accepted pair theorem (`70034a16`, full proof
`d53b8925`). A label is the parity of the *currently oriented base*. The
odd-offset, zero-level, odd-base transition swaps the two entries. Offsets
are integers, including negative integers; division is always exact on a
legal branch. The distinguished state `(0, 0)` is symbolic absorption.

This file proves deterministic arithmetic only. It assumes no randomness,
recurrence, tail estimate, or all-integer coalescence statement.
-/

namespace Collatz.ShortcutPair

/-- The nonnegative exponent and signed integral offset in `y = 3^level*x + offset`. -/
structure State where
  level : ℕ
  offset : ℤ
  deriving DecidableEq, Repr

/-- Symbolic absorption; orientation is immaterial here. -/
def absorbed : State := ⟨0, 0⟩

/-- The six-row canonical kernel; `true` is an odd current base. -/
def advance (p : State) (b : Bool) : State :=
  if p.offset % 2 = 0 then
    ⟨p.level, if b then (3 * p.offset + 1 - (3 : ℤ) ^ p.level) / 2
      else p.offset / 2⟩
  else if b then
    match p.level with
    | 0 => ⟨1, (1 - 3 * p.offset) / 2⟩
    | s + 1 => ⟨s, (p.offset - (3 : ℤ) ^ s) / 2⟩
  else
    ⟨p.level + 1, (3 * p.offset + 1) / 2⟩

/-- Exactly the branch on which the orientation changes. -/
def swaps (p : State) (b : Bool) : Bool :=
  decide (p.level = 0) && decide (p.offset % 2 ≠ 0) && b

/-- The actual shortcut map on all integers, with exact halving on each branch. -/
def shortcutZ (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Parity of an integer, also for negative integers. -/
def parityZ (x : ℤ) : Bool := decide (x % 2 = 1)

@[simp] theorem advance_absorbed (b : Bool) : advance absorbed b = absorbed := by
  cases b <;> norm_num [advance, absorbed]

@[simp] theorem swaps_absorbed (b : Bool) : swaps absorbed b = false := by
  simp [swaps, absorbed]

theorem three_pow_mod_two (s : ℕ) : (3 : ℤ) ^ s % 2 = 1 := by
  induction s with
  | zero => norm_num
  | succ s ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

theorem parityZ_eq_false {x : ℤ} (hx : x % 2 = 0) : parityZ x = false := by
  simp [parityZ, hx]

theorem parityZ_eq_true {x : ℤ} (hx : x % 2 ≠ 0) : parityZ x = true := by
  have hx' : x % 2 = 1 := by omega
  simp [parityZ, hx']

theorem two_mul_shortcutZ_even {x : ℤ} (hx : x % 2 = 0) :
    2 * shortcutZ x = x := by
  simp only [shortcutZ, hx, ite_true]
  omega

theorem two_mul_shortcutZ_odd {x : ℤ} (hx : x % 2 ≠ 0) :
    2 * shortcutZ x = 3 * x + 1 := by
  simp only [shortcutZ, hx, ite_false]
  omega

theorem affine_parity (s : ℕ) (D x : ℤ) :
    ((3 : ℤ) ^ s * x + D) % 2 = (x + D) % 2 := by
  simp [Int.add_emod, Int.mul_emod, three_pow_mod_two]

@[simp] theorem advance_even_false (s : ℕ) (D : ℤ) (hD : D % 2 = 0) :
    advance ⟨s, D⟩ false = ⟨s, D / 2⟩ := by simp [advance, hD]

@[simp] theorem advance_even_true (s : ℕ) (D : ℤ) (hD : D % 2 = 0) :
    advance ⟨s, D⟩ true = ⟨s, (3 * D + 1 - (3 : ℤ) ^ s) / 2⟩ := by
  simp [advance, hD]

@[simp] theorem advance_odd_false (s : ℕ) (D : ℤ) (hD : D % 2 ≠ 0) :
    advance ⟨s, D⟩ false = ⟨s + 1, (3 * D + 1) / 2⟩ := by
  simp [advance, hD]

@[simp] theorem advance_odd_true_succ (s : ℕ) (D : ℤ) (hD : D % 2 ≠ 0) :
    advance ⟨s + 1, D⟩ true = ⟨s, (D - (3 : ℤ) ^ s) / 2⟩ := by
  simp [advance, hD]

@[simp] theorem advance_odd_true_zero (D : ℤ) (hD : D % 2 ≠ 0) :
    advance ⟨0, D⟩ true = ⟨1, (1 - 3 * D) / 2⟩ := by
  simp [advance, hD]

/-- Every numerator halved in the even-offset odd-base row is even. -/
theorem even_true_offset_exact (s : ℕ) (D : ℤ) (hD : D % 2 = 0) :
    2 * ((3 * D + 1 - (3 : ℤ) ^ s) / 2) = 3 * D + 1 - (3 : ℤ) ^ s := by
  have hp := three_pow_mod_two s
  omega

theorem odd_false_offset_exact (D : ℤ) (hD : D % 2 ≠ 0) :
    2 * ((3 * D + 1) / 2) = 3 * D + 1 := by omega

theorem odd_true_succ_offset_exact (s : ℕ) (D : ℤ) (hD : D % 2 ≠ 0) :
    2 * ((D - (3 : ℤ) ^ s) / 2) = D - (3 : ℤ) ^ s := by
  have hp := three_pow_mod_two s
  omega

theorem odd_true_zero_offset_exact (D : ℤ) (hD : D % 2 ≠ 0) :
    2 * ((1 - 3 * D) / 2) = 1 - 3 * D := by omega

/-- The new currently oriented base, including the boundary orientation swap. -/
def nextBaseZ (p : State) (x : ℤ) : ℤ :=
  if swaps p (parityZ x) then shortcutZ ((3 : ℤ) ^ p.level * x + p.offset)
  else shortcutZ x

/-- The other next entry, in the same new orientation as `nextBaseZ`. -/
def nextOtherZ (p : State) (x : ℤ) : ℤ :=
  if swaps p (parityZ x) then shortcutZ x
  else shortcutZ ((3 : ℤ) ^ p.level * x + p.offset)

/-- All six canonical state transitions realize simultaneous actual shortcut steps. -/
theorem advance_realizes (p : State) (x : ℤ) :
    nextOtherZ p x = (3 : ℤ) ^ (advance p (parityZ x)).level * nextBaseZ p x +
      (advance p (parityZ x)).offset := by
  rcases p with ⟨s, D⟩
  by_cases hD : D % 2 = 0
  · by_cases hx : x % 2 = 0
    · have hy : ((3 : ℤ) ^ s * x + D) % 2 = 0 := by
        rw [affine_parity, Int.add_emod, hx, hD]; norm_num
      have hX := two_mul_shortcutZ_even hx
      have hY := two_mul_shortcutZ_even hy
      have hd : 2 * (D / 2) = D := by omega
      simp only [nextOtherZ, nextBaseZ, parityZ_eq_false hx]
      simp only [swaps, hD, ne_eq, not_true_eq_false, decide_false, Bool.and_false,
        Bool.false_eq_true, ite_false]
      simp only [advance_even_false s D hD]
      nlinarith [congrArg (fun z : ℤ => (3 : ℤ) ^ s * z) hX]
    · have hy : ((3 : ℤ) ^ s * x + D) % 2 ≠ 0 := by
        rw [affine_parity, Int.add_emod, hD]; omega
      have hX := two_mul_shortcutZ_odd hx
      have hY := two_mul_shortcutZ_odd hy
      have hd := even_true_offset_exact s D hD
      simp only [nextOtherZ, nextBaseZ, parityZ_eq_true hx]
      simp only [swaps, hD, ne_eq, not_true_eq_false, decide_false, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ite_false]
      simp only [advance_even_true s D hD]
      nlinarith [congrArg (fun z : ℤ => (3 : ℤ) ^ s * z) hX]
  · by_cases hx : x % 2 = 0
    · have hy : ((3 : ℤ) ^ s * x + D) % 2 ≠ 0 := by
        rw [affine_parity, Int.add_emod, hx]; omega
      have hX := two_mul_shortcutZ_even hx
      have hY := two_mul_shortcutZ_odd hy
      have hd := odd_false_offset_exact D hD
      simp only [nextOtherZ, nextBaseZ, parityZ_eq_false hx]
      simp only [swaps, Bool.and_false, Bool.false_eq_true, ite_false]
      simp only [advance_odd_false s D hD, pow_succ]
      nlinarith [congrArg (fun z : ℤ => (3 : ℤ) ^ s * z) hX]
    · have hy : ((3 : ℤ) ^ s * x + D) % 2 = 0 := by
        rw [affine_parity, Int.add_emod]; omega
      have hX := two_mul_shortcutZ_odd hx
      have hY := two_mul_shortcutZ_even hy
      cases s with
      | zero =>
        have hd := odd_true_zero_offset_exact D hD
        simp only [pow_zero, one_mul] at hY
        simp [nextOtherZ, nextBaseZ, parityZ_eq_true hx, swaps, hD,
          advance_odd_true_zero D hD]
        nlinarith
      | succ s =>
        have hd := odd_true_succ_offset_exact s D hD
        simp only [pow_succ] at hY
        simp [nextOtherZ, nextBaseZ, parityZ_eq_true hx, swaps,
          advance_odd_true_succ s D hD, pow_succ]
        nlinarith [congrArg (fun z : ℤ => (3 : ℤ) ^ s * z) hX]

/-- Read a finite labelled history in chronological order. -/
def run : State → List Bool → State
  | p, [] => p
  | p, b :: w => run (advance p b) w

@[simp] theorem run_nil (p : State) : run p [] = p := rfl
@[simp] theorem run_cons (p : State) (b : Bool) (w : List Bool) :
    run p (b :: w) = run (advance p b) w := rfl

theorem run_append (p : State) (u v : List Bool) :
    run p (u ++ v) = run (run p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih => exact ih (advance p b)

@[simp] theorem run_absorbed (w : List Bool) : run absorbed w = absorbed := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa using ih

end Collatz.ShortcutPair
