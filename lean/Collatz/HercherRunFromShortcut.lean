import Collatz.Run
import Collatz.HercherRunBounds

/-!
# `RunGrowth` from this repository's corridor closed form

`Collatz.HercherRunBounds` derives Hercher's `T`-bounds from a `RunGrowth`
hypothesis and leaves `RunGrowth` assumed. This module discharges it, and it
needs no new machinery: `Collatz.Run` already carries the closed form of an
o-step run, and this repository's `shortcutStep` **is** Hercher's `C`
(`n/2` on evens, `(3n+1)/2` on odds).

`shortcutStep_iterate_two_pow_mul_sub_one` states

    C^j (2^m * t - 1) = 3^j * 2^(m-j) * t - 1     for j ≤ m, 0 < t,

which is the induction in Hercher's Lemma 12 in corridor form. Casting to `ℝ`
and writing it additively turns it into

    C^j(n) + 1 = (3/2)^j * (n + 1),        n = 2^m * t - 1,

so the deviation from pure geometric growth is exactly

    C^j(n) - (3/2)^j * n = (3/2)^j - 1,

which is `0` at `j = 0` and positive for `j ≥ 1`. Those are precisely
`RunGrowth.base` and `RunGrowth.grow`, and the strictness Hercher needs is the
`(3/2)^j - 1` term rather than an estimate.

Nothing here bears on the Collatz conjecture, on cycle exclusion, or on branch
3a. A corridor is one o-step run, not a cycle.
-/

namespace Collatz.HercherRunFromShortcut

open Collatz Collatz.HercherRunBounds

variable {m t : ℕ}

/-- `1 ≤ 2^m * t`, so the corridor base point `2^m * t - 1` casts without
truncation. -/
private lemma one_le_corridor (ht : 0 < t) : 1 ≤ 2 ^ m * t := by
  have : 0 < 2 ^ m * t := by positivity
  omega

/-- `1 < (3/2)^j` for `j ≥ 1`. Proved by induction rather than by name, because
the Mathlib lemma for this has been renamed across the versions this repository
has tracked. -/
theorem one_lt_three_halves_pow {j : ℕ} (hj : 0 < j) :
    (1 : ℝ) < (3 / 2 : ℝ) ^ j := by
  induction j with
  | zero => exact absurd hj (by omega)
  | succ p ih =>
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · norm_num
      · have hprev := ih hp
        have hexp : (3 / 2 : ℝ) ^ (p + 1) = (3 / 2 : ℝ) ^ p * (3 / 2) := by ring
        rw [hexp]
        nlinarith [hprev]

/-- The corridor closed form, cast to `ℝ` and written additively:
`C^j(2^m t - 1) + 1 = (3/2)^j * (2^m t)`. -/
theorem cast_iterate_succ {j : ℕ} (ht : 0 < t) (hj : j ≤ m) :
    ((shortcutStep^[j] (2 ^ m * t - 1) : ℕ) : ℝ) + 1
      = (3 / 2 : ℝ) ^ j * ((2 ^ m * t : ℕ) : ℝ) := by
  rw [shortcutStep_iterate_two_pow_mul_sub_one m j t ht hj]
  have hone : 1 ≤ 3 ^ j * 2 ^ (m - j) * t := by
    have : 0 < 3 ^ j * 2 ^ (m - j) * t := by positivity
    omega
  rw [Nat.cast_sub hone]
  have hpow : (2 : ℝ) ^ (m - j) = (2 : ℝ) ^ m / (2 : ℝ) ^ j := by
    rw [eq_div_iff (by positivity), ← pow_add]
    congr 1
    omega
  push_cast
  rw [hpow, div_pow]
  field_simp
  ring

/-- **`RunGrowth` for a corridor.** Along the `m` o-steps out of
`n = 2^m * t - 1`, the iterates satisfy `RunGrowth` exactly: equality at
`j = 0`, strict geometric growth after.

This discharges the hypothesis that `Collatz.HercherRunBounds` assumed. -/
theorem runGrowth_corridor (ht : 0 < t) (hm : 0 < m) :
    RunGrowth ((2 ^ m * t - 1 : ℕ) : ℝ)
      (fun j => ((shortcutStep^[j] (2 ^ m * t - 1) : ℕ) : ℝ)) m := by
  have hcast : ((2 ^ m * t - 1 : ℕ) : ℝ) = ((2 ^ m * t : ℕ) : ℝ) - 1 := by
    have h := Nat.cast_sub (R := ℝ) (one_le_corridor (m := m) ht)
    simpa using h
  have hA : (2 : ℝ) ≤ ((2 ^ m * t : ℕ) : ℝ) := by
    have h2 : 2 ≤ 2 ^ m * t := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      calc 2 = 2 ^ 1 * 1 := by norm_num
        _ ≤ 2 ^ m * t := Nat.mul_le_mul (by simpa using this) ht
    exact_mod_cast h2
  refine ⟨?_, ?_, ?_⟩
  · -- `0 < n`
    rw [hcast]; linarith
  · -- `f 0 = n`
    simp
  · -- strict growth for `1 ≤ j < m`
    intro j hjpos hjm
    have hcs := cast_iterate_succ (m := m) (t := t) ht hjm.le
    have hgt : (1 : ℝ) < (3 / 2 : ℝ) ^ j := one_lt_three_halves_pow hjpos
    rw [hcast]
    nlinarith [hcs, hgt, hA]

end Collatz.HercherRunFromShortcut
