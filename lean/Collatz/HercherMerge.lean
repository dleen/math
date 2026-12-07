import Collatz.Run
import Collatz.HercherRunBounds

/-!
# Hercher's Lemma 23 (the merger), and what it buys

`Corollary26Premises.long_l` and the `(32/27)·X₀ < n_i` half of `merge_k3` both
route through Hercher's Lemma 23 (`Collatz-merger`,
`vendor/hercher/hercher5.tex` lines 218-247): when the e-run after a local
minimum has `ℓ_i ≥ 2`, the trajectory of `n'_i = (n_i − 1)/2` merges with that
of `n_i`, because `C^(k_i+2)(n_i) = C^(k_i+1)(n'_i)`.

## A shorter proof than the source's

Hercher proves the merger by splitting on the parity of `k_i` and carrying two
explicit closed forms. That case split is avoidable. Put `n_i + 1 = 2^k·t` with
`t` odd, so the o-run is exactly `k` steps, and let `w = 3^(k−1)·t`. The
corridor closed form already in this repository
(`shortcutStep_iterate_two_pow_mul_sub_one`) gives

    C^(k−1)(n'_i) = w − 1,        C^k(n_i) = 3w − 1,

so both sides of the merger are *two more steps* from `w − 1` and `3w − 1`
respectively. The hypothesis `ℓ_i ≥ 2` says `4 ∣ 3w − 1`, which forces
`w ≡ 3 (mod 4)`; writing `w = 4v + 3` makes both two-step computations
division-free, and both land on `3v + 2`.

That is `merge_two_steps` below, and it is the whole of the lemma.

## What this module does not do

The merger is a statement about two trajectories meeting. Turning it into
`long_l` needs one further input that is **not** available here: that `n'_i`
exceeds the verified height `X₀`, which holds because every positive integer
below `X₀` is known to reach the trivial cycle and `n'_i` instead reaches the
hypothetical cycle. That is Bařina's computation plus the cycle hypothesis, and
neither is formalized in this repository. `long_l_of_lower_bound` below takes
`2·X₀ < n_i` as a hypothesis and derives the rest, so the exact missing input is
isolated in one place.

Nothing here bears on the Collatz conjecture, on cycle exclusion, or on branch
3a.
-/

namespace Collatz.HercherMerge

open Collatz Collatz.HercherRunBounds

/-- **The merger, division-free.** Two shortcut steps from `4v + 2` and from
`12v + 8` both land on `3v + 2`.

With `w = 4v + 3`, these are two steps from `w − 1` and from `3w − 1`, which are
exactly the two sides of Hercher's Lemma 23. -/
theorem merge_two_steps (v : ℕ) :
    shortcutStep^[2] (4 * v + 2) = 3 * v + 2 ∧
      shortcutStep^[2] (12 * v + 8) = 3 * v + 2 := by
  constructor
  · have h1 : shortcutStep (4 * v + 2) = 2 * v + 1 := by
      rw [shortcutStep_of_even ⟨2 * v + 1, by omega⟩]
      omega
    have h2 : shortcutStep (2 * v + 1) = 3 * v + 2 := by
      rw [shortcutStep_of_odd ⟨v, by omega⟩]
      omega
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply]
    simp [h1, h2]
  · have h1 : shortcutStep (12 * v + 8) = 6 * v + 4 := by
      rw [shortcutStep_of_even ⟨6 * v + 4, by omega⟩]
      omega
    have h2 : shortcutStep (6 * v + 4) = 3 * v + 2 := by
      rw [shortcutStep_of_even ⟨3 * v + 2, by omega⟩]
      omega
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply]
    simp [h1, h2]

/-- **Hercher's Lemma 23.** If the o-run out of `n = 2^k·t − 1` is exactly `k`
steps and the e-run that follows has at least two steps -- expressed here as
`3^(k−1)·t = 4v + 3` -- then the trajectories of `n` and `n' = 2^(k−1)·t − 1`
merge: `C^(k+2)(n) = C^(k+1)(n')`. -/
theorem merge_identity {k t v : ℕ} (hk : 1 ≤ k) (ht : 0 < t)
    (hw : 3 ^ (k - 1) * t = 4 * v + 3) :
    shortcutStep^[k + 2] (2 ^ k * t - 1)
      = shortcutStep^[k + 1] (2 ^ (k - 1) * t - 1) := by
  obtain ⟨hleft, hright⟩ := merge_two_steps v
  -- `C^(k-1)(n') = 3^(k-1)·t − 1 = 4v + 2`
  have hn' : shortcutStep^[k - 1] (2 ^ (k - 1) * t - 1) = 4 * v + 2 := by
    rw [shortcutStep_iterate_two_pow_mul_sub_one (k - 1) (k - 1) t ht le_rfl]
    simp only [Nat.sub_self, pow_zero, mul_one]
    omega
  -- `C^k(n) = 3^k·t − 1 = 3·(4v+3) − 1 = 12v + 8`
  have hn : shortcutStep^[k] (2 ^ k * t - 1) = 12 * v + 8 := by
    rw [shortcutStep_iterate_two_pow_mul_sub_one k k t ht le_rfl]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have h3 : 3 ^ k * t = 3 * (3 ^ (k - 1) * t) := by
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    omega
  calc shortcutStep^[k + 2] (2 ^ k * t - 1)
      = shortcutStep^[2] (shortcutStep^[k] (2 ^ k * t - 1)) := by
        rw [← Function.iterate_add_apply]
        congr 1
        omega
    _ = shortcutStep^[2] (12 * v + 8) := by rw [hn]
    _ = 3 * v + 2 := hright
    _ = shortcutStep^[2] (4 * v + 2) := hleft.symm
    _ = shortcutStep^[2] (shortcutStep^[k - 1] (2 ^ (k - 1) * t - 1)) := by rw [hn']
    _ = shortcutStep^[k + 1] (2 ^ (k - 1) * t - 1) := by
        rw [← Function.iterate_add_apply]
        congr 1
        omega

/-! ## What the merger buys, and the one input it needs

Hercher's conclusion is `n_i > 2·X₀`: the merged trajectory of `n'_i` reaches
the hypothetical cycle, so `n'_i` cannot be at or below the verified height, and
`n_i = 2·n'_i + 1`.

That step needs Bařina's verification and the cycle hypothesis, neither of which
is formalized here. The theorem below therefore takes `2·X₀ < n_i` as a
hypothesis, which isolates the missing input in exactly one place. -/

/-- `Corollary26Premises.long_l`, given the lower bound the merger produces.

Combined with Remark 24 (`sum_inv_lt_three`), `n_i > 2·X₀` gives
`T(n_i) < 3/n_i < (3/2)·(1/X₀)`. -/
theorem long_l_of_lower_bound {X₀ nT n : ℝ}
    (hX : 0 < X₀) (hn : 2 * X₀ < n) (hT : nT < 3 * (1 / n)) :
    nT < 3 / 2 * (1 / X₀) := by
  have hnpos : 0 < n := by linarith
  have h2X : 0 < 2 * X₀ := by linarith
  have hinv : 1 / n < 1 / (2 * X₀) := one_div_lt_one_div_of_lt h2X hn
  have heq : 1 / (2 * X₀) = 1 / 2 * (1 / X₀) := by
    field_simp
  have : (3 : ℝ) * (1 / n) < 3 * (1 / 2 * (1 / X₀)) := by
    rw [← heq]; linarith
  linarith

end Collatz.HercherMerge
