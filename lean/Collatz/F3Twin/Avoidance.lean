import Mathlib

/-!
# Lemma A: a partial-sum sequence of a periodic `F₃`-sequence attains `2`

Source: `artifacts/race-ck-1021/invent-r3/twin-proof/ARGUMENT-2.md`, §1, Lemma A
("a climb never lands in `Z`"), in its abstract form.

Let `h : ℕ → F₃` be `N`-periodic for some `N ≥ 1`, with `h 0 = 1`, and let
`W m = ∑_{i=1}^{m} h i`.  Then `W m = 2` for some `m ≥ 1` (`exists_partialSum_eq_two`).

Proof (as in the source): `W (j·N) = j·W N` (`partialSum_mul_period`).  If `W N ≠ 0`, then
`W N = 2` or `W (2N) = 2·W N = 2`.  If `W N = 0`, then `N ≠ 1` because `W 1 = h 1 = h 0 = 1`,
and `W (N − 1) = W N − h N = −h 0 = 2`.

`exists_climb_eq_two` is the form ARGUMENT-2 uses: for `g` periodic with `g 0 = 2`, the
integrated sequence `g′ n = ∑_{i=1}^{n+1} (g i − 1)` takes the value `2`.

The identification of the climb of `R` with this integration (the g-picture of ARGUMENT.md
§3) is not formalized here; this module checks only the abstract avoidance step.

Kernel-checked proofs using the standard logical foundations.
-/

namespace Collatz.F3Twin

open Finset

theorem sum_Icc_one_eq_sum_range (h : ℕ → ZMod 3) (m : ℕ) :
    ∑ i ∈ Icc 1 m, h i = ∑ i ∈ range m, h (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (show 1 ≤ m + 1 by omega), ih, sum_range_succ]

/-- Step 3 of the proof of Lemma A: `W (j·N) = j·W N` for an `N`-periodic sequence. -/
theorem partialSum_mul_period (h : ℕ → ZMod 3) (N : ℕ) (hper : ∀ n, h (n + N) = h n)
    (j : ℕ) : ∑ i ∈ Icc 1 (j * N), h i = (j : ZMod 3) * ∑ i ∈ Icc 1 N, h i := by
  have hperj : ∀ k n, h (n + k * N) = h n := by
    intro k
    induction k with
    | zero => intro n; rw [zero_mul, add_zero]
    | succ k ih => intro n; rw [show n + (k + 1) * N = n + k * N + N by ring, hper, ih]
  rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show (j + 1) * N = j * N + N by ring, sum_range_add, ih]
      have hshift : ∑ x ∈ range N, h (j * N + x + 1) = ∑ i ∈ range N, h (i + 1) := by
        refine sum_congr rfl fun x _ => ?_
        rw [show j * N + x + 1 = x + 1 + j * N by ring, hperj]
      rw [hshift]
      push_cast
      ring

/-- **Lemma A** (ARGUMENT-2.md §1), abstract form: if `h : ℕ → F₃` is `N`-periodic with
`N ≥ 1` and `h 0 = 1`, then some partial sum `W m = ∑_{i=1}^{m} h i` with `m ≥ 1` equals `2`. -/
theorem exists_partialSum_eq_two (h : ℕ → ZMod 3) (N : ℕ) (hN : 1 ≤ N)
    (hper : ∀ n, h (n + N) = h n) (h0 : h 0 = 1) :
    ∃ m, 1 ≤ m ∧ ∑ i ∈ Icc 1 m, h i = 2 := by
  have hhN : h N = 1 := by
    have e := hper 0
    rw [zero_add] at e
    rw [e, h0]
  have cases3 : ∀ w : ZMod 3, w = 0 ∨ w = 1 ∨ w = 2 := by decide
  rcases cases3 (∑ i ∈ Icc 1 N, h i) with hW | hW | hW
  · -- `W N = 0`: then `N ≥ 2` and `W (N − 1) = −h N = 2`
    have hN2 : 2 ≤ N := by
      by_contra hlt
      have hN1 : N = 1 := by omega
      subst hN1
      rw [sum_Icc_one_eq_sum_range, sum_range_one, zero_add, hhN] at hW
      exact absurd hW (by decide)
    have hsplit : ∑ i ∈ Icc 1 N, h i = ∑ i ∈ Icc 1 (N - 1), h i + h N := by
      conv_lhs => rw [show N = N - 1 + 1 by omega]
      rw [sum_Icc_succ_top (show 1 ≤ N - 1 + 1 by omega), show N - 1 + 1 = N by omega]
    rw [hsplit, hhN] at hW
    have key : ∀ w : ZMod 3, w + 1 = 0 → w = 2 := by decide
    exact ⟨N - 1, by omega, key _ hW⟩
  · -- `W N = 1`: then `W (2N) = 2`
    refine ⟨2 * N, by omega, ?_⟩
    rw [partialSum_mul_period h N hper 2, hW]
    norm_num
  · -- `W N = 2`
    exact ⟨N, hN, hW⟩

/-- **Lemma A** in the form used by ARGUMENT-2.md: if `g : ℕ → F₃` is `N`-periodic with
`N ≥ 1` and `g 0 = 2`, then the climb output `g′ n = ∑_{i=1}^{n+1} (g i − 1)` takes the
value `2` for some `n`. -/
theorem exists_climb_eq_two (g : ℕ → ZMod 3) (N : ℕ) (hN : 1 ≤ N)
    (hper : ∀ n, g (n + N) = g n) (h0 : g 0 = 2) :
    ∃ n, ∑ i ∈ Icc 1 (n + 1), (g i - 1) = 2 := by
  obtain ⟨m, hm, hW⟩ := exists_partialSum_eq_two (fun n => g n - 1) N hN
    (fun n => show g (n + N) - 1 = g n - 1 by rw [hper])
    (show g 0 - 1 = 1 by rw [h0]; decide)
  refine ⟨m - 1, ?_⟩
  rw [show m - 1 + 1 = m by omega]
  exact hW


end Collatz.F3Twin
