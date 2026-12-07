import Collatz.HercherGrouping

/-!
# Hercher's Corollary 26, arithmetic half

`Collatz.HercherGrouping` kernel-checks Theorem 27 given `GroupsAt` as a
hypothesis, and names Corollary 26 (`Korrolar_besserTAbschaetzung`,
`vendor/hercher/hercher5.tex` lines 301-341) as the number-theoretic half left
assumed. This module splits Corollary 26 the same way and discharges its
arithmetic.

What Corollary 26's proof actually does is a five-way case analysis on the run
lengths `k i` (consecutive o-steps after the local minimum `n i`) and `l i`
(consecutive e-steps after those). Each case ends in a *dynamical* bound on
`T i` in terms of `1 / n i` -- derived from the Collatz map, from Lemma 12's
`n ≡ -1 (mod 2^k)`, or from the merge argument through `n'_{i+1} ≥ X₀ + 1` --
followed by a *rational inequality* against the constant `97/54`.

**This module assumes every dynamical bound and proves every rational
inequality.** The premises are collected in `Corollary26Premises`, stated in the
same form as the paper's proof so they can be checked line by line against it.
The conclusion is `GroupsAt`, which is exactly what `HercherGrouping` consumes,
so the two compose into Theorem 27 conditional only on those premises.

Nothing here bears on the Collatz conjecture, on cycle exclusion, or on branch
3a. `n`, `T`, `k` and `l` are arbitrary; nothing connects them to an actual
Collatz cycle, and supplying that connection is the remaining work.
-/

namespace Collatz.HercherCorollary26

open Collatz.HercherGrouping

/-- The dynamical inputs of Hercher's Corollary 26, each transcribed from the
step of his proof that establishes it. None is proved here.

`n i` is the `i`-th local minimum of an `m`-cycle, `T i` is his `T(n_i)`, `k i`
the number of consecutive o-steps after `n i`, and `l i` the number of
consecutive e-steps after those. `X₀` is the verification height, below which
every integer is known to reach the trivial cycle. -/
structure Corollary26Premises (X₀ : ℝ) (n T : ℕ → ℝ) (k l : ℕ → ℕ) : Prop where
  /-- The verification height is positive. -/
  hX : 0 < X₀
  /-- Every local minimum of a nontrivial cycle exceeds the verified height. -/
  hn : ∀ i, X₀ < n i
  /-- There is at least one e-step between consecutive minima. -/
  hl : ∀ i, 1 ≤ l i
  /-- Case `k i ≤ 2`, from the proof of Lemma 25. -/
  small_k : ∀ i, k i ≤ 2 → T i < 5 / 3 * (1 / n i)
  /-- Case `l i ≥ 2`, from the proof of Lemma 25. -/
  long_l : ∀ i, 2 ≤ l i → T i < 3 / 2 * (1 / X₀)
  /-- Case `l i = 1`, `k i ≥ 4`. -/
  pair_l1_k4 : ∀ i, l i = 1 → 4 ≤ k i →
    T i + T (i + 1) < (1 / n i) * (3 + 3 * (2 / 3) ^ (k i))
  /-- Case `k i = 3`, `l i = 1`, `l (i+1) ≥ 2`: the merge argument gives
  `n i > (32/27) X₀`, and the run structure gives `T i < (19/9)(1 / n i)`. -/
  merge_k3 : ∀ i, k i = 3 → l i = 1 → 2 ≤ l (i + 1) →
    (32 / 27) * X₀ < n i ∧ T i < 19 / 9 * (1 / n i)
  /-- Case `k i = 3`, `l i = l (i+1) = 1`: the same `T` bound, plus
  `n (i+1) > (27/16) n i`. -/
  chain_k3 : ∀ i, k i = 3 → l i = 1 → l (i + 1) = 1 →
    T i < 19 / 9 * (1 / n i) ∧ (27 / 16) * n i < n (i + 1)
  /-- Sub-case `k (i+1) ≤ 2`, from the proof of Lemma 25 applied at `i+1`. -/
  next_small_k : ∀ i, k (i + 1) ≤ 2 → T (i + 1) < 5 / 3 * (1 / n (i + 1))
  /-- Sub-case `k (i+1) ≥ 3`, from the proof of Lemma 25 applied at `i+1`.

  The `l (i+1) = 1` guard is **required**: Hercher uses this bound only inside
  the branch `k i = 3, l i = l (i+1) = 1`, and without the guard it is false.
  The bound needs `n (i+2) > (27/16)·n (i+1)`, which fails at
  `(k, l) = (3,2), (3,3), (4,2), (4,3), (5,3), (6,3)`. See record `9690af55` D4;
  the unguarded form was uninstantiable. -/
  next_big_k : ∀ i, l (i + 1) = 1 → 3 ≤ k (i + 1) →
    T (i + 1) + T (i + 2) < (1 / n (i + 1)) * (35 / 9)

variable {X₀ : ℝ} {n T : ℕ → ℝ} {k l : ℕ → ℕ}

/-- `1 / n i < 1 / X₀`, used in every case. -/
private lemma inv_n_lt (h : Corollary26Premises X₀ n T k l) (i : ℕ) :
    1 / n i < 1 / X₀ :=
  one_div_lt_one_div_of_lt h.hX (h.hn i)

private lemma n_pos (h : Corollary26Premises X₀ n T k l) (i : ℕ) : 0 < n i :=
  h.hX.trans (h.hn i)

/-- `(2/3)^j ≤ 16/81` for `j ≥ 4`; the monotonicity step behind the `k i ≥ 4`
case, where Hercher writes `3 + 3(2/3)^{k_i} ≤ 3 + 3·(16/81) = 97/27`. -/
private lemma two_thirds_pow_le {j : ℕ} (hj : 4 ≤ j) :
    ((2 : ℝ) / 3) ^ j ≤ 16 / 81 := by
  have h : ((2 : ℝ) / 3) ^ j ≤ ((2 : ℝ) / 3) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  calc ((2 : ℝ) / 3) ^ j ≤ ((2 : ℝ) / 3) ^ 4 := h
    _ = 16 / 81 := by norm_num

/-- **Corollary 26.** Under the premises above, every index starts a complete
block of one, two, or three terms at the constant `c = (97/54)(1/X₀)`.

This is precisely the `GroupsAt` hypothesis that
`Collatz.HercherGrouping.sum_lt_of_groupsAt` consumes. -/
theorem groupsAt_of_premises (h : Corollary26Premises X₀ n T k l) (i : ℕ) :
    GroupsAt T (97 / 54 * (1 / X₀)) i := by
  have hXpos : (0 : ℝ) < 1 / X₀ := one_div_pos.mpr h.hX
  have hi := inv_n_lt h i
  have hni := n_pos h i
  by_cases hk2 : k i ≤ 2
  · -- Case 1: `k i ≤ 2`. Single block, via `5/3 < 97/54`.
    left
    have := h.small_k i hk2
    nlinarith [this, hi]
  · have hk3 : 3 ≤ k i := by omega
    by_cases hl2 : 2 ≤ l i
    · -- Case 2: `l i ≥ 2`. Single block, via `3/2 < 97/54`.
      left
      have := h.long_l i hl2
      linarith
    · have hl1 : l i = 1 := le_antisymm (by omega) (h.hl i)
      by_cases hk4 : 4 ≤ k i
      · -- Case 3: `l i = 1`, `k i ≥ 4`. Pair block; the bound
        -- `3 + 3(2/3)^{k i} ≤ 97/27 = 2·(97/54)` is an equality at `k i = 4`,
        -- so strictness comes from `n i > X₀`.
        right; left
        have hpair := h.pair_l1_k4 i hl1 hk4
        have hpow := two_thirds_pow_le hk4
        have hbound : (3 : ℝ) + 3 * (2 / 3) ^ (k i) ≤ 97 / 27 := by linarith
        have hnn : (0 : ℝ) < 1 / n i := one_div_pos.mpr hni
        calc T i + T (i + 1) < (1 / n i) * (3 + 3 * (2 / 3) ^ (k i)) := hpair
          _ ≤ (1 / n i) * (97 / 27) := by nlinarith [hnn, hbound]
          _ < (1 / X₀) * (97 / 27) := by nlinarith [hi]
          _ = 2 * (97 / 54 * (1 / X₀)) := by ring
      · have hk3' : k i = 3 := le_antisymm (by omega) hk3
        by_cases hlp : 2 ≤ l (i + 1)
        · -- Case 4a: merge argument. Single block, via `19/9 · 27/32 = 57/32 < 97/54`.
          left
          obtain ⟨hmerge, hT⟩ := h.merge_k3 i hk3' hl1 hlp
          have h32 : (0 : ℝ) < (32 / 27) * X₀ := by linarith [h.hX]
          have hinv : 1 / n i < 1 / ((32 / 27) * X₀) :=
            one_div_lt_one_div_of_lt h32 hmerge
          have : 1 / ((32 / 27) * X₀) = (27 / 32) * (1 / X₀) := by
            field_simp
          nlinarith [hT, hinv, this, hXpos]
        · have hlp1 : l (i + 1) = 1 := le_antisymm (by omega) (h.hl (i + 1))
          obtain ⟨hT, hgrow⟩ := h.chain_k3 i hk3' hl1 hlp1
          have hnip : (0 : ℝ) < n (i + 1) := n_pos h (i + 1)
          -- `n (i+1) > (27/16) n i` gives `1 / n (i+1) < (16/27)(1 / n i)`.
          have hinv' : 1 / n (i + 1) < (16 / 27) * (1 / n i) := by
            have h27 : (0 : ℝ) < (27 / 16) * n i := by linarith
            have := one_div_lt_one_div_of_lt h27 hgrow
            have heq : 1 / ((27 / 16) * n i) = (16 / 27) * (1 / n i) := by
              field_simp
            linarith [this, heq ▸ this]
          by_cases hkp : k (i + 1) ≤ 2
          · -- Case 4b(i): pair block, via `19/9 + 80/81 < 28/9 < 2·(97/54)`.
            right; left
            have hnext := h.next_small_k i hkp
            have hnn : (0 : ℝ) < 1 / n i := one_div_pos.mpr hni
            nlinarith [hT, hnext, hinv', hi, hnn]
          · -- Case 4b(ii): triple block, via `19/9 + 560/243 = 1073/243 < 3·(97/54)`.
            have hkp' : 3 ≤ k (i + 1) := by omega
            right; right
            have hnext := h.next_big_k i hlp1 hkp'
            have hnn : (0 : ℝ) < 1 / n i := one_div_pos.mpr hni
            nlinarith [hT, hnext, hinv', hi, hnn]

/-- **Theorem 27 from Corollary 26's premises alone.**

Composes `groupsAt_of_premises` with
`Collatz.HercherGrouping.sum_lt_of_groupsAt`. The remaining assumptions are
exactly the dynamical facts in `Corollary26Premises` together with Remark 24's
trivial bound and Lemma 25 at `m₁ = 2`; no part of the grouping or the
amortization is assumed any more. -/
theorem sum_lt_of_premises
    (h : Corollary26Premises X₀ n T k l)
    (hone : ∀ i, T i < 3 * (1 / X₀))
    (htwo : ∀ i, T i + T (i + 1) < 89 / 18 * (1 / X₀)) :
    ∀ m₁ start : ℕ,
      ∑ i ∈ Finset.range m₁, T (start + i) < (97 * m₁ + 73) / 54 * (1 / X₀) :=
  hercher_theorem27 h.hX (groupsAt_of_premises h) hone htwo

end Collatz.HercherCorollary26
