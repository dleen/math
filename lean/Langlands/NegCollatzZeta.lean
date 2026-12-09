import Langlands.CartierComponentZeta

/-!
# Unconditional `3x - 1` component-zeta divergence `ζ_{C⁻(n)}(3/4) = ∞`

This module resolves the sign-sensitivity question for the Pillar A component-zeta
theorem (`Langlands.CartierComponentZeta.collatz_component_zeta_diverges_three_quarters`).
Under the `3x - 1` map (`stepNeg m := if Even m then m / 2 else 3 * m - 1`), the odd
predecessor `(2m + 1) / 3` reverses the inequality `(2m - 1) / 3 ≤ (2 / 3) * m` used in
`oddChild_spec` and has a fixed point `oddChildNeg 1 = 1`. Nevertheless, we prove
unconditionally for **every** positive integer `n`:

1. **High-Root Lemma (`exists_high_acyclic_threeFree_root_neg`):**
   Every `3x - 1` grand-orbit component `NegCollatzComponent n` contains an acyclic
   `3`-free root `r₀` whose entire backward `shortcutNeg`-orbit lies in `[1000, ∞)`
   (automatically avoiding `1`, every finite cycle, and the small-`m` scale reversal).
2. **Algebraic Mirror Transport (`cert729Neg_split_ineq`, `cert729Neg_nonsplit_ineq`):**
   Reusing the verified 486-state mod-`729` certificate `cert729` from
   `Langlands.CartierComponentZeta` via `c ↦ (729 - c) % 729` — with **zero** new
   lookup tables — yields `10004 * g⁻(c) ≤ 5946 * g⁻(2c) + 13547 * g⁻(oddLift)` and
   absorbs `(1 + 1/(2m))^(3/4)` for all `m ≥ 1000` (`λ' = 10004 / 10000 > 1`).
3. **Unconditional `3x - 1` Component-Zeta Divergence (`negCollatz_component_zeta_diverges_three_quarters`):**
   For every `n > 0`, `ζ_{C⁻(n)}(3/4) = ∞` with logarithmic partial-sum growth.
4. **Explicit Non-Unit Cycle Component Controls (`negCollatz_five_not_in_one_component`,
   `negCollatz_seventeen_not_in_one_component`, `negCollatz_five_zeta_diverges`,
   `negCollatz_seventeen_zeta_diverges`):**
   The non-unit cycle components `C⁻(5)` (`{5, 14, 7, 20, 10}`) and `C⁻(17)`
   (the 18-state literal cycle) are disjoint from `C⁻(1)` yet satisfy `ζ_{C⁻}(3/4) = ∞`,
   proving conclusively that `oddChild_spec` is a proof convenience rather than a sign
   separator and that Pillar A's `3/4` threshold is genuinely sign-blind.

No `sorry`, no new axioms, no `native_decide`.
-/

namespace Langlands.NegCollatzZeta

open Finset Real Langlands.CartierComponentZeta

/-! ## The `3x - 1` map, shortcut map, and grand-orbit components -/

/-- The literal `3x - 1` Collatz step on `ℕ`. -/
def stepNeg (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n - 1

/-- The accelerated `3x - 1` shortcut step on `ℕ`: `m / 2` for even `m`, `(3m - 1) / 2` for odd `m`. -/
def shortcutNeg (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n - 1) / 2

/-- The undirected grand-orbit connected component of `n` under `stepNeg`. -/
def NegCollatzComponent (n : ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∃ i j : ℕ, stepNeg^[i] m = stepNeg^[j] n}

theorem stepNeg_of_even {m : ℕ} (h : Even m) : stepNeg m = m / 2 := by
  simp [stepNeg, h]

theorem stepNeg_of_odd {m : ℕ} (h : Odd m) : stepNeg m = 3 * m - 1 := by
  simp [stepNeg, Nat.not_even_iff_odd.mpr h]

theorem shortcutNeg_of_even {m : ℕ} (h : Even m) : shortcutNeg m = m / 2 := by
  simp [shortcutNeg, h]

theorem shortcutNeg_of_odd {m : ℕ} (h : Odd m) : shortcutNeg m = (3 * m - 1) / 2 := by
  simp [shortcutNeg, Nat.not_even_iff_odd.mpr h]

theorem stepNeg_pos_of_pos {m : ℕ} (hm : 0 < m) : 0 < stepNeg m := by
  unfold stepNeg
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he; omega
  · omega

theorem stepNeg_iter_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < stepNeg^[k] m := by
  induction k with
  | zero => exact hm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact stepNeg_pos_of_pos ih

theorem shortcutNeg_pos_of_pos {m : ℕ} (hm : 0 < m) : 0 < shortcutNeg m := by
  unfold shortcutNeg
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he; omega
  · omega

theorem shortcutNeg_iter_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < shortcutNeg^[k] m := by
  induction k with
  | zero => exact hm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact shortcutNeg_pos_of_pos ih

theorem shortcutNeg_eq_stepNeg_iter (m : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ shortcutNeg m = stepNeg^[k] m := by
  rcases Nat.even_or_odd m with he | ho
  · refine ⟨1, le_rfl, ?_⟩
    rw [Function.iterate_one, shortcutNeg_of_even he, stepNeg_of_even he]
  · refine ⟨2, by omega, ?_⟩
    obtain ⟨q, rfl⟩ := ho
    have h1 : stepNeg (2 * q + 1) = 6 * q + 2 := by
      rw [stepNeg_of_odd ⟨q, rfl⟩]; omega
    have h2 : Even (6 * q + 2) := ⟨3 * q + 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, stepNeg_of_even h2,
      shortcutNeg_of_odd ⟨q, rfl⟩]
    omega

theorem shortcutNeg_iter_eq_stepNeg_iter (m N : ℕ) :
    ∃ k : ℕ, shortcutNeg^[N] m = stepNeg^[k] m := by
  induction N with
  | zero => exact ⟨0, rfl⟩
  | succ N ih =>
    obtain ⟨k₁, hk₁⟩ := ih
    obtain ⟨k₂, _, hk₂⟩ := shortcutNeg_eq_stepNeg_iter (shortcutNeg^[N] m)
    refine ⟨k₂ + k₁, ?_⟩
    rw [Function.iterate_succ_apply', hk₂, hk₁, ← Function.iterate_add_apply]

theorem mem_negCollatzComponent_of_shortcutNeg_iter {n m r N : ℕ}
    (hm : 0 < m) (hr : r ∈ NegCollatzComponent n) (hN : shortcutNeg^[N] m = r) :
    m ∈ NegCollatzComponent n := by
  obtain ⟨k, hk⟩ := shortcutNeg_iter_eq_stepNeg_iter m N
  obtain ⟨_, i, j, hij⟩ := hr
  refine ⟨hm, i + k, j, ?_⟩
  rw [Function.iterate_add_apply, ← hk, hN, hij]

theorem shortcutNeg_mem_negCollatzComponent {n m : ℕ} (hm : m ∈ NegCollatzComponent n) :
    shortcutNeg m ∈ NegCollatzComponent n := by
  obtain ⟨hmpos, i, j, hij⟩ := hm
  obtain ⟨k, _, hk⟩ := shortcutNeg_eq_stepNeg_iter m
  refine ⟨shortcutNeg_pos_of_pos hmpos, i, j + k, ?_⟩
  have hcomm : stepNeg^[i] (stepNeg^[k] m) = stepNeg^[k] (stepNeg^[i] m) := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
  rw [hk, hcomm, hij, ← Function.iterate_add_apply, Nat.add_comm]

theorem shortcutNeg_two_mul (m : ℕ) : shortcutNeg (2 * m) = m := by
  rw [shortcutNeg_of_even ⟨m, by omega⟩]
  omega

theorem shortcutNeg_pow_two_mul (k m : ℕ) : shortcutNeg^[k] (2 ^ k * m) = m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, shortcutNeg_two_mul, ih]

theorem stepNeg_pow_two_mul (k m : ℕ) : stepNeg^[k] (2 ^ k * m) = m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, stepNeg_of_even ⟨2 ^ k * m, by omega⟩]
    simpa [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] using ih m

theorem exists_odd_in_negCollatzComponent {n : ℕ} (hn : 0 < n) :
    ∃ x : ℕ, 0 < x ∧ Odd x ∧ x ∈ NegCollatzComponent n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨k, rfl⟩ := he
      have hkpos : 0 < k := by omega
      obtain ⟨x, hxp, hxo, hxC⟩ := ih k (by omega) hkpos
      refine ⟨x, hxp, hxo, ?_⟩
      obtain ⟨_, i, j, hij⟩ := hxC
      refine ⟨hxp, i, j + 1, ?_⟩
      rw [Function.iterate_succ_apply, stepNeg_of_even ⟨k, rfl⟩,
        show (k + k) / 2 = k by omega]
      exact hij
    · exact ⟨n, hn, ho, hn, 0, 0, rfl⟩

private theorem pow_two_mul_not_dvd_three {k y : ℕ} (hy3 : y % 3 ≠ 0) :
    (2 ^ k * y) % 3 ≠ 0 := by
  intro h0
  have hdvd : 3 ∣ 2 ^ k * y := Nat.dvd_of_mod_eq_zero h0
  rcases Nat.prime_three.dvd_mul.mp hdvd with h1 | h2
  · have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h1
    omega
  · exact hy3 (Nat.mod_eq_zero_of_dvd h2)

/-! ## Acyclic `3`-free root and High-Root Lemma -/

theorem exists_acyclic_threeFree_root_neg {n : ℕ} (hn : 0 < n) :
    ∃ r : ℕ, 0 < r ∧ r % 3 ≠ 0 ∧ r ∈ NegCollatzComponent n ∧
      ∀ k : ℕ, 0 < k → shortcutNeg^[k] r ≠ r := by
  obtain ⟨x, hxpos, ⟨q, rfl⟩, hxC⟩ := exists_odd_in_negCollatzComponent hn
  let y : ℕ := shortcutNeg (2 * q + 1)
  have hy_eq : y = 3 * q + 1 := by
    dsimp only [y]
    rw [shortcutNeg_of_odd ⟨q, rfl⟩]
    omega
  have hypos : 0 < y := by omega
  have hy3 : y % 3 ≠ 0 := by omega
  have hyC : y ∈ NegCollatzComponent n := shortcutNeg_mem_negCollatzComponent hxC
  by_cases hper : ∃ d : ℕ, 0 < d ∧ shortcutNeg^[d] y = y
  · obtain ⟨d, hdpos, hdy⟩ := hper
    refine ⟨2 ^ d * y, by positivity, pow_two_mul_not_dvd_three hy3,
      mem_negCollatzComponent_of_shortcutNeg_iter (by positivity) hyC (shortcutNeg_pow_two_mul d y),
      ?_⟩
    intro k hk hkr
    have hfix_mul : ∀ t : ℕ, shortcutNeg^[t * k] (2 ^ d * y) = 2 ^ d * y := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hkr, ih]
    have hhit_y : ∀ t : ℕ, 0 < t → shortcutNeg^[d * t] (2 ^ d * y) = y := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · simpa using shortcutNeg_pow_two_mul d y
        · rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih htpos, hdy]
    have heq : 2 ^ d * y = y := (hfix_mul d).symm.trans (hhit_y k hk)
    have h2d_ge : 2 ≤ 2 ^ d := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hdpos
      simpa using this
    nlinarith
  · push Not at hper
    exact ⟨y, hypos, hy3, hyC, hper⟩

/-- **High-Root Lemma:** For any `shortcutNeg`-nonperiodic positive root `r` and any
threshold `B`, there exists `J` such that `r₀ = 2^J * r` has NO forward-orbit ancestor
below `B`. -/
theorem exists_high_root_shift_neg {r : ℕ} (hacyc : ∀ k : ℕ, 0 < k → shortcutNeg^[k] r ≠ r)
    (B : ℕ) :
    ∃ J : ℕ, ∀ u < B, ∀ k : ℕ, shortcutNeg^[k] u ≠ 2 ^ J * r := by
  have hsingle : ∀ u : ℕ, ∃ Ju : ℕ, ∀ j ≥ Ju, ∀ k : ℕ, shortcutNeg^[k] u ≠ 2 ^ j * r := by
    intro u
    by_cases hex : ∃ k j : ℕ, shortcutNeg^[k] u = 2 ^ j * r
    · obtain ⟨k₀, j₀, h0⟩ := hex
      refine ⟨j₀ + k₀ + 1, fun j hj k hk => ?_⟩
      have hdrop : shortcutNeg^[j - j₀] (2 ^ j * r) = 2 ^ j₀ * r := by
        have hpow : 2 ^ j * r = 2 ^ (j - j₀) * (2 ^ j₀ * r) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow, shortcutNeg_pow_two_mul]
      have hmeet : shortcutNeg^[k + (j - j₀)] u = 2 ^ j₀ * r := by
        rw [Nat.add_comm, Function.iterate_add_apply, hk, hdrop]
      let p : ℕ := k + (j - j₀) - k₀
      have hp_pos : 0 < p := by omega
      have hsplit : k + (j - j₀) = p + k₀ := by omega
      have hper_j0 : shortcutNeg^[p] (2 ^ j₀ * r) = 2 ^ j₀ * r := by
        calc shortcutNeg^[p] (2 ^ j₀ * r)
            = shortcutNeg^[p] (shortcutNeg^[k₀] u) := by rw [h0]
          _ = shortcutNeg^[p + k₀] u := by rw [← Function.iterate_add_apply]
          _ = shortcutNeg^[k + (j - j₀)] u := by rw [← hsplit]
          _ = 2 ^ j₀ * r := hmeet
      have hcomm : shortcutNeg^[p] r = r := by
        have h1 : shortcutNeg^[j₀] (shortcutNeg^[p] (2 ^ j₀ * r)) =
            shortcutNeg^[p] (shortcutNeg^[j₀] (2 ^ j₀ * r)) := by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
        rw [hper_j0, shortcutNeg_pow_two_mul] at h1
        exact h1.symm
      exact hacyc p hp_pos hcomm
    · refine ⟨0, fun j _ k hk => hex ⟨k, j, hk⟩⟩
  choose Ju hJu using hsingle
  refine ⟨(Finset.range B).sup Ju, fun u hu k => ?_⟩
  exact hJu u ((Finset.range B).sup Ju) (Finset.le_sup (f := Ju) (Finset.mem_range.mpr hu)) k

theorem exists_high_acyclic_threeFree_root_neg {n : ℕ} (hn : 0 < n) (B : ℕ) :
    ∃ r₀ : ℕ, 0 < r₀ ∧ r₀ % 3 ≠ 0 ∧ r₀ ∈ NegCollatzComponent n ∧
      (∀ k : ℕ, 0 < k → shortcutNeg^[k] r₀ ≠ r₀) ∧
      (∀ v k : ℕ, shortcutNeg^[k] v = r₀ → B ≤ v) := by
  obtain ⟨r, hrpos, hr3, hrC, hacyc⟩ := exists_acyclic_threeFree_root_neg hn
  obtain ⟨J, hJ⟩ := exists_high_root_shift_neg hacyc B
  refine ⟨2 ^ J * r, by positivity, pow_two_mul_not_dvd_three hr3,
    mem_negCollatzComponent_of_shortcutNeg_iter (by positivity) hrC (shortcutNeg_pow_two_mul J r),
    ?_, ?_⟩
  · intro k hk hkr
    have hcomm : shortcutNeg^[k] r = r := by
      have h1 : shortcutNeg^[J] (shortcutNeg^[k] (2 ^ J * r)) =
          shortcutNeg^[k] (shortcutNeg^[J] (2 ^ J * r)) := by
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      rw [hkr, shortcutNeg_pow_two_mul] at h1
      exact h1.symm
    exact hacyc k hk hcomm
  · intro v k hvk
    by_contra hlt
    exact hJ v (by omega) k hvk

/-! ## `3x - 1` `3`-free inverse tree, leaf shells, and wired resistance -/

/-- A `3`-free positive integer splits in the `3x - 1` `3`-free inverse tree iff `m % 9 ∈ {1, 7}`. -/
def isSplitNeg (m : ℕ) : Bool :=
  m % 9 == 1 || m % 9 == 7

/-- The odd `3`-free `shortcutNeg`-predecessor `(2m + 1) / 3` of a splitting node `m`. -/
def oddChildNeg (m : ℕ) : ℕ :=
  (2 * m + 1) / 3

theorem isSplitNeg_iff (m : ℕ) : isSplitNeg m = true ↔ m % 9 = 1 ∨ m % 9 = 7 := by
  simp [isSplitNeg]

theorem oddChildNeg_spec {m : ℕ} (hs : isSplitNeg m = true) :
    0 < oddChildNeg m ∧ Odd (oddChildNeg m) ∧ (oddChildNeg m) % 3 ≠ 0 ∧
      shortcutNeg (oddChildNeg m) = m ∧ oddChildNeg m ≤ m := by
  rw [isSplitNeg_iff] at hs
  have hpos : 0 < oddChildNeg m := by unfold oddChildNeg; omega
  have hodd : Odd (oddChildNeg m) := by
    unfold oddChildNeg
    refine ⟨(m - 1) / 3, ?_⟩; omega
  have h3 : (oddChildNeg m) % 3 ≠ 0 := by unfold oddChildNeg; omega
  have hsc : shortcutNeg (oddChildNeg m) = m := by
    rw [shortcutNeg_of_odd hodd]
    unfold oddChildNeg; omega
  have hle : oddChildNeg m ≤ m := by unfold oddChildNeg; omega
  exact ⟨hpos, hodd, h3, hsc, hle⟩

theorem oddChildNeg_scale_of_ge_1000 {m : ℕ} (hm : 1000 ≤ m) :
    (oddChildNeg m : ℝ) ≤ (2001 / 3000 : ℝ) * (m : ℝ) := by
  have hnat : 3000 * oddChildNeg m ≤ 2001 * m := by unfold oddChildNeg; omega
  have hreal : (3000 : ℝ) * (oddChildNeg m : ℝ) ≤ 2001 * (m : ℝ) := by exact_mod_cast hnat
  linarith

/-- The depth-`N` leaf shell of the `3x - 1` `3`-free inverse tree rooted at `m`. -/
def leafShellNeg : ℕ → ℕ → Finset ℕ
  | m, 0 => {m}
  | m, N + 1 =>
      if isSplitNeg m then leafShellNeg (2 * m) N ∪ leafShellNeg (oddChildNeg m) N
      else leafShellNeg (2 * m) N

/-- The depth-`N` wired `ℋ²_s`-resistance of the `3x - 1` `3`-free inverse tree rooted at `m`. -/
noncomputable def wiredResistanceNeg (s : ℝ) : ℕ → ℕ → ℝ
  | m, 0 => (m : ℝ) ^ (2 * s)
  | m, N + 1 =>
      (m : ℝ) ^ (2 * s) +
        if isSplitNeg m then
          ((wiredResistanceNeg s (2 * m) N)⁻¹ + (wiredResistanceNeg s (oddChildNeg m) N)⁻¹)⁻¹
        else
          wiredResistanceNeg s (2 * m) N

theorem leafShellNeg_mem_spec {m N v : ℕ} (hm : 0 < m) (h3 : m % 3 ≠ 0)
    (hv : v ∈ leafShellNeg m N) :
    0 < v ∧ v % 3 ≠ 0 ∧ shortcutNeg^[N] v = m ∧ v ≤ 2 ^ N * m := by
  induction N generalizing m with
  | zero =>
    simp only [leafShellNeg, Finset.mem_singleton] at hv
    subst hv
    exact ⟨hm, h3, rfl, by simp⟩
  | succ N ih =>
    simp only [leafShellNeg] at hv
    split_ifs at hv with hs
    · rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨hvp, hv3, hsc, hle⟩ := ih (by omega) (by omega) hv1
        refine ⟨hvp, hv3, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hsc, shortcutNeg_two_mul]
        · calc v ≤ 2 ^ N * (2 * m) := hle
            _ = 2 ^ (N + 1) * m := by rw [pow_succ]; ring
      · obtain ⟨hop, _, ho3, hosc, hole⟩ := oddChildNeg_spec hs
        obtain ⟨hvp, hv3, hsc, hle⟩ := ih hop ho3 hv2
        refine ⟨hvp, hv3, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hsc, hosc]
        · calc v ≤ 2 ^ N * oddChildNeg m := hle
            _ ≤ 2 ^ N * (2 * m) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 ^ (N + 1) * m := by rw [pow_succ]; ring
    · obtain ⟨hvp, hv3, hsc, hle⟩ := ih (by omega) (by omega) hv
      refine ⟨hvp, hv3, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hsc, shortcutNeg_two_mul]
      · calc v ≤ 2 ^ N * (2 * m) := hle
          _ = 2 ^ (N + 1) * m := by rw [pow_succ]; ring

theorem leafShellNeg_children_disjoint {m N : ℕ} (hm : 0 < m) (h3 : m % 3 ≠ 0)
    (hs : isSplitNeg m = true) :
    Disjoint (leafShellNeg (2 * m) N) (leafShellNeg (oddChildNeg m) N) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨_, _, hsc1, _⟩ := leafShellNeg_mem_spec (by omega) (by omega) hv1
  obtain ⟨hop, hoodd, ho3, _, _⟩ := oddChildNeg_spec hs
  obtain ⟨_, _, hsc2, _⟩ := leafShellNeg_mem_spec hop ho3 hv2
  have heq : 2 * m = oddChildNeg m := hsc1.symm.trans hsc2
  have heven : Even (oddChildNeg m) := heq ▸ ⟨m, by omega⟩
  exact (Nat.not_even_iff_odd.mpr hoodd) heven

theorem wiredResistanceNeg_pos (s : ℝ) {m : ℕ} (hm : 0 < m) (h3 : m % 3 ≠ 0) (N : ℕ) :
    0 < wiredResistanceNeg s m N := by
  induction N generalizing m with
  | zero =>
    unfold wiredResistanceNeg
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) (2 * s)
  | succ N ih =>
    unfold wiredResistanceNeg
    have h1 : 0 < (m : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) (2 * s)
    split_ifs with hs
    · obtain ⟨hop, _, ho3, _, _⟩ := oddChildNeg_spec hs
      have h2 := ih (m := 2 * m) (by omega) (by omega)
      have h3' := ih (m := oddChildNeg m) hop ho3
      positivity
    · have h2 := ih (m := 2 * m) (by omega) (by omega)
      linarith

theorem inv_wiredResistanceNeg_le_leafShell_sum (s : ℝ) {m : ℕ} (hm : 0 < m) (h3 : m % 3 ≠ 0)
    (N : ℕ) :
    (wiredResistanceNeg s m N)⁻¹ ≤ ∑ v ∈ leafShellNeg m N, (v : ℝ) ^ (-2 * s) := by
  induction N generalizing m with
  | zero =>
    simp only [wiredResistanceNeg, leafShellNeg, Finset.sum_singleton]
    rw [← Real.rpow_neg (Nat.cast_nonneg m), neg_mul]
  | succ N ih =>
    have hmp : (0 : ℝ) < (m : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) (2 * s)
    unfold wiredResistanceNeg leafShellNeg
    split_ifs with hs
    · obtain ⟨hop, _, ho3, _, _⟩ := oddChildNeg_spec hs
      have hR1 : 0 < wiredResistanceNeg s (2 * m) N := wiredResistanceNeg_pos s (by omega) (by omega) N
      have hR2 : 0 < wiredResistanceNeg s (oddChildNeg m) N := wiredResistanceNeg_pos s hop ho3 N
      have hpar_pos :
          0 < ((wiredResistanceNeg s (2 * m) N)⁻¹ + (wiredResistanceNeg s (oddChildNeg m) N)⁻¹)⁻¹ := by
        positivity
      have hle :
          ((wiredResistanceNeg s (2 * m) N)⁻¹ + (wiredResistanceNeg s (oddChildNeg m) N)⁻¹)⁻¹ ≤
            (m : ℝ) ^ (2 * s) +
              ((wiredResistanceNeg s (2 * m) N)⁻¹ + (wiredResistanceNeg s (oddChildNeg m) N)⁻¹)⁻¹ := by
        linarith
      have hinv := inv_anti₀ hpar_pos hle
      rw [inv_inv] at hinv
      have hsum1 := ih (m := 2 * m) (by omega) (by omega)
      have hsum2 := ih (m := oddChildNeg m) hop ho3
      rw [Finset.sum_union (leafShellNeg_children_disjoint hm h3 hs)]
      linarith
    · have hR1 : 0 < wiredResistanceNeg s (2 * m) N := wiredResistanceNeg_pos s (by omega) (by omega) N
      have hinv : ((m : ℝ) ^ (2 * s) + wiredResistanceNeg s (2 * m) N)⁻¹ ≤
          (wiredResistanceNeg s (2 * m) N)⁻¹ := inv_anti₀ hR1 (by linarith)
      exact hinv.trans (ih (m := 2 * m) (by omega) (by omega))

theorem leafShellNeg_disjoint_of_acyclic {r₀ : ℕ} (hr : 0 < r₀) (h3 : r₀ % 3 ≠ 0)
    (hacyc : ∀ k : ℕ, 0 < k → shortcutNeg^[k] r₀ ≠ r₀) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (leafShellNeg r₀ i) (leafShellNeg r₀ j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  obtain ⟨_, _, hi, _⟩ := leafShellNeg_mem_spec hr h3 hvi
  obtain ⟨_, _, hj, _⟩ := leafShellNeg_mem_spec hr h3 hvj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : shortcutNeg^[j - i] r₀ = r₀ := by
      calc shortcutNeg^[j - i] r₀
          = shortcutNeg^[j - i] (shortcutNeg^[i] v) := by rw [hi]
        _ = shortcutNeg^[j - i + i] v := by rw [← Function.iterate_add_apply]
        _ = shortcutNeg^[j] v := by rw [Nat.sub_add_cancel (by omega)]
        _ = r₀ := hj
    exact hacyc (j - i) (by omega) hstep
  · have hstep : shortcutNeg^[i - j] r₀ = r₀ := by
      calc shortcutNeg^[i - j] r₀
          = shortcutNeg^[i - j] (shortcutNeg^[j] v) := by rw [hj]
        _ = shortcutNeg^[i - j + j] v := by rw [← Function.iterate_add_apply]
        _ = shortcutNeg^[i] v := by rw [Nat.sub_add_cancel (by omega)]
        _ = r₀ := hi
    exact hacyc (i - j) (by omega) hstep

theorem not_summable_neg_of_uniform_resistance_bound {n r₀ : ℕ} {s C₀ : ℝ}
    (hr : 0 < r₀) (h3 : r₀ % 3 ≠ 0) (hrC : r₀ ∈ NegCollatzComponent n)
    (hacyc : ∀ k : ℕ, 0 < k → shortcutNeg^[k] r₀ ≠ r₀)
    (hC₀ : 0 < C₀) (hR : ∀ N : ℕ, wiredResistanceNeg s r₀ N ≤ C₀) :
    (∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, ∃ S : Finset ℕ,
      (∀ v ∈ S, v ∈ NegCollatzComponent n ∧ v ≤ 2 ^ M * r₀) ∧
      c * ((M + 1 : ℕ) : ℝ) ≤ ∑ v ∈ S, (v : ℝ) ^ (-2 * s)) ∧
    ¬ Summable (fun m : NegCollatzComponent n => (m.1 : ℝ) ^ (-2 * s)) := by
  have hlog :
      ∀ M : ℕ, ∃ S : Finset ℕ,
        (∀ v ∈ S, v ∈ NegCollatzComponent n ∧ v ≤ 2 ^ M * r₀) ∧
        C₀⁻¹ * ((M + 1 : ℕ) : ℝ) ≤ ∑ v ∈ S, (v : ℝ) ^ (-2 * s) := by
    intro M
    refine ⟨(Finset.range (M + 1)).biUnion (fun N => leafShellNeg r₀ N), ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨N, hN, hvN⟩ := hv
      rw [Finset.mem_range] at hN
      obtain ⟨hvp, _, hsc, hle⟩ := leafShellNeg_mem_spec hr h3 hvN
      refine ⟨mem_negCollatzComponent_of_shortcutNeg_iter hvp hrC hsc, ?_⟩
      calc v ≤ 2 ^ N * r₀ := hle
        _ ≤ 2 ^ M * r₀ := Nat.mul_le_mul_right r₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
    · have hpw : Set.PairwiseDisjoint (↑(Finset.range (M + 1)) : Set ℕ) (fun N => leafShellNeg r₀ N) :=
        fun _ _ _ _ hij => leafShellNeg_disjoint_of_acyclic hr h3 hacyc hij
      rw [Finset.sum_biUnion hpw]
      have hterm : ∀ N ∈ Finset.range (M + 1),
          C₀⁻¹ ≤ ∑ v ∈ leafShellNeg r₀ N, (v : ℝ) ^ (-2 * s) := by
        intro N _
        have hpos : 0 < wiredResistanceNeg s r₀ N := wiredResistanceNeg_pos s hr h3 N
        exact (inv_anti₀ hpos (hR N)).trans (inv_wiredResistanceNeg_le_leafShell_sum s hr h3 N)
      calc
        C₀⁻¹ * ((M + 1 : ℕ) : ℝ)
            = ∑ _N ∈ Finset.range (M + 1), C₀⁻¹ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ N ∈ Finset.range (M + 1), ∑ v ∈ leafShellNeg r₀ N, (v : ℝ) ^ (-2 * s) :=
                Finset.sum_le_sum hterm
  refine ⟨⟨C₀⁻¹, inv_pos.mpr hC₀, hlog⟩, ?_⟩
  intro hsum
  let B : ℝ := ∑' m : NegCollatzComponent n, (m.1 : ℝ) ^ (-2 * s)
  have hnonneg : ∀ m : NegCollatzComponent n, 0 ≤ (m.1 : ℝ) ^ (-2 * s) :=
    fun m => Real.rpow_nonneg (Nat.cast_nonneg m.1) (-2 * s)
  obtain ⟨M, hM⟩ := exists_nat_gt (C₀ * (max B 0 + 1))
  obtain ⟨S, hS_mem, hS_lb⟩ := hlog M
  let emb : {v : ℕ // v ∈ S} ↪ NegCollatzComponent n :=
    ⟨fun x => ⟨x.1, (hS_mem x.1 x.2).1⟩, fun a b h => by
      have hv : a.1 = b.1 := congrArg (fun z : NegCollatzComponent n => z.1) h
      exact Subtype.ext hv⟩
  let S_sub : Finset (NegCollatzComponent n) := S.attach.map emb
  have hsum_eq : ∑ m ∈ S_sub, (m.1 : ℝ) ^ (-2 * s) = ∑ v ∈ S, (v : ℝ) ^ (-2 * s) := by
    simp only [S_sub, Finset.sum_map]
    exact Finset.sum_attach S (fun v => (v : ℝ) ^ (-2 * s))
  have hle_tsum : ∑ m ∈ S_sub, (m.1 : ℝ) ^ (-2 * s) ≤ B :=
    hsum.sum_le_tsum S_sub (fun m _ => hnonneg m)
  rw [hsum_eq] at hle_tsum
  have hbig : B < C₀⁻¹ * ((M + 1 : ℕ) : ℝ) := by
    have h1 : C₀ * B < (M : ℝ) := by
      have : B ≤ max B 0 := le_max_left B 0
      nlinarith
    have h2 : C₀ * B < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h3' := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hC₀)
    rwa [← mul_assoc, inv_mul_cancel₀ hC₀.ne', one_mul] at h3'
  linarith

/-! ## Algebraic mirror transport of `cert729` to `3x - 1` -/

/-- Mirrored mod-`729` sub-eigenfunction `g⁻(x) = cert729((-x) mod 729)`. -/
def cert729Neg (x : ℕ) : ℕ :=
  cert729 ((729 - x % 729) % 729)

theorem cert729Neg_mod (x : ℕ) : cert729Neg (x % 729) = cert729Neg x := by
  simp [cert729Neg]

theorem oddChildNeg_mod_lift {m : ℕ} (hs : isSplitNeg m = true) :
    ∃ j < 3, oddChildNeg m % 729 = ((2 * (m % 729) + 1) / 3) % 243 + j * 243 := by
  rw [isSplitNeg_iff] at hs
  have hdiv : 3 * oddChildNeg m = 2 * m + 1 := by unfold oddChildNeg; omega
  have hdivc : 3 * ((2 * (m % 729) + 1) / 3) = 2 * (m % 729) + 1 := by omega
  have hq : m = 729 * (m / 729) + m % 729 := (Nat.div_add_mod m 729).symm
  have hdiff : oddChildNeg m = 486 * (m / 729) + (2 * (m % 729) + 1) / 3 := by omega
  have hmod243 : oddChildNeg m % 243 = ((2 * (m % 729) + 1) / 3) % 243 := by
    rw [hdiff, show 486 * (m / 729) = 243 * (2 * (m / 729)) by omega, Nat.mul_add_mod]
  refine ⟨(oddChildNeg m % 729) / 243, by omega, ?_⟩
  have h1 : oddChildNeg m % 729 =
      (oddChildNeg m % 729) % 243 + ((oddChildNeg m % 729) / 243) * 243 := by omega
  have h2 : (oddChildNeg m % 729) % 243 = oddChildNeg m % 243 :=
    Nat.mod_mod_of_dvd _ (by decide)
  calc oddChildNeg m % 729
      = (oddChildNeg m % 729) % 243 + ((oddChildNeg m % 729) / 243) * 243 := h1
    _ = oddChildNeg m % 243 + ((oddChildNeg m % 729) / 243) * 243 := by rw [h2]
    _ = ((2 * (m % 729) + 1) / 3) % 243 + ((oddChildNeg m % 729) / 243) * 243 := by rw [hmod243]

theorem cert729Neg_pos {c : ℕ} (hc : c < 729) (h3 : c % 3 ≠ 0) :
    0 < cert729Neg c := by
  have hc' : 729 - c < 729 := by omega
  have h3' : (729 - c) % 3 ≠ 0 := by omega
  have hmod : (729 - c % 729) % 729 = 729 - c := by
    rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc']
  unfold cert729Neg
  rw [hmod]
  exact cert729_pos_of_not_dvd_three hc' h3'

theorem cert729Neg_split_ineq {c j : ℕ} (hc : c < 729) (hs : isSplitNeg c = true) (hj : j < 3) :
    10004 * cert729Neg c ≤
      5946 * cert729Neg (2 * c) + 13547 * cert729Neg (((2 * c + 1) / 3) % 243 + j * 243) := by
  rw [isSplitNeg_iff] at hs
  let c' : ℕ := 729 - c
  have hc'_lt : c' < 729 := by omega
  have hs' : isSplit c' = true := by rw [isSplit_iff]; omega
  have h_gc : cert729Neg c = cert729 c' := by
    unfold cert729Neg
    rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'_lt]
  have h_g2c : cert729Neg (2 * c) = cert729 (2 * c') := by
    unfold cert729Neg
    rw [← cert729_mod (2 * c')]
    congr 1
    omega
  have hsum_q : (2 * c + 1) / 3 + (2 * c' - 1) / 3 = 486 := by omega
  have hbase_lt : ((2 * c + 1) / 3) % 243 < 243 := Nat.mod_lt _ (by norm_num)
  have hbasePos_lt : ((2 * c' - 1) / 3) % 243 < 243 := Nat.mod_lt _ (by norm_num)
  have hlift_map : ∃ j' < 3,
      (729 - (((2 * c + 1) / 3) % 243 + j * 243) % 729) % 729 =
        ((2 * c' - 1) / 3) % 243 + j' * 243 := by
    have hlt729 : ((2 * c + 1) / 3) % 243 + j * 243 < 729 := by omega
    rw [Nat.mod_eq_of_lt hlt729]
    have hnz : ((2 * c + 1) / 3) % 243 ≠ 0 := by
      have : ((2 * c + 1) / 3) % 3 ≠ 0 := by omega
      omega
    have hpair : ((2 * c + 1) / 3) % 243 + ((2 * c' - 1) / 3) % 243 = 243 := by omega
    refine ⟨2 - j, by omega, ?_⟩
    omega
  obtain ⟨j', hj', hmap⟩ := hlift_map
  have h_go : cert729Neg (((2 * c + 1) / 3) % 243 + j * 243) =
      cert729 (((2 * c' - 1) / 3) % 243 + j' * 243) := by
    unfold cert729Neg
    rw [hmap]
  have hpos_ineq := cert729_split_ineq hc'_lt hs' hj'
  rw [h_gc, h_g2c, h_go]
  -- 10010 * g ≤ 5946 * g2 + 13554 * go ⇒ 10004 * g ≤ 5946 * g2 + 13547 * go
  -- since 13554 * 10004 = 135,594,216 ≤ 135,605,470 = 13547 * 10010.
  omega

theorem cert729Neg_nonsplit_ineq {c : ℕ} (hc : c < 729) (h3 : c % 3 ≠ 0)
    (hs : isSplitNeg c = false) :
    10004 * cert729Neg c ≤ 5946 * cert729Neg (2 * c) := by
  let c' : ℕ := 729 - c
  have hc'_lt : c' < 729 := by omega
  have h3' : c' % 3 ≠ 0 := by omega
  have hs' : isSplit c' = false := by
    cases h : isSplit c' with
    | false => rfl
    | true =>
      rw [isSplit_iff] at h
      have : isSplitNeg c = true := by rw [isSplitNeg_iff]; omega
      rw [this] at hs; cases hs
  have h_gc : cert729Neg c = cert729 c' := by
    unfold cert729Neg
    rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'_lt]
  have h_g2c : cert729Neg (2 * c) = cert729 (2 * c') := by
    unfold cert729Neg
    rw [← cert729_mod (2 * c')]
    congr 1
    omega
  have hpos_ineq := cert729_nonsplit_ineq hc'_lt h3' hs'
  rw [h_gc, h_g2c]
  omega

private theorem ao_neg_three_quarters_le :
    (13547 : ℝ) / 10000 ≤ ((3000 : ℝ) / 2001) ^ ((3 : ℝ) / 4) := by
  have hpow :
      ((13547 : ℝ) / 10000) ^ (4 : ℕ) ≤ (((3000 : ℝ) / 2001) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast (((3000 : ℝ) / 2001) ^ ((3 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3000 / 2001)]
    have hexp : ((3 : ℝ) / 4) * (4 : ℕ) = (3 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  have h2 : (0 : ℝ) ≤ ((3000 : ℝ) / 2001) ^ ((3 : ℝ) / 4) := by positivity
  by_contra hlt
  push Not at hlt
  have hlt4 : (((3000 : ℝ) / 2001) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) <
      ((13547 : ℝ) / 10000) ^ (4 : ℕ) := pow_lt_pow_left₀ hlt h2 (by norm_num)
  linarith

/-! ## Child-closed linear-to-nonlinear resistance transfer on `[1000, ∞)` -/

theorem wiredResistanceNeg_three_eighths_of_high_backward {r₀ : ℕ}
    (hr : 0 < r₀) (h3 : r₀ % 3 ≠ 0)
    (hhigh : ∀ v k : ℕ, shortcutNeg^[k] v = r₀ → 1000 ≤ v) :
    ∃ C_max : ℝ, 0 < C_max ∧
      ∀ N : ℕ, wiredResistanceNeg (3 / 8) r₀ N ≤ C_max * (r₀ : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by
  let g : ℕ → ℝ := fun x => (cert729Neg x : ℝ)
  let ae : ℝ := 5946 / 10000
  let ao : ℝ := 13547 / 10000
  let lam : ℝ := 10004 / 10000
  have hae_pos : 0 < ae := by norm_num [ae]
  have hao_pos : 0 < ao := by norm_num [ao]
  have hlam : 1 < lam := by norm_num [lam]
  have hg_pos_all : ∀ x : ℕ, x % 3 ≠ 0 → 0 < g x := by
    intro x hx
    dsimp only [g]
    rw [← cert729Neg_mod]
    have hlt : x % 729 < 729 := Nat.mod_lt x (by norm_num)
    have hx3 : (x % 729) % 3 ≠ 0 := by
      have := Nat.mod_mod_of_dvd x (by decide : 3 ∣ 729); omega
    exact_mod_cast cert729Neg_pos hlt hx3
  let active : Finset ℕ := (Finset.range 729).filter (fun c => c % 3 ≠ 0)
  have hactive_ne : active.Nonempty := ⟨1, by simp [active]⟩
  obtain ⟨c_min, hc_min_mem, hc_min⟩ := active.exists_min_image g hactive_ne
  obtain ⟨c_max, hc_max_mem, hc_max⟩ := active.exists_max_image g hactive_ne
  let g_min : ℝ := g c_min
  let g_max : ℝ := g c_max
  have hg_min_pos : 0 < g_min := hg_pos_all c_min (Finset.mem_filter.mp hc_min_mem).2
  have hg_max_pos : 0 < g_max := hg_pos_all c_max (Finset.mem_filter.mp hc_max_mem).2
  have hg_min_le : ∀ x : ℕ, x % 3 ≠ 0 → g_min ≤ g x := by
    intro x hx
    have hmem : x % 729 ∈ active := by
      simp only [active, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt x (by norm_num), by
        have := Nat.mod_mod_of_dvd x (by decide : 3 ∣ 729); omega⟩
    have h1 := hc_min (x % 729) hmem
    have hmod : g (x % 729) = g x := by simp [g, cert729Neg_mod]
    rwa [hmod] at h1
  have hg_le_max : ∀ x : ℕ, x % 3 ≠ 0 → g x ≤ g_max := by
    intro x hx
    have hmem : x % 729 ∈ active := by
      simp only [active, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt x (by norm_num), by
        have := Nat.mod_mod_of_dvd x (by decide : 3 ∣ 729); omega⟩
    have h1 := hc_max (x % 729) hmem
    have hmod : g (x % 729) = g x := by simp [g, cert729Neg_mod]
    rwa [hmod] at h1
  let ε : ℝ := min ((lam - 1) / ((ae + ao) * g_max)) (1 / g_max)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le1 : ∀ x : ℕ, x % 3 ≠ 0 → ε * g x ≤ 1 := by
    intro x hx
    have h1 : ε ≤ 1 / g_max := min_le_right _ _
    have h2 := hg_le_max x hx
    have h3' := hg_pos_all x hx
    calc ε * g x ≤ (1 / g_max) * g_max := by nlinarith
      _ = 1 := by field_simp [hg_max_pos.ne']
  have hε_A_le : ∀ A : ℝ, 0 ≤ A → A ≤ (ae + ao) * g_max → ε * A ≤ lam - 1 := by
    intro A hA0 hA
    have h1 : ε ≤ (lam - 1) / ((ae + ao) * g_max) := min_le_left _ _
    have hden : 0 < (ae + ao) * g_max := by positivity
    calc ε * A ≤ ((lam - 1) / ((ae + ao) * g_max)) * ((ae + ao) * g_max) :=
          mul_le_mul h1 hA hA0 (by positivity)
      _ = lam - 1 := by field_simp [hden.ne']
  let U : ℕ → ℝ := fun x => (ε * g x)⁻¹
  have hU_pos : ∀ x : ℕ, x % 3 ≠ 0 → 0 < U x := fun x hx =>
    inv_pos.mpr (mul_pos hε_pos (hg_pos_all x hx))
  have hU_ge1 : ∀ x : ℕ, x % 3 ≠ 0 → 1 ≤ U x := fun x hx =>
    (one_le_inv₀ (mul_pos hε_pos (hg_pos_all x hx))).mpr (hε_le1 x hx)
  let High (m : ℕ) : Prop := ∀ v k : ℕ, shortcutNeg^[k] v = m → 1000 ≤ v
  have hHigh_self : ∀ {m : ℕ}, High m → 1000 ≤ m := fun {m} hm => hm m 0 rfl
  have hHigh_two : ∀ {m : ℕ}, High m → High (2 * m) := by
    intro m hm v k hvk
    exact hm v (k + 1) (by rw [Function.iterate_succ_apply', hvk, shortcutNeg_two_mul])
  have hHigh_odd : ∀ {m : ℕ}, High m → isSplitNeg m = true → High (oddChildNeg m) := by
    intro m hm hs v k hvk
    obtain ⟨_, _, _, hosc, _⟩ := oddChildNeg_spec hs
    exact hm v (k + 1) (by rw [Function.iterate_succ_apply', hvk, hosc])
  have hae_le : ae ≤ (2 : ℝ) ^ (-2 * ((3 : ℝ) / 8)) := by
    simpa [ae, show -2 * ((3 : ℝ) / 8) = -(3 : ℝ) / 4 by ring] using ae_three_quarters_le
  have hao_le : ao ≤ ((3000 : ℝ) / 2001) ^ (2 * ((3 : ℝ) / 8)) := by
    simpa [ao, show 2 * ((3 : ℝ) / 8) = (3 : ℝ) / 4 by ring] using ao_neg_three_quarters_le
  have hmain : ∀ (N m : ℕ), 0 < m → m % 3 ≠ 0 → High m →
      wiredResistanceNeg (3 / 8) m N ≤ U m * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by
    intro N
    induction N with
    | zero =>
      intro m hm h3 _
      unfold wiredResistanceNeg
      have hmp : (0 : ℝ) < (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
      calc (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) = 1 * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := (one_mul _).symm
        _ ≤ U m * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_right (hU_ge1 m h3) hmp.le
    | succ N ih =>
      intro m hm h3 hH
      unfold wiredResistanceNeg
      have hmp : (0 : ℝ) < (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
      have h2_scale : ((2 * m : ℕ) : ℝ) ^ (2 * ((3 : ℝ) / 8)) ≤
          ae⁻¹ * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
        have h2inv : (2 : ℝ) ^ (2 * ((3 : ℝ) / 8)) ≤ ae⁻¹ := by
          have := inv_anti₀ hae_pos hae_le
          rwa [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_mul, neg_neg] at this
        exact mul_le_mul_of_nonneg_right h2inv hmp.le
      have hR2m_le : wiredResistanceNeg (3 / 8) (2 * m) N ≤
          ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by
        calc wiredResistanceNeg (3 / 8) (2 * m) N
            ≤ U (2 * m) * ((2 * m : ℕ) : ℝ) ^ (2 * ((3 : ℝ) / 8)) :=
                ih (2 * m) (by omega) (by omega) (hHigh_two hH)
          _ ≤ U (2 * m) * (ae⁻¹ * (m : ℝ) ^ (2 * ((3 : ℝ) / 8))) :=
                mul_le_mul_of_nonneg_left h2_scale (hU_pos (2 * m) (by omega)).le
          _ = ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by ring
      have hc_lt : m % 729 < 729 := Nat.mod_lt m (by norm_num)
      have hc_mod9 : (m % 729) % 9 = m % 9 := Nat.mod_mod_of_dvd m (by decide)
      have hsplit_eq : isSplitNeg (m % 729) = isSplitNeg m := by simp [isSplitNeg, hc_mod9]
      have h2m_g : g (2 * (m % 729)) = g (2 * m) := by
        dsimp only [g]
        rw [← cert729Neg_mod (2 * (m % 729)), ← cert729Neg_mod (2 * m),
          Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      split_ifs with hs
      · obtain ⟨hop, _, ho3, _, _⟩ := oddChildNeg_spec hs
        have hm1000 : 1000 ≤ m := hHigh_self hH
        have hole : (oddChildNeg m : ℝ) ≤ (2001 / 3000 : ℝ) * (m : ℝ) :=
          oddChildNeg_scale_of_ge_1000 hm1000
        have ho_scale : (oddChildNeg m : ℝ) ^ (2 * ((3 : ℝ) / 8)) ≤
            ao⁻¹ * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by
          have h1 : (oddChildNeg m : ℝ) ^ (2 * ((3 : ℝ) / 8)) ≤
              ((2001 / 3000 : ℝ) * (m : ℝ)) ^ (2 * ((3 : ℝ) / 8)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hole (by norm_num)
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)] at h1
          have h2inv : ((2001 : ℝ) / 3000) ^ (2 * ((3 : ℝ) / 8)) ≤ ao⁻¹ := by
            have := inv_anti₀ hao_pos hao_le
            rwa [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3000 / 2001), inv_div] at this
          exact h1.trans (mul_le_mul_of_nonneg_right h2inv hmp.le)
        have hRo_le : wiredResistanceNeg (3 / 8) (oddChildNeg m) N ≤
            ao⁻¹ * U (oddChildNeg m) * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by
          calc wiredResistanceNeg (3 / 8) (oddChildNeg m) N
              ≤ U (oddChildNeg m) * (oddChildNeg m : ℝ) ^ (2 * ((3 : ℝ) / 8)) :=
                  ih (oddChildNeg m) hop ho3 (hHigh_odd hH hs)
            _ ≤ U (oddChildNeg m) * (ao⁻¹ * (m : ℝ) ^ (2 * ((3 : ℝ) / 8))) :=
                  mul_le_mul_of_nonneg_left ho_scale (hU_pos (oddChildNeg m) ho3).le
            _ = ao⁻¹ * U (oddChildNeg m) * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by ring
        obtain ⟨j, hj, hlift⟩ := oddChildNeg_mod_lift hs
        have ho_g : g (((2 * (m % 729) + 1) / 3) % 243 + j * 243) = g (oddChildNeg m) := by
          dsimp only [g]
          rw [← hlift, cert729Neg_mod]
        have heig_nat := cert729Neg_split_ineq hc_lt (hsplit_eq.trans hs) hj
        have heig : lam * g m ≤ ae * g (2 * m) + ao * g (oddChildNeg m) := by
          have hr_ineq : (10004 : ℝ) * g (m % 729) ≤
              5946 * g (2 * (m % 729)) +
                13547 * g (((2 * (m % 729) + 1) / 3) % 243 + j * 243) := by
            dsimp only [g]
            exact_mod_cast heig_nat
          rw [show g (m % 729) = g m by simp [g, cert729Neg_mod], h2m_g, ho_g] at hr_ineq
          dsimp only [lam, ae, ao]
          linarith
        let A : ℝ := ae * g (2 * m) + ao * g (oddChildNeg m)
        have hA_pos : 0 < A := by
          have := hg_pos_all (2 * m) (by omega); have := hg_pos_all (oddChildNeg m) ho3; positivity
        have hA_le : A ≤ (ae + ao) * g_max := by
          have h1 := hg_le_max (2 * m) (by omega)
          have h2 := hg_le_max (oddChildNeg m) ho3
          dsimp only [A]; nlinarith
        have hεA : 1 + ε * A ≤ lam := by linarith [hε_A_le A hA_pos.le hA_le]
        have hU_step : 1 + (ε * A)⁻¹ ≤ U m := by
          dsimp only [U]
          have hgm : 0 < g m := hg_pos_all m h3
          rw [show (1 : ℝ) + (ε * A)⁻¹ = (ε * A + 1) / (ε * A) by
            field_simp [hε_pos.ne', hA_pos.ne']]
          rw [div_le_iff₀ (mul_pos hε_pos hA_pos), inv_mul_eq_div,
            le_div_iff₀ (mul_pos hε_pos hgm)]
          have h1 : (1 + ε * A) * g m ≤ lam * g m := mul_le_mul_of_nonneg_right hεA hgm.le
          have h2 : (1 + ε * A) * g m ≤ A := h1.trans heig
          have h3' := mul_le_mul_of_nonneg_left h2 hε_pos.le
          linarith
        have hR1p : 0 < wiredResistanceNeg (3 / 8) (2 * m) N :=
          wiredResistanceNeg_pos (3 / 8) (by omega) (by omega) N
        have hR2p : 0 < wiredResistanceNeg (3 / 8) (oddChildNeg m) N :=
          wiredResistanceNeg_pos (3 / 8) hop ho3 N
        have hinv1 : (ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)))⁻¹ ≤
            (wiredResistanceNeg (3 / 8) (2 * m) N)⁻¹ := inv_anti₀ hR1p hR2m_le
        have hinv2 : (ao⁻¹ * U (oddChildNeg m) * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)))⁻¹ ≤
            (wiredResistanceNeg (3 / 8) (oddChildNeg m) N)⁻¹ := inv_anti₀ hR2p hRo_le
        have hsum_eq :
            (ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)))⁻¹ +
            (ao⁻¹ * U (oddChildNeg m) * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)))⁻¹ =
            (ε * A) * ((m : ℝ) ^ (2 * ((3 : ℝ) / 8)))⁻¹ := by
          dsimp only [U, A]
          have h1 : 0 < g (2 * m) := hg_pos_all (2 * m) (by omega)
          have h2 : 0 < g (oddChildNeg m) := hg_pos_all (oddChildNeg m) ho3
          field_simp [hae_pos.ne', hao_pos.ne', hε_pos.ne', h1.ne', h2.ne', hmp.ne']
        have hpar :
            ((wiredResistanceNeg (3 / 8) (2 * m) N)⁻¹ +
              (wiredResistanceNeg (3 / 8) (oddChildNeg m) N)⁻¹)⁻¹ ≤
            (ε * A)⁻¹ * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by
          have hsum_ge :
              (ε * A) * ((m : ℝ) ^ (2 * ((3 : ℝ) / 8)))⁻¹ ≤
              (wiredResistanceNeg (3 / 8) (2 * m) N)⁻¹ +
              (wiredResistanceNeg (3 / 8) (oddChildNeg m) N)⁻¹ := by
            rw [← hsum_eq]; linarith
          have hpos_lhs : 0 < (ε * A) * ((m : ℝ) ^ (2 * ((3 : ℝ) / 8)))⁻¹ := by positivity
          have hinv_par := inv_anti₀ hpos_lhs hsum_ge
          rwa [mul_inv, inv_inv] at hinv_par
        calc
          (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) +
              ((wiredResistanceNeg (3 / 8) (2 * m) N)⁻¹ +
                (wiredResistanceNeg (3 / 8) (oddChildNeg m) N)⁻¹)⁻¹
            ≤ (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) + (ε * A)⁻¹ * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) :=
                add_le_add_right hpar _
          _ = (1 + (ε * A)⁻¹) * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by ring
          _ ≤ U m * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := mul_le_mul_of_nonneg_right hU_step hmp.le
      · have hs_false : isSplitNeg (m % 729) = false := by
          rw [hsplit_eq]
          cases h : isSplitNeg m with
          | false => rfl
          | true => exact (hs h).elim
        have hc3 : (m % 729) % 3 ≠ 0 := by
          have := Nat.mod_mod_of_dvd m (by decide : 3 ∣ 729); omega
        have heig_nat := cert729Neg_nonsplit_ineq hc_lt hc3 hs_false
        have heig : lam * g m ≤ ae * g (2 * m) := by
          have hr_ineq : (10004 : ℝ) * g (m % 729) ≤ 5946 * g (2 * (m % 729)) := by
            dsimp only [g]
            exact_mod_cast heig_nat
          rw [show g (m % 729) = g m by simp [g, cert729Neg_mod], h2m_g] at hr_ineq
          dsimp only [lam, ae]
          linarith
        let A : ℝ := ae * g (2 * m)
        have hA_pos : 0 < A := by have := hg_pos_all (2 * m) (by omega); positivity
        have hA_le : A ≤ (ae + ao) * g_max := by
          have h1 := hg_le_max (2 * m) (by omega)
          dsimp only [A]; nlinarith
        have hεA : 1 + ε * A ≤ lam := by linarith [hε_A_le A hA_pos.le hA_le]
        have hU_step : 1 + ae⁻¹ * U (2 * m) ≤ U m := by
          have heqU : ae⁻¹ * U (2 * m) = (ε * A)⁻¹ := by
            dsimp only [U, A]
            have h1 : 0 < g (2 * m) := hg_pos_all (2 * m) (by omega)
            field_simp [hae_pos.ne', hε_pos.ne', h1.ne']
          rw [heqU]
          dsimp only [U]
          have hgm : 0 < g m := hg_pos_all m h3
          rw [show (1 : ℝ) + (ε * A)⁻¹ = (ε * A + 1) / (ε * A) by
            field_simp [hε_pos.ne', hA_pos.ne']]
          rw [div_le_iff₀ (mul_pos hε_pos hA_pos), inv_mul_eq_div,
            le_div_iff₀ (mul_pos hε_pos hgm)]
          have h1' : (1 + ε * A) * g m ≤ lam * g m := mul_le_mul_of_nonneg_right hεA hgm.le
          have h2' : (1 + ε * A) * g m ≤ A := h1'.trans heig
          have h3' := mul_le_mul_of_nonneg_left h2' hε_pos.le
          linarith
        calc
          (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) + wiredResistanceNeg (3 / 8) (2 * m) N
            ≤ (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) +
                ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) :=
                add_le_add_right hR2m_le _
          _ = (1 + ae⁻¹ * U (2 * m)) * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by ring
          _ ≤ U m * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := mul_le_mul_of_nonneg_right hU_step hmp.le
  refine ⟨(ε * g_min)⁻¹, by positivity, fun N => ?_⟩
  have hU_le : U r₀ ≤ (ε * g_min)⁻¹ :=
    inv_anti₀ (mul_pos hε_pos hg_min_pos)
      (mul_le_mul_of_nonneg_left (hg_min_le r₀ h3) hε_pos.le)
  exact (hmain N r₀ hr h3 hhigh).trans
    (mul_le_mul_of_nonneg_right hU_le (Real.rpow_nonneg (Nat.cast_nonneg r₀) _))

/-! ## Unconditional `3x - 1` Component-Zeta Divergence Theorem -/

/-- **Unconditional `3x - 1` Component-Zeta Divergence (`ζ_{C⁻(n)}(3/4) = ∞`):**
For every positive integer `n`, its `3x - 1` grand-orbit component `NegCollatzComponent n`
satisfies `ζ_{C⁻(n)}(3/4) = ∞` with logarithmic partial-sum growth, proving that Pillar A's
`3/4` threshold is genuinely sign-blind. -/
theorem negCollatz_component_zeta_diverges_three_quarters {n : ℕ} (hn : 0 < n) :
    (∃ r₀ : ℕ, 0 < r₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, ∃ S : Finset ℕ,
      (∀ v ∈ S, v ∈ NegCollatzComponent n ∧ v ≤ 2 ^ M * r₀) ∧
      c * ((M + 1 : ℕ) : ℝ) ≤ ∑ v ∈ S, (v : ℝ) ^ (-(3 : ℝ) / 4)) ∧
    ¬ Summable (fun m : NegCollatzComponent n => (m.1 : ℝ) ^ (-(3 : ℝ) / 4)) := by
  obtain ⟨r₀, hrpos, hr3, hrC, hacyc, hhigh⟩ :=
    exists_high_acyclic_threeFree_root_neg hn 1000
  obtain ⟨C_max, hC_pos, hR_unif⟩ :=
    wiredResistanceNeg_three_eighths_of_high_backward hrpos hr3 hhigh
  have hr_rpow_pos : 0 < (r₀ : ℝ) ^ (2 * ((3 : ℝ) / 8)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hrpos) _
  have hres :=
    not_summable_neg_of_uniform_resistance_bound (n := n) (r₀ := r₀) (s := 3 / 8)
      (C₀ := C_max * (r₀ : ℝ) ^ (2 * ((3 : ℝ) / 8)))
      hrpos hr3 hrC hacyc (mul_pos hC_pos hr_rpow_pos) hR_unif
  have hexp : -2 * ((3 : ℝ) / 8) = -(3 : ℝ) / 4 := by ring
  rw [hexp] at hres
  exact ⟨⟨r₀, hrpos, hres.1⟩, hres.2⟩

/-! ## Explicit non-unit cycle component controls (`C⁻(5)` and `C⁻(17)`) -/

private theorem stepNeg_iter_one_mem (k : ℕ) : stepNeg^[k] 1 ∈ ({1, 2} : Finset ℕ) := by
  have hcl : ∀ x ∈ ({1, 2} : Finset ℕ), stepNeg x ∈ ({1, 2} : Finset ℕ) := by decide
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hcl _ ih

private theorem stepNeg_iter_five_mem (k : ℕ) :
    stepNeg^[k] 5 ∈ ({5, 14, 7, 20, 10} : Finset ℕ) := by
  have hcl : ∀ x ∈ ({5, 14, 7, 20, 10} : Finset ℕ),
      stepNeg x ∈ ({5, 14, 7, 20, 10} : Finset ℕ) := by decide
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hcl _ ih

private theorem stepNeg_iter_seventeen_mem (k : ℕ) :
    stepNeg^[k] 17 ∈
      ({17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34} :
        Finset ℕ) := by
  have hcl :
      ∀ x ∈ ({17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34} :
        Finset ℕ),
      stepNeg x ∈ ({17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34} :
        Finset ℕ) := by decide
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hcl _ ih

/-- Explicit sign-blindness separation control: `5` lies in the non-unit `{5, 14, 7, 20, 10}`
cycle component and never reaches `C⁻(1)`. -/
theorem negCollatz_five_not_in_one_component : 5 ∉ NegCollatzComponent 1 := by
  intro ⟨_, i, j, hij⟩
  have h5 := stepNeg_iter_five_mem i
  have h1 := stepNeg_iter_one_mem j
  rw [hij] at h5
  have hdisj : Disjoint ({5, 14, 7, 20, 10} : Finset ℕ) ({1, 2} : Finset ℕ) := by decide
  exact Finset.disjoint_left.mp hdisj h5 h1

/-- Explicit sign-blindness separation control: `17` lies in the 18-state non-unit cycle
component and never reaches `C⁻(1)`. -/
theorem negCollatz_seventeen_not_in_one_component : 17 ∉ NegCollatzComponent 1 := by
  intro ⟨_, i, j, hij⟩
  have h17 := stepNeg_iter_seventeen_mem i
  have h1 := stepNeg_iter_one_mem j
  rw [hij] at h17
  have hdisj :
      Disjoint
        ({17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34} : Finset ℕ)
        ({1, 2} : Finset ℕ) := by decide
  exact Finset.disjoint_left.mp hdisj h17 h1

/-- `ζ_{C⁻(5)}(3/4) = ∞` on a component provably disjoint from `C⁻(1)`. -/
theorem negCollatz_five_zeta_diverges :
    5 ∉ NegCollatzComponent 1 ∧
    ¬ Summable (fun m : NegCollatzComponent 5 => (m.1 : ℝ) ^ (-(3 : ℝ) / 4)) :=
  ⟨negCollatz_five_not_in_one_component,
    (negCollatz_component_zeta_diverges_three_quarters (n := 5) (by norm_num)).2⟩

/-- `ζ_{C⁻(17)}(3/4) = ∞` on a component provably disjoint from `C⁻(1)`. -/
theorem negCollatz_seventeen_zeta_diverges :
    17 ∉ NegCollatzComponent 1 ∧
    ¬ Summable (fun m : NegCollatzComponent 17 => (m.1 : ℝ) ^ (-(3 : ℝ) / 4)) :=
  ⟨negCollatz_seventeen_not_in_one_component,
    (negCollatz_component_zeta_diverges_three_quarters (n := 17) (by norm_num)).2⟩

end Langlands.NegCollatzZeta
