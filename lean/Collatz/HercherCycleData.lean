import Collatz.HercherRunFromShortcut
import Collatz.HercherChainStep
import Collatz.HercherMerge

/-!
# Cycle data, and `Corollary26Premises` as a theorem

Every earlier module in this chain states its results over corridors or abstract
sequences, so `Collatz.HercherCorollary26.Corollary26Premises` could be
*consumed* but never *constructed*. This module supplies the missing framing.

`CycleData` collects the primitive facts about a hypothetical nontrivial cycle:
its local minima `N i`, the o-run and e-run lengths `k i` and `l i`, the
cofactors `tt i` putting each minimum in corridor form `N i + 1 = 2^(k i)·tt i`,
the successor relation `N (i+1) = C^(k i + l i)(N i)`, and the verified height.

Two of those deserve comment.

* `verified` is Bařina's computation: no positive integer at or below `X₀`
  reaches the hypothetical cycle, because every such integer is known to reach
  the trivial one. It is an **imported published finite computation**, stated
  here as a field rather than proved, and it is the input record `4d657976`
  named as the one this repository cannot supply.
* `Reaches` is left abstract, with only the two transport properties the
  argument uses. Nothing here constructs a cycle or claims one exists; every
  result is an implication from `CycleData`.

Nothing in this module bears on the Collatz conjecture, on cycle exclusion, or
on branch 3a. `CycleData` may well be uninhabited -- that is exactly what the
Collatz conjecture asserts -- and every theorem below is vacuous in that case.
-/

namespace Collatz.HercherCycleData

open Collatz Collatz.HercherRunBounds Collatz.HercherRunFromShortcut

/-- The primitive data of a hypothetical nontrivial cycle, in the coordinates
Hercher's Section 3 uses. -/
structure CycleData (X₀ : ℝ) (Reaches : ℕ → Prop) where
  /-- The local minima, in order. -/
  N : ℕ → ℕ
  /-- `k i` is the number of consecutive o-steps after `N i`. -/
  k : ℕ → ℕ
  /-- `l i` is the number of consecutive e-steps after those. -/
  l : ℕ → ℕ
  /-- The odd cofactor putting `N i` in corridor form. -/
  tt : ℕ → ℕ
  k_pos : ∀ i, 1 ≤ k i
  l_pos : ∀ i, 1 ≤ l i
  t_pos : ∀ i, 0 < tt i
  /-- `N i + 1 = 2^(k i)·tt i`: Lemma 12 in corridor form. -/
  corridor : ∀ i, N i + 1 = 2 ^ k i * tt i
  /-- The next local minimum is reached after the o-run and the e-run. -/
  succ : ∀ i, N (i + 1) = shortcutStep^[k i + l i] (N i)
  /-- The verified height is at least `1`. -/
  hX1 : (1 : ℝ) ≤ X₀
  /-- Every minimum is on the cycle. -/
  minima_reach : ∀ i, Reaches (N i)
  /-- Reaching is preserved forwards along the orbit. -/
  reaches_iterate : ∀ m j, Reaches m → Reaches (shortcutStep^[j] m)
  /-- If some iterate reaches the cycle, so does the starting point. -/
  reaches_of_iterate : ∀ m j, Reaches (shortcutStep^[j] m) → Reaches m
  /-- **Bařina.** No positive integer at or below the verified height reaches
  the hypothetical cycle. An imported published computation, not proved here. -/
  verified : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ X₀ → ¬ Reaches m
  /-- The o-run is *exactly* `k i` steps, so the cofactor is odd. -/
  tt_odd : ∀ i, Odd (tt i)
  /-- The e-run after the o-run is at least `l i` steps. -/
  erun : ∀ i, 2 ^ l i ∣ shortcutStep^[k i] (N i)
  /-- The verified height is an integer, as every verification bound is. Needed
  only where Hercher uses `n'_i ≥ X₀ + 1` rather than `n'_i > X₀`. -/
  X₀nat : ℕ
  hX₀ : X₀ = (X₀nat : ℝ)

variable {X₀ : ℝ} {Reaches : ℕ → Prop} (D : CycleData X₀ Reaches)

/-- The `i`-th minimum as a real. -/
noncomputable def n (i : ℕ) : ℝ := (D.N i : ℝ)

/-- Hercher's `T(n_i)`: the sum of reciprocals along the o-run. -/
noncomputable def T (i : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (D.k i), 1 / ((shortcutStep^[t] (D.N i) : ℕ) : ℝ)

/-- Each minimum is positive: `N i + 1 = 2^(k i)·tt i ≥ 2`. -/
theorem N_pos (i : ℕ) : 0 < D.N i := by
  have hc := D.corridor i
  have h2 : 2 ≤ 2 ^ D.k i * D.tt i := by
    have hk : 2 ^ 1 ≤ 2 ^ D.k i := Nat.pow_le_pow_right (by norm_num) (D.k_pos i)
    calc 2 = 2 ^ 1 * 1 := by norm_num
      _ ≤ 2 ^ D.k i * D.tt i := Nat.mul_le_mul (by simpa using hk) (D.t_pos i)
  omega

/-- `N i` in corridor shape, ready for `runGrowth_corridor`. -/
theorem N_eq (i : ℕ) : D.N i = 2 ^ D.k i * D.tt i - 1 := by
  have := D.corridor i
  omega

/-- The verified height is positive. -/
theorem hX (D : CycleData X₀ Reaches) : (0 : ℝ) < X₀ :=
  lt_of_lt_of_le zero_lt_one D.hX1

/-- **`Corollary26Premises.hn`.** -/
theorem hn (i : ℕ) : X₀ < n D i := by
  by_cases h : X₀ < n D i
  · exact h
  · exact absurd (D.minima_reach i) (D.verified (D.N i) (N_pos D i) (not_lt.mp h))

/-- The o-run out of each minimum satisfies `RunGrowth`. -/
theorem runGrowth (i : ℕ) :
    RunGrowth (n D i) (fun j => ((shortcutStep^[j] (D.N i) : ℕ) : ℝ)) (D.k i) := by
  have h := runGrowth_corridor (m := D.k i) (t := D.tt i) (D.t_pos i) (D.k_pos i)
  simpa [n, N_eq D i] using h

/-- **`Corollary26Premises.small_k`.** -/
theorem small_k (i : ℕ) (hk : D.k i ≤ 2) : T D i < 5 / 3 * (1 / n D i) :=
  sum_inv_lt_five_thirds (runGrowth D i) hk

/-- The `T` half of `merge_k3` and `chain_k3`. -/
theorem nineteen_ninths (i : ℕ) (hk : D.k i = 3) :
    T D i < 19 / 9 * (1 / n D i) :=
  sum_inv_lt_nineteen_ninths (runGrowth D i) (le_of_eq hk)

/-- **Remark 24** at each minimum. -/
theorem remark24 (i : ℕ) : T D i < 3 * (1 / n D i) :=
  sum_inv_lt_three (runGrowth D i)

/-- **Remark 24 against the verified height**, which is the `hone` argument of
`Collatz.HercherCorollary26.sum_lt_of_premises`. -/
theorem remark24_height (i : ℕ) : T D i < 3 * (1 / X₀) := by
  have h1 := remark24 D i
  have h2 : 1 / n D i < 1 / X₀ := one_div_lt_one_div_of_lt (hX D) (hn D i)
  linarith


/-! ## The merge-based lower bound

`long_l` needs `2·X₀ < n i`. Hercher gets it from Lemma 23: with `ℓ_i ≥ 2` the
trajectory of `n'_i = (N i − 1)/2` merges into the cycle, so `n'_i` cannot be at
or below the verified height, and `N i = 2·n'_i + 1`. -/

/-- The local maximum in closed form: `C^(k i)(N i) = 3^(k i)·tt i − 1`. -/
theorem peak_eq (i : ℕ) :
    shortcutStep^[D.k i] (D.N i) = 3 ^ D.k i * D.tt i - 1 := by
  rw [N_eq D i, shortcutStep_iterate_two_pow_mul_sub_one _ _ _ (D.t_pos i) le_rfl]
  simp

/-- With `ℓ_i ≥ 2` the cofactor's predecessor multiple is `3 (mod 4)`, which is
the hypothesis `Collatz.HercherMerge.merge_identity` consumes. -/
theorem cofactor_mod_four (i : ℕ) (hl : 2 ≤ D.l i) :
    ∃ v, 3 ^ (D.k i - 1) * D.tt i = 4 * v + 3 := by
  have h3odd : Odd (3 ^ (D.k i - 1)) := Odd.pow (by decide)
  have hodd : Odd (3 ^ (D.k i - 1) * D.tt i) := h3odd.mul (D.tt_odd i)
  have hu_odd : 3 ^ (D.k i - 1) * D.tt i % 2 = 1 := Nat.odd_iff.mp hodd
  have hk := D.k_pos i
  have h3u : 3 ^ D.k i * D.tt i = 3 * (3 ^ (D.k i - 1) * D.tt i) := by
    rw [← mul_assoc, ← pow_succ']
    congr 2
    omega
  have hpeak := D.erun i
  rw [peak_eq D i, h3u] at hpeak
  have hdvd : (2 : ℕ) ^ 2 ∣ 2 ^ D.l i := pow_dvd_pow 2 hl
  have h4 : (4 : ℕ) ∣ 3 * (3 ^ (D.k i - 1) * D.tt i) - 1 :=
    dvd_trans (by simpa using hdvd) hpeak
  obtain ⟨c, hc⟩ := h4
  exact ⟨(3 ^ (D.k i - 1) * D.tt i) / 4, by omega⟩

/-- `N i = 2·n' + 1` where `n' = 2^(k i − 1)·tt i − 1` is Hercher's `n'_i`. -/
theorem N_eq_two_mul_pred (i : ℕ) :
    D.N i = 2 * (2 ^ (D.k i - 1) * D.tt i - 1) + 1 := by
  have hc := D.corridor i
  have hk := D.k_pos i
  have ht := D.t_pos i
  set q : ℕ := 2 ^ (D.k i - 1) * D.tt i with hq
  have hp : (2 : ℕ) ^ D.k i * D.tt i = 2 * q := by
    rw [hq, ← mul_assoc, ← pow_succ']
    congr 2
    omega
  have hpos : 0 < q := by rw [hq]; positivity
  rw [hp] at hc
  omega

/-- **The merge lower bound.** With `ℓ_i ≥ 2`, the minimum exceeds twice the
verified height. -/
theorem two_height_le (i : ℕ) (hl : 2 ≤ D.l i) : 2 * X₀ + 3 ≤ n D i := by
  obtain ⟨v, hv⟩ := cofactor_mod_four D i hl
  set p : ℕ := 2 ^ (D.k i - 1) * D.tt i - 1 with hp
  have hmerge : shortcutStep^[D.k i + 2] (2 ^ D.k i * D.tt i - 1)
      = shortcutStep^[D.k i + 1] p :=
    Collatz.HercherMerge.merge_identity (D.k_pos i) (D.t_pos i) hv
  rw [← N_eq D i] at hmerge
  -- the merged point reaches the cycle, hence so does `p`
  have hreach : Reaches (shortcutStep^[D.k i + 1] p) := by
    rw [← hmerge]
    exact D.reaches_iterate (D.N i) (D.k i + 2) (D.minima_reach i)
  have hp_reach : Reaches p := D.reaches_of_iterate p (D.k i + 1) hreach
  have hp_pos : 0 < p := by
    have h1 : X₀ < n D i := hn D i
    have h2 : (1 : ℝ) < (D.N i : ℝ) := lt_of_le_of_lt D.hX1 h1
    have h3 : 1 < D.N i := by exact_mod_cast h2
    have hNe : D.N i = 2 * p + 1 := N_eq_two_mul_pred D i
    omega
  have hlt : X₀ < (p : ℝ) := by
    by_cases hcon : X₀ < (p : ℝ)
    · exact hcon
    · exact absurd hp_reach (D.verified p hp_pos (not_lt.mp hcon))
  -- integrality: the height is an integer, so `X₀ < p` gives `X₀ + 1 ≤ p`
  have hnat : D.X₀nat < p := by
    have : ((D.X₀nat : ℕ) : ℝ) < (p : ℝ) := by rw [← D.hX₀]; exact hlt
    exact_mod_cast this
  have hle : X₀ + 1 ≤ (p : ℝ) := by
    have : ((D.X₀nat + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat
    push_cast at this
    rw [D.hX₀]
    linarith
  have hNe : D.N i = 2 * p + 1 := N_eq_two_mul_pred D i
  have hform : n D i = 2 * (p : ℝ) + 1 := by
    unfold n
    rw [hNe]
    push_cast
    ring
  rw [hform]
  linarith

/-- The strict form, which is all `long_l` needs. -/
theorem two_height_lt (i : ℕ) (hl : 2 ≤ D.l i) : 2 * X₀ < n D i := by
  have := two_height_le D i hl
  linarith

/-- **`Corollary26Premises.long_l`.** -/
theorem long_l (i : ℕ) (hl : 2 ≤ D.l i) : T D i < 3 / 2 * (1 / X₀) :=
  Collatz.HercherMerge.long_l_of_lower_bound (hX D) (two_height_lt D i hl) (remark24 D i)


/-! ## The `ℓ_i = 1` successor, and the pair bound -/

/-- With `ℓ_i = 1` the next minimum is `(3^(k i)·tt i − 1)/2`. -/
theorem succ_eq_of_l_one (i : ℕ) (hl : D.l i = 1) :
    2 * D.N (i + 1) = 3 ^ D.k i * D.tt i - 1 := by
  have hs := D.succ i
  rw [hl] at hs
  have hpeak := peak_eq D i
  have h3odd : Odd (3 ^ D.k i * D.tt i) := (Odd.pow (by decide)).mul (D.tt_odd i)
  have ht := D.t_pos i
  have hpos : 0 < 3 ^ D.k i * D.tt i := by positivity
  have heven : Even (3 ^ D.k i * D.tt i - 1) := by
    rcases h3odd with ⟨c, hc⟩
    exact ⟨c, by omega⟩
  have : shortcutStep^[D.k i + 1] (D.N i) = (3 ^ D.k i * D.tt i - 1) / 2 := by
    rw [Function.iterate_succ_apply', hpeak, shortcutStep_of_even heven]
  rw [hs, this]
  rcases heven with ⟨c, hc⟩
  omega

/-- With `ℓ_i = 1`, the successor dominates `(3/2)^{k_i}·n_i / 2`. -/
theorem two_succ_gt (i : ℕ) (hl : D.l i = 1) :
    (3 / 2 : ℝ) ^ D.k i * n D i < 2 * n D (i + 1) := by
  have hk := D.k_pos i
  have hsucc := succ_eq_of_l_one D i hl
  have ht := D.t_pos i
  have hpos0 : 0 < 3 ^ D.k i * D.tt i := by positivity
  have hone : 1 ≤ 3 ^ D.k i * D.tt i := hpos0
  have hA : ((2 ^ D.k i * D.tt i : ℕ) : ℝ) = n D i + 1 := by
    unfold n
    have := D.corridor i
    exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) this.symm
  have hB : ((3 ^ D.k i * D.tt i : ℕ) : ℝ)
      = (3 / 2 : ℝ) ^ D.k i * ((2 ^ D.k i * D.tt i : ℕ) : ℝ) := by
    push_cast
    rw [div_pow]
    field_simp
  have hcast : 2 * n D (i + 1) = ((3 ^ D.k i * D.tt i : ℕ) : ℝ) - 1 := by
    unfold n
    have h1 : ((2 * D.N (i + 1) : ℕ) : ℝ) = ((3 ^ D.k i * D.tt i - 1 : ℕ) : ℝ) :=
      congrArg (fun m : ℕ => (m : ℝ)) hsucc
    have h2 : ((3 ^ D.k i * D.tt i - 1 : ℕ) : ℝ)
        = ((3 ^ D.k i * D.tt i : ℕ) : ℝ) - 1 := by
      have := Nat.cast_sub (R := ℝ) hone
      simpa using this
    push_cast at h1
    rw [h2] at h1
    linarith
  have hg1 : (1 : ℝ) < (3 / 2 : ℝ) ^ D.k i :=
    Collatz.HercherRunFromShortcut.one_lt_three_halves_pow hk
  rw [hcast, hB, hA]
  nlinarith [hg1]

/-- **The pair bound.** With `ℓ_i = 1`, Hercher's displayed chain in the proof of
Lemma 25 gives `T(n_i) + T(n_{i+1}) < (1/n_i)(3 + 3(2/3)^{k_i})`. -/
theorem pair_bound (i : ℕ) (hl : D.l i = 1) :
    T D i + T D (i + 1) < (1 / n D i) * (3 + 3 * (2 / 3 : ℝ) ^ D.k i) := by
  have hk := D.k_pos i
  have hni : (0 : ℝ) < n D i := lt_trans (hX D) (hn D i)
  have hnn : (0 : ℝ) < n D (i + 1) := lt_trans (hX D) (hn D (i + 1))
  have hgh : (3 / 2 : ℝ) ^ D.k i * (2 / 3 : ℝ) ^ D.k i = 1 := by
    rw [← mul_pow]
    norm_num
  have hhpos : (0 : ℝ) < (2 / 3 : ℝ) ^ D.k i := by positivity
  have hT1 : T D i ≤ (1 / n D i) * (3 - 3 * (2 / 3 : ℝ) ^ D.k i) :=
    sum_inv_le (runGrowth D i)
  have hT2 : T D (i + 1) < 3 * (1 / n D (i + 1)) := remark24 D (i + 1)
  have hbig := two_succ_gt D i hl
  have hkey : 3 * n D i < 6 * (2 / 3 : ℝ) ^ D.k i * n D (i + 1) := by
    nlinarith [hbig, hgh, hhpos, hni, hnn]
  have ha : (1 / n D i) * n D i = 1 := by field_simp
  have hb : (1 / n D (i + 1)) * n D (i + 1) = 1 := by field_simp
  have hapos : (0 : ℝ) < 1 / n D i := one_div_pos.mpr hni
  have hbpos : (0 : ℝ) < 1 / n D (i + 1) := one_div_pos.mpr hnn
  have hstep : 3 * (1 / n D (i + 1)) < (1 / n D i) * (6 * (2 / 3 : ℝ) ^ D.k i) := by
    nlinarith [hkey, ha, hb, hapos, hbpos, mul_pos hapos hbpos, hhpos]
  nlinarith [hT1, hT2, hstep]


/-! ## The `k_i = 3` fields, and the constructor -/

/-- The `(27/16)` growth half of `Corollary26Premises.chain_k3`. -/
theorem chain_growth (i : ℕ) (hk : D.k i = 3) (hl : D.l i = 1) :
    (27 / 16 : ℝ) * n D i < n D (i + 1) := by
  obtain ⟨c, hc⟩ := D.tt_odd i
  have hsucc := succ_eq_of_l_one D i hl
  rw [hk] at hsucc
  have hcor := D.corridor i
  rw [hk] at hcor
  have ht := D.t_pos i
  have hpos0 : 0 < 3 ^ 3 * D.tt i := by positivity
  have hnat : 2 * D.N (i + 1) + 1 = 3 ^ 3 * D.tt i := by omega
  have hni : ((D.N i : ℤ)) + 1 = 2 ^ 3 * (D.tt i : ℤ) := by exact_mod_cast hcor
  have hnn : 2 * ((D.N (i + 1) : ℤ)) = 3 ^ 3 * (D.tt i : ℤ) - 1 := by
    have hc2 : ((2 * D.N (i + 1) + 1 : ℕ) : ℤ) = ((3 ^ 3 * D.tt i : ℕ) : ℤ) :=
      congrArg (fun m : ℕ => (m : ℤ)) hnat
    push_cast at hc2
    linarith
  have htc : ((D.tt i : ℤ)) = 2 * (c : ℤ) + 1 := by exact_mod_cast hc
  have := Collatz.HercherChainStep.chain_k3_growth htc hni hnn
  unfold n
  push_cast at this ⊢
  linarith

/-- The `(32/27)·X₀` half of `Corollary26Premises.merge_k3`. -/
theorem merge_height (i : ℕ) (hk : D.k i = 3) (hl : D.l i = 1)
    (hlp : 2 ≤ D.l (i + 1)) : (32 / 27 : ℝ) * X₀ < n D i := by
  obtain ⟨c, hc⟩ := D.tt_odd i
  have hsucc := succ_eq_of_l_one D i hl
  rw [hk] at hsucc
  have hcor := D.corridor i
  rw [hk] at hcor
  have ht := D.t_pos i
  have hpos0 : 0 < 3 ^ 3 * D.tt i := by positivity
  have hnat : 2 * D.N (i + 1) + 1 = 3 ^ 3 * D.tt i := by omega
  have hni : ((D.N i : ℤ)) + 1 = 2 ^ 3 * (D.tt i : ℤ) := by exact_mod_cast hcor
  have hnn : 2 * ((D.N (i + 1) : ℤ)) = 3 ^ 3 * (D.tt i : ℤ) - 1 := by
    have hc2 : ((2 * D.N (i + 1) + 1 : ℕ) : ℤ) = ((3 ^ 3 * D.tt i : ℕ) : ℤ) :=
      congrArg (fun m : ℕ => (m : ℤ)) hnat
    push_cast at hc2
    linarith
  have htc : ((D.tt i : ℤ)) = 2 * (c : ℤ) + 1 := by exact_mod_cast hc
  obtain ⟨hforms, hformn, -⟩ := Collatz.HercherChainStep.chain_identity htc hni hnn
  have hbound := two_height_le D (i + 1) hlp
  have hNi : n D i = 16 * (c : ℝ) + 7 := by
    unfold n
    have : ((D.N i : ℤ)) = 16 * (c : ℤ) + 7 := hforms
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  have hNn : n D (i + 1) = 27 * (c : ℝ) + 13 := by
    unfold n
    have : ((D.N (i + 1) : ℤ)) = 27 * (c : ℤ) + 13 := hformn
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [hNn] at hbound
  rw [hNi]
  linarith

/-- **`Corollary26Premises`, constructed.** Every field is a theorem about the
cycle data rather than an assumption. -/
theorem premises :
    Collatz.HercherCorollary26.Corollary26Premises X₀ (n D) (T D) D.k D.l where
  hX := hX D
  hn := hn D
  hl := D.l_pos
  small_k := small_k D
  long_l := long_l D
  pair_l1_k4 := fun i hl _ => pair_bound D i hl
  merge_k3 := fun i hk hl hlp => ⟨merge_height D i hk hl hlp, nineteen_ninths D i hk⟩
  chain_k3 := fun i hk hl _ => ⟨nineteen_ninths D i hk, chain_growth D i hk hl⟩
  next_small_k := fun i hkp => small_k D (i + 1) hkp
  next_big_k := fun i hlp hkp => by
    have hpair := pair_bound D (i + 1) hlp
    have hpow : (2 / 3 : ℝ) ^ D.k (i + 1) ≤ 8 / 27 :=
      Collatz.HercherRunBounds.two_thirds_pow_le_of_three_le hkp
    have hinv : (0 : ℝ) < 1 / n D (i + 1) :=
      one_div_pos.mpr (lt_trans (hX D) (hn D (i + 1)))
    nlinarith [hpair, hpow, hinv]

/-! ## The e-run is exact, not merely long enough

`erun` states only that `2^(l i)` divides the local maximum -- that the e-run is
*at least* `l i` steps -- while Hercher's `Definition_k_i` says it is exactly
`l i`.  The weaker field is the safe direction for a hypothesis, but it is not
in fact weaker: `corridor` at `i + 1` forces the next minimum to be odd, which
pins the e-run's length exactly.  So the structure transcribes the definition
rather than relaxing it. -/

/-- `j` shortcut steps starting from `2^j·w` land on `w`. -/
theorem iterate_halve (w : ℕ) : ∀ j, shortcutStep^[j] (2 ^ j * w) = w := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply]
      have heven : Even (2 ^ (j + 1) * w) := by
        refine ⟨2 ^ j * w, ?_⟩
        rw [pow_succ]
        ring
      rw [shortcutStep_of_even heven]
      have hhalf : 2 ^ (j + 1) * w / 2 = 2 ^ j * w := by
        have hsplit : 2 ^ (j + 1) * w = 2 * (2 ^ j * w) := by
          rw [pow_succ]; ring
        rw [hsplit, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      rw [hhalf]
      exact ih

/-- **Every local minimum after the first is odd**, which is Hercher's
`C^(k_i+ℓ_i)(n_i)` being odd in `Definition_k_i`.  It follows from `corridor`
and `k_pos` at `i + 1` alone. -/
theorem succ_odd (i : ℕ) : Odd (D.N (i + 1)) := by
  have hc := D.corridor (i + 1)
  have hk := D.k_pos (i + 1)
  have ht := D.t_pos (i + 1)
  set q : ℕ := 2 ^ (D.k (i + 1) - 1) * D.tt (i + 1) with hq
  have hp : (2 : ℕ) ^ D.k (i + 1) * D.tt (i + 1) = 2 * q := by
    rw [hq, ← mul_assoc, ← pow_succ']
    congr 2
    omega
  rw [hp] at hc
  refine Nat.odd_iff.mpr ?_
  omega

/-- **The e-run is exactly `l i` steps.**  Hercher's `Definition_k_i` says
`C^(k_i)(n_i), …, C^(k_i+ℓ_i-1)(n_i)` are all even and `C^(k_i+ℓ_i)(n_i)` is
odd; `erun` records only the first half, and this recovers the second. -/
theorem erun_exact (i : ℕ) :
    ¬ (2 : ℕ) ^ (D.l i + 1) ∣ shortcutStep^[D.k i] (D.N i) := by
  rintro ⟨w, hw⟩
  have hsplit : shortcutStep^[D.k i + D.l i] (D.N i)
      = shortcutStep^[D.l i] (shortcutStep^[D.k i] (D.N i)) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  have hval : shortcutStep^[D.l i] (shortcutStep^[D.k i] (D.N i)) = 2 * w := by
    rw [hw]
    have : (2 : ℕ) ^ (D.l i + 1) * w = 2 ^ D.l i * (2 * w) := by
      rw [pow_succ]
      ring
    rw [this]
    exact iterate_halve (2 * w) (D.l i)
  have hodd := succ_odd D i
  rw [D.succ i, hsplit, hval] at hodd
  have := Nat.odd_iff.mp hodd
  omega

/-! ## Lemma 25, and the discharge of `htwo` -/

/-- **Hercher's Lemma 25** (`Lemma_T-Abschaetzung`) for an actual cycle: at every
index either the single term is below `(35/18)·(1/X₀)`, or the consecutive pair
is below twice that.

The case split is exactly his, and each leaf is a theorem already proved above:

* `ℓ_i ≥ 2` is the merger, giving `n_i > 2X₀` and so `T(n_i) < (3/2)(1/X₀)`;
* `ℓ_i = 1`, `k_i ≤ 2` is the short-run estimate `T(n_i) < (5/3)(1/n_i)`;
* `ℓ_i = 1`, `k_i ≥ 3` is the pair bound `(1/n_i)(3 + 3(2/3)^{k_i})` together
  with `(2/3)^{k_i} ≤ 8/27`, which is `35/9 = 2·(35/18)` exactly.

No amortization is involved: the first two leaves land in the left disjunct and
the third in the right. -/
theorem lemma25 (i : ℕ) :
    T D i < 35 / 18 * (1 / X₀) ∨
      T D i + T D (i + 1) < 2 * (35 / 18) * (1 / X₀) := by
  have hXinv : (0 : ℝ) < 1 / X₀ := one_div_pos.mpr (hX D)
  have hlt : 1 / n D i < 1 / X₀ := one_div_lt_one_div_of_lt (hX D) (hn D i)
  by_cases hl : 2 ≤ D.l i
  · exact Or.inl (by have := long_l D i hl; linarith)
  · have hl1 : D.l i = 1 := by have := D.l_pos i; omega
    by_cases hk : 3 ≤ D.k i
    · refine Or.inr ?_
      have hpair := pair_bound D i hl1
      have hpow : (2 / 3 : ℝ) ^ D.k i ≤ 8 / 27 :=
        Collatz.HercherRunBounds.two_thirds_pow_le_of_three_le hk
      have hinv : (0 : ℝ) < 1 / n D i :=
        one_div_pos.mpr (lt_trans (hX D) (hn D i))
      nlinarith [hpair, hpow, hinv, hlt]
    · exact Or.inl (by have := small_k D i (by omega); linarith)

/-- **Lemma 25 at `m₁ = 2`**, which is the `htwo` hypothesis that
`sum_lt_of_premises` consumes.

The margin is exact rather than comfortable. On the left disjunct the bound is
`35/18 + 3 = 89/18` on the nose, strict only because both summands are strict;
on the right it is `70/18 < 89/18`. This is why neither of the two routes tried
first reaches it: `GroupsAt`'s third case gives `3·(97/54) = 97/18`, and the
pair bound at `k_i = 1` gives `5`, both above `89/18`. Lemma 25's own `35/18`
constants are what make it fit. -/
theorem htwo (i : ℕ) : T D i + T D (i + 1) < 89 / 18 * (1 / X₀) := by
  have hXinv : (0 : ℝ) < 1 / X₀ := one_div_pos.mpr (hX D)
  rcases lemma25 D i with h | h
  · have := remark24_height D (i + 1)
    linarith
  · linarith

/-- **Hercher's Theorem 27 for an actual cycle**, with no remaining hypothesis.

Every field of `Corollary26Premises` is proved by `premises`, Remark 24 by
`remark24_height`, and Lemma 25 at `m₁ = 2` by `htwo`. The only inputs are the
fields of `CycleData` itself -- the structural facts about the cycle, and
Bařina's `verified`.

This does not exclude any cycle and does not bear on the conjecture: `CycleData`
may well be uninhabited, in which case the statement is vacuous. Turning this sum
bound into a bound on `m` is Hercher's Sections 4 and 5, which are not
formalized here. -/
theorem sum_lt (m₁ start : ℕ) :
    ∑ i ∈ Finset.range m₁, T D (start + i) < (97 * m₁ + 73) / 54 * (1 / X₀) :=
  Collatz.HercherCorollary26.sum_lt_of_premises (premises D) (remark24_height D)
    (htwo D) m₁ start

end Collatz.HercherCycleData
