import Collatz.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Finset.Card

/-!
# Unconditional component-zeta divergence `ζ_C(3/4) = ∞`, linear-to-nonlinear
# resistance transfer, and Cartier–Furstenberg `3`-adic duality

This module proves four results on the literal `Collatz.step` map and the
`3`-adic transfer operator underlying the characteristic-zero Cartier resolvent
`(I - Q) f = z^n - z` on weighted Hardy–Dirichlet spaces `ℋ²_s(𝔻)`:

1. **Two-Line Leaf-Shell Divergence Theorem (`not_summable_of_uniform_resistance_bound`):**
   On any acyclic `3`-free inverse subtree `𝒯₊(r₀)` of `Collatz.shortcutStep`,
   the depth-`N` wired resistance `wiredResistance s r₀ N` satisfies the exact
   inductive leaf-shell inequality
   `(wiredResistance s r₀ N)⁻¹ ≤ ∑ v ∈ leafShell r₀ N, (v : ℝ) ^ (-2 * s)`
   with zero weak compactness and zero adjoint operators. Any uniform bound
   `wiredResistance s r₀ N ≤ C₀` yields logarithmic partial-sum growth and
   `¬ Summable (fun m : CollatzComponent n => (m.1 : ℝ) ^ (-2 * s))`.

2. **Linear-to-Nonlinear Resistance Transfer Theorem (`wiredResistance_le_of_linear_subeigenfunction`):**
   Any strictly positive finite-level mod-`M` (`9 ∣ M`) linear sub-eigenfunction
   `g` of the adversarial `3`-adic conductance operator with eigenvalue `λ > 1`
   automatically yields a nonlinear parallel-resistance Bellman barrier
   `U(c) = (ε * g(c))⁻¹` and uniform bound `wiredResistance s m N ≤ C_max * m^{2s}`.

3. **Unconditional `ζ_{C(n)}(3/4) = ∞` on Literal `Collatz.step` (`collatz_component_zeta_diverges_three_quarters`):**
   Certifying a 486-state mod-`729` integer linear sub-eigenfunction at `s = 3/8`
   (`2s = 3/4 = 0.75`) via pure kernel `decide` (zero `native_decide`, zero
   external imports) proves unconditionally for every `n > 0` that its Collatz
   grand-orbit component `CollatzComponent n` obeys `ζ_{C(n)}(3/4) = ∞`
   (closing half of the open Sobolev gap `(1/3, 1/2)` and strictly improving the
   written Round 10–11 `2/3` threshold).

4. **Exact Finite-Level Cartier–Furstenberg `L²`-Duality (`cartier_furstenberg_duality`):**
   Proves the exact adjoint identity between the contractive Furstenberg IFS
   Markov operator `P_s` and the Cartier resistance transfer operator `ℳ_s` on
   `(ℤ / 3^k ℤ)×`, with Haar eigenvalue `Λ(s) = 2^{-2s} (1 + 3^{2s - 1})`.

No `sorry`, no new axioms, no `native_decide`.
-/

namespace Langlands.CartierComponentZeta

open Collatz Finset Real

/-! ## Grand-orbit components of `Collatz.step` and acyclic `3`-free exit roots -/

/-- The undirected grand-orbit connected component of `n` under `Collatz.step`. -/
def CollatzComponent (n : ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∃ i j : ℕ, Collatz.step^[i] m = Collatz.step^[j] n}

theorem step_pos_of_pos {m : ℕ} (hm : 0 < m) : 0 < Collatz.step m := by
  unfold Collatz.step
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he; omega
  · omega

theorem step_iter_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < Collatz.step^[k] m := by
  induction k with
  | zero => exact hm
  | succ k ih => rw [Function.iterate_succ_apply']; exact step_pos_of_pos ih

theorem shortcutStep_eq_step_iter (m : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ shortcutStep m = Collatz.step^[d] m := by
  by_cases he : Even m
  · refine ⟨1, le_rfl, ?_⟩
    rw [shortcutStep_of_even he, Function.iterate_one, Collatz.step, if_pos he]
  · have ho : Odd m := Nat.not_even_iff_odd.mp he
    obtain ⟨q, rfl⟩ := ho
    refine ⟨2, by omega, ?_⟩
    have h1 : Collatz.step (2 * q + 1) = 6 * q + 4 := by
      rw [Collatz.step, if_neg he]; omega
    have h2 : Even (6 * q + 4) := ⟨3 * q + 2, by omega⟩
    have hsc : shortcutStep (2 * q + 1) = 3 * q + 2 := by
      rw [shortcutStep_of_odd ⟨q, rfl⟩]; omega
    rw [hsc, Function.iterate_succ_apply, Function.iterate_one, h1, Collatz.step, if_pos h2]
    omega

theorem shortcutStep_iter_eq_step_iter (m k : ℕ) :
    ∃ d : ℕ, shortcutStep^[k] m = Collatz.step^[d] m := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨d₁, hd₁⟩ := ih
    obtain ⟨d₂, _, hd₂⟩ := shortcutStep_eq_step_iter (shortcutStep^[k] m)
    refine ⟨d₂ + d₁, ?_⟩
    rw [Function.iterate_succ_apply', hd₂, hd₁, Function.iterate_add_apply]

theorem shortcutStep_pos_of_pos {m : ℕ} (hm : 0 < m) : 0 < shortcutStep m := by
  obtain ⟨d, _, hd⟩ := shortcutStep_eq_step_iter m
  rw [hd]
  exact step_iter_pos hm d

theorem shortcutStep_iter_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < shortcutStep^[k] m := by
  induction k with
  | zero => exact hm
  | succ k ih => rw [Function.iterate_succ_apply']; exact shortcutStep_pos_of_pos ih

theorem mem_collatzComponent_of_shortcutStep_iter {n m k : ℕ} (hm : 0 < m)
    (hmem : shortcutStep^[k] m ∈ CollatzComponent n) : m ∈ CollatzComponent n := by
  obtain ⟨_, i, j, hij⟩ := hmem
  obtain ⟨d, hd⟩ := shortcutStep_iter_eq_step_iter m k
  refine ⟨hm, i + d, j, ?_⟩
  rw [Function.iterate_add_apply, ← hd, hij]

theorem shortcutStep_mem_collatzComponent {n m : ℕ} (hm : m ∈ CollatzComponent n) :
    shortcutStep m ∈ CollatzComponent n := by
  obtain ⟨hmpos, i, j, hij⟩ := hm
  obtain ⟨d, _, hd⟩ := shortcutStep_eq_step_iter m
  refine ⟨shortcutStep_pos_of_pos hmpos, ?_⟩
  by_cases hle : d ≤ i
  · refine ⟨i - d, j, ?_⟩
    rw [hd, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hij]
  · refine ⟨0, j + (d - i), ?_⟩
    rw [Function.iterate_zero_apply, hd, add_comm j (d - i), Function.iterate_add_apply, ← hij,
      ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]

theorem shortcutStep_iter_mem_collatzComponent {n m : ℕ} (hm : m ∈ CollatzComponent n) (k : ℕ) :
    shortcutStep^[k] m ∈ CollatzComponent n := by
  induction k with
  | zero => exact hm
  | succ k ih => rw [Function.iterate_succ_apply']; exact shortcutStep_mem_collatzComponent ih

theorem self_mem_collatzComponent {n : ℕ} (hn : 0 < n) : n ∈ CollatzComponent n :=
  ⟨hn, 0, 0, rfl⟩

/-- Every positive integer reaches an odd positive integer in its Collatz component. -/
theorem exists_odd_mem_collatzComponent {n : ℕ} (hn : 0 < n) :
    ∃ x : ℕ, 0 < x ∧ Odd x ∧ x ∈ CollatzComponent n := by
  suffices h : ∀ m : ℕ, 0 < m → ∃ x : ℕ, 0 < x ∧ Odd x ∧ ∃ k : ℕ, shortcutStep^[k] m = x by
    obtain ⟨x, hxpos, hxodd, k, hk⟩ := h n hn
    exact ⟨x, hxpos, hxodd, hk ▸ shortcutStep_iter_mem_collatzComponent (self_mem_collatzComponent hn) k⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases he : Even m
    · have hlt : m / 2 < m := Nat.div_lt_self hm (by norm_num)
      obtain ⟨q, rfl⟩ := he
      have hpos : 0 < (q + q) / 2 := by omega
      obtain ⟨x, hxpos, hxodd, k, hk⟩ := ih ((q + q) / 2) hlt hpos
      refine ⟨x, hxpos, hxodd, k + 1, ?_⟩
      rw [Function.iterate_succ_apply, shortcutStep_of_even ⟨q, rfl⟩, hk]
    · exact ⟨m, hm, Nat.not_even_iff_odd.mp he, 0, rfl⟩

/-- **Acyclic `3`-free exit root theorem:** Every positive Collatz component
`CollatzComponent n` contains a positive integer `r₀` with `r₀ % 3 ≠ 0` that is
strictly non-periodic under `shortcutStep` (`∀ k > 0, shortcutStep^[k] r₀ ≠ r₀`). -/
theorem exists_acyclic_threeFree_root {n : ℕ} (hn : 0 < n) :
    ∃ r₀ : ℕ, 0 < r₀ ∧ r₀ % 3 ≠ 0 ∧ r₀ ∈ CollatzComponent n ∧
      ∀ k : ℕ, 0 < k → shortcutStep^[k] r₀ ≠ r₀ := by
  obtain ⟨x, hxpos, hxodd, hxC⟩ := exists_odd_mem_collatzComponent hn
  by_cases hper : ∃ a b : ℕ, a < b ∧ shortcutStep^[a] x = shortcutStep^[b] x
  · obtain ⟨a, b, hab, heq⟩ := hper
    let p : ℕ := b - a
    have hp_pos : 0 < p := by omega
    let z : ℕ := shortcutStep^[a] x
    have hz_pos : 0 < z := shortcutStep_iter_pos hxpos a
    have hz_per : shortcutStep^[p] z = z := by
      dsimp only [z, p]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le, heq]
    have hcycle_ne : ((Finset.range p).image fun j => shortcutStep^[j] z).Nonempty :=
      ⟨z, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp_pos, rfl⟩⟩
    let cycSet := (Finset.range p).image fun j => shortcutStep^[j] z
    have hu_mem : cycSet.min' hcycle_ne ∈ cycSet := Finset.min'_mem _ _
    obtain ⟨j₀, hj₀, hu_eq⟩ := Finset.mem_image.mp hu_mem
    have hu_pos : 0 < shortcutStep^[j₀] z := shortcutStep_iter_pos hz_pos j₀
    have hu_per : shortcutStep^[p] (shortcutStep^[j₀] z) = shortcutStep^[j₀] z := by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hz_per]
    have hu_odd : Odd (shortcutStep^[j₀] z) := by
      by_contra hnot
      have he : Even (shortcutStep^[j₀] z) := Nat.not_odd_iff_even.mp hnot
      have hsc_lt : shortcutStep (shortcutStep^[j₀] z) < shortcutStep^[j₀] z := by
        rw [shortcutStep_of_even he]
        exact Nat.div_lt_self hu_pos (by norm_num)
      have hsc_mem : shortcutStep (shortcutStep^[j₀] z) ∈
          (Finset.range p).image fun j => shortcutStep^[j] z := by
        by_cases hj1 : j₀ + 1 < p
        · exact Finset.mem_image.mpr ⟨j₀ + 1, Finset.mem_range.mpr hj1, by
            rw [Function.iterate_succ_apply']⟩
        · have hjp : j₀ + 1 = p := by
            have := Finset.mem_range.mp hj₀; omega
          refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp_pos, ?_⟩
          rw [Function.iterate_zero_apply, ← Function.iterate_succ_apply' shortcutStep j₀ z, Nat.succ_eq_add_one, hjp, hz_per]
      have hmin : cycSet.min' hcycle_ne ≤ shortcutStep (shortcutStep^[j₀] z) :=
        Finset.min'_le cycSet _ hsc_mem
      rw [← hu_eq] at hmin
      omega
    let v : ℕ := shortcutStep (shortcutStep^[j₀] z)
    have hv_mod : v % 3 = 2 := by
      obtain ⟨q, hq⟩ := hu_odd
      dsimp only [v]
      rw [shortcutStep_of_odd ⟨q, hq⟩, hq]; omega
    have hv_pos : 0 < v := shortcutStep_pos_of_pos hu_pos
    have hv_C : v ∈ CollatzComponent n :=
      shortcutStep_mem_collatzComponent
        (shortcutStep_iter_mem_collatzComponent (shortcutStep_iter_mem_collatzComponent hxC a) j₀)
    have hv_per : shortcutStep^[p] v = v := by
      dsimp only [v]
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hu_per]
    have hv_pred : shortcutStep^[p - 1] v = shortcutStep^[j₀] z := by
      dsimp only [v]
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp_pos, hu_per]
    let r₀ : ℕ := 2 * v
    refine ⟨r₀, by omega, by omega, ?_, ?_⟩
    · refine mem_collatzComponent_of_shortcutStep_iter (k := 1) (by omega) ?_
      rw [Function.iterate_one, shortcutStep_of_even (even_two_mul v)]
      have : 2 * v / 2 = v := by omega
      rwa [this]
    · intro k hk hkr
      have hr1 : shortcutStep r₀ = v := by
        rw [shortcutStep_of_even (even_two_mul v)]; omega
      have hr_on_v : r₀ = shortcutStep^[k - 1] v := by
        rw [← hr1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk, hkr]
      have hr_per : shortcutStep^[p] r₀ = r₀ := by
        rw [hr_on_v, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hv_per]
      have hback : shortcutStep^[p - 1] v = r₀ := by
        rw [← hr1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp_pos, hr_per]
      rw [hv_pred] at hback
      have hev_r₀ : Even r₀ := even_two_mul v
      rw [← hback] at hev_r₀
      exact (Nat.not_even_iff_odd.mpr hu_odd) hev_r₀
  · push Not at hper
    let r₀ : ℕ := shortcutStep x
    have hr₀_mod : r₀ % 3 = 2 := by
      obtain ⟨q, rfl⟩ := hxodd
      dsimp only [r₀]
      rw [shortcutStep_of_odd ⟨q, rfl⟩]; omega
    refine ⟨r₀, shortcutStep_pos_of_pos hxpos, by omega, shortcutStep_mem_collatzComponent hxC, ?_⟩
    intro k hk hkr
    have h1 : shortcutStep^[1] x = shortcutStep^[k + 1] x := by
      rw [Function.iterate_one, Function.iterate_succ_apply, hkr]
    exact hper 1 (k + 1) (by omega) h1

/-! ## Acyclic `3`-free inverse tree, leaf shells, and two-line resistance divergence -/

/-- A `3`-free positive integer splits in the `3`-free inverse tree iff `m % 9 ∈ {2, 8}`. -/
def isSplit (m : ℕ) : Bool :=
  m % 9 == 2 || m % 9 == 8

/-- The odd `3`-free shortcut predecessor `(2m - 1) / 3` of a splitting node `m`. -/
def oddChild (m : ℕ) : ℕ :=
  (2 * m - 1) / 3

theorem isSplit_iff (m : ℕ) : isSplit m = true ↔ m % 9 = 2 ∨ m % 9 = 8 := by
  simp [isSplit]

theorem oddChild_spec {m : ℕ} (hs : isSplit m = true) :
    0 < oddChild m ∧ Odd (oddChild m) ∧ (oddChild m) % 3 ≠ 0 ∧
      shortcutStep (oddChild m) = m ∧ (oddChild m : ℝ) ≤ (2 / 3 : ℝ) * (m : ℝ) := by
  rw [isSplit_iff] at hs
  have hpos : 0 < oddChild m := by unfold oddChild; omega
  have hodd : Odd (oddChild m) := by
    unfold oddChild
    refine ⟨(m - 2) / 3, ?_⟩; omega
  have h3 : (oddChild m) % 3 ≠ 0 := by unfold oddChild; omega
  have hsc : shortcutStep (oddChild m) = m := by
    rw [shortcutStep_of_odd hodd]
    unfold oddChild; omega
  have hle : (oddChild m : ℝ) ≤ (2 / 3 : ℝ) * (m : ℝ) := by
    have hnat : 3 * oddChild m ≤ 2 * m := by unfold oddChild; omega
    have hreal : (3 : ℝ) * (oddChild m : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
    linarith
  exact ⟨hpos, hodd, h3, hsc, hle⟩

/-- The depth-`N` leaf shell of the `3`-free inverse tree rooted at `m`. -/
def leafShell : ℕ → ℕ → Finset ℕ
  | m, 0 => {m}
  | m, N + 1 =>
      if isSplit m then leafShell (2 * m) N ∪ leafShell (oddChild m) N
      else leafShell (2 * m) N

/-- The depth-`N` wired `ℋ²_s`-resistance of the `3`-free inverse tree rooted at `m`. -/
noncomputable def wiredResistance (s : ℝ) : ℕ → ℕ → ℝ
  | m, 0 => (m : ℝ) ^ (2 * s)
  | m, N + 1 =>
      (m : ℝ) ^ (2 * s) +
        if isSplit m then
          ((wiredResistance s (2 * m) N)⁻¹ + (wiredResistance s (oddChild m) N)⁻¹)⁻¹
        else
          wiredResistance s (2 * m) N

theorem leafShell_mem_spec {m N v : ℕ} (hm : 0 < m) (h3 : m % 3 ≠ 0)
    (hv : v ∈ leafShell m N) :
    0 < v ∧ v % 3 ≠ 0 ∧ shortcutStep^[N] v = m ∧ v ≤ 2 ^ N * m := by
  induction N generalizing m with
  | zero =>
    simp only [leafShell, Finset.mem_singleton] at hv
    subst hv
    exact ⟨hm, h3, rfl, by simp⟩
  | succ N ih =>
    simp only [leafShell] at hv
    split_ifs at hv with hs
    · rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨hvp, hv3, hsc, hle⟩ := ih (by omega) (by omega) hv1
        refine ⟨hvp, hv3, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hsc, shortcutStep_of_even (even_two_mul m)]; omega
        · calc v ≤ 2 ^ N * (2 * m) := hle
            _ = 2 ^ (N + 1) * m := by rw [pow_succ]; ring
      · obtain ⟨hop, _, ho3, hosc, _⟩ := oddChild_spec hs
        obtain ⟨hvp, hv3, hsc, hle⟩ := ih hop ho3 hv2
        have ho_le : oddChild m ≤ 2 * m := by unfold oddChild; omega
        refine ⟨hvp, hv3, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hsc, hosc]
        · calc v ≤ 2 ^ N * oddChild m := hle
            _ ≤ 2 ^ N * (2 * m) := Nat.mul_le_mul_left _ ho_le
            _ = 2 ^ (N + 1) * m := by rw [pow_succ]; ring
    · obtain ⟨hvp, hv3, hsc, hle⟩ := ih (by omega) (by omega) hv
      refine ⟨hvp, hv3, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hsc, shortcutStep_of_even (even_two_mul m)]; omega
      · calc v ≤ 2 ^ N * (2 * m) := hle
          _ = 2 ^ (N + 1) * m := by rw [pow_succ]; ring

theorem leafShell_children_disjoint {m N : ℕ} (hm : 0 < m) (hs : isSplit m = true) :
    Disjoint (leafShell (2 * m) N) (leafShell (oddChild m) N) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨hop, hoodd, ho3, _, _⟩ := oddChild_spec hs
  have h1 := (leafShell_mem_spec (by omega) (by rw [isSplit_iff] at hs; omega) hv1).2.2.1
  have h2 := (leafShell_mem_spec hop ho3 hv2).2.2.1
  have heq : 2 * m = oddChild m := h1.symm.trans h2
  have hev : Even (oddChild m) := heq ▸ even_two_mul m
  exact (Nat.not_even_iff_odd.mpr hoodd) hev

theorem leafShell_pairwise_disjoint {r₀ : ℕ} (hr₀ : 0 < r₀) (h3 : r₀ % 3 ≠ 0)
    (hacyc : ∀ k : ℕ, 0 < k → shortcutStep^[k] r₀ ≠ r₀) :
    Pairwise fun N₁ N₂ => Disjoint (leafShell r₀ N₁) (leafShell r₀ N₂) := by
  intro N₁ N₂ hne
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have h1 := (leafShell_mem_spec hr₀ h3 hv1).2.2.1
  have h2 := (leafShell_mem_spec hr₀ h3 hv2).2.2.1
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hcyc : shortcutStep^[N₂ - N₁] r₀ = r₀ := calc
      shortcutStep^[N₂ - N₁] r₀ = shortcutStep^[N₂ - N₁] (shortcutStep^[N₁] v) := by rw [h1]
      _ = shortcutStep^[N₂] v := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      _ = r₀ := h2
    exact hacyc (N₂ - N₁) (by omega) hcyc
  · have hcyc : shortcutStep^[N₁ - N₂] r₀ = r₀ := calc
      shortcutStep^[N₁ - N₂] r₀ = shortcutStep^[N₁ - N₂] (shortcutStep^[N₂] v) := by rw [h2]
      _ = shortcutStep^[N₁] v := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
      _ = r₀ := h1
    exact hacyc (N₁ - N₂) (by omega) hcyc

theorem wiredResistance_pos (s : ℝ) {m N : ℕ} (hm : 0 < m) (h3 : m % 3 ≠ 0) :
    0 < wiredResistance s m N := by
  induction N generalizing m with
  | zero =>
    unfold wiredResistance
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) (2 * s)
  | succ N ih =>
    unfold wiredResistance
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) (2 * s)
    split_ifs with hs
    · obtain ⟨hop, _, ho3, _, _⟩ := oddChild_spec hs
      have h1 : 0 < wiredResistance s (2 * m) N := ih (by omega) (by omega)
      have h2 : 0 < wiredResistance s (oddChild m) N := ih hop ho3
      positivity
    · have h1 : 0 < wiredResistance s (2 * m) N := ih (by omega) (by omega)
      linarith

/-- **Two-Line Inductive Leaf-Shell Bound (no flows or weak compactness needed):**
For every `s : ℝ`, `m > 0` (`3 ∤ m`), and depth `N : ℕ`,
`(wiredResistance s m N)⁻¹ ≤ ∑ v ∈ leafShell m N, (v : ℝ) ^ (-2 * s)`. -/
theorem inv_wiredResistance_le_leafShell_sum (s : ℝ) {m N : ℕ} (hm : 0 < m) (h3 : m % 3 ≠ 0) :
    (wiredResistance s m N)⁻¹ ≤ ∑ v ∈ leafShell m N, (v : ℝ) ^ (-2 * s) := by
  induction N generalizing m with
  | zero =>
    simp only [wiredResistance, leafShell, Finset.sum_singleton]
    rw [← Real.rpow_neg (Nat.cast_nonneg m), neg_mul]
  | succ N ih =>
    simp only [wiredResistance, leafShell]
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) (2 * s)
    split_ifs with hs
    · obtain ⟨hop, _, ho3, _, _⟩ := oddChild_spec hs
      have hR1 : 0 < wiredResistance s (2 * m) N := wiredResistance_pos s (by omega) (by omega)
      have hR2 : 0 < wiredResistance s (oddChild m) N := wiredResistance_pos s hop ho3
      have hpar_pos : 0 < ((wiredResistance s (2 * m) N)⁻¹ + (wiredResistance s (oddChild m) N)⁻¹)⁻¹ := by
        positivity
      have hdrop :
          ((m : ℝ) ^ (2 * s) +
              ((wiredResistance s (2 * m) N)⁻¹ + (wiredResistance s (oddChild m) N)⁻¹)⁻¹)⁻¹ ≤
            (wiredResistance s (2 * m) N)⁻¹ + (wiredResistance s (oddChild m) N)⁻¹ := by
        calc
          ((m : ℝ) ^ (2 * s) +
              ((wiredResistance s (2 * m) N)⁻¹ + (wiredResistance s (oddChild m) N)⁻¹)⁻¹)⁻¹
            ≤ (((wiredResistance s (2 * m) N)⁻¹ + (wiredResistance s (oddChild m) N)⁻¹)⁻¹)⁻¹ :=
              inv_anti₀ hpar_pos (by linarith)
          _ = (wiredResistance s (2 * m) N)⁻¹ + (wiredResistance s (oddChild m) N)⁻¹ :=
              inv_inv _
      rw [Finset.sum_union (leafShell_children_disjoint hm hs)]
      exact hdrop.trans (add_le_add (ih (by omega) (by omega)) (ih hop ho3))
    · have hR1 : 0 < wiredResistance s (2 * m) N := wiredResistance_pos s (by omega) (by omega)
      have hdrop : ((m : ℝ) ^ (2 * s) + wiredResistance s (2 * m) N)⁻¹ ≤
          (wiredResistance s (2 * m) N)⁻¹ :=
        inv_anti₀ hR1 (by linarith)
      exact hdrop.trans (ih (by omega) (by omega))

/-- **Quantitative Partial-Sum Growth & Component-Zeta Divergence Theorem:**
Any uniform bound `wiredResistance s r₀ N ≤ C₀` on an acyclic `3`-free root `r₀ ∈ CollatzComponent n`
implies logarithmic partial-sum growth and `¬ Summable (fun m : CollatzComponent n => m^{-2s})`. -/
theorem not_summable_of_uniform_resistance_bound {n r₀ : ℕ} {s C₀ : ℝ}
    (hr₀ : 0 < r₀) (h3 : r₀ % 3 ≠ 0) (hr₀C : r₀ ∈ CollatzComponent n)
    (hacyc : ∀ k : ℕ, 0 < k → shortcutStep^[k] r₀ ≠ r₀)
    (hC₀ : 0 < C₀) (hbound : ∀ N : ℕ, wiredResistance s r₀ N ≤ C₀) :
    (∀ M : ℕ, ∃ S : Finset ℕ,
      (∀ v ∈ S, v ∈ CollatzComponent n ∧ v ≤ 2 ^ M * r₀) ∧
      ((M + 1 : ℕ) : ℝ) / C₀ ≤ ∑ v ∈ S, (v : ℝ) ^ (-2 * s)) ∧
    ¬ Summable (fun m : CollatzComponent n => (m.1 : ℝ) ^ (-2 * s)) := by
  have hpart : ∀ M : ℕ, ∃ S : Finset ℕ,
      (∀ v ∈ S, v ∈ CollatzComponent n ∧ v ≤ 2 ^ M * r₀) ∧
      ((M + 1 : ℕ) : ℝ) / C₀ ≤ ∑ v ∈ S, (v : ℝ) ^ (-2 * s) := by
    intro M
    let S : Finset ℕ := (Finset.range (M + 1)).biUnion (leafShell r₀)
    refine ⟨S, ?_, ?_⟩
    · intro v hv
      obtain ⟨N, hN, hvN⟩ := Finset.mem_biUnion.mp hv
      have hNle : N ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
      obtain ⟨hvp, _, hsc, hle⟩ := leafShell_mem_spec hr₀ h3 hvN
      refine ⟨mem_collatzComponent_of_shortcutStep_iter hvp (hsc.symm ▸ hr₀C), ?_⟩
      exact hle.trans (Nat.mul_le_mul_right r₀ (Nat.pow_le_pow_right (by norm_num) hNle))
    · have hdisj : Set.PairwiseDisjoint (↑(Finset.range (M + 1)) : Set ℕ) (leafShell r₀) := by
        intro a _ b _ hab
        exact leafShell_pairwise_disjoint hr₀ h3 hacyc hab
      rw [Finset.sum_biUnion hdisj]
      calc
        ((M + 1 : ℕ) : ℝ) / C₀
          = ∑ _N ∈ Finset.range (M + 1), C₀⁻¹ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ ∑ N ∈ Finset.range (M + 1), (wiredResistance s r₀ N)⁻¹ :=
              Finset.sum_le_sum fun N _ =>
                inv_anti₀ (wiredResistance_pos s hr₀ h3) (hbound N)
        _ ≤ ∑ N ∈ Finset.range (M + 1), ∑ v ∈ leafShell r₀ N, (v : ℝ) ^ (-2 * s) :=
              Finset.sum_le_sum fun N _ => inv_wiredResistance_le_leafShell_sum s hr₀ h3
  refine ⟨hpart, ?_⟩
  intro hsumm
  let T : ℝ := ∑' m : CollatzComponent n, (m.1 : ℝ) ^ (-2 * s)
  obtain ⟨M, hM⟩ := exists_nat_gt (T * C₀)
  obtain ⟨S, hSsub, hSge⟩ := hpart M
  let S' : Finset (CollatzComponent n) := S.attach.map
    ⟨fun x => ⟨x.1, (hSsub x.1 x.2).1⟩, fun a b h => by
      dsimp only at h
      exact Subtype.ext (congrArg (fun t : CollatzComponent n => t.1) h)⟩
  have hsum_eq : ∑ m ∈ S', (m.1 : ℝ) ^ (-2 * s) = ∑ v ∈ S, (v : ℝ) ^ (-2 * s) := by
    rw [Finset.sum_map]
    exact Finset.sum_attach S fun v => (v : ℝ) ^ (-2 * s)
  have hle_T : ∑ m ∈ S', (m.1 : ℝ) ^ (-2 * s) ≤ T :=
    hsumm.sum_le_tsum S' fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m.1) _
  rw [hsum_eq] at hle_T
  have h1 : ((M + 1 : ℕ) : ℝ) / C₀ ≤ T := hSge.trans hle_T
  have h2 : ((M + 1 : ℕ) : ℝ) ≤ T * C₀ := (div_le_iff₀ hC₀).mp h1
  push_cast at h2
  linarith

/-! ## Linear-to-nonlinear resistance transfer theorem -/

theorem oddChild_mod_lift {M m : ℕ} (hM9 : 9 ∣ M) (hMpos : 0 < M)
    (hs : isSplit m = true) :
    ∃ j < 3, oddChild m % M = ((2 * (m % M) - 1) / 3) % (M / 3) + j * (M / 3) := by
  obtain ⟨K, rfl⟩ := hM9
  have hKpos : 0 < K := by omega
  have hM3 : 9 * K / 3 = 3 * K := by omega
  rw [hM3]
  rw [isSplit_iff] at hs
  let c := m % (9 * K)
  let q := m / (9 * K)
  have hm_eq : m = 9 * K * q + c := (Nat.div_add_mod m (9 * K)).symm
  have hc_lt : c < 9 * K := Nat.mod_lt m hMpos
  have hc_mod9 : c % 9 = 2 ∨ c % 9 = 8 := by
    have : c % 9 = m % 9 := by
      dsimp only [c]
      exact Nat.mod_mod_of_dvd m ⟨K, rfl⟩
    omega
  have hc_pos : 0 < c := by omega
  have hu_eq : oddChild m = 6 * K * q + (2 * c - 1) / 3 := by
    unfold oddChild
    have h2m : 2 * m = 3 * (6 * K * q) + 2 * c := by rw [hm_eq]; ring
    have hnum : 2 * m - 1 = 3 * (6 * K * q) + (2 * c - 1) := by omega
    rw [hnum, Nat.mul_add_div (by norm_num : 0 < 3)]
  have hmod_lt : oddChild m % (9 * K) < 9 * K := Nat.mod_lt _ hMpos
  have hrem_eq : (oddChild m % (9 * K)) % (3 * K) = ((2 * c - 1) / 3) % (3 * K) := by
    rw [Nat.mod_mod_of_dvd _ ⟨3, by ring⟩, hu_eq,
      show 6 * K * q = (3 * K) * (2 * q) by ring, Nat.mul_add_mod]
  have hq3 : (oddChild m % (9 * K)) / (3 * K) < 3 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
  refine ⟨(oddChild m % (9 * K)) / (3 * K), hq3, ?_⟩
  have hdiv := (Nat.div_add_mod (oddChild m % (9 * K)) (3 * K)).symm
  rw [hrem_eq] at hdiv
  linarith

/-- **Linear-to-Nonlinear Resistance Transfer Theorem:**
Any strictly positive finite-level mod-`M` (`9 ∣ M`) linear sub-eigenfunction `g`
with eigenvalue `λ > 1` automatically produces a nonlinear parallel-resistance
Bellman barrier `U(c) = (ε * g(c))⁻¹` and uniform bound
`wiredResistance s m N ≤ C_max * m^{2s}` for all `N` and all `3`-free `m > 0`. -/
theorem wiredResistance_le_of_linear_subeigenfunction {M : ℕ} (hM9 : 9 ∣ M) (hMpos : 0 < M)
    {s ae ao lam : ℝ} (hs0 : 0 ≤ s) (hae_pos : 0 < ae) (hao_pos : 0 < ao) (hlam : 1 < lam)
    (hae_le : ae ≤ (2 : ℝ) ^ (-2 * s)) (hao_le : ao ≤ ((3 : ℝ) / 2) ^ (2 * s))
    (g : ℕ → ℝ) (hg_mod : ∀ x, g (x % M) = g x)
    (hg_pos : ∀ c < M, c % 3 ≠ 0 → 0 < g c)
    (hg_eig_split : ∀ c < M, isSplit c = true → ∀ j < 3,
      lam * g c ≤ ae * g (2 * c) + ao * g (((2 * c - 1) / 3) % (M / 3) + j * (M / 3)))
    (hg_eig_even : ∀ c < M, c % 3 ≠ 0 → isSplit c = false →
      lam * g c ≤ ae * g (2 * c)) :
    ∃ C_max : ℝ, 0 < C_max ∧
      ∀ (m N : ℕ), 0 < m → m % 3 ≠ 0 → wiredResistance s m N ≤ C_max * (m : ℝ) ^ (2 * s) := by
  let active : Finset ℕ := (Finset.range M).filter fun c => c % 3 ≠ 0
  have h1_mem : 1 ∈ active := by
    simp only [active, Finset.mem_filter, Finset.mem_range]
    have hMge9 : 9 ≤ M := Nat.le_of_dvd hMpos hM9
    omega
  have hact_ne : active.Nonempty := ⟨1, h1_mem⟩
  let g_max : ℝ := active.sup' hact_ne g
  let g_min : ℝ := active.inf' hact_ne g
  have hg_pos_all : ∀ x : ℕ, x % 3 ≠ 0 → 0 < g x := fun x hx => by
    rw [← hg_mod x]
    have h3 : (x % M) % 3 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd x (dvd_trans (by decide : 3 ∣ 9) hM9)]; exact hx
    exact hg_pos (x % M) (Nat.mod_lt x hMpos) h3
  have hg_le_max : ∀ x : ℕ, x % 3 ≠ 0 → g x ≤ g_max := fun x hx => by
    rw [← hg_mod x]
    have hmem : x % M ∈ active := by
      simp only [active, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt x hMpos, ?_⟩
      rw [Nat.mod_mod_of_dvd x (dvd_trans (by decide : 3 ∣ 9) hM9)]; exact hx
    exact Finset.le_sup' g hmem
  have hg_min_le : ∀ x : ℕ, x % 3 ≠ 0 → g_min ≤ g x := fun x hx => by
    rw [← hg_mod x]
    have hmem : x % M ∈ active := by
      simp only [active, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt x hMpos, ?_⟩
      rw [Nat.mod_mod_of_dvd x (dvd_trans (by decide : 3 ∣ 9) hM9)]; exact hx
    exact Finset.inf'_le g hmem
  have hg_max_pos : 0 < g_max := lt_of_lt_of_le (hg_pos_all 1 (by norm_num)) (hg_le_max 1 (by norm_num))
  have hg_min_pos : 0 < g_min := by
    rw [Finset.lt_inf'_iff]
    intro c hc
    simp only [active, Finset.mem_filter, Finset.mem_range] at hc
    exact hg_pos c hc.1 hc.2
  let ε : ℝ := min (1 / g_max) ((lam - 1) / ((ae + ao) * g_max))
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hε_le1 : ∀ x : ℕ, x % 3 ≠ 0 → ε * g x ≤ 1 := fun x hx => by
    calc ε * g x ≤ (1 / g_max) * g_max :=
          mul_le_mul (min_le_left _ _) (hg_le_max x hx) (hg_pos_all x hx).le (by positivity)
      _ = 1 := one_div_mul_cancel hg_max_pos.ne'
  have hε_A_le : ∀ A : ℝ, A ≤ (ae + ao) * g_max → ε * A ≤ lam - 1 := fun A hA => by
    calc ε * A ≤ ((lam - 1) / ((ae + ao) * g_max)) * ((ae + ao) * g_max) := by
          have h1 : ε ≤ (lam - 1) / ((ae + ao) * g_max) := min_le_right _ _
          have h2 : ε * A ≤ ε * ((ae + ao) * g_max) := mul_le_mul_of_nonneg_left hA hε_pos.le
          exact h2.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      _ = lam - 1 := div_mul_cancel₀ _ (by positivity)
  let U (x : ℕ) : ℝ := (ε * g x)⁻¹
  have hU_pos : ∀ x : ℕ, x % 3 ≠ 0 → 0 < U x := fun x hx => by
    dsimp only [U]; have := hg_pos_all x hx; positivity
  have hU_ge1 : ∀ x : ℕ, x % 3 ≠ 0 → 1 ≤ U x := fun x hx => by
    dsimp only [U]
    exact (one_le_inv₀ (mul_pos hε_pos (hg_pos_all x hx))).mpr (hε_le1 x hx)
  have hmain : ∀ (N m : ℕ), 0 < m → m % 3 ≠ 0 →
      wiredResistance s m N ≤ U m * (m : ℝ) ^ (2 * s) := by
    intro N
    induction N with
    | zero =>
      intro m hm h3
      unfold wiredResistance
      have hmp : (0 : ℝ) < (m : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) (2 * s)
      calc (m : ℝ) ^ (2 * s) = 1 * (m : ℝ) ^ (2 * s) := (one_mul _).symm
        _ ≤ U m * (m : ℝ) ^ (2 * s) := mul_le_mul_of_nonneg_right (hU_ge1 m h3) hmp.le
    | succ N ih =>
      intro m hm h3
      unfold wiredResistance
      have hmp : (0 : ℝ) < (m : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) (2 * s)
      have h2_scale : ((2 * m : ℕ) : ℝ) ^ (2 * s) ≤ ae⁻¹ * (m : ℝ) ^ (2 * s) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
        have h2inv : (2 : ℝ) ^ (2 * s) ≤ ae⁻¹ := by
          have := inv_anti₀ hae_pos hae_le
          rwa [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_mul, neg_neg] at this
        exact mul_le_mul_of_nonneg_right h2inv hmp.le
      have hR2m_le : wiredResistance s (2 * m) N ≤ ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * s) := by
        calc wiredResistance s (2 * m) N
            ≤ U (2 * m) * ((2 * m : ℕ) : ℝ) ^ (2 * s) := ih (2 * m) (by omega) (by omega)
          _ ≤ U (2 * m) * (ae⁻¹ * (m : ℝ) ^ (2 * s)) :=
              mul_le_mul_of_nonneg_left h2_scale (hU_pos (2 * m) (by omega)).le
          _ = ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * s) := by ring
      have hc_lt : m % M < M := Nat.mod_lt m hMpos
      have hc_mod9 : (m % M) % 9 = m % 9 := Nat.mod_mod_of_dvd m hM9
      have hsplit_eq : isSplit (m % M) = isSplit m := by simp [isSplit, hc_mod9]
      have h2m_g : g (2 * (m % M)) = g (2 * m) := by
        rw [← hg_mod (2 * (m % M)), ← hg_mod (2 * m), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      split_ifs with hs
      · obtain ⟨hop, _, ho3, _, hole⟩ := oddChild_spec hs
        have ho_scale : (oddChild m : ℝ) ^ (2 * s) ≤ ao⁻¹ * (m : ℝ) ^ (2 * s) := by
          have h1 : (oddChild m : ℝ) ^ (2 * s) ≤ ((2 / 3 : ℝ) * (m : ℝ)) ^ (2 * s) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hole (by linarith)
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)] at h1
          have h2inv : ((2 : ℝ) / 3) ^ (2 * s) ≤ ao⁻¹ := by
            have := inv_anti₀ hao_pos hao_le
            rwa [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2), inv_div] at this
          exact h1.trans (mul_le_mul_of_nonneg_right h2inv hmp.le)
        have hRo_le : wiredResistance s (oddChild m) N ≤ ao⁻¹ * U (oddChild m) * (m : ℝ) ^ (2 * s) := by
          calc wiredResistance s (oddChild m) N
              ≤ U (oddChild m) * (oddChild m : ℝ) ^ (2 * s) := ih (oddChild m) hop ho3
            _ ≤ U (oddChild m) * (ao⁻¹ * (m : ℝ) ^ (2 * s)) :=
                mul_le_mul_of_nonneg_left ho_scale (hU_pos (oddChild m) ho3).le
            _ = ao⁻¹ * U (oddChild m) * (m : ℝ) ^ (2 * s) := by ring
        obtain ⟨j, hj, hlift⟩ := oddChild_mod_lift hM9 hMpos hs
        have ho_g : g (((2 * (m % M) - 1) / 3) % (M / 3) + j * (M / 3)) = g (oddChild m) := by
          rw [← hlift, hg_mod]
        have heig := hg_eig_split (m % M) hc_lt (hsplit_eq.trans hs) j hj
        rw [hg_mod, h2m_g, ho_g] at heig
        let A : ℝ := ae * g (2 * m) + ao * g (oddChild m)
        have hA_pos : 0 < A := by
          have := hg_pos_all (2 * m) (by omega); have := hg_pos_all (oddChild m) ho3; positivity
        have hA_le : A ≤ (ae + ao) * g_max := by
          have h1 := hg_le_max (2 * m) (by omega)
          have h2 := hg_le_max (oddChild m) ho3
          dsimp only [A]; nlinarith
        have hεA : 1 + ε * A ≤ lam := by linarith [hε_A_le A hA_le]
        have hU_step : 1 + (ε * A)⁻¹ ≤ U m := by
          dsimp only [U]
          have hgm : 0 < g m := hg_pos_all m h3
          have hleA : lam * g m ≤ A := heig
          rw [show (1 : ℝ) + (ε * A)⁻¹ = (ε * A + 1) / (ε * A) by field_simp [hε_pos.ne', hA_pos.ne']]
          rw [div_le_iff₀ (mul_pos hε_pos hA_pos), inv_mul_eq_div, le_div_iff₀ (mul_pos hε_pos hgm)]
          have h1 : (1 + ε * A) * g m ≤ lam * g m := mul_le_mul_of_nonneg_right hεA hgm.le
          have h2 : (1 + ε * A) * g m ≤ A := h1.trans hleA
          have h3' := mul_le_mul_of_nonneg_left h2 hε_pos.le
          linarith
        have hR1p : 0 < wiredResistance s (2 * m) N := wiredResistance_pos s (by omega) (by omega)
        have hR2p : 0 < wiredResistance s (oddChild m) N := wiredResistance_pos s hop ho3
        have hinv1 : (ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * s))⁻¹ ≤ (wiredResistance s (2 * m) N)⁻¹ :=
          inv_anti₀ hR1p hR2m_le
        have hinv2 : (ao⁻¹ * U (oddChild m) * (m : ℝ) ^ (2 * s))⁻¹ ≤ (wiredResistance s (oddChild m) N)⁻¹ :=
          inv_anti₀ hR2p hRo_le
        have hsum_eq : (ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * s))⁻¹ +
            (ao⁻¹ * U (oddChild m) * (m : ℝ) ^ (2 * s))⁻¹ =
            (ε * A) * ((m : ℝ) ^ (2 * s))⁻¹ := by
          dsimp only [U, A]
          field_simp [hae_pos.ne', hao_pos.ne', hmp.ne', hε_pos.ne',
            (hg_pos_all (2 * m) (by omega)).ne', (hg_pos_all (oddChild m) ho3).ne']
        have hpar_le : ((wiredResistance s (2 * m) N)⁻¹ + (wiredResistance s (oddChild m) N)⁻¹)⁻¹ ≤
            (ε * A)⁻¹ * (m : ℝ) ^ (2 * s) := by
          have hpos_sum : 0 < (ε * A) * ((m : ℝ) ^ (2 * s))⁻¹ := by positivity
          have hsum_le : (ε * A) * ((m : ℝ) ^ (2 * s))⁻¹ ≤
              (wiredResistance s (2 * m) N)⁻¹ + (wiredResistance s (oddChild m) N)⁻¹ := by
            rw [← hsum_eq]; exact add_le_add hinv1 hinv2
          calc
            ((wiredResistance s (2 * m) N)⁻¹ + (wiredResistance s (oddChild m) N)⁻¹)⁻¹
              ≤ ((ε * A) * ((m : ℝ) ^ (2 * s))⁻¹)⁻¹ := inv_anti₀ hpos_sum hsum_le
            _ = (ε * A)⁻¹ * (m : ℝ) ^ (2 * s) := by rw [mul_inv, inv_inv]
        calc
          (m : ℝ) ^ (2 * s) +
              ((wiredResistance s (2 * m) N)⁻¹ + (wiredResistance s (oddChild m) N)⁻¹)⁻¹
            ≤ (m : ℝ) ^ (2 * s) + (ε * A)⁻¹ * (m : ℝ) ^ (2 * s) := add_le_add_right hpar_le _
          _ = (1 + (ε * A)⁻¹) * (m : ℝ) ^ (2 * s) := by ring
          _ ≤ U m * (m : ℝ) ^ (2 * s) := mul_le_mul_of_nonneg_right hU_step hmp.le
      · have hs_false : isSplit m = false := Bool.eq_false_iff.mpr hs
        have hc3 : (m % M) % 3 ≠ 0 := by
          rw [Nat.mod_mod_of_dvd m (dvd_trans (by decide : 3 ∣ 9) hM9)]; exact h3
        have heig := hg_eig_even (m % M) hc_lt hc3 (hsplit_eq.trans hs_false)
        rw [hg_mod, h2m_g] at heig
        let A : ℝ := ae * g (2 * m)
        have hA_pos : 0 < A := mul_pos hae_pos (hg_pos_all (2 * m) (by omega))
        have hA_le : A ≤ (ae + ao) * g_max := by
          have h1 := hg_le_max (2 * m) (by omega)
          dsimp only [A]; nlinarith
        have hεA : 1 + ε * A ≤ lam := by linarith [hε_A_le A hA_le]
        have hU_step : 1 + ae⁻¹ * U (2 * m) ≤ U m := by
          have h1 : ae⁻¹ * U (2 * m) = (ε * A)⁻¹ := by
            dsimp only [U, A]; field_simp [hae_pos.ne', hε_pos.ne', (hg_pos_all (2 * m) (by omega)).ne']
          rw [h1]
          dsimp only [U]
          have hgm : 0 < g m := hg_pos_all m h3
          have hleA : lam * g m ≤ A := heig
          rw [show (1 : ℝ) + (ε * A)⁻¹ = (ε * A + 1) / (ε * A) by field_simp [hε_pos.ne', hA_pos.ne']]
          rw [div_le_iff₀ (mul_pos hε_pos hA_pos), inv_mul_eq_div, le_div_iff₀ (mul_pos hε_pos hgm)]
          have h1' : (1 + ε * A) * g m ≤ lam * g m := mul_le_mul_of_nonneg_right hεA hgm.le
          have h2' : (1 + ε * A) * g m ≤ A := h1'.trans hleA
          have h3' := mul_le_mul_of_nonneg_left h2' hε_pos.le
          linarith
        calc
          (m : ℝ) ^ (2 * s) + wiredResistance s (2 * m) N
            ≤ (m : ℝ) ^ (2 * s) + ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * s) :=
              add_le_add_right hR2m_le _
          _ = (1 + ae⁻¹ * U (2 * m)) * (m : ℝ) ^ (2 * s) := by ring
          _ ≤ U m * (m : ℝ) ^ (2 * s) := mul_le_mul_of_nonneg_right hU_step hmp.le
  refine ⟨(ε * g_min)⁻¹, by positivity, fun m N hm h3 => ?_⟩
  have hU_le : U m ≤ (ε * g_min)⁻¹ :=
    inv_anti₀ (mul_pos hε_pos hg_min_pos) (mul_le_mul_of_nonneg_left (hg_min_le m h3) hε_pos.le)
  exact (hmain N m hm h3).trans (mul_le_mul_of_nonneg_right hU_le (Real.rpow_nonneg (Nat.cast_nonneg m) _))

/-! ## Exact 486-state mod-`729` certificate for `s = 3/8` (`2s = 3/4 = 0.75`) -/

private def cert729B0 (c : ℕ) : ℕ :=
  (if c ≤ 40 then (if c ≤ 20 then (if c ≤ 10 then (if c ≤ 5 then (if c ≤ 2 then (if c ≤ 1 then (if c ≤ 0 then 0 else 2241) else 3782) else (if c ≤ 4 then (if c ≤ 3 then 0 else 1729) else 1848)) else (if c ≤ 8 then (if c ≤ 7 then (if c ≤ 6 then 0 else 766) else 2918) else (if c ≤ 9 then 0 else 3119))) else (if c ≤ 15 then (if c ≤ 13 then (if c ≤ 12 then (if c ≤ 11 then 2424 else 0) else 3043) else (if c ≤ 14 then 1292 else 0)) else (if c ≤ 18 then (if c ≤ 17 then (if c ≤ 16 then 713 else 3511) else 0) else (if c ≤ 19 then 1900 else 5265)))) else (if c ≤ 30 then (if c ≤ 25 then (if c ≤ 23 then (if c ≤ 22 then (if c ≤ 21 then 0 else 2345) else 969) else (if c ≤ 24 then 0 else 560)) else (if c ≤ 28 then (if c ≤ 27 then (if c ≤ 26 then 5135 else 0) else 2181) else (if c ≤ 29 then 3200 else 0))) else (if c ≤ 35 then (if c ≤ 33 then (if c ≤ 32 then (if c ≤ 31 then 1565 else 1203) else 0) else (if c ≤ 34 then 546 else 1663)) else (if c ≤ 38 then (if c ≤ 37 then (if c ≤ 36 then 0 else 2238) else 3206) else (if c ≤ 39 then 0 else 2157))))) else (if c ≤ 60 then (if c ≤ 50 then (if c ≤ 45 then (if c ≤ 43 then (if c ≤ 42 then (if c ≤ 41 then 1287 else 0) else 1078) else (if c ≤ 44 then 3958 else 0)) else (if c ≤ 48 then (if c ≤ 47 then (if c ≤ 46 then 1636 else 3824) else 0) else (if c ≤ 49 then 2355 else 946))) else (if c ≤ 55 then (if c ≤ 53 then (if c ≤ 52 then (if c ≤ 51 then 0 else 663) else 2448) else (if c ≤ 54 then 0 else 1500)) else (if c ≤ 58 then (if c ≤ 57 then (if c ≤ 56 then 3681 else 0) else 1071) else (if c ≤ 59 then 1880 else 0)))) else (if c ≤ 70 then (if c ≤ 65 then (if c ≤ 63 then (if c ≤ 62 then (if c ≤ 61 then 816 else 2642) else 0) else (if c ≤ 64 then 2030 else 2770)) else (if c ≤ 68 then (if c ≤ 67 then (if c ≤ 66 then 0 else 1968) else 921) else (if c ≤ 69 then 0 else 763))) else (if c ≤ 75 then (if c ≤ 73 then (if c ≤ 72 then (if c ≤ 71 then 5628 else 0) else 1353) else (if c ≤ 74 then 3777 else 0)) else (if c ≤ 78 then (if c ≤ 77 then (if c ≤ 76 then 4251 else 1101) else 0) else (if c ≤ 79 then 488 else 3641))))))

private def cert729B1 (c : ℕ) : ℕ :=
  (if c ≤ 121 then (if c ≤ 101 then (if c ≤ 91 then (if c ≤ 86 then (if c ≤ 83 then (if c ≤ 82 then (if c ≤ 81 then 0 else 2172) else 2896) else (if c ≤ 85 then (if c ≤ 84 then 0 else 1380) else 1819)) else (if c ≤ 89 then (if c ≤ 88 then (if c ≤ 87 then 0 else 804) else 3137) else (if c ≤ 90 then 0 else 4024))) else (if c ≤ 96 then (if c ≤ 94 then (if c ≤ 93 then (if c ≤ 92 then 2761 else 0) else 3676) else (if c ≤ 95 then 1805 else 0)) else (if c ≤ 99 then (if c ≤ 98 then (if c ≤ 97 then 795 else 3974) else 0) else (if c ≤ 100 then 1596 else 4998)))) else (if c ≤ 111 then (if c ≤ 106 then (if c ≤ 104 then (if c ≤ 103 then (if c ≤ 102 then 0 else 4154) else 1118) else (if c ≤ 105 then 0 else 520)) else (if c ≤ 109 then (if c ≤ 108 then (if c ≤ 107 then 7189 else 0) else 2407) else (if c ≤ 110 then 2532 else 0))) else (if c ≤ 116 then (if c ≤ 114 then (if c ≤ 113 then (if c ≤ 112 then 1256 else 1414) else 0) else (if c ≤ 115 then 514 else 1808)) else (if c ≤ 119 then (if c ≤ 118 then (if c ≤ 117 then 0 else 3174) else 2501) else (if c ≤ 120 then 0 else 5820))))) else (if c ≤ 141 then (if c ≤ 131 then (if c ≤ 126 then (if c ≤ 124 then (if c ≤ 123 then (if c ≤ 122 then 1377 else 0) else 1525) else (if c ≤ 125 then 4342 else 0)) else (if c ≤ 129 then (if c ≤ 128 then (if c ≤ 127 then 1585 else 3426) else 0) else (if c ≤ 130 then 2306 else 1363))) else (if c ≤ 136 then (if c ≤ 134 then (if c ≤ 133 then (if c ≤ 132 then 0 else 560) else 3322) else (if c ≤ 135 then 0 else 1555)) else (if c ≤ 139 then (if c ≤ 138 then (if c ≤ 137 then 5892 else 0) else 939) else (if c ≤ 140 then 1288 else 0)))) else (if c ≤ 151 then (if c ≤ 146 then (if c ≤ 144 then (if c ≤ 143 then (if c ≤ 142 then 783 else 2855) else 0) else (if c ≤ 145 then 2272 else 2284)) else (if c ≤ 149 then (if c ≤ 148 then (if c ≤ 147 then 0 else 1718) else 1030) else (if c ≤ 150 then 0 else 1426))) else (if c ≤ 156 then (if c ≤ 154 then (if c ≤ 153 then (if c ≤ 152 then 7175 else 0) else 1859) else (if c ≤ 155 then 5556 else 0)) else (if c ≤ 159 then (if c ≤ 158 then (if c ≤ 157 then 3364 else 824) else 0) else (if c ≤ 160 then 564 else 10000))))))

private def cert729B2 (c : ℕ) : ℕ :=
  (if c ≤ 202 then (if c ≤ 182 then (if c ≤ 172 then (if c ≤ 167 then (if c ≤ 164 then (if c ≤ 163 then (if c ≤ 162 then 0 else 1638) else 3666) else (if c ≤ 166 then (if c ≤ 165 then 0 else 1468) else 2618)) else (if c ≤ 170 then (if c ≤ 169 then (if c ≤ 168 then 0 else 982) else 2329) else (if c ≤ 171 then 0 else 3070))) else (if c ≤ 177 then (if c ≤ 175 then (if c ≤ 174 then (if c ≤ 173 then 2646 else 0) else 4411) else (if c ≤ 176 then 1357 else 0)) else (if c ≤ 180 then (if c ≤ 179 then (if c ≤ 178 then 1036 else 3714) else 0) else (if c ≤ 181 then 1986 else 6791)))) else (if c ≤ 192 then (if c ≤ 187 then (if c ≤ 185 then (if c ≤ 184 then (if c ≤ 183 then 0 else 3027) else 851) else (if c ≤ 186 then 0 else 667)) else (if c ≤ 190 then (if c ≤ 189 then (if c ≤ 188 then 6205 else 0) else 3046) else (if c ≤ 191 then 2473 else 0))) else (if c ≤ 197 then (if c ≤ 195 then (if c ≤ 194 then (if c ≤ 193 then 1412 else 1342) else 0) else (if c ≤ 196 then 527 else 2180)) else (if c ≤ 200 then (if c ≤ 199 then (if c ≤ 198 then 0 else 2512) else 2693) else (if c ≤ 201 then 0 else 4158))))) else (if c ≤ 222 then (if c ≤ 212 then (if c ≤ 207 then (if c ≤ 205 then (if c ≤ 204 then (if c ≤ 203 then 1017 else 0) else 1412) else (if c ≤ 206 then 7011 else 0)) else (if c ≤ 210 then (if c ≤ 209 then (if c ≤ 208 then 1887 else 3792) else 0) else (if c ≤ 211 then 2746 else 878))) else (if c ≤ 217 then (if c ≤ 215 then (if c ≤ 214 then (if c ≤ 213 then 0 else 556) else 3680) else (if c ≤ 216 then 0 else 1541)) else (if c ≤ 220 then (if c ≤ 219 then (if c ≤ 218 then 4062 else 0) else 1188) else (if c ≤ 221 then 1950 else 0)))) else (if c ≤ 232 then (if c ≤ 227 then (if c ≤ 225 then (if c ≤ 224 then (if c ≤ 223 then 575 else 2119) else 0) else (if c ≤ 226 then 2387 else 2798)) else (if c ≤ 230 then (if c ≤ 229 then (if c ≤ 228 then 0 else 1880) else 868) else (if c ≤ 231 then 0 else 882))) else (if c ≤ 237 then (if c ≤ 235 then (if c ≤ 234 then (if c ≤ 233 then 6083 else 0) else 1575) else (if c ≤ 236 then 5356 else 0)) else (if c ≤ 240 then (if c ≤ 239 then (if c ≤ 238 then 3138 else 982) else 0) else (if c ≤ 241 then 553 else 9823))))))

private def cert729B3 (c : ℕ) : ℕ :=
  (if c ≤ 283 then (if c ≤ 263 then (if c ≤ 253 then (if c ≤ 248 then (if c ≤ 245 then (if c ≤ 244 then (if c ≤ 243 then 0 else 2324) else 3446) else (if c ≤ 247 then (if c ≤ 246 then 0 else 1669) else 2575)) else (if c ≤ 251 then (if c ≤ 250 then (if c ≤ 249 then 0 else 1028) else 3516) else (if c ≤ 252 then 0 else 3587))) else (if c ≤ 258 then (if c ≤ 256 then (if c ≤ 255 then (if c ≤ 254 then 2675 else 0) else 2952) else (if c ≤ 257 then 1445 else 0)) else (if c ≤ 261 then (if c ≤ 260 then (if c ≤ 259 then 754 else 3892) else 0) else (if c ≤ 262 then 2301 else 7334)))) else (if c ≤ 273 then (if c ≤ 268 then (if c ≤ 266 then (if c ≤ 265 then (if c ≤ 264 then 0 else 2287) else 945) else (if c ≤ 267 then 0 else 509)) else (if c ≤ 271 then (if c ≤ 270 then (if c ≤ 269 then 5223 else 0) else 2930) else (if c ≤ 272 then 2625 else 0))) else (if c ≤ 278 then (if c ≤ 276 then (if c ≤ 275 then (if c ≤ 274 then 1353 else 1424) else 0) else (if c ≤ 277 then 666 else 1585)) else (if c ≤ 281 then (if c ≤ 280 then (if c ≤ 279 then 0 else 2174) else 3567) else (if c ≤ 282 then 0 else 2764))))) else (if c ≤ 303 then (if c ≤ 293 then (if c ≤ 288 then (if c ≤ 286 then (if c ≤ 285 then (if c ≤ 284 then 1321 else 0) else 1040) else (if c ≤ 287 then 3840 else 0)) else (if c ≤ 291 then (if c ≤ 290 then (if c ≤ 289 then 1513 else 3834) else 0) else (if c ≤ 292 then 2042 else 961))) else (if c ≤ 298 then (if c ≤ 296 then (if c ≤ 295 then (if c ≤ 294 then 0 else 550) else 2900) else (if c ≤ 297 then 0 else 1739)) else (if c ≤ 301 then (if c ≤ 300 then (if c ≤ 299 then 4115 else 0) else 1047) else (if c ≤ 302 then 2407 else 0)))) else (if c ≤ 313 then (if c ≤ 308 then (if c ≤ 306 then (if c ≤ 305 then (if c ≤ 304 then 717 else 2057) else 0) else (if c ≤ 307 then 2147 else 3137)) else (if c ≤ 311 then (if c ≤ 310 then (if c ≤ 309 then 0 else 1877) else 905) else (if c ≤ 312 then 0 else 804))) else (if c ≤ 318 then (if c ≤ 316 then (if c ≤ 315 then (if c ≤ 314 then 5678 else 0) else 1390) else (if c ≤ 317 then 3864 else 0)) else (if c ≤ 321 then (if c ≤ 320 then (if c ≤ 319 then 5367 else 952) else 0) else (if c ≤ 322 then 490 else 4504))))))

private def cert729B4 (c : ℕ) : ℕ :=
  (if c ≤ 364 then (if c ≤ 344 then (if c ≤ 334 then (if c ≤ 329 then (if c ≤ 326 then (if c ≤ 325 then (if c ≤ 324 then 0 else 2675) else 2764) else (if c ≤ 328 then (if c ≤ 327 then 0 else 1354) else 1920)) else (if c ≤ 332 then (if c ≤ 331 then (if c ≤ 330 then 0 else 744) else 2477) else (if c ≤ 333 then 0 else 4418))) else (if c ≤ 339 then (if c ≤ 337 then (if c ≤ 336 then (if c ≤ 335 then 2693 else 0) else 4630) else (if c ≤ 338 then 1658 else 0)) else (if c ≤ 342 then (if c ≤ 341 then (if c ≤ 340 then 896 else 3649) else 0) else (if c ≤ 343 then 1449 else 5182)))) else (if c ≤ 354 then (if c ≤ 349 then (if c ≤ 347 then (if c ≤ 346 then (if c ≤ 345 then 0 else 3294) else 934) else (if c ≤ 348 then 0 else 603)) else (if c ≤ 352 then (if c ≤ 351 then (if c ≤ 350 then 7445 else 0) else 2291) else (if c ≤ 353 then 2618 else 0))) else (if c ≤ 359 then (if c ≤ 357 then (if c ≤ 356 then (if c ≤ 355 then 1159 else 1749) else 0) else (if c ≤ 358 then 567 else 1775)) else (if c ≤ 362 then (if c ≤ 361 then (if c ≤ 360 then 0 else 3152) else 3352) else (if c ≤ 363 then 0 else 4377))))) else (if c ≤ 384 then (if c ≤ 374 then (if c ≤ 369 then (if c ≤ 367 then (if c ≤ 366 then (if c ≤ 365 then 1328 else 0) else 1095) else (if c ≤ 368 then 5108 else 0)) else (if c ≤ 372 then (if c ≤ 371 then (if c ≤ 370 then 1436 else 4056) else 0) else (if c ≤ 373 then 2081 else 1126))) else (if c ≤ 379 then (if c ≤ 377 then (if c ≤ 376 then (if c ≤ 375 then 0 else 574) else 4136) else (if c ≤ 378 then 0 else 1896)) else (if c ≤ 382 then (if c ≤ 381 then (if c ≤ 380 then 5140 else 0) else 985) else (if c ≤ 383 then 1326 else 0)))) else (if c ≤ 394 then (if c ≤ 389 then (if c ≤ 387 then (if c ≤ 386 then (if c ≤ 385 then 762 else 2384) else 0) else (if c ≤ 388 then 2266 else 2358)) else (if c ≤ 392 then (if c ≤ 391 then (if c ≤ 390 then 0 else 1451) else 889) else (if c ≤ 393 then 0 else 1114))) else (if c ≤ 399 then (if c ≤ 397 then (if c ≤ 396 then (if c ≤ 395 then 7594 else 0) else 1641) else (if c ≤ 398 then 4239 else 0)) else (if c ≤ 402 then (if c ≤ 401 then (if c ≤ 400 then 3335 else 802) else 0) else (if c ≤ 403 then 652 else 7017))))))

private def cert729B5 (c : ℕ) : ℕ :=
  (if c ≤ 445 then (if c ≤ 425 then (if c ≤ 415 then (if c ≤ 410 then (if c ≤ 407 then (if c ≤ 406 then (if c ≤ 405 then 0 else 1716) else 3763) else (if c ≤ 409 then (if c ≤ 408 then 0 else 1858) else 2384)) else (if c ≤ 413 then (if c ≤ 412 then (if c ≤ 411 then 0 else 1069) else 2096) else (if c ≤ 414 then 0 else 2961))) else (if c ≤ 420 then (if c ≤ 418 then (if c ≤ 417 then (if c ≤ 416 then 3185 else 0) else 4259) else (if c ≤ 419 then 1426 else 0)) else (if c ≤ 423 then (if c ≤ 422 then (if c ≤ 421 then 838 else 4635) else 0) else (if c ≤ 424 then 1482 else 6362)))) else (if c ≤ 435 then (if c ≤ 430 then (if c ≤ 428 then (if c ≤ 427 then (if c ≤ 426 then 0 else 2573) else 939) else (if c ≤ 429 then 0 else 808)) else (if c ≤ 433 then (if c ≤ 432 then (if c ≤ 431 then 5519 else 0) else 3491) else (if c ≤ 434 then 2600 else 0))) else (if c ≤ 440 then (if c ≤ 438 then (if c ≤ 437 then (if c ≤ 436 then 1691 else 1346) else 0) else (if c ≤ 439 then 611 else 2005)) else (if c ≤ 443 then (if c ≤ 442 then (if c ≤ 441 then 0 else 3292) else 2736) else (if c ≤ 444 then 0 else 5925))))) else (if c ≤ 465 then (if c ≤ 455 then (if c ≤ 450 then (if c ≤ 448 then (if c ≤ 447 then (if c ≤ 446 then 970 else 0) else 1551) else (if c ≤ 449 then 5553 else 0)) else (if c ≤ 453 then (if c ≤ 452 then (if c ≤ 451 then 1568 else 4028) else 0) else (if c ≤ 454 then 2201 else 1177))) else (if c ≤ 460 then (if c ≤ 458 then (if c ≤ 457 then (if c ≤ 456 then 0 else 504) else 3173) else (if c ≤ 459 then 0 else 1465)) else (if c ≤ 463 then (if c ≤ 462 then (if c ≤ 461 then 3578 else 0) else 1292) else (if c ≤ 464 then 1488 else 0)))) else (if c ≤ 475 then (if c ≤ 470 then (if c ≤ 468 then (if c ≤ 467 then (if c ≤ 466 then 602 else 2059) else 0) else (if c ≤ 469 then 2247 else 2658)) else (if c ≤ 473 then (if c ≤ 472 then (if c ≤ 471 then 0 else 2181) else 913) else (if c ≤ 474 then 0 else 1156))) else (if c ≤ 480 then (if c ≤ 478 then (if c ≤ 477 then (if c ≤ 476 then 5297 else 0) else 1658) else (if c ≤ 479 then 6856 else 0)) else (if c ≤ 483 then (if c ≤ 482 then (if c ≤ 481 then 3604 else 933) else 0) else (if c ≤ 484 then 582 else 5245))))))

private def cert729B6 (c : ℕ) : ℕ :=
  (if c ≤ 526 then (if c ≤ 506 then (if c ≤ 496 then (if c ≤ 491 then (if c ≤ 488 then (if c ≤ 487 then (if c ≤ 486 then 0 else 2042) else 3922) else (if c ≤ 490 then (if c ≤ 489 then 0 else 2083) else 2125)) else (if c ≤ 494 then (if c ≤ 493 then (if c ≤ 492 then 0 else 856) else 2816) else (if c ≤ 495 then 0 else 4345))) else (if c ≤ 501 then (if c ≤ 499 then (if c ≤ 498 then (if c ≤ 497 then 2360 else 0) else 3094) else (if c ≤ 500 then 1736 else 0)) else (if c ≤ 504 then (if c ≤ 503 then (if c ≤ 502 then 844 else 3844) else 0) else (if c ≤ 505 then 2113 else 6054)))) else (if c ≤ 516 then (if c ≤ 511 then (if c ≤ 509 then (if c ≤ 508 then (if c ≤ 507 then 0 else 2275) else 897) else (if c ≤ 510 then 0 else 569)) else (if c ≤ 514 then (if c ≤ 513 then (if c ≤ 512 then 4982 else 0) else 2438) else (if c ≤ 515 then 2578 else 0))) else (if c ≤ 521 then (if c ≤ 519 then (if c ≤ 518 then (if c ≤ 517 then 1218 else 1272) else 0) else (if c ≤ 520 then 536 else 1731)) else (if c ≤ 524 then (if c ≤ 523 then (if c ≤ 522 then 0 else 2289) else 3883) else (if c ≤ 525 then 0 else 2669))))) else (if c ≤ 546 then (if c ≤ 536 then (if c ≤ 531 then (if c ≤ 529 then (if c ≤ 528 then (if c ≤ 527 then 1585 else 0) else 1138) else (if c ≤ 530 then 3860 else 0)) else (if c ≤ 534 then (if c ≤ 533 then (if c ≤ 532 then 1595 else 4309) else 0) else (if c ≤ 535 then 2162 else 859))) else (if c ≤ 541 then (if c ≤ 539 then (if c ≤ 538 then (if c ≤ 537 then 0 else 553) else 2745) else (if c ≤ 540 then 0 else 1551)) else (if c ≤ 544 then (if c ≤ 543 then (if c ≤ 542 then 4945 else 0) else 1052) else (if c ≤ 545 then 1868 else 0)))) else (if c ≤ 556 then (if c ≤ 551 then (if c ≤ 549 then (if c ≤ 548 then (if c ≤ 547 then 787 else 2283) else 0) else (if c ≤ 550 then 2403 else 2712)) else (if c ≤ 554 then (if c ≤ 553 then (if c ≤ 552 then 0 else 2450) else 1124) else (if c ≤ 555 then 0 else 786))) else (if c ≤ 561 then (if c ≤ 559 then (if c ≤ 558 then (if c ≤ 557 then 5079 else 0) else 1397) else (if c ≤ 560 then 3670 else 0)) else (if c ≤ 564 then (if c ≤ 563 then (if c ≤ 562 then 4499 else 973) else 0) else (if c ≤ 565 then 475 else 4665))))))

private def cert729B7 (c : ℕ) : ℕ :=
  (if c ≤ 607 then (if c ≤ 587 then (if c ≤ 577 then (if c ≤ 572 then (if c ≤ 569 then (if c ≤ 568 then (if c ≤ 567 then 0 else 2229) else 3164) else (if c ≤ 571 then (if c ≤ 570 then 0 else 1242) else 1755)) else (if c ≤ 575 then (if c ≤ 574 then (if c ≤ 573 then 0 else 845) else 2236) else (if c ≤ 576 then 0 else 3769))) else (if c ≤ 582 then (if c ≤ 580 then (if c ≤ 579 then (if c ≤ 578 then 2554 else 0) else 3270) else (if c ≤ 581 then 2069 else 0)) else (if c ≤ 585 then (if c ≤ 584 then (if c ≤ 583 then 798 else 3447) else 0) else (if c ≤ 586 then 1621 else 5470)))) else (if c ≤ 597 then (if c ≤ 592 then (if c ≤ 590 then (if c ≤ 589 then (if c ≤ 588 then 0 else 3290) else 929) else (if c ≤ 591 then 0 else 697)) else (if c ≤ 595 then (if c ≤ 594 then (if c ≤ 593 then 9990 else 0) else 2120) else (if c ≤ 596 then 2935 else 0))) else (if c ≤ 602 then (if c ≤ 600 then (if c ≤ 599 then (if c ≤ 598 then 1220 else 1331) else 0) else (if c ≤ 601 then 541 else 1768)) else (if c ≤ 605 then (if c ≤ 604 then (if c ≤ 603 then 0 else 4062) else 2897) else (if c ≤ 606 then 0 else 3108))))) else (if c ≤ 627 then (if c ≤ 617 then (if c ≤ 612 then (if c ≤ 610 then (if c ≤ 609 then (if c ≤ 608 then 1210 else 0) else 1259) else (if c ≤ 611 then 5458 else 0)) else (if c ≤ 615 then (if c ≤ 614 then (if c ≤ 613 then 1399 else 3623) else 0) else (if c ≤ 616 then 2278 else 1252))) else (if c ≤ 622 then (if c ≤ 620 then (if c ≤ 619 then (if c ≤ 618 then 0 else 531) else 3168) else (if c ≤ 621 then 0 else 1527)) else (if c ≤ 625 then (if c ≤ 624 then (if c ≤ 623 then 4722 else 0) else 1025) else (if c ≤ 626 then 1356 else 0)))) else (if c ≤ 637 then (if c ≤ 632 then (if c ≤ 630 then (if c ≤ 629 then (if c ≤ 628 then 939 else 2371) else 0) else (if c ≤ 631 then 2553 else 2346)) else (if c ≤ 635 then (if c ≤ 634 then (if c ≤ 633 then 0 else 1626) else 919) else (if c ≤ 636 then 0 else 1107))) else (if c ≤ 642 then (if c ≤ 640 then (if c ≤ 639 then (if c ≤ 638 then 9059 else 0) else 1607) else (if c ≤ 641 then 4927 else 0)) else (if c ≤ 645 then (if c ≤ 644 then (if c ≤ 643 then 3009 else 828) else 0) else (if c ≤ 646 then 576 else 7735))))))

private def cert729B8 (c : ℕ) : ℕ :=
  (if c ≤ 688 then (if c ≤ 668 then (if c ≤ 658 then (if c ≤ 653 then (if c ≤ 650 then (if c ≤ 649 then (if c ≤ 648 then 0 else 1875) else 4514) else (if c ≤ 652 then (if c ≤ 651 then 0 else 1325) else 2233)) else (if c ≤ 656 then (if c ≤ 655 then (if c ≤ 654 then 0 else 1226) else 2286) else (if c ≤ 657 then 0 else 3241))) else (if c ≤ 663 then (if c ≤ 661 then (if c ≤ 660 then (if c ≤ 659 then 2661 else 0) else 5919) else (if c ≤ 662 then 1256 else 0)) else (if c ≤ 666 then (if c ≤ 665 then (if c ≤ 664 then 789 else 3624) else 0) else (if c ≤ 667 then 1717 else 7457)))) else (if c ≤ 678 then (if c ≤ 673 then (if c ≤ 671 then (if c ≤ 670 then (if c ≤ 669 then 0 else 3234) else 829) else (if c ≤ 672 then 0 else 742)) else (if c ≤ 676 then (if c ≤ 675 then (if c ≤ 674 then 7814 else 0) else 2798) else (if c ≤ 677 then 2725 else 0))) else (if c ≤ 683 then (if c ≤ 681 then (if c ≤ 680 then (if c ≤ 679 then 1405 else 1513) else 0) else (if c ≤ 682 then 544 else 1842)) else (if c ≤ 686 then (if c ≤ 685 then (if c ≤ 684 then 0 else 2919) else 2446) else (if c ≤ 687 then 0 else 4583))))) else (if c ≤ 708 then (if c ≤ 698 then (if c ≤ 693 then (if c ≤ 691 then (if c ≤ 690 then (if c ≤ 689 then 1111 else 0) else 1323) else (if c ≤ 692 then 5559 else 0)) else (if c ≤ 696 then (if c ≤ 695 then (if c ≤ 694 then 1576 else 4981) else 0) else (if c ≤ 697 then 2147 else 1017))) else (if c ≤ 703 then (if c ≤ 701 then (if c ≤ 700 then (if c ≤ 699 then 0 else 491) else 3082) else (if c ≤ 702 then 0 else 1615)) else (if c ≤ 706 then (if c ≤ 705 then (if c ≤ 704 then 3867 else 0) else 1091) else (if c ≤ 707 then 1730 else 0)))) else (if c ≤ 718 then (if c ≤ 713 then (if c ≤ 711 then (if c ≤ 710 then (if c ≤ 709 then 658 else 1956) else 0) else (if c ≤ 712 then 2951 else 2463)) else (if c ≤ 716 then (if c ≤ 715 then (if c ≤ 714 then 0 else 1826) else 957) else (if c ≤ 717 then 0 else 1025))) else (if c ≤ 723 then (if c ≤ 721 then (if c ≤ 720 then (if c ≤ 719 then 7576 else 0) else 1459) else (if c ≤ 722 then 5321 else 0)) else (if c ≤ 726 then (if c ≤ 725 then (if c ≤ 724 then 4489 else 865) else 0) else (if c ≤ 727 then 512 else 7388))))))

private def cert729Raw (c : ℕ) : ℕ :=
  if c ≤ 323 then
    if c ≤ 161 then
      if c ≤ 80 then cert729B0 c else cert729B1 c
    else
      if c ≤ 242 then cert729B2 c else cert729B3 c
  else
    if c ≤ 566 then
      if c ≤ 404 then cert729B4 c
      else if c ≤ 485 then cert729B5 c else cert729B6 c
    else
      if c ≤ 647 then cert729B7 c else cert729B8 c

def cert729 (x : ℕ) : ℕ :=
  cert729Raw (x % 729)

private def checkCert729At (c : ℕ) : Bool :=
  if c % 3 == 0 then true
  else
    let gc := cert729Raw c
    let g2 := cert729Raw ((2 * c) % 729)
    0 < gc &&
      if isSplit c then
        let base := ((2 * c - 1) / 3) % 243
        (10010 * gc ≤ 5946 * g2 + 13554 * cert729Raw base) &&
        (10010 * gc ≤ 5946 * g2 + 13554 * cert729Raw (base + 243)) &&
        (10010 * gc ≤ 5946 * g2 + 13554 * cert729Raw (base + 486))
      else
        10010 * gc ≤ 5946 * g2

private def checkCert729Chunk (base : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkCert729At (base + k) && checkCert729Chunk base k

private def checkCert729All : ℕ → Bool
  | 0 => true
  | b + 1 => checkCert729Chunk (27 * b) 27 && checkCert729All b

private theorem checkCert729All_true : checkCert729All 27 = true := by
  decide

private theorem checkCert729Chunk_of_lt {base n r : ℕ}
    (h : checkCert729Chunk base n = true) (hr : r < n) :
    checkCert729At (base + r) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkCert729Chunk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem checkCert729All_of_lt {B b : ℕ}
    (h : checkCert729All B = true) (hb : b < B) :
    checkCert729Chunk (27 * b) 27 = true := by
  induction B with
  | zero => omega
  | succ B ih =>
    simp only [checkCert729All, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem checkCert729At_of_lt {c : ℕ} (hc : c < 729) :
    checkCert729At c = true := by
  have hchunk := checkCert729All_of_lt checkCert729All_true (by omega : c / 27 < 27)
  have hat := checkCert729Chunk_of_lt hchunk (Nat.mod_lt c (by norm_num : 0 < 27))
  have heq : 27 * (c / 27) + c % 27 = c := Nat.div_add_mod c 27
  rwa [heq] at hat

theorem ae_three_quarters_le :
    (5946 : ℝ) / 10000 ≤ (2 : ℝ) ^ (-(3 : ℝ) / 4) := by
  have hpow : ((5946 : ℝ) / 10000) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ (-(3 : ℝ) / 4)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(3 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (-(3 : ℝ) / 4) * (4 : ℕ) = (-3 : ℤ) := by norm_num
    rw [hexp, Real.rpow_intCast]
    norm_num
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 4) := by positivity
  by_contra hlt
  push Not at hlt
  have hlt4 : ((2 : ℝ) ^ (-(3 : ℝ) / 4)) ^ (4 : ℕ) < ((5946 : ℝ) / 10000) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ hlt h2 (by norm_num)
  linarith

private theorem ao_three_quarters_le :
    (13554 : ℝ) / 10000 ≤ ((3 : ℝ) / 2) ^ ((3 : ℝ) / 4) := by
  have hpow : ((13554 : ℝ) / 10000) ^ (4 : ℕ) ≤ (((3 : ℝ) / 2) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast (((3 : ℝ) / 2) ^ ((3 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hexp : ((3 : ℝ) / 4) * (4 : ℕ) = (3 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  have h2 : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ ((3 : ℝ) / 4) := by positivity
  by_contra hlt
  push Not at hlt
  have hlt4 : (((3 : ℝ) / 2) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) < ((13554 : ℝ) / 10000) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ hlt h2 (by norm_num)
  linarith

/-- Uniform `ℋ²_{3/8}` wired-resistance bound on every `3`-free positive integer. -/
theorem wiredResistance_three_eighths_uniform :
    ∃ C_max : ℝ, 0 < C_max ∧
      ∀ (m N : ℕ), 0 < m → m % 3 ≠ 0 →
        wiredResistance (3 / 8) m N ≤ C_max * (m : ℝ) ^ (2 * ((3 : ℝ) / 8)) := by
  refine wiredResistance_le_of_linear_subeigenfunction (M := 729) (by decide) (by norm_num)
    (s := 3 / 8) (ae := 5946 / 10000) (ao := 13554 / 10000) (lam := 1001 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [show -2 * ((3 : ℝ) / 8) = -(3 : ℝ) / 4 by ring] using ae_three_quarters_le)
    (by simpa [show 2 * ((3 : ℝ) / 8) = (3 : ℝ) / 4 by ring] using ao_three_quarters_le)
    (fun x => (cert729 x : ℝ))
    (fun x => by simp [cert729])
    ?pos ?split ?even
  · intro c hc h3
    have hchk := checkCert729At_of_lt hc
    simp only [checkCert729At, show (c % 3 == 0) = false by simp [h3], Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have : 0 < cert729 c := by simp [cert729, Nat.mod_eq_of_lt hc, hchk.1]
    exact_mod_cast this
  · intro c hc hs j hj
    have h3 : c % 3 ≠ 0 := by rw [isSplit_iff] at hs; omega
    have hchk := checkCert729At_of_lt hc
    simp only [checkCert729At, show (c % 3 == 0) = false by simp [h3], Bool.false_eq_true,
      ↓reduceIte, hs, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hnat : 10010 * cert729 c ≤
        5946 * cert729 (2 * c) + 13554 * cert729 (((2 * c - 1) / 3) % 243 + j * 243) := by
      have hbase_lt : ((2 * c - 1) / 3) % 243 < 243 := Nat.mod_lt _ (by norm_num)
      have hmod_c : cert729 c = cert729Raw c := by simp [cert729, Nat.mod_eq_of_lt hc]
      have hmod_2c : cert729 (2 * c) = cert729Raw ((2 * c) % 729) := rfl
      rw [hmod_c, hmod_2c]
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · have hlt : ((2 * c - 1) / 3) % 243 < 729 := by omega
        simp only [cert729, zero_mul, add_zero, Nat.mod_eq_of_lt hlt]
        exact hchk.2.1.1
      · have hlt : ((2 * c - 1) / 3) % 243 + 243 < 729 := by omega
        simp only [cert729, one_mul, Nat.mod_eq_of_lt hlt]
        exact hchk.2.1.2
      · have hlt : ((2 * c - 1) / 3) % 243 + 486 < 729 := by omega
        simp only [cert729, show 2 * 243 = 486 by norm_num, Nat.mod_eq_of_lt hlt]
        exact hchk.2.2
    have hreal : (10010 : ℝ) * (cert729 c : ℝ) ≤
        5946 * (cert729 (2 * c) : ℝ) +
          13554 * (cert729 (((2 * c - 1) / 3) % (729 / 3) + j * (729 / 3)) : ℝ) := by
      exact_mod_cast hnat
    linarith
  · intro c hc h3 hs
    have hchk := checkCert729At_of_lt hc
    simp only [checkCert729At, show (c % 3 == 0) = false by simp [h3], Bool.false_eq_true,
      ↓reduceIte, hs, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hnat : 10010 * cert729 c ≤ 5946 * cert729 (2 * c) := by
      have hmod_c : cert729 c = cert729Raw c := by simp [cert729, Nat.mod_eq_of_lt hc]
      rw [hmod_c]; exact hchk.2
    have hreal : (10010 : ℝ) * (cert729 c : ℝ) ≤ 5946 * (cert729 (2 * c) : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- **Main Theorem (Unconditional Component-Zeta Divergence `ζ_{C(n)}(3/4) = ∞`):**
For every positive integer `n > 0`, the Collatz grand-orbit component
`CollatzComponent n` under literal `Collatz.step` satisfies:
1. Logarithmic partial-sum lower bound at exponent `3/4`:
   `∃ r₀ > 0, ∃ c > 0, ∀ M : ℕ, ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ CollatzComponent n ∧ v ≤ 2^M * r₀) ∧ c * (M + 1) ≤ ∑ v ∈ S, v^{-3/4}`;
2. Divergence of the component zeta series at `3/4`:
   `¬ Summable (fun m : CollatzComponent n => (m.1 : ℝ) ^ (-(3 : ℝ) / 4))`. -/
theorem collatz_component_zeta_diverges_three_quarters {n : ℕ} (hn : 0 < n) :
    (∃ r₀ : ℕ, 0 < r₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, ∃ S : Finset ℕ,
      (∀ v ∈ S, v ∈ CollatzComponent n ∧ v ≤ 2 ^ M * r₀) ∧
      c * ((M + 1 : ℕ) : ℝ) ≤ ∑ v ∈ S, (v : ℝ) ^ (-(3 : ℝ) / 4)) ∧
    ¬ Summable (fun m : CollatzComponent n => (m.1 : ℝ) ^ (-(3 : ℝ) / 4)) := by
  obtain ⟨r₀, hr₀, h3, hr₀C, hacyc⟩ := exists_acyclic_threeFree_root hn
  obtain ⟨C_max, hCmax, hbound⟩ := wiredResistance_three_eighths_uniform
  let C₀ : ℝ := C_max * (r₀ : ℝ) ^ (2 * ((3 : ℝ) / 8))
  have hC₀ : 0 < C₀ := mul_pos hCmax (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr₀) _)
  have hres := not_summable_of_uniform_resistance_bound hr₀ h3 hr₀C hacyc hC₀
    (fun N => hbound r₀ N hr₀ h3)
  have hexp : (-2 * ((3 : ℝ) / 8)) = -(3 : ℝ) / 4 := by ring
  rw [hexp] at hres
  refine ⟨⟨r₀, hr₀, C₀⁻¹, inv_pos.mpr hC₀, fun M => ?_⟩, hres.2⟩
  obtain ⟨S, hS1, hS2⟩ := hres.1 M
  refine ⟨S, hS1, ?_⟩
  rwa [div_eq_mul_inv, mul_comm] at hS2

/-! ## Exact Finite-Level Cartier–Furstenberg `L²`-Duality -/

/-- The Haar-averaged Cartier–Furstenberg eigenvalue `Λ(s) = 2^{-2s} (1 + 3^{2s - 1})`. -/
noncomputable def haarEigenvalue (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (-2 * s) * (1 + (3 : ℝ) ^ (2 * s - 1))

/-- The exact finite-level Cartier resistance transfer operator on `3`-free residues mod `M`:
`(cartierTransferOp s M g)(a) = 2^{-2s} g(2a mod M) + 1_{isSplit a} (3/2)^{2s} g((2a-1)/3 mod (M/3))`. -/
noncomputable def cartierTransferOp (s : ℝ) (M : ℕ) (g : ℕ → ℝ) (a : ℕ) : ℝ :=
  (2 : ℝ) ^ (-2 * s) * g ((2 * a) % M) +
    if isSplit a then ((3 : ℝ) / 2) ^ (2 * s) * g (((2 * a - 1) / 3) % (M / 3)) else 0

/-- The exact finite-level Furstenberg IFS Markov operator `P_s` on `3`-free residues mod `M`
(with `p₀ = 1/(1 + 3^{2s-1})`, `p₁ = 3^{2s-1}/(1 + 3^{2s-1})`). -/
noncomputable def furstenbergIFS (s : ℝ) (M : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  let inv2 := (M + 1) / 2
  let p0 := (1 : ℝ) / (1 + (3 : ℝ) ^ (2 * s - 1))
  let p1 := (3 : ℝ) ^ (2 * s - 1) / (1 + (3 : ℝ) ^ (2 * s - 1))
  p0 * f ((inv2 * y) % M) + p1 * f ((inv2 * (3 * y + 1)) % M)

/-- **Exact Finite-Level Cartier–Furstenberg `L²`-Duality:**
For every odd `M` with `9 ∣ M`, every `s : ℝ`, every `f : ℕ → ℝ`, and every
`g : ℕ → ℝ` periodic modulo `M / 3`, the inner product of `furstenbergIFS s M f`
with `g` over `A_M = {a < M | 3 ∤ a}` equals `(haarEigenvalue s)⁻¹` times the
inner product of `f` with `cartierTransferOp s M g` over `A_M`. -/
theorem cartier_furstenberg_duality {M : ℕ} (hM9 : 9 ∣ M) (hM_odd : Odd M) (s : ℝ)
    (f g : ℕ → ℝ) (hg_coarse : ∀ x, g (x % (M / 3)) = g x) :
    let A := (Finset.range M).filter fun a => a % 3 ≠ 0
    ∑ y ∈ A, furstenbergIFS s M f y * g y =
      (haarEigenvalue s)⁻¹ * ∑ a ∈ A, f a * cartierTransferOp s M g a := by
  intro A
  obtain ⟨K, rfl⟩ := hM9
  have hK_odd : Odd K := by
    obtain ⟨t, ht⟩ := hM_odd
    refine ⟨(K - 1) / 2, ?_⟩; omega
  have hK_pos : 0 < K := by obtain ⟨t, rfl⟩ := hK_odd; omega
  have hM_pos : 0 < 9 * K := by omega
  have hM3 : 9 * K / 3 = 3 * K := by omega
  let inv2 : ℕ := (9 * K + 1) / 2
  have h2inv : 2 * inv2 % (9 * K) = 1 % (9 * K) := by
    obtain ⟨t, ht⟩ := hM_odd
    have hinv_eq : 2 * inv2 = 9 * K + 1 := by dsimp only [inv2]; omega
    rw [hinv_eq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  have hden_pos : (0 : ℝ) < 1 + (3 : ℝ) ^ (2 * s - 1) := by positivity
  have hsum_split : ∑ y ∈ A, furstenbergIFS s (9 * K) f y * g y =
      ((1 : ℝ) / (1 + (3 : ℝ) ^ (2 * s - 1))) * ∑ y ∈ A, f ((inv2 * y) % (9 * K)) * g y +
      ((3 : ℝ) ^ (2 * s - 1) / (1 + (3 : ℝ) ^ (2 * s - 1))) *
        ∑ y ∈ A, f ((inv2 * (3 * y + 1)) % (9 * K)) * g y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold furstenbergIFS; dsimp only; ring
  have hterm1 : ∑ y ∈ A, f ((inv2 * y) % (9 * K)) * g y =
      ∑ a ∈ A, f a * g ((2 * a) % (9 * K)) := by
    refine Finset.sum_bij (fun y _ => (inv2 * y) % (9 * K)) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [A, Finset.mem_filter, Finset.mem_range] at hy ⊢
      refine ⟨Nat.mod_lt _ hM_pos, ?_⟩
      have h2m : (2 * ((inv2 * y) % (9 * K))) % (9 * K) = y := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, h2inv,
          ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt hy.1]
      intro h0
      have h3m : (2 * ((inv2 * y) % (9 * K))) % 3 = 0 := by omega
      have h3y : (2 * ((inv2 * y) % (9 * K))) % 3 = y % 3 := by
        have hdvd3 : 3 ∣ 9 * K := ⟨3 * K, by ring⟩
        rw [← Nat.mod_mod_of_dvd (2 * ((inv2 * y) % (9 * K))) hdvd3, h2m]
      omega
    · intro y₁ hy₁ y₂ hy₂ heq
      simp only [A, Finset.mem_filter, Finset.mem_range] at hy₁ hy₂
      have h1 : (2 * ((inv2 * y₁) % (9 * K))) % (9 * K) = y₁ := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, h2inv,
          ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt hy₁.1]
      have h2 : (2 * ((inv2 * y₂) % (9 * K))) % (9 * K) = y₂ := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, h2inv,
          ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt hy₂.1]
      rw [← h1, ← h2, heq]
    · intro a ha
      simp only [A, Finset.mem_filter, Finset.mem_range] at ha
      refine ⟨(2 * a) % (9 * K), ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ hM_pos, ?_⟩
        rw [Nat.mod_mod_of_dvd _ ⟨3 * K, by ring⟩]; omega
      · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm inv2 2, Nat.mul_mod,
          h2inv, ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt ha.1]
    · intro y hy
      simp only [A, Finset.mem_filter, Finset.mem_range] at hy
      have h1 : (2 * ((inv2 * y) % (9 * K))) % (9 * K) = y := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, h2inv,
          ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt hy.1]
      rw [h1]
  let Asplit : Finset ℕ := A.filter fun a => isSplit a = true
  let Acoarse : Finset ℕ := (Finset.range (3 * K)).filter fun r => r % 3 ≠ 0
  have hterm2_coarse : ∑ y ∈ A, f ((inv2 * (3 * y + 1)) % (9 * K)) * g y =
      3 * ∑ r ∈ Acoarse, f ((inv2 * (3 * r + 1)) % (9 * K)) * g r := by
    let φ : ℕ × ℕ → ℕ := fun p => p.1 + p.2 * (3 * K)
    have hbij : ∑ y ∈ A, f ((inv2 * (3 * y + 1)) % (9 * K)) * g y =
        ∑ p ∈ Acoarse ×ˢ Finset.range 3, f ((inv2 * (3 * φ p + 1)) % (9 * K)) * g (φ p) := by
      symm
      refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
      · intro ⟨r, j⟩ hp
        simp only [Finset.mem_product, Acoarse, Finset.mem_filter, Finset.mem_range, A, φ] at hp ⊢
        refine ⟨by nlinarith, ?_⟩
        rw [show j * (3 * K) = 3 * (j * K) by ring, Nat.add_mul_mod_self_left]
        exact hp.1.2
      · intro ⟨r₁, j₁⟩ hp₁ ⟨r₂, j₂⟩ hp₂ heq
        simp only [Finset.mem_product, Acoarse, Finset.mem_filter, Finset.mem_range, φ] at hp₁ hp₂ heq
        have : r₁ = r₂ := by
          have := congrArg (· % (3 * K)) heq
          simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1.1,
            Nat.mod_eq_of_lt hp₂.1.1] at this
          exact this
        subst this
        have : j₁ = j₂ := by nlinarith
        subst this; rfl
      · intro y hy
        simp only [A, Finset.mem_filter, Finset.mem_range] at hy
        refine ⟨(y % (3 * K), y / (3 * K)), ?_, ?_⟩
        · simp only [Finset.mem_product, Acoarse, Finset.mem_filter, Finset.mem_range]
          refine ⟨⟨Nat.mod_lt _ (by omega), ?_⟩, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)⟩
          rw [Nat.mod_mod_of_dvd _ ⟨K, by ring⟩]; exact hy.2
        · dsimp only [φ]
          have := Nat.div_add_mod y (3 * K)
          linarith
      · intro _ _; rfl
    rw [hbij, Finset.sum_product_right]
    have hconst : ∀ j ∈ Finset.range 3,
        (∑ r ∈ Acoarse, f ((inv2 * (3 * (r + j * (3 * K)) + 1)) % (9 * K)) *
          g (r + j * (3 * K))) =
        ∑ r ∈ Acoarse, f ((inv2 * (3 * r + 1)) % (9 * K)) * g r := by
      intro j _
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : (inv2 * (3 * (r + j * (3 * K)) + 1)) % (9 * K) =
          (inv2 * (3 * r + 1)) % (9 * K) := by
        have : inv2 * (3 * (r + j * (3 * K)) + 1) = inv2 * (3 * r + 1) + (9 * K) * (inv2 * j) := by
          ring
        rw [this, Nat.add_mul_mod_self_left]
      have h2 : g (r + j * (3 * K)) = g r := by
        rw [← hg_coarse (r + j * (3 * K)), ← hg_coarse r, hM3, Nat.add_mul_mod_self_right]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_ofNat]
  have hterm2_bij : ∑ r ∈ Acoarse, f ((inv2 * (3 * r + 1)) % (9 * K)) * g r =
      ∑ a ∈ Asplit, f a * g (((2 * a - 1) / 3) % (3 * K)) := by
    refine Finset.sum_bij (fun r _ => (inv2 * (3 * r + 1)) % (9 * K)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Acoarse, Asplit, A, Finset.mem_filter, Finset.mem_range] at hr ⊢
      have ha_lt : (inv2 * (3 * r + 1)) % (9 * K) < 9 * K := Nat.mod_lt _ hM_pos
      have h2a : (2 * ((inv2 * (3 * r + 1)) % (9 * K))) % (9 * K) = 3 * r + 1 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, h2inv,
          ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt (by omega)]
      have h2a9 : (2 * ((inv2 * (3 * r + 1)) % (9 * K))) % 9 = (3 * r + 1) % 9 := by
        rw [← Nat.mod_mod_of_dvd _ ⟨K, rfl⟩, h2a]
      have hsplit : isSplit ((inv2 * (3 * r + 1)) % (9 * K)) = true := by
        rw [isSplit_iff]; omega
      refine ⟨⟨ha_lt, ?_⟩, hsplit⟩
      rw [isSplit_iff] at hsplit; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Acoarse, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      have h1 : (2 * ((inv2 * (3 * r₁ + 1)) % (9 * K))) % (9 * K) = 3 * r₁ + 1 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, h2inv,
          ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt (by omega)]
      have h2 : (2 * ((inv2 * (3 * r₂ + 1)) % (9 * K))) % (9 * K) = 3 * r₂ + 1 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, h2inv,
          ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt (by omega)]
      have : 3 * r₁ + 1 = 3 * r₂ + 1 := by rw [← h1, ← h2, heq]
      omega
    · intro a ha
      simp only [Asplit, A, Finset.mem_filter, Finset.mem_range] at ha
      have hs := ha.2
      rw [isSplit_iff] at hs
      let r := ((2 * a - 1) / 3) % (3 * K)
      have hr_mod : (3 * r + 1) % (9 * K) = (2 * a) % (9 * K) := by
        have h3eq : 3 * ((2 * a - 1) / 3) + 1 = 2 * a := by omega
        have hq : 3 * r + 1 + 9 * K * (((2 * a - 1) / 3) / (3 * K)) = 2 * a := by
          have hdm := Nat.div_add_mod ((2 * a - 1) / 3) (3 * K)
          have h3dm : 3 * (3 * K * (((2 * a - 1) / 3) / (3 * K)) + r) = 3 * ((2 * a - 1) / 3) := by
            dsimp only [r]; rw [hdm]
          have hmul9 : 9 * K * (((2 * a - 1) / 3) / (3 * K)) =
              3 * (3 * K * (((2 * a - 1) / 3) / (3 * K))) := by ring
          omega
        rw [← hq, Nat.add_mul_mod_self_left]
      refine ⟨r, ?_, ?_⟩
      · simp only [Acoarse, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (by omega), ?_⟩
        dsimp only [r]
        rw [Nat.mod_mod_of_dvd _ ⟨K, by ring⟩]; omega
      · rw [Nat.mul_mod, hr_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm inv2 2, Nat.mul_mod,
          h2inv, ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt ha.1.1]
    · intro r hr
      simp only [Acoarse, Finset.mem_filter, Finset.mem_range] at hr
      have h2a : (2 * ((inv2 * (3 * r + 1)) % (9 * K))) % (9 * K) = 3 * r + 1 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, h2inv,
          ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt (by omega)]
      have ha_pos : 0 < (inv2 * (3 * r + 1)) % (9 * K) := by
        by_contra h0; push Not at h0
        have : (inv2 * (3 * r + 1)) % (9 * K) = 0 := by omega
        rw [this] at h2a; simp at h2a
      have hdiv_eq : ((2 * ((inv2 * (3 * r + 1)) % (9 * K)) - 1) / 3) % (3 * K) = r := by
        let a := (inv2 * (3 * r + 1)) % (9 * K)
        have h2a_div := (Nat.div_add_mod (2 * a) (9 * K)).symm
        rw [h2a] at h2a_div
        have h93 : 9 * K * (2 * a / (9 * K)) = 3 * (3 * K * (2 * a / (9 * K))) := by ring
        have hsub : 2 * a - 1 = 3 * (3 * K * (2 * a / (9 * K)) + r) := by omega
        rw [hsub, Nat.mul_div_right _ (by norm_num : 0 < 3), Nat.mul_add_mod,
          Nat.mod_eq_of_lt hr.1]
      rw [hdiv_eq]
  have hterm2_if : ∑ a ∈ Asplit, f a * g (((2 * a - 1) / 3) % (3 * K)) =
      ∑ a ∈ A, f a * (if isSplit a then g (((2 * a - 1) / 3) % (3 * K)) else 0) := by
    have hrhs : ∑ a ∈ A, f a * (if isSplit a = true then g (((2 * a - 1) / 3) % (3 * K)) else 0) =
        ∑ a ∈ A, if isSplit a = true then f a * g (((2 * a - 1) / 3) % (3 * K)) else 0 :=
      Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    rw [hrhs, ← Finset.sum_filter]
  have hsum_rhs : ∑ a ∈ A, f a * cartierTransferOp s (9 * K) g a =
      (2 : ℝ) ^ (-2 * s) * ∑ a ∈ A, f a * g ((2 * a) % (9 * K)) +
      ((3 : ℝ) / 2) ^ (2 * s) * ∑ a ∈ A, f a * (if isSplit a then g (((2 * a - 1) / 3) % (3 * K)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold cartierTransferOp
    rw [hM3]
    split_ifs <;> ring
  rw [hsum_split, hterm1, hterm2_coarse, hterm2_bij, hterm2_if, hsum_rhs]
  unfold haarEigenvalue
  have h3pow : (3 : ℝ) * (3 : ℝ) ^ (2 * s - 1) = (3 : ℝ) ^ (2 * s) := calc
    (3 : ℝ) * (3 : ℝ) ^ (2 * s - 1) = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (2 * s - 1) := by
      rw [Real.rpow_one]
    _ = (3 : ℝ) ^ (1 + (2 * s - 1)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 3) _ _).symm
    _ = (3 : ℝ) ^ (2 * s) := by congr 1; ring
  have h32pow : (2 : ℝ) ^ (-2 * s) * (3 : ℝ) ^ (2 * s) = ((3 : ℝ) / 2) ^ (2 * s) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_mul, mul_comm]
  have h2s_ne : (2 : ℝ) ^ (-2 * s) ≠ 0 := by positivity
  rw [← h32pow, ← h3pow]
  field_simp [hden_pos.ne', h2s_ne]

/-! ## Public exports of the verified mod-`729` certificate -/

theorem cert729_mod (x : ℕ) : cert729 (x % 729) = cert729 x := by
  simp [cert729]

theorem cert729_pos_of_not_dvd_three {c : ℕ} (hc : c < 729) (h3 : c % 3 ≠ 0) :
    0 < cert729 c := by
  have hchk := checkCert729At_of_lt hc
  simp only [checkCert729At, show (c % 3 == 0) = false by simp [h3], Bool.false_eq_true,
    ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  simpa [cert729, Nat.mod_eq_of_lt hc] using hchk.1

theorem cert729_split_ineq {c j : ℕ} (hc : c < 729) (hs : isSplit c = true) (hj : j < 3) :
    10010 * cert729 c ≤
      5946 * cert729 (2 * c) + 13554 * cert729 (((2 * c - 1) / 3) % 243 + j * 243) := by
  have h3 : c % 3 ≠ 0 := by rw [isSplit_iff] at hs; omega
  have hchk := checkCert729At_of_lt hc
  simp only [checkCert729At, show (c % 3 == 0) = false by simp [h3], Bool.false_eq_true,
    ↓reduceIte, hs, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hbase_lt : ((2 * c - 1) / 3) % 243 < 243 := Nat.mod_lt _ (by norm_num)
  have hmod_c : cert729 c = cert729Raw c := by simp [cert729, Nat.mod_eq_of_lt hc]
  have hmod_2c : cert729 (2 * c) = cert729Raw ((2 * c) % 729) := rfl
  rw [hmod_c, hmod_2c]
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj_cases with rfl | rfl | rfl
  · have hlt : ((2 * c - 1) / 3) % 243 < 729 := by omega
    simp only [cert729, zero_mul, add_zero, Nat.mod_eq_of_lt hlt]
    exact hchk.2.1.1
  · have hlt : ((2 * c - 1) / 3) % 243 + 243 < 729 := by omega
    simp only [cert729, one_mul, Nat.mod_eq_of_lt hlt]
    exact hchk.2.1.2
  · have hlt : ((2 * c - 1) / 3) % 243 + 486 < 729 := by omega
    simp only [cert729, show 2 * 243 = 486 by norm_num, Nat.mod_eq_of_lt hlt]
    exact hchk.2.2

theorem cert729_nonsplit_ineq {c : ℕ} (hc : c < 729) (h3 : c % 3 ≠ 0) (hs : isSplit c = false) :
    10010 * cert729 c ≤ 5946 * cert729 (2 * c) := by
  have hchk := checkCert729At_of_lt hc
  simp only [checkCert729At, show (c % 3 == 0) = false by simp [h3], Bool.false_eq_true,
    ↓reduceIte, hs, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hmod_c : cert729 c = cert729Raw c := by simp [cert729, Nat.mod_eq_of_lt hc]
  have hmod_2c : cert729 (2 * c) = cert729Raw ((2 * c) % 729) := rfl
  rw [hmod_c, hmod_2c]
  exact hchk.2

end Langlands.CartierComponentZeta
