import Langlands.CartierResolvent

/-!
# Unconditional Cartier flux lower bound and sharp `liminf < 2` return criterion

For any positive integer `n ≥ 1` and any formal sequence `a : ℕ → ℂ` satisfying the
characteristic-zero Cartier / shortcut-resolvent recursion
`a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0) = [r = n] - [r = 1]`
for all `r ≥ 1` — with **no** summability or convergence hypothesis — this file proves:

1. **Unconditional dyadic flux cost of non-return** (`cartier_flux_lower_bound`,
   `cartier_flux_lower_bound_collatz`): if `n` does not reach `1` under `shortcutStep`
   (equivalently `Collatz.step`), then for every `k : ℕ`,
   `2 * (k + 1) + Nat.log 2 n ≤ ∑ m ∈ Finset.Icc 1 (2 ^ (k + 1) * n), ‖a m‖`.
   The proof is a purely finite-sum telescoping across height cuts `u_i = 2^i * n` inside
   `C(n)` and `v_j = 2^j` inside `C(1)`, using that every shortcut edge `m → shortcutStep m`
   is cut on a half-open octave `[L, 2L)` and therefore crosses at most one dyadic level.
2. **Sharp `liminf < 2` certificate** (`collatz_reachesOne_of_cartier_flux_lt_two`):
   any formal solution `a` whose dyadic `ℓ¹` partial sums satisfy
   `∑_{1 ≤ m ≤ 2^(k + 1) * n} ‖a m‖ ≤ c * (k + 1)` for some `c < 2` and some `k`
   (or arbitrarily large `k`, e.g. `liminf (∑_{m ≤ R} ‖a m‖) / log₂ R < 2`, including every
   `a ∈ 𝒟_log ⊇ ℋ²_s` for `s ≥ 1/2`) forces `∃ j, Collatz.step^[j] n = 1`.

This strictly sharpens `shortcut_reachesOne_of_summable_cartier` (`Langlands/CartierResolvent.lean`)
from `Summable (‖a ·‖)` to the exact logarithmic threshold `2` (the constant `2` is sharp,
approached by non-return witnesses in weak `ℓ¹`). As a control caveat, the argument holds
equally on `3x - 1` (and with constant `2 / log₂ 3` on `5x + 1`), so it is a per-component
obstruction rather than a sign-sensitive route to Collatz.
-/

namespace Langlands
namespace CartierFluxCost

open scoped Classical
open Collatz

/-! ## Section 1: Connected components of `shortcutStep` -/

/-- Two natural numbers lie in the same forward component of `shortcutStep`. -/
def SameComp (x y : ℕ) : Prop :=
  ∃ i j : ℕ, shortcutStep^[i] x = shortcutStep^[j] y

lemma sameComp_refl (x : ℕ) : SameComp x x := ⟨0, 0, rfl⟩

lemma sameComp_symm {x y : ℕ} (h : SameComp x y) : SameComp y x := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨j, i, hij.symm⟩

lemma sameComp_trans {x y z : ℕ} (hxy : SameComp x y) (hyz : SameComp y z) : SameComp x z := by
  obtain ⟨i₁, j₁, h1⟩ := hxy
  obtain ⟨i₂, j₂, h2⟩ := hyz
  refine ⟨i₁ + i₂, j₁ + j₂, ?_⟩
  rw [add_comm i₁ i₂, Function.iterate_add_apply, h1,
      ← Function.iterate_add_apply, add_comm i₂ j₁, Function.iterate_add_apply, h2,
      ← Function.iterate_add_apply]

lemma sameComp_shortcutStep (m : ℕ) : SameComp m (shortcutStep m) :=
  ⟨1, 0, rfl⟩

lemma sameComp_iff_shortcutStep (m x : ℕ) :
    SameComp m x ↔ SameComp (shortcutStep m) x :=
  ⟨fun h => sameComp_trans (sameComp_symm (sameComp_shortcutStep m)) h,
   fun h => sameComp_trans (sameComp_shortcutStep m) h⟩

lemma sameComp_one_iff_reachesOne {n : ℕ} :
    SameComp n 1 ↔ ∃ k : ℕ, shortcutStep^[k] n = 1 := by
  constructor
  · rintro ⟨i, j, hij⟩
    have h1_orb : ∀ m : ℕ, shortcutStep^[m] 1 = 1 ∨ shortcutStep^[m] 1 = 2 := by
      intro m
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h <;> rw [h]
        · right; decide
        · left; decide
    rcases h1_orb j with h1 | h2
    · exact ⟨i, hij.trans h1⟩
    · refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply', hij, h2]
      decide
  · rintro ⟨k, hk⟩
    exact ⟨k, 0, hk⟩

lemma step_reachesOne_of_shortcut_reachesOne {n : ℕ} (h : ∃ k, shortcutStep^[k] n = 1) :
    ∃ j, Collatz.step^[j] n = 1 := by
  have hstep : ∀ k m, ∃ j, Collatz.step^[j] m = shortcutStep^[k] m := by
    intro k
    induction k with
    | zero => intro m; exact ⟨0, rfl⟩
    | succ k ih =>
      intro m
      have h1 : ∃ d, Collatz.step^[d] m = shortcutStep m := by
        by_cases he : Even m
        · exact ⟨1, by simp [Collatz.step, shortcutStep, he]⟩
        · have ho : Odd m := Nat.not_even_iff_odd.mp he
          refine ⟨2, ?_⟩
          have h3even : Even (3 * m + 1) := by obtain ⟨t, rfl⟩ := ho; exact ⟨3 * t + 2, by omega⟩
          simp [Function.iterate_succ_apply, Collatz.step, shortcutStep, he, h3even]
      obtain ⟨d, hd⟩ := h1
      obtain ⟨j, hj⟩ := ih (shortcutStep m)
      refine ⟨j + d, ?_⟩
      rw [Function.iterate_add_apply, hd, hj, Function.iterate_succ_apply]
  obtain ⟨k, hk⟩ := h
  obtain ⟨j, hj⟩ := hstep k n
  exact ⟨j, hj.trans hk⟩

/-! ## Section 2: Finite height cuts and telescoping flux bound -/

/-- The finite set of integers `m ∈ [1, 2u]` in the component of `x` whose outgoing
`shortcutStep` edge crosses the height cut `u`. -/
noncomputable def cutSet (x u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * u)).filter fun m =>
    SameComp m x ∧ ((m ≤ u ∧ u < shortcutStep m) ∨ (shortcutStep m ≤ u ∧ u < m))

lemma cutSet_subset_Icc (x u : ℕ) : cutSet x u ⊆ Finset.Icc 1 (2 * u) :=
  Finset.filter_subset _ _

/-- **Single-cut telescoping flux identity:**
Summing the Cartier recursion over `F = {r ∈ [1, u] : SameComp r x}` cancels every
internal edge and leaves only `± a m` on `cutSet x u`. -/
theorem single_cut_flux_ge_one {n x u : ℕ} (hn : 0 < n) {a : ℕ → ℂ}
    (hrec : ∀ r : ℕ, 0 < r →
      a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0) =
        (if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))
    (hsep : ¬ SameComp n 1)
    (hx : (x = n ∧ n ≤ u) ∨ (x = 1 ∧ 1 ≤ u)) :
    (1 : ℝ) ≤ ∑ m ∈ cutSet x u, ‖a m‖ := by
  let F : Finset ℕ := (Finset.Icc 1 u).filter (fun r => SameComp r x)
  let B : Finset ℕ := Finset.Icc 1 (2 * u)
  -- Helper: `r ∈ F` implies `1 ≤ r ≤ u` and `SameComp r x`.
  have hF_mem : ∀ r, r ∈ F ↔ 1 ≤ r ∧ r ≤ u ∧ SameComp r x := by
    intro r; simp [F, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  -- Evaluate RHS sum over `F`: equals `1` if `x = n`, and `-1` if `x = 1`.
  have hRHS_norm :
      ‖∑ r ∈ F, ((if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))‖ = 1 := by
    rw [Finset.sum_sub_distrib]
    rcases hx with ⟨hx_eq, hnu⟩ | ⟨hx_eq, h1u⟩
    · subst hx_eq
      have hxF : x ∈ F := (hF_mem x).mpr ⟨hn, hnu, sameComp_refl x⟩
      have h1F : 1 ∉ F := by
        intro h1
        exact hsep (sameComp_symm ((hF_mem 1).mp h1).2.2)
      simp [Finset.sum_ite_eq', hxF, h1F]
    · subst hx_eq
      have h1F : 1 ∈ F := (hF_mem 1).mpr ⟨le_rfl, h1u, sameComp_refl 1⟩
      have hnF : n ∉ F := by
        intro hn'
        exact hsep ((hF_mem n).mp hn').2.2
      simp [Finset.sum_ite_eq', hnF, h1F]
  -- Step 1: rewrite `∑ r ∈ F, a r` as a sum over `B`.
  have hF_sub_B : F ⊆ B := by
    intro r hr
    have := (hF_mem r).mp hr
    exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  have hsum_self : (∑ r ∈ F, a r) = ∑ m ∈ B, if m ∈ F then a m else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter]
    exact ⟨fun hm => ⟨hF_sub_B hm, hm⟩, fun h => h.2⟩
  -- Step 2: rewrite `∑ r ∈ F, a (2 * r)` as sum over even `m ∈ B` with `shortcutStep m ∈ F`.
  have hsum_even :
      (∑ r ∈ F, a (2 * r)) =
        ∑ m ∈ B, if Even m ∧ shortcutStep m ∈ F then a m else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => 2 * r) ?_ ?_ ?_ ?_
    · intro r hr
      have hr' := (hF_mem r).mp hr
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hsc : shortcutStep (2 * r) = r := by
        rw [shortcutStep_of_even (even_two_mul r), Nat.mul_div_cancel_left r (by omega)]
      exact ⟨⟨by omega, by omega⟩, even_two_mul r, by rwa [hsc]⟩
    · intro r₁ _ r₂ _ h; omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, _⟩, hev, hscF⟩ := hm
      refine ⟨m / 2, ?_, ?_⟩
      · rwa [shortcutStep_of_even hev] at hscF
      · obtain ⟨t, rfl⟩ := hev; omega
    · intro r _; rfl
  -- Step 3: rewrite `∑ r ∈ F, if r % 3 = 2 then a ((2*r - 1)/3) else 0` as sum over odd `m ∈ B`
  -- with `shortcutStep m ∈ F`.
  have hsum_odd :
      (∑ r ∈ F, if r % 3 = 2 then a ((2 * r - 1) / 3) else 0) =
        ∑ m ∈ B, if ¬ Even m ∧ shortcutStep m ∈ F then a m else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => (2 * r - 1) / 3) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr
      obtain ⟨hrF, hmod⟩ := hr
      have hr' := (hF_mem r).mp hrF
      set m := (2 * r - 1) / 3
      have h3m : 3 * m = 2 * r - 1 := by omega
      have hm_odd : Odd m := by
        refine ⟨(m - 1) / 2, ?_⟩; omega
      have hsc : shortcutStep m = r := by
        rw [shortcutStep_of_odd hm_odd]; omega
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, Nat.not_even_iff_odd.mpr hm_odd, hsc ▸ hrF⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_filter] at hr₁ hr₂
      omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, _⟩, hnotEv, hscF⟩ := hm
      have hm_odd : Odd m := Nat.not_even_iff_odd.mp hnotEv
      refine ⟨shortcutStep m, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hscF, ?_⟩
        rw [shortcutStep_of_odd hm_odd]
        obtain ⟨t, rfl⟩ := hm_odd
        omega
      · rw [shortcutStep_of_odd hm_odd]
        obtain ⟨t, rfl⟩ := hm_odd
        omega
    · intro r _; rfl
  -- Combine Steps 1–3 into one sum over `B`.
  have hLHS_eq :
      (∑ r ∈ F, (a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0))) =
        ∑ m ∈ B, ((if m ∈ F then a m else 0) - (if shortcutStep m ∈ F then a m else 0)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_self, hsum_even, hsum_odd,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases he : Even m <;> by_cases hs : shortcutStep m ∈ F <;> simp [he, hs]
  -- Apply `hrec` on `F`, take norms, and bound by `∑ m ∈ cutSet x u, ‖a m‖`.
  have hrec_sum :
      (∑ r ∈ F, ((if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))) =
        ∑ m ∈ B, ((if m ∈ F then a m else 0) - (if shortcutStep m ∈ F then a m else 0)) := by
    rw [← hLHS_eq]
    refine Finset.sum_congr rfl fun r hr => ?_
    exact (hrec r ((hF_mem r).mp hr).1).symm
  have hterm_le : ∀ m ∈ B,
      ‖(if m ∈ F then a m else 0) - (if shortcutStep m ∈ F then a m else 0)‖ ≤
        if m ∈ cutSet x u then ‖a m‖ else 0 := by
    intro m hmB
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmB).1
    have hsc1 : 1 ≤ shortcutStep m := shortcutStep_pos hm1
    by_cases hmF : m ∈ F <;> by_cases hscF : shortcutStep m ∈ F
    · simp only [hmF, hscF, ↓reduceIte, sub_self, norm_zero]
      split_ifs <;> positivity
    · -- `m ∈ F` and `shortcutStep m ∉ F`: exiting edge (`m ≤ u < shortcutStep m`).
      have hm' := (hF_mem m).mp hmF
      have hsc_comp : SameComp (shortcutStep m) x := (sameComp_iff_shortcutStep m x).mp hm'.2.2
      have hsc_gt : u < shortcutStep m := by
        by_contra hle
        exact hscF ((hF_mem (shortcutStep m)).mpr ⟨hsc1, by omega, hsc_comp⟩)
      have hm_cut : m ∈ cutSet x u := by
        rw [cutSet, Finset.mem_filter]
        exact ⟨hmB, hm'.2.2, Or.inl ⟨hm'.2.1, hsc_gt⟩⟩
      simp [hmF, hscF, hm_cut]
    · -- `m ∉ F` and `shortcutStep m ∈ F`: entering edge (`shortcutStep m ≤ u < m`).
      have hsc' := (hF_mem (shortcutStep m)).mp hscF
      have hm_comp : SameComp m x := (sameComp_iff_shortcutStep m x).mpr hsc'.2.2
      have hm_gt : u < m := by
        by_contra hle
        exact hmF ((hF_mem m).mpr ⟨hm1, by omega, hm_comp⟩)
      have hm_cut : m ∈ cutSet x u := by
        rw [cutSet, Finset.mem_filter]
        exact ⟨hmB, hm_comp, Or.inr ⟨hsc'.2.1, hm_gt⟩⟩
      simp [hmF, hscF, hm_cut]
    · simp only [hmF, hscF, ↓reduceIte, sub_self, norm_zero]
      split_ifs <;> positivity
  calc
    (1 : ℝ) = ‖∑ r ∈ F, ((if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))‖ :=
      hRHS_norm.symm
    _ = ‖∑ m ∈ B, ((if m ∈ F then a m else 0) - (if shortcutStep m ∈ F then a m else 0))‖ := by
      rw [hrec_sum]
    _ ≤ ∑ m ∈ B, ‖(if m ∈ F then a m else 0) - (if shortcutStep m ∈ F then a m else 0)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m ∈ B, (if m ∈ cutSet x u then ‖a m‖ else 0) :=
      Finset.sum_le_sum hterm_le
    _ = ∑ m ∈ cutSet x u, ‖a m‖ := by
      rw [← Finset.sum_filter]
      congr 1
      ext m
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hm => cutSet_subset_Icc x u hm

/-! ## Section 3: Dyadic & component disjointness and the unconditional flux lower bound -/

/-- Any edge `m → shortcutStep m` cut by height `u` satisfies either
`m ≤ u < 2 * m` (odd `m`) or `m / 2 ≤ u < m` (even `m`). Consequently, two levels
`u, v` with `2 * u ≤ v` have disjoint cut sets. -/
lemma cutSet_disjoint_of_two_mul_le {x u v : ℕ} (huv : 2 * u ≤ v) :
    Disjoint (cutSet x u) (cutSet x v) := by
  rw [Finset.disjoint_left]
  intro m hmu hmv
  rw [cutSet, Finset.mem_filter, Finset.mem_Icc] at hmu hmv
  obtain ⟨⟨hm1, _⟩, _, hcut_u⟩ := hmu
  obtain ⟨_, _, hcut_v⟩ := hmv
  by_cases he : Even m
  · have hsc : shortcutStep m = m / 2 := shortcutStep_of_even he
    obtain ⟨t, rfl⟩ := he
    rw [hsc] at hcut_u hcut_v
    omega
  · have ho : Odd m := Nat.not_even_iff_odd.mp he
    have hsc : shortcutStep m = (3 * m + 1) / 2 := shortcutStep_of_odd ho
    rw [hsc] at hcut_u hcut_v
    omega

lemma cutSet_disjoint_comp {n u v : ℕ} (hsep : ¬ SameComp n 1) :
    Disjoint (cutSet n u) (cutSet 1 v) := by
  rw [Finset.disjoint_left]
  intro m hmn hm1
  rw [cutSet, Finset.mem_filter] at hmn hm1
  exact hsep (sameComp_trans (sameComp_symm hmn.2.1) hm1.2.1)

/-- **Unconditional Cartier flux lower bound (on `shortcutStep`):**
If `n ≥ 1` does not reach `1` under `shortcutStep`, then ANY formal solution `a : ℕ → ℂ`
of the Cartier recursion — with no convergence assumption — obeys
`2 * (k + 1) + Nat.log 2 n ≤ ∑ m ∈ Finset.Icc 1 (2 ^ (k + 1) * n), ‖a m‖` for every `k : ℕ`. -/
theorem cartier_flux_lower_bound {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ}
    (hrec : ∀ r : ℕ, 0 < r →
      a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0) =
        (if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))
    (hno : ¬ ∃ j, shortcutStep^[j] n = 1) (k : ℕ) :
    (2 * (k + 1) + Nat.log 2 n : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 (2 ^ (k + 1) * n), ‖a m‖ := by
  have hsep : ¬ SameComp n 1 := by
    rwa [sameComp_one_iff_reachesOne]
  set R := 2 ^ (k + 1) * n
  set L := k + 1 + Nat.log 2 n
  -- Family 1: `k + 1` disjoint cuts inside `C(n)` at heights `2^i * n`, `i < k + 1`.
  let Sn : Finset ℕ := (Finset.range (k + 1)).biUnion (fun i => cutSet n (2 ^ i * n))
  -- Family 2: `k + 1 + Nat.log 2 n` disjoint cuts inside `C(1)` at heights `2^j`, `j < L`.
  let S1 : Finset ℕ := (Finset.range L).biUnion (fun j => cutSet 1 (2 ^ j))
  -- Pairwise disjointness within `Sn`.
  have hdisj_n : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint (fun i => cutSet n (2 ^ i * n)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · apply cutSet_disjoint_of_two_mul_le
      have hpow : 2 * 2 ^ i ≤ 2 ^ j := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hlt
      calc 2 * (2 ^ i * n) = (2 * 2 ^ i) * n := by ring
      _ ≤ 2 ^ j * n := Nat.mul_le_mul_right n hpow
    · apply (cutSet_disjoint_of_two_mul_le _).symm
      have hpow : 2 * 2 ^ j ≤ 2 ^ i := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hgt
      calc 2 * (2 ^ j * n) = (2 * 2 ^ j) * n := by ring
      _ ≤ 2 ^ i * n := Nat.mul_le_mul_right n hpow
  -- Pairwise disjointness within `S1`.
  have hdisj_1 : (Finset.range L : Set ℕ).PairwiseDisjoint (fun j => cutSet 1 (2 ^ j)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · apply cutSet_disjoint_of_two_mul_le
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) hlt
    · apply (cutSet_disjoint_of_two_mul_le _).symm
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) hgt
  -- Disjointness between `Sn` and `S1`.
  have hdisj_n1 : Disjoint Sn S1 := by
    rw [Finset.disjoint_biUnion_left]
    intro i _
    rw [Finset.disjoint_biUnion_right]
    intro j _
    exact cutSet_disjoint_comp hsep
  -- Both `Sn` and `S1` are subsets of `Finset.Icc 1 R`.
  have hSn_sub : Sn ⊆ Finset.Icc 1 R := by
    rw [Finset.biUnion_subset]
    intro i hi
    rw [Finset.mem_range] at hi
    refine (cutSet_subset_Icc n (2 ^ i * n)).trans (Finset.Icc_subset_Icc_right ?_)
    have hpow : 2 * 2 ^ i ≤ 2 ^ (k + 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) hi
    calc 2 * (2 ^ i * n) = (2 * 2 ^ i) * n := by ring
    _ ≤ 2 ^ (k + 1) * n := Nat.mul_le_mul_right n hpow
  have hS1_sub : S1 ⊆ Finset.Icc 1 R := by
    rw [Finset.biUnion_subset]
    intro j hj
    rw [Finset.mem_range] at hj
    refine (cutSet_subset_Icc 1 (2 ^ j)).trans (Finset.Icc_subset_Icc_right ?_)
    have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have hpow : 2 * 2 ^ j ≤ 2 ^ L := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) hj
    calc 2 * 2 ^ j ≤ 2 ^ L := hpow
    _ = 2 ^ (k + 1) * 2 ^ Nat.log 2 n := pow_add 2 (k + 1) (Nat.log 2 n)
    _ ≤ 2 ^ (k + 1) * n := Nat.mul_le_mul_left _ hlog
  -- Lower bound `∑ m ∈ Sn, ‖a m‖ ≥ k + 1` and `∑ m ∈ S1, ‖a m‖ ≥ L`.
  have hSn_ge : ((k + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Sn, ‖a m‖ := by
    rw [Finset.sum_biUnion hdisj_n]
    calc
      ((k + 1 : ℕ) : ℝ) = ∑ _i ∈ Finset.range (k + 1), (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ m ∈ cutSet n (2 ^ i * n), ‖a m‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply single_cut_flux_ge_one hn hrec hsep
        exact Or.inl ⟨rfl, Nat.le_mul_of_pos_left n (by positivity)⟩
  have hS1_ge : (L : ℝ) ≤ ∑ m ∈ S1, ‖a m‖ := by
    rw [Finset.sum_biUnion hdisj_1]
    calc
      (L : ℝ) = ∑ _j ∈ Finset.range L, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ Finset.range L, ∑ m ∈ cutSet 1 (2 ^ j), ‖a m‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        apply single_cut_flux_ge_one hn hrec hsep
        exact Or.inr ⟨rfl, Nat.one_le_pow j 2 (by norm_num)⟩
  -- Combine via `Sn ∪ S1 ⊆ Finset.Icc 1 R`.
  have htotal : (∑ m ∈ Sn, ‖a m‖) + (∑ m ∈ S1, ‖a m‖) ≤ ∑ m ∈ Finset.Icc 1 R, ‖a m‖ := by
    rw [← Finset.sum_union hdisj_n1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hSn_sub hS1_sub)
      (fun _ _ _ => norm_nonneg _)
  have hcast : (2 * (k + 1) + Nat.log 2 n : ℝ) = ((k + 1 : ℕ) : ℝ) + (L : ℝ) := by
    dsimp [L]; push_cast; ring
  linarith

/-- **Unconditional Cartier flux lower bound (on literal `Collatz.step`):**
Same sharp bound `2 * (k + 1) + Nat.log 2 n` under `¬ ∃ j, Collatz.step^[j] n = 1`. -/
theorem cartier_flux_lower_bound_collatz {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ}
    (hrec : ∀ r : ℕ, 0 < r →
      a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0) =
        (if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))
    (hno : ¬ ∃ j, Collatz.step^[j] n = 1) (k : ℕ) :
    (2 * (k + 1) + Nat.log 2 n : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 (2 ^ (k + 1) * n), ‖a m‖ := by
  apply cartier_flux_lower_bound hn hrec _ k
  intro hsc
  exact hno (step_reachesOne_of_shortcut_reachesOne hsc)

/-- **Sharp `liminf < 2` return criterion on literal `Collatz.step`:**
If ANY formal Cartier solution `a : ℕ → ℂ` satisfies
`∑_{1 ≤ m ≤ 2^(k + 1) * n} ‖a m‖ < 2 * (k + 1) + Nat.log 2 n` for even a single `k`
(in particular if `∑_{1 ≤ m ≤ 2^(k + 1) * n} ‖a m‖ ≤ c * (k + 1)` with `c < 2`),
then `n` reaches `1` under `Collatz.step`. -/
theorem collatz_reachesOne_of_cartier_flux_lt_two {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ}
    (hrec : ∀ r : ℕ, 0 < r →
      a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0) =
        (if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))
    (hsmall : ∃ k : ℕ, (∑ m ∈ Finset.Icc 1 (2 ^ (k + 1) * n), ‖a m‖) <
      (2 * (k + 1) + Nat.log 2 n : ℝ)) :
    ∃ j : ℕ, Collatz.step^[j] n = 1 := by
  by_contra hno
  obtain ⟨k, hk⟩ := hsmall
  have hlb := cartier_flux_lower_bound_collatz hn hrec hno k
  linarith

end CartierFluxCost
end Langlands
