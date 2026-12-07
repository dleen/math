import Langlands.CartierComponentZeta
import Langlands.NegCollatzZeta
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities

/-!
# All-Scale Dyadic-Cut Thomson Resistance Theorem (`|C(n) ∩ (2^j, 2^{j+1}]| / 2^{(3/4)j} → ∞` and `|C(n) ∩ [1, x]| / x^{3/4} → ∞`)

This module proves an unconditional, zero-import electrical-network upgrade of
`Langlands.CartierComponentZeta` and `Langlands.NegCollatzZeta`:

1. **Generic Finite-Tree Optimal Current & Dyadic-Cut Thomson Inequality (`dyadic_cut_harmonic_sum_le`):**
   On ANY acyclic `3`-free inverse tree rooted at `r₀` with uniform wired resistance
   `wiredRes s r₀ N ≤ C₀`, constructing the explicit series-parallel optimal unit current
   `optFlow` and applying Cauchy–Schwarz across pairwise disjoint dyadic first-crossing cuts
   `F_j ⊆ (2^j, 2^{j+1}]` yields the all-scale harmonic shell bound
   `∑_{j ∈ J} (2^j)^(2s) / |Comp ∩ (2^j, 2^{j+1}]| ≤ C₀`
   for EVERY finite set `J` of dyadic levels `2^j ≥ r₀`.
2. **Unconditional All-Scale Dyadic Shell & Counting Growth on `3x + 1`:**
   For EVERY positive integer `n`:
   - `collatz_dyadic_shell_harmonic_bound`: `∑_{j ∈ J} 2^{(3/4)j} / |CollatzComponent n ∩ (2^j, 2^{j+1}]| ≤ C₀`,
   - `collatz_dyadic_shell_density_tendsto_atTop`: `|CollatzComponent n ∩ (2^j, 2^{j+1}]| / 2^{(3/4)j} → +∞`,
   - `collatz_component_count_div_rpow_tendsto_atTop`: `|CollatzComponent n ∩ [1, x]| / x^{3/4} → +∞`
     (strictly stronger than both `ζ_{C(n)}(3/4) = ∞` and `|C(n) ∩ [1, x]| ≥ c · x^{3/4}`).
3. **Unconditional All-Scale Dyadic Shell & Counting Growth on `3x - 1` (Sign-Blindness Control):**
   The exact same theorem holds for EVERY `n > 0` on `NegCollatzComponent n`, including the
   non-unit cycle components `C⁻(5)` and `C⁻(17)` provably disjoint from `C⁻(1)`.

No `sorry`, no new axioms, no `native_decide`.
-/

namespace Langlands.DyadicCutDensity

open Finset Real Filter Langlands.CartierComponentZeta Langlands.NegCollatzZeta

/-! ## Section 1: Generic acyclic `3`-free inverse tree, optimal current, and dyadic cuts -/

section GenericTree

variable (T : ℕ → ℕ) (split : ℕ → Bool) (oddC : ℕ → ℕ)

/-- Depth-`N` wired resistance of the generic `3`-free inverse tree rooted at `m`. -/
noncomputable def wiredRes (s : ℝ) : ℕ → ℕ → ℝ
  | m, 0 => (m : ℝ) ^ (2 * s)
  | m, N + 1 =>
      (m : ℝ) ^ (2 * s) +
        if split m then
          ((wiredRes s (2 * m) N)⁻¹ + (wiredRes s (oddC m) N)⁻¹)⁻¹
        else
          wiredRes s (2 * m) N

/-- All vertices of the depth-`N` inverse tree rooted at `m`. -/
def treeNodes : ℕ → ℕ → Finset ℕ
  | m, 0 => {m}
  | m, N + 1 =>
      insert m (if split m then treeNodes (2 * m) N ∪ treeNodes (oddC m) N else treeNodes (2 * m) N)

/-- Explicit series-parallel optimal unit current on the depth-`N` inverse tree rooted at `m`. -/
noncomputable def optFlow (s : ℝ) : ℕ → ℕ → ℕ → ℝ
  | m, 0, v => if v = m then 1 else 0
  | m, N + 1, v =>
      if v = m then 1
      else if split m then
        let R1 := wiredRes split oddC s (2 * m) N
        let R2 := wiredRes split oddC s (oddC m) N
        (R1⁻¹ / (R1⁻¹ + R2⁻¹)) * optFlow s (2 * m) N v +
          (R2⁻¹ / (R1⁻¹ + R2⁻¹)) * optFlow s (oddC m) N v
      else
        optFlow s (2 * m) N v

/-- First-crossing cut of threshold `X` inside the depth-`N` inverse tree rooted at `m`. -/
def firstCross (X : ℕ) : ℕ → ℕ → Finset ℕ
  | m, 0 => if X < m then {m} else ∅
  | m, N + 1 =>
      if X < m then {m}
      else if split m then firstCross X (2 * m) N ∪ firstCross X (oddC m) N
      else firstCross X (2 * m) N

/-- Inductive predicate asserting that every depth-`N` branch from `m` strictly exceeds `X`. -/
def allPathsExit (X : ℕ) : ℕ → ℕ → Prop
  | m, 0 => X < m
  | m, N + 1 =>
      X < m ∨ (allPathsExit X (2 * m) N ∧ (split m = true → allPathsExit X (oddC m) N))

structure TreeHyp : Prop where
  two_step : ∀ m : ℕ, T (2 * m) = m
  odd_pos : ∀ {m : ℕ}, split m = true → 0 < oddC m
  odd_odd : ∀ {m : ℕ}, split m = true → Odd (oddC m)
  odd_mod3 : ∀ {m : ℕ}, split m = true → oddC m % 3 ≠ 0
  odd_step : ∀ {m : ℕ}, split m = true → T (oddC m) = m
  odd_le_two : ∀ {m : ℕ}, split m = true → oddC m ≤ 2 * m

variable {T split oddC}

theorem treeNodes_mem_spec (H : TreeHyp T split oddC) {m N v : ℕ}
    (hm : 0 < m) (h3 : m % 3 ≠ 0) (hv : v ∈ treeNodes split oddC m N) :
    0 < v ∧ v % 3 ≠ 0 ∧ ∃ d ≤ N, T^[d] v = m := by
  induction N generalizing m with
  | zero =>
    simp only [treeNodes, Finset.mem_singleton] at hv
    subst hv
    exact ⟨hm, h3, 0, le_rfl, rfl⟩
  | succ N ih =>
    simp only [treeNodes, Finset.mem_insert] at hv
    rcases hv with rfl | hv'
    · exact ⟨hm, h3, 0, Nat.zero_le _, rfl⟩
    · split_ifs at hv' with hs
      · rcases Finset.mem_union.mp hv' with hv1 | hv2
        · obtain ⟨hvp, hv3, d, hd, hTd⟩ := ih (by omega) (by omega) hv1
          exact ⟨hvp, hv3, d + 1, by omega, by rw [Function.iterate_succ_apply', hTd, H.two_step]⟩
        · obtain ⟨hvp, hv3, d, hd, hTd⟩ := ih (H.odd_pos hs) (H.odd_mod3 hs) hv2
          exact ⟨hvp, hv3, d + 1, by omega, by rw [Function.iterate_succ_apply', hTd, H.odd_step hs]⟩
      · obtain ⟨hvp, hv3, d, hd, hTd⟩ := ih (by omega) (by omega) hv'
        exact ⟨hvp, hv3, d + 1, by omega, by rw [Function.iterate_succ_apply', hTd, H.two_step]⟩

theorem acyclic_child_two (H : TreeHyp T split oddC) {m : ℕ}
    (hacyc : ∀ k : ℕ, 0 < k → T^[k] m ≠ m) :
    ∀ k : ℕ, 0 < k → T^[k] (2 * m) ≠ 2 * m := by
  intro k hk heq
  have h1 : T (T^[k] (2 * m)) = T (2 * m) := congrArg T heq
  rw [← Function.iterate_succ_apply' T k, Function.iterate_succ_apply T k, H.two_step] at h1
  exact hacyc k hk h1

theorem acyclic_child_odd (H : TreeHyp T split oddC) {m : ℕ}
    (hs : split m = true) (hacyc : ∀ k : ℕ, 0 < k → T^[k] m ≠ m) :
    ∀ k : ℕ, 0 < k → T^[k] (oddC m) ≠ oddC m := by
  intro k hk heq
  have h1 : T (T^[k] (oddC m)) = T (oddC m) := congrArg T heq
  rw [← Function.iterate_succ_apply' T k, Function.iterate_succ_apply T k, H.odd_step hs] at h1
  exact hacyc k hk h1

theorem not_mem_treeNodes_two (H : TreeHyp T split oddC) {m N : ℕ}
    (hm : 0 < m) (h3 : m % 3 ≠ 0) (hacyc : ∀ k : ℕ, 0 < k → T^[k] m ≠ m) :
    m ∉ treeNodes split oddC (2 * m) N := by
  intro hmem
  obtain ⟨_, _, d, _, hTd⟩ := treeNodes_mem_spec H (by omega) (by omega) hmem
  have : T^[d + 1] m = m := by rw [Function.iterate_succ_apply', hTd, H.two_step]
  exact hacyc (d + 1) (Nat.succ_pos d) this

theorem not_mem_treeNodes_odd (H : TreeHyp T split oddC) {m N : ℕ}
    (hs : split m = true) (hacyc : ∀ k : ℕ, 0 < k → T^[k] m ≠ m) :
    m ∉ treeNodes split oddC (oddC m) N := by
  intro hmem
  obtain ⟨_, _, d, _, hTd⟩ := treeNodes_mem_spec H (H.odd_pos hs) (H.odd_mod3 hs) hmem
  have : T^[d + 1] m = m := by rw [Function.iterate_succ_apply', hTd, H.odd_step hs]
  exact hacyc (d + 1) (Nat.succ_pos d) this

theorem treeNodes_children_disjoint (H : TreeHyp T split oddC) {m N : ℕ}
    (hm : 0 < m) (h3 : m % 3 ≠ 0) (hs : split m = true)
    (hacyc : ∀ k : ℕ, 0 < k → T^[k] m ≠ m) :
    Disjoint (treeNodes split oddC (2 * m) N) (treeNodes split oddC (oddC m) N) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨_, _, d1, _, h1⟩ := treeNodes_mem_spec H (by omega) (by omega) hv1
  obtain ⟨_, _, d2, _, h2⟩ := treeNodes_mem_spec H (H.odd_pos hs) (H.odd_mod3 hs) hv2
  rcases lt_trichotomy d1 d2 with hlt | rfl | hgt
  · have hret : T^[d2 - d1] m = m := by
      have hA : T^[d1 + 1] v = m := by rw [Function.iterate_succ_apply', h1, H.two_step]
      have hB : T^[d2 + 1] v = m := by rw [Function.iterate_succ_apply', h2, H.odd_step hs]
      calc T^[d2 - d1] m = T^[d2 - d1] (T^[d1 + 1] v) := by rw [hA]
        _ = T^[d2 - d1 + (d1 + 1)] v := by rw [← Function.iterate_add_apply]
        _ = T^[d2 + 1] v := by rw [show d2 - d1 + (d1 + 1) = d2 + 1 by omega]
        _ = m := hB
    exact hacyc (d2 - d1) (by omega) hret
  · have heq : 2 * m = oddC m := h1.symm.trans h2
    have heven : Even (oddC m) := heq ▸ ⟨m, by omega⟩
    exact (Nat.not_even_iff_odd.mpr (H.odd_odd hs)) heven
  · have hret : T^[d1 - d2] m = m := by
      have hA : T^[d1 + 1] v = m := by rw [Function.iterate_succ_apply', h1, H.two_step]
      have hB : T^[d2 + 1] v = m := by rw [Function.iterate_succ_apply', h2, H.odd_step hs]
      calc T^[d1 - d2] m = T^[d1 - d2] (T^[d2 + 1] v) := by rw [hB]
        _ = T^[d1 - d2 + (d2 + 1)] v := by rw [← Function.iterate_add_apply]
        _ = T^[d1 + 1] v := by rw [show d1 - d2 + (d2 + 1) = d1 + 1 by omega]
        _ = m := hA
    exact hacyc (d1 - d2) (by omega) hret

theorem wiredRes_pos (H : TreeHyp T split oddC) (s : ℝ) {m : ℕ}
    (hm : 0 < m) (h3 : m % 3 ≠ 0) (N : ℕ) :
    0 < wiredRes split oddC s m N := by
  induction N generalizing m with
  | zero =>
    unfold wiredRes
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) (2 * s)
  | succ N ih =>
    unfold wiredRes
    have h1 : 0 < (m : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) (2 * s)
    split_ifs with hs
    · have h2 := ih (m := 2 * m) (by omega) (by omega)
      have h3' := ih (m := oddC m) (H.odd_pos hs) (H.odd_mod3 hs)
      positivity
    · have h2 := ih (m := 2 * m) (by omega) (by omega)
      linarith

theorem optFlow_eq_zero_of_not_mem (s : ℝ) {m N v : ℕ}
    (hv : v ∉ treeNodes split oddC m N) :
    optFlow split oddC s m N v = 0 := by
  induction N generalizing m with
  | zero =>
    simp only [treeNodes, Finset.mem_singleton] at hv
    simp [optFlow, hv]
  | succ N ih =>
    simp only [treeNodes, Finset.mem_insert, not_or] at hv
    unfold optFlow
    rw [if_neg hv.1]
    split_ifs with hs
    · have h2 : v ∉ treeNodes split oddC (2 * m) N ∪ treeNodes split oddC (oddC m) N := by
        simpa [hs] using hv.2
      rw [Finset.mem_union, not_or] at h2
      rw [ih h2.1, ih h2.2]; ring
    · have h2 : v ∉ treeNodes split oddC (2 * m) N := by simpa [hs] using hv.2
      exact ih h2

theorem optFlow_nonneg (H : TreeHyp T split oddC) (s : ℝ) {m N v : ℕ}
    (hm : 0 < m) (h3 : m % 3 ≠ 0) :
    0 ≤ optFlow split oddC s m N v := by
  induction N generalizing m with
  | zero => unfold optFlow; split_ifs <;> norm_num
  | succ N ih =>
    unfold optFlow
    split_ifs with hv hs
    · norm_num
    · have hR1 := wiredRes_pos H s (m := 2 * m) (by omega) (by omega) N
      have hR2 := wiredRes_pos H s (m := oddC m) (H.odd_pos hs) (H.odd_mod3 hs) N
      have h1 := ih (m := 2 * m) (by omega) (by omega)
      have h2 := ih (m := oddC m) (H.odd_pos hs) (H.odd_mod3 hs)
      positivity
    · exact ih (m := 2 * m) (by omega) (by omega)

/-- **Exact Optimal-Current Energy Identity:**
The total energy of `optFlow` over the depth-`N` acyclic tree equals `wiredRes s m N`. -/
theorem sum_optFlow_sq_eq_wiredRes (H : TreeHyp T split oddC) (s : ℝ) {m N : ℕ}
    (hm : 0 < m) (h3 : m % 3 ≠ 0) (hacyc : ∀ k : ℕ, 0 < k → T^[k] m ≠ m) :
    ∑ v ∈ treeNodes split oddC m N, (v : ℝ) ^ (2 * s) * (optFlow split oddC s m N v) ^ 2 =
      wiredRes split oddC s m N := by
  induction N generalizing m with
  | zero => simp [treeNodes, optFlow, wiredRes]
  | succ N ih =>
    unfold treeNodes wiredRes
    have hnot2 : m ∉ treeNodes split oddC (2 * m) N := not_mem_treeNodes_two H hm h3 hacyc
    split_ifs with hs
    · have hnoto : m ∉ treeNodes split oddC (oddC m) N := not_mem_treeNodes_odd H hs hacyc
      have hnotu : m ∉ treeNodes split oddC (2 * m) N ∪ treeNodes split oddC (oddC m) N := by
        simp [hnot2, hnoto]
      have hdisj := treeNodes_children_disjoint H (N := N) hm h3 hs hacyc
      rw [Finset.sum_insert hnotu, Finset.sum_union hdisj]
      have hroot : optFlow split oddC s m (N + 1) m = 1 := by simp [optFlow]
      rw [hroot, one_pow, mul_one]
      let R1 := wiredRes split oddC s (2 * m) N
      let R2 := wiredRes split oddC s (oddC m) N
      have hR1 : 0 < R1 := wiredRes_pos H s (by omega) (by omega) N
      have hR2 : 0 < R2 := wiredRes_pos H s (H.odd_pos hs) (H.odd_mod3 hs) N
      have hsum1 :
          ∑ v ∈ treeNodes split oddC (2 * m) N,
            (v : ℝ) ^ (2 * s) * (optFlow split oddC s m (N + 1) v) ^ 2 =
          (R1⁻¹ / (R1⁻¹ + R2⁻¹)) ^ 2 * R1 := by
        have hcongr :
            ∑ v ∈ treeNodes split oddC (2 * m) N,
              (v : ℝ) ^ (2 * s) * (optFlow split oddC s m (N + 1) v) ^ 2 =
            ∑ v ∈ treeNodes split oddC (2 * m) N,
              (R1⁻¹ / (R1⁻¹ + R2⁻¹)) ^ 2 *
                ((v : ℝ) ^ (2 * s) * (optFlow split oddC s (2 * m) N v) ^ 2) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hvne : v ≠ m := fun h => hnot2 (h ▸ hv)
          have hvo : v ∉ treeNodes split oddC (oddC m) N := Finset.disjoint_left.mp hdisj hv
          have hflow : optFlow split oddC s m (N + 1) v =
              (R1⁻¹ / (R1⁻¹ + R2⁻¹)) * optFlow split oddC s (2 * m) N v := by
            simp only [optFlow, if_neg hvne, hs, ↓reduceIte, optFlow_eq_zero_of_not_mem s hvo,
              mul_zero, add_zero]; rfl
          rw [hflow]; ring
        rw [hcongr, ← Finset.mul_sum,
          ih (m := 2 * m) (by omega) (by omega) (acyclic_child_two H hacyc)]
      have hsum2 :
          ∑ v ∈ treeNodes split oddC (oddC m) N,
            (v : ℝ) ^ (2 * s) * (optFlow split oddC s m (N + 1) v) ^ 2 =
          (R2⁻¹ / (R1⁻¹ + R2⁻¹)) ^ 2 * R2 := by
        have hcongr :
            ∑ v ∈ treeNodes split oddC (oddC m) N,
              (v : ℝ) ^ (2 * s) * (optFlow split oddC s m (N + 1) v) ^ 2 =
            ∑ v ∈ treeNodes split oddC (oddC m) N,
              (R2⁻¹ / (R1⁻¹ + R2⁻¹)) ^ 2 *
                ((v : ℝ) ^ (2 * s) * (optFlow split oddC s (oddC m) N v) ^ 2) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hvne : v ≠ m := fun h => hnoto (h ▸ hv)
          have hv2 : v ∉ treeNodes split oddC (2 * m) N := Finset.disjoint_right.mp hdisj hv
          have hflow : optFlow split oddC s m (N + 1) v =
              (R2⁻¹ / (R1⁻¹ + R2⁻¹)) * optFlow split oddC s (oddC m) N v := by
            simp only [optFlow, if_neg hvne, hs, ↓reduceIte, optFlow_eq_zero_of_not_mem s hv2,
              mul_zero, zero_add]; rfl
          rw [hflow]; ring
        rw [hcongr, ← Finset.mul_sum,
          ih (m := oddC m) (H.odd_pos hs) (H.odd_mod3 hs) (acyclic_child_odd H hs hacyc)]
      rw [hsum1, hsum2]
      have hpar : (R1⁻¹ / (R1⁻¹ + R2⁻¹)) ^ 2 * R1 + (R2⁻¹ / (R1⁻¹ + R2⁻¹)) ^ 2 * R2 =
          (R1⁻¹ + R2⁻¹)⁻¹ := by
        have hden : R1⁻¹ + R2⁻¹ ≠ 0 := by positivity
        field_simp [hR1.ne', hR2.ne', hden]
      rw [hpar]
    · rw [Finset.sum_insert hnot2]
      have hroot : optFlow split oddC s m (N + 1) m = 1 := by simp [optFlow]
      rw [hroot, one_pow, mul_one]
      have hcongr :
          ∑ v ∈ treeNodes split oddC (2 * m) N,
            (v : ℝ) ^ (2 * s) * (optFlow split oddC s m (N + 1) v) ^ 2 =
          ∑ v ∈ treeNodes split oddC (2 * m) N,
            (v : ℝ) ^ (2 * s) * (optFlow split oddC s (2 * m) N v) ^ 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        have hvne : v ≠ m := fun h => hnot2 (h ▸ hv)
        simp only [optFlow, if_neg hvne, hs, Bool.false_eq_true, ↓reduceIte]
      rw [hcongr, ih (m := 2 * m) (by omega) (by omega) (acyclic_child_two H hacyc)]

theorem firstCross_subset_treeNodes (X m N : ℕ) :
    firstCross split oddC X m N ⊆ treeNodes split oddC m N := by
  induction N generalizing m with
  | zero =>
    unfold firstCross treeNodes
    split_ifs <;> simp
  | succ N ih =>
    unfold firstCross treeNodes
    by_cases hX : X < m
    · rw [if_pos hX]
      intro v hv; simp at hv; subst hv; exact Finset.mem_insert_self v _
    · rw [if_neg hX]
      split_ifs with hs
      · intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih (2 * m) hv1))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih (oddC m) hv2))
      · intro v hv
        exact Finset.mem_insert_of_mem (ih (2 * m) hv)

/-- Every vertex in `firstCross X m N` (when `m ≤ X`) lies in the dyadic band `(X, 2X]`. -/
theorem firstCross_mem_dyadic (H : TreeHyp T split oddC) {X m N v : ℕ}
    (hmX : m ≤ X) (hv : v ∈ firstCross split oddC X m N) :
    X < v ∧ v ≤ 2 * X := by
  induction N generalizing m with
  | zero =>
    unfold firstCross at hv
    rw [if_neg (by omega)] at hv
    simp at hv
  | succ N ih =>
    unfold firstCross at hv
    rw [if_neg (by omega)] at hv
    split_ifs at hv with hs
    · rcases Finset.mem_union.mp hv with hv1 | hv2
      · by_cases h2 : X < 2 * m
        · have : firstCross split oddC X (2 * m) N = {2 * m} := by
            cases N <;> simp [firstCross, h2]
          rw [this, Finset.mem_singleton] at hv1
          subst hv1; omega
        · exact ih (by omega) hv1
      · by_cases ho : X < oddC m
        · have : firstCross split oddC X (oddC m) N = {oddC m} := by
            cases N <;> simp [firstCross, ho]
          rw [this, Finset.mem_singleton] at hv2
          subst hv2
          have hle := H.odd_le_two hs
          omega
        · exact ih (by omega) hv2
    · by_cases h2 : X < 2 * m
      · have : firstCross split oddC X (2 * m) N = {2 * m} := by
          cases N <;> simp [firstCross, h2]
        rw [this, Finset.mem_singleton] at hv
        subst hv; omega
      · exact ih (by omega) hv

/-- Flow conservation across any complete first-crossing cut `firstCross X m N`. -/
theorem sum_optFlow_firstCross_eq_one (H : TreeHyp T split oddC) (s : ℝ) {X m N : ℕ}
    (hm : 0 < m) (h3 : m % 3 ≠ 0) (hacyc : ∀ k : ℕ, 0 < k → T^[k] m ≠ m)
    (hexit : allPathsExit split oddC X m N) :
    ∑ v ∈ firstCross split oddC X m N, optFlow split oddC s m N v = 1 := by
  induction N generalizing m with
  | zero =>
    unfold allPathsExit at hexit
    simp [firstCross, optFlow, hexit]
  | succ N ih =>
    unfold firstCross
    by_cases hX : X < m
    · rw [if_pos hX, Finset.sum_singleton]; simp [optFlow]
    · rw [if_neg hX]
      unfold allPathsExit at hexit
      rcases hexit with hX' | ⟨hex2, hexo⟩
      · exact (hX hX').elim
      · have hnot2 : m ∉ treeNodes split oddC (2 * m) N := not_mem_treeNodes_two H hm h3 hacyc
        split_ifs with hs
        · have hnoto : m ∉ treeNodes split oddC (oddC m) N := not_mem_treeNodes_odd H hs hacyc
          have hdisj_tree := treeNodes_children_disjoint H (N := N) hm h3 hs hacyc
          have hsub1 := firstCross_subset_treeNodes (split := split) (oddC := oddC) X (2 * m) N
          have hsub2 := firstCross_subset_treeNodes (split := split) (oddC := oddC) X (oddC m) N
          have hdisj_cut :
              Disjoint (firstCross split oddC X (2 * m) N) (firstCross split oddC X (oddC m) N) :=
            hdisj_tree.mono hsub1 hsub2
          rw [Finset.sum_union hdisj_cut]
          let R1 := wiredRes split oddC s (2 * m) N
          let R2 := wiredRes split oddC s (oddC m) N
          have hR1 : 0 < R1 := wiredRes_pos H s (by omega) (by omega) N
          have hR2 : 0 < R2 := wiredRes_pos H s (H.odd_pos hs) (H.odd_mod3 hs) N
          have h1 :
              ∑ v ∈ firstCross split oddC X (2 * m) N, optFlow split oddC s m (N + 1) v =
              R1⁻¹ / (R1⁻¹ + R2⁻¹) := by
            have hc :
                ∑ v ∈ firstCross split oddC X (2 * m) N, optFlow split oddC s m (N + 1) v =
                ∑ v ∈ firstCross split oddC X (2 * m) N,
                  (R1⁻¹ / (R1⁻¹ + R2⁻¹)) * optFlow split oddC s (2 * m) N v := by
              apply Finset.sum_congr rfl
              intro v hv
              have hv_in : v ∈ treeNodes split oddC (2 * m) N := hsub1 hv
              have hvne : v ≠ m := fun h => hnot2 (h ▸ hv_in)
              have hvo : v ∉ treeNodes split oddC (oddC m) N :=
                Finset.disjoint_left.mp hdisj_tree hv_in
              simp only [optFlow, if_neg hvne, hs, ↓reduceIte, optFlow_eq_zero_of_not_mem s hvo,
                mul_zero, add_zero]; rfl
            rw [hc, ← Finset.mul_sum,
              ih (m := 2 * m) (by omega) (by omega) (acyclic_child_two H hacyc) hex2, mul_one]
          have h2 :
              ∑ v ∈ firstCross split oddC X (oddC m) N, optFlow split oddC s m (N + 1) v =
              R2⁻¹ / (R1⁻¹ + R2⁻¹) := by
            have hc :
                ∑ v ∈ firstCross split oddC X (oddC m) N, optFlow split oddC s m (N + 1) v =
                ∑ v ∈ firstCross split oddC X (oddC m) N,
                  (R2⁻¹ / (R1⁻¹ + R2⁻¹)) * optFlow split oddC s (oddC m) N v := by
              apply Finset.sum_congr rfl
              intro v hv
              have hv_in : v ∈ treeNodes split oddC (oddC m) N := hsub2 hv
              have hvne : v ≠ m := fun h => hnoto (h ▸ hv_in)
              have hv2 : v ∉ treeNodes split oddC (2 * m) N :=
                Finset.disjoint_right.mp hdisj_tree hv_in
              simp only [optFlow, if_neg hvne, hs, ↓reduceIte, optFlow_eq_zero_of_not_mem s hv2,
                mul_zero, zero_add]; rfl
            rw [hc, ← Finset.mul_sum,
              ih (m := oddC m) (H.odd_pos hs) (H.odd_mod3 hs) (acyclic_child_odd H hs hacyc)
                (hexo hs), mul_one]
          rw [h1, h2]
          have hden : R1⁻¹ + R2⁻¹ ≠ 0 := by positivity
          field_simp [hden]
        · have hsub1 := firstCross_subset_treeNodes (split := split) (oddC := oddC) X (2 * m) N
          have hc :
              ∑ v ∈ firstCross split oddC X (2 * m) N, optFlow split oddC s m (N + 1) v =
              ∑ v ∈ firstCross split oddC X (2 * m) N, optFlow split oddC s (2 * m) N v := by
            apply Finset.sum_congr rfl
            intro v hv
            have hvne : v ≠ m := fun h => hnot2 (h ▸ hsub1 hv)
            simp only [optFlow, if_neg hvne, hs, Bool.false_eq_true, ↓reduceIte]
          rw [hc, ih (m := 2 * m) (by omega) (by omega) (acyclic_child_two H hacyc) hex2]

private theorem exists_stay_chain_of_not_allPathsExit (H : TreeHyp T split oddC) {X m N : ℕ}
    (hm : 0 < m) (hnot : ¬ allPathsExit split oddC X m N) :
    ∃ f : Fin (N + 1) → ℕ, (∀ i, 0 < f i ∧ f i ≤ X) ∧ (∀ i : Fin (N + 1), T^[i.1] (f i) = m) := by
  induction N generalizing m with
  | zero =>
    unfold allPathsExit at hnot
    refine ⟨fun _ => m, fun _ => ⟨hm, by dsimp; omega⟩, fun i => by simp [Fin.eq_zero i]⟩
  | succ N ih =>
    unfold allPathsExit at hnot
    push Not at hnot
    obtain ⟨hmX, hbranch⟩ := hnot
    by_cases h2 : ¬ allPathsExit split oddC X (2 * m) N
    · obtain ⟨g, hg_bnd, hg_T⟩ := ih (m := 2 * m) (by omega) h2
      refine ⟨fun i => if h0 : i.1 = 0 then m else g ⟨i.1 - 1, by omega⟩, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs with h0
        · exact ⟨hm, hmX⟩
        · exact hg_bnd _
      · intro i
        dsimp only
        split_ifs with h0
        · rw [h0]; rfl
        · have hi : i.1 = (i.1 - 1) + 1 := by omega
          have h1 : T^[i.1] (g ⟨i.1 - 1, by omega⟩) = T^[(i.1 - 1) + 1] (g ⟨i.1 - 1, by omega⟩) :=
            congrArg (fun k => T^[k] (g ⟨i.1 - 1, by omega⟩)) hi
          rw [h1, Function.iterate_succ_apply', hg_T ⟨i.1 - 1, by omega⟩, H.two_step]
    · push Not at h2
      obtain ⟨hs, ho⟩ := hbranch h2
      obtain ⟨g, hg_bnd, hg_T⟩ := ih (m := oddC m) (H.odd_pos hs) ho
      refine ⟨fun i => if h0 : i.1 = 0 then m else g ⟨i.1 - 1, by omega⟩, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs with h0
        · exact ⟨hm, hmX⟩
        · exact hg_bnd _
      · intro i
        dsimp only
        split_ifs with h0
        · rw [h0]; rfl
        · have hi : i.1 = (i.1 - 1) + 1 := by omega
          have h1 : T^[i.1] (g ⟨i.1 - 1, by omega⟩) = T^[(i.1 - 1) + 1] (g ⟨i.1 - 1, by omega⟩) :=
            congrArg (fun k => T^[k] (g ⟨i.1 - 1, by omega⟩)) hi
          rw [h1, Function.iterate_succ_apply', hg_T ⟨i.1 - 1, by omega⟩, H.odd_step hs]

/-- **Pigeonhole Path-Exit Lemma:** On any acyclic root `r₀`, every depth-`N` path exits
`[1, X]` as soon as `X < N`. -/
theorem allPathsExit_of_lt (H : TreeHyp T split oddC) {X r₀ N : ℕ}
    (hr : 0 < r₀) (hacyc : ∀ k : ℕ, 0 < k → T^[k] r₀ ≠ r₀) (hXN : X < N) :
    allPathsExit split oddC X r₀ N := by
  by_contra hnot
  obtain ⟨f, hf_bnd, hf_T⟩ := exists_stay_chain_of_not_allPathsExit H hr hnot
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hval : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hret : T^[b.1 - a.1] r₀ = r₀ := by
        calc T^[b.1 - a.1] r₀ = T^[b.1 - a.1] (T^[a.1] (f a)) := by rw [hf_T a]
          _ = T^[b.1 - a.1 + a.1] (f a) := by rw [← Function.iterate_add_apply]
          _ = T^[b.1] (f b) := by rw [Nat.sub_add_cancel hlt.le, hab]
          _ = r₀ := hf_T b
      exact hacyc (b.1 - a.1) (by omega) hret
    · have hret : T^[a.1 - b.1] r₀ = r₀ := by
        calc T^[a.1 - b.1] r₀ = T^[a.1 - b.1] (T^[b.1] (f b)) := by rw [hf_T b]
          _ = T^[a.1 - b.1 + b.1] (f b) := by rw [← Function.iterate_add_apply]
          _ = T^[a.1] (f a) := by rw [Nat.sub_add_cancel hgt.le, hab]
          _ = r₀ := hf_T a
      exact hacyc (a.1 - b.1) (by omega) hret
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin (N + 1))) (Finset.Icc 1 X) := by
    intro i _
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have := hf_bnd i; omega
  have hcard := Finset.card_le_card_of_injOn f hmaps (fun a _ b _ h => hinj h)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.card_Icc] at hcard
  omega

/-- **Generic Dyadic-Cut Thomson Resistance Theorem:**
If `r₀` is an acyclic `3`-free root with `wiredRes s r₀ N ≤ C₀` for all `N` and `0 < s`,
and `Comp : Set ℕ` contains every vertex `v` with `T^[d] v = r₀` (`0 < v`), then for EVERY
finite set `J` of dyadic levels with `r₀ ≤ 2^j`:
`∑_{j ∈ J} (2^j)^(2s) / |Comp ∩ (2^j, 2^{j+1}]| ≤ C₀`. -/
theorem dyadic_cut_harmonic_sum_le (H : TreeHyp T split oddC) {Comp : Set ℕ} [DecidablePred (· ∈ Comp)]
    {r₀ : ℕ} {s C₀ : ℝ}
    (hr : 0 < r₀) (h3 : r₀ % 3 ≠ 0) (hs_pos : 0 < s)
    (hacyc : ∀ k : ℕ, 0 < k → T^[k] r₀ ≠ r₀)
    (hComp : ∀ v d : ℕ, 0 < v → T^[d] v = r₀ → v ∈ Comp)
    (hR : ∀ N : ℕ, wiredRes split oddC s r₀ N ≤ C₀)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, r₀ ≤ 2 ^ j) :
    ∑ j ∈ J, ((2 ^ j : ℕ) : ℝ) ^ (2 * s) /
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ Comp)).card : ℝ) ≤ C₀ := by
  let N : ℕ := 2 ^ (J.sup id + 1)
  have hcut_energy : ∀ j ∈ J,
      ((2 ^ j : ℕ) : ℝ) ^ (2 * s) /
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ Comp)).card : ℝ) ≤
      ∑ v ∈ firstCross split oddC (2 ^ j) r₀ N,
        (v : ℝ) ^ (2 * s) * (optFlow split oddC s r₀ N v) ^ 2 := by
    intro j hj
    have hj_le : j ≤ J.sup id := Finset.le_sup (f := id) hj
    have hXN : 2 ^ j < N := by
      dsimp only [N]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hexit : allPathsExit split oddC (2 ^ j) r₀ N := allPathsExit_of_lt H hr hacyc hXN
    have hflow1 := sum_optFlow_firstCross_eq_one H s hr h3 hacyc hexit
    let F := firstCross split oddC (2 ^ j) r₀ N
    let Shell := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ Comp)
    have hF_sub : F ⊆ Shell := by
      intro v hv
      have hv_tree := firstCross_subset_treeNodes (split := split) (oddC := oddC) (2 ^ j) r₀ N hv
      obtain ⟨hvp, _, d, _, hTd⟩ := treeNodes_mem_spec H hr h3 hv_tree
      obtain ⟨hgt, hle⟩ := firstCross_mem_dyadic H (hJ j hj) hv
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hgt, ?_⟩, hComp v d hvp hTd⟩
      rwa [pow_succ']
    -- Cauchy-Schwarz: 1 = (∑ v ∈ F, (v^(-s)) * (v^s * I(v)))^2 ≤ (∑ v ∈ F, v^(-2s)) * (∑ v ∈ F, v^(2s) * I(v)^2)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun v => (v : ℝ) ^ (-s))
      (fun v => (v : ℝ) ^ s * optFlow split oddC s r₀ N v)
    have hprod_eq : ∑ v ∈ F, (v : ℝ) ^ (-s) * ((v : ℝ) ^ s * optFlow split oddC s r₀ N v) = 1 := by
      have hc : ∀ v ∈ F,
          (v : ℝ) ^ (-s) * ((v : ℝ) ^ s * optFlow split oddC s r₀ N v) = optFlow split oddC s r₀ N v := by
        intro v hv
        have hvp : 0 < v := (firstCross_mem_dyadic H (hJ j hj) hv).1.trans_le' (Nat.zero_le _)
        have hvr : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hvp
        rw [← mul_assoc, ← Real.rpow_add hvr, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [Finset.sum_congr rfl hc]
      exact hflow1
    have hsq1 : ∑ v ∈ F, ((v : ℝ) ^ (-s)) ^ 2 = ∑ v ∈ F, (v : ℝ) ^ (-(2 * s)) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hvr : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      rw [← Real.rpow_natCast ((v : ℝ) ^ (-s)) 2, ← Real.rpow_mul hvr]
      congr 1; push_cast; ring
    have hsq2 :
        ∑ v ∈ F, ((v : ℝ) ^ s * optFlow split oddC s r₀ N v) ^ 2 =
        ∑ v ∈ F, (v : ℝ) ^ (2 * s) * (optFlow split oddC s r₀ N v) ^ 2 := by
      apply Finset.sum_congr rfl
      intro v hv
      have hvr : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      rw [mul_pow, ← Real.rpow_natCast ((v : ℝ) ^ s) 2, ← Real.rpow_mul hvr]
      congr 2; push_cast; ring
    rw [hprod_eq, one_pow, hsq1, hsq2] at hcs
    -- Bound ∑ v ∈ F, v^(-(2s)) ≤ |Shell| * (2^j)^(-(2s))
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hmass_ub :
        ∑ v ∈ F, (v : ℝ) ^ (-(2 * s)) ≤ (Shell.card : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-(2 * s)) := by
      calc ∑ v ∈ F, (v : ℝ) ^ (-(2 * s))
          ≤ ∑ _v ∈ F, ((2 ^ j : ℕ) : ℝ) ^ (-(2 * s)) := by
              apply Finset.sum_le_sum
              intro v hv
              have hgt : 2 ^ j < v := (firstCross_mem_dyadic H (hJ j hj) hv).1
              have hle_r : ((2 ^ j : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hgt.le
              exact Real.rpow_le_rpow_of_nonpos h2j_pos hle_r (by linarith)
        _ = (F.card : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-(2 * s)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Shell.card : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-(2 * s)) := by
              apply mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hF_sub)
                (by positivity)
    have hF_nonempty : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      change ∑ v ∈ F, optFlow split oddC s r₀ N v = 1 at hflow1
      rw [hempty, Finset.sum_empty] at hflow1
      norm_num at hflow1
    have hShell_pos : (0 : ℝ) < (Shell.card : ℝ) := by
      have : 0 < Shell.card := Finset.card_pos.mpr (hF_nonempty.mono hF_sub)
      exact_mod_cast this
    have hE_nonneg : 0 ≤ ∑ v ∈ F, (v : ℝ) ^ (2 * s) * (optFlow split oddC s r₀ N v) ^ 2 := by
      apply Finset.sum_nonneg
      intro v _
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg v) _) (sq_nonneg _)
    have hmul_cs : 1 ≤ ((Shell.card : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-(2 * s))) *
        (∑ v ∈ F, (v : ℝ) ^ (2 * s) * (optFlow split oddC s r₀ N v) ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_right hmass_ub hE_nonneg)
    rw [div_le_iff₀ hShell_pos]
    have hinv_eq : ((2 ^ j : ℕ) : ℝ) ^ (2 * s) * ((2 ^ j : ℕ) : ℝ) ^ (-(2 * s)) = 1 := by
      rw [← Real.rpow_add h2j_pos, add_neg_cancel, Real.rpow_zero]
    have hscale := mul_le_mul_of_nonneg_left hmul_cs (Real.rpow_nonneg h2j_pos.le (2 * s))
    calc ((2 ^ j : ℕ) : ℝ) ^ (2 * s)
        = ((2 ^ j : ℕ) : ℝ) ^ (2 * s) * 1 := (mul_one _).symm
      _ ≤ ((2 ^ j : ℕ) : ℝ) ^ (2 * s) *
            (((Shell.card : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-(2 * s))) *
              (∑ v ∈ F, (v : ℝ) ^ (2 * s) * (optFlow split oddC s r₀ N v) ^ 2)) := hscale
      _ = (((2 ^ j : ℕ) : ℝ) ^ (2 * s) * ((2 ^ j : ℕ) : ℝ) ^ (-(2 * s))) *
            ((∑ v ∈ F, (v : ℝ) ^ (2 * s) * (optFlow split oddC s r₀ N v) ^ 2) * (Shell.card : ℝ)) := by
            ring
      _ = (∑ v ∈ F, (v : ℝ) ^ (2 * s) * (optFlow split oddC s r₀ N v) ^ 2) * (Shell.card : ℝ) := by
            rw [hinv_eq, one_mul]
  -- Pairwise disjointness of firstCross (2^j) across distinct j ∈ J
  have hpw : Set.PairwiseDisjoint (↑J : Set ℕ) (fun j => firstCross split oddC (2 ^ j) r₀ N) := by
    intro j1 hj1 j2 hj2 hne
    change Disjoint (firstCross split oddC (2 ^ j1) r₀ N) (firstCross split oddC (2 ^ j2) r₀ N)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨h1l, h1u⟩ := firstCross_mem_dyadic H (hJ j1 hj1) hv1
    obtain ⟨h2l, h2u⟩ := firstCross_mem_dyadic H (hJ j2 hj2) hv2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ j1 ≤ 2 ^ j2 := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 * 2 ^ j2 ≤ 2 ^ j1 := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hbi_sub : J.biUnion (fun j => firstCross split oddC (2 ^ j) r₀ N) ⊆
      treeNodes split oddC r₀ N := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨j, _, hvj⟩ := hv
    exact firstCross_subset_treeNodes (split := split) (oddC := oddC) (2 ^ j) r₀ N hvj
  calc
    ∑ j ∈ J, ((2 ^ j : ℕ) : ℝ) ^ (2 * s) /
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ Comp)).card : ℝ)
        ≤ ∑ j ∈ J, ∑ v ∈ firstCross split oddC (2 ^ j) r₀ N,
            (v : ℝ) ^ (2 * s) * (optFlow split oddC s r₀ N v) ^ 2 :=
          Finset.sum_le_sum hcut_energy
    _ = ∑ v ∈ J.biUnion (fun j => firstCross split oddC (2 ^ j) r₀ N),
            (v : ℝ) ^ (2 * s) * (optFlow split oddC s r₀ N v) ^ 2 :=
          (Finset.sum_biUnion hpw).symm
    _ ≤ ∑ v ∈ treeNodes split oddC r₀ N,
            (v : ℝ) ^ (2 * s) * (optFlow split oddC s r₀ N v) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hbi_sub
          intro v _ _
          exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg v) _) (sq_nonneg _)
    _ = wiredRes split oddC s r₀ N := sum_optFlow_sq_eq_wiredRes H s hr h3 hacyc
    _ ≤ C₀ := hR N

end GenericTree

/-! ## Section 2: General consequence from harmonic dyadic bound to `A(x) / x^β → +∞` -/

/-- From a uniform finite-sum bound `∑_{j ∈ J} 2^{jβ} / B_j ≤ C₀` over all `j ≥ j₀`,
deduce both `B_j / 2^{jβ} → +∞` and `A(x) / x^β → +∞` (all-scale, not just `limsup`!). -/
theorem shell_and_count_tendsto_atTop {Comp : Set ℕ} [DecidablePred (· ∈ Comp)]
    {β C₀ : ℝ} {j₀ : ℕ} (hβ : 0 < β)
    (hsum : ∀ J : Finset ℕ, (∀ j ∈ J, j₀ ≤ j) →
      ∑ j ∈ J, ((2 ^ j : ℕ) : ℝ) ^ β /
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ Comp)).card : ℝ) ≤ C₀)
    (hpos : ∀ j : ℕ, j₀ ≤ j →
      0 < ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ Comp)).card) :
    Tendsto (fun j : ℕ =>
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ Comp)).card : ℝ) /
          ((2 ^ j : ℕ) : ℝ) ^ β) atTop atTop ∧
    Tendsto (fun x : ℝ =>
        (((Finset.Icc 1 (Nat.floor x)).filter (· ∈ Comp)).card : ℝ) / x ^ β) atTop atTop := by
  let B : ℕ → ℕ := fun j => ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ Comp)).card
  have hB_tendsto : Tendsto (fun j : ℕ => (B j : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ β) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    -- Only finitely many j ≥ j₀ can have (B j) / 2^{jβ} < M', since each contributes > 1 / M' to the sum ≤ C₀!
    let bad (N : ℕ) : Finset ℕ :=
      (Finset.Ico j₀ N).filter (fun j => (B j : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ β < M')
    have hbad_card : ∀ N : ℕ, ((bad N).card : ℝ) ≤ C₀ * M' := by
      intro N
      have hsub := hsum (bad N) (fun j hj => (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1)
      have hterm : ∀ j ∈ bad N, M'⁻¹ ≤ ((2 ^ j : ℕ) : ℝ) ^ β / (B j : ℝ) := by
        intro j hj
        have hj0 : j₀ ≤ j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
        have hlt : (B j : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ β < M' := (Finset.mem_filter.mp hj).2
        have hBj_pos : (0 : ℝ) < (B j : ℝ) := Nat.cast_pos.mpr (hpos j hj0)
        have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos (by positivity) β
        have h1 : (B j : ℝ) ≤ M' * ((2 ^ j : ℕ) : ℝ) ^ β := (div_le_iff₀ h2j_pos).mp hlt.le
        rw [le_div_iff₀ hBj_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM'_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hM'_pos.ne', one_mul] at h2; linarith
      have hlb : ((bad N).card : ℝ) * M'⁻¹ ≤ C₀ := by
        calc ((bad N).card : ℝ) * M'⁻¹
            = ∑ _j ∈ bad N, M'⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ bad N, ((2 ^ j : ℕ) : ℝ) ^ β / (B j : ℝ) := Finset.sum_le_sum hterm
          _ ≤ C₀ := hsub
      have := mul_le_mul_of_nonneg_right hlb hM'_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hM'_pos.ne', mul_one] at this
    -- Since bad N is monotone in N with uniformly bounded cardinality, it stabilizes!
    obtain ⟨K, hK⟩ := exists_nat_gt (C₀ * M')
    have hbound : ∀ N : ℕ, (bad N).card ≤ K := by
      intro N
      have h1 : ((bad N).card : ℝ) < (K : ℝ) := (hbad_card N).trans_lt hK
      exact_mod_cast h1.le
    -- Existence of an N₀ beyond which no j is bad:
    have hex_N0 : ∃ N₀ ≥ j₀, ∀ j ≥ N₀, M' ≤ (B j : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ β := by
      by_contra hall
      push Not at hall
      -- Inductively pick K + 1 distinct bad indices ≥ j₀
      have hchain : ∀ m : ℕ, ∃ N : ℕ, j₀ ≤ N ∧ m ≤ (bad N).card := by
        intro m
        induction m with
        | zero => exact ⟨j₀, le_rfl, Nat.zero_le _⟩
        | succ m ih =>
          obtain ⟨N, hNj0, hmN⟩ := ih
          obtain ⟨j, hjN, hjbad⟩ := hall N hNj0
          refine ⟨j + 1, by omega, ?_⟩
          have hsub : bad N ⊆ bad (j + 1) :=
            Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega))
          have hj_not : j ∉ bad N := by
            simp only [bad, Finset.mem_filter, Finset.mem_Ico]; omega
          have hj_in : j ∈ bad (j + 1) := by
            simp only [bad, Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨by omega, Nat.lt_succ_self j⟩, hjbad⟩
          have hss : bad N ⊂ bad (j + 1) := Finset.ssubset_iff_of_subset hsub |>.mpr ⟨j, hj_in, hj_not⟩
          have hlt := Finset.card_lt_card hss
          omega
      obtain ⟨N, _, hK1⟩ := hchain (K + 1)
      have := hbound N
      omega
    obtain ⟨N₀, _, hN₀⟩ := hex_N0
    exact ⟨N₀, fun j hj => (le_max_left M 1).trans (hN₀ j hj)⟩
  refine ⟨hB_tendsto, ?_⟩
  rw [tendsto_atTop_atTop]
  intro M
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have h4β : (0 : ℝ) < (4 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
  obtain ⟨J₀, hJ₀⟩ := tendsto_atTop_atTop.mp hB_tendsto (M' * (4 : ℝ) ^ β)
  let J1 : ℕ := max J₀ j₀
  refine ⟨((2 ^ (J1 + 1) : ℕ) : ℝ), fun x hx => ?_⟩
  have hx_ge : 2 ^ (J1 + 1) ≤ Nat.floor x := Nat.le_floor hx
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hx
  let k : ℕ := Nat.log 2 (Nat.floor x)
  have hk_ge : J1 + 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) hx_ge
  let j : ℕ := k - 1
  have hj_ge : J₀ ≤ j := by omega
  have h2k_le : 2 ^ k ≤ Nat.floor x := Nat.pow_log_le_self 2 (by
    have : 0 < 2 ^ (J1 + 1) := by positivity
    omega)
  have hshell_sub :
      (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ Comp) ⊆
      (Finset.Icc 1 (Nat.floor x)).filter (· ∈ Comp) := by
    apply Finset.filter_subset_filter
    intro v hv
    rw [Finset.mem_Ioc] at hv
    rw [Finset.mem_Icc]
    have hj1k : j + 1 = k := by omega
    rw [hj1k] at hv
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    exact ⟨by omega, hv.2.trans h2k_le⟩
  have hcard_ge : (B j : ℝ) ≤ (((Finset.Icc 1 (Nat.floor x)).filter (· ∈ Comp)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hshell_sub
  have hx_lt_4 : x ≤ 4 * ((2 ^ j : ℕ) : ℝ) := by
    have h1 : Nat.floor x < 2 ^ (k + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.floor x)
    have h2 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    have h3 : (Nat.floor x : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 : 2 ^ (k + 1) = 4 * 2 ^ j := by
      have : k + 1 = j + 2 := by omega
      rw [this, pow_add]; ring
    have h4r : ((2 ^ (k + 1) : ℕ) : ℝ) = 4 * ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast h4
    linarith
  have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hxβ_le : x ^ β ≤ (4 : ℝ) ^ β * ((2 ^ j : ℕ) : ℝ) ^ β := by
    calc x ^ β ≤ (4 * ((2 ^ j : ℕ) : ℝ)) ^ β := Real.rpow_le_rpow hx_pos.le hx_lt_4 hβ.le
      _ = (4 : ℝ) ^ β * ((2 ^ j : ℕ) : ℝ) ^ β := Real.mul_rpow (by norm_num) h2j_pos.le
  have hB_lb : M' * (4 : ℝ) ^ β ≤ (B j : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ β := hJ₀ j hj_ge
  have h2jβ_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos h2j_pos β
  have hxβ_pos : (0 : ℝ) < x ^ β := Real.rpow_pos_of_pos hx_pos β
  have hB_mul : M' * ((4 : ℝ) ^ β * ((2 ^ j : ℕ) : ℝ) ^ β) ≤ (B j : ℝ) := by
    have := (le_div_iff₀ h2jβ_pos).mp hB_lb
    linarith
  have hM'_le : M' ≤ (((Finset.Icc 1 (Nat.floor x)).filter (· ∈ Comp)).card : ℝ) / x ^ β := by
    rw [le_div_iff₀ hxβ_pos]
    calc M' * x ^ β
        ≤ M' * ((4 : ℝ) ^ β * ((2 ^ j : ℕ) : ℝ) ^ β) := mul_le_mul_of_nonneg_left hxβ_le hM'_nonneg
      _ ≤ (B j : ℝ) := hB_mul
      _ ≤ (((Finset.Icc 1 (Nat.floor x)).filter (· ∈ Comp)).card : ℝ) := hcard_ge
  exact (le_max_left M 0).trans hM'_le

/-! ## Section 3: Unconditional All-Scale Dyadic Shell & Counting Theorems on `3x + 1` -/

private theorem treeHyp_pos :
    TreeHyp Collatz.shortcutStep isSplit oddChild where
  two_step := fun m => by
    rw [Collatz.shortcutStep_of_even ⟨m, by omega⟩]; omega
  odd_pos := fun hs => (oddChild_spec hs).1
  odd_odd := fun hs => (oddChild_spec hs).2.1
  odd_mod3 := fun hs => (oddChild_spec hs).2.2.1
  odd_step := fun hs => (oddChild_spec hs).2.2.2.1
  odd_le_two := fun hs => by unfold oddChild; omega

private theorem wiredRes_eq_wiredResistance (s : ℝ) (m N : ℕ) :
    wiredRes isSplit oddChild s m N = wiredResistance s m N := by
  induction N generalizing m with
  | zero => rfl
  | succ N ih =>
    unfold wiredRes wiredResistance
    rw [ih (2 * m), ih (oddChild m)]

open Classical in
/-- **Unconditional All-Scale Dyadic-Cut Harmonic Bound on `3x + 1`:**
For EVERY positive integer `n`, there exist `r₀ > 0` and `C₀ > 0` such that for EVERY finite
set `J` of dyadic levels with `r₀ ≤ 2^j`,
`∑_{j ∈ J} 2^{(3/4) j} / |CollatzComponent n ∩ (2^j, 2^{j+1}]| ≤ C₀`. -/
theorem collatz_dyadic_shell_harmonic_bound {n : ℕ} (hn : 0 < n) :
    ∃ (r₀ : ℕ) (C₀ : ℝ), 0 < r₀ ∧ 0 < C₀ ∧
      (∀ j : ℕ, r₀ ≤ 2 ^ j →
        0 < ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ CollatzComponent n)).card) ∧
      (∀ J : Finset ℕ, (∀ j ∈ J, r₀ ≤ 2 ^ j) →
        ∑ j ∈ J, ((2 ^ j : ℕ) : ℝ) ^ ((3 : ℝ) / 4) /
          (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ CollatzComponent n)).card : ℝ) ≤ C₀) := by
  obtain ⟨r₀, hrpos, hr3, hrC, hacyc⟩ := exists_acyclic_threeFree_root hn
  obtain ⟨C_max, hC_pos, hR_unif⟩ := wiredResistance_three_eighths_uniform
  let C₀ : ℝ := C_max * (r₀ : ℝ) ^ (2 * ((3 : ℝ) / 8))
  have hC₀_pos : 0 < C₀ := mul_pos hC_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hrpos) _)
  have hComp : ∀ v d : ℕ, 0 < v → Collatz.shortcutStep^[d] v = r₀ → v ∈ CollatzComponent n :=
    fun v d hv hd => mem_collatzComponent_of_shortcutStep_iter hv (hd.symm ▸ hrC)
  have hR_bound : ∀ N : ℕ, wiredRes isSplit oddChild (3 / 8) r₀ N ≤ C₀ := by
    intro N
    rw [wiredRes_eq_wiredResistance]
    exact hR_unif r₀ N hrpos hr3
  refine ⟨r₀, C₀, hrpos, hC₀_pos, ?_, ?_⟩
  · intro j hj
    let N := 2 ^ (j + 1)
    have hXN : 2 ^ j < N := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)
    have hexit := allPathsExit_of_lt treeHyp_pos hrpos hacyc hXN
    have hflow1 := sum_optFlow_firstCross_eq_one treeHyp_pos (3 / 8) hrpos hr3 hacyc hexit
    have hF_ne : (firstCross isSplit oddChild (2 ^ j) r₀ N).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hflow1
      norm_num at hflow1
    obtain ⟨v, hv⟩ := hF_ne
    have hv_tree := firstCross_subset_treeNodes (split := isSplit) (oddC := oddChild) (2 ^ j) r₀ N hv
    obtain ⟨hvp, _, d, _, hTd⟩ := treeNodes_mem_spec treeHyp_pos hrpos hr3 hv_tree
    obtain ⟨hgt, hle⟩ := firstCross_mem_dyadic treeHyp_pos hj hv
    refine Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, ?_⟩, hComp v d hvp hTd⟩⟩
    rwa [pow_succ']
  · intro J hJ
    have hmain := dyadic_cut_harmonic_sum_le treeHyp_pos (Comp := CollatzComponent n)
      (s := 3 / 8) (C₀ := C₀) hrpos hr3 (by norm_num) hacyc hComp hR_bound J hJ
    simpa [show 2 * ((3 : ℝ) / 8) = (3 : ℝ) / 4 by ring] using hmain

open Classical in
/-- **Unconditional All-Scale Dyadic Shell & Counting Growth (`|C(n) ∩ [1, x]| / x^{3/4} → +∞`):**
For EVERY positive integer `n`, BOTH its dyadic shells `(2^j, 2^{j+1}]` AND its cumulative
count `[1, x]` grow strictly faster than `2^{(3/4)j}` and `x^{3/4}` at ALL scales. -/
theorem collatz_all_scale_density_three_quarters {n : ℕ} (hn : 0 < n) :
    Tendsto (fun j : ℕ =>
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ CollatzComponent n)).card : ℝ) /
          ((2 ^ j : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) atTop atTop ∧
    Tendsto (fun x : ℝ =>
        (((Finset.Icc 1 (Nat.floor x)).filter (· ∈ CollatzComponent n)).card : ℝ) /
          x ^ ((3 : ℝ) / 4)) atTop atTop := by
  obtain ⟨r₀, C₀, hrpos, _, hpos, hsum⟩ := collatz_dyadic_shell_harmonic_bound hn
  let j₀ : ℕ := Nat.log 2 r₀ + 1
  have hj₀ : ∀ j : ℕ, j₀ ≤ j → r₀ ≤ 2 ^ j := by
    intro j hj
    have h1 : r₀ < 2 ^ j₀ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r₀
    have h2 : 2 ^ j₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  exact shell_and_count_tendsto_atTop (Comp := CollatzComponent n) (β := 3 / 4) (C₀ := C₀) (j₀ := j₀)
    (by norm_num) (fun J hJ => hsum J (fun j hj => hj₀ j (hJ j hj)))
    (fun j hj => hpos j (hj₀ j hj))

/-! ## Section 4: Unconditional All-Scale Dyadic Shell & Counting Theorems on `3x - 1` -/

private theorem treeHyp_neg :
    TreeHyp shortcutNeg isSplitNeg oddChildNeg where
  two_step := shortcutNeg_two_mul
  odd_pos := fun hs => (oddChildNeg_spec hs).1
  odd_odd := fun hs => (oddChildNeg_spec hs).2.1
  odd_mod3 := fun hs => (oddChildNeg_spec hs).2.2.1
  odd_step := fun hs => (oddChildNeg_spec hs).2.2.2.1
  odd_le_two := fun hs => by have := (oddChildNeg_spec hs).2.2.2.2; omega

private theorem wiredRes_eq_wiredResistanceNeg (s : ℝ) (m N : ℕ) :
    wiredRes isSplitNeg oddChildNeg s m N = wiredResistanceNeg s m N := by
  induction N generalizing m with
  | zero => rfl
  | succ N ih =>
    unfold wiredRes wiredResistanceNeg
    rw [ih (2 * m), ih (oddChildNeg m)]

open Classical in
/-- **Unconditional All-Scale Dyadic-Cut Harmonic Bound on `3x - 1` (Sign-Blindness Control):**
For EVERY positive integer `n` (including the non-unit cycle components `C⁻(5)` and `C⁻(17)`),
`∑_{j ∈ J} 2^{(3/4) j} / |NegCollatzComponent n ∩ (2^j, 2^{j+1}]| ≤ C₀`. -/
theorem negCollatz_dyadic_shell_harmonic_bound {n : ℕ} (hn : 0 < n) :
    ∃ (r₀ : ℕ) (C₀ : ℝ), 0 < r₀ ∧ 0 < C₀ ∧
      (∀ j : ℕ, r₀ ≤ 2 ^ j →
        0 < ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ NegCollatzComponent n)).card) ∧
      (∀ J : Finset ℕ, (∀ j ∈ J, r₀ ≤ 2 ^ j) →
        ∑ j ∈ J, ((2 ^ j : ℕ) : ℝ) ^ ((3 : ℝ) / 4) /
          (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ NegCollatzComponent n)).card : ℝ) ≤ C₀) := by
  obtain ⟨r₀, hrpos, hr3, hrC, hacyc, hhigh⟩ := exists_high_acyclic_threeFree_root_neg hn 1000
  obtain ⟨C_max, hC_pos, hR_unif⟩ := wiredResistanceNeg_three_eighths_of_high_backward hrpos hr3 hhigh
  let C₀ : ℝ := C_max * (r₀ : ℝ) ^ (2 * ((3 : ℝ) / 8))
  have hC₀_pos : 0 < C₀ := mul_pos hC_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hrpos) _)
  have hComp : ∀ v d : ℕ, 0 < v → shortcutNeg^[d] v = r₀ → v ∈ NegCollatzComponent n :=
    fun v d hv hd => mem_negCollatzComponent_of_shortcutNeg_iter hv hrC hd
  have hR_bound : ∀ N : ℕ, wiredRes isSplitNeg oddChildNeg (3 / 8) r₀ N ≤ C₀ := by
    intro N
    rw [wiredRes_eq_wiredResistanceNeg]
    exact hR_unif N
  refine ⟨r₀, C₀, hrpos, hC₀_pos, ?_, ?_⟩
  · intro j hj
    let N := 2 ^ (j + 1)
    have hXN : 2 ^ j < N := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)
    have hexit := allPathsExit_of_lt treeHyp_neg hrpos hacyc hXN
    have hflow1 := sum_optFlow_firstCross_eq_one treeHyp_neg (3 / 8) hrpos hr3 hacyc hexit
    have hF_ne : (firstCross isSplitNeg oddChildNeg (2 ^ j) r₀ N).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hflow1
      norm_num at hflow1
    obtain ⟨v, hv⟩ := hF_ne
    have hv_tree := firstCross_subset_treeNodes (split := isSplitNeg) (oddC := oddChildNeg) (2 ^ j) r₀ N hv
    obtain ⟨hvp, _, d, _, hTd⟩ := treeNodes_mem_spec treeHyp_neg hrpos hr3 hv_tree
    obtain ⟨hgt, hle⟩ := firstCross_mem_dyadic treeHyp_neg hj hv
    refine Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, ?_⟩, hComp v d hvp hTd⟩⟩
    rwa [pow_succ']
  · intro J hJ
    have hmain := dyadic_cut_harmonic_sum_le treeHyp_neg (Comp := NegCollatzComponent n)
      (s := 3 / 8) (C₀ := C₀) hrpos hr3 (by norm_num) hacyc hComp hR_bound J hJ
    simpa [show 2 * ((3 : ℝ) / 8) = (3 : ℝ) / 4 by ring] using hmain

open Classical in
/-- **Unconditional All-Scale Dyadic Shell & Counting Growth on `3x - 1` (`|C⁻(n) ∩ [1, x]| / x^{3/4} → +∞`):**
Holds for EVERY `n > 0` on `3x - 1`, proving that even the all-scale `x^{3/4}` Thomson
density theorem is sign-blind (verified explicitly on `C⁻(5)` and `C⁻(17)` below). -/
theorem negCollatz_all_scale_density_three_quarters {n : ℕ} (hn : 0 < n) :
    Tendsto (fun j : ℕ =>
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ NegCollatzComponent n)).card : ℝ) /
          ((2 ^ j : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) atTop atTop ∧
    Tendsto (fun x : ℝ =>
        (((Finset.Icc 1 (Nat.floor x)).filter (· ∈ NegCollatzComponent n)).card : ℝ) /
          x ^ ((3 : ℝ) / 4)) atTop atTop := by
  obtain ⟨r₀, C₀, hrpos, _, hpos, hsum⟩ := negCollatz_dyadic_shell_harmonic_bound hn
  let j₀ : ℕ := Nat.log 2 r₀ + 1
  have hj₀ : ∀ j : ℕ, j₀ ≤ j → r₀ ≤ 2 ^ j := by
    intro j hj
    have h1 : r₀ < 2 ^ j₀ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r₀
    have h2 : 2 ^ j₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  exact shell_and_count_tendsto_atTop (Comp := NegCollatzComponent n) (β := 3 / 4) (C₀ := C₀) (j₀ := j₀)
    (by norm_num) (fun J hJ => hsum J (fun j hj => hj₀ j (hJ j hj)))
    (fun j hj => hpos j (hj₀ j hj))

open Classical in
/-- Explicit non-unit cycle control: `C⁻(5)` is disjoint from `C⁻(1)` yet `|C⁻(5) ∩ [1, x]| / x^{3/4} → +∞`. -/
theorem negCollatz_five_all_scale_density :
    5 ∉ NegCollatzComponent 1 ∧
    Tendsto (fun x : ℝ =>
        (((Finset.Icc 1 (Nat.floor x)).filter (· ∈ NegCollatzComponent 5)).card : ℝ) /
          x ^ ((3 : ℝ) / 4)) atTop atTop :=
  ⟨negCollatz_five_not_in_one_component,
    (negCollatz_all_scale_density_three_quarters (n := 5) (by norm_num)).2⟩

end Langlands.DyadicCutDensity
