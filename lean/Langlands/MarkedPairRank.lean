import Mathlib.Tactic

/-!
# Pairwise products and word complexity

Finite linear and counting steps for research/integer-geometry/pair-rank.md.
The interfaces are written for arbitrary extension graphs. Establishing
the language hypotheses for the orbit and using the arithmetic complexity
theorem remain written steps.
-/

open Finset

namespace MarkedPairRank

variable {K X Y Z I J : Type*} [Field K]

/-- A function on prefixes and the last bit times a function on the
branching prefixes give independent lifts, by subtracting the two sides. -/
theorem extension_independent [Fintype I] [Fintype J]
    (prev : Y → X) (onto : Function.Surjective prev)
    (lo hi : Z → Y) (same : ∀ z, prev (hi z) = prev (lo z))
    (f : I → X → K) (g : J → Y → K)
    (hf : LinearIndependent K f)
    (hg : LinearIndependent K (fun j z => g j (hi z) - g j (lo z))) :
    LinearIndependent K (Sum.elim (fun i => f i ∘ prev) g) := by
  rw [Fintype.linearIndependent_iff] at hf hg ⊢
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  have val (y : Y) :
      (∑ i, c (.inl i) * f i (prev y)) + (∑ j, c (.inr j) * g j y) = 0 := by
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.zero_apply] using congrFun hc y
  have right : ∀ j, c (.inr j) = 0 := by
    apply hg (fun j => c (.inr j))
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Pi.zero_apply]
    have hh := val (hi z)
    rw [same] at hh
    exact sub_eq_zero.mpr (add_left_cancel (hh.trans (val (lo z)).symm))
  have left : ∀ i, c (.inl i) = 0 := by
    apply hf (fun i => c (.inl i))
    funext x
    obtain ⟨y, rfl⟩ := onto x
    simpa [right] using val y
  exact Sum.rec left right

/-- Pivot positions of distinct branching depths give independent differences. -/
theorem triangular [Fintype I] (v : I → X → K) (pivot : I → X)
    (pos : I → ℕ) (inj : Function.Injective pos)
    (diag : ∀ i, v i (pivot i) ≠ 0)
    (off : ∀ i j, pos i < pos j → v i (pivot j) = 0) :
    LinearIndependent K v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let s := univ.filter fun j => c j ≠ 0
  have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,big⟩ := exists_max_image s pos hs
  have e := congrFun hc (pivot j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
  rw [sum_eq_single_of_mem j (mem_univ _)] at e
  · exact (mul_ne_zero (mem_filter.mp hj).2 (diag j)) e
  · intro k _ hk
    by_cases h : c k = 0
    · rw [h, zero_mul]
    have small := big k (mem_filter.mpr ⟨mem_univ _,h⟩)
    have ne : pos k ≠ pos j := fun h => hk (inj h)
    rw [off k j (lt_of_le_of_ne small ne), mul_zero]

/-- Increment summation with a local branching estimate. The multiplier
A can be fixed once for all sizes up to the desired depth. -/
theorem telescope (p H s b : ℕ → ℕ) (C A N : ℕ)
    (initial : p 1 ≤ A * H 1)
    (step : ∀ i, p (i+1) = p i + s i)
    (growth : ∀ i, H i + b i ≤ H (i+1))
    (price : ∀ i ≤ N, 0 < i → H i ≤ C*i)
    (branch : ∀ q j, 1 ≤ q → q ≤ j → j ≤ 2*q+1 →
      b q ≤ 2*C → s j ≤ A * b j) :
    ∀ n ≤ N, 0 < n → p n ≤ A * H n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn pos
    by_cases h : n = 1
    · subst n
      exact initial
    have budget (i j : ℕ) (hle : i ≤ j) :
        H i + ∑ l ∈ Ico i j, b l ≤ H j := by
      induction j, hle using Nat.le_induction with
      | base => simp
      | succ j hj ind =>
        rw [sum_Ico_succ_top hj, ← add_assoc]
        exact le_trans (Nat.add_le_add_right ind _) (growth _)
    have small : ∑ j ∈ Ico (n/2) n, b j ≤ ∑ _j ∈ Ico (n/2) n, 2*C := by
      have hh := budget (n/2) n (by omega)
      rw [sum_const, Nat.card_Ico, smul_eq_mul]
      calc
        _ ≤ H n := le_trans (Nat.le_add_left _ _) hh
        _ ≤ C*n := price n hn pos
        _ ≤ _ := by
          have h2 : n ≤ (n-n/2)*2 := by omega
          exact (Nat.mul_le_mul_left C h2).trans_eq (by ring)
    obtain ⟨q,hq,hb⟩ := exists_le_of_sum_le (nonempty_Ico.mpr (by omega)) small
    obtain ⟨lq,qn⟩ := mem_Ico.mp hq
    have qpos : 0 < q := by omega
    have sub (i : ℕ) (qi : q ≤ i) (ii : i ≤ n) : p i ≤ A * H i := by
      induction i, qi using Nat.le_induction with
      | base => exact ih q qn (by omega) qpos
      | succ i qi ind =>
        rw [step]
        calc
          _ ≤ A*H i + A*b i := Nat.add_le_add (ind (by omega))
            (branch q i qpos qi (by omega) hb)
          _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left A (growth i)
    exact sub n qn.le le_rfl

end MarkedPairRank
