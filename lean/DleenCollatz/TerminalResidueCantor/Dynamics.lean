import Collatz.Basic

/-!
# Paper 19: safe paths and disjoint cycle entrances

The safe-path definition stops at arrival. In particular it places no lower
bound on the orbit after the target. The density addition lemma is purely
finite counting followed by limits, and does not use a density-one theorem.
-/

noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace Collatz.TerminalResidueCantor

def safePredecessors (a : ℕ) : Set ℕ :=
  {n | ∃ t, (Collatz.step^[t]) n = a ∧ ∀ j ≤ t, a ≤ (Collatz.step^[j]) n}

theorem safePredecessors_refl (a : ℕ) : a ∈ safePredecessors a :=
  ⟨0, rfl, fun j hj => by
    have hjzero : j = 0 := by omega
    subst j
    exact le_rfl⟩

/-- Membership invariance holds strictly above the stopping target. -/
theorem safePredecessors_step_iff {n a : ℕ} (hna : a < n) :
    n ∈ safePredecessors a ↔ Collatz.step n ∈ safePredecessors a := by
  constructor
  · rintro ⟨t, ht, hs⟩
    cases t with
    | zero => simp at ht; omega
    | succ t =>
      refine ⟨t, ?_, fun j hj => ?_⟩
      · simpa only [Function.iterate_succ_apply] using ht
      · simpa only [Function.iterate_succ_apply] using hs (j + 1) (by omega)
  · rintro ⟨t, ht, hs⟩
    refine ⟨t + 1, ?_, fun j hj => ?_⟩
    · simpa only [Function.iterate_succ_apply] using ht
    · cases j with
      | zero => exact hna.le
      | succ j => simpa only [Function.iterate_succ_apply] using hs j (by omega)

theorem safePredecessors_five_two : 5 ∈ safePredecessors 2 := by
  refine ⟨4, by decide, ?_⟩
  intro j hj
  interval_cases j <;> decide

theorem step_two_mul (n : ℕ) : Collatz.step (2 * n) = n := by
  rw [Collatz.step, ite_eq_left (show Even (2 * n) from ⟨n, by omega⟩)]
  omega

theorem step_multiple_three_even {n : ℕ} (h : 3 ∣ Collatz.step n) : Even n := by
  by_contra hn
  rw [Collatz.step, ite_eq_right hn] at h
  omega

/-- The multiple-of-three branch has only dyadic ancestors, with no
convergence assumption. -/
theorem predecessor_multiple_three_dyadic {a n t : ℕ} (ha : 3 ∣ a)
    (ht : (Collatz.step^[t]) n = a) : ∃ k, n = 2 ^ k * a := by
  induction t generalizing n with
  | zero => exact ⟨0, by simpa using ht⟩
  | succ t ih =>
    obtain ⟨k, hk⟩ := ih (n := Collatz.step n)
      (by simpa only [Function.iterate_succ_apply] using ht)
    have hthree : 3 ∣ Collatz.step n := by
      rw [hk]
      exact dvd_mul_of_dvd_right ha _
    obtain ⟨m, hm⟩ := step_multiple_three_even hthree
    have hn : n = 2 * Collatz.step n := by
      have hnm : n = 2 * m := by omega
      rw [hnm, step_two_mul]
    exact ⟨k + 1, by rw [hn, hk, pow_succ]; ring⟩

theorem dyadic_mem_safePredecessors (a k : ℕ) : 2 ^ k * a ∈ safePredecessors a := by
  induction k with
  | zero => simpa using safePredecessors_refl a
  | succ k ih =>
    obtain ⟨t, ht, hs⟩ := ih
    have hstep : Collatz.step (2 ^ (k + 1) * a) = 2 ^ k * a := by
      have heq : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by rw [pow_succ]; ring
      rw [heq, step_two_mul]
    refine ⟨t + 1, ?_, fun j hj => ?_⟩
    · rw [Function.iterate_succ_apply, hstep]; exact ht
    · cases j with
      | zero =>
        change a ≤ 2 ^ (k + 1) * a
        exact Nat.le_mul_of_pos_left a (by positivity)
      | succ j =>
        rw [Function.iterate_succ_apply, hstep]
        exact hs j (by omega)

theorem safePredecessors_multiple_three {a : ℕ} (ha : 3 ∣ a) :
    safePredecessors a = {n | ∃ k, n = 2 ^ k * a} := by
  ext n
  constructor
  · rintro ⟨t, ht, _⟩
    exact predecessor_multiple_three_dyadic ha ht
  · rintro ⟨k, rfl⟩
    exact dyadic_mem_safePredecessors a k

theorem safe_sibling_step (a : ℕ) : Collatz.step (6 * a + 2) = 3 * a + 1 := by
  have heq : 6 * a + 2 = 2 * (3 * a + 1) := by omega
  rw [heq, step_two_mul]

theorem safe_sibling_unit (a : ℕ) : ¬ 3 ∣ 6 * a + 2 := by omega

/-- Entrances which immediately enter a forward-invariant cycle have
disjoint full predecessor sets. Safety is not needed for disjointness. -/
theorem cycle_entrance_predecessors_disjoint {X : Type*} (f : X → X)
    (cycle : Set X) (hclosed : ∀ x ∈ cycle, f x ∈ cycle)
    {a b : X} (ha : a ∉ cycle) (hb : b ∉ cycle)
    (hfa : f a ∈ cycle) (hfb : f b ∈ cycle) (hne : a ≠ b) :
    Disjoint {n | ∃ k, (f^[k]) n = a} {n | ∃ k, (f^[k]) n = b} := by
  have hstay (x : X) (hx : x ∈ cycle) (k : ℕ) : (f^[k]) x ∈ cycle := by
    induction k with
    | zero => exact hx
    | succ k ih => simpa only [Function.iterate_succ_apply'] using hclosed _ ih
  have hafter (x : X) (hx : f x ∈ cycle) (k : ℕ) (hk : 0 < k) :
      (f^[k]) x ∈ cycle := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simpa only [Function.iterate_succ_apply] using hstay (f x) hx j
  rw [Set.disjoint_left]
  rintro n ⟨k, hk⟩ ⟨l, hl⟩
  rcases lt_trichotomy k l with h | h | h
  · apply hb
    have he : (f^[l - k]) a = b := by
      rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
      exact hl
    exact he ▸ hafter a hfa (l - k) (by omega)
  · exact hne (hk.symm.trans (h ▸ hl))
  · apply ha
    have he : (f^[k - l]) b = a := by
      rw [← hl, ← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
      exact hk
    exact he ▸ hafter b hfb (k - l) (by omega)

def naturalFrequency (A : Set ℕ) (N : ℕ) : ℝ := by
  classical
  exact ((Finset.range N).filter (· ∈ A)).card / (N : ℝ)

def HasNaturalDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (naturalFrequency A) atTop (𝓝 d)

/-- Finite disjoint predecessor densities add below the containing cell
density. This supplies the measure budget used in Corollary `cor:cycle`. -/
theorem finite_density_budget {ι : Type*} (s : Finset ι) (A : ι → Set ℕ)
    (B : Set ℕ) (d : ι → ℝ) (p : ℝ)
    (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hsub : ∀ i ∈ s, A i ⊆ B)
    (hA : ∀ i ∈ s, HasNaturalDensity (A i) (d i))
    (hB : HasNaturalDensity B p) : (∑ i ∈ s, d i) ≤ p := by
  classical
  have hcount (N : ℕ) :
      (∑ i ∈ s, ((Finset.range N).filter (· ∈ A i)).card) ≤
        ((Finset.range N).filter (· ∈ B)).card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro n hn
      obtain ⟨i, hi, hn⟩ := Finset.mem_biUnion.mp hn
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,
        hsub i hi (Finset.mem_filter.mp hn).2⟩
    · intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro n hn hm
      exact Set.disjoint_left.mp (hdisj hi hj hij)
        (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hm).2
  have hfreq (N : ℕ) : (∑ i ∈ s, naturalFrequency (A i) N) ≤ naturalFrequency B N := by
    simp only [naturalFrequency, ← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount N) (Nat.cast_nonneg N)
  exact le_of_tendsto_of_tendsto (tendsto_finsetSum s fun i hi => hA i hi)
    hB (Eventually.of_forall hfreq)

end Collatz.TerminalResidueCantor
