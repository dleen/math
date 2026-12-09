import Mathlib

/-!
# Paper 25: digit constraints and prefix counts

These are the topological and counting steps for the appendix's schedule
construction. The separation/recovery of alternating Hankel-test intervals
is not assumed or asserted. `two_schedule_prefix_bounds` states precisely
what follows once the two free-position schedules have the stated counts.
-/

namespace Collatz.PrescribedContinuations

open Finset

def digitFamily (free : ℕ → Prop) : Set (ℕ → Bool) :=
  {x | ∀ i, ¬ free i → x i = false}

noncomputable def digitPrefixes (free : ℕ → Prop) (s : ℕ) : Finset (Fin s → Bool) := by
  classical
  exact univ.filter fun w => ∀ i, ¬ free i.val → w i = false

noncomputable def freeCount (free : ℕ → Prop) (s : ℕ) : ℕ := by
  classical
  exact (univ.filter fun i : Fin s => free i.val).card

theorem digitFamily_closed (free : ℕ → Prop) : IsClosed (digitFamily free) := by
  classical
  have he : digitFamily free = ⋂ i : ℕ, {x : ℕ → Bool | ¬ free i → x i = false} := by
    ext x
    simp [digitFamily]
  rw [he]
  apply isClosed_iInter
  intro i
  by_cases h : free i
  · simp [h]
  · simpa [h] using (isClosed_eq (continuous_apply i) (continuous_const (y := false)))

/-- Every locally admissible word extends to the closed digit family by
forcing all later positions to zero. Thus this counts genuine prefixes. -/
theorem digit_prefix_iff_extend (free : ℕ → Prop) (s : ℕ) (w : Fin s → Bool) :
    w ∈ digitPrefixes free s ↔
      ∃ x ∈ digitFamily free, ∀ i : Fin s, x i.val = w i := by
  classical
  simp only [digitPrefixes,mem_filter,mem_univ,true_and]
  constructor
  · intro hw
    let x : ℕ → Bool := fun n => if hn : n < s then w ⟨n,hn⟩ else false
    refine ⟨x,?_,?_⟩
    · intro n hn
      dsimp [x]
      split_ifs with hs
      · exact hw ⟨n,hs⟩ hn
      · rfl
    · intro i
      simp [x,i.isLt]
  · rintro ⟨x,hx,hw⟩ i hi
    rw [← hw i]
    exact hx i hi

private noncomputable def digitPrefixEquiv (free : ℕ → Prop) (s : ℕ) :
    {w // w ∈ digitPrefixes free s} ≃ ({i : Fin s // free i.val} → Bool) := by
  classical
  exact {
    toFun := fun w i => w.val i.val
    invFun := fun v => ⟨fun i => if h : free i.val then v ⟨i,h⟩ else false, by
      simp only [digitPrefixes,mem_filter,mem_univ,true_and]
      intro i hi
      simp [hi]⟩
    left_inv := by
      intro w
      apply Subtype.ext
      funext i
      by_cases hi : free i.val
      · simp [hi]
      · have hw := (mem_filter.mp w.property).2 i hi
        simp [hi,hw]
    right_inv := by
      intro v
      funext i
      simp [i.property] }

/-- A schedule with `f(s)` free positions has exactly `2^f(s)` extendable
prefixes, independently of the values of those free bits. -/
theorem digit_prefix_card (free : ℕ → Prop) (s : ℕ) :
    (digitPrefixes free s).card = 2^(freeCount free s) := by
  classical
  have h := Fintype.card_congr (digitPrefixEquiv free s)
  simpa [freeCount,Fintype.card_subtype] using h

/-- A closed union of two digit schedules has the appendix's exact factor-two
prefix enclosure whenever both are below the target and one attains it. -/
theorem two_schedule_prefix_bounds (free₀ free₁ : ℕ → Prop) (s target : ℕ)
    (h₀ : freeCount free₀ s ≤ target) (h₁ : freeCount free₁ s ≤ target)
    (heq : freeCount free₀ s = target ∨ freeCount free₁ s = target) :
    2^target ≤ (digitPrefixes free₀ s ∪ digitPrefixes free₁ s).card ∧
      (digitPrefixes free₀ s ∪ digitPrefixes free₁ s).card ≤ 2^(1+target) := by
  classical
  constructor
  · rcases heq with h | h
    · simpa [digit_prefix_card,h] using card_le_card
        (subset_union_left (s₁ := digitPrefixes free₀ s) (s₂ := digitPrefixes free₁ s))
    · simpa [digit_prefix_card,h] using card_le_card
        (subset_union_right (s₁ := digitPrefixes free₀ s) (s₂ := digitPrefixes free₁ s))
  · calc
      _ ≤ (digitPrefixes free₀ s).card+(digitPrefixes free₁ s).card := card_union_le _ _
      _ = 2^(freeCount free₀ s)+2^(freeCount free₁ s) := by rw [digit_prefix_card,digit_prefix_card]
      _ ≤ 2^target+2^target := Nat.add_le_add (Nat.pow_le_pow_right (by decide) h₀)
        (Nat.pow_le_pow_right (by decide) h₁)
      _ = _ := by rw [pow_add]; simp; omega

def mechanicalFree (p : ℝ) (i : ℕ) : Prop :=
  ⌊p*(i+1)⌋₊ = ⌊p*i⌋₊+1

theorem freeCount_succ (free : ℕ → Prop) [DecidablePred free] (s : ℕ) :
    freeCount free (s+1) = freeCount free s + if free s then 1 else 0 := by
  classical
  simp only [freeCount,Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro i _
    by_cases h : free i.val <;> simp [h]
  · by_cases h : free s <;> simp [h]

/-- The elementary floor schedule realizes `2^⌊ps⌋` exactly at every length.
This is the counting baseline, without the Hankel-deficit source restriction. -/
theorem mechanical_freeCount {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (s : ℕ) :
    freeCount (mechanicalFree p) s = ⌊p*s⌋₊ := by
  classical
  induction s with
  | zero => simp [freeCount]
  | succ s ih =>
    rw [freeCount_succ,ih]
    have h₀ : ⌊p*(s : ℝ)⌋₊ ≤ ⌊p*((s : ℝ)+1)⌋₊ :=
      Nat.floor_mono (by nlinarith)
    have h₁ : ⌊p*((s : ℝ)+1)⌋₊ ≤ ⌊p*(s : ℝ)⌋₊+1 := by
      rw [← Nat.floor_add_one (mul_nonneg hp (Nat.cast_nonneg s))]
      apply Nat.floor_mono
      nlinarith
    simp only [Nat.cast_add,Nat.cast_one]
    by_cases hstep : mechanicalFree p s
    · rw [ite_eq_left hstep]
      exact hstep.symm
    · rw [ite_eq_right hstep,add_zero]
      change ¬ (⌊p*((s : ℝ)+1)⌋₊ = ⌊p*(s : ℝ)⌋₊+1) at hstep
      omega

theorem mechanical_prefix_count {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (s : ℕ) :
    (digitPrefixes (mechanicalFree p) s).card = 2^⌊p*s⌋₊ := by
  rw [digit_prefix_card,mechanical_freeCount hp hp']

end Collatz.PrescribedContinuations
