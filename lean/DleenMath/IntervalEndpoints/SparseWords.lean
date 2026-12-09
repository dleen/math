import Mathlib

/-!
# The finite sparse language in Paper 18, Section 8

An automaton state records how many zeroes are still forced after the most
recent one. The language, its cardinality recurrence, and its exponential
bounds are proved from this finite definition.
-/
namespace DleenMath.IntervalEndpoints
open scoped BigOperators

/-- Membership in the `K`-sparse binary language, with `r` initial forced zeroes. -/
def SparseAllowed (K : ℕ) : ℕ → List Bool → Prop
  | _, [] => True
  | r, false :: w => SparseAllowed K (r - 1) w
  | r, true :: w => r = 0 ∧ SparseAllowed K K w

instance (K r : ℕ) (w : List Bool) : Decidable (SparseAllowed K r w) := by
  induction w generalizing r with
  | nil => exact isTrue trivial
  | cons b w ih => cases b <;> dsimp [SparseAllowed] <;> infer_instance

/-- All accepted words of a given length; no arithmetic approximation input. -/
def sparseWords (K : ℕ) : ℕ → ℕ → Finset (List Bool)
  | _, 0 => {[]}
  | r, n + 1 =>
    (sparseWords K (r - 1) n).image (false :: ·) ∪
      if r = 0 then (sparseWords K K n).image (true :: ·) else ∅

/-- The automaton language is exactly `SparseAllowed` at the specified length. -/
theorem mem_sparseWords (K r n : ℕ) (w : List Bool) :
    w ∈ sparseWords K r n ↔ w.length = n ∧ SparseAllowed K r w := by
  induction n generalizing r w with
  | zero => cases w <;> simp [sparseWords, SparseAllowed]
  | succ n ih =>
    cases w with
    | nil => by_cases hr : r = 0 <;> simp [sparseWords, hr]
    | cons b w =>
      cases b <;> by_cases hr : r = 0 <;>
        simp [sparseWords, hr, ih, SparseAllowed, and_assoc]

/-- Number of sparse words with a specified initial automaton state. -/
def sparseCount (K r n : ℕ) : ℕ := (sparseWords K r n).card

/-- `W_K(n)` in the manuscript. -/
def sparseWordCount (K n : ℕ) : ℕ := sparseCount K 0 n

@[simp] theorem sparseCount_zero (K r : ℕ) : sparseCount K r 0 = 1 := by
  simp [sparseCount, sparseWords]

/-- The two choices at a free state give disjoint families. -/
theorem sparseCount_free_succ (K n : ℕ) :
    sparseCount K 0 (n + 1) = sparseCount K 0 n + sparseCount K K n := by
  have hd : Disjoint ((sparseWords K 0 n).image (false :: ·))
      ((sparseWords K K n).image (true :: ·)) := by
    apply Finset.disjoint_left.mpr
    intro w hw0 hw1
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hw0
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hw1
    have hf := hv.trans hu.symm
    cases hf
  simp only [sparseCount, sparseWords, Nat.zero_sub, ite_true, Finset.card_union_of_disjoint hd]
  rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]

/-- Only zero is available while a zero is forced. -/
theorem sparseCount_forced_succ (K r n : ℕ) :
    sparseCount K (r + 1) (n + 1) = sparseCount K r n := by
  simp only [sparseCount, sparseWords, Nat.add_sub_cancel, Nat.add_eq_zero_iff,
    Nat.one_ne_zero, and_false, ite_false, Finset.union_empty]
  exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)

/-- Removing the initially forced zeroes does not change the number of choices. -/
theorem sparseCount_forced_shift (K r n : ℕ) : sparseCount K r (n + r) = sparseWordCount K n := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show n + (r + 1) = (n + r) + 1 by omega, sparseCount_forced_succ, ih]

/-- A history shorter than the forced-zero prefix has one possible filling. -/
theorem sparseCount_forced_short (K r n : ℕ) (hn : n ≤ r) : sparseCount K r n = 1 := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [sparseCount_forced_succ]
    exact ih r (by omega)

/-- The initial values `W_K(n)=n+1` for `n≤K`. -/
theorem sparseWordCount_initial (K n : ℕ) (hn : n ≤ K) : sparseWordCount K n = n + 1 := by
  induction n with
  | zero => simp [sparseWordCount]
  | succ n ih =>
    unfold sparseWordCount
    rw [sparseCount_free_succ, sparseCount_forced_short K K n (by omega)]
    change sparseWordCount K n + 1 = _
    rw [ih (by omega)]

/-- The exact sparse-horizon recurrence printed before `thm:sparse-horizon`. -/
theorem sparseWordCount_recurrence (K n : ℕ) :
    sparseWordCount K (n + K + 1) = sparseWordCount K (n + K) + sparseWordCount K n := by
  unfold sparseWordCount
  rw [sparseCount_free_succ, sparseCount_forced_shift]
  rfl

/-- Exponential comparison with any positive root of the characteristic
polynomial. In particular this proves `W_K(n) ≍ λ_K^n` from the manuscript. -/
theorem sparseWordCount_bounds (K : ℕ) (lam : ℝ) (hlam : 1 ≤ lam)
    (hroot : lam ^ (K + 1) = lam ^ K + 1) (n : ℕ) :
    lam ^ n ≤ (sparseWordCount K n : ℝ) ∧
    (sparseWordCount K n : ℝ) ≤ (K + 1 : ℝ) * lam ^ n := by
  have hlam0 : 0 ≤ lam := le_trans zero_le_one hlam
  have hinit (j : ℕ) (hj : j ≤ K + 1) : lam ^ j ≤ (j : ℝ) + 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hp := pow_le_pow_right₀ hlam (show j ≤ K by omega)
      have hs : lam ^ j * (lam - 1) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hlam)
        rw [pow_succ] at hroot
        nlinarith
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [ih (by omega)]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ K
    · rw [sparseWordCount_initial K n hn]
      push_cast
      refine ⟨hinit n (by omega), ?_⟩
      have hp := one_le_pow₀ hlam (n := n)
      have hK : (n : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      nlinarith
    · let j := n - K - 1
      have hn' : n = j + K + 1 := by dsimp [j]; omega
      have hjn : j < n := by dsimp [j]; omega
      have hkn : j + K < n := by omega
      have hrec := sparseWordCount_recurrence K j
      rw [← hn'] at hrec
      have hpow : lam ^ n = lam ^ (j + K) + lam ^ j := by
        rw [hn', show j + K + 1 = j + (K + 1) by omega, pow_add, hroot, mul_add, mul_one, pow_add]
      rw [hrec, Nat.cast_add, hpow]
      have h1 := ih j hjn
      have h2 := ih (j + K) hkn
      constructor
      · exact add_le_add h2.1 h1.1
      · calc
          _ ≤ _ := add_le_add h2.2 h1.2
          _ = _ := by ring

/-- The manuscript's uniform bound `W_K(n)≤4 λ_K^n` for `K=1,2`. -/
theorem sparseWordCount_le_four (K : ℕ) (hK : K = 1 ∨ K = 2)
    (lam : ℝ) (hlam : 1 ≤ lam) (hroot : lam ^ (K + 1) = lam ^ K + 1) (n : ℕ) :
    (sparseWordCount K n : ℝ) ≤ 4 * lam ^ n := by
  have hb := (sparseWordCount_bounds K lam hlam hroot n).2
  have hK' : (K + 1 : ℝ) ≤ 4 := by rcases hK with rfl | rfl <;> norm_num
  exact hb.trans (mul_le_mul_of_nonneg_right hK' (pow_nonneg (by linarith) n))

/-- Existence and uniqueness of the manuscript's characteristic root
`lambda_K` in `(1,2)` for every `K≥1`. -/
theorem exists_unique_sparse_root (K : ℕ) (hK : 1 ≤ K) :
    ∃! lam : ℝ, 1 < lam ∧ lam < 2 ∧ lam ^ (K + 1) = lam ^ K + 1 := by
  let f : ℝ → ℝ := fun x => x ^ K * (x - 1)
  have hf : ContinuousOn f (Set.Icc 1 2) := by fun_prop
  have hf1 : f 1 = 0 := by simp [f]
  have hf2 : 1 < f 2 := by
    dsimp [f]
    norm_num
    exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : K ≠ 0)
  obtain ⟨lam, hlam, hflam⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf
    (show (1 : ℝ) ∈ Set.Icc (f 1) (f 2) by rw [hf1]; exact ⟨by norm_num, hf2.le⟩)
  have hl1 : 1 < lam := lt_of_le_of_ne hlam.1 (fun he => by rw [← he, hf1] at hflam; norm_num at hflam)
  have hl2 : lam < 2 := lt_of_le_of_ne hlam.2 (fun he => by rw [← he, hflam] at hf2; norm_num at hf2)
  have hroot : lam ^ (K + 1) = lam ^ K + 1 := by
    rw [pow_succ]
    dsimp [f] at hflam
    nlinarith
  have hmono : StrictMonoOn f (Set.Ici 1) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hp := pow_le_pow_left₀ hx0.le hxy.le K
    calc
      f x < x ^ K * (y - 1) := mul_lt_mul_of_pos_left (by linarith) (pow_pos hx0 K)
      _ ≤ f y := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hy)
  refine ⟨lam, ⟨hl1, hl2, hroot⟩, ?_⟩
  rintro y ⟨hy1, _, hyroot⟩
  apply hmono.injOn hy1.le hl1.le
  dsimp [f]
  rw [pow_succ] at hyroot hroot
  nlinarith

end DleenMath.IntervalEndpoints
