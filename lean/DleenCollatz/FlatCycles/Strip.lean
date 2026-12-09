import Mathlib

/-!
# Paper 20, Section 2: the exact finite strip language

A word is represented by its integer partialSum sums, including the initial zero.
The pairwise discrepancy condition is exactly the condition on all contiguous
blocks. `positive_increments` proves that the reconstructed word has positive
integer letters even at the endpoint `B = a`.
-/

namespace Collatz.FlatCycles.Strip

open scoped BigOperators

noncomputable section

/-- The partial-sum representation of the strip language `Z_m(a,B)`. -/
def Word (a B : ℝ) (m : ℕ) :=
  {S : Fin (m + 1) → ℤ // S 0 = 0 ∧
    ∀ i j : Fin (m + 1), |((j : ℕ) : ℝ) * a - S j - (((i : ℕ) : ℝ) * a - S i)| < B}

/-- Discrepancy of the partialSum sum in column `j`. -/
def discrepancy {a B : ℝ} {m : ℕ} (S : Word a B m) (j : Fin (m + 1)) : ℝ :=
  (j : ℕ) * a - S.1 j

/-- Every pair of increasing columns has a strictly increasing integer sum. -/
theorem positive_increments {a B : ℝ} {m : ℕ} (hBa : B ≤ a)
    (S : Word a B m) {i j : Fin (m + 1)} (hij : i < j) : S.1 i < S.1 j := by
  have h := (abs_lt.mp (S.2.2 i j)).2
  have hd : (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) := by
    have ht : i.val + 1 ≤ j.val := by omega
    have htR : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast ht
    linarith
  have ha : 0 < a := by
    have := S.2.2 i i
    simp only [sub_self, abs_zero] at this
    linarith
  have hp := mul_le_mul_of_nonneg_right hd ha.le
  exact_mod_cast (show (S.1 i : ℝ) < S.1 j by nlinarith)

/-- The fractional phase of column `j` relative to an anchor `i`. -/
def phase {m : ℕ} (a : ℝ) (i j : Fin (m + 1)) : ℝ :=
  Int.fract ((((j : ℕ) : ℝ) - (i : ℕ)) * a)

theorem phase_pos {a : ℝ} (ha : Irrational a) {m : ℕ}
    {i j : Fin (m + 1)} (hji : j ≠ i) : 0 < phase a i j := by
  have hn : (j.val : ℤ) - i.val ≠ 0 := by
    intro h
    apply hji
    apply Fin.ext
    omega
  have hirr := ha.intCast_mul hn
  have he : (((j.val : ℤ) - i.val : ℤ) : ℝ) * a =
      (((j : ℕ) : ℝ) - (i : ℕ)) * a := by push_cast; rfl
  rw [he] at hirr
  have hne : phase a i j ≠ 0 := by
    intro h
    apply hirr.ne_int ⌊(((j : ℕ) : ℝ) - (i : ℕ)) * a⌋
    simp only [phase, Int.fract] at h
    linarith
  exact lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hne)

/-- Columns admitting a second lift; the anchor is excluded. -/
def eligible {m : ℕ} (a B : ℝ) (i : Fin (m + 1)) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun j => j ≠ i ∧ phase a i j < B - 1

/-- The unique minimum column together with the independent choices of lifts. -/
def Code (a B : ℝ) (m : ℕ) :=
  (i : Fin (m + 1)) × {s : Finset (Fin (m + 1)) // s ⊆ eligible a B i}

private def bit {m : ℕ} (s : Finset (Fin (m + 1))) (j : Fin (m + 1)) : ℤ :=
  if j ∈ s then 1 else 0

private def liftValue {m : ℕ} (a : ℝ) (i : Fin (m + 1))
    (s : Finset (Fin (m + 1))) (j : Fin (m + 1)) : ℝ :=
  phase a i j + bit s j

private def partialSum {m : ℕ} (a : ℝ) (i : Fin (m + 1))
    (s : Finset (Fin (m + 1))) (j : Fin (m + 1)) : ℤ :=
  ⌊(((j : ℕ) : ℝ) - (i : ℕ)) * a⌋ - ⌊(0 - (i : ℕ) : ℝ) * a⌋ + bit s 0 - bit s j

private theorem partial_cast {m : ℕ} (a : ℝ) (i : Fin (m + 1))
    (s : Finset (Fin (m + 1))) (j : Fin (m + 1)) :
    (partialSum a i s j : ℝ) = (j : ℕ) * a + liftValue a i s 0 - liftValue a i s j := by
  simp only [partialSum, liftValue, phase, Int.fract, Int.cast_add, Int.cast_sub,
    Fin.val_zero, Nat.cast_zero]
  ring

private theorem lift_bounds {a B : ℝ} {m : ℕ} (hB : 1 ≤ B)
    (c : Code a B m) (j : Fin (m + 1)) :
    0 ≤ liftValue a c.1 c.2.1 j ∧ liftValue a c.1 c.2.1 j < B := by
  have h0 := Int.fract_nonneg ((((j : ℕ) : ℝ) - (c.1 : ℕ)) * a)
  have h1 := Int.fract_lt_one ((((j : ℕ) : ℝ) - (c.1 : ℕ)) * a)
  by_cases h : j ∈ c.2.1
  · have he := (Finset.mem_filter.mp (c.2.2 h)).2.2
    simp only [liftValue, bit, ite_eq_left h, Int.cast_one]
    exact ⟨by dsimp [phase]; linarith, by linarith⟩
  · simp only [liftValue, bit, ite_eq_right h, Int.cast_zero, add_zero]
    exact ⟨h0, h1.trans_le hB⟩

private theorem lift_anchor {a B : ℝ} {m : ℕ} (c : Code a B m) :
    liftValue a c.1 c.2.1 c.1 = 0 := by
  have hn : c.1 ∉ c.2.1 := by
    intro h
    exact (Finset.mem_filter.mp (c.2.2 h)).2.1 rfl
  simp [liftValue, phase, bit, hn]

private theorem lift_strict {a B : ℝ} {m : ℕ} (ha : Irrational a)
    (c : Code a B m) {j : Fin (m + 1)} (hj : j ≠ c.1) :
    0 < liftValue a c.1 c.2.1 j := by
  have hp := phase_pos ha hj
  have hb : (0 : ℝ) ≤ bit c.2.1 j := by unfold bit; split_ifs <;> norm_num
  dsimp [liftValue]
  linarith

/-- Reconstruction of the partialSum sums from a minimizing column and lift bits. -/
def decode {a B : ℝ} {m : ℕ} (hB : 1 ≤ B) (c : Code a B m) : Word a B m := by
  refine ⟨partialSum a c.1 c.2.1, ?_, ?_⟩
  · simp [partialSum]
  · intro i j
    rw [partial_cast, partial_cast]
    have hi := lift_bounds hB c i
    have hj := lift_bounds hB c j
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem decode_discrepancy {a B : ℝ} {m : ℕ} (hB : 1 ≤ B)
    (c : Code a B m) (j : Fin (m + 1)) :
    discrepancy (decode hB c) j = liftValue a c.1 c.2.1 j - liftValue a c.1 c.2.1 0 := by
  dsimp [discrepancy, decode]
  rw [partial_cast]
  ring

/-- Irrationality makes the minimizing column unique. -/
theorem discrepancy_injective {a B : ℝ} {m : ℕ} (ha : Irrational a)
    (S : Word a B m) : Function.Injective (discrepancy S) := by
  intro i j h
  by_contra hij
  have hn : (i.val : ℤ) - j.val ≠ 0 := by
    intro hn
    apply hij
    apply Fin.ext
    omega
  have hirr := ha.intCast_mul hn
  apply hirr.ne_int (S.1 i - S.1 j)
  dsimp [discrepancy] at h
  push_cast
  nlinarith

/-- Reconstruction is injective, including at coincident strip boundaries. -/
theorem decode_injective {a B : ℝ} {m : ℕ} (ha : Irrational a) (hB : 1 ≤ B) :
    Function.Injective (@decode a B m hB) := by
  intro c d h
  have hmin (c : Code a B m) (j : Fin (m + 1)) :
      discrepancy (decode hB c) c.1 ≤ discrepancy (decode hB c) j := by
    rw [decode_discrepancy, decode_discrepancy, lift_anchor]
    linarith [(lift_bounds hB c j).1]
  have hanchor : c.1 = d.1 := by
    apply discrepancy_injective ha (decode hB c)
    apply le_antisymm
    · exact hmin c d.1
    · rw [h]
      exact hmin d c.1
  rcases c with ⟨i, s, hs⟩
  rcases d with ⟨j, t, ht⟩
  dsimp at hanchor
  subst j
  have hl (j : Fin (m + 1)) : liftValue a i s j = liftValue a i t j := by
    have h1 : (partialSum a i s j : ℝ) = partialSum a i t j :=
      congrArg (fun w : Word a B m => (w.1 j : ℝ)) h
    have h2 : (partialSum a i s i : ℝ) = partialSum a i t i :=
      congrArg (fun w : Word a B m => (w.1 i : ℝ)) h
    rw [partial_cast, partial_cast] at h1 h2
    have hi1 := lift_anchor (⟨i, ⟨s, hs⟩⟩ : Code a B m)
    have hi2 := lift_anchor (⟨i, ⟨t, ht⟩⟩ : Code a B m)
    dsimp at hi1 hi2
    linarith
  have hst : s = t := by
    ext j
    have he := hl j
    dsimp [liftValue, bit] at he
    by_cases hjs : j ∈ s <;> by_cases hjt : j ∈ t <;> simp_all
  subst t
  rfl

/-- Every genuine strip word recovers an anchor and all its lift bits. -/
theorem decode_surjective {a B : ℝ} {m : ℕ} (hB : 1 ≤ B) (hB2 : B ≤ 2) :
    Function.Surjective (@decode a B m hB) := by
  intro S
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (discrepancy S) (by simp)
  have hmin (j) : discrepancy S i ≤ discrepancy S j := hi j (by simp)
  let d : Fin (m + 1) → ℤ := fun j =>
    ⌊(((j : ℕ) : ℝ) - (i : ℕ)) * a⌋ - (S.1 j - S.1 i)
  have hd (j) : discrepancy S j - discrepancy S i = phase a i j + d j := by
    simp only [discrepancy, phase, d, Int.fract]
    push_cast
    ring
  have hd0 (j) : 0 ≤ d j := by
    have hp := Int.fract_lt_one ((((j : ℕ) : ℝ) - (i : ℕ)) * a)
    have hm := hmin j
    rw [show discrepancy S j = discrepancy S i + (phase a i j + d j) by linarith [hd j]] at hm
    have : (-1 : ℝ) < d j := by simp only [phase] at *; linarith
    have ht : (-1 : ℤ) < d j := by exact_mod_cast this
    omega
  have hd1 (j) : d j ≤ 1 := by
    have hp := Int.fract_nonneg ((((j : ℕ) : ℝ) - (i : ℕ)) * a)
    have hb := (abs_lt.mp (S.2.2 i j)).2
    change discrepancy S j - discrepancy S i < B at hb
    have : (d j : ℝ) < 2 := by simp only [phase] at *; linarith [hd j]
    have : d j < 2 := by exact_mod_cast this
    omega
  let s := Finset.univ.filter fun j => d j = 1
  have hs : s ⊆ eligible a B i := by
    intro j hj
    have hjd : d j = 1 := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro hji
      subst j
      simp [d] at hjd
    · have hb := (abs_lt.mp (S.2.2 i j)).2
      change discrepancy S j - discrepancy S i < B at hb
      rw [hd, hjd, Int.cast_one] at hb
      linarith
  refine ⟨⟨i, ⟨s, hs⟩⟩, ?_⟩
  apply Subtype.ext
  funext j
  change partialSum a i s j = S.1 j
  have hbit (k) : bit s k = d k := by
    by_cases hk : d k = 1
    · simp [bit, s, hk]
    · have hz : d k = 0 := by have := hd0 k; have := hd1 k; omega
      simp [bit, s, hz]
  simp only [partialSum, hbit, d]
  have hz := S.2.1
  simp only [Fin.val_zero, Nat.cast_zero] at *
  omega

/-- The finite bijection underlying equation (2.1) / `eq:exact`. -/
def wordEquivCode {a B : ℝ} {m : ℕ} (ha : Irrational a) (hB : 1 ≤ B) (hB2 : B ≤ 2) :
    Word a B m ≃ Code a B m :=
  (Equiv.ofBijective (decode hB) ⟨decode_injective ha hB, decode_surjective hB hB2⟩).symm

private def subsetsEquiv {α : Type*} [DecidableEq α] (s : Finset α) :
    {t : Finset α // t ⊆ s} ≃ ↥s.powerset where
  toFun t := ⟨t.1, Finset.mem_powerset.mpr t.2⟩
  invFun t := ⟨t.1, Finset.mem_powerset.mp t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance codeFinite (a B : ℝ) (m : ℕ) : Finite (Code a B m) := by
  unfold Code
  have (i : Fin (m + 1)) : Finite {s // s ⊆ eligible a B i} :=
    Finite.of_equiv _ (subsetsEquiv (eligible a B i)).symm
  infer_instance

/-- Paper 20 `eq:exact`: the exact count, with no asymptotic hypothesis. -/
theorem exact_count {a B : ℝ} {m : ℕ} (ha : Irrational a) (hB : 1 ≤ B) (hB2 : B ≤ 2) :
    Nat.card (Word a B m) = ∑ i : Fin (m + 1), 2 ^ (eligible a B i).card := by
  rw [Nat.card_congr (wordEquivCode ha hB hB2)]
  unfold Code
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.card_congr (subsetsEquiv (eligible a B i))]
  exact (Nat.card_eq_fintype_card).trans (by rw [Fintype.card_coe, Finset.card_powerset])

/-- The width-one endpoint has exactly `m+1` words. -/
theorem width_one_count {a : ℝ} (ha : Irrational a) (m : ℕ) :
    Nat.card (Word a 1 m) = m + 1 := by
  rw [exact_count ha le_rfl (by norm_num)]
  have he (i : Fin (m + 1)) : eligible a 1 i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hp := (Finset.mem_filter.mp hj).2.2
    have hn := Int.fract_nonneg ((((j : ℕ) : ℝ) - (i : ℕ)) * a)
    dsimp [phase] at hp
    linarith
  simp [he]

end
end Collatz.FlatCycles.Strip
