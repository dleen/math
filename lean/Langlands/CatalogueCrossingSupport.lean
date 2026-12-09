import Langlands.CataloguePrimeCutoff
import Langlands.CrossingThreeReceivers
import Langlands.CFEscape
import Mathlib.Data.Nat.Squarefree

/-! # Physical supports for the finite-prime catalogue cutoff

For a genuine first exit at odd time `k+3`, the four states at times
`k`, `k+1`, `k+3`, `k+4` are respectively the two denominator and two
numerator states of the crossing ratio.  We retain the full valuation vector
outside 2 and 3, modulo one *global* sign.  A finite set of represented cuts
is supplied explicitly; no finiteness or escape assertion is hidden here.
-/

noncomputable section

namespace Langlands.CatalogueCrossingSupport

open Langlands.Collision Langlands.CrossingThreeReceivers
open Langlands.CataloguePrimeCutoff

/-- The positive four-state product, including the second successor. -/
def ownerProduct (n k : ℕ) : ℕ :=
  oddState n k * oddState n (k + 1) * oddState n (k + 3) * oddState n (k + 4)

/-- The actual valuation of an integer, reduced mod 3. -/
def valuation (x : ℕ) : ℕ →₀ ZMod 3 :=
  Finsupp.mapRange (fun a : ℕ => (a : ZMod 3)) (by simp) x.factorization

/-- The unreduced oriented crossing label, with 2 and 3 removed. -/
def raw (n k : ℕ) : ℕ →₀ ZMod 3 :=
  (valuation (oddState n (k + 3)) + valuation (oddState n (k + 4)) -
    valuation (oddState n k) - valuation (oddState n (k + 1))).filter (fun q => 3 < q)

@[simp] theorem raw_apply_of_tame (n k q : ℕ) (hq : 3 < q) :
    raw n k q = ((oddState n (k + 3)).factorization q : ZMod 3) +
      ((oddState n (k + 4)).factorization q : ZMod 3) -
      ((oddState n k).factorization q : ZMod 3) -
      ((oddState n (k + 1)).factorization q : ZMod 3) := by
  simp only [raw, Finsupp.filter_apply, Finsupp.sub_apply, Finsupp.add_apply,
    valuation, Finsupp.mapRange_apply, if_pos hq]

/-- A full label is identified only with its global negative. -/
def signSetoid : Setoid (ℕ →₀ ZMod 3) where
  r x y := x = y ∨ x = -y
  iseqv := ⟨fun _ => Or.inl rfl, by
    intro x y h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg]), by
    intro x y z hxy hyz
    rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr (hxy.trans hyz)
    · exact Or.inr (by rw [hxy, hyz])
    · exact Or.inl (by rw [hxy, hyz, neg_neg])⟩

abbrev Label := Quotient signSetoid

def label (n k : ℕ) : Label := Quotient.mk signSetoid (raw n k)

theorem label_eq_iff (n k m l : ℕ) :
    label n k = label m l ↔ raw n k = raw m l ∨ raw n k = -raw m l := by
  exact Quotient.eq

/-- The actual support is well defined under global negation. -/
def support : Label → Finset ℕ :=
  Quotient.lift (fun x : ℕ →₀ ZMod 3 => x.support) (by
    intro x y h
    rcases h with h | h
    · rw [h]
    · rw [h, Finsupp.support_neg])

@[simp] theorem support_label (n k : ℕ) : support (label n k) = (raw n k).support := rfl

/-- At a tame prime, support means exactly that the literal valuation
difference of the four states is nonzero modulo three. -/
theorem mem_support_label_iff (n k q : ℕ) (hp : q.Prime) (hq : 3 < q) :
    q ∈ support (label n k) ↔
      ((padicValNat q (oddState n (k + 3)) : ZMod 3) +
        (padicValNat q (oddState n (k + 4)) : ZMod 3) -
        (padicValNat q (oddState n k) : ZMod 3) -
        (padicValNat q (oddState n (k + 1)) : ZMod 3)) ≠ 0 := by
  rw [support_label, Finsupp.mem_support_iff, raw_apply_of_tame n k q hq]
  simp only [Nat.factorization_def _ hp, Nat.padicValNat_def]

theorem ownerProduct_pos {n : ℕ} (hn : Odd n) (k : ℕ) : 0 < ownerProduct n k := by
  unfold ownerProduct
  exact mul_pos (mul_pos (mul_pos (oddState_pos hn _) (oddState_pos hn _))
    (oddState_pos hn _)) (oddState_pos hn _)

/-- Every active coordinate is an actual prime divisor of the four states. -/
theorem support_subset_ownerFactors {n : ℕ} (hn : Odd n) (k : ℕ) :
    support (label n k) ⊆ (ownerProduct n k).primeFactors := by
  intro q hq
  have htame : 3 < q := by
    rw [support_label, raw, Finsupp.support_filter] at hq
    exact (Finset.mem_filter.mp hq).2
  rw [support_label, Finsupp.mem_support_iff] at hq
  rw [raw_apply_of_tame n k q htame] at hq
  have hp : q.Prime := by
    by_contra hp
    simp only [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.cast_zero,
      add_zero, sub_zero, ne_eq, not_true_eq_false] at hq
  have hd : q ∣ ownerProduct n k := by
    by_contra hd
    have h₀ : ¬ q ∣ oddState n k := by
      intro h
      apply hd
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
    have h₁ : ¬ q ∣ oddState n (k + 1) := by
      intro h
      apply hd
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _
    have h₃ : ¬ q ∣ oddState n (k + 3) := by
      intro h
      apply hd
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    have h₄ : ¬ q ∣ oddState n (k + 4) := by
      intro h
      apply hd
      exact dvd_mul_of_dvd_right h _
    rw [Nat.factorization_eq_zero_of_not_dvd h₀,
      Nat.factorization_eq_zero_of_not_dvd h₁,
      Nat.factorization_eq_zero_of_not_dvd h₃,
      Nat.factorization_eq_zero_of_not_dvd h₄] at hq
    exact hq (by norm_num)
  exact Nat.mem_primeFactors.mpr ⟨hp, hd, (ownerProduct_pos hn k).ne'⟩

theorem support_prime {n : ℕ} (hn : Odd n) (k q : ℕ) (hq : q ∈ support (label n k)) :
    q.Prime := Nat.prime_of_mem_primeFactors (support_subset_ownerFactors hn k hq)

theorem support_tame (n k q : ℕ) (hq : q ∈ support (label n k)) : 3 < q := by
  rw [support_label, raw, Finsupp.support_filter] at hq
  exact (Finset.mem_filter.mp hq).2

/-- The squarefree support product divides the literal four-state product. -/
theorem radical_dvd_ownerProduct {n : ℕ} (hn : Odd n) (k : ℕ) :
    radical (support (label n k)) ∣ ownerProduct n k := by
  unfold radical
  exact dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (support_subset_ownerFactors hn k))
    (Nat.prod_primeFactors_dvd _)

/-- At an exit, even the second successor stays within four times the level. -/
theorem ownerProduct_le_exit {n k : ℕ} {Y : ℝ} (hn : Odd n) (hY : 0 < Y)
    (he : FirstExit n Y (k + 3)) :
    (ownerProduct n k : ℝ) ≤ 8 * Y ^ 4 := by
  have h₀ := he.2 k (by omega)
  have h₁ := he.2 (k + 1) (by omega)
  have h₂ := he.2 (k + 2) (by omega)
  have h₃ : (oddState n (k + 3) : ℝ) ≤ 2 * Y := by
    have hs : (oddState n (k + 3) : ℝ) ≤ 2 * oddState n (k + 2) := by
      exact_mod_cast (by simpa [Nat.add_assoc] using oddState_succ_le_two_mul hn (k + 2))
    linarith
  have h₄ : (oddState n (k + 4) : ℝ) ≤ 4 * Y := by
    have hs : (oddState n (k + 4) : ℝ) ≤ 2 * oddState n (k + 3) := by
      exact_mod_cast (by simpa [Nat.add_assoc] using oddState_succ_le_two_mul hn (k + 3))
    linarith
  have hp : (ownerProduct n k : ℝ) ≤ Y * Y * (2 * Y) * (4 * Y) := by
    unfold ownerProduct
    push_cast
    gcongr
  nlinarith

/-- The actual squarefree radical has a uniform explicit logarithmic budget. -/
theorem log_radical_firstExit {n k j : ℕ} (hn : Odd n)
    (he : FirstExit n ((2 : ℝ) ^ j) (k + 3)) :
    Real.log (radical (support (label n k)) : ℝ) ≤ 4 * (1 + (j : ℝ)) := by
  have hrpos : 0 < radical (support (label n k)) := by
    unfold radical
    exact Finset.prod_pos (fun q hq => (support_prime hn k q hq).pos)
  have hrle : (radical (support (label n k) : Finset ℕ) : ℝ) ≤ ownerProduct n k := by
    exact_mod_cast Nat.le_of_dvd (ownerProduct_pos hn k) (radical_dvd_ownerProduct hn k)
  have hp := ownerProduct_le_exit hn (show (0 : ℝ) < 2 ^ j by positivity) he
  have hb : (radical (support (label n k)) : ℝ) ≤ (2 : ℝ) ^ (4 * j + 3) := by
    have hpow : 8 * ((2 : ℝ) ^ j) ^ 4 = (2 : ℝ) ^ (4 * j + 3) := by
      rw [← pow_mul, Nat.mul_comm j 4, pow_add]
      norm_num
      ring
    rw [← hpow]
    exact hrle.trans hp
  have hl := Real.log_le_log (by exact_mod_cast hrpos) hb
  rw [Real.log_pow] at hl
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  push_cast at hl
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 4 * j + 3 by positivity) (sub_nonneg.mpr hlog)]

/-- Distinct full labels of a supplied finite set of represented cuts `(k,j)`. -/
noncomputable def labels (n : ℕ) (cuts : Finset (ℕ × ℕ)) : Finset Label :=
  by
    classical
    exact cuts.image (fun t => label n t.1)

/-- The finite-prime cutoff applied to genuine represented exits, uniformly
in the supplied finite collection. No estimate on the truncated price follows. -/
theorem represented_totalPrice_le_cutoff {n J : ℕ} (hn : Odd n)
    (cuts : Finset (ℕ × ℕ)) {A : ℝ} (hA : 1 ≤ A)
    (he : ∀ t ∈ cuts, FirstExit n ((2 : ℝ) ^ t.2) (t.1 + 3) ∧ t.2 ≤ J) :
    totalPrice (labels n cuts) support ≤
      4 * truncatedPrice (labels n cuts) support
        (cutoff A (1 + J) (labels n cuts).card) +
        (8 * 4 * (4 * 4 + 1)) * (1 + J) / A := by
  classical
  apply totalPrice_le_truncatedPrice_add_tail _ _ (C := 4) (by norm_num) hA (by positivity)
  · intro a ha q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    exact support_prime hn t.1 q hq
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    have h := log_radical_firstExit hn (he t ht).1
    have hJ : (t.2 : ℝ) ≤ J := by exact_mod_cast (he t ht).2
    linarith

end Langlands.CatalogueCrossingSupport
