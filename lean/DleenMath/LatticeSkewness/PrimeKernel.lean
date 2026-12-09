import DleenMath.LatticeSkewness.PrimeRectangular

/-!
# The modular syndrome and large integer kernel of the prime Hankel block
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

theorem primeCyclicBit_eq_fourClassBit (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (j : ℕ) :
    primeCyclicBit p j = fourClassBit (Fact.out : p.Prime).squarefree
      ((Fact.out : p.Prime).odd_of_ne_two hp) ((p + 1) / 2) (j : ZMod (4 * p)) := by
  rw [fourClassBit, fourClassReference_natCast]
  rfl

theorem primeFlippedBit_eq (p : ℕ) [Fact p.Prime] (j : ℕ) :
    primeFlippedBit p j = primeCyclicBit p j - if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst j
    change 0 = primeCyclicBit p 0 - 1
    have hzero : primeCyclicBit p 0 = 1 := by
      have hz := primePairBit_zero p
      change primePairBit p ((0 : ZMod 4), (0 : ZMod p)) = 1 at hz
      simpa only [primeCyclicBit, Nat.cast_zero] using hz
    rw [hzero]
    ring
  · simp [primeFlippedBit, hj]

/-- The prime reference weighted sums vanish over every full clean period. -/
theorem exists_prime_bit_weight (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ ρ : ZMod (cyclotomicModulus p), ρ ^ (4 * p) = 1 ∧ IsUnit (ρ - 1) ∧
      ∀ u : ℕ, ∑ i : Fin (4 * p), ρ ^ i.val *
        (primeCyclicBit p (u + i.val) : ZMod (cyclotomicModulus p)) = 0 := by
  have hp' : p.Prime := Fact.out
  let s := (p + 1) / 2
  let hodd := hp'.odd_of_ne_two hp
  obtain ⟨ρ, hperiod, hunit, hsum⟩ := exists_fourClass_bit_weighted_root hp'.one_lt hodd hp'.squarefree
  refine ⟨ρ, hperiod, hunit, fun u => ?_⟩
  have heq :
      (∑ i : Fin (4 * p), ρ ^ i.val * (primeCyclicBit p (u + i.val) : ZMod (cyclotomicModulus p))) =
      ∑ j : ZMod (4 * p), ρ ^ j.val *
        (fourClassBit hp'.squarefree hodd s ((u : ZMod (4 * p)) + j) : ZMod (cyclotomicModulus p)) := by
    apply Fintype.sum_equiv (ZMod.finEquiv (4 * p)).toEquiv
    intro i
    simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
    rw [finEquiv_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt,
      primeCyclicBit_eq_fourClassBit p hp]
    simp only [Nat.cast_add, s]
  exact heq.trans (hsum u)

/-- The single flipped entry gives the syndrome `-(1,0,...,0)` modulo the
full cyclotomic modulus, without assuming a modular witness. -/
theorem exists_primeRectangular_syndrome (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ g : Fin (4 * p) → ℤ, g 0 = 1 ∧
      ∀ j : Fin (4 * p + 1), ∑ i : Fin (4 * p),
        (g i : ZMod (cyclotomicModulus p)) * (primeRectangularBlock p i j : ZMod (cyclotomicModulus p)) =
          if j = 0 then -1 else 0 := by
  have hp' : p.Prime := Fact.out
  let S := ZMod (cyclotomicModulus p)
  let : NeZero (cyclotomicModulus p) := ⟨(cyclotomicModulus_pos hp'.one_lt (hp'.odd_of_ne_two hp)).ne'⟩
  obtain ⟨ρ, _, _, hsum⟩ := exists_prime_bit_weight p hp
  let g : Fin (4 * p) → ℤ := fun i => if i.val = 0 then 1 else (ρ ^ i.val).val
  have hg (i : Fin (4 * p)) : (g i : S) = ρ ^ i.val := by
    by_cases hi : i.val = 0
    · simp [g, hi]
    · simp only [g, ite_eq_right hi, Int.cast_natCast]
      exact ZMod.natCast_zmod_val _
  have hA (i : Fin (4 * p)) (j : Fin (4 * p + 1)) :
      primeRectangularBlock p i j = primeCyclicBit p (j.val + i.val) -
        if j.val + i.val = 0 then 1 else 0 := by
    simpa only [primeRectangularBlock, Nat.add_comm] using primeFlippedBit_eq p (i.val + j.val)
  refine ⟨g, by simp [g], fun j => ?_⟩
  simp_rw [hg, hA, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
  rw [Finset.sum_sub_distrib, hsum j.val, zero_sub]
  by_cases hj : j = 0
  · subst j
    simp [mul_ite]
  · have hjval : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hnot (i : Fin (4 * p)) : j.val + i.val ≠ 0 := by omega
    simp only [hnot, ite_false, mul_zero, Finset.sum_const_zero, neg_zero, ite_eq_right hj]

/-- The integral norm assertion for the rectangular Hankel block in the
first paragraph of the proof of Corollary 5.1. -/
theorem primeRectangular_kernel_l1_lower (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (v : Fin (4 * p + 1) → ℤ)
    (hv : ∀ i, ∑ j, primeRectangularBlock p i j * v j = 0) (hv₀ : v ≠ 0) :
    (cyclotomicModulus p : ℤ) ≤ integerL1 v := by
  obtain ⟨g, _, hg⟩ := exists_primeRectangular_syndrome p hp
  exact integer_kernel_l1_lower (primeRectangularBlock p) 0 (cyclotomicModulus p) g hg
    (primeRectangularBlock_first_coordinate_injective p hp) v hv hv₀

end

end DleenMath.LatticeSkewness
