import DleenMath.LatticeSkewness.PolynomialFilter

/-!
# Passing the weighted root from signs to bits
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

def fourClassBit {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) (s : ℕ) (j : ZMod (4 * m)) : ℤ :=
  (fourClassReference hsq hodd s j + 1) / 2

theorem fourClassBit_binary {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) (s : ℕ)
    (j : ZMod (4 * m)) : fourClassBit hsq hodd s j = 0 ∨ fourClassBit hsq hodd s j = 1 := by
  rcases fourClassReference_sign hsq hodd s j with h | h <;> simp [fourClassBit, h]

theorem fourClassBit_two {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) (s : ℕ)
    (j : ZMod (4 * m)) : 2 * fourClassBit hsq hodd s j = fourClassReference hsq hodd s j + 1 := by
  rcases fourClassReference_sign hsq hodd s j with h | h <;> simp [fourClassBit, h]

theorem fourClassReference_natCast {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) (s j : ℕ) :
    fourClassReference hsq hodd s (j : ZMod (4 * m)) =
      fourClassSigns hsq s ((ZMod.finEquiv 4).symm (j : ZMod 4)) (j : ZMod m) := by
  unfold fourClassReference
  rw [map_natCast]
  rfl

theorem fourClassBit_zero {m : ℕ} (hm : 1 < m) (hsq : Squarefree m) (hodd : Odd m) (s : ℕ) :
    fourClassBit hsq hodd s 0 = 1 := by
  obtain ⟨hχ, hz⟩ := factor_zero_values hm hsq
  norm_num [fourClassBit, fourClassReference, fourClassSigns, hχ, hz]

theorem geometricSum_eq_zero_of_unit_sub_one {n : ℕ} {S : Type*} [CommRing S]
    (ρ : S) (hp : ρ ^ n = 1) (hu : IsUnit (ρ - 1)) : geometricSum n ρ = 0 := by
  have h : geometricSum n ρ * (ρ - 1) = 0 := by rw [geometricSum, geom_sum_mul, hp, sub_self]
  apply hu.mul_left_inj.mp
  simpa only [zero_mul] using h

/-- The weighted root annihilates the bit sequence as well as the sign sequence. -/
theorem exists_fourClass_bit_weighted_root {m : ℕ} [NeZero m]
    (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m) :
    ∃ ρ : ZMod (cyclotomicModulus m), ρ ^ (4 * m) = 1 ∧ IsUnit (ρ - 1) ∧
      ∀ u : ZMod (4 * m), ∑ i : ZMod (4 * m), ρ ^ i.val *
        (fourClassBit hsq hodd ((m + 1) / 2) (u + i) : ZMod (cyclotomicModulus m)) = 0 := by
  let S := ZMod (cyclotomicModulus m)
  obtain ⟨ρ, hp, hu, hw⟩ := exists_fourClass_weighted_root hm hodd hsq
  have hgeom := geometricSum_eq_zero_of_unit_sub_one ρ hp hu
  have htwo : IsUnit (2 : S) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (cyclotomicModulus_odd hm hodd).coprime_two_left
  have hbits : ∑ i : ZMod (4 * m), ρ ^ i.val *
      (fourClassBit hsq hodd ((m + 1) / 2) i : S) = 0 := by
    have hid : (2 : S) * (∑ i : ZMod (4 * m), ρ ^ i.val *
        (fourClassBit hsq hodd ((m + 1) / 2) i : S)) =
        (∑ i : ZMod (4 * m), ρ ^ i.val *
          (fourClassReference hsq hodd ((m + 1) / 2) i : S)) + geometricSum (4 * m) ρ := by
      rw [← zmod_geometric_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have h := congrArg (fun z : ℤ => (z : S)) (fourClassBit_two hsq hodd ((m + 1) / 2) i)
      have hc : (2 : S) * (fourClassBit hsq hodd ((m + 1) / 2) i : S) =
          (fourClassReference hsq hodd ((m + 1) / 2) i : S) + 1 := by
        simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one] using h
      linear_combination ρ ^ i.val * hc
    rw [hw, hgeom, add_zero] at hid
    apply htwo.mul_right_inj.mp
    simpa only [mul_zero] using hid
  refine ⟨ρ, hp, hu, fun u => ?_⟩
  exact cyclic_weighted_sum_shift (AddChar.zmodChar (4 * m) hp)
    (fun i => (fourClassBit hsq hodd ((m + 1) / 2) i : S)) hbits u

end

end DleenMath.LatticeSkewness
