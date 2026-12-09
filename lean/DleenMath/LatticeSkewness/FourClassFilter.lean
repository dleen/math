import DleenMath.LatticeSkewness.FourClassFourier
import DleenMath.LatticeSkewness.CRTFilter

/-!
# The four-class reference and its unconditional CRT filter
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

private theorem four_coprime_of_odd {m : ℕ} (hm : Odd m) : Nat.Coprime 4 m := by
  simpa using Nat.Coprime.pow_left 2 hm.coprime_two_left

def fourClassCRT {m : ℕ} (hodd : Odd m) : ZMod (4 * m) ≃+* ZMod 4 × ZMod m :=
  ZMod.chineseRemainder (four_coprime_of_odd hodd)

def fourClassReference {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) (s : ℕ)
    (j : ZMod (4 * m)) : ℤ :=
  fourClassSigns hsq s ((ZMod.finEquiv 4).symm ((fourClassCRT hodd) j).1)
    ((fourClassCRT hodd) j).2

theorem fourClassReference_sign {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) (s : ℕ)
    (j : ZMod (4 * m)) : fourClassReference hsq hodd s j = 1 ∨
      fourClassReference hsq hodd s j = -1 :=
  fourClassSigns_sign hsq s _ _

private theorem fourClassCRT_weight {m : ℕ} [NeZero m] (hodd : Odd m)
    {S : Type*} [CommRing S] (U V : S) (hU : U ^ m = 1) (hV : V ^ 4 = 1)
    (j : ZMod (4 * m)) :
    (U * V) ^ j.val = U ^ ((fourClassCRT hodd j).2).val *
      V ^ (((ZMod.finEquiv 4).symm ((fourClassCRT hodd j).1)).val) := by
  have hzero : (fourClassCRT hodd j).1 = (j.val : ZMod 4) := by
    have h := congrArg Prod.fst (map_natCast (fourClassCRT hodd) j.val)
    rw [ZMod.natCast_zmod_val] at h
    exact h
  have hone : (fourClassCRT hodd j).2 = (j.val : ZMod m) := by
    have h := congrArg Prod.snd (map_natCast (fourClassCRT hodd) j.val)
    rw [ZMod.natCast_zmod_val] at h
    exact h
  rw [hzero, hone]
  change (U * V) ^ j.val = U ^ (j.val : ZMod m).val * V ^ (j.val : ZMod 4).val
  rw [ZMod.val_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ hU, ← pow_eq_pow_mod _ hV]
  exact mul_pow _ _ _

/-- The root polynomial and the actual cyclic sign sequence have the same
four-class transform in every commutative ring. -/
theorem fourClassReference_fourier {m : ℕ} [NeZero m] (hsq : Squarefree m)
    (hodd : Odd m) (s : ℕ) {S : Type*} [CommRing S]
    (U V : S) (hU : U ^ m = 1) (hV : V ^ 4 = 1) :
    (∑ j : ZMod (4 * m), (U * V) ^ j.val * (fourClassReference hsq hodd s j : S)) =
      fourClassTransform U V (compositeGaussValue m U) (compositeNonunitValue m U) s := by
  classical
  let E := (fourClassCRT hodd).toEquiv
  calc
    _ = ∑ p : ZMod 4 × ZMod m,
        (fourClassSigns hsq s ((ZMod.finEquiv 4).symm p.1) p.2 : S) *
          U ^ p.2.val * V ^ (((ZMod.finEquiv 4).symm p.1).val) := by
      apply Fintype.sum_equiv E
      intro j
      rw [fourClassCRT_weight hodd U V hU hV]
      unfold fourClassReference
      simp only [E, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
      ring
    _ = ∑ v : Fin 4, (∑ t : ZMod m, (fourClassSigns hsq s v t : S) * U ^ t.val) * V ^ v.val := by
      rw [Fintype.sum_prod_type]
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv 4).toEquiv
      intro v
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      simp
    _ = _ := fourClassSigns_fourier hsq s U V hU

/-- The CRT weighted root for the actual cyclic sign reference. -/
theorem exists_fourClass_weighted_root {m : ℕ} [NeZero m]
    (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m) :
    ∃ ρ : ZMod (cyclotomicModulus m), ρ ^ (4 * m) = 1 ∧ IsUnit (ρ - 1) ∧
      ∑ i : ZMod (4 * m), ρ ^ i.val *
        (fourClassReference hsq hodd ((m + 1) / 2) i : ZMod (cyclotomicModulus m)) = 0 := by
  obtain ⟨d₀⟩ := positiveGauss_local_root hm hodd hsq
  obtain ⟨d₁⟩ := negativeGauss_local_root hm hodd hsq
  have hp₀ := (cyclotomic_root_equations hm d₀.U d₀.cyclotomic).1
  have hp₁ := (cyclotomic_root_equations hm d₁.U d₁.cyclotomic).1
  have hw₀ := fourClassReference_fourier hsq hodd ((m + 1) / 2) d₀.U d₀.V hp₀ d₀.quartic
  have hw₁ := fourClassReference_fourier hsq hodd ((m + 1) / 2) d₁.U d₁.V hp₁ d₁.quartic
  rw [d₀.transform] at hw₀
  rw [d₁.transform] at hw₁
  have h := exists_weighted_root_CRT (gaussModuli_coprime hm hodd)
    (d₀.U * d₀.V) (d₁.U * d₁.V) d₀.period d₁.period d₀.unit d₁.unit
    (fourClassReference hsq hodd ((m + 1) / 2)) hw₀ hw₁
  obtain ⟨ρ, hperiod, hunit, hweighted⟩ := h
  let E : ZMod (positiveGaussModulus m * negativeGaussModulus m) ≃+*
      ZMod (cyclotomicModulus m) := ZMod.ringEquivCongr (gaussModuli_mul m)
  refine ⟨E ρ, ?_, ?_, ?_⟩
  · rw [← map_pow, hperiod, map_one]
  · have hu : IsUnit (E (ρ - 1)) := hunit.map E.toMonoidHom
    simpa only [map_sub, map_one] using hu
  · have ht := congrArg E hweighted
    simpa only [map_sum, map_mul, map_pow, map_intCast, map_zero] using ht

/-- The finite integer filter for every odd squarefree modulus. The prime
Gauss congruences and both local roots are constructed inside the proof. -/
theorem exists_fourClass_integer_filter {m : ℕ} [NeZero m]
    (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m) :
    ∃ a : ZMod (4 * m) → ℤ, a 0 = 1 ∧ a (-1) = 0 ∧
      ∃ c : ZMod (cyclotomicModulus m), ∀ u : ZMod (4 * m),
        ∑ i, (a i : ZMod (cyclotomicModulus m)) *
          (fourClassReference hsq hodd ((m + 1) / 2) (u + i) : ZMod (cyclotomicModulus m)) = c := by
  let : NeZero (cyclotomicModulus m) := ⟨(cyclotomicModulus_pos hm hodd).ne'⟩
  obtain ⟨ρ, hp, hu, hw⟩ := exists_fourClass_weighted_root hm hodd hsq
  exact exists_integer_cyclicFilter_of_root (by omega) ρ hp hu
    (fourClassReference hsq hodd ((m + 1) / 2)) hw

end

end DleenMath.LatticeSkewness
