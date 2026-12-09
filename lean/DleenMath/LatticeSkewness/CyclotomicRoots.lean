import DleenMath.LatticeSkewness.CyclotomicModuli

/-!
# Cyclotomic roots in the defining residue rings
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- Reciprocity in the divisibility form needed for root inversion. -/
theorem cyclotomic_dvd_reverse {m : ℕ} (hm : 0 < m) :
    Polynomial.cyclotomic m ℤ ∣ (Polynomial.cyclotomic m ℤ).reverse := by
  let U := Complex.exp (2 * Real.pi * Complex.I / m)
  have hU : IsPrimitiveRoot U m := Complex.isPrimitiveRoot_exp m hm.ne'
  let : Invertible (U⁻¹) := invertibleOfNonzero (inv_ne_zero (hU.ne_zero hm.ne'))
  have hroot : Polynomial.aeval (U⁻¹) (Polynomial.cyclotomic m ℤ) = 0 := by
    rw [Polynomial.cyclotomic_eq_minpoly hU.inv hm]
    exact minpoly.aeval ℤ _
  have hrev : Polynomial.aeval U (Polynomial.cyclotomic m ℤ).reverse = 0 := by
    have h := (Polynomial.eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) (U⁻¹)
      (Polynomial.cyclotomic m ℤ)).mpr hroot
    simpa [Polynomial.aeval_def, invOf_eq_inv] using h
  have hd := minpoly.isIntegrallyClosed_dvd (hU.isIntegral hm) hrev
  rwa [← Polynomial.cyclotomic_eq_minpoly hU hm] at hd

/-- A unit root of a cyclotomic polynomial remains a root under inversion,
even over a ring with zero divisors. -/
theorem cyclotomic_root_inv {m : ℕ} (hm : 0 < m) {S : Type*} [CommRing S]
    (U : Sˣ) (hU : (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom S) (U : S) = 0) :
    (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom S) (↑U⁻¹ : S) = 0 := by
  have hrev := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Int.castRingHom S) (U : S)
    (cyclotomic_dvd_reverse hm) hU
  have h := (Polynomial.eval₂_reverse_eq_zero_iff (Int.castRingHom S) (↑U⁻¹ : S)
    (Polynomial.cyclotomic m ℤ)).mp
  apply h
  simpa using hrev

/-- Evaluation at the integer defining a cyclotomic factor vanishes in its
residue ring. -/
theorem cyclotomic_root_factor (m : ℕ) (r : ℤ) :
    (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom (ZMod (cyclotomicFactor m r)))
      (r : ZMod (cyclotomicFactor m r)) = 0 := by
  have hd : (cyclotomicFactor m r : ℤ) ∣ (Polynomial.cyclotomic m ℤ).eval r :=
    Int.natCast_dvd.mpr (dvd_refl _)
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  change (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom (ZMod (cyclotomicFactor m r)))
    ((Int.castRingHom (ZMod (cyclotomicFactor m r))) r) = 0
  rw [Polynomial.eval₂_at_apply]
  exact hz

/-- A cyclotomic root satisfies both the period equation and the geometric
sum equation. -/
theorem cyclotomic_root_equations {m : ℕ} (hm : 1 < m) {S : Type*} [CommRing S]
    (U : S) (hU : (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom S) U = 0) :
    U ^ m = 1 ∧ geometricSum m U = 0 := by
  constructor
  · have h := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Int.castRingHom S) U
      (Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ) hU
    apply sub_eq_zero.mp
    simpa using h
  · have h := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Int.castRingHom S) U
      (Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ (dvd_refl m) hm.ne') hU
    simpa only [geometricSum, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow,
      Polynomial.eval₂_X] using h

end

end DleenMath.LatticeSkewness
