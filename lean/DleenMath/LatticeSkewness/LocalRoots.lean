import DleenMath.LatticeSkewness.LocalRootAlgebra
import DleenMath.LatticeSkewness.CyclotomicRoots

/-!
# Unconditional local roots in the two cyclotomic residue rings
-/

namespace DleenMath.LatticeSkewness

noncomputable section

def gaussRadicand (m : ℕ) : ℤ := compositeGaussSign m * (m : ℤ)
def positiveGaussModulus (m : ℕ) : ℕ := cyclotomicFactor m (gaussRadicand m)
def negativeGaussModulus (m : ℕ) : ℕ := cyclotomicFactor m (-gaussRadicand m)

def compositeGaussValue {S : Type*} [CommRing S] (m : ℕ) (U : S) : S :=
  (compositeGaussPolynomial m).eval₂ (Int.castRingHom S) U

def compositeNonunitValue {S : Type*} [CommRing S] (m : ℕ) (U : S) : S :=
  (compositeNonunitPolynomial m).eval₂ (Int.castRingHom S) U

/-- Local roots and vanishing four-class transform, with no Gauss or unit
identities left as hypotheses in the construction theorems below. -/
structure FourClassLocalRoot (m M : ℕ) where
  U : ZMod M
  V : ZMod M
  cyclotomic : (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom _) U = 0
  quartic : V ^ 4 = 1
  transform : fourClassTransform U V (compositeGaussValue m U)
    (compositeNonunitValue m U) ((m + 1) / 2) = 0
  period : (U * V) ^ (4 * m) = 1
  unit : IsUnit (U * V - 1)

theorem nonunitTransformSign_sq (m : ℕ) : nonunitTransformSign m ^ 2 = 1 := by
  rw [nonunitTransformSign, neg_sq, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
  norm_num

private theorem half_period {m : ℕ} (hm : Odd m) : 2 * ((m + 1) / 2) = m + 1 := by
  have h := Nat.odd_iff.mp hm
  omega

private theorem radicand_dvd (m : ℕ) : (m : ℤ) ∣ gaussRadicand m :=
  ⟨compositeGaussSign m, by unfold gaussRadicand; ring⟩

theorem gaussModuli_coprime {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    (positiveGaussModulus m).Coprime (negativeGaussModulus m) := by
  rcases compositeGaussSign_eq_one_or_neg_one m with h | h
  · simpa [positiveGaussModulus, negativeGaussModulus, gaussRadicand, h] using
      cyclotomicFactors_coprime hm hodd
  · simpa [positiveGaussModulus, negativeGaussModulus, gaussRadicand, h] using
      (cyclotomicFactors_coprime hm hodd).symm

theorem gaussModuli_mul (m : ℕ) :
    positiveGaussModulus m * negativeGaussModulus m = cyclotomicModulus m := by
  rcases compositeGaussSign_eq_one_or_neg_one m with h | h <;>
    simp [positiveGaussModulus, negativeGaussModulus, gaussRadicand, cyclotomicModulus, h, mul_comm]

/-- The local root in `ZMod |Φ_m(r)|`, for every odd squarefree `m>1`. -/
theorem positiveGauss_local_root {m : ℕ} (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m) :
    Nonempty (FourClassLocalRoot m (positiveGaussModulus m)) := by
  let S := ZMod (positiveGaussModulus m)
  let r := gaussRadicand m
  have hΦ : (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom S) (r : S) = 0 :=
    cyclotomic_root_factor m r
  have hp := (cyclotomic_root_equations hm (r : S) hΦ).1
  have hu : IsUnit (r : S) := IsUnit.of_pow_eq_one hp (by omega)
  let U : Sˣ := hu.unit
  have hspec : (U : S) = (r : S) := hu.unit_spec
  have hΦU : (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom S) (U : S) = 0 := by
    rwa [hspec]
  obtain ⟨hpow, hgeom⟩ := cyclotomic_root_equations hm (U : S) hΦU
  obtain ⟨hG, hZ⟩ := composite_gauss_identities hm hodd hsq (U : S) hΦU
  have hG' : compositeGaussValue m (U : S) ^ 2 = (U : S) := by
    rw [hspec]
    simpa only [compositeGaussValue, hspec, r, gaussRadicand, Int.cast_mul, Int.cast_natCast] using hG
  have hy : (nonunitTransformSign m : S) ^ 2 = 1 := by
    have h := congrArg (fun z : ℤ => (z : S)) (nonunitTransformSign_sq m)
    simpa only [Int.cast_pow, Int.cast_one] using h
  have hmunit : IsUnit (m : S) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (cyclotomicFactor_coprime hm r (radicand_dvd m)).symm
  obtain ⟨V, hV, hz, hperiod, hunit⟩ := local_root_even (half_period hodd) U
    (compositeGaussValue m (U : S)) (nonunitTransformSign m : S) hpow hG' hy hgeom hmunit
  refine ⟨⟨U, V, hΦU, ?_, ?_, hperiod, hunit⟩⟩
  · rw [show 4 = 2 * 2 by rfl, pow_mul, hV]
    simp
  · change fourClassTransform (U : S) V (compositeGaussValue m (U : S))
      (compositeNonunitValue m (U : S)) ((m + 1) / 2) = 0
    rw [show compositeNonunitValue m (U : S) = (nonunitTransformSign m : S) from hZ]
    exact hz

/-- The local root in `ZMod |Φ_m(-r)|`, including inversion of the defining
cyclotomic root over a ring with zero divisors. -/
theorem negativeGauss_local_root {m : ℕ} (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m) :
    Nonempty (FourClassLocalRoot m (negativeGaussModulus m)) := by
  let S := ZMod (negativeGaussModulus m)
  let r := gaussRadicand m
  have hΦ : (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom S) (-(r : S)) = 0 := by
    have hraw : (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom S) ((-r : ℤ) : S) = 0 :=
      cyclotomic_root_factor m (-r)
    simpa only [Int.cast_neg] using hraw
  have hp := (cyclotomic_root_equations hm (-(r : S)) hΦ).1
  have hu : IsUnit (-(r : S)) := IsUnit.of_pow_eq_one hp (by omega)
  let W : Sˣ := hu.unit
  have hspec : (W : S) = -(r : S) := hu.unit_spec
  have hΦW : (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom S) (W : S) = 0 := by
    rwa [hspec]
  have hΦU := cyclotomic_root_inv (Nat.zero_lt_of_lt hm) W hΦW
  obtain ⟨hpow, hgeom⟩ := cyclotomic_root_equations hm (↑W⁻¹ : S) hΦU
  obtain ⟨hG, hZ⟩ := composite_gauss_identities hm hodd hsq (↑W⁻¹ : S) hΦU
  have hr : (r : S) * (↑W⁻¹ : S) = -1 := by
    calc
      _ = -((W : S) * (↑W⁻¹ : S)) := by rw [hspec]; ring
      _ = -1 := by simp
  have hG' : compositeGaussValue m (↑W⁻¹ : S) ^ 2 = (r : S) := by
    simpa only [compositeGaussValue, r, gaussRadicand, Int.cast_mul, Int.cast_natCast] using hG
  have hy : (nonunitTransformSign m : S) ^ 2 = 1 := by
    have h := congrArg (fun z : ℤ => (z : S)) (nonunitTransformSign_sq m)
    simpa only [Int.cast_pow, Int.cast_one] using h
  have hmunit : IsUnit (m : S) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (cyclotomicFactor_coprime hm (-r) (dvd_neg.mpr (radicand_dvd m))).symm
  obtain ⟨V, hV, hz, hperiod, hunit⟩ := local_root_odd (half_period hodd) (↑W⁻¹ : S)
    (r : S) (compositeGaussValue m (↑W⁻¹ : S)) (nonunitTransformSign m : S)
    hpow hr hG' hy hgeom hmunit
  refine ⟨⟨↑W⁻¹, V, hΦU, ?_, ?_, hperiod, hunit⟩⟩
  · rw [show 4 = 2 * 2 by rfl, pow_mul, hV]
    ring
  · rw [show compositeNonunitValue m (↑W⁻¹ : S) = (nonunitTransformSign m : S) from hZ]
    exact hz

end

end DleenMath.LatticeSkewness
