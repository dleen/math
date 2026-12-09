import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.ActualEisensteinReciprocity
import Langlands.EisensteinCubicWeight

/-!
# Finite reciprocal weights for the literal cubic characters

The weight is zero at multiples of the Eisenstein prime above three.
Elsewhere, choose the unique primary associate and evaluate its cubic
residue symbol modulo the given rational integer.  All field embeddings
below are the literal embeddings used by the original mark characters.

This module constructs arithmetic residue data.  It assumes no modular or
cusp-form existence theorem.
-/

noncomputable section

open scoped Classical ComplexConjugate

namespace Langlands.EisensteinResidueDatum

open Langlands.RadicalField Langlands.EisensteinThetaSeries
open Langlands.DihedralThetaRealization Langlands.EisensteinCubicReciprocity

abbrev O := EisensteinInteger

def complexEmbedding : O →+* ℂ := (algebraMap K ℂ).comp (algebraMap O K)

@[simp] theorem complexEmbedding_apply (x : O) : complexEmbedding x = ((x : K) : ℂ) := rfl

theorem complexEmbedding_injective : Function.Injective complexEmbedding := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact h

def baseConjugation : K ≃+* K where
  toFun x := ⟨conj (x : ℂ), conjugate_mem_eisenstein x.property⟩
  invFun x := ⟨conj (x : ℂ), conjugate_mem_eisenstein x.property⟩
  left_inv x := Subtype.ext (star_star (x : ℂ))
  right_inv x := Subtype.ext (star_star (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) (x : ℂ) (y : ℂ))

def integerConjugation : O ≃+* O := NumberField.RingOfIntegers.mapRingEquiv baseConjugation

@[simp] theorem complexEmbedding_integerConjugation (x : O) :
    complexEmbedding (integerConjugation x) = conj (complexEmbedding x) := rfl

@[simp] theorem integerConjugation_involutive (x : O) :
    integerConjugation (integerConjugation x) = x := by
  apply complexEmbedding_injective
  rw [complexEmbedding_integerConjugation, complexEmbedding_integerConjugation]
  exact star_star _

theorem integerConjugation_zeta : integerConjugation integerZeta = integerZeta ^ 2 := by
  apply complexEmbedding_injective
  rw [complexEmbedding_integerConjugation, map_pow]
  exact Cell.conj_complexZeta

def lambda : O := integerZeta - 1

theorem lambda_prime : Prime lambda := by
  simpa only [lambda, integerZeta] using baseZeta_primitive.zeta_sub_one_prime'

theorem lambda_dvd_three : lambda ∣ (3 : O) := by
  simpa only [lambda, integerZeta, Nat.cast_ofNat] using
    baseZeta_primitive.toInteger_sub_one_dvd_prime'

theorem lambda_dvd_integerConjugation_lambda : lambda ∣ integerConjugation lambda := by
  refine ⟨integerZeta + 1, ?_⟩
  simp only [lambda, map_sub, map_one, integerConjugation_zeta]
  ring

theorem lambda_dvd_integerConjugation_iff (x : O) :
    lambda ∣ integerConjugation x ↔ lambda ∣ x := by
  have hmap (y : O) (hy : lambda ∣ y) : lambda ∣ integerConjugation y :=
    lambda_dvd_integerConjugation_lambda.trans (map_dvd integerConjugation hy)
  exact ⟨fun h => by simpa only [integerConjugation_involutive] using hmap _ h,
    hmap x⟩

def normalizedPrimary (x : O) (hx : ¬ lambda ∣ x) : O := (primaryUnit x hx : O) * x

theorem normalizedPrimary_isPrimary (x : O) (hx : ¬ lambda ∣ x) :
    TauCeti.IsPrimaryEisenstein (normalizedPrimary x hx) := primaryUnit_spec x hx

theorem lambda_dvd_unit_mul (u : Oˣ) (x : O) : lambda ∣ (u : O) * x ↔ lambda ∣ x := by
  constructor
  · intro h
    have hi := dvd_mul_of_dvd_right h (u⁻¹ : Oˣ)
    simpa [← mul_assoc, ← Units.val_mul] using hi
  · exact fun h => dvd_mul_of_dvd_right h (u : O)

/-- Primary normalization is constant on the entire six-unit orbit. -/
theorem normalizedPrimary_unit_mul (u : Oˣ) (x : O) (hx : ¬ lambda ∣ x)
    (hux : ¬ lambda ∣ (u : O) * x) :
    normalizedPrimary ((u : O) * x) hux = normalizedPrimary x hx := by
  have hp : TauCeti.IsPrimaryEisenstein
      (((primaryUnit ((u : O) * x) hux * u : Oˣ) : O) * x) := by
    simpa only [Units.val_mul, mul_assoc] using primaryUnit_spec ((u : O) * x) hux
  have hu : primaryUnit ((u : O) * x) hux * u = primaryUnit x hx :=
    (baseZeta_primitive.existsUnique_isPrimaryEisenstein_unit_mul hx).unique hp
      (primaryUnit_spec x hx)
  calc
    normalizedPrimary ((u : O) * x) hux =
        (((primaryUnit ((u : O) * x) hux * u : Oˣ) : O) * x) := by
          simp only [normalizedPrimary, Units.val_mul, mul_assoc]
    _ = normalizedPrimary x hx := by rw [hu]; rfl

def reciprocalWeight (a : ℤ) (x : O) : ℂ :=
  if hx : ¬ lambda ∣ x then
    complexEmbedding (Ideal.powerResidueSymbolIdeal (Ideal.span {(a : O)}) 3
      (Ideal.Quotient.mk _ (normalizedPrimary x hx)))
  else 0

@[simp] theorem reciprocalWeight_zero (a : ℤ) : reciprocalWeight a 0 = 0 := by
  simp only [reciprocalWeight, dvd_zero, not_true_eq_false, ↓reduceDIte]

theorem reciprocalWeight_unit_mul (a : ℤ) (u : Oˣ) (x : O) :
    reciprocalWeight a ((u : O) * x) = reciprocalWeight a x := by
  by_cases hx : ¬ lambda ∣ x
  · have hux : ¬ lambda ∣ (u : O) * x := fun h => hx ((lambda_dvd_unit_mul u x).mp h)
    simp only [reciprocalWeight, dif_pos hx, dif_pos hux,
      normalizedPrimary_unit_mul u x hx hux]
  · have hux : ¬ ¬ lambda ∣ (u : O) * x :=
      fun h => hx (fun hx' => h ((lambda_dvd_unit_mul u x).mpr hx'))
    simp only [reciprocalWeight, dif_neg hx, dif_neg hux]

theorem reciprocalWeight_cubic (a : ℤ) (x : O) :
    reciprocalWeight a x = 0 ∨ reciprocalWeight a x ^ 3 = 1 := by
  by_cases hx : ¬ lambda ∣ x
  · by_cases hu : IsUnit (Ideal.Quotient.mk (Ideal.span {(a : O)}) (normalizedPrimary x hx))
    · right
      have h := congrArg complexEmbedding (Ideal.powerResidueSymbolIdeal_pow_eq_one (n := 3) hu)
      simpa only [map_pow, map_one, reciprocalWeight, dif_pos hx] using h
    · left
      have h := (Ideal.powerResidueSymbolIdeal (Ideal.span {(a : O)}) 3).map_nonunit hu
      simp only [reciprocalWeight, dif_pos hx, h, map_zero]
  · left
    simp only [reciprocalWeight, dif_neg hx]

theorem normalizedPrimary_mul (x y : O) (hx : ¬ lambda ∣ x) (hy : ¬ lambda ∣ y)
    (hxy : ¬ lambda ∣ x * y) :
    normalizedPrimary (x * y) hxy = -(normalizedPrimary x hx * normalizedPrimary y hy) := by
  let u : Oˣ := -(primaryUnit x hx * primaryUnit y hy)
  have huval : (u : O) * (x * y) =
      -(normalizedPrimary x hx * normalizedPrimary y hy) := by
    dsimp [u, normalizedPrimary]
    ring
  have hp : TauCeti.IsPrimaryEisenstein ((u : O) * (x * y)) := by
    rw [huval]
    exact (normalizedPrimary_isPrimary x hx).neg_mul (normalizedPrimary_isPrimary y hy)
  have hu : primaryUnit (x * y) hxy = u :=
    (baseZeta_primitive.existsUnique_isPrimaryEisenstein_unit_mul hxy).unique
      (primaryUnit_spec (x * y) hxy) hp
  rw [normalizedPrimary, hu, huval]

/-- The primary sign correction is a cube, so the reciprocal weight is multiplicative. -/
theorem reciprocalWeight_mul (a : ℤ) (x y : O) :
    reciprocalWeight a (x * y) = reciprocalWeight a x * reciprocalWeight a y := by
  by_cases hx : lambda ∣ x
  · have hxy : lambda ∣ x * y := dvd_mul_of_dvd_left hx y
    simp only [reciprocalWeight, hx, hxy, not_true_eq_false, ↓reduceDIte, zero_mul]
  by_cases hy : lambda ∣ y
  · have hxy : lambda ∣ x * y := dvd_mul_of_dvd_right hy x
    simp only [reciprocalWeight, hy, hxy, not_true_eq_false, ↓reduceDIte, mul_zero]
  have hxy : ¬ lambda ∣ x * y := fun h => (lambda_prime.dvd_or_dvd h).elim hx hy
  simp only [reciprocalWeight, dif_pos hx, dif_pos hy, dif_pos hxy,
    normalizedPrimary_mul x y hx hy hxy, map_neg, map_mul,
    Ideal.powerResidueSymbolIdeal_neg (by decide : Odd 3)]

@[simp] theorem reciprocalWeight_one (a : ℤ) : reciprocalWeight a 1 = 1 := by
  have h1 : ¬ lambda ∣ (1 : O) := fun h => lambda_prime.not_isUnit (isUnit_of_dvd_one h)
  have hp : TauCeti.IsPrimaryEisenstein (((-1 : Oˣ) : O) * 1) := by
    refine ⟨-1, ?_⟩
    push_cast
    ring
  have hu : primaryUnit 1 h1 = (-1 : Oˣ) :=
    (baseZeta_primitive.existsUnique_isPrimaryEisenstein_unit_mul h1).unique
      (primaryUnit_spec 1 h1) hp
  have hn : normalizedPrimary 1 h1 = (-1 : O) := by simp [normalizedPrimary, hu]
  simp only [reciprocalWeight, dif_pos h1, hn, map_neg, map_one,
    Ideal.powerResidueSymbolIdeal_neg (by decide : Odd 3)]

/-- The reciprocal recipe factors through the finite modulus `3a`. -/
theorem reciprocalWeight_eq_of_dvd_three_mul (a : ℤ) (x y : O)
    (hxy : (3 * (a : O)) ∣ x - y) : reciprocalWeight a x = reciprocalWeight a y := by
  have h3 : (3 : O) ∣ x - y := (dvd_mul_right 3 (a : O)).trans hxy
  have ha : (a : O) ∣ x - y := (dvd_mul_left (a : O) 3).trans hxy
  have hldiff : lambda ∣ x - y := lambda_dvd_three.trans h3
  have hiff : lambda ∣ x ↔ lambda ∣ y := by
    constructor
    · intro hx
      simpa only [sub_sub_cancel] using dvd_sub hx hldiff
    · intro hy
      simpa only [sub_add_cancel] using dvd_add hldiff hy
  by_cases hx : ¬ lambda ∣ x
  · have hy : ¬ lambda ∣ y := fun h => hx (hiff.mpr h)
    simp only [reciprocalWeight, dif_pos hx, dif_pos hy]
    apply congrArg complexEmbedding
    apply congrArg (Ideal.powerResidueSymbolIdeal (Ideal.span {(a : O)}) 3)
    apply Ideal.Quotient.eq.mpr
    rw [normalizedPrimary, normalizedPrimary, primaryUnit_eq_of_congr_three hx hy h3,
      ← mul_sub]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr ha)
  · have hy : ¬ ¬ lambda ∣ y := fun h => hx (fun h' => h (hiff.mp h'))
    simp only [reciprocalWeight, dif_neg hx, dif_neg hy]

theorem normalizedPrimary_integerConjugation (x : O) (hx : ¬ lambda ∣ x)
    (hc : ¬ lambda ∣ integerConjugation x) :
    normalizedPrimary (integerConjugation x) hc = integerConjugation (normalizedPrimary x hx) := by
  let u : Oˣ := Units.map integerConjugation.toMonoidHom (primaryUnit x hx)
  have huval : (u : O) * integerConjugation x =
      integerConjugation (normalizedPrimary x hx) := by
    change integerConjugation (primaryUnit x hx : O) * integerConjugation x =
      integerConjugation ((primaryUnit x hx : O) * x)
    exact (map_mul integerConjugation _ _).symm
  have hp : TauCeti.IsPrimaryEisenstein ((u : O) * integerConjugation x) := by
    rw [huval]
    change (3 : O) ∣ integerConjugation (normalizedPrimary x hx) - 2
    have h := map_dvd integerConjugation (normalizedPrimary_isPrimary x hx)
    simpa only [map_sub, map_ofNat] using h
  have hu : primaryUnit (integerConjugation x) hc = u :=
    (baseZeta_primitive.existsUnique_isPrimaryEisenstein_unit_mul hc).unique
      (primaryUnit_spec (integerConjugation x) hc) hp
  rw [normalizedPrimary, hu, huval]

/-- Conjugation of the genuine finite reciprocal recipe is inverse cubic charge. -/
theorem reciprocalWeight_integerConjugation (a : ℤ) (x : O) :
    reciprocalWeight a (integerConjugation x) = conj (reciprocalWeight a x) := by
  by_cases hx : ¬ lambda ∣ x
  · have hc : ¬ lambda ∣ integerConjugation x :=
      fun h => hx ((lambda_dvd_integerConjugation_iff x).mp h)
    simp only [reciprocalWeight, dif_pos hx, dif_pos hc,
      normalizedPrimary_integerConjugation x hx hc]
    have he := Ideal.map_powerResidueSymbolIdeal (n := 3) (Ideal.span {(a : O)})
      integerConjugation (normalizedPrimary x hx)
    have hi : (Ideal.span {(a : O)}).map integerConjugation = Ideal.span {(a : O)} := by
      rw [Ideal.map_span]
      simp only [Set.image_singleton, map_intCast]
    rw [hi] at he
    rw [← he, complexEmbedding_integerConjugation]
  · have hc : ¬ ¬ lambda ∣ integerConjugation x :=
      fun h => hx (fun h' => h ((lambda_dvd_integerConjugation_iff x).mpr h'))
    simp only [reciprocalWeight, dif_neg hx, dif_neg hc, map_zero]

/-- A displayed inverse modulo the reciprocal conductor forces nonvanishing. -/
theorem reciprocalWeight_ne_zero_of_inverse (a : ℤ) (x y : O)
    (hxy : 3 * (a : O) ∣ x * y - 1) : reciprocalWeight a x ≠ 0 := by
  have he := reciprocalWeight_eq_of_dvd_three_mul a (x * y) 1 hxy
  rw [reciprocalWeight_mul, reciprocalWeight_one] at he
  exact fun hx => by rw [hx, zero_mul] at he; exact zero_ne_one he

/-- A nonzero rational scalar has real cubic charge, hence trivial charge. -/
theorem reciprocalWeight_intCast_eq_one_of_ne_zero (a n : ℤ)
    (hn : reciprocalWeight a (n : O) ≠ 0) : reciprocalWeight a (n : O) = 1 := by
  have hc := (reciprocalWeight_cubic a (n : O)).resolve_left hn
  have hfix : reciprocalWeight a (n : O) = conj (reciprocalWeight a (n : O)) := by
    simpa only [map_intCast] using reciprocalWeight_integerConjugation a (n : O)
  exact cubic_eq_one_of_eq_inv hc
    (hfix.trans (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hc (by decide))).symm)

theorem reciprocalWeight_intCast_eq_one_of_inverse (a n m : ℤ)
    (hnm : 3 * a ∣ n * m - 1) : reciprocalWeight a (n : O) = 1 := by
  apply reciprocalWeight_intCast_eq_one_of_ne_zero
  apply reciprocalWeight_ne_zero_of_inverse a (n : O) (m : O)
  have he := Int.cast_dvd_cast (α := O) _ _ hnm
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_one] using he

theorem reciprocalWeight_intCast_eq_one (a n : ℤ) (hn : IsCoprime n (3 * a)) :
    reciprocalWeight a (n : O) = 1 := by
  obtain ⟨b, c, hbc⟩ := hn
  apply reciprocalWeight_intCast_eq_one_of_inverse a n b
  refine ⟨-c, ?_⟩
  linear_combination hbc

/-- A positive ordinary integer modulus, even for a signed rational radicand. -/
def modulus (a : ℤ) : ℕ := (3 * a).natAbs

theorem modulus_pos (a : ℤ) (ha : a ≠ 0) : 0 < modulus a :=
  Int.natAbs_pos.mpr (mul_ne_zero (by norm_num) ha)

theorem three_mul_dvd_modulus (a : ℤ) : 3 * (a : O) ∣ (modulus a : O) := by
  have h : 3 * a ∣ (modulus a : ℤ) :=
    Int.natAbs_dvd.mp (dvd_refl (modulus a : ℤ))
  have hc : ((3 * a : ℤ) : O) ∣ ((modulus a : ℤ) : O) := Int.cast_dvd_cast _ _ h
  simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hc

def finiteWeight (a : ℤ) (r : ZMod (modulus a) × ZMod (modulus a)) : ℂ :=
  reciprocalWeight a (integerPoint ((r.1.val : ℤ), (r.2.val : ℤ)))

theorem int_sub_zmod_val_dvd (M : ℕ) [NeZero M] (n : ℤ) :
    (M : ℤ) ∣ n - ((n : ZMod M).val : ℤ) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]

theorem integerPoint_dvd_of_coordinate_dvd (M : ℕ) (u v : ℤ × ℤ)
    (h₁ : (M : ℤ) ∣ u.1 - v.1) (h₂ : (M : ℤ) ∣ u.2 - v.2) :
    (M : O) ∣ integerPoint u - integerPoint v := by
  have h₁' : (M : O) ∣ (u.1 : O) - (v.1 : O) := by
    have hc : ((M : ℤ) : O) ∣ ((u.1 - v.1 : ℤ) : O) := Int.cast_dvd_cast _ _ h₁
    simpa only [Int.cast_sub, Int.cast_natCast] using hc
  have h₂' : (M : O) ∣ (u.2 : O) - (v.2 : O) := by
    have hc : ((M : ℤ) : O) ∣ ((u.2 - v.2 : ℤ) : O) := Int.cast_dvd_cast _ _ h₂
    simpa only [Int.cast_sub, Int.cast_natCast] using hc
  have he : integerPoint u - integerPoint v =
      ((u.1 : O) - (v.1 : O)) + ((u.2 : O) - (v.2 : O)) * integerZeta := by
    dsimp [integerPoint]
    ring
  rw [he]
  exact dvd_add h₁' (dvd_mul_of_dvd_left h₂' _)

/-- The finite weight recovers the exact original arithmetic recipe on every
integer lattice point, rather than only on chosen representatives. -/
theorem residueWeight_finiteWeight (a : ℤ) (ha : a ≠ 0) (u : ℤ × ℤ) :
    residueWeight (modulus a) (finiteWeight a) u = reciprocalWeight a (integerPoint u) := by
  have : NeZero (modulus a) := ⟨(modulus_pos a ha).ne'⟩
  change reciprocalWeight a
      (integerPoint (((u.1 : ZMod (modulus a)).val : ℤ),
        ((u.2 : ZMod (modulus a)).val : ℤ))) = _
  symm
  apply reciprocalWeight_eq_of_dvd_three_mul
  exact (three_mul_dvd_modulus a).trans (integerPoint_dvd_of_coordinate_dvd (modulus a) _ _
    (int_sub_zmod_val_dvd _ u.1) (int_sub_zmod_val_dvd _ u.2))

theorem finiteWeight_zero (a : ℤ) (ha : a ≠ 0) : finiteWeight a (0, 0) = 0 := by
  simpa [residueWeight, integerPoint] using residueWeight_finiteWeight a ha (0, 0)

theorem finiteWeight_one (a : ℤ) (ha : a ≠ 0) : finiteWeight a (1, 0) = 1 := by
  simpa [residueWeight, integerPoint] using residueWeight_finiteWeight a ha (1, 0)

theorem finiteWeight_cubic (a : ℤ) (r : ZMod (modulus a) × ZMod (modulus a)) :
    finiteWeight a r = 0 ∨ finiteWeight a r ^ 3 = 1 :=
  reciprocalWeight_cubic a _

theorem finiteWeight_mul (a : ℤ) (ha : a ≠ 0) (u v : ℤ × ℤ) :
    residueWeight (modulus a) (finiteWeight a) (coordinateMul u v) =
      residueWeight (modulus a) (finiteWeight a) u *
        residueWeight (modulus a) (finiteWeight a) v := by
  simp only [residueWeight_finiteWeight a ha, integerPoint_mul, reciprocalWeight_mul]

theorem finiteWeight_neg (a : ℤ) (ha : a ≠ 0) (u : ℤ × ℤ) :
    residueWeight (modulus a) (finiteWeight a) (-u.1, -u.2) =
      residueWeight (modulus a) (finiteWeight a) u := by
  rw [residueWeight_finiteWeight a ha, residueWeight_finiteWeight a ha]
  have hp : integerPoint (-u.1, -u.2) = (-1 : O) * integerPoint u := by
    dsimp [integerPoint]
    push_cast
    ring
  rw [hp]
  simpa using reciprocalWeight_unit_mul a (-1 : Oˣ) (integerPoint u)

theorem finiteWeight_zeta (a : ℤ) (ha : a ≠ 0) (u : ℤ × ℤ) :
    residueWeight (modulus a) (finiteWeight a) (-u.2, u.1 - u.2) =
      residueWeight (modulus a) (finiteWeight a) u := by
  rw [residueWeight_finiteWeight a ha, residueWeight_finiteWeight a ha]
  have hp : integerPoint (-u.2, u.1 - u.2) = integerZeta * integerPoint u := by
    simpa [coordinateMul, integerPoint] using integerPoint_mul (0, 1) u
  rw [hp]
  have hz : IsUnit integerZeta := baseZeta_primitive.toInteger_isPrimitiveRoot.isUnit (by decide)
  simpa only [hz.unit_spec] using reciprocalWeight_unit_mul a hz.unit (integerPoint u)

theorem finiteWeight_conjugate (a : ℤ) (ha : a ≠ 0) (u : ℤ × ℤ) :
    residueWeight (modulus a) (finiteWeight a) (u.1 - u.2, -u.2) =
      conj (residueWeight (modulus a) (finiteWeight a) u) := by
  rw [residueWeight_finiteWeight a ha, residueWeight_finiteWeight a ha]
  have hz : integerZeta ^ 2 + integerZeta + 1 = 0 := by
    apply Subtype.ext
    change baseZeta ^ 2 + baseZeta + 1 = 0
    apply Subtype.ext
    exact Cell.complexZeta_relation
  have hp : integerPoint (u.1 - u.2, -u.2) = integerConjugation (integerPoint u) := by
    simp only [integerPoint, map_add, map_mul, map_intCast, integerConjugation_zeta]
    push_cast
    linear_combination -(u.2 : O) * hz
  rw [hp, reciprocalWeight_integerConjugation]

theorem modulus_not_mem_of_coprime (a : ℤ) (P : Ideal O) [P.IsPrime]
    (hcop : IsCoprime P (Ideal.span {(modulus a : O)})) : (modulus a : O) ∉ P := by
  intro hmem
  have hle : Ideal.span {(modulus a : O)} ≤ P :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have htop := Ideal.isCoprime_iff_sup_eq.mp hcop
  rw [sup_eq_left.mpr hle] at htop
  exact Ideal.IsPrime.ne_top' htop

theorem integer_and_three_not_mem_of_coprime (a : ℤ) (P : Ideal O) [P.IsPrime]
    (hcop : IsCoprime P (Ideal.span {(modulus a : O)})) :
    (a : O) ∉ P ∧ (3 : O) ∉ P := by
  obtain ⟨c, hc⟩ := three_mul_dvd_modulus a
  have hnot := modulus_not_mem_of_coprime a P hcop
  constructor
  · intro ha
    apply hnot
    rw [hc]
    exact P.mul_mem_right c (P.mul_mem_left 3 ha)
  · intro h3
    apply hnot
    rw [hc]
    exact P.mul_mem_right c (P.mul_mem_right (a : O) h3)

/-- The finite arithmetic weight is the exact actual rational cubic character
on every good principal-prime Frobenius required by `CubicResidueDatum`. -/
theorem finiteWeight_frobeniusBinding (q : ℚ) (hq : q ≠ 0) (a : ℤ)
    (ha3 : ¬ (3 : ℤ) ∣ a) (t : ℚ) (ht : t ≠ 0) (hrep : q = (a : ℚ) * t ^ 3) :
    FrobeniusBinding q hq (modulus a) (finiteWeight a) := by
  have ha : a ≠ 0 := by intro h; apply ha3; simp [h]
  intro u P hP hmax hcop V σ hF
  have : P.IsMaximal := hmax
  let x : O := integerPoint u
  obtain ⟨haP, h3P⟩ := integer_and_three_not_mem_of_coprime a P hcop
  have hP0 : P ≠ ⊥ := (P.bot_lt_of_maximal (NumberField.RingOfIntegers.not_isField K)).ne'
  have hx0 : x ≠ 0 := fun h => hP0 (hP.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hpx : (Ideal.span {x}).IsPrime := hP ▸ (inferInstance : P.IsPrime)
  have hp : Prime x := (Ideal.span_singleton_prime hx0).mp hpx
  have hx : ¬ lambda ∣ x := by
    intro hd
    have hassoc : Associated lambda x :=
      (lambda_prime.irreducible.dvd_irreducible_iff_associated hp.irreducible).mp hd
    have hx3 : x ∣ (3 : O) := hassoc.symm.dvd.trans lambda_dvd_three
    apply h3P
    rw [hP]
    exact Ideal.mem_span_singleton.mpr hx3
  let γ : O := normalizedPrimary x hx
  have hγp : Prime γ := by
    change Prime ((primaryUnit x hx : O) * x)
    exact (prime_isUnit_mul (primaryUnit x hx).isUnit).mpr hp
  have hγprimary : TauCeti.IsPrimaryEisenstein γ := normalizedPrimary_isPrimary x hx
  have hγideal : Ideal.span {γ} = P := by
    calc
      Ideal.span {γ} = Ideal.span {x} := by
        dsimp [γ, normalizedPrimary]
        rw [← Ideal.span_singleton_mul_span_singleton,
          Ideal.span_singleton_eq_top.mpr (primaryUnit x hx).isUnit, Ideal.top_mul]
      _ = P := hP.symm
  have hγF : IsResidueFrobenius (Ideal.span {γ}) V σ := by rw [hγideal]; exact hF
  have haγ : (a : O) ∉ Ideal.span {γ} := by rw [hγideal]; exact haP
  rw [residueWeight_finiteWeight a ha]
  change reciprocalWeight a x = _
  rw [reciprocalWeight, dif_pos hx]
  exact (actual_character_eq_reciprocal_symbol γ hγprimary hγp V σ hγF
    q hq a ha3 t ht hrep haγ).symm

/-- The actual finite residue datum is constructed, with all arithmetic fields
proved.  Its existence uses the displayed rational-cube representative. -/
def datum (q : ℚ) (hq : q ≠ 0) (a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (t : ℚ) (ht : t ≠ 0) (hrep : q = (a : ℚ) * t ^ 3) : CubicResidueDatum q hq := by
  have ha : a ≠ 0 := by intro h; apply ha3; simp [h]
  exact
    { modulus := modulus a
      modulus_pos := modulus_pos a ha
      weight := finiteWeight a
      weight_zero := finiteWeight_zero a ha
      weight_one := finiteWeight_one a ha
      weight_cubic := finiteWeight_cubic a
      weight_mul := finiteWeight_mul a ha
      weight_neg := finiteWeight_neg a ha
      weight_zeta := finiteWeight_zeta a ha
      weight_conjugate := finiteWeight_conjugate a ha
      reciprocity := finiteWeight_frobeniusBinding q hq a ha3 t ht hrep }

@[simp] theorem datum_modulus (q : ℚ) (hq : q ≠ 0) (a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (t : ℚ) (ht : t ≠ 0) (hrep : q = (a : ℚ) * t ^ 3) :
    (datum q hq a ha3 t ht hrep).modulus = modulus a := rfl

@[simp] theorem datum_weight (q : ℚ) (hq : q ≠ 0) (a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (t : ℚ) (ht : t ≠ 0) (hrep : q = (a : ℚ) * t ^ 3) :
    (datum q hq a ha3 t ht hrep).weight = finiteWeight a := rfl

theorem finiteWeight_scalar (a : ℤ) (ha : a ≠ 0) (n : ℤ)
    (hn : IsCoprime n (3 * a)) :
    residueWeight (modulus a) (finiteWeight a) (n, 0) = 1 := by
  rw [residueWeight_finiteWeight a ha]
  simpa only [integerPoint, Int.cast_zero, zero_mul, add_zero] using
    reciprocalWeight_intCast_eq_one a n hn

end Langlands.EisensteinResidueDatum
