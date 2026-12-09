import Langlands.EisensteinResidueDatum
import Langlands.EisensteinDiscriminantModule

/-!
# A concrete nontrivial norm-one residue for the cubic theta weight

The primary Eisenstein prime `-1 + 3ζ₃` has norm thirteen.  When `a⁴ = 3`
modulo thirteen, its reciprocal cubic weight is `ζ₃²`.  Dividing its square
by thirteen modulo the discriminant exponent gives the required norm-one
residue with nontrivial eigenvalue.

The logical chain and its hypothesis check are as follows.

1. The displayed primary prime has norm thirteen.  The norm formula in the
   pinned cyclotomic source proves primality; no factorization search enters.
2. The identity `ζ₃² - 3 = pi13 * (1 + ζ₃)` turns `a⁴ = 3` in `ZMod 13`
   into the defining congruence for the actual prime cubic residue symbol.
3. Cubic reciprocity for every signed integer prime to three identifies
   this prime symbol with the reciprocal weight.  No cube-free, sign, or
   parity restriction is used.
4. A Bézout coefficient inverts thirteen modulo the full discriminant
   exponent.  This is stronger than inversion only modulo the conductor.
5. The scalar's weight is one because its displayed inverse makes it
   nonzero and conjugation fixes it.  A real cubic root of unity is one.
6. Squaring the calibrated prime and multiplying by this scalar gives
   coordinates `(-8c,-15c)`, norm one modulo the exponent, and weight `ζ₃`.

The simplification in step five avoids factoring the composite conductor
or separately evaluating the weight of thirteen.  The norm conclusion
needs only the residue condition at thirteen; the weight conclusion also
needs that `a` is prime to three.  The rational-cube presentation is used
only when the resulting statement is packaged for the actual datum.
-/

noncomputable section

open scoped Classical ComplexConjugate

namespace Langlands.EisensteinResidueEigenweight

open Langlands.RadicalField Langlands.EisensteinThetaSeries
open Langlands.EisensteinResidueDatum Langlands.EisensteinCubicReciprocity
open Langlands.EisensteinDiscriminantModule

theorem integerZeta_relation : integerZeta ^ 2 + integerZeta + 1 = 0 := by
  apply Subtype.ext
  change baseZeta ^ 2 + baseZeta + 1 = 0
  apply Subtype.ext
  exact Cell.complexZeta_relation

theorem integerZeta_cube : integerZeta ^ 3 = 1 :=
  baseZeta_primitive.toInteger_isPrimitiveRoot.pow_eq_one

def pi13 : O := -1 + 3 * integerZeta

theorem pi13_norm : Algebra.norm ℤ pi13 = 13 := by
  have hn := baseZeta_primitive.norm_intCast_add_intCast_mul_toInteger_of_three (-1) 3
  norm_num at hn
  exact hn

theorem pi13_ne_zero : pi13 ≠ 0 := by
  intro h
  have hn := pi13_norm
  rw [h, Algebra.norm_zero] at hn
  norm_num at hn

theorem pi13_absNorm : Ideal.absNorm (Ideal.span {pi13}) = 13 := by
  rw [Ideal.absNorm_span_singleton, pi13_norm]
  rfl

theorem pi13_prime : Prime pi13 := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [pi13_absNorm, Nat.irreducible_iff_prime]
  decide

instance pi13_ideal_isPrime : (Ideal.span {pi13}).IsPrime :=
  (Ideal.span_singleton_prime pi13_ne_zero).mpr pi13_prime

instance pi13_ideal_isMaximal : (Ideal.span {pi13}).IsMaximal :=
  pi13_ideal_isPrime.isMaximal (by simpa using pi13_ne_zero)

theorem pi13_primary : TauCeti.IsPrimaryEisenstein pi13 := by
  refine ⟨integerZeta - 1, ?_⟩
  dsimp [pi13]
  ring

theorem lambda_not_dvd_of_primary {x : O} (hx : TauCeti.IsPrimaryEisenstein x) :
    ¬ lambda ∣ x := by
  intro h
  have h2 : lambda ∣ (2 : O) := by
    simpa only [sub_sub_cancel] using dvd_sub h (lambda_dvd_three.trans hx)
  have h1 : lambda ∣ (1 : O) := by
    convert dvd_sub lambda_dvd_three h2 using 1
    norm_num
  exact lambda_prime.not_isUnit (isUnit_of_dvd_one h1)

theorem pi13_square_sub_three : integerZeta ^ 2 - 3 = pi13 * (1 + integerZeta) := by
  dsimp [pi13]
  linear_combination -2 * integerZeta_relation

theorem thirteen_not_dvd (a : ℤ) (ha13 : (a : ZMod 13) ^ 4 = 3) : ¬ (13 : ℤ) ∣ a := by
  intro h
  have hz : (a : ZMod 13) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 13).mpr h
  rw [hz] at ha13
  exact (by decide : (0 : ZMod 13) ≠ 3) ha13

theorem pi13_prime_symbol (a : ℤ) (ha13 : (a : ZMod 13) ^ 4 = 3) :
    Ideal.powerResidueSymbol (Ideal.span {pi13}) 3
      (Ideal.Quotient.mk _ (a : O)) = integerZeta ^ 2 := by
  have hcop : (Ideal.absNorm (Ideal.span {pi13})).Coprime 3 := by
    rw [pi13_absNorm]
    decide
  have h3 : (3 : O) ∉ Ideal.span {pi13} :=
    Ideal.natCast_notMem_of_coprime_absNorm Ideal.IsPrime.ne_top' (by
      rw [pi13_absNorm]
      decide)
  have ha4 : (a : O) ^ 4 - 3 ∈ Ideal.span {pi13} := by
    have hd : (13 : ℤ) ∣ a ^ 4 - 3 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat] using sub_eq_zero.mpr ha13
    have hd' : (13 : O) ∣ (a : O) ^ 4 - 3 := by
      have he := Int.cast_dvd_cast (α := O) _ _ hd
      simpa only [Int.cast_ofNat, Int.cast_sub, Int.cast_pow] using he
    exact Ideal.mem_of_dvd _ hd' (by
      simpa only [pi13_absNorm, Nat.cast_ofNat] using (Ideal.absNorm_mem (Ideal.span {pi13})))
  have ha0 : Ideal.Quotient.mk (Ideal.span {pi13}) (a : O) ≠ 0 := by
    intro h
    have ha := Ideal.Quotient.eq_zero_iff_mem.mp h
    apply h3
    simpa only [sub_sub_cancel] using
      (Ideal.span {pi13}).sub_mem
        ((Ideal.span {pi13}).mem_of_dvd (dvd_pow_self (a : O) (by decide : 4 ≠ 0)) ha) ha4
  have hz : (integerZeta ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, Nat.mul_comm 2 3, pow_mul, integerZeta_cube, one_pow]
  apply (Ideal.powerResidueSymbol_eq_iff hcop ha0 hz).mpr
  rw [pi13_absNorm]
  norm_num only
  rw [← map_pow]
  apply Ideal.Quotient.eq.mpr
  have hz3 : integerZeta ^ 2 - 3 ∈ Ideal.span {pi13} := by
    rw [pi13_square_sub_three]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  convert (Ideal.span {pi13}).sub_mem hz3 ha4 using 1
  ring

theorem reciprocalWeight_pi13 (a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (ha13 : (a : ZMod 13) ^ 4 = 3) :
    reciprocalWeight a pi13 = Cell.complexZeta ^ 2 := by
  have hx := lambda_not_dvd_of_primary pi13_primary
  have hu : normalizedPrimary pi13 hx = pi13 := by
    simp only [normalizedPrimary, primaryUnit_eq_one hx pi13_primary,
      Units.val_one, one_mul]
  rw [reciprocalWeight, dif_pos hx, hu]
  have he := actual_cubic_reciprocity_integer pi13_primary pi13_prime ha3
  have : (Ideal.span {pi13}).IsMaximal :=
    ((Ideal.span_singleton_prime pi13_ne_zero).mpr pi13_prime).isMaximal
      (by simpa using pi13_ne_zero)
  rw [← he, Ideal.powerResidueSymbolIdeal_of_isMaximal, pi13_prime_symbol a ha13]
  rw [map_pow]
  rfl

theorem thirteen_coprime_largeModulus (a : ℤ) (ha13 : (a : ZMod 13) ^ 4 = 3) :
    Nat.Coprime 13 (largeModulus (modulus a)) := by
  have ha : Nat.Coprime 13 a.natAbs := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
    (fun h => thirteen_not_dvd a ha13 (Int.natCast_dvd.mpr h))
  have h3 : Nat.Coprime 13 3 := by decide
  have hM : Nat.Coprime 13 (modulus a) := by
    simpa [modulus, Int.natAbs_mul] using h3.mul_right ha
  exact h3.mul_right (hM.mul_right hM)

/-- A fixed Bézout coefficient; its specification is modulo the full
discriminant exponent, not merely modulo the arithmetic conductor. -/
def inverseThirteen (a : ℤ) : ℤ := Nat.gcdA 13 (largeModulus (modulus a))

theorem inverseThirteen_spec (a : ℤ) (ha13 : (a : ZMod 13) ^ 4 = 3) :
    (largeModulus (modulus a) : ℤ) ∣ 13 * inverseThirteen a - 1 := by
  have hg := Nat.gcd_eq_gcd_ab 13 (largeModulus (modulus a))
  rw [(thirteen_coprime_largeModulus a ha13).gcd_eq_one] at hg
  refine ⟨-Nat.gcdB 13 (largeModulus (modulus a)), ?_⟩
  dsimp [inverseThirteen]
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hg
  linear_combination -hg

theorem three_mul_dvd_largeModulus (a : ℤ) :
    3 * a ∣ (largeModulus (modulus a) : ℤ) := by
  have hM : 3 * a ∣ (modulus a : ℤ) :=
    Int.natAbs_dvd.mp (dvd_refl (modulus a : ℤ))
  exact hM.trans (by
    dsimp [largeModulus, smallModulus]
    exact ⟨3 * (modulus a : ℤ), by ring⟩)

theorem reciprocalWeight_inverseThirteen (a : ℤ) (ha13 : (a : ZMod 13) ^ 4 = 3) :
    reciprocalWeight a (inverseThirteen a : O) = 1 := by
  apply reciprocalWeight_intCast_eq_one_of_inverse a (inverseThirteen a) 13
  simpa only [mul_comm] using
    (three_mul_dvd_largeModulus a).trans (inverseThirteen_spec a ha13)

/-- Coordinates of `c * (-1+3ζ₃)²`, with `13c = 1` modulo the exponent. -/
def eigenPoint (a : ℤ) : ℤ × ℤ := (-8 * inverseThirteen a, -15 * inverseThirteen a)

theorem eigenPoint_integerPoint (a : ℤ) :
    integerPoint (eigenPoint a) = (inverseThirteen a : O) * pi13 ^ 2 := by
  dsimp [integerPoint, eigenPoint, pi13]
  push_cast
  linear_combination -9 * (inverseThirteen a : O) * integerZeta_relation

theorem eigenPoint_norm (a : ℤ) (ha13 : (a : ZMod 13) ^ 4 = 3) :
    (integralNorm (eigenPoint a) : ZMod (largeModulus (modulus a))) = 1 := by
  have hc : (13 : ZMod (largeModulus (modulus a))) * inverseThirteen a = 1 := by
    apply sub_eq_zero.mp
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (largeModulus (modulus a))).mpr
      (inverseThirteen_spec a ha13)
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using he
  change (((-8 * inverseThirteen a) ^ 2 -
    (-8 * inverseThirteen a) * (-15 * inverseThirteen a) +
      (-15 * inverseThirteen a) ^ 2 : ℤ) : ZMod (largeModulus (modulus a))) = 1
  push_cast
  calc
    _ = ((13 : ZMod (largeModulus (modulus a))) * inverseThirteen a) ^ 2 := by ring
    _ = 1 := by rw [hc, one_pow]

theorem reciprocalWeight_eigenPoint (a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (ha13 : (a : ZMod 13) ^ 4 = 3) :
    reciprocalWeight a (integerPoint (eigenPoint a)) = Cell.complexZeta := by
  rw [eigenPoint_integerPoint, reciprocalWeight_mul,
    reciprocalWeight_inverseThirteen a ha13, one_mul, pow_two pi13, reciprocalWeight_mul,
    reciprocalWeight_pi13 a ha3 ha13]
  linear_combination Cell.complexZeta *
    (Cell.zeta_cube Cell.complexZeta Cell.complexZeta_relation)

theorem finiteWeight_eigenPoint (a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (ha13 : (a : ZMod 13) ^ 4 = 3) :
    finiteWeight a (((eigenPoint a).1 : ZMod (modulus a)),
      ((eigenPoint a).2 : ZMod (modulus a))) = Cell.complexZeta := by
  have ha : a ≠ 0 := by intro h; apply ha3; simp [h]
  change residueWeight (modulus a) (finiteWeight a) (eigenPoint a) = _
  rw [residueWeight_finiteWeight a ha]
  exact reciprocalWeight_eigenPoint a ha3 ha13

/-- The constructed datum has the exact nontrivial norm-one eigenweight
consumed by the finite Weil cusp-vanishing argument. -/
theorem datum_has_normOne_nontrivial (q : ℚ) (hq : q ≠ 0) (a : ℤ)
    (ha3 : ¬ (3 : ℤ) ∣ a) (t : ℚ) (ht : t ≠ 0) (hrep : q = (a : ℚ) * t ^ 3)
    (ha13 : (a : ZMod 13) ^ 4 = 3) :
    ∃ u : ℤ × ℤ,
      (integralNorm u : ZMod (largeModulus (datum q hq a ha3 t ht hrep).modulus)) = 1 ∧
      (datum q hq a ha3 t ht hrep).weight
        ((u.1 : ZMod (datum q hq a ha3 t ht hrep).modulus),
          (u.2 : ZMod (datum q hq a ha3 t ht hrep).modulus)) ≠ 1 := by
  refine ⟨eigenPoint a, eigenPoint_norm a ha13, ?_⟩
  intro h
  exact Cell.zeta_ne_one Cell.complexZeta Cell.complexZeta_relation
    ((finiteWeight_eigenPoint a ha3 ha13).symm.trans h)

end Langlands.EisensteinResidueEigenweight
