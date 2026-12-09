/-
Copyright (c) 2026 This project's contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Concrete primary-unit and finite cubic residue bindings to the literal
Eisenstein field and its actual Kummer character. No automorphy is assumed.
-/
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Primary
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Ideal
import Langlands.EisensteinCubicWeight

noncomputable section
open scoped Classical

namespace Langlands.EisensteinCubicReciprocity

open Langlands.RadicalField Langlands.EisensteinThetaSeries
open Langlands.DihedralThetaRealization

/-- The unique unit normalizing an Eisenstein integer prime to the prime at3. -/
def primaryUnit (x : EisensteinInteger) (hx : ¬ integerZeta - 1 ∣ x) : EisensteinIntegerˣ :=
  (baseZeta_primitive.existsUnique_isPrimaryEisenstein_unit_mul hx).exists.choose

theorem primaryUnit_spec (x : EisensteinInteger) (hx : ¬ integerZeta - 1 ∣ x) :
    TauCeti.IsPrimaryEisenstein ((primaryUnit x hx : EisensteinInteger) * x) :=
  (baseZeta_primitive.existsUnique_isPrimaryEisenstein_unit_mul hx).exists.choose_spec

theorem primaryUnit_eq_one {x : EisensteinInteger} (hx : ¬ integerZeta - 1 ∣ x)
    (hp : TauCeti.IsPrimaryEisenstein x) : primaryUnit x hx = 1 :=
  (baseZeta_primitive.existsUnique_isPrimaryEisenstein_unit_mul hx).unique
    (primaryUnit_spec x hx) (by simpa using hp)

/-- The normalizing unit depends only on the residue modulo3. -/
theorem primaryUnit_eq_of_congr_three {x y : EisensteinInteger}
    (hx : ¬ integerZeta - 1 ∣ x) (hy : ¬ integerZeta - 1 ∣ y)
    (hxy : (3 : EisensteinInteger) ∣ x - y) : primaryUnit x hx = primaryUnit y hy := by
  have hp : TauCeti.IsPrimaryEisenstein ((primaryUnit x hx : EisensteinInteger) * y) := by
    have h := primaryUnit_spec x hx
    unfold TauCeti.IsPrimaryEisenstein at h ⊢
    have hid : (primaryUnit x hx : EisensteinInteger) * y - 2 =
        ((primaryUnit x hx : EisensteinInteger) * x - 2) -
          (primaryUnit x hx : EisensteinInteger) * (x - y) := by ring
    rw [hid]
    exact dvd_sub h (dvd_mul_of_dvd_right hxy _)
  exact (baseZeta_primitive.existsUnique_isPrimaryEisenstein_unit_mul hy).unique
    hp (primaryUnit_spec y hy)

/-- The checked finite prime residue symbol equals the literal Kummer character
at every displayed actual Frobenius, with all bad-prime exclusions explicit. -/
theorem actual_character_eq_prime_residue_symbol
    (P : Ideal EisensteinInteger) [P.IsMaximal] (V : ValuationSubring M3)
    (σ : EisensteinGaloisGroup) (hF : IsResidueFrobenius P V σ)
    (a : ℤ) (ha : a ≠ 0) (haP : (a : EisensteinInteger) ∉ P)
    (h3P : (3 : EisensteinInteger) ∉ P) (hP : (Ideal.absNorm P).Coprime 3) :
    cubicCharacter (a : ℚ) (Int.cast_ne_zero.mpr ha) (Additive.ofMul σ) =
      ((Ideal.powerResidueSymbol P 3 (Ideal.Quotient.mk P (a : EisensteinInteger)) : K) : ℂ) := by
  have ha0 : Ideal.Quotient.mk P (a : EisensteinInteger) ≠ 0 :=
    fun h => haP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hNP : 1 ≤ Ideal.absNorm P := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    have hc := hP
    rw [h] at hc
    norm_num at hc
  obtain ⟨m, hm⟩ := NumberField.dvd_absNorm_sub_one hP
  have hN : Ideal.absNorm P = 3 * m + 1 := by omega
  have hmdiv : (Ideal.absNorm P - 1) / 3 = m := by omega
  let μ : EisensteinInteger :=
    Ideal.powerResidueSymbol P 3 (Ideal.Quotient.mk P (a : EisensteinInteger))
  have hμ : μ ^ 3 = 1 := Ideal.powerResidueSymbol_pow_eq_one hP ha0
  have hres : μ - (a : EisensteinInteger) ^ m ∈ P := by
    apply Ideal.Quotient.eq.mp
    have he := Ideal.mk_powerResidueSymbol hP ha0
    rw [hmdiv] at he
    simpa only [map_pow] using he
  change (rationalPhase (a : ℚ) (σ.restrictScalars ℚ) : ℂ) = ((μ : K) : ℂ)
  rw [Langlands.EisensteinCubicWeight.actual_frobenius_phase_eq_of_integral_residue
    P V σ hF a ha m hN haP h3P μ hμ hres]
  rfl

/-- Rational-cube transport keeps the same actual mode in the prime residue dictionary. -/
theorem actual_rational_character_eq_prime_residue_symbol
    (P : Ideal EisensteinInteger) [P.IsMaximal] (V : ValuationSubring M3)
    (σ : EisensteinGaloisGroup) (hF : IsResidueFrobenius P V σ)
    (q : ℚ) (hq : q ≠ 0) (a : ℤ) (ha : a ≠ 0) (t : ℚ) (ht : t ≠ 0)
    (hrep : q = (a : ℚ) * t ^ 3) (haP : (a : EisensteinInteger) ∉ P)
    (h3P : (3 : EisensteinInteger) ∉ P) (hP : (Ideal.absNorm P).Coprime 3) :
    cubicCharacter q hq (Additive.ofMul σ) =
      ((Ideal.powerResidueSymbol P 3 (Ideal.Quotient.mk P (a : EisensteinInteger)) : K) : ℂ) := by
  rw [cubicCharacter_eq_integer_representative q hq a ha t ht hrep]
  exact actual_character_eq_prime_residue_symbol P V σ hF a ha haP h3P hP

end Langlands.EisensteinCubicReciprocity
