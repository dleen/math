/-
Copyright (c) 2026 This project's contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Concrete binding to Langlands.RadicalField.K.  The imported reciprocity proof
is TauCetiProject/TauCeti 37c29af415b0e53426f94a3fd8d7de6849a984c4,
ported against the pinned Lean/Mathlib 4.33.1.  This file claims no theta
modularity and introduces no arithmetic input as an axiom.
-/
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.CubicReciprocity
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.ActualEisensteinPrimary

noncomputable section
open scoped Classical

namespace Langlands.EisensteinCubicReciprocity

open Langlands.RadicalField Langlands.EisensteinThetaSeries
open Langlands.DihedralThetaRealization

/-- Cubic reciprocity over the literal Eisenstein field already used by the
mark characters, for every signed composite integer prime to three. -/
theorem actual_cubic_reciprocity_integer {π : EisensteinInteger}
    (hπ : TauCeti.IsPrimaryEisenstein π) (hp : Prime π) {A : ℤ} (hA : ¬ (3 : ℤ) ∣ A) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3
        (Ideal.Quotient.mk _ (A : EisensteinInteger)) =
      Ideal.powerResidueSymbolIdeal (Ideal.span {(A : EisensteinInteger)}) 3
        (Ideal.Quotient.mk _ π) :=
  hπ.cubic_reciprocity_intCast hp hA


/-- The reciprocal finite residue recipe has the value of the same actual
rational cubic mode at every displayed good Frobenius. -/
theorem actual_character_eq_reciprocal_symbol
    (π : EisensteinInteger) (hπ : TauCeti.IsPrimaryEisenstein π) (hp : Prime π)
    (V : ValuationSubring M3) (σ : EisensteinGaloisGroup)
    (hF : IsResidueFrobenius (Ideal.span {π}) V σ)
    (q : ℚ) (hq : q ≠ 0) (a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (t : ℚ) (ht : t ≠ 0) (hrep : q = (a : ℚ) * t ^ 3)
    (haP : (a : EisensteinInteger) ∉ Ideal.span {π}) :
    cubicCharacter q hq (Additive.ofMul σ) =
      ((Ideal.powerResidueSymbolIdeal (Ideal.span {(a : EisensteinInteger)}) 3
        (Ideal.Quotient.mk _ π) : K) : ℂ) := by
  have : (Ideal.span {π}).IsMaximal :=
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal (by simpa using hp.ne_zero)
  have ha : a ≠ 0 := by
    intro h
    apply ha3
    simp [h]
  have hnorm : (Ideal.absNorm (Ideal.span {π})).Coprime 3 :=
    hπ.absNorm_span_singleton_coprime_three
  have h3P : (3 : EisensteinInteger) ∉ Ideal.span {π} :=
    Ideal.natCast_notMem_of_coprime_absNorm Ideal.IsPrime.ne_top' hnorm.symm
  rw [actual_rational_character_eq_prime_residue_symbol
    (Ideal.span {π}) V σ hF q hq a ha t ht hrep haP h3P hnorm]
  have he := actual_cubic_reciprocity_integer hπ hp ha3
  simp only [Ideal.powerResidueSymbolIdeal_of_isMaximal] at he
  exact congrArg (fun μ : EisensteinInteger => ((μ : K) : ℂ)) he

end Langlands.EisensteinCubicReciprocity
