import Langlands.SeamBaseField
import Langlands.CubicNonSplit
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Adjoin.Field

/-!
# The literal terminating example over the fixed constant field

The five specified complex cubic radicals and the Eisenstein generator all
have split minimal polynomials in `ℚ_[21787]`.  The finite-adjoin embedding
then supplies the exact local place needed by the norm obstruction.
-/

namespace Langlands.BrauerExample21787

noncomputable section

open Polynomial
open Langlands.BrauerReturn
open Langlands.SeamBaseField

private theorem radical_integral (q : ℚ) : IsIntegral ℚ (RadicalField.rationalRadical q) := by
  apply IsIntegral.of_pow (n := 3) (by decide)
  rw [RadicalField.rationalRadical_cube]
  exact isIntegral_algebraMap

private theorem zeta_integral : IsIntegral ℚ Cell.complexZeta := by
  apply IsIntegral.of_pow (n := 3) (by decide)
  rw [Cell.zeta_cube _ Cell.complexZeta_relation]
  exact isIntegral_one

/-- A chosen p-adic cube root and root of unity split the minimal polynomial
of the corresponding literal complex rational radical. -/
theorem radical_minpoly_splits (q : ℚ) (r ζ : ℚ_[21787])
    (hr : r ^ 3 = (q : ℚ_[21787])) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ((minpoly ℚ (RadicalField.rationalRadical q)).map
      (algebraMap ℚ ℚ_[21787])).Splits := by
  let f : ℚ[X] := X ^ 3 - C q
  have hfne : f ≠ 0 := (monic_X_pow_sub_C q (by decide)).ne_zero
  have hroot : aeval (RadicalField.rationalRadical q) f = 0 := by
    simp [f, RadicalField.rationalRadical_cube]
  have hs : (f.map (algebraMap ℚ ℚ_[21787])).Splits := by
    dsimp [f]
    have hcast : (algebraMap ℚ ℚ_[21787]) q = (q : ℚ_[21787]) := by
      simpa only [Rat.cast_id] using (map_ratCast (algebraMap ℚ ℚ_[21787]) q)
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hcast, ← hr]
    exact CubicNonSplit.cubic_splits_of_root r ζ hζ
  exact hs.of_dvd (map_ne_zero hfne)
    ((map_dvd_map' (algebraMap ℚ ℚ_[21787])).mpr (minpoly.dvd ℚ _ hroot))

/-- The literal complex Eisenstein generator also has split minimal
polynomial at the same prime. -/
theorem zeta_minpoly_splits (ζ : ℚ_[21787]) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ((minpoly ℚ Cell.complexZeta).map (algebraMap ℚ ℚ_[21787])).Splits := by
  let f : ℚ[X] := X ^ 2 + X + 1
  have hfne : f ≠ 0 := by
    have hm : f.Monic := by
      dsimp [f]
      monicity
      norm_num
    exact hm.ne_zero
  have hroot : aeval Cell.complexZeta f = 0 := by
    simpa [f] using Cell.complexZeta_relation
  have hs : (f.map (algebraMap ℚ ℚ_[21787])).Splits := by
    dsimp [f]
    simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] using
      CubicNonSplit.quadratic_splits_of_root ζ hζ
  exact hs.of_dvd (map_ne_zero hfne)
    ((map_dvd_map' (algebraMap ℚ ℚ_[21787])).mpr (minpoly.dvd ℚ _ hroot))

/-- The actual fixed field `F₀` embeds into `ℚ_[21787]`; the result retains
the concrete complex generators. -/
theorem exists_base_embedding : Nonempty (F₀ →ₐ[ℚ] ℚ_[21787]) := by
  classical
  obtain ⟨ζ, hζ⟩ := CubicNonSplit.exists_local_cubic_root_21787
  obtain ⟨r2, r3, r5, r7, r11, h2, h3, h5, h7, h11⟩ :=
    CubicNonSplit.constant_radicals_at_21787
  have hgens : ∀ x ∈ generators, IsIntegral ℚ x ∧
      ((minpoly ℚ x).map (algebraMap ℚ ℚ_[21787])).Splits := by
    intro x hx
    simp [generators] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨zeta_integral, zeta_minpoly_splits ζ hζ⟩
    · exact ⟨radical_integral 2, radical_minpoly_splits 2 r2 ζ h2 hζ⟩
    · exact ⟨radical_integral 3, radical_minpoly_splits 3 r3 ζ h3 hζ⟩
    · exact ⟨radical_integral 5, radical_minpoly_splits 5 r5 ζ h5 hζ⟩
    · exact ⟨radical_integral 7, radical_minpoly_splits 7 r7 ζ h7 hζ⟩
    · exact ⟨radical_integral 11, radical_minpoly_splits 11 r11 ζ h11 hζ⟩
  obtain ⟨e⟩ := Polynomial.lift_of_splits generators hgens
  have hadjoin : (IntermediateField.adjoin ℚ (generators : Set ℂ)).toSubalgebra =
      Algebra.adjoin ℚ (generators : Set ℂ) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x hx => (hgens x hx).1.isAlgebraic)
  rw [← hadjoin] at e
  exact ⟨e⟩

/-- The first literal charge is nonzero over the fixed field. -/
theorem first_charge_ne_zero : middleA (1699385 : F₀) ≠ 0 := by
  unfold middleA
  norm_num

/-- The later literal charge is nonzero over the fixed field. -/
theorem second_charge_ne_zero : middleB (1911809 : F₀) ≠ 0 := by
  unfold middleB
  norm_num

/-- The first site's own second charge is nonzero over the fixed field. -/
theorem first_site_second_charge_ne_zero : middleB (1699385 : F₀) ≠ 0 := by
  unfold middleB
  norm_num

/-- On the actual terminating two-seam control, the delayed common-slot
symbol is nontrivial in the Brauer quotient of the literal field `F₀`. -/
theorem terminating_control_class_ne_field :
    CubicSymbolAlgebra.symbolClass (middleA (1699385 : F₀))
      (middleB (1911809 : F₀)) zeta first_charge_ne_zero second_charge_ne_zero zeta_eq ≠
      CubicSymbolAlgebra.fieldClass F₀ := by
  obtain ⟨e⟩ := exists_base_embedding
  obtain ⟨u, hu, hres⟩ := CubicLocalObstruction.Residue21787.second_charge_integral_residue
  have hmapA : e (middleA (1699385 : F₀)) = middleA (1699385 : ℚ_[21787]) := by
    simp [middleA, map_div₀, map_ofNat]
  have hmapB : e (middleB (1911809 : F₀)) = middleB (1911809 : ℚ_[21787]) := by
    simp [middleB, map_div₀, map_ofNat]
  have hunit : e.toRingHom (middleB (1911809 : F₀)) = (u : ℚ_[21787]) :=
    hmapB.trans hu.symm
  have hval : (e.toRingHom (middleA (1699385 : F₀))).valuation = 1 := by
    change (e (middleA (1699385 : F₀))).valuation = 1
    rw [hmapA]
    exact CubicLocalObstruction.Residue21787.first_charge_valuation
  have hnoncube : ∀ c : ZMod 21787, c ^ 3 ≠ PadicInt.toZMod u := by
    intro c
    rw [hres]
    exact CubicLocalObstruction.Residue21787.seventyEight_noncube c
  exact CubicNonSplit.commonSlot_class_ne_field_of_local 21787 e.toRingHom
    (middleB (1911809 : F₀)) (middleA (1699385 : F₀)) zeta
    second_charge_ne_zero first_charge_ne_zero zeta_eq u hunit hnoncube hval

/-- One genuine terminating history has a split same-site symbol and a
nontrivial delayed symbol with the very same first slot, over literal `F₀`. -/
theorem terminating_control_same_site_and_delayed :
    CubicSymbolAlgebra.symbolClass (middleA (1699385 : F₀))
      (middleB (1699385 : F₀)) zeta first_charge_ne_zero
      first_site_second_charge_ne_zero zeta_eq = CubicSymbolAlgebra.fieldClass F₀ ∧
    CubicSymbolAlgebra.symbolClass (middleA (1699385 : F₀))
      (middleB (1911809 : F₀)) zeta first_charge_ne_zero
      second_charge_ne_zero zeta_eq ≠ CubicSymbolAlgebra.fieldClass F₀ := by
  constructor
  · simpa [phase] using (sameSite_class F₀ 1699385)
  · exact terminating_control_class_ne_field

end

end Langlands.BrauerExample21787
