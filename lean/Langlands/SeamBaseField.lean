import Langlands.RadicalField
import Langlands.CubicNormSplit
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! The fixed constant field of the pairing theorem, inside the chosen complex
embedding. The norm argument is uniform in every extension of this field. -/

noncomputable section

namespace Langlands.SeamBaseField

open IntermediateField

def generators : Finset ℂ := by
  classical
  exact {Cell.complexZeta, RadicalField.rationalRadical 2,
    RadicalField.rationalRadical 3, RadicalField.rationalRadical 5,
    RadicalField.rationalRadical 7, RadicalField.rationalRadical 11}

/-- The literal field Q(ζ₃,∛2,∛3,∛5,∛7,∛11). -/
def base : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (generators : Set ℂ)

abbrev F₀ := ↥base

private theorem integral_radical (q : ℚ) : IsIntegral ℚ (RadicalField.rationalRadical q) := by
  apply IsIntegral.of_pow (n := 3) (by decide)
  rw [RadicalField.rationalRadical_cube]
  exact isIntegral_algebraMap

private theorem integral_zeta : IsIntegral ℚ Cell.complexZeta := by
  apply IsIntegral.of_pow (n := 3) (by decide)
  rw [Cell.zeta_cube _ Cell.complexZeta_relation]
  exact isIntegral_one

instance : FiniteDimensional ℚ F₀ := by
  classical
  apply IntermediateField.finiteDimensional_adjoin
  intro a ha
  simp [generators] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integral_zeta
  all_goals exact integral_radical _

private theorem mem_base {x : ℂ} (hx : x ∈ generators) : x ∈ base :=
  IntermediateField.subset_adjoin ℚ _ hx

def zeta : F₀ := ⟨Cell.complexZeta, mem_base (by classical simp [generators])⟩

def root3 : F₀ := ⟨RadicalField.rationalRadical 3, mem_base (by classical simp [generators])⟩
def root5 : F₀ := ⟨RadicalField.rationalRadical 5, mem_base (by classical simp [generators])⟩
def root7 : F₀ := ⟨RadicalField.rationalRadical 7, mem_base (by classical simp [generators])⟩

theorem zeta_eq : zeta^2 + zeta + 1 = 0 := by
  apply Subtype.ext
  exact Cell.complexZeta_relation

@[simp] theorem root3_cube : root3^3 = 3 := by
  apply Subtype.ext
  change RadicalField.rationalRadical 3 ^ 3 = (3 : ℂ)
  simpa using RadicalField.rationalRadical_cube 3

@[simp] theorem root5_cube : root5^3 = 5 := by
  apply Subtype.ext
  change RadicalField.rationalRadical 5 ^ 3 = (5 : ℂ)
  simpa using RadicalField.rationalRadical_cube 5

@[simp] theorem root7_cube : root7^3 = 7 := by
  apply Subtype.ext
  change RadicalField.rationalRadical 7 ^ 3 = (7 : ℂ)
  simpa using RadicalField.rationalRadical_cube 7

variable (L : Type*) [Field L] [CharZero L] [Algebra F₀ L]

def phase : L := algebraMap F₀ L zeta

theorem phase_relation : phase L^2 + phase L + 1 = 0 := by
  simpa [phase] using congrArg (algebraMap F₀ L) zeta_eq

theorem phase_primitive : IsPrimitiveRoot (phase L) 3 :=
  RadicalField.primitive_of_relation _ (phase_relation L)

omit [Algebra F₀ L] in
theorem charge_nonzero (n : ℕ) :
    BrauerReturn.middleA (n : L) ≠ 0 ∧ BrauerReturn.middleB (n : L) ≠ 0 := by
  have hn (k : ℕ) (hk : 0 < k) : (n : L) + k ≠ 0 := by
    rw [← Nat.cast_add]; exact_mod_cast (show n+k ≠ 0 by omega)
  have h3 : 3*(n:L)+1 ≠ 0 := by
    exact_mod_cast (show (3*n+1:ℕ) ≠ 0 by omega)
  constructor
  · exact div_ne_zero (by simpa using hn 1 (by decide)) (by simpa using hn 5 (by decide))
  · exact div_ne_zero (mul_ne_zero (by norm_num) (by simpa using hn 10 (by decide))) h3

/-- At every natural middle, the actual cyclic symbol is split over every
extension of the stated field. No admissibility or size threshold is needed. -/
def sameSiteSplit (n : ℕ) :
    CubicSymbolAlgebra.Symbol (BrauerReturn.middleA (n : L)) (BrauerReturn.middleB (n : L))
      (phase L) ≃ₐ[L] Matrix (Fin 3) (Fin 3) L := by
  have nat_ne (c : ℕ) (hc : 0 < c) : (n : L)+c ≠ 0 := by
    rw [←Nat.cast_add]; exact_mod_cast (show n+c ≠ 0 by omega)
  have h1 : (n:L)+1 ≠ 0 := by simpa using nat_ne 1 (by decide)
  have h5 : (n:L)+5 ≠ 0 := by simpa using nat_ne 5 (by decide)
  have h10 : (n:L)+10 ≠ 0 := by simpa using nat_ne 10 (by decide)
  have h3 : 3*(n:L)+1 ≠ 0 := by exact_mod_cast (show (3*n+1:ℕ) ≠ 0 by omega)
  rw [BrauerReturn.middleA_eq_chargeA, BrauerReturn.middleB_eq_chargeB]
  apply CubicNormSplit.same_time_equiv_of_roots _ _
    (algebraMap F₀ L root3) (algebraMap F₀ L root5) (algebraMap F₀ L root7)
  · exact div_ne_zero h1 (by norm_num)
  · rw [show ((n:L)+1)/2 + 2 = ((n:L)+5)/2 by ring]; exact div_ne_zero h5 (by norm_num)
  · rw [show 3*(((n:L)+1)/2)-1 = (3*(n:L)+1)/2 by ring]; exact div_ne_zero h3 (by norm_num)
  · rw [show 2*(((n:L)+1)/2)+9 = (n:L)+10 by ring]; exact h10
  · exact phase_relation L
  · rw [← map_pow, root3_cube]; exact map_ofNat (algebraMap F₀ L) 3
  · rw [← map_pow, root5_cube]; exact map_ofNat (algebraMap F₀ L) 5
  · rw [← map_pow, root7_cube]; exact map_ofNat (algebraMap F₀ L) 7

theorem sameSite_class (n : ℕ) :
    CubicSymbolAlgebra.symbolClass (BrauerReturn.middleA (n:L)) (BrauerReturn.middleB (n:L))
      (phase L) (charge_nonzero L n).1 (charge_nonzero L n).2 (phase_relation L) =
    CubicSymbolAlgebra.fieldClass L :=
  CubicSymbolAlgebra.symbolClass_eq_field_of_matrixEquiv _ _ _ _ _ _ (sameSiteSplit L n)

end Langlands.SeamBaseField
