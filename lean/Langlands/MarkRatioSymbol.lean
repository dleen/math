import Langlands.SeamBaseField
import Langlands.BrauerSpectrumSupport

/-! Transport from the exact global mark ratios, not just their rational
representatives after adjoining constants. Scaling the two generators by
cube roots gives an explicit algebra isomorphism before passage to classes. -/
noncomputable section
namespace Langlands.MarkRatioSymbol
open CubicSymbolAlgebra

variable {F : Type*} [Field F]

private def scaleHom (a b A B ζ s t : F) (hs : s^3*A = a) (ht : t^3*B = b) :
    Symbol a b ζ →ₐ[F] Symbol A B ζ :=
  lift _ _ _ (s • x A B ζ) (t • y A B ζ)
    (by rw [smul_pow, x_cube, ←hs, map_mul, Algebra.smul_def])
    (by rw [smul_pow, y_cube, ←ht, map_mul, Algebra.smul_def])
    (by simp only [smul_mul_assoc, mul_smul_comm, y_mul_x, smul_smul]; congr 1; ring)

def rescale (a b A B ζ s t : F) (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (hs : s^3*A = a) (ht : t^3*B = b) : Symbol a b ζ ≃ₐ[F] Symbol A B ζ := by
  have hsi : s⁻¹^3*a=A := by rw [←hs, ←mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hs0), one_mul]
  have hti : t⁻¹^3*b=B := by rw [←ht, ←mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht0), one_mul]
  apply AlgEquiv.ofAlgHom (scaleHom a b A B ζ s t hs ht) (scaleHom A B a b ζ s⁻¹ t⁻¹ hsi hti)
  · apply hom_ext <;> simp [scaleHom, smul_smul, hs0, ht0]
  · apply hom_ext <;> simp [scaleHom, smul_smul, hs0, ht0]

/-- A cube adjustment of the slots preserves the actual Brauer quotient. -/
theorem class_eq_of_equiv [CharZero F] (a b A B ζ : F) (ha : a≠0) (hb : b≠0)
    (hA : A≠0) (hB : B≠0) (hζ : ζ^2+ζ+1=0) (e : Symbol a b ζ ≃ₐ[F] Symbol A B ζ) :
    symbolClass a b ζ ha hb hζ = symbolClass A B ζ hA hB hζ := by
  apply Quotient.sound
  exact ⟨1,1,one_ne_zero,one_ne_zero,⟨e.mapMatrix⟩⟩

open SeamBaseField
open BrauerSpectrumSupport

variable (L : Type*) [Field L] [CharZero L] [Algebra F₀ L]

/-- The chosen generators of F₀ include the positive real cube root of 2. -/
def root2 : F₀ := ⟨RadicalField.rationalRadical 2,
  IntermediateField.subset_adjoin ℚ _ (by classical simp [SeamBaseField.generators])⟩

theorem root2_cube : root2^3=2 := by
  apply Subtype.ext
  change RadicalField.rationalRadical 2 ^ 3 = (2:ℂ)
  simpa using RadicalField.rationalRadical_cube 2

def adjustA : F₀ := root5^2 / root3^4
def adjustB : F₀ := root2 / root3^5

theorem adjustA_cube : adjustA^3 = (25: F₀)/81 := by
  rw [adjustA, div_pow, ←pow_mul, Nat.mul_comm 2 3, pow_mul, root5_cube,
    ←pow_mul, Nat.mul_comm 4 3, pow_mul, root3_cube]; norm_num

theorem adjustB_cube : adjustB^3 = (2:F₀)/243 := by
  rw [adjustB, div_pow, root2_cube, ←pow_mul, Nat.mul_comm 5 3, pow_mul, root3_cube]; norm_num

def firstRatio (x : ℚ) : L := ((markCube x 0 / markCube x 2 : ℚ) : L)
def secondRatio (y : ℚ) : L := ((markCube y 0 / markCube y 1 : ℚ) : L)

/-- The two seams can be different. The L-algebra of the actual two
global mark-ratio labels realizes exactly the delayed pairing of the charges. -/
def actualRatioEquiv (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Symbol (firstRatio L x) (secondRatio L y) (phase L) ≃ₐ[L]
      Symbol (BrauerReturn.middleA (x : L)) (BrauerReturn.middleB (y : L)) (phase L) := by
  have hd : x+5 ≠ 0 := by linarith
  have hc : x+10 ≠ 0 := by linarith
  have hb : y+1 ≠ 0 := by linarith
  have hA : (algebraMap F₀ L adjustA)^3 = (25:L)/81 := by
    rw [←map_pow, adjustA_cube, map_div₀, map_ofNat, map_ofNat]
  have hB : (algebraMap F₀ L adjustB)^3 = (2:L)/243 := by
    rw [←map_pow, adjustB_cube, map_div₀, map_ofNat, map_ofNat]
  apply rescale _ _ _ _ _ (algebraMap F₀ L adjustA) (algebraMap F₀ L adjustB)
  · intro he; rw [he, zero_pow (by decide)] at hA; norm_num at hA
  · intro he; rw [he, zero_pow (by decide)] at hB; norm_num at hB
  · rw [hA, firstRatio, mark_ratio_A x hd hc]; push_cast; rfl
  · rw [hB, secondRatio, mark_ratio_B y hb]; push_cast; rfl

end Langlands.MarkRatioSymbol
