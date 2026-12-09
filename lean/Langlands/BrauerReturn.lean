import Langlands.CMTwistTrajectory
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Exact algebra and finite controls for the same-time cubic norm relation

The norm below is Mathlib's `Algebra.norm` in the actual free rank-three
algebra `AdjoinRoot (X³ - A)`.  Its multiplication matrix is derived from
Mathlib's power basis; it is not an imposed norm functional.  Irreducibility
is not assumed, so the algebra is not asserted to be a field.  A separate
cyclotomic product identity records the three linear factors explicitly.

The remaining results verify the rational return arithmetic and finite
terminating/residue controls.  There is no assertion about Brauer groups,
a cyclic algebra splitting, Siegel finiteness, or an infinite Collatz orbit.
-/

namespace Langlands.BrauerReturn

noncomputable section

open Polynomial
open scoped Matrix

section RationalAlgebra

variable {F : Type*} [Field F] [CharZero F]

/-- The first charge ratio at a single seam. -/
def chargeA (b : F) : F := b / (b + 2)

/-- The second charge ratio at that same seam. -/
def chargeB (b : F) : F := (2 * b + 9) / (3 * b - 1)

omit [CharZero F] in
theorem chargeA_denominator (b : F) (hd : b + 2 ≠ 0) :
    1 - 7 * chargeA b = -2 * (3 * b - 1) / (b + 2) := by
  unfold chargeA
  field_simp [hd]
  ring

/-- The same-time identity uses both original nonzero denominators. -/
theorem same_time_relation (b : F) (hd : b + 2 ≠ 0) (hz : 3 * b - 1 ≠ 0) :
    chargeB b = -9 * (1 - 5 * chargeA b / 9) / (1 - 7 * chargeA b) := by
  have hden : 1 - 7 * chargeA b ≠ 0 := by
    rw [chargeA_denominator b hd]
    exact div_ne_zero (mul_ne_zero (by norm_num) hz) hd
  unfold chargeB
  apply (div_eq_div_iff hz hden).mpr
  unfold chargeA
  field_simp [hd]
  ring

/-- The first ratio, expressed in the literal middle coordinate. -/
def middleA (x : F) : F := (x + 1) / (x + 5)

/-- The second ratio, expressed in the literal middle coordinate. -/
def middleB (x : F) : F := 2 * (x + 10) / (3 * x + 1)

theorem middleA_eq_chargeA (x : F) : middleA x = chargeA ((x + 1) / 2) := by
  unfold middleA chargeA
  rw [show (x + 1) / 2 + 2 = (x + 5) / 2 by ring]
  simp [div_div_div_cancel_right₀, show (2 : F) ≠ 0 by norm_num]

theorem middleB_eq_chargeB (x : F) : middleB x = chargeB ((x + 1) / 2) := by
  unfold middleB chargeB
  rw [show 2 * ((x + 1) / 2) + 9 = x + 10 by ring,
    show 3 * ((x + 1) / 2) - 1 = (3 * x + 1) / 2 by ring]
  by_cases hx : 3 * x + 1 = 0
  · simp [hx]
  · field_simp [hx]

/-- The middle-state return of an adjacent `110` block. -/
def returnMap (x : F) : F := (9 * x + 7) / 8

end RationalAlgebra

section CyclotomicProduct

variable {R : Type*} [CommRing R]

/-- The exact three-factor norm product, with every algebraic hypothesis shown. -/
theorem cubic_linear_product (ζ α s A : R) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hα : α ^ 3 = A) :
    (1 - s * α) * (1 - s * ζ * α) * (1 - s * ζ ^ 2 * α) = 1 - s ^ 3 * A := by
  linear_combination
    (-s * α + ζ * (s * α) ^ 2 - (ζ - 1) * (s * α) ^ 3) * hζ - s ^ 3 * hα

end CyclotomicProduct

section ActualNorm

variable {F : Type*} [Field F]

def cubicPolynomial (A : F) : F[X] := X ^ 3 - C A

theorem cubicPolynomial_monic (A : F) : (cubicPolynomial A).Monic :=
  monic_X_pow_sub_C A (by decide)

theorem cubicPolynomial_natDegree (A : F) : (cubicPolynomial A).natDegree = 3 :=
  natDegree_X_pow_sub_C A

/-- A genuine cubic algebra, allowing reducible and inseparable cubics. -/
abbrev CubicAlgebra (A : F) := AdjoinRoot (cubicPolynomial A)

def α (A : F) : CubicAlgebra A := AdjoinRoot.root (cubicPolynomial A)

def cubicBasis (A : F) : Module.Basis (Fin 3) F (CubicAlgebra A) :=
  (AdjoinRoot.powerBasis' (cubicPolynomial_monic A)).basis.reindex
    (finCongr (cubicPolynomial_natDegree A))

theorem cubicBasis_apply (A : F) (i : Fin 3) : cubicBasis A i = α A ^ i.val := by
  rw [cubicBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

def cubicPowerBasis (A : F) : PowerBasis F (CubicAlgebra A) where
  gen := α A
  dim := 3
  basis := cubicBasis A
  basis_eq_pow := cubicBasis_apply A

theorem cubicPowerBasis_minpolyGen (A : F) :
    (cubicPowerBasis A).minpolyGen = cubicPolynomial A := by
  rw [PowerBasis.minpolyGen_eq]
  change minpoly F (AdjoinRoot.root (cubicPolynomial A)) = cubicPolynomial A
  rw [AdjoinRoot.minpoly_root (cubicPolynomial_monic A).ne_zero]
  simp [(cubicPolynomial_monic A).leadingCoeff]

def cubicCompanion (A : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j =>
    if j.val + 1 = 3 then if i.val = 0 then A else 0
    else if i.val = j.val + 1 then 1 else 0

/-- The multiplication matrix is derived from the quotient power basis. -/
theorem leftMulMatrix_α (A : F) :
    Algebra.leftMulMatrix (cubicBasis A) (α A) = cubicCompanion A := by
  change Algebra.leftMulMatrix (cubicPowerBasis A).basis (cubicPowerBasis A).gen = _
  rw [PowerBasis.leftMulMatrix, cubicPowerBasis_minpolyGen]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cubicPowerBasis, cubicPolynomial, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, cubicCompanion, Matrix.of_apply]
  all_goals rfl

/-- The norm of `1 - s*α` in the actual cubic algebra.  When the cubic is
irreducible this is its field norm, with the same formula. -/
theorem norm_one_sub_mul_α (A s : F) :
    Algebra.norm F (1 - algebraMap F (CubicAlgebra A) s * α A) = 1 - s ^ 3 * A := by
  rw [← Algebra.smul_def, Algebra.norm_eq_matrix_det (cubicBasis A)]
  simp only [map_sub, map_one, map_smul, leftMulMatrix_α]
  rw [Matrix.det_fin_three]
  norm_num [Matrix.one_apply, Matrix.smul_apply, cubicCompanion,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

/-- The two norms produce the exact same-time charge ratio.  This is a
norm-value identity; it asserts no Brauer-group consequence. -/
theorem same_time_norm_values [CharZero F] (b s r : F)
    (hd : b + 2 ≠ 0) (hz : 3 * b - 1 ≠ 0)
    (hs : s ^ 3 = 5 / 9) (hr : r ^ 3 = 7) :
    chargeB b = -9 *
      Algebra.norm F (1 - algebraMap F (CubicAlgebra (chargeA b)) s * α (chargeA b)) /
      Algebra.norm F (1 - algebraMap F (CubicAlgebra (chargeA b)) r * α (chargeA b)) := by
  rw [norm_one_sub_mul_α, norm_one_sub_mul_α, hs, hr]
  convert same_time_relation b hd hz using 1
  ring

end ActualNorm

section RationalControls

theorem first_residue_value : middleB (-1 / 4 : ℚ) = 78 := by
  norm_num [middleB]

theorem returned_point : returnMap (-5 : ℚ) = -19 / 4 := by
  norm_num [returnMap]

theorem adjacent_residue_value : middleB (returnMap (-5 : ℚ)) = -42 / 53 := by
  norm_num [middleB, returnMap]

theorem residue_values_distinct :
    middleB (-1 / 4 : ℚ) ≠ middleB (returnMap (-5 : ℚ)) := by
  rw [first_residue_value, adjacent_residue_value]
  norm_num

set_option maxRecDepth 30000 in
/-- A finite terminating ordinary-shortcut control, using the existing map. -/
theorem terminating_control :
    (Langlands.CMTwistTrajectory.shortcut^[63]) 1132923 = 1 := by
  decide

end RationalControls

namespace Residue21787

theorem prime : Nat.Prime 21787 := by norm_num

instance : Fact (Nat.Prime 21787) := ⟨prime⟩

abbrev K := ZMod 21787

theorem five_div_nine : (5 : K) / 9 = 16946 := by
  apply (div_eq_iff (show (9 : K) ≠ 0 by decide)).mpr
  decide

set_option maxRecDepth 30000 in
theorem neg_fortyTwo_div_fiftyThree : (-42 : K) / 53 = 15209 := by
  apply (div_eq_iff (show (53 : K) ≠ 0 by decide)).mpr
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Kernel-evaluated powers of the two cubic constants and two residue values. -/
theorem cubic_residue_powers :
    (16946 : K) ^ 7262 = 1 ∧ (7 : K) ^ 7262 = 1 ∧
      (78 : K) ^ 7262 = 4435 ∧ (15209 : K) ^ 7262 = 17351 := by
  decide

theorem residues_nontrivial : (4435 : K) ≠ 1 ∧ (17351 : K) ≠ 1 := by decide

end Residue21787

end

end Langlands.BrauerReturn
