import Langlands.EisensteinThetaSeries
import Mathlib.RingTheory.Norm.Defs

/-! Coordinates of the literal integer ring, using the cyclotomic integral
power basis. The coordinate norm is the algebra norm of the represented
element, and the six unit associates are precisely the norm-one shell. -/
noncomputable section
namespace Langlands.EisensteinIntegralBasis
open RadicalField EisensteinThetaSeries

def basis : Module.Basis (Fin 2) ℤ EisensteinInteger :=
  baseZeta_primitive.integralPowerBasis.basis.reindex
    (finCongr (by rw [IsPrimitiveRoot.integralPowerBasis_dim]; decide))

theorem basis_zero : basis 0 = 1 := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  exact pow_zero _

theorem basis_one : basis 1 = integerZeta := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  change baseZeta_primitive.integralPowerBasis.gen^1 = integerZeta
  rw [pow_one,IsPrimitiveRoot.integralPowerBasis_gen]; rfl

def coordinates (s : EisensteinInteger) : ℤ × ℤ := (basis.repr s 0,basis.repr s 1)

theorem integerPoint_coordinates (s : EisensteinInteger) : integerPoint (coordinates s) = s := by
  have h := basis.sum_repr s
  simpa [coordinates,integerPoint,Fin.sum_univ_two,basis_zero,basis_one,zsmul_eq_mul] using h

theorem coordinates_integerPoint (u : ℤ × ℤ) : coordinates (integerPoint u) = u := by
  have h : integerPoint u = u.1 • basis 0 + u.2 • basis 1 := by
    simp [integerPoint,basis_zero,basis_one,zsmul_eq_mul]
  rw [h]
  ext <;> simp only [coordinates,map_add,map_smul,Module.Basis.repr_self,
    Finsupp.add_apply,Finsupp.smul_apply] <;> norm_num

def pointEquiv : (ℤ × ℤ) ≃ EisensteinInteger :=
  ⟨integerPoint,coordinates,coordinates_integerPoint,integerPoint_coordinates⟩

theorem integerPoint_norm (z : ℤ × ℤ) :
    Algebra.norm ℤ (integerPoint z) = binaryNorm z := by
  rw [Algebra.norm_eq_matrix_det basis,Matrix.det_fin_two]
  have e0 : basis 0 = integerPoint (1,0) := by simp [basis_zero,integerPoint]
  have e1 : basis 1 = integerPoint (0,1) := by simp [basis_one,integerPoint]
  have prod (v : ℤ×ℤ) : coordinates (integerPoint z * integerPoint v) = coordinateMul z v := by
    rw [←integerPoint_mul,coordinates_integerPoint]
  have p0 := prod (1,0)
  have p1 := prod (0,1)
  simp only [Algebra.leftMulMatrix_eq_repr_mul]
  rw [e0,e1]
  rw [show basis.repr (integerPoint z * integerPoint (1,0)) 0 = _ from congrArg Prod.fst p0,
    show basis.repr (integerPoint z * integerPoint (1,0)) 1 = _ from congrArg Prod.snd p0,
    show basis.repr (integerPoint z * integerPoint (0,1)) 0 = _ from congrArg Prod.fst p1,
    show basis.repr (integerPoint z * integerPoint (0,1)) 1 = _ from congrArg Prod.snd p1]
  simp [coordinateMul,binaryNorm]; ring

theorem binaryNorm_mul (u v : ℤ×ℤ) :
    binaryNorm (coordinateMul u v) = binaryNorm u * binaryNorm v := by
  rw [←integerPoint_norm, integerPoint_mul, map_mul, integerPoint_norm, integerPoint_norm]

end Langlands.EisensteinIntegralBasis
