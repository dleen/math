import Langlands.CubicSymbolAlgebra
import Langlands.CubicNormSplit
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Common-slot multiplication for the presented cubic symbols

The common-slot law is constructed by explicit mutually inverse algebra maps.
It does not assume a Brauer-group multiplication or a symbol pairing.
-/

namespace Langlands.CommonSlotBrauer

noncomputable section

open Langlands.CubicSymbolAlgebra
open scoped TensorProduct

variable {F : Type*} [Field F]

section GeneratorCommutation

variable {S : Type*} [Semiring S] [Algebra F S]

/-- Commutation with the two presented generators implies commutation with
every element. The proof uses the established nine-monomial spanning result. -/
theorem commute_of_generators {a b ζ : F} (f : Symbol a b ζ →ₐ[F] S) (z : S)
    (hx : Commute (f (x a b ζ)) z) (hy : Commute (f (y a b ζ)) z)
    (u : Symbol a b ζ) : Commute (f u) z := by
  have hu : u ∈ monomialSpan a b ζ := by rw [monomialSpan_eq_top]; trivial
  change u ∈ Submodule.span F (Set.range (monomial a b ζ)) at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hu
      simpa only [monomial, map_mul, map_pow] using
        (hx.pow_left i.val).mul_left (hy.pow_left j.val)
  | zero => simpa only [map_zero] using Commute.zero_left z
  | add u v _ _ hu hv => simpa only [map_add] using hu.add_left hv
  | smul r u _ hu => simpa only [map_smul] using hu.smul_left r

/-- Four generator commutations suffice for the tensor-product universal map. -/
theorem commute_ranges {a b c d ζ η : F}
    (f : Symbol a b ζ →ₐ[F] S) (g : Symbol c d η →ₐ[F] S)
    (hxx : Commute (f (x a b ζ)) (g (x c d η)))
    (hxy : Commute (f (x a b ζ)) (g (y c d η)))
    (hyx : Commute (f (y a b ζ)) (g (x c d η)))
    (hyy : Commute (f (y a b ζ)) (g (y c d η)))
    (u : Symbol a b ζ) (v : Symbol c d η) : Commute (f u) (g v) := by
  exact commute_of_generators f (g v)
    (commute_of_generators g (f (x a b ζ)) hxx.symm hxy.symm v).symm
    (commute_of_generators g (f (y a b ζ)) hyx.symm hyy.symm v).symm u

end GeneratorCommutation

section ElementaryIdentities

variable (a b ζ : F)

theorem y_mul_x_sq : y a b ζ * x a b ζ ^ 2 = ζ ^ 2 • (x a b ζ ^ 2 * y a b ζ) := by
  calc
    y a b ζ * x a b ζ ^ 2 = (y a b ζ * x a b ζ) * x a b ζ := by
      simp only [pow_two, mul_assoc]
    _ = ζ • (x a b ζ * (y a b ζ * x a b ζ)) := by
      nth_rw 1 [y_mul_x]
      simp only [smul_mul_assoc, mul_assoc]
    _ = ζ ^ 2 • (x a b ζ ^ 2 * y a b ζ) := by
      rw [y_mul_x, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_two, ← pow_two]

theorem y_sq_mul_x : y a b ζ ^ 2 * x a b ζ = ζ ^ 2 • (x a b ζ * y a b ζ ^ 2) := by
  calc
    y a b ζ ^ 2 * x a b ζ = y a b ζ * (y a b ζ * x a b ζ) := by
      simp only [pow_two, mul_assoc]
    _ = ζ • ((y a b ζ * x a b ζ) * y a b ζ) := by
      nth_rw 1 [y_mul_x]
      simp only [mul_smul_comm, mul_assoc]
    _ = ζ ^ 2 • (x a b ζ * y a b ζ ^ 2) := by
      rw [y_mul_x, smul_mul_assoc, smul_smul, mul_assoc, ← pow_two, ← pow_two]

theorem y_mul_xInv : y a b ζ * xInv a b ζ = ζ ^ 2 • (xInv a b ζ * y a b ζ) := by
  rw [xInv, mul_smul_comm, y_mul_x_sq, smul_comm, smul_mul_assoc]

theorem yInv_mul_x : yInv a b ζ * x a b ζ = ζ ^ 2 • (x a b ζ * yInv a b ζ) := by
  rw [yInv, smul_mul_assoc, y_sq_mul_x, smul_comm, mul_smul_comm]

theorem xInv_cube : xInv a b ζ ^ 3 = algebraMap F (Symbol a b ζ) a⁻¹ := by
  rw [xInv, smul_pow, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, x_cube,
    ← map_pow, Algebra.smul_def, ← map_mul]
  congr 1
  by_cases ha : a = 0
  · simp [ha]
  · field_simp

theorem yInv_cube : yInv a b ζ ^ 3 = algebraMap F (Symbol a b ζ) b⁻¹ := by
  rw [yInv, smul_pow, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, y_cube,
    ← map_pow, Algebra.smul_def, ← map_mul]
  congr 1
  by_cases hb : b = 0
  · simp [hb]
  · field_simp

end ElementaryIdentities

section TensorIdentities

variable {A B : Type*} [Ring A] [Ring B] [Algebra F A] [Algebra F B]

theorem algebraMap_tmul_algebraMap (u v : F) :
    (algebraMap F A u) ⊗ₜ[F] (algebraMap F B v) =
      algebraMap F (A ⊗[F] B) (u * v) := by
  simp only [Algebra.algebraMap_eq_smul_one]
  exact TensorProduct.smul_tmul_smul u v (1 : A) (1 : B)

theorem tmul_cube {u : A} {v : B} {s t : F}
    (hu : u ^ 3 = algebraMap F A s) (hv : v ^ 3 = algebraMap F B t) :
    (u ⊗ₜ[F] v) ^ 3 = algebraMap F (A ⊗[F] B) (s * t) := by
  rw [Algebra.TensorProduct.tmul_pow, hu, hv, algebraMap_tmul_algebraMap]

theorem tmul_one_cube {u : A} {s : F} (hu : u ^ 3 = algebraMap F A s) :
    (u ⊗ₜ[F] (1 : B)) ^ 3 = algebraMap F (A ⊗[F] B) s := by
  rw [Algebra.TensorProduct.tmul_pow, hu, one_pow, Algebra.TensorProduct.algebraMap_apply]

theorem one_tmul_cube {v : B} {s : F} (hv : v ^ 3 = algebraMap F B s) :
    ((1 : A) ⊗ₜ[F] v) ^ 3 = algebraMap F (A ⊗[F] B) s := by
  rw [Algebra.TensorProduct.tmul_pow, hv, one_pow, ← Algebra.TensorProduct.algebraMap_apply']

end TensorIdentities

section CommonSlot

variable (a b c ζ : F)

/-- The original tensor product, with common first slot. -/
abbrev Separated := Symbol a b ζ ⊗[F] Symbol a c ζ

/-- The product-slot symbol and the auxiliary split symbol. -/
abbrev Joined := Symbol a (b * c) ζ ⊗[F] Symbol 1 c ζ

def joinLeft (hc : c ≠ 0) : Symbol a b ζ →ₐ[F] Joined a b c ζ :=
  CubicSymbolAlgebra.lift a b ζ
    (x a (b * c) ζ ⊗ₜ[F] (1 : Symbol 1 c ζ))
    (y a (b * c) ζ ⊗ₜ[F] yInv 1 c ζ)
    (tmul_one_cube (x_cube a (b * c) ζ))
    (by simpa only [mul_inv_cancel_right₀ hc] using
      tmul_cube (y_cube a (b * c) ζ) (yInv_cube 1 c ζ))
    (by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, y_mul_x]
      exact (TensorProduct.smul_tmul' ζ _ _).symm)

def joinRight : Symbol a c ζ →ₐ[F] Joined a b c ζ :=
  CubicSymbolAlgebra.lift a c ζ
    (x a (b * c) ζ ⊗ₜ[F] x 1 c ζ)
    ((1 : Symbol a (b * c) ζ) ⊗ₜ[F] y 1 c ζ)
    (by simpa only [mul_one] using tmul_cube (x_cube a (b * c) ζ) (x_cube 1 c ζ))
    (one_tmul_cube (y_cube 1 c ζ))
    (by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, y_mul_x]
      rw [TensorProduct.tmul_smul])

def separateLeft : Symbol a (b * c) ζ →ₐ[F] Separated a b c ζ :=
  CubicSymbolAlgebra.lift a (b * c) ζ
    (x a b ζ ⊗ₜ[F] (1 : Symbol a c ζ))
    (y a b ζ ⊗ₜ[F] y a c ζ)
    (tmul_one_cube (x_cube a b ζ))
    (tmul_cube (y_cube a b ζ) (y_cube a c ζ))
    (by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, y_mul_x]
      exact (TensorProduct.smul_tmul' ζ _ _).symm)

def separateRight (ha : a ≠ 0) : Symbol 1 c ζ →ₐ[F] Separated a b c ζ :=
  CubicSymbolAlgebra.lift 1 c ζ
    (xInv a b ζ ⊗ₜ[F] x a c ζ)
    ((1 : Symbol a b ζ) ⊗ₜ[F] y a c ζ)
    (by simpa only [inv_mul_cancel₀ ha] using tmul_cube (xInv_cube a b ζ) (x_cube a c ζ))
    (one_tmul_cube (y_cube a c ζ))
    (by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, y_mul_x]
      rw [TensorProduct.tmul_smul])

theorem join_commute (hc : c ≠ 0) (hζ : ζ ^ 3 = 1)
    (u : Symbol a b ζ) (v : Symbol a c ζ) :
    Commute (joinLeft a b c ζ hc u) (joinRight a b c ζ v) := by
  refine commute_ranges (S := Joined a b c ζ)
    (joinLeft a b c ζ hc) (joinRight a b c ζ) ?_ ?_ ?_ ?_ u v
  · simp only [joinLeft, joinRight, lift_x, commute_iff_eq,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · simp only [joinLeft, joinRight, lift_x, lift_y, commute_iff_eq,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · simp only [joinLeft, joinRight, lift_x, lift_y, commute_iff_eq,
      Algebra.TensorProduct.tmul_mul_tmul, y_mul_x, yInv_mul_x]
    rw [TensorProduct.smul_tmul_smul, ← pow_succ', hζ, one_smul]
  · simp only [joinLeft, joinRight, lift_y, commute_iff_eq,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      yInv_mul_y 1 c ζ hc, y_mul_yInv 1 c ζ hc]

theorem separate_commute (ha : a ≠ 0) (hζ : ζ ^ 3 = 1)
    (u : Symbol a (b * c) ζ) (v : Symbol 1 c ζ) :
    Commute (separateLeft a b c ζ u) (separateRight a b c ζ ha v) := by
  refine commute_ranges (S := Separated a b c ζ)
    (separateLeft a b c ζ) (separateRight a b c ζ ha) ?_ ?_ ?_ ?_ u v
  · simp only [separateLeft, separateRight, lift_x, commute_iff_eq,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      x_mul_xInv a b ζ ha, xInv_mul_x a b ζ ha]
  · simp only [separateLeft, separateRight, lift_x, lift_y, commute_iff_eq,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · simp only [separateLeft, separateRight, lift_x, lift_y, commute_iff_eq,
      Algebra.TensorProduct.tmul_mul_tmul, y_mul_xInv, y_mul_x]
    rw [TensorProduct.smul_tmul_smul, ← pow_succ, hζ, one_smul]
  · simp only [separateLeft, separateRight, lift_y, commute_iff_eq,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Join the second slots and exhibit the split auxiliary factor. -/
def join (hc : c ≠ 0) (hζ : ζ ^ 3 = 1) : Separated a b c ζ →ₐ[F] Joined a b c ζ :=
  Algebra.TensorProduct.lift (joinLeft a b c ζ hc) (joinRight a b c ζ)
    (join_commute a b c ζ hc hζ)

/-- The inverse generator substitutions for common-slot multiplication. -/
def separate (ha : a ≠ 0) (hζ : ζ ^ 3 = 1) : Joined a b c ζ →ₐ[F] Separated a b c ζ :=
  Algebra.TensorProduct.lift (separateLeft a b c ζ) (separateRight a b c ζ ha)
    (separate_commute a b c ζ ha hζ)

@[simp] theorem joinLeft_xInv (hc : c ≠ 0) :
    joinLeft a b c ζ hc (xInv a b ζ) = xInv a (b * c) ζ ⊗ₜ[F] (1 : Symbol 1 c ζ) := by
  simp only [xInv, map_smul, map_pow, joinLeft]
  rw [lift_x (S := Joined a b c ζ), Algebra.TensorProduct.tmul_pow, one_pow]
  rfl

@[simp] theorem separateRight_yInv (ha : a ≠ 0) :
    separateRight a b c ζ ha (yInv 1 c ζ) =
      (1 : Symbol a b ζ) ⊗ₜ[F] yInv a c ζ := by
  simp only [yInv, map_smul, map_pow, separateRight, lift_y,
    Algebra.TensorProduct.tmul_pow, one_pow]
  exact (TensorProduct.tmul_smul c⁻¹ (1 : Symbol a b ζ) (y a c ζ ^ 2)).symm

theorem separate_join (ha : a ≠ 0) (hc : c ≠ 0) (hζ : ζ ^ 3 = 1) :
    (separate a b c ζ ha hζ).comp (join a b c ζ hc hζ) =
      AlgHom.id F (Separated a b c ζ) := by
  apply Algebra.TensorProduct.ext
  · apply hom_ext (S := Separated a b c ζ) (a := a) (b := b) (ζ := ζ)
    · simp [join, separate, joinLeft, separateLeft]
    · simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        join, separate, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
        joinLeft, lift_y, separateRight_yInv, separateLeft,
        Algebra.TensorProduct.tmul_mul_tmul, y_mul_yInv a c ζ hc,
        AlgHom.id_apply]
  · apply hom_ext (S := Separated a b c ζ) (a := a) (b := c) (ζ := ζ)
    · simp [join, separate, joinRight, separateLeft, separateRight,
        x_mul_xInv a b ζ ha]
    · simp [join, separate, joinRight, separateRight]

theorem join_separate (ha : a ≠ 0) (hc : c ≠ 0) (hζ : ζ ^ 3 = 1) :
    (join a b c ζ hc hζ).comp (separate a b c ζ ha hζ) =
      AlgHom.id F (Joined a b c ζ) := by
  apply Algebra.TensorProduct.ext
  · apply hom_ext (S := Joined a b c ζ) (a := a) (b := b * c) (ζ := ζ)
    · simp [join, separate, joinLeft, separateLeft]
    · simp [join, separate, separateLeft, joinLeft, joinRight,
        yInv_mul_y 1 c ζ hc]
  · apply hom_ext (S := Joined a b c ζ) (a := 1) (b := c) (ζ := ζ)
    · simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
        AlgHom.restrictScalars_apply, join, separate, Algebra.TensorProduct.lift_tmul,
        map_one, one_mul, separateRight, lift_x, joinLeft_xInv, joinRight,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, xInv_mul_x a (b * c) ζ ha,
        AlgHom.id_apply]
    · simp [join, separate, separateRight, joinRight]

/-- The common-first-slot law as an actual algebra isomorphism. Only the
parameters whose generator inverses occur must be nonzero. -/
def commonSlotEquiv (ha : a ≠ 0) (hc : c ≠ 0) (hζ : ζ ^ 3 = 1) :
    Separated a b c ζ ≃ₐ[F] Joined a b c ζ :=
  AlgEquiv.ofAlgHom (join a b c ζ hc hζ) (separate a b c ζ ha hζ)
    (join_separate a b c ζ ha hc hζ) (separate_join a b c ζ ha hc hζ)

/-- The auxiliary first-slot-one symbol is explicitly split. -/
def firstSlotOneEquiv [CharZero F] (hc : c ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Symbol 1 c ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F := by
  have e := CubicNormSplit.cubeEquiv (1 : F) c ζ one_ne_zero hc hζ
  rw [one_pow] at e
  exact e

/-- The actual matrix-stable common-slot law for cubic symbol algebras. -/
def commonSlotMatrixEquiv [CharZero F] (ha : a ≠ 0) (hc : c ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Separated a b c ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) (Symbol a (b * c) ζ) := by
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  exact (commonSlotEquiv a b c ζ ha hc hζ3).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : Symbol a (b * c) ζ ≃ₐ[F] _)
      (firstSlotOneEquiv c ζ hc hζ)).trans
        (matrixEquivTensor (Fin 3) F (Symbol a (b * c) ζ)).symm)

end CommonSlot

section Opposite

open MulOpposite

variable (a b ζ : F)

private theorem op_cube {A : Type*} [Ring A] [Algebra F A] {u : A} {s : F}
    (hu : u ^ 3 = algebraMap F A s) :
    op u ^ 3 = algebraMap F Aᵐᵒᵖ s := by
  rw [← op_pow, hu, MulOpposite.algebraMap_apply]

/-- Interchanging the two symbol slots reverses multiplication. -/
def swapHom : Symbol a b ζ →ₐ[F] (Symbol b a ζ)ᵐᵒᵖ :=
  CubicSymbolAlgebra.lift a b ζ (op (y b a ζ)) (op (x b a ζ))
    (op_cube (y_cube b a ζ)) (op_cube (x_cube b a ζ)) (by
      apply unop_injective
      simpa only [unop_mul, unop_op, unop_smul] using y_mul_x b a ζ)

@[simp] theorem swapHom_x : swapHom a b ζ (x a b ζ) = op (y b a ζ) := by
  simp [swapHom]

@[simp] theorem swapHom_y : swapHom a b ζ (y a b ζ) = op (x b a ζ) := by
  simp [swapHom]

theorem swapHom_twice (u : Symbol a b ζ) :
    unop (swapHom b a ζ (unop (swapHom a b ζ u))) = u := by
  have h : (AlgHom.opComm (swapHom b a ζ)).comp (swapHom a b ζ) =
      AlgHom.id F (Symbol a b ζ) := by
    apply hom_ext
    · simp [AlgHom.opComm]
    · simp [AlgHom.opComm]
  exact DFunLike.congr_fun h u

/-- The exact opposite-algebra isomorphism underlying skew-symmetry of
the cubic Brauer symbol. It needs neither primitive roots nor nonzero slots. -/
def swapEquiv : Symbol a b ζ ≃ₐ[F] (Symbol b a ζ)ᵐᵒᵖ where
  __ := swapHom a b ζ
  invFun z := unop (swapHom b a ζ (unop z))
  left_inv := swapHom_twice a b ζ
  right_inv z := unop_injective (swapHom_twice b a ζ (unop z))

/-- A splitting in the opposite slot order transports by the actual
opposite equivalence and matrix transpose. -/
def swapSplitEquiv (e : Symbol a b ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F) :
    Symbol b a ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F :=
  (swapEquiv b a ζ).trans
    (e.op.trans (Matrix.transposeAlgEquiv (R := F) (m := Fin 3) (α := F)).symm)

theorem split_swap_iff :
    Nonempty (Symbol a b ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F) ↔
      Nonempty (Symbol b a ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F) :=
  ⟨fun ⟨e⟩ => ⟨swapSplitEquiv a b ζ e⟩,
    fun ⟨e⟩ => ⟨swapSplitEquiv b a ζ e⟩⟩

/-- A nonzero cube in the second slot splits the symbol as well. -/
def secondSlotCubeEquiv [CharZero F] (a t ζ : F) (ha : a ≠ 0) (ht : t ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Symbol a (t ^ 3) ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F :=
  swapSplitEquiv (t ^ 3) a ζ (CubicNormSplit.cubeEquiv t a ζ ht ha hζ)

end Opposite

end

end Langlands.CommonSlotBrauer
