/-
Copyright (c) 2026 The Langlands project. All rights reserved.
Released under Apache 2.0 license as described in licenses/BrauerGroup-LICENSE.

The quotient group construction adapts BrauerGroup/BrauerGroup.lean in
Whysoserioushah/BrauerGroup, commit cae7d35558aa7ab03424fcdb834cce6e389b8c15
(Yunzhou Xie and Jujian Zhang, Apache 2.0). The cited thesis version is
Whysoserioushah/BrauerGroup_new, zjj/thesis,
commit 7f5dd6ad95f4a4a871a5c3b6bca123190bf019ce.
This file uses Mathlib's own existing `BrauerGroup`, its existing setoid,
and its existing central-simple-algebra structure.
-/
import Langlands.BrauerGroupSourceTensor
import Langlands.CommonSlotIndependence
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.BrauerGroup.Defs
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MatrixAlgebra

/-!
# The tensor-product law on Mathlib's actual Brauer group

Multiplication is induced by tensor products, the scalar algebra is the
identity, and the opposite algebra is the inverse. We also give the full
three-torsion subgroup its canonical `ZMod 3` vector-space structure.

The proof separates six steps.

1. The attributed tensor-closure theorem gives the actual tensor a
   central-simple structure; it requires no dimension bound.
2. The Kronecker algebra equivalence makes matrix-stable equivalence
   compatible with tensor products, so multiplication descends to the
   existing quotient.
3. Simplicity makes the canonical action `A ⊗ Aᵐᵒᵖ → End A` injective.
   Equal finite dimensions make it an isomorphism, supplying the inverse
   law without Wedderburn or the cohomological Brauer correspondence.
4. The cube-one subgroup, in additive notation, is annihilated by three.
   Mathlib's canonical `zmodModule` therefore supplies its vector space.
5. The already-proved common-slot algebra isomorphism identifies literal
   tensor representatives with products of the actual group powers.
6. A zero linear relation is thus exactly a product relation with
   exponents `0,1,2`; the stated nonsplitting hypothesis excludes every
   nonzero coefficient vector.

The final theorem retains that nonsplitting hypothesis explicitly. The
generic product-to-linear-independence bridge works for every finite
index type, including the empty one. Characteristic zero is used only by
the existing cubic-symbol inputs, not by the group law or torsion module.
-/

namespace Langlands.BrauerGroupLaw

noncomputable section
universe u
variable {F : Type u} [Field F]
open scoped TensorProduct

/-- A class in Mathlib's existing matrix-stable quotient. -/
def classOf (A : CSA.{u, u} F) : BrauerGroup.{u, u} F := Quotient.mk _ A

/-- The actual tensor product, with its proved central-simple structure. -/
def tensorCSA (A B : CSA.{u, u} F) : CSA.{u, u} F where
  toAlgCat := AlgCat.of F (A ⊗[F] B)
  isCentral := BrauerGroupSource.tensorCentral F A B
  isSimple := BrauerGroupSource.tensorSimple F A B
  fin_dim := Module.Finite.tensorProduct F A B

/-- The scalar algebra represents the identity. -/
def fieldCSA : CSA.{u, u} F where
  toAlgCat := AlgCat.of F F

/-- The actual opposite algebra represents the inverse. -/
def opCSA (A : CSA.{u, u} F) : CSA.{u, u} F where
  toAlgCat := AlgCat.of F Aᵐᵒᵖ
  fin_dim := Module.Finite.equiv (MulOpposite.opLinearEquiv F : A ≃ₗ[F] Aᵐᵒᵖ)

theorem brauerEquivalent_of_algEquiv (A B : CSA.{u, u} F) (e : A ≃ₐ[F] B) :
    IsBrauerEquivalent A B :=
  ⟨1, 1, one_ne_zero, one_ne_zero, ⟨e.mapMatrix (m := Fin 1)⟩⟩

theorem class_eq_of_algEquiv {A B : CSA.{u, u} F} (e : A ≃ₐ[F] B) :
    classOf A = classOf B :=
  Quotient.sound (brauerEquivalent_of_algEquiv A B e)

private def matrixTensorEquiv (A B : CSA.{u, u} F) (n m : ℕ) :
    Matrix (Fin n) (Fin n) A ⊗[F] Matrix (Fin m) (Fin m) B ≃ₐ[F]
      Matrix (Fin (n * m)) (Fin (n * m)) (A ⊗[F] B) :=
  (Matrix.kroneckerTMulAlgEquiv (Fin n) (Fin m) F F A B).trans
    (Matrix.reindexAlgEquiv F (A ⊗[F] B) finProdFinEquiv)

theorem tensor_congr (A B C D : CSA.{u, u} F)
    (hAB : IsBrauerEquivalent A B) (hCD : IsBrauerEquivalent C D) :
    IsBrauerEquivalent (tensorCSA A C) (tensorCSA B D) := by
  obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := hAB
  obtain ⟨p, q, hp, hq, ⟨f⟩⟩ := hCD
  exact ⟨n * p, m * q, mul_ne_zero hn hp, mul_ne_zero hm hq,
    ⟨(matrixTensorEquiv A C n p).symm.trans
      ((Algebra.TensorProduct.congr e f).trans (matrixTensorEquiv B D m q))⟩⟩

instance instMul : Mul (BrauerGroup.{u, u} F) where
  mul := Quotient.lift₂ (fun A B ↦ classOf (tensorCSA A B)) (by
    intro A B C D hAC hBD
    exact Quotient.sound (tensor_congr A C B D hAC hBD))

instance instOne : One (BrauerGroup.{u, u} F) := ⟨classOf (fieldCSA (F := F))⟩

@[simp] theorem class_tensor (A B : CSA.{u, u} F) :
    classOf (tensorCSA A B) = classOf A * classOf B := rfl

@[simp] theorem class_field : classOf (fieldCSA (F := F)) = 1 := rfl

theorem op_congr (A B : CSA.{u, u} F) (h : IsBrauerEquivalent A B) :
    IsBrauerEquivalent (opCSA A) (opCSA B) := by
  obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := h
  exact ⟨n, m, hn, hm,
    ⟨AlgEquiv.mopMatrix.trans (e.op.trans AlgEquiv.mopMatrix.symm)⟩⟩

instance instInv : Inv (BrauerGroup.{u, u} F) where
  inv := Quotient.lift (fun A ↦ classOf (opCSA A)) (by
    intro A B h
    exact Quotient.sound (op_congr A B h))

@[simp] theorem class_op (A : CSA.{u, u} F) :
    classOf (opCSA A) = (classOf A)⁻¹ := rfl

private theorem brauer_mul_assoc (a b c : BrauerGroup.{u, u} F) :
    a * b * c = a * (b * c) := by
  induction a using Quotient.inductionOn with | h A =>
  induction b using Quotient.inductionOn with | h B =>
  induction c using Quotient.inductionOn with | h C =>
  exact class_eq_of_algEquiv (Algebra.TensorProduct.assoc F F F A B C)

private theorem brauer_one_mul (a : BrauerGroup.{u, u} F) : 1 * a = a := by
  induction a using Quotient.inductionOn with | h A =>
  exact class_eq_of_algEquiv (Algebra.TensorProduct.lid F A)

private theorem brauer_mul_one (a : BrauerGroup.{u, u} F) : a * 1 = a := by
  induction a using Quotient.inductionOn with | h A =>
  exact class_eq_of_algEquiv (Algebra.TensorProduct.rid F F A)

private theorem brauer_mul_comm (a b : BrauerGroup.{u, u} F) : a * b = b * a := by
  induction a using Quotient.inductionOn with | h A =>
  induction b using Quotient.inductionOn with | h B =>
  exact class_eq_of_algEquiv (Algebra.TensorProduct.comm F A B)

/-- The canonical left/right multiplication map is an isomorphism. -/
def tensorOpEndEquiv (A : CSA.{u, u} F) :
    A ⊗[F] Aᵐᵒᵖ ≃ₐ[F] Module.End F A := by
  letI : IsSimpleRing (A ⊗[F] Aᵐᵒᵖ) := BrauerGroupSource.tensorSimple F A Aᵐᵒᵖ
  have hinj : Function.Injective (AlgHom.mulLeftRight F A) :=
    (AlgHom.mulLeftRight F A).toRingHom.injective
  have hdim : Module.finrank F (A ⊗[F] Aᵐᵒᵖ) = Module.finrank F (Module.End F A) := by
    rw [Module.finrank_tensorProduct, Module.finrank_linearMap]
    rw [← (MulOpposite.opLinearEquiv F : A ≃ₗ[F] Aᵐᵒᵖ).finrank_eq]
  exact AlgEquiv.ofBijective (AlgHom.mulLeftRight F A)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (AlgHom.mulLeftRight F A).toLinearMap)).mp hinj⟩

/-- Every algebra tensored with its opposite is an actual scalar matrix algebra. -/
def tensorOpMatrixEquiv (A : CSA.{u, u} F) :
    A ⊗[F] Aᵐᵒᵖ ≃ₐ[F]
      Matrix (Fin (Module.finrank F A)) (Fin (Module.finrank F A)) F :=
  (tensorOpEndEquiv A).trans (LinearMap.toMatrixAlgEquiv (Module.finBasis F A))

private def matrixOneEquiv (A : Type u) [Ring A] [Algebra F A] :
    Matrix (Fin 1) (Fin 1) A ≃ₐ[F] A where
  toFun M := M 0 0
  invFun a := Matrix.diagonal fun _ ↦ a
  left_inv M := by ext i j; fin_cases i; fin_cases j; simp
  right_inv a := by simp
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' M N := rfl
  commutes' r := by simp [Matrix.algebraMap_matrix_apply]

private theorem tensor_op_equiv_field (A : CSA.{u, u} F) :
    IsBrauerEquivalent (tensorCSA A (opCSA A)) (fieldCSA (F := F)) := by
  refine ⟨1, Module.finrank F A, one_ne_zero,
    Nat.ne_of_gt (Module.finrank_pos (R := F) (M := A)), ?_⟩
  exact ⟨(matrixOneEquiv (F := F) _).trans (tensorOpMatrixEquiv A)⟩

private theorem brauer_inv_mul (a : BrauerGroup.{u, u} F) : a⁻¹ * a = 1 := by
  induction a using Quotient.inductionOn with | h A =>
  apply Quotient.sound
  exact (brauerEquivalent_of_algEquiv _ _ (Algebra.TensorProduct.comm F Aᵐᵒᵖ A)).trans
    (tensor_op_equiv_field A)

/-- Mathlib's existing bare quotient, equipped with its actual tensor-product law. -/
instance instCommGroup : CommGroup (BrauerGroup.{u, u} F) where
  mul_assoc := brauer_mul_assoc
  one_mul := brauer_one_mul
  mul_one := brauer_mul_one
  inv_mul_cancel := brauer_inv_mul
  mul_comm := brauer_mul_comm

/-- The full subgroup annihilated by cubing, inside the actual Brauer group. -/
def threeTorsionSubgroup (K : Type u) [Field K] : Subgroup (BrauerGroup.{u, u} K) where
  carrier := {x | x ^ 3 = 1}
  one_mem' := one_pow 3
  mul_mem' := by
    intro x y hx hy
    change (x * y) ^ 3 = 1
    rw [mul_pow, hx, hy, mul_one]
  inv_mem' := by
    intro x hx
    change x⁻¹ ^ 3 = 1
    rw [inv_pow, hx, inv_one]

/-- Additive notation for the full three-torsion subgroup. -/
abbrev ThreeTorsion (K : Type u) [Field K] := Additive (threeTorsionSubgroup K)

instance instThreeTorsionModule : Module (ZMod 3) (ThreeTorsion F) :=
  AddCommGroup.zmodModule (fun x ↦ by
    apply Subtype.ext
    exact x.property)

/-- Forget the torsion proof and additive notation. -/
def torsionVal (x : ThreeTorsion F) : BrauerGroup.{u, u} F := x.toMul.val

/-- View any cube-one Brauer class as a vector in the full three-torsion. -/
def ofCubeOne (a : BrauerGroup.{u, u} F) (ha : a ^ 3 = 1) : ThreeTorsion F :=
  Additive.ofMul ⟨a, ha⟩

@[simp] theorem torsionVal_ofCubeOne (a : BrauerGroup.{u, u} F) (ha : a ^ 3 = 1) :
    torsionVal (ofCubeOne a ha) = a := rfl

@[simp] theorem torsionVal_zero : torsionVal (0 : ThreeTorsion F) = 1 := rfl

@[simp] theorem torsionVal_add (x y : ThreeTorsion F) :
    torsionVal (x + y) = torsionVal x * torsionVal y := rfl

@[simp] theorem torsionVal_smul (c : ZMod 3) (x : ThreeTorsion F) :
    torsionVal (c • x) = torsionVal x ^ c.val := rfl

theorem torsionVal_sum {ι : Type*} (s : Finset ι) (v : ι → ThreeTorsion F) :
    torsionVal (∑ i ∈ s, v i) = ∏ i ∈ s, torsionVal (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi,
      torsionVal_add, ih]

/-- Product independence with exponents `0,1,2` is genuine linear independence
in the full three-torsion of Mathlib's Brauer group. -/
theorem linearIndependent_of_products {ι : Type*} [Fintype ι] (v : ι → ThreeTorsion F)
    (h : ∀ e : ι → Fin 3,
      (∏ i, torsionVal (v i) ^ (e i).val) = 1 → ∀ i, e i = 0) :
    LinearIndependent (ZMod 3) v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply h c
  have hv := congrArg torsionVal hc
  simpa only [torsionVal_sum, torsionVal_smul, torsionVal_zero, ZMod.val] using hv

section CubicSymbols

open CubicSymbolAlgebra CommonSlotBrauer CommonSlotIndependence

@[simp] theorem fieldClass_eq_one : CubicSymbolAlgebra.fieldClass F = (1 : BrauerGroup F) := rfl

variable [CharZero F]

/-- The explicit common-slot isomorphism is the multiplication law in the
full Brauer group, with no assumed bilinear symbol interface. -/
theorem symbolClass_mul (a b c ζ : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    symbolClass a b ζ ha hb hζ * symbolClass a c ζ ha hc hζ =
      symbolClass a (b * c) ζ ha (mul_ne_zero hb hc) hζ := by
  change classOf (tensorCSA (symbolCSA a b ζ ha hb hζ)
    (symbolCSA a c ζ ha hc hζ)) =
      classOf (symbolCSA a (b * c) ζ ha (mul_ne_zero hb hc) hζ)
  apply Quotient.sound
  exact ⟨1, 3, one_ne_zero, by decide,
    ⟨(matrixOneEquiv (F := F) _).trans
      (commonSlotMatrixEquiv a b c ζ ha hc hζ)⟩⟩

/-- The unit second slot is the scalar-field class. -/
theorem symbolClass_one (a ζ : F) (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    symbolClass a 1 ζ ha one_ne_zero hζ = 1 := by
  have e := secondSlotCubeEquiv a (1 : F) ζ ha one_ne_zero hζ
  rw [one_pow] at e
  exact symbolClass_eq_field_of_matrixEquiv a 1 ζ ha one_ne_zero hζ e

theorem symbolClass_pow (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (n : ℕ) :
    symbolClass a b ζ ha hb hζ ^ n =
      symbolClass a (b ^ n) ζ ha (pow_ne_zero n hb) hζ := by
  induction n with
  | zero => simpa only [pow_zero] using (symbolClass_one a ζ ha hζ).symm
  | succ n ih =>
      simpa only [pow_succ, ih] using
        symbolClass_mul a (b ^ n) b ζ ha (pow_ne_zero n hb) hb hζ

/-- The actual cubic symbol class is killed by three in the full group. -/
theorem symbolClass_cube (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : symbolClass a b ζ ha hb hζ ^ 3 = 1 := by
  rw [symbolClass_pow]
  exact symbolClass_eq_field_of_matrixEquiv a (b ^ 3) ζ ha (pow_ne_zero 3 hb) hζ
    (secondSlotCubeEquiv a b ζ ha hb hζ)

/-- A cubic symbol as a vector in the full three-torsion subgroup. -/
def symbolTorsion (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : ThreeTorsion F :=
  ofCubeOne (symbolClass a b ζ ha hb hζ) (symbolClass_cube a b ζ ha hb hζ)

@[simp] theorem torsionVal_symbolTorsion (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    torsionVal (symbolTorsion a b ζ ha hb hζ) = symbolClass a b ζ ha hb hζ := rfl

private theorem symbolClass_prod {ι : Type*} (s : Finset ι) (a ζ : F)
    (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : ι → F) (hb : ∀ i, b i ≠ 0) :
    (∏ i ∈ s, symbolClass a (b i) ζ ha (hb i) hζ) =
      symbolClass a (∏ i ∈ s, b i) ζ ha (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hb i)) hζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (symbolClass_one a ζ ha hζ).symm
  | @insert i s hi ih =>
      simpa only [Finset.prod_insert hi, ih] using
        symbolClass_mul a (b i) (∏ j ∈ s, b j) ζ ha (hb i)
          (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hb j)) hζ

theorem symbolClass_prod_powers (a ζ : F) (ha : a ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) {r : ℕ} (b : Fin r → F) (hb : ∀ i, b i ≠ 0)
    (e : Fin r → Fin 3) :
    (∏ i, symbolClass a (b i) ζ ha (hb i) hζ ^ (e i).val) =
      symbolClass a (coefficientProduct b e) ζ ha (coefficientProduct_ne_zero b hb e) hζ := by
  simp_rw [symbolClass_pow]
  exact symbolClass_prod Finset.univ a ζ ha hζ (fun i ↦ b i ^ (e i).val)
    (fun i ↦ pow_ne_zero _ (hb i))

/-- The literal zero/one/two-copy tensor representative is the product of
the corresponding full Brauer-group powers. -/
theorem coefficientTensor_class_eq_product (a ζ : F) (ha : a ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) {r : ℕ} (b : Fin r → F) (hb : ∀ i, b i ≠ 0)
    (e : Fin r → Fin 3) :
    classOf (coefficientTensorCSA a ζ ha hζ b hb e) =
      ∏ i, symbolClass a (b i) ζ ha (hb i) hζ ^ (e i).val :=
  (coefficientTensor_class_eq_symbolClass a ζ ha hζ b hb e).trans
    (symbolClass_prod_powers a ζ ha hζ b hb e).symm

/-- Nonsplitting of every nonzero common-product symbol implies genuine
`F₃`-linear independence in the full Brauer group's three-torsion. -/
theorem symbolClasses_linearIndependent_of_nonsplit_products
    (a ζ : F) (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {r : ℕ} (b : Fin r → F) (hb : ∀ i, b i ≠ 0)
    (nonsplit : ∀ e : Fin r → Fin 3, (∃ i, e i ≠ 0) →
      ¬ Nonempty (Symbol a (coefficientProduct b e) ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F)) :
    LinearIndependent (ZMod 3) (fun i ↦ symbolTorsion a (b i) ζ ha (hb i) hζ) := by
  apply linearIndependent_of_products
  intro e he
  apply coefficientTensorClasses_independent_of_nonsplit_products a ζ ha hζ b hb nonsplit e
  change classOf (coefficientTensorCSA a ζ ha hζ b hb e) = 1
  rw [coefficientTensor_class_eq_product]
  simpa only [torsionVal_symbolTorsion] using he

end CubicSymbols

end

end Langlands.BrauerGroupLaw
