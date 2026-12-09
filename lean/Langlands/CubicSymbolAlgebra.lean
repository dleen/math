import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.BrauerGroup.Defs
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic

/-!
# The presented cubic symbol algebra

The algebra is the actual quotient of the free algebra on two generators by
the relations `x³ = a`, `y³ = b`, and `yx = ζ xy`. Its lifting property is
therefore available without assuming a symbol, a cup product, or a splitting
criterion as an axiom. For nonzero `a` and `b` in characteristic zero, with
`ζ² + ζ + 1 = 0`, the nine ordered monomials form a basis and the algebra is
central simple. Its class is constructed in Mathlib's Brauer quotient.

The proof exhibits a clock-and-companion representation over an algebraic
closure. Normalized conjugation by the two generators gives the
nine distinct eigenvalues `ζⁱ + 2ζʲ`; this proves both simplicity and
centrality. No cup-product or local-residue identification is asserted.
-/

namespace Langlands.CubicSymbolAlgebra

noncomputable section

variable {F : Type*} [Field F]

private def freeX : FreeAlgebra F Bool := FreeAlgebra.ι F false
private def freeY : FreeAlgebra F Bool := FreeAlgebra.ι F true

/-- The three relations defining the cubic symbol algebra. -/
inductive Relation (a b ζ : F) : FreeAlgebra F Bool → FreeAlgebra F Bool → Prop
  | cubeX : Relation a b ζ (freeX ^ 3) (algebraMap F (FreeAlgebra F Bool) a)
  | cubeY : Relation a b ζ (freeY ^ 3) (algebraMap F (FreeAlgebra F Bool) b)
  | commute : Relation a b ζ (freeY * freeX) (ζ • (freeX * freeY))

/-- The cubic symbol algebra, with its parameters and primitive root explicit. -/
abbrev Symbol (a b ζ : F) := RingQuot (Relation a b ζ)

def x (a b ζ : F) : Symbol a b ζ :=
  RingQuot.mkAlgHom F (Relation a b ζ) freeX

def y (a b ζ : F) : Symbol a b ζ :=
  RingQuot.mkAlgHom F (Relation a b ζ) freeY

theorem x_cube (a b ζ : F) : (x a b ζ) ^ 3 = algebraMap F (Symbol a b ζ) a := by
  simpa [x] using RingQuot.mkAlgHom_rel F (Relation.cubeX (a := a) (b := b) (ζ := ζ))

theorem y_cube (a b ζ : F) : (y a b ζ) ^ 3 = algebraMap F (Symbol a b ζ) b := by
  simpa [y] using RingQuot.mkAlgHom_rel F (Relation.cubeY (a := a) (b := b) (ζ := ζ))

theorem y_mul_x (a b ζ : F) : y a b ζ * x a b ζ = ζ • (x a b ζ * y a b ζ) := by
  simpa [x, y] using RingQuot.mkAlgHom_rel F (Relation.commute (a := a) (b := b) (ζ := ζ))

section Lift

variable {S : Type*} [Semiring S] [Algebra F S]

/-- The universal morphism from the presented algebra to any realization of
the same three relations. -/
def lift (a b ζ : F) (X Y : S)
    (hX : X ^ 3 = algebraMap F S a) (hY : Y ^ 3 = algebraMap F S b)
    (hYX : Y * X = ζ • (X * Y)) : Symbol a b ζ →ₐ[F] S :=
  RingQuot.liftAlgHom F ⟨FreeAlgebra.lift F (fun t : Bool => if t then Y else X), by
    intro p q h
    cases h with
    | cubeX => simpa [freeX] using hX
    | cubeY => simpa [freeY] using hY
    | commute => simpa [freeX, freeY] using hYX⟩

@[simp] theorem lift_x (a b ζ : F) (X Y : S)
    (hX : X ^ 3 = algebraMap F S a) (hY : Y ^ 3 = algebraMap F S b)
    (hYX : Y * X = ζ • (X * Y)) : lift a b ζ X Y hX hY hYX (x a b ζ) = X := by
  simp [lift, x, freeX]

@[simp] theorem lift_y (a b ζ : F) (X Y : S)
    (hX : X ^ 3 = algebraMap F S a) (hY : Y ^ 3 = algebraMap F S b)
    (hYX : Y * X = ζ • (X * Y)) : lift a b ζ X Y hX hY hYX (y a b ζ) = Y := by
  simp [lift, y, freeY]

/-- Morphisms out of the symbol algebra are determined by its two generators. -/
@[ext] theorem hom_ext {a b ζ : F} {f g : Symbol a b ζ →ₐ[F] S}
    (hx : f (x a b ζ) = g (x a b ζ))
    (hy : f (y a b ζ) = g (y a b ζ)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext t
  cases t
  · simpa [Function.comp_def, x, freeX] using hx
  · simpa [Function.comp_def, y, freeY] using hy

end Lift

section NormalForm

variable (a b ζ : F)

/-- The displayed inverse is valid when the first parameter is nonzero. -/
def xInv : Symbol a b ζ := a⁻¹ • x a b ζ ^ 2

/-- The displayed inverse is valid when the second parameter is nonzero. -/
def yInv : Symbol a b ζ := b⁻¹ • y a b ζ ^ 2

theorem xInv_mul_x (ha : a ≠ 0) : xInv a b ζ * x a b ζ = 1 := by
  rw [xInv, smul_mul_assoc, ← pow_succ, x_cube, Algebra.algebraMap_eq_smul_one,
    smul_smul, inv_mul_cancel₀ ha, one_smul]

theorem x_mul_xInv (ha : a ≠ 0) : x a b ζ * xInv a b ζ = 1 := by
  rw [xInv, mul_smul_comm, ← pow_succ', x_cube, Algebra.algebraMap_eq_smul_one,
    smul_smul, inv_mul_cancel₀ ha, one_smul]

theorem yInv_mul_y (hb : b ≠ 0) : yInv a b ζ * y a b ζ = 1 := by
  rw [yInv, smul_mul_assoc, ← pow_succ, y_cube, Algebra.algebraMap_eq_smul_one,
    smul_smul, inv_mul_cancel₀ hb, one_smul]

theorem y_mul_yInv (hb : b ≠ 0) : y a b ζ * yInv a b ζ = 1 := by
  rw [yInv, mul_smul_comm, ← pow_succ', y_cube, Algebra.algebraMap_eq_smul_one,
    smul_smul, inv_mul_cancel₀ hb, one_smul]

/-- The nine ordered monomials in the two generators. -/
def monomial (ij : Fin 3 × Fin 3) : Symbol a b ζ :=
  x a b ζ ^ ij.1.val * y a b ζ ^ ij.2.val

def monomialSpan : Submodule F (Symbol a b ζ) :=
  Submodule.span F (Set.range (monomial a b ζ))

theorem monomial_mem_span (i j : Fin 3) :
    monomial a b ζ (i, j) ∈ monomialSpan a b ζ :=
  Submodule.subset_span ⟨(i, j), rfl⟩

private theorem y_pow_mul_x (n : ℕ) :
    y a b ζ ^ n * x a b ζ = ζ ^ n • (x a b ζ * y a b ζ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        y a b ζ ^ (n + 1) * x a b ζ = y a b ζ * (y a b ζ ^ n * x a b ζ) := by
          rw [pow_succ']
          simp only [mul_assoc]
        _ = ζ ^ n • (y a b ζ * (x a b ζ * y a b ζ ^ n)) := by rw [ih, mul_smul_comm]
        _ = ζ ^ (n + 1) • (x a b ζ * y a b ζ ^ (n + 1)) := by
          rw [← mul_assoc, y_mul_x, smul_mul_assoc, smul_smul, pow_succ', pow_succ']
          rw [mul_comm (ζ ^ n) ζ, mul_assoc]

private theorem monomial_mul_x_mem (i j : Fin 3) :
    monomial a b ζ (i, j) * x a b ζ ∈ monomialSpan a b ζ := by
  have h := y_pow_mul_x a b ζ j.val
  change (x a b ζ ^ i.val * y a b ζ ^ j.val) * x a b ζ ∈ monomialSpan a b ζ
  rw [mul_assoc, h, mul_smul_comm, ← mul_assoc]
  fin_cases i
  · simpa [monomial] using (monomialSpan a b ζ).smul_mem (ζ ^ j.val)
      (monomial_mem_span a b ζ 1 j)
  · simpa [monomial, pow_two] using (monomialSpan a b ζ).smul_mem (ζ ^ j.val)
      (monomial_mem_span a b ζ 2 j)
  · have hh : x a b ζ ^ 2 * x a b ζ = algebraMap F (Symbol a b ζ) a := by
      rw [← pow_succ, x_cube]
    change ζ ^ j.val • ((x a b ζ ^ 2 * x a b ζ) * y a b ζ ^ j.val) ∈ _
    rw [hh, ← Algebra.smul_def]
    simpa [monomial] using (monomialSpan a b ζ).smul_mem (ζ ^ j.val)
      ((monomialSpan a b ζ).smul_mem a (monomial_mem_span a b ζ 0 j))

private theorem monomial_mul_y_mem (i j : Fin 3) :
    monomial a b ζ (i, j) * y a b ζ ∈ monomialSpan a b ζ := by
  change (x a b ζ ^ i.val * y a b ζ ^ j.val) * y a b ζ ∈ monomialSpan a b ζ
  rw [mul_assoc]
  fin_cases j
  · simpa [monomial] using monomial_mem_span a b ζ i 1
  · simpa [monomial, pow_two] using monomial_mem_span a b ζ i 2
  · have hh : y a b ζ ^ 2 * y a b ζ = algebraMap F (Symbol a b ζ) b := by
      rw [← pow_succ, y_cube]
    change x a b ζ ^ i.val * (y a b ζ ^ 2 * y a b ζ) ∈ _
    rw [hh, ← Algebra.commutes, ← Algebra.smul_def]
    simpa [monomial] using (monomialSpan a b ζ).smul_mem b (monomial_mem_span a b ζ i 0)

private theorem span_mul_x_mem {z : Symbol a b ζ} (hz : z ∈ monomialSpan a b ζ) :
    z * x a b ζ ∈ monomialSpan a b ζ := by
  have h : monomialSpan a b ζ ≤ (monomialSpan a b ζ).comap (LinearMap.mulRight F (x a b ζ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact monomial_mul_x_mem a b ζ i j
  exact h hz

private theorem span_mul_y_mem {z : Symbol a b ζ} (hz : z ∈ monomialSpan a b ζ) :
    z * y a b ζ ∈ monomialSpan a b ζ := by
  have h : monomialSpan a b ζ ≤ (monomialSpan a b ζ).comap (LinearMap.mulRight F (y a b ζ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact monomial_mul_y_mem a b ζ i j
  exact h hz

theorem monomialSpan_eq_top : monomialSpan a b ζ = ⊤ := by
  let q := RingQuot.mkAlgHom F (Relation a b ζ)
  have h (z : FreeAlgebra F Bool) : ∀ w ∈ monomialSpan a b ζ, w * q z ∈ monomialSpan a b ζ := by
    induction z using FreeAlgebra.induction with
    | grade0 c =>
        intro w hw
        simpa [Algebra.smul_def, Algebra.commutes] using (monomialSpan a b ζ).smul_mem c hw
    | grade1 t =>
        intro w hw
        cases t
        · exact span_mul_x_mem a b ζ hw
        · exact span_mul_y_mem a b ζ hw
    | mul p t hp ht =>
        intro w hw
        simpa [map_mul, mul_assoc] using ht (w * q p) (hp w hw)
    | add p t hp ht =>
        intro w hw
        simpa [map_add, mul_add] using (monomialSpan a b ζ).add_mem (hp w hw) (ht w hw)
  apply top_unique
  intro z hz
  obtain ⟨v, rfl⟩ := RingQuot.mkAlgHom_surjective F (Relation a b ζ) z
  have h1 : (1 : Symbol a b ζ) ∈ monomialSpan a b ζ := by
    simpa [monomial] using monomial_mem_span a b ζ 0 0
  simpa using h v 1 h1

instance : FiniteDimensional F (Symbol a b ζ) :=
  Module.Finite.of_fg_top <| by
    rw [← monomialSpan_eq_top a b ζ]
    exact Submodule.fg_span (Set.finite_range _)

/-- Every element of the presented symbol algebra is a linear combination of
the nine normal monomials, so its dimension is at most nine. -/
theorem finrank_le_nine : Module.finrank F (Symbol a b ζ) ≤ 9 := by
  simpa using (finrank_le_of_span_eq_top (R := F) (v := monomial a b ζ)
    (monomialSpan_eq_top a b ζ))

end NormalForm

section Spectral

open Module

variable [CharZero F]

private theorem zeta_int_linear (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p q : ℤ) (h : (p : F) + (q : F) * ζ = 0) : p = 0 ∧ q = 0 := by
  have hn : ((p ^ 2 - p * q + q ^ 2 : ℤ) : F) = 0 := by
    push_cast
    linear_combination (q : F) ^ 2 * hζ + ((p : F) - (q : F) - (q : F) * ζ) * h
  have hni : p ^ 2 - p * q + q ^ 2 = 0 := by exact_mod_cast hn
  have hp : p ^ 2 = 0 := by nlinarith [sq_nonneg (p - q), sq_nonneg p, sq_nonneg q]
  have hq : q ^ 2 = 0 := by nlinarith [sq_nonneg (p - q), sq_nonneg p, sq_nonneg q]
  exact ⟨eq_zero_of_pow_eq_zero hp, eq_zero_of_pow_eq_zero hq⟩

private def coeff (i : Fin 3) : ℤ × ℤ :=
  if i = 0 then (1, 0) else if i = 1 then (0, 1) else (-1, -1)

private def weight (ij : Fin 3 × Fin 3) : ℤ × ℤ :=
  ((coeff ij.1).1 + 2 * (coeff ij.2).1, (coeff ij.1).2 + 2 * (coeff ij.2).2)

private theorem weight_injective : Function.Injective weight := by decide

omit [CharZero F] in
private theorem weight_eq (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) (ij : Fin 3 × Fin 3) :
    ζ ^ ij.1.val + 2 * ζ ^ ij.2.val = (weight ij).1 + (weight ij).2 * ζ := by
  have hz : ζ ^ 2 = -ζ - 1 := by linear_combination hζ
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [weight, coeff, hz] <;> ring

private theorem eigenWeight_injective (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Function.Injective (fun ij : Fin 3 × Fin 3 => ζ ^ ij.1.val + 2 * ζ ^ ij.2.val) := by
  intro i j hij
  change ζ ^ i.1.val + 2 * ζ ^ i.2.val = ζ ^ j.1.val + 2 * ζ ^ j.2.val at hij
  rw [weight_eq ζ hζ i, weight_eq ζ hζ j] at hij
  have heq : (((weight i).1 - (weight j).1 : ℤ) : F) +
      (((weight i).2 - (weight j).2 : ℤ) : F) * ζ = 0 := by
    push_cast
    linear_combination hij
  have hc := zeta_int_linear ζ hζ ((weight i).1 - (weight j).1)
    ((weight i).2 - (weight j).2) heq
  apply weight_injective
  exact Prod.ext (sub_eq_zero.mp hc.1) (sub_eq_zero.mp hc.2)

variable {S : Type*} [Ring S] [Algebra F S]

omit [CharZero F] in
private theorem weyl_y_mul_x_pow (ζ : F) (X Y : S) (h : Y * X = ζ • (X * Y)) (n : ℕ) :
    Y * X ^ n = ζ ^ n • (X ^ n * Y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        Y * X ^ (n + 1) = (Y * X ^ n) * X := by rw [pow_succ, mul_assoc]
        _ = ζ ^ n • (X ^ n * (Y * X)) := by rw [ih, smul_mul_assoc, mul_assoc]
        _ = ζ ^ (n + 1) • (X ^ (n + 1) * Y) := by
          rw [h, mul_smul_comm, smul_smul, pow_succ, pow_succ, mul_assoc]

omit [CharZero F] in
private theorem weyl_y_pow_mul_x (ζ : F) (X Y : S) (h : Y * X = ζ • (X * Y)) (n : ℕ) :
    Y ^ n * X = ζ ^ n • (X * Y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        Y ^ (n + 1) * X = Y * (Y ^ n * X) := by rw [pow_succ', mul_assoc]
        _ = ζ ^ n • (Y * (X * Y ^ n)) := by rw [ih, mul_smul_comm]
        _ = ζ ^ (n + 1) • (X * Y ^ (n + 1)) := by
          rw [← mul_assoc, h, smul_mul_assoc, smul_smul, pow_succ', pow_succ']
          rw [mul_comm (ζ ^ n) ζ, mul_assoc]

omit [CharZero F] in
private theorem conjugateX (a ζ : F) (X Y : S) (ha : a ≠ 0)
    (hX : X ^ 3 = algebraMap F S a) (h : Y * X = ζ • (X * Y)) (i j : ℕ) :
    a⁻¹ • (X ^ 2 * (X ^ i * Y ^ j) * X) = ζ ^ j • (X ^ i * Y ^ j) := by
  have hcycle : X ^ 2 * X ^ i * X = algebraMap F S a * X ^ i := by
    rw [← pow_add, ← pow_succ]
    have hn : 2 + i + 1 = i + 3 := by omega
    rw [hn, pow_add, hX, ← Algebra.commutes]
  calc
    _ = a⁻¹ • ((X ^ 2 * X ^ i) * (Y ^ j * X)) := by simp only [mul_assoc]
    _ = a⁻¹ • (ζ ^ j • ((X ^ 2 * X ^ i * X) * Y ^ j)) := by
      rw [weyl_y_pow_mul_x ζ X Y h j, mul_smul_comm]
      simp only [mul_assoc]
    _ = a⁻¹ • (ζ ^ j • (a • (X ^ i * Y ^ j))) := by
      rw [hcycle, mul_assoc, ← Algebra.smul_def]
    _ = ζ ^ j • (X ^ i * Y ^ j) := by
      rw [smul_smul, smul_smul]
      congr 1
      field_simp

omit [CharZero F] in
private theorem conjugateY (b ζ : F) (X Y : S) (hb : b ≠ 0)
    (hY : Y ^ 3 = algebraMap F S b) (h : Y * X = ζ • (X * Y)) (i j : ℕ) :
    b⁻¹ • (Y * (X ^ i * Y ^ j) * Y ^ 2) = ζ ^ i • (X ^ i * Y ^ j) := by
  have hcycle : Y * (Y ^ j * Y ^ 2) = algebraMap F S b * Y ^ j := by
    calc
      _ = Y ^ (1 + j + 2) := by simp only [pow_add, pow_one, mul_assoc]
      _ = Y ^ (j + 3) := by congr 1; omega
      _ = Y ^ j * Y ^ 3 := by rw [pow_add]
      _ = algebraMap F S b * Y ^ j := by rw [hY, ← Algebra.commutes]
  calc
    _ = b⁻¹ • ((Y * X ^ i) * (Y ^ j * Y ^ 2)) := by simp only [mul_assoc]
    _ = b⁻¹ • (ζ ^ i • (X ^ i * (Y * (Y ^ j * Y ^ 2)))) := by
      rw [weyl_y_mul_x_pow ζ X Y h i, smul_mul_assoc]
      simp only [mul_assoc]
    _ = b⁻¹ • (ζ ^ i • (b • (X ^ i * Y ^ j))) := by
      rw [hcycle, ← mul_assoc, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
    _ = ζ ^ i • (X ^ i * Y ^ j) := by
      rw [smul_smul, smul_smul]
      congr 1
      field_simp

private def conjugationOperator (a b : F) (X Y : S) : Module.End F S :=
  b⁻¹ • ((LinearMap.mulRight F (Y ^ 2)).comp (LinearMap.mulLeft F Y)) +
    (2 : F) • (a⁻¹ • ((LinearMap.mulRight F X).comp (LinearMap.mulLeft F (X ^ 2))))

omit [CharZero F] in
private theorem conjugation_eigen (a b ζ : F) (X Y : S) (ha : a ≠ 0) (hb : b ≠ 0)
    (hX : X ^ 3 = algebraMap F S a) (hY : Y ^ 3 = algebraMap F S b)
    (h : Y * X = ζ • (X * Y)) (ij : Fin 3 × Fin 3) :
    conjugationOperator a b X Y (X ^ ij.1.val * Y ^ ij.2.val) =
      (ζ ^ ij.1.val + 2 * ζ ^ ij.2.val) • (X ^ ij.1.val * Y ^ ij.2.val) := by
  simp only [conjugationOperator, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  rw [conjugateY b ζ X Y hb hY h, conjugateX a ζ X Y ha hX h, smul_smul, ← add_smul]

private theorem weyl_linearIndependent [Nontrivial S] (a b ζ : F) (X Y : S)
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hX : X ^ 3 = algebraMap F S a) (hY : Y ^ 3 = algebraMap F S b)
    (h : Y * X = ζ • (X * Y)) :
    LinearIndependent F (fun ij : Fin 3 × Fin 3 => X ^ ij.1.val * Y ^ ij.2.val) := by
  have hux : IsUnit X := (isUnit_pow_iff (by decide : (3 : ℕ) ≠ 0)).mp <| by
    rw [hX]
    exact (isUnit_iff_ne_zero.mpr ha).map (algebraMap F S)
  have huy : IsUnit Y := (isUnit_pow_iff (by decide : (3 : ℕ) ≠ 0)).mp <| by
    rw [hY]
    exact (isUnit_iff_ne_zero.mpr hb).map (algebraMap F S)
  apply (conjugationOperator a b X Y).eigenvectors_linearIndependent'
    (fun ij : Fin 3 × Fin 3 => ζ ^ ij.1.val + 2 * ζ ^ ij.2.val)
    (eigenWeight_injective ζ hζ)
  intro ij
  refine ⟨Module.End.mem_eigenspace_iff.mpr (conjugation_eigen a b ζ X Y ha hb hX hY h ij), ?_⟩
  exact ((hux.pow _).mul (huy.pow _)).ne_zero


set_option backward.isDefEq.respectTransparency false in
private theorem symbol_simple_of_nontrivial (a b ζ : F) [Nontrivial (Symbol a b ζ)]
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsSimpleRing (Symbol a b ζ) := by
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases hI : I = ⊤
  · exact Or.inr hI
  · left
    let Q := I.ringCon.Quotient
    have : Nontrivial Q := by
      apply not_subsingleton_iff_nontrivial.mp
      intro hs
      have h1 : (1 : Q) = 0 := hs.elim _ _
      have hm : (1 : Symbol a b ζ) ∈ I := (I.mem_iff 1).2 (Quotient.eq'.1 h1)
      exact hI (I.one_mem_iff.mp hm)
    let : AddCommGroup Q := (inferInstance : Ring Q).toAddCommGroup
    let : AddCommMonoid Q := (inferInstance : Ring Q).toAddCommMonoid
    let q : Symbol a b ζ →ₐ[F] Q := I.ringCon.mkₐ F
    have hX : q (x a b ζ) ^ 3 = algebraMap F Q a := by
      rw [← map_pow, x_cube, q.commutes]
    have hY : q (y a b ζ) ^ 3 = algebraMap F Q b := by
      rw [← map_pow, y_cube, q.commutes]
    have hYX : q (y a b ζ) * q (x a b ζ) =
        ζ • (q (x a b ζ) * q (y a b ζ)) := by
      rw [← map_mul, y_mul_x, map_smul, map_mul]
    have hli := weyl_linearIndependent a b ζ (q (x a b ζ)) (q (y a b ζ)) ha hb hζ hX hY hYX
    have hli' : LinearIndependent F (q.toLinearMap ∘ monomial a b ζ) := by
      convert hli using 1
      funext ij
      simp [monomial]
    have hi : Function.Injective q.toLinearMap :=
      LinearMap.injective_of_linearIndependent (monomialSpan_eq_top a b ζ) hli'
    rw [← TwoSidedIdeal.ker_ringCon_mk' I]
    exact (TwoSidedIdeal.ker_eq_bot _).2 hi

omit [CharZero F] in
private theorem conjugation_fixed (a b : F) (X Y z : S) (ha : a ≠ 0) (hb : b ≠ 0)
    (hX : X ^ 3 = algebraMap F S a) (hY : Y ^ 3 = algebraMap F S b)
    (hzX : X * z = z * X) (hzY : Y * z = z * Y) :
    conjugationOperator a b X Y z = (3 : F) • z := by
  have hx : a⁻¹ • (X ^ 2 * z * X) = z := by
    have hh : X ^ 2 * z * X = algebraMap F S a * z := by
      calc
        _ = X ^ 2 * (z * X) := by rw [mul_assoc]
        _ = X ^ 2 * (X * z) := by rw [← hzX]
        _ = X ^ 3 * z := by simp [pow_succ, mul_assoc]
        _ = _ := by rw [hX]
    rw [hh, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hy : b⁻¹ • (Y * z * Y ^ 2) = z := by
    have hc : Commute z Y := hzY.symm
    have hh : Y * z * Y ^ 2 = algebraMap F S b * z := by
      calc
        _ = Y * (z * Y ^ 2) := by rw [mul_assoc]
        _ = Y * (Y ^ 2 * z) := by rw [(hc.pow_right 2).eq]
        _ = Y ^ 3 * z := by simp [pow_succ, mul_assoc]
        _ = _ := by rw [hY]
    rw [hh, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hb, one_smul]
  simp only [conjugationOperator, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hx, hy]
  calc
    z + (2 : F) • z = (1 : F) • z + (2 : F) • z := by simp
    _ = (3 : F) • z := by rw [← add_smul]; norm_num

private theorem weyl_central [Nontrivial S] (a b ζ : F) (X Y : S)
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hX : X ^ 3 = algebraMap F S a) (hY : Y ^ 3 = algebraMap F S b)
    (h : Y * X = ζ • (X * Y))
    (hspan : Submodule.span F (Set.range (fun ij : Fin 3 × Fin 3 =>
      X ^ ij.1.val * Y ^ ij.2.val)) = ⊤) : Algebra.IsCentral F S := by
  let v : Fin 3 × Fin 3 → S := fun ij => X ^ ij.1.val * Y ^ ij.2.val
  have hli : LinearIndependent F v := weyl_linearIndependent a b ζ X Y ha hb hζ hX hY h
  let basis : Basis (Fin 3 × Fin 3) F S := Basis.mk hli (by rw [hspan])
  let μ : Fin 3 × Fin 3 → F := fun ij => ζ ^ ij.1.val + 2 * ζ ^ ij.2.val
  let T := conjugationOperator a b X Y
  have heig (ij : Fin 3 × Fin 3) : T (basis ij) = μ ij • basis ij := by
    simpa only [T, basis, Basis.mk_apply, v, μ] using
      conjugation_eigen a b ζ X Y ha hb hX hY h ij
  have hcoord (ij : Fin 3 × Fin 3) :
      (basis.coord ij).comp T = μ ij • basis.coord ij := by
    apply basis.ext
    intro k
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, heig, map_smul, smul_eq_mul]
    by_cases hk : k = ij
    · subst k; rfl
    · have hz : basis.coord ij (basis k) = 0 := by simp [Basis.coord_apply, hk]
      rw [hz]
      simp
  refine ⟨?_⟩
  intro z hz
  have hzX : X * z = z * X := Subalgebra.mem_center_iff.mp hz X
  have hzY : Y * z = z * Y := Subalgebra.mem_center_iff.mp hz Y
  have htz : T z = (3 : F) • z := conjugation_fixed a b X Y z ha hb hX hY hzX hzY
  have hc0 (ij : Fin 3 × Fin 3) (hij : ij ≠ (0, 0)) : basis.coord ij z = 0 := by
    have hne : μ ij ≠ 3 := by
      intro he
      have h0 : μ (0, 0) = 3 := by norm_num [μ]
      apply hij
      apply eigenWeight_injective ζ hζ
      exact he.trans h0.symm
    have hh := LinearMap.congr_fun (hcoord ij) z
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, htz, map_smul, smul_eq_mul] at hh
    have hp : (μ ij - 3) * basis.coord ij z = 0 := by linear_combination -hh
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
  have hb0 : basis (0, 0) = (1 : S) := by simp [basis, v]
  have hz_eq : z = basis.coord (0, 0) z • (1 : S) := by
    apply basis.repr.injective
    ext ij
    rw [← hb0, map_smul, basis.repr_self]
    by_cases hi : ij = (0, 0)
    · subst ij; simp [Basis.coord_apply]
    · have hc := hc0 ij hi
      change basis.repr z ij = 0 at hc
      simp [hi, hc]
  apply Algebra.mem_bot.mpr
  refine ⟨basis.coord (0, 0) z, ?_⟩
  simpa [Algebra.algebraMap_eq_smul_one] using hz_eq.symm

end Spectral

section Realization

open scoped Matrix

private abbrev Mat (R : Type*) := Matrix (Fin 3) (Fin 3) R
private def companion (a : F) : Mat F := !![0, 0, a; 1, 0, 0; 0, 1, 0]
private def clock (ζ : F) : Mat F := !![1, 0, 0; 0, ζ, 0; 0, 0, ζ ^ 2]

private theorem companion_cube (a : F) : companion a ^ 3 = a • (1 : Mat F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [companion, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem zeta_cube (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  linear_combination (ζ - 1) * hζ

/-- In characteristic zero the displayed quadratic hypothesis makes `ζ` a
primitive third root, as required by the usual symbol convention. -/
theorem primitiveRoot_three [CharZero F] (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsPrimitiveRoot ζ 3 := by
  apply IsPrimitiveRoot.mk_of_lt ζ (by decide) (zeta_cube ζ hζ)
  intro n hn hn3
  have hn12 : n = 1 ∨ n = 2 := by omega
  rcases hn12 with rfl | rfl
  · have hne : ζ ≠ 1 := by
      intro hz
      rw [hz] at hζ
      norm_num at hζ
    simpa using hne
  · have hne : ζ ^ 2 ≠ 1 := by
      intro hz
      have hh := hζ
      rw [hz] at hh
      have hζ' : ζ = -2 := by linear_combination hh
      rw [hζ'] at hz
      norm_num at hz
    simpa using hne

private theorem clock_cube (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    clock ζ ^ 3 = (1 : Mat F) := by
  have h3 := zeta_cube ζ hζ
  have h6 : ζ ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, h3, one_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clock, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [h3, h6]

private theorem clock_companion (a ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    clock ζ * companion a = ζ • (companion a * clock ζ) := by
  have h3 := zeta_cube ζ hζ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clock, companion, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring_nf
  all_goals simp [h3]

/-- The presentation is nontrivial even if either slot is zero or a cube. -/
theorem symbol_nontrivial (a b ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Nontrivial (Symbol a b ζ) := by
  let E := AlgebraicClosure F
  let c : F →+* E := algebraMap F E
  obtain ⟨β, hβ⟩ : ∃ β : E, β ^ 3 = c b := IsAlgClosed.exists_pow_nat_eq (c b) (by decide)
  have hζE : (c ζ) ^ 2 + c ζ + 1 = 0 := by
    simpa using congrArg c hζ
  let X : Mat E := companion (c a)
  let Y : Mat E := β • clock (c ζ)
  have hX : X ^ 3 = algebraMap F (Mat E) a := by
    rw [show X ^ 3 = c a • (1 : Mat E) from companion_cube (c a)]
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.smul_apply, Matrix.one_apply, c]
  have hY : Y ^ 3 = algebraMap F (Mat E) b := by
    dsimp [Y]
    rw [smul_pow, clock_cube (c ζ) hζE, hβ]
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.smul_apply, Matrix.one_apply, c]
  have hYX : Y * X = ζ • (X * Y) := by
    dsimp [X, Y]
    rw [smul_mul_assoc, clock_companion (c a) (c ζ) hζE, mul_smul_comm]
    change β • ((algebraMap F E ζ) • _) = ζ • (β • _)
    rw [IsScalarTower.algebraMap_smul, smul_comm]
  let rep := lift a b ζ X Y hX hY hYX
  apply nontrivial_of_ne (0 : Symbol a b ζ) 1
  intro h
  have hh := congrArg rep h
  simp only [map_zero, map_one] at hh
  exact zero_ne_one hh

end Realization

section GlobalSimple

variable [CharZero F]

/-- For nonzero parameters, the actual presented cubic symbol algebra is simple. -/
theorem symbol_isSimple (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : IsSimpleRing (Symbol a b ζ) := by
  have : Nontrivial (Symbol a b ζ) := symbol_nontrivial a b ζ hζ
  exact symbol_simple_of_nontrivial a b ζ ha hb hζ

set_option backward.isDefEq.respectTransparency false in
/-- The nine ordered monomials are linearly independent. -/
theorem monomial_linearIndependent (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : LinearIndependent F (monomial a b ζ) := by
  have : Nontrivial (Symbol a b ζ) := symbol_nontrivial a b ζ hζ
  let I : TwoSidedIdeal (Symbol a b ζ) := ⊥
  let Q := I.ringCon.Quotient
  have hqinj : Function.Injective I.ringCon.mk' := by
    apply (TwoSidedIdeal.ker_eq_bot _).mp
    rw [TwoSidedIdeal.ker_ringCon_mk']
  have : Nontrivial Q := hqinj.nontrivial
  let : AddCommGroup Q := (inferInstance : Ring Q).toAddCommGroup
  let : AddCommMonoid Q := (inferInstance : Ring Q).toAddCommMonoid
  let q : Symbol a b ζ →ₐ[F] Q := I.ringCon.mkₐ F
  have hX : q (x a b ζ) ^ 3 = algebraMap F Q a := by
    rw [← map_pow, x_cube, q.commutes]
  have hY : q (y a b ζ) ^ 3 = algebraMap F Q b := by
    rw [← map_pow, y_cube, q.commutes]
  have hYX : q (y a b ζ) * q (x a b ζ) =
      ζ • (q (x a b ζ) * q (y a b ζ)) := by
    rw [← map_mul, y_mul_x, map_smul, map_mul]
  have hli := weyl_linearIndependent a b ζ (q (x a b ζ)) (q (y a b ζ)) ha hb hζ hX hY hYX
  have hli' : LinearIndependent F (q.toLinearMap ∘ monomial a b ζ) := by
    convert hli using 1
    funext ij
    simp [monomial]
  exact LinearIndependent.of_comp q.toLinearMap hli'

/-- The presented algebra has dimension exactly nine. -/
theorem finrank_eq_nine (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : Module.finrank F (Symbol a b ζ) = 9 := by
  have hh := finrank_span_eq_card (monomial_linearIndependent a b ζ ha hb hζ)
  change Module.finrank F (monomialSpan a b ζ) = _ at hh
  rw [monomialSpan_eq_top] at hh
  simpa using hh

set_option backward.isDefEq.respectTransparency false in
/-- The only central elements of the presented algebra are scalars. -/
theorem symbol_isCentral (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : Algebra.IsCentral F (Symbol a b ζ) := by
  have : Nontrivial (Symbol a b ζ) := symbol_nontrivial a b ζ hζ
  let I : TwoSidedIdeal (Symbol a b ζ) := ⊥
  let Q := I.ringCon.Quotient
  have hqinj : Function.Injective I.ringCon.mk' := by
    apply (TwoSidedIdeal.ker_eq_bot _).mp
    rw [TwoSidedIdeal.ker_ringCon_mk']
  have : Nontrivial Q := hqinj.nontrivial
  let : AddCommGroup Q := (inferInstance : Ring Q).toAddCommGroup
  let : AddCommMonoid Q := (inferInstance : Ring Q).toAddCommMonoid
  let q : Symbol a b ζ →ₐ[F] Q := I.ringCon.mkₐ F
  have hqsurj : Function.Surjective q := I.ringCon.mkₐ_surjective
  have hX : q (x a b ζ) ^ 3 = algebraMap F Q a := by
    rw [← map_pow, x_cube, q.commutes]
  have hY : q (y a b ζ) ^ 3 = algebraMap F Q b := by
    rw [← map_pow, y_cube, q.commutes]
  have hYX : q (y a b ζ) * q (x a b ζ) =
      ζ • (q (x a b ζ) * q (y a b ζ)) := by
    rw [← map_mul, y_mul_x, map_smul, map_mul]
  have hmap : (monomialSpan a b ζ).map q.toLinearMap = ⊤ := by
    rw [monomialSpan_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    exact hqsurj
  have hvspan : Submodule.span F (Set.range (q.toLinearMap ∘ monomial a b ζ)) = ⊤ := by
    simpa only [monomialSpan, Submodule.map_span, ← Set.range_comp] using hmap
  have himage : (q.toLinearMap ∘ monomial a b ζ) = (fun ij : Fin 3 × Fin 3 =>
      q (x a b ζ) ^ ij.1.val * q (y a b ζ) ^ ij.2.val) := by
    funext ij
    simp [monomial]
  rw [himage] at hvspan
  have : Algebra.IsCentral F Q :=
    weyl_central a b ζ (q (x a b ζ)) (q (y a b ζ)) ha hb hζ hX hY hYX hvspan
  let e : Symbol a b ζ ≃ₐ[F] Q := AlgEquiv.ofBijective q ⟨hqinj, hqsurj⟩
  exact Algebra.IsCentral.of_algEquiv F Q (Symbol a b ζ) e.symm

end GlobalSimple

section BrauerClass

/-- The scalar field as a finite-dimensional central simple algebra. -/
def fieldCSA (F : Type*) [Field F] : CSA F where
  toAlgCat := AlgCat.of F F

/-- The field class in Mathlib's Brauer quotient. -/
def fieldClass (F : Type*) [Field F] : BrauerGroup F :=
  Quotient.mk (Brauer.CSA_Setoid F) (fieldCSA F)

/-- The presented symbol itself, now bundled with its proved
finite-dimensional, simple and central algebra structure. -/
def symbolCSA [CharZero F] (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : CSA F := by
  let : IsSimpleRing (Symbol a b ζ) := symbol_isSimple a b ζ ha hb hζ
  let : Algebra.IsCentral F (Symbol a b ζ) := symbol_isCentral a b ζ ha hb hζ
  exact { toAlgCat := AlgCat.of F (Symbol a b ζ) }

/-- The class of the genuine cubic symbol algebra in Mathlib's Brauer
quotient. -/
def symbolClass [CharZero F] (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : BrauerGroup F :=
  Quotient.mk (Brauer.CSA_Setoid F) (symbolCSA a b ζ ha hb hζ)

/-- A matrix splitting constructs the central-simple instances for this
particular symbol algebra. -/
def csaOfMatrixEquiv (a b ζ : F)
    (e : Symbol a b ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F) : CSA F := by
  letI : Algebra.IsCentral F (Symbol a b ζ) :=
    Algebra.IsCentral.of_algEquiv F _ _ e.symm
  letI : IsSimpleRing (Symbol a b ζ) :=
    IsSimpleRing.of_ringEquiv e.symm.toRingEquiv (inferInstance :
      IsSimpleRing (Matrix (Fin 3) (Fin 3) F))
  exact { toAlgCat := AlgCat.of F (Symbol a b ζ) }

private def oneMatrixEquiv (A : Type*) [Ring A] [Algebra F A] :
    Matrix (Fin 1) (Fin 1) A ≃ₐ[F] A where
  toFun M := M 0 0
  invFun z := Matrix.of fun _ _ => z
  left_inv M := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' r := by simp [Matrix.algebraMap_matrix_apply]

/-- An explicit matrix splitting identifies the actual symbol class with
the field class. -/
theorem symbolClass_eq_field_of_matrixEquiv [CharZero F] (a b ζ : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (e : Symbol a b ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F) :
    symbolClass a b ζ ha hb hζ = fieldClass F := by
  apply Quotient.sound
  refine ⟨1, 3, by decide, by decide, ?_⟩
  exact ⟨(oneMatrixEquiv (Symbol a b ζ)).trans e⟩

/-- An actual isomorphism with `M₃(F)` makes the represented symbol Brauer
equivalent to `F` in Mathlib's definition. -/
theorem brauerEquivalent_field (a b ζ : F)
    (e : Symbol a b ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F) :
    IsBrauerEquivalent (csaOfMatrixEquiv a b ζ e) (fieldCSA F) := by
  refine ⟨1, 3, by decide, by decide, ?_⟩
  exact ⟨(oneMatrixEquiv (Symbol a b ζ)).trans e⟩

/-- Equality in Mathlib's `BrauerGroup`, represented by the split symbol and
the scalar field. Mathlib currently provides this quotient without a zero
notation or group operation. -/
theorem brauerClass_eq_field (a b ζ : F)
    (e : Symbol a b ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F) :
    (Quotient.mk (Brauer.CSA_Setoid F) (csaOfMatrixEquiv a b ζ e) : BrauerGroup F) =
      Quotient.mk (Brauer.CSA_Setoid F) (fieldCSA F) :=
  Quotient.sound (brauerEquivalent_field a b ζ e)

end BrauerClass

end

end Langlands.CubicSymbolAlgebra
