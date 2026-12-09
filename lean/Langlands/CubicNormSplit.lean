import Langlands.BrauerReturn
import Langlands.CubicSymbolAlgebra
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Explicit matrices for cubic norm splitting

The companion matrix models multiplication by the root of `T³ - a` on
its rank-three quotient algebra.  The clock matrix models the rotation
of that root by a cube root of unity.  The construction retains the
rank-three algebra when `a` is a cube; no irreducibility is imposed.

`algebraNormEquiv` constructs an actual algebra isomorphism from a symbol
whose second slot is a nonzero norm to the full `3 × 3` matrix algebra.
`same_time_brauerClass` applies it to the literal same-site charges and
gives equality with the scalar-field class in Mathlib's Brauer quotient.
-/

namespace Langlands.CubicNormSplit

noncomputable section

open scoped Matrix

variable {F : Type*} [Field F]

abbrev Mat (F : Type*) := Matrix (Fin 3) (Fin 3) F

/-- Multiplication by the cubic root in the power basis. -/
def companion (a : F) : Mat F := !![0, 0, a; 1, 0, 0; 0, 1, 0]

/-- Rotation of the cubic root, in the same power basis. -/
def clock (ζ : F) : Mat F := !![1, 0, 0; 0, ζ, 0; 0, 0, ζ ^ 2]

theorem companion_cube (a : F) : companion a ^ 3 = a • (1 : Mat F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [companion, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem companion_eq_leftMulMatrix (a : F) :
    companion a = Algebra.leftMulMatrix (BrauerReturn.cubicBasis a) (BrauerReturn.α a) := by
  rw [BrauerReturn.leftMulMatrix_α]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [companion, BrauerReturn.cubicCompanion]

theorem zeta_cube (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  linear_combination (ζ - 1) * hζ

theorem zeta_square (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 2 = -ζ - 1 := by
  linear_combination hζ

theorem clock_cube (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    clock ζ ^ 3 = (1 : Mat F) := by
  have h3 := zeta_cube ζ hζ
  have h6 : ζ ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, h3, one_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clock, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [h3, h6]

theorem clock_companion (a ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    clock ζ * companion a = ζ • (companion a * clock ζ) := by
  have h3 := zeta_cube ζ hζ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clock, companion, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring_nf
  all_goals simp [h3]

/-- The regular multiplication matrix of a general element of the cubic algebra. -/
def regular (a u v w : F) : Mat F :=
  !![u, a * w, a * v; v, u, a * w; w, v, u]

theorem regular_eq_polynomial (a u v w : F) :
    regular a u v w = u • (1 : Mat F) + v • companion a + w • companion a ^ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [regular, companion, pow_two] <;> ring

theorem regular_commutes_companion (a u v w : F) :
    regular a u v w * companion a = companion a * regular a u v w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [regular, companion, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The actual determinant norm of an element in the cubic algebra. -/
def cubicNorm (a u v w : F) : F := u ^ 3 + a * v ^ 3 + a ^ 2 * w ^ 3 - 3 * a * u * v * w

theorem det_regular (a u v w : F) :
    (regular a u v w).det = cubicNorm a u v w := by
  rw [Matrix.det_fin_three]
  simp [regular, cubicNorm]
  ring

theorem leftMulMatrix_coordinates (a u v w : F) :
    Algebra.leftMulMatrix (BrauerReturn.cubicBasis a)
      (u • 1 + v • BrauerReturn.α a + w • BrauerReturn.α a ^ 2) = regular a u v w := by
  simp only [map_add, map_smul, map_one, map_pow, ← companion_eq_leftMulMatrix,
    regular_eq_polynomial]

/-- The coordinate formula is the actual norm of an element of `F[T]/(T³-a)`. -/
theorem norm_coordinates (a u v w : F) :
    Algebra.norm F
      (u • (1 : BrauerReturn.CubicAlgebra a) + v • BrauerReturn.α a +
        w • BrauerReturn.α a ^ 2) = cubicNorm a u v w := by
  rw [Algebra.norm_eq_matrix_det (BrauerReturn.cubicBasis a),
    leftMulMatrix_coordinates, det_regular]

/-- Multiplication by an element followed by rotation of the cubic root. -/
def twistedClock (a ζ u v w : F) : Mat F := regular a u v w * clock ζ

theorem twistedClock_companion (a ζ u v w : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    twistedClock a ζ u v w * companion a =
      ζ • (companion a * twistedClock a ζ u v w) := by
  dsimp only [twistedClock]
  rw [mul_assoc, clock_companion a ζ hζ, mul_smul_comm,
    ← mul_assoc, regular_commutes_companion, mul_assoc]

theorem twistedClock_cube (a ζ u v w : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    twistedClock a ζ u v w ^ 3 = cubicNorm a u v w • (1 : Mat F) := by
  have h2 := zeta_square ζ hζ
  have h3 := zeta_cube ζ hζ
  have h4 : ζ ^ 4 = ζ := by rw [show 4 = 3 + 1 from rfl, pow_add, h3]; simp
  have h5 : ζ ^ 5 = ζ ^ 2 := by rw [show 5 = 3 + 2 from rfl, pow_add, h3]; simp
  have h6 : ζ ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, h3, one_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twistedClock, regular, clock, cubicNorm, pow_succ,
      Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [h6, h5, h4, h3, h2] <;> ring

theorem diagonal_projectors (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (3 : F) • Matrix.single (0 : Fin 3) 0 1 = 1 + clock ζ + clock ζ ^ 2 ∧
    (3 : F) • Matrix.single (1 : Fin 3) 1 1 =
      1 + ζ ^ 2 • clock ζ + ζ • clock ζ ^ 2 ∧
    (3 : F) • Matrix.single (2 : Fin 3) 2 1 =
      1 + ζ • clock ζ + ζ ^ 2 • clock ζ ^ 2 := by
  have h2 := zeta_square ζ hζ
  have h3 := zeta_cube ζ hζ
  have h4 : ζ ^ 4 = ζ := by rw [show 4 = 3 + 1 from rfl, pow_add, h3]; simp
  have h5 : ζ ^ 5 = ζ ^ 2 := by rw [show 5 = 3 + 2 from rfl, pow_add, h3]; simp
  have h6 : ζ ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, h3, one_pow]
  refine ⟨?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [clock, Matrix.single, pow_two] <;>
    ring_nf <;> simp only [h6, h5, h4, h3, h2] <;> ring

theorem matrix_unit_formula (a : F) (ha : a ≠ 0) (i j : Fin 3) :
    Matrix.single i j (1 : F) = (if i < j then a⁻¹ else 1) •
      (companion a ^ ((i.val + 3 - j.val) % 3) * Matrix.single j j 1) := by
  fin_cases i <;> fin_cases j <;>
    ext p q <;> fin_cases p <;> fin_cases q <;>
    simp [companion, Matrix.single, Matrix.vecHead, Matrix.vecTail, pow_succ, ha]

/-- The companion and clock generate the full matrix algebra, by the three
Fourier projectors followed by the cyclic root multiplication. -/
theorem full_of_companion_clock [CharZero F] (a ζ : F) (ha : a ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (S : Subalgebra F (Mat F))
    (hC : companion a ∈ S) (hD : clock ζ ∈ S) : S = ⊤ := by
  obtain ⟨hp0, hp1, hp2⟩ := diagonal_projectors ζ hζ
  have hthree : (3 : F) ≠ 0 := by norm_num
  have hdiag : ∀ j : Fin 3, Matrix.single j j (1 : F) ∈ S := by
    intro j
    have hcancel {M : Mat F} (hM : (3 : F) • M ∈ S) : M ∈ S := by
      simpa only [smul_smul, inv_mul_cancel₀ hthree, one_smul] using
        S.smul_mem hM (3 : F)⁻¹
    fin_cases j
    · apply hcancel
      change (3 : F) • Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : F) ∈ S
      rw [hp0]
      exact S.add_mem (S.add_mem S.one_mem hD) (S.pow_mem hD 2)
    · apply hcancel
      change (3 : F) • Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : F) ∈ S
      rw [hp1]
      exact S.add_mem (S.add_mem S.one_mem (S.smul_mem hD _))
        (S.smul_mem (S.pow_mem hD 2) _)
    · apply hcancel
      change (3 : F) • Matrix.single (2 : Fin 3) (2 : Fin 3) (1 : F) ∈ S
      rw [hp2]
      exact S.add_mem (S.add_mem S.one_mem (S.smul_mem hD _))
        (S.smul_mem (S.pow_mem hD 2) _)
  have hunits : ∀ i j : Fin 3, Matrix.single i j (1 : F) ∈ S := by
    intro i j
    rw [matrix_unit_formula a ha i j]
    exact S.smul_mem (S.mul_mem (S.pow_mem hC _) (hdiag j)) _
  apply eq_top_iff.mpr
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  apply S.sum_mem
  intro i _
  apply S.sum_mem
  intro j _
  simpa using S.smul_mem (hunits i j) (M i j)

/-- Coordinates of the explicit element `ℓ(1-sα)/(1-rα)` in the cubic algebra. -/
def normU (a ℓ s r : F) : F := ℓ * (1 - s * r ^ 2 * a) / (1 - r ^ 3 * a)

def normV (a ℓ s r : F) : F := ℓ * (r - s) / (1 - r ^ 3 * a)

def normW (a ℓ s r : F) : F := ℓ * (r ^ 2 - s * r) / (1 - r ^ 3 * a)

theorem explicit_norm (a ℓ s r : F) (hd : 1 - r ^ 3 * a ≠ 0) :
    cubicNorm a (normU a ℓ s r) (normV a ℓ s r) (normW a ℓ s r) =
      ℓ ^ 3 * (1 - s ^ 3 * a) / (1 - r ^ 3 * a) := by
  unfold cubicNorm normU normV normW
  field_simp [hd]
  ring

theorem regular_adjugate (a u v w : F) :
    regular a (u ^ 2 - a * v * w) (a * w ^ 2 - u * v) (v ^ 2 - u * w) *
      regular a u v w = cubicNorm a u v w • (1 : Mat F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [regular, cubicNorm, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- An inverse given as a polynomial in the companion, with only its norm
as denominator. -/
def regularInverse (a u v w : F) : Mat F :=
  (cubicNorm a u v w)⁻¹ •
    regular a (u ^ 2 - a * v * w) (a * w ^ 2 - u * v) (v ^ 2 - u * w)

theorem regularInverse_mul (a u v w : F) (hn : cubicNorm a u v w ≠ 0) :
    regularInverse a u v w * regular a u v w = (1 : Mat F) := by
  rw [regularInverse, smul_mul_assoc, regular_adjugate,
    smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem regular_mem (a u v w : F) (S : Subalgebra F (Mat F))
    (hC : companion a ∈ S) : regular a u v w ∈ S := by
  rw [regular_eq_polynomial]
  exact S.add_mem (S.add_mem (S.smul_mem S.one_mem _) (S.smul_mem hC _))
    (S.smul_mem (S.pow_mem hC 2) _)

/-- A nonzero-norm twist of the clock still generates every matrix together
with the companion. The inverse of the twisting element is explicit. -/
theorem full_of_companion_twistedClock [CharZero F] (a ζ u v w : F) (ha : a ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hn : cubicNorm a u v w ≠ 0)
    (S : Subalgebra F (Mat F))
    (hC : companion a ∈ S) (hV : twistedClock a ζ u v w ∈ S) : S = ⊤ := by
  apply full_of_companion_clock a ζ ha hζ S hC
  have hinv : regularInverse a u v w ∈ S :=
    S.smul_mem (regular_mem a _ _ _ S hC) _
  have h := S.mul_mem hinv hV
  simpa only [twistedClock, ← mul_assoc, regularInverse_mul a u v w hn, one_mul] using h

/-- The explicit matrices are a full three-dimensional representation of
any algebra mapping onto their two generators. -/
theorem surjective_of_generators [CharZero F] {S : Type*} [Ring S] [Algebra F S]
    (a ζ u v w : F) (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hn : cubicNorm a u v w ≠ 0) (φ : S →ₐ[F] Mat F) (X Y : S)
    (hX : φ X = companion a) (hY : φ Y = twistedClock a ζ u v w) :
    Function.Surjective φ := by
  have htop : φ.range = ⊤ := full_of_companion_twistedClock a ζ u v w ha hζ hn
    φ.range (hX ▸ φ.mem_range_self X) (hY ▸ φ.mem_range_self Y)
  intro M
  have hM : M ∈ φ.range := by rw [htop]; trivial
  exact φ.mem_range.mp hM

/-- Nine-dimensional upper bounds turn the full matrix representation into
an algebra isomorphism. -/
def matrixEquivOfSurjective {S : Type*} [Ring S] [Algebra F S] [FiniteDimensional F S]
    (hdim : Module.finrank F S ≤ 9) (φ : S →ₐ[F] Mat F)
    (hφ : Function.Surjective φ) : S ≃ₐ[F] Mat F := by
  have hmat : Module.finrank F (Mat F) = 9 := by simp [Mat, Module.finrank_matrix]
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := φ.toLinearMap) hφ
  have heq : Module.finrank F S = Module.finrank F (Mat F) := by omega
  exact AlgEquiv.ofBijective φ
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := φ.toLinearMap) heq).mpr hφ, hφ⟩

/-- A cube first slot admits every nonzero value as a norm, without choosing
a cubic field extension. -/
theorem cube_norm [CharZero F] (t b : F) (ht : t ≠ 0) :
    cubicNorm (t ^ 3) ((b + 2) / 3) ((b - 1) / (3 * t))
      ((b - 1) / (3 * t ^ 2)) = b := by
  unfold cubicNorm
  field_simp [ht]
  ring

theorem same_time_denominator [CharZero F] (b r : F)
    (hd : b + 2 ≠ 0) (hz : 3 * b - 1 ≠ 0) (hr : r ^ 3 = 7) :
    1 - r ^ 3 * BrauerReturn.chargeA b ≠ 0 := by
  rw [hr, BrauerReturn.chargeA_denominator b hd]
  exact div_ne_zero (mul_ne_zero (by norm_num) hz) hd

/-- The exact same-site element has norm equal to the literal second charge. -/
theorem same_time_cubicNorm [CharZero F] (b ℓ s r : F)
    (hd : b + 2 ≠ 0) (hz : 3 * b - 1 ≠ 0)
    (hℓ : ℓ ^ 3 = -9) (hs : s ^ 3 = 5 / 9) (hr : r ^ 3 = 7) :
    cubicNorm (BrauerReturn.chargeA b)
      (normU (BrauerReturn.chargeA b) ℓ s r)
      (normV (BrauerReturn.chargeA b) ℓ s r)
      (normW (BrauerReturn.chargeA b) ℓ s r) = BrauerReturn.chargeB b := by
  rw [explicit_norm _ _ _ _ (same_time_denominator b r hd hz hr), hℓ, hs, hr,
    BrauerReturn.same_time_relation b hd hz]
  congr 1
  ring

theorem same_time_Algebra_norm [CharZero F] (b ℓ s r : F)
    (hd : b + 2 ≠ 0) (hz : 3 * b - 1 ≠ 0)
    (hℓ : ℓ ^ 3 = -9) (hs : s ^ 3 = 5 / 9) (hr : r ^ 3 = 7) :
    Algebra.norm F
      (normU (BrauerReturn.chargeA b) ℓ s r •
          (1 : BrauerReturn.CubicAlgebra (BrauerReturn.chargeA b)) +
        normV (BrauerReturn.chargeA b) ℓ s r • BrauerReturn.α (BrauerReturn.chargeA b) +
        normW (BrauerReturn.chargeA b) ℓ s r • BrauerReturn.α (BrauerReturn.chargeA b) ^ 2) =
      BrauerReturn.chargeB b := by
  rw [norm_coordinates, same_time_cubicNorm b ℓ s r hd hz hℓ hs hr]

/-- The concrete representation of the presented symbol algebra using the
companion and the norm-twisted rotation. -/
def normRepresentation (a ζ u v w : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    CubicSymbolAlgebra.Symbol a (cubicNorm a u v w) ζ →ₐ[F] Mat F :=
  CubicSymbolAlgebra.lift a (cubicNorm a u v w) ζ
    (companion a) (twistedClock a ζ u v w)
    (by rw [Algebra.algebraMap_eq_smul_one]; exact companion_cube a)
    (by rw [Algebra.algebraMap_eq_smul_one]; exact twistedClock_cube a ζ u v w hζ)
    (twistedClock_companion a ζ u v w hζ)

theorem normRepresentation_surjective [CharZero F] (a ζ u v w : F)
    (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) (hn : cubicNorm a u v w ≠ 0) :
    Function.Surjective (normRepresentation a ζ u v w hζ) :=
  surjective_of_generators a ζ u v w ha hζ hn (normRepresentation a ζ u v w hζ)
    (CubicSymbolAlgebra.x a (cubicNorm a u v w) ζ)
    (CubicSymbolAlgebra.y a (cubicNorm a u v w) ζ)
    (by simp [normRepresentation]) (by simp [normRepresentation])

/-- A nonzero value of the actual cubic norm splits the presented cubic
symbol algebra. The quotient `F[T]/(T³-a)` need not be a field. -/
def normEquiv [CharZero F] (a ζ u v w : F)
    (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) (hn : cubicNorm a u v w ≠ 0) :
    CubicSymbolAlgebra.Symbol a (cubicNorm a u v w) ζ ≃ₐ[F] Mat F :=
  matrixEquivOfSurjective (CubicSymbolAlgebra.finrank_le_nine a (cubicNorm a u v w) ζ)
    (normRepresentation a ζ u v w hζ)
    (normRepresentation_surjective a ζ u v w ha hζ hn)

theorem cubic_coordinates (a : F) (z : BrauerReturn.CubicAlgebra a) :
    z = (BrauerReturn.cubicBasis a).repr z 0 • 1 +
      (BrauerReturn.cubicBasis a).repr z 1 • BrauerReturn.α a +
      (BrauerReturn.cubicBasis a).repr z 2 • BrauerReturn.α a ^ 2 := by
  simpa [Fin.sum_univ_succ, BrauerReturn.cubicBasis_apply, add_assoc] using
    ((BrauerReturn.cubicBasis a).sum_repr z).symm

/-- Norm splitting stated directly with Mathlib's `Algebra.norm`. -/
def algebraNormEquiv [CharZero F] (a ζ : F) (ha : a ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (z : BrauerReturn.CubicAlgebra a)
    (hn : Algebra.norm F z ≠ 0) :
    CubicSymbolAlgebra.Symbol a (Algebra.norm F z) ζ ≃ₐ[F] Mat F := by
  have hnorm : Algebra.norm F z = cubicNorm a
      ((BrauerReturn.cubicBasis a).repr z 0) ((BrauerReturn.cubicBasis a).repr z 1)
      ((BrauerReturn.cubicBasis a).repr z 2) := by
    conv_lhs => rw [cubic_coordinates a z]
    exact norm_coordinates _ _ _ _
  rw [hnorm] at hn ⊢
  exact normEquiv _ _ _ _ _ ha hζ hn

/-- The first-slot cube case, including `a = 1`, is an explicit instance
of norm splitting rather than a separate assumed symbol law. -/
def cubeEquiv [CharZero F] (t b ζ : F) (ht : t ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    CubicSymbolAlgebra.Symbol (t ^ 3) b ζ ≃ₐ[F] Mat F := by
  have hn := cube_norm t b ht
  rw [← hn] at hb ⊢
  exact normEquiv _ _ _ _ _ (pow_ne_zero 3 ht) hζ hb

/-- The same-site charge symbol is concretely a full matrix algebra, with
all literal charge denominators and nonzero parameters displayed. -/
def same_time_equiv [CharZero F] (b ζ ℓ s r : F)
    (hb : b ≠ 0) (hd : b + 2 ≠ 0) (hz : 3 * b - 1 ≠ 0)
    (hn : 2 * b + 9 ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hℓ : ℓ ^ 3 = -9) (hs : s ^ 3 = 5 / 9) (hr : r ^ 3 = 7) :
    CubicSymbolAlgebra.Symbol (BrauerReturn.chargeA b) (BrauerReturn.chargeB b) ζ ≃ₐ[F]
      Mat F := by
  have ha : BrauerReturn.chargeA b ≠ 0 := div_ne_zero hb hd
  have hB : BrauerReturn.chargeB b ≠ 0 := div_ne_zero hn hz
  have hnorm := same_time_cubicNorm b ℓ s r hd hz hℓ hs hr
  rw [← hnorm] at hB ⊢
  exact normEquiv _ _ _ _ _ ha hζ hB

/-- Cube roots of `3`, `5`, and `7` alone supply the three norm constants. -/
def same_time_equiv_of_roots [CharZero F] (b ζ c3 c5 c7 : F)
    (hb : b ≠ 0) (hd : b + 2 ≠ 0) (hz : 3 * b - 1 ≠ 0)
    (hn : 2 * b + 9 ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (h3 : c3 ^ 3 = 3) (h5 : c5 ^ 3 = 5) (h7 : c7 ^ 3 = 7) :
    CubicSymbolAlgebra.Symbol (BrauerReturn.chargeA b) (BrauerReturn.chargeB b) ζ ≃ₐ[F]
      Mat F := by
  have h6 : c3 ^ 6 = 9 := by
    calc
      c3 ^ 6 = (c3 ^ 3) ^ 2 := by ring
      _ = 9 := by rw [h3]; norm_num
  apply same_time_equiv b ζ (-(c3 ^ 2)) (c5 / c3 ^ 2) c7 hb hd hz hn hζ
  · calc
      (-(c3 ^ 2)) ^ 3 = -(c3 ^ 6) := by ring
      _ = -9 := by rw [h6]
  · rw [div_pow, ← pow_mul, h5, h6]
  · exact h7

/-- The same splitting in the manuscript's literal middle coordinate. -/
def middle_equiv [CharZero F] (x ζ ℓ s r : F)
    (h1 : x + 1 ≠ 0) (h5 : x + 5 ≠ 0) (hz : 3 * x + 1 ≠ 0)
    (h10 : x + 10 ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hℓ : ℓ ^ 3 = -9) (hs : s ^ 3 = 5 / 9) (hr : r ^ 3 = 7) :
    CubicSymbolAlgebra.Symbol (BrauerReturn.middleA x) (BrauerReturn.middleB x) ζ ≃ₐ[F]
      Mat F := by
  have htwo : (2 : F) ≠ 0 := by norm_num
  have hb : (x + 1) / 2 ≠ 0 := div_ne_zero h1 htwo
  have hd : (x + 1) / 2 + 2 ≠ 0 := by
    rw [show (x + 1) / 2 + 2 = (x + 5) / 2 by ring]
    exact div_ne_zero h5 htwo
  have hz' : 3 * ((x + 1) / 2) - 1 ≠ 0 := by
    rw [show 3 * ((x + 1) / 2) - 1 = (3 * x + 1) / 2 by ring]
    exact div_ne_zero hz htwo
  have hn : 2 * ((x + 1) / 2) + 9 ≠ 0 := by
    rw [show 2 * ((x + 1) / 2) + 9 = x + 10 by ring]
    exact h10
  rw [BrauerReturn.middleA_eq_chargeA, BrauerReturn.middleB_eq_chargeB]
  exact same_time_equiv _ _ _ _ _ hb hd hz' hn hζ hℓ hs hr

/-- Equality with the scalar-field class in Mathlib's actual Brauer quotient. -/
theorem same_time_brauerClass [CharZero F] (b ζ ℓ s r : F)
    (hb : b ≠ 0) (hd : b + 2 ≠ 0) (hz : 3 * b - 1 ≠ 0)
    (hn : 2 * b + 9 ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hℓ : ℓ ^ 3 = -9) (hs : s ^ 3 = 5 / 9) (hr : r ^ 3 = 7) :
    let e := same_time_equiv b ζ ℓ s r hb hd hz hn hζ hℓ hs hr
    (Quotient.mk (Brauer.CSA_Setoid F)
      (CubicSymbolAlgebra.csaOfMatrixEquiv (BrauerReturn.chargeA b)
        (BrauerReturn.chargeB b) ζ e) : BrauerGroup F) =
      Quotient.mk (Brauer.CSA_Setoid F) (CubicSymbolAlgebra.fieldCSA F) :=
  CubicSymbolAlgebra.brauerClass_eq_field _ _ _
    (same_time_equiv b ζ ℓ s r hb hd hz hn hζ hℓ hs hr)

end

end Langlands.CubicNormSplit
