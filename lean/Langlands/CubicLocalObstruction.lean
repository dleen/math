import Langlands.BrauerReturn
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-!
# The local obstruction for a cubic norm

The polynomial considered here is the determinant norm in the genuine
quotient algebra `AdjoinRoot (X³ - a)`.  A noncube residue makes this
polynomial anisotropic over the residue field.  This is the elementary
input for the valuation obstruction over the p-adic field.
-/

namespace Langlands.CubicLocalObstruction

noncomputable section

open Langlands.BrauerReturn
open scoped Matrix

section CubicForm

variable {R : Type*} [CommRing R]

/-- The norm form in the power basis `1, α, α²`, where `α³ = a`. -/
def cubicForm (a x y z : R) : R :=
  x ^ 3 + a * y ^ 3 + a ^ 2 * z ^ 3 - 3 * a * x * y * z

theorem map_cubicForm {S : Type*} [CommRing S] (f : R →+* S) (a x y z : R) :
    f (cubicForm a x y z) = cubicForm (f a) (f x) (f y) (f z) := by
  simp [cubicForm, map_ofNat]

theorem cubicForm_scale (a t x y z : R) :
    cubicForm a (t * x) (t * y) (t * z) = t ^ 3 * cubicForm a x y z := by
  simp only [cubicForm]
  ring

end CubicForm

section ActualNorm

variable {F : Type*} [Field F]

/-- An arbitrary element written in the actual quotient algebra's power basis. -/
def cubicElement (a x y z : F) : CubicAlgebra a :=
  x • cubicBasis a 0 + y • cubicBasis a 1 + z • cubicBasis a 2

theorem norm_cubicElement (a x y z : F) :
    Algebra.norm F (cubicElement a x y z) = cubicForm a x y z := by
  rw [Algebra.norm_eq_matrix_det (cubicBasis a)]
  simp only [cubicElement, cubicBasis_apply, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, map_add, map_smul, map_one, map_pow,
    leftMulMatrix_α]
  rw [Matrix.det_fin_three]
  norm_num [Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
    pow_two, Matrix.mul_apply, Fin.sum_univ_succ, cubicCompanion, cubicForm,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem cubicElement_eq_zero_iff (a x y z : F) :
    cubicElement a x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · intro h
    have hx := congrArg (fun e => (cubicBasis a).repr e 0) h
    have hy := congrArg (fun e => (cubicBasis a).repr e 1) h
    have hz := congrArg (fun e => (cubicBasis a).repr e 2) h
    simp [cubicElement] at hx hy hz
    exact ⟨hx, hy, hz⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [cubicElement]

theorem cubicElement_surjective (a : F) (q : CubicAlgebra a) :
    ∃ x y z : F, q = cubicElement a x y z := by
  refine ⟨(cubicBasis a).repr q 0, (cubicBasis a).repr q 1,
    (cubicBasis a).repr q 2, ?_⟩
  simpa only [cubicElement, Fin.sum_univ_three] using ((cubicBasis a).sum_repr q).symm

/-- If a field element is not a cube, its square is not a cube either. -/
theorem square_noncube (a : F) (ha : ∀ b : F, b ^ 3 ≠ a) (b : F) :
    b ^ 3 ≠ a ^ 2 := by
  intro h
  have ha0 : a ≠ 0 := by
    intro h0
    exact ha 0 (by simp [h0])
  have hroot : (a / b) ^ 3 = a := by
    rw [div_pow, h]
    field_simp [ha0]
  exact ha (a / b) hroot

/-- The form is anisotropic over any field in which `a` is a noncube. -/
theorem cubicForm_anisotropic (a x y z : F) (ha : ∀ b : F, b ^ 3 ≠ a)
    (h : cubicForm a x y z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  let : Fact (Irreducible (cubicPolynomial a)) :=
    ⟨by simpa [cubicPolynomial] using
      (X_pow_sub_C_irreducible_of_prime (by norm_num : Nat.Prime 3) ha)⟩
  have hn : Algebra.norm F (cubicElement a x y z) = 0 := by
    rw [norm_cubicElement, h]
  exact (cubicElement_eq_zero_iff a x y z).mp
    ((Algebra.norm_eq_zero_iff_of_basis (cubicBasis a)).mp hn)

end ActualNorm

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- A nonzero residue is a unit in the p-adic integers. -/
theorem isUnit_of_residue_ne_zero (v : ℤ_[p]) (hv : PadicInt.toZMod v ≠ 0) :
    IsUnit v := by
  apply PadicInt.isUnit_iff.mpr
  apply le_antisymm (PadicInt.norm_le_one v)
  apply le_of_not_gt
  intro h
  obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd v).mp h
  apply hv
  rw [hw, map_mul, map_natCast]
  simp

/-- A p-adic integer with nonzero reduction has valuation zero in `ℚ_[p]`. -/
theorem valuation_eq_zero_of_residue_ne_zero (v : ℤ_[p])
    (hv : PadicInt.toZMod v ≠ 0) : (v : ℚ_[p]).valuation = 0 := by
  have hnorm : ‖v‖ = 1 := PadicInt.isUnit_iff.mp (isUnit_of_residue_ne_zero p v hv)
  have hvne : v ≠ 0 := by
    intro h
    exact hv (by simp [h])
  have hvq : (v : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hvne
  have heq : (p : ℝ) ^ (-(v : ℚ_[p]).valuation) = (p : ℝ) ^ (0 : ℤ) := by
    rw [zpow_zero, ← Padic.norm_eq_zpow_neg_valuation hvq, ← PadicInt.norm_def]
    exact hnorm
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h := (zpow_right_strictMono₀ hp).injective heq
  simpa using h

/-- A fraction with a unit denominator has its expected residue. -/
theorem exists_integral_fraction_with_residue (n d : ℤ_[p]) (r : ZMod p)
    (hd : PadicInt.toZMod d ≠ 0)
    (hr : PadicInt.toZMod n = r * PadicInt.toZMod d) :
    ∃ a : ℤ_[p], (a : ℚ_[p]) = (n : ℚ_[p]) / d ∧ PadicInt.toZMod a = r := by
  have hunit : IsUnit d := isUnit_of_residue_ne_zero p d hd
  have hdq : (d : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hunit.ne_zero
  have hnorm : ‖(d : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.norm_def]
    exact PadicInt.isUnit_iff.mp hunit
  let a : ℤ_[p] := ⟨(n : ℚ_[p]) / d, by
    change ‖(n : ℚ_[p]) / d‖ ≤ 1
    rw [norm_div, hnorm, div_one]
    rw [← PadicInt.norm_def]
    exact PadicInt.norm_le_one n⟩
  refine ⟨a, rfl, ?_⟩
  have had : a * d = n := by
    apply PadicInt.ext
    change (n : ℚ_[p]) / d * d = n
    exact div_mul_cancel₀ _ hdq
  have heq : PadicInt.toZMod a * PadicInt.toZMod d = r * PadicInt.toZMod d := by
    rw [← map_mul, had, hr]
  exact mul_right_cancel₀ hd heq

private theorem exists_max_norm {K : Type*} [NormedField K] (x y z : K) :
    ∃ d : K, (d = x ∨ d = y ∨ d = z) ∧
      ‖x‖ ≤ ‖d‖ ∧ ‖y‖ ≤ ‖d‖ ∧ ‖z‖ ≤ ‖d‖ := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · rcases le_total ‖y‖ ‖z‖ with hyz | hzy
    · exact ⟨z, Or.inr (Or.inr rfl), le_trans hxy hyz, hyz, le_rfl⟩
    · exact ⟨y, Or.inr (Or.inl rfl), hxy, le_rfl, hzy⟩
  · rcases le_total ‖x‖ ‖z‖ with hxz | hzx
    · exact ⟨z, Or.inr (Or.inr rfl), hxz, le_trans hyx hxz, le_rfl⟩
    · exact ⟨x, Or.inl rfl, le_rfl, hyx, hzx⟩

/-- A nonzero vector has nonzero norm, and its norm's valuation is a multiple
of three.  Scaling by its largest coordinate makes at least one coefficient
a unit; anisotropy of the reduced form then prevents cancellation. -/
theorem padic_cubicForm_nonzero_valuation (a : ℤ_[p])
    (ha : ∀ b : ZMod p, b ^ 3 ≠ PadicInt.toZMod a)
    (x y z : ℚ_[p]) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    cubicForm (a : ℚ_[p]) x y z ≠ 0 ∧
      ∃ m : ℤ, (cubicForm (a : ℚ_[p]) x y z).valuation = 3 * m := by
  obtain ⟨d, hd, hx, hy, hz⟩ := exists_max_norm x y z
  have hdne : d ≠ 0 := by
    intro hd0
    have hx0 : x = 0 := norm_eq_zero.mp
      (le_antisymm (by simpa [hd0] using hx) (norm_nonneg x))
    have hy0 : y = 0 := norm_eq_zero.mp
      (le_antisymm (by simpa [hd0] using hy) (norm_nonneg y))
    have hz0 : z = 0 := norm_eq_zero.mp
      (le_antisymm (by simpa [hd0] using hz) (norm_nonneg z))
    exact hne.elim (fun h => h hx0) (fun h => h.elim (fun h => h hy0) (fun h => h hz0))
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hdne
  let X : ℤ_[p] := ⟨x / d, by change ‖x / d‖ ≤ 1; rw [norm_div]; exact (div_le_one₀ hdn).mpr hx⟩
  let Y : ℤ_[p] := ⟨y / d, by change ‖y / d‖ ≤ 1; rw [norm_div]; exact (div_le_one₀ hdn).mpr hy⟩
  let Z : ℤ_[p] := ⟨z / d, by change ‖z / d‖ ≤ 1; rw [norm_div]; exact (div_le_one₀ hdn).mpr hz⟩
  have hone : PadicInt.toZMod X = 1 ∨ PadicInt.toZMod Y = 1 ∨
      PadicInt.toZMod Z = 1 := by
    rcases hd with rfl | rfl | rfl
    · have hX : X = 1 := by apply PadicInt.ext; simp [X, hdne]
      left; rw [hX, map_one]
    · have hY : Y = 1 := by apply PadicInt.ext; simp [Y, hdne]
      right; left; rw [hY, map_one]
    · have hZ : Z = 1 := by apply PadicInt.ext; simp [Z, hdne]
      right; right; rw [hZ, map_one]
  let n : ℤ_[p] := cubicForm a X Y Z
  have hn : PadicInt.toZMod n ≠ 0 := by
    intro h
    have h' : cubicForm (PadicInt.toZMod a) (PadicInt.toZMod X)
        (PadicInt.toZMod Y) (PadicInt.toZMod Z) = 0 := by
      simpa [n, map_cubicForm] using h
    obtain ⟨hx0, hy0, hz0⟩ := cubicForm_anisotropic _ _ _ _ ha h'
    rcases hone with hX | hY | hZ
    · exact one_ne_zero (hX.symm.trans hx0)
    · exact one_ne_zero (hY.symm.trans hy0)
    · exact one_ne_zero (hZ.symm.trans hz0)
  have hnq : (n : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr (by
    intro h
    exact hn (by simp [h]))
  have hnval := valuation_eq_zero_of_residue_ne_zero p n hn
  have hscale : cubicForm (a : ℚ_[p]) x y z = d ^ 3 * (n : ℚ_[p]) := by
    have hx' : x = d * (X : ℚ_[p]) := by
      change x = d * (x / d)
      rw [mul_comm, div_mul_cancel₀ x hdne]
    have hy' : y = d * (Y : ℚ_[p]) := by
      change y = d * (y / d)
      rw [mul_comm, div_mul_cancel₀ y hdne]
    have hz' : z = d * (Z : ℚ_[p]) := by
      change z = d * (z / d)
      rw [mul_comm, div_mul_cancel₀ z hdne]
    rw [hx', hy', hz', cubicForm_scale]
    congr 1
  constructor
  · rw [hscale]
    exact mul_ne_zero (pow_ne_zero _ hdne) hnq
  · refine ⟨d.valuation, ?_⟩
    rw [hscale, Padic.valuation_mul (pow_ne_zero _ hdne) hnq,
      Padic.valuation_pow, hnval]
    simp

/-- The given noncube residue also prevents a cube root in `ℚ_[p]`. -/
theorem padic_noncube_of_residue_noncube (a : ℤ_[p])
    (ha : ∀ b : ZMod p, b ^ 3 ≠ PadicInt.toZMod a) (b : ℚ_[p]) :
    b ^ 3 ≠ (a : ℚ_[p]) := by
  intro h
  have hform := padic_cubicForm_nonzero_valuation p a ha (-b) 1 0
    (Or.inr (Or.inl one_ne_zero))
  apply hform.1
  simp [cubicForm]
  linear_combination -h

theorem padic_cubicPolynomial_irreducible (a : ℤ_[p])
    (ha : ∀ b : ZMod p, b ^ 3 ≠ PadicInt.toZMod a) :
    Irreducible (cubicPolynomial (a : ℚ_[p])) := by
  simpa [cubicPolynomial] using
    X_pow_sub_C_irreducible_of_prime (by norm_num : Nat.Prime 3)
      (padic_noncube_of_residue_noncube p a ha)

/-- Every actual determinant norm has valuation divisible by three.  The
zero case is included, using Mathlib's convention `valuation 0 = 0`. -/
theorem padic_actual_norm_valuation (a : ℤ_[p])
    (ha : ∀ b : ZMod p, b ^ 3 ≠ PadicInt.toZMod a)
    (q : CubicAlgebra (a : ℚ_[p])) :
    (3 : ℤ) ∣ (Algebra.norm (ℚ_[p]) q).valuation := by
  obtain ⟨x, y, z, rfl⟩ := cubicElement_surjective (a : ℚ_[p]) q
  rw [norm_cubicElement]
  by_cases h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0
  · obtain ⟨_, m, hm⟩ := padic_cubicForm_nonzero_valuation p a ha x y z h
    exact ⟨m, hm⟩
  · push Not at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp [cubicForm]

/-- A p-adic number whose valuation is not divisible by three is not a norm
from the actual cubic algebra associated to the noncube unit residue. -/
theorem padic_not_norm_of_valuation (a : ℤ_[p])
    (ha : ∀ b : ZMod p, b ^ 3 ≠ PadicInt.toZMod a)
    (b : ℚ_[p]) (hb : ¬ (3 : ℤ) ∣ b.valuation)
    (q : CubicAlgebra (a : ℚ_[p])) : Algebra.norm (ℚ_[p]) q ≠ b := by
  intro h
  apply hb
  rw [← h]
  exact padic_actual_norm_valuation p a ha q

/-- In particular, every valuation-one element is a nonnorm. -/
theorem padic_not_norm_of_valuation_one (a : ℤ_[p])
    (ha : ∀ b : ZMod p, b ^ 3 ≠ PadicInt.toZMod a)
    (b : ℚ_[p]) (hb : b.valuation = 1)
    (q : CubicAlgebra (a : ℚ_[p])) : Algebra.norm (ℚ_[p]) q ≠ b := by
  apply padic_not_norm_of_valuation p a ha b _ q
  rw [hb]
  norm_num

end Padic

namespace Residue21787

open Langlands.BrauerReturn.Residue21787

/-- The residue used in the terminating control is not a cube. -/
theorem seventyEight_noncube (b : ZMod 21787) : b ^ 3 ≠ 78 := by
  intro h
  have hb : b ≠ 0 := by
    intro hb0
    apply (by decide : (78 : ZMod 21787) ≠ 0)
    simpa [hb0] using h.symm
  have hpow : (78 : ZMod 21787) ^ 7262 = 1 := by
    rw [← h, ← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hb
  exact residues_nontrivial.1 (cubic_residue_powers.2.2.1.symm.trans hpow)

theorem padic_seventyEight_nonnorm (b : ℚ_[21787]) (hb : b.valuation = 1)
    (q : CubicAlgebra ((78 : ℤ_[21787]) : ℚ_[21787])) :
    Algebra.norm (ℚ_[21787]) q ≠ b := by
  apply padic_not_norm_of_valuation_one 21787 (78 : ℤ_[21787]) _ b hb q
  simpa only [map_ofNat] using seventyEight_noncube

/-- The obstruction is unchanged for any p-adic unit reducing to 78. -/
theorem padic_residue_seventyEight_nonnorm (a : ℤ_[21787])
    (ha : PadicInt.toZMod a = 78) (b : ℚ_[21787]) (hb : b.valuation = 1)
    (q : CubicAlgebra (a : ℚ_[21787])) : Algebra.norm (ℚ_[21787]) q ≠ b := by
  apply padic_not_norm_of_valuation_one 21787 a _ b hb q
  intro c
  rw [ha]
  exact seventyEight_noncube c

/-- The first charge at the actual terminating control has valuation one. -/
theorem first_charge_valuation :
    (middleA (1699385 : ℚ_[21787])).valuation = 1 := by
  have h78 : (78 : ℚ_[21787]).valuation = 0 := by
    exact valuation_eq_zero_of_residue_ne_zero 21787 (78 : ℤ_[21787])
      (by simpa only [map_ofNat] using (by decide : (78 : ZMod 21787) ≠ 0))
  have hd : (1699390 : ℚ_[21787]).valuation = 0 := by
    exact valuation_eq_zero_of_residue_ne_zero 21787 (1699390 : ℤ_[21787])
      (by simpa only [map_ofNat] using (by decide : (1699390 : ZMod 21787) ≠ 0))
  have hp : (21787 : ℚ_[21787]).valuation = 1 := Padic.valuation_p
  have hnum : (1699385 : ℚ_[21787]) + 1 = 21787 * 78 := by norm_num
  have hden : (1699385 : ℚ_[21787]) + 5 = 1699390 := by norm_num
  rw [middleA, hnum, hden, div_eq_mul_inv,
    Padic.valuation_mul (by norm_num : (21787 : ℚ_[21787]) * 78 ≠ 0)
      (by norm_num : (1699390 : ℚ_[21787])⁻¹ ≠ 0),
    Padic.valuation_mul (by norm_num : (21787 : ℚ_[21787]) ≠ 0)
      (by norm_num : (78 : ℚ_[21787]) ≠ 0),
    hp, h78, Padic.valuation_inv, hd]
  norm_num

/-- The next middle has a p-adic integral second charge reducing to 78. -/
theorem second_charge_integral_residue :
    ∃ a : ℤ_[21787], (a : ℚ_[21787]) = middleB (1911809 : ℚ_[21787]) ∧
      PadicInt.toZMod a = 78 := by
  obtain ⟨a, ha, hres⟩ := exists_integral_fraction_with_residue 21787
    (3823638 : ℤ_[21787]) (5735428 : ℤ_[21787]) (78 : ZMod 21787)
    (by simpa only [map_ofNat] using (by decide : (5735428 : ZMod 21787) ≠ 0))
    (by simpa only [map_ofNat] using
      (by decide : (3823638 : ZMod 21787) = 78 * 5735428))
  refine ⟨a, ?_, hres⟩
  rw [ha, middleB]
  norm_num
  field_simp
  change (3823638 : ℚ_[21787]) * 2867714 = 5735428 * 1911819
  norm_num

/-- Both entries in the terminating two-seam control occur in the literal
local norm obstruction; no abstract residue substitute is used. -/
theorem terminating_control_nonnorm :
    ∃ a : ℤ_[21787],
      (a : ℚ_[21787]) = middleB (1911809 : ℚ_[21787]) ∧
      ∀ q : CubicAlgebra (a : ℚ_[21787]),
        Algebra.norm (ℚ_[21787]) q ≠ middleA (1699385 : ℚ_[21787]) := by
  obtain ⟨a, ha, hres⟩ := second_charge_integral_residue
  refine ⟨a, ha, ?_⟩
  exact padic_residue_seventyEight_nonnorm a hres _ first_charge_valuation

end Residue21787

end

end Langlands.CubicLocalObstruction
