/-
Copyright (c) 2026 The Tau Ceti contributors and this project's contributors.
Released under Apache 2.0 license as described in the file LICENSE.

The uniform-convergence and holomorphy arguments adapt the mechanism of
TauCeti/NumberTheory/ModularForms/ThetaSeries/Basic.lean at commit
37c29af415b0e53426f94a3fd8d7de6849a984c4, specialized here to the literal
Eisenstein binary form.  No TauCeti theorem is assumed or imported.
-/
import Langlands.DihedralThetaRealization
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Binary theta functions on the literal Eisenstein lattice

This module begins the direct theta route for the concrete cubic characters.
The base is the same `ℚ(ζ₃) ⊆ ℂ` as in `RadicalField`, not an abstract
imaginary-quadratic field.  Its integer lattice has norm `a² - ab + b²`.
Bounded weights give absolutely convergent holomorphic binary theta series,
and the integral norm supplies the translation law.

These analytic assertions concern genuine lattice sums.  The arithmetic
reciprocity binding of a weight to a given `cubicCharacter q`, the modular
transformation law at a finite congruence level, and vanishing at every
cusp remain separate proof obligations.  Holomorphy and period one alone
do not establish a modular or cusp form.
-/

noncomputable section

open Complex Filter
open scoped Real ComplexConjugate Topology Manifold BigOperators UpperHalfPlane

namespace Langlands.EisensteinThetaSeries

open Langlands.RadicalField

instance eisenstein_cyclotomic : IsCyclotomicExtension {3} ℚ K :=
  (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin 3 ℚ ℂ eisenstein
    (primitive_of_relation Cell.complexZeta Cell.complexZeta_relation)).mpr rfl

instance eisenstein_numberField : NumberField K :=
  IsCyclotomicExtension.numberField {3} ℚ K

/-- Mathlib's PID theorem applies to this literal subfield of the complex numbers. -/
theorem eisenstein_integerRing_pid : IsPrincipalIdealRing (NumberField.RingOfIntegers K) :=
  IsCyclotomicExtension.Rat.three_pid K

/-- The literal Eisenstein integer represented by its two integral coordinates. -/
def latticePoint (u : ℤ × ℤ) : K := (u.1 : K) + u.2 * baseZeta

/-- The integral positive binary norm of `a + b ζ₃`. -/
def binaryNorm (u : ℤ × ℤ) : ℤ := u.1 ^ 2 - u.1 * u.2 + u.2 ^ 2

theorem latticePoint_conjugate_mul (u : ℤ × ℤ) :
    conj (latticePoint u : ℂ) * (latticePoint u : ℂ) = (binaryNorm u : ℂ) := by
  change conj ((u.1 : ℂ) + u.2 * Cell.complexZeta) *
    ((u.1 : ℂ) + u.2 * Cell.complexZeta) = (binaryNorm u : ℂ)
  simp only [map_add, map_mul, map_intCast, Cell.conj_complexZeta, binaryNorm,
    Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow]
  linear_combination (u.1 * u.2 : ℂ) * Cell.complexZeta_relation +
    (u.2 ^ 2 : ℂ) * Cell.zeta_cube Cell.complexZeta Cell.complexZeta_relation

theorem latticePoint_norm_sq (u : ℤ × ℤ) :
    ‖(latticePoint u : ℂ)‖ ^ 2 = (binaryNorm u : ℝ) := by
  rw [Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, latticePoint_conjugate_mul]
  simp

theorem binaryNorm_nonneg (u : ℤ × ℤ) : 0 ≤ binaryNorm u := by
  dsimp [binaryNorm]
  nlinarith [sq_nonneg u.1, sq_nonneg u.2, sq_nonneg (u.1 - u.2)]

theorem binaryNorm_eq_zero_iff (u : ℤ × ℤ) : binaryNorm u = 0 ↔ u = (0, 0) := by
  rcases u with ⟨a, b⟩
  constructor
  · intro h
    have hreal : (a : ℝ) ^ 2 - (a : ℝ) * b + (b : ℝ) ^ 2 = 0 := by
      exact_mod_cast h
    have ha : (a : ℝ) = 0 := by
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ), sq_nonneg ((a : ℝ) - b)]
    have hb : (b : ℝ) = 0 := by
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ), sq_nonneg ((a : ℝ) - b)]
    have ha' : a = 0 := by exact_mod_cast ha
    have hb' : b = 0 := by exact_mod_cast hb
    simp [ha', hb']
  · intro h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    norm_num [binaryNorm]

theorem sum_squares_le_twice_binaryNorm (u : ℤ × ℤ) :
    (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 ≤ 2 * (binaryNorm u : ℝ) := by
  dsimp [binaryNorm]
  push_cast
  nlinarith [sq_nonneg ((u.1 : ℝ) - u.2)]

/-- A term of the actual binary lattice sum, with `q = exp(2πiτ)`. -/
def thetaTerm (u : ℤ × ℤ) (τ : ℂ) : ℂ :=
  cexp (2 * π * I * (binaryNorm u : ℂ) * τ)

def theta (w : ℤ × ℤ → ℂ) (τ : ℍ) : ℂ :=
  ∑' u : ℤ × ℤ, w u * thetaTerm u τ

theorem norm_thetaTerm (u : ℤ × ℤ) (τ : ℂ) :
    ‖thetaTerm u τ‖ = Real.exp (-2 * π * (binaryNorm u : ℝ) * τ.im) := by
  simp [thetaTerm, Complex.norm_exp]

/-- A rank-one Gaussian majorant, already supplied by Mathlib's Jacobi estimates. -/
def gaussian (y : ℝ) (n : ℤ) : ℝ := Real.exp (-π * y * (n : ℝ) ^ 2)

theorem summable_gaussian {y : ℝ} (hy : 0 < y) : Summable (gaussian y) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hy 0).congr fun n => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  unfold gaussian
  congr 1
  ring

theorem summable_gaussian_product {y : ℝ} (hy : 0 < y) :
    Summable (fun u : ℤ × ℤ => gaussian y u.1 * gaussian y u.2) :=
  (summable_gaussian hy).mul_of_nonneg (summable_gaussian hy)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

theorem norm_thetaTerm_le {y : ℝ} (hy : 0 < y) (u : ℤ × ℤ) {τ : ℂ}
    (hτ : y ≤ τ.im) :
    ‖thetaTerm u τ‖ ≤ gaussian y u.1 * gaussian y u.2 := by
  rw [norm_thetaTerm, gaussian, gaussian, ← Real.exp_add, Real.exp_le_exp]
  have hQ : (0 : ℝ) ≤ binaryNorm u := by exact_mod_cast binaryNorm_nonneg u
  have hcoeff : -2 * π * (binaryNorm u : ℝ) ≤ 0 := by
    nlinarith [mul_nonneg Real.pi_pos.le hQ]
  have hfirst : -2 * π * (binaryNorm u : ℝ) * τ.im ≤
      -2 * π * (binaryNorm u : ℝ) * y :=
    mul_le_mul_of_nonpos_left hτ hcoeff
  refine hfirst.trans ?_
  have h := mul_le_mul_of_nonneg_left (sum_squares_le_twice_binaryNorm u)
    (mul_nonneg Real.pi_pos.le hy.le)
  nlinarith

theorem norm_weighted_thetaTerm_le (w : ℤ × ℤ → ℂ) {C y : ℝ} (hC : 0 ≤ C)
    (hw : ∀ u, ‖w u‖ ≤ C) (hy : 0 < y) (u : ℤ × ℤ) {τ : ℂ}
    (hτ : y ≤ τ.im) :
    ‖w u * thetaTerm u τ‖ ≤ C * (gaussian y u.1 * gaussian y u.2) := by
  rw [norm_mul]
  exact mul_le_mul (hw u) (norm_thetaTerm_le hy u hτ) (norm_nonneg _) hC

/-- Absolute convergence of the actual weighted Eisenstein binary theta sum. -/
theorem summable_weighted_thetaTerm (w : ℤ × ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ u, ‖w u‖ ≤ C) (τ : ℍ) :
    Summable (fun u : ℤ × ℤ => w u * thetaTerm u τ) :=
  ((summable_gaussian_product τ.im_pos).mul_left C).of_norm_bounded
    (fun u => norm_weighted_thetaTerm_le w hC hw τ.im_pos u le_rfl)

/-- Uniform convergence on each closed half-plane inside `ℍ`. -/
theorem hasSumUniformlyOn_theta (w : ℤ × ℤ → ℂ) {C y : ℝ} (hC : 0 ≤ C)
    (hw : ∀ u, ‖w u‖ ≤ C) (hy : 0 < y) :
    HasSumUniformlyOn (fun (u : ℤ × ℤ) (τ : ℍ) => w u * thetaTerm u τ)
      (theta w) {τ : ℍ | y ≤ τ.im} :=
  HasSumUniformlyOn.of_norm_le_summable ((summable_gaussian_product hy).mul_left C)
    (fun u _ hτ => norm_weighted_thetaTerm_le w hC hw hy u hτ)

/-- Holomorphy of the genuine lattice sum, proved by a summable Gaussian bound. -/
theorem differentiableOn_theta (w : ℤ × ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ u, ‖w u‖ ≤ C) :
    DifferentiableOn ℂ (theta w ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} := by
  intro z hz
  let U : Set ℂ := {v : ℂ | z.im / 2 < v.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ U := by
    change z.im / 2 < z.im
    exact half_lt_self hz
  have hdiff : DifferentiableOn ℂ
      (fun v : ℂ => ∑' u : ℤ × ℤ, w u * thetaTerm u v) U :=
    differentiableOn_tsum_of_summable_norm
      ((summable_gaussian_product (half_pos hz)).mul_left C)
      (fun u => by dsimp [thetaTerm]; fun_prop) hU
      (fun u v hv => norm_weighted_thetaTerm_le w hC hw (half_pos hz) u (le_of_lt hv))
  refine ((hdiff z hzU).differentiableAt (hU.mem_nhds hzU)).congr_of_eventuallyEq ?_
    |>.differentiableWithinAt
  filter_upwards [hU.mem_nhds hzU] with v hv
  have hv' : 0 < v.im := lt_trans (half_pos hz) hv
  simp [theta, UpperHalfPlane.ofComplex_apply_of_im_pos hv']

theorem mdifferentiable_theta (w : ℤ × ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ u, ‖w u‖ ≤ C) : MDiff (theta w) :=
  UpperHalfPlane.mdifferentiable_iff.mpr (differentiableOn_theta w hC hw)

theorem thetaTerm_add_one (u : ℤ × ℤ) (τ : ℂ) : thetaTerm u (τ + 1) = thetaTerm u τ := by
  have hperiod : cexp (2 * π * I * (binaryNorm u : ℂ)) = 1 := by
    rw [mul_comm _ (binaryNorm u : ℂ), exp_int_mul_two_pi_mul_I]
  simp only [thetaTerm, mul_add, mul_one, Complex.exp_add, hperiod, mul_one]

/-- The integral binary norm supplies the `T`-law for every weight. -/
theorem theta_add_one (w : ℤ × ℤ → ℂ) (τ : ℍ) :
    theta w (⟨(τ : ℂ) + 1, by simpa using τ.im_pos⟩ : ℍ) = theta w τ := by
  exact tsum_congr fun u => congrArg (w u * ·) (thetaTerm_add_one u τ)

/-- At infinity only the zero lattice vector survives. -/
theorem tendsto_theta_atImInfty (w : ℤ × ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ u, ‖w u‖ ≤ C) :
    Tendsto (theta w) UpperHalfPlane.atImInfty (𝓝 (w (0, 0))) := by
  have hlim : Tendsto (theta w) UpperHalfPlane.atImInfty
      (𝓝 (∑' u : ℤ × ℤ, if u = (0, 0) then w u else 0)) := by
    apply tendsto_tsum_of_dominated_convergence
      ((summable_gaussian_product (by norm_num : (0 : ℝ) < 1)).mul_left C)
    · intro u
      split_ifs with hu
      · subst u
        simp [thetaTerm, binaryNorm]
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        have hQ : (0 : ℝ) < binaryNorm u := by
          exact_mod_cast lt_of_le_of_ne (binaryNorm_nonneg u)
            (Ne.symm ((binaryNorm_eq_zero_iff u).not.mpr hu))
        have hcoeff : -2 * π * (binaryNorm u : ℝ) < 0 := by
          nlinarith [mul_pos Real.pi_pos hQ]
        have him : Tendsto UpperHalfPlane.im UpperHalfPlane.atImInfty atTop := tendsto_comap
        have hexp := Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg hcoeff)
        have hexpC : Tendsto
            (fun τ : ℍ => C * Real.exp (-2 * π * (binaryNorm u : ℝ) * τ.im))
            UpperHalfPlane.atImInfty (𝓝 0) := by
          simpa only [mul_zero, Function.comp_apply] using hexp.const_mul C
        refine squeeze_zero (fun _ => norm_nonneg _) (fun τ => ?_)
          hexpC
        rw [norm_mul, norm_thetaTerm]
        exact mul_le_mul_of_nonneg_right (hw u) (Real.exp_pos _).le
    · filter_upwards [(UpperHalfPlane.atImInfty_mem {τ : ℍ | 1 ≤ τ.im}).mpr
        ⟨1, fun _ h => h⟩] with τ hτ u
      exact norm_weighted_thetaTerm_le w hC hw (by norm_num : (0 : ℝ) < 1) u hτ
  simpa only [tsum_ite_eq] using hlim

/-- A zero weight at the origin proves decay at the cusp infinity.  Other cusps
still require the genuine modular-transformation argument. -/
theorem isZeroAtImInfty_theta (w : ℤ × ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ u, ‖w u‖ ≤ C) (hzero : w (0, 0) = 0) :
    UpperHalfPlane.IsZeroAtImInfty (theta w) := by
  simpa only [UpperHalfPlane.IsZeroAtImInfty, ZeroAtFilter, hzero] using
    tendsto_theta_atImInfty w hC hw

/-! ## The exact arithmetic and modularity requirements for the cubic modes -/

abbrev EisensteinInteger := NumberField.RingOfIntegers K

def integerZeta : EisensteinInteger := baseZeta_primitive.toInteger

def integerPoint (u : ℤ × ℤ) : EisensteinInteger := (u.1 : EisensteinInteger) + u.2 * integerZeta

theorem integerPoint_coe (u : ℤ × ℤ) : (integerPoint u : K) = latticePoint u := by
  have hz : algebraMap EisensteinInteger K integerZeta = baseZeta := rfl
  simp [integerPoint, latticePoint, hz]

/-- Multiplication in `ℤ[ζ₃]`, in the same two coordinates used by the theta sum. -/
def coordinateMul (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1 - u.2 * v.2)

theorem integerPoint_mul (u v : ℤ × ℤ) :
    integerPoint (coordinateMul u v) = integerPoint u * integerPoint v := by
  have hz : integerZeta ^ 2 + integerZeta + 1 = 0 := by
    apply Subtype.ext
    change baseZeta ^ 2 + baseZeta + 1 = 0
    apply Subtype.ext
    exact Cell.complexZeta_relation
  dsimp [integerPoint, coordinateMul]
  push_cast
  linear_combination -(u.2 * v.2 : EisensteinInteger) * hz

def residueWeight (M : ℕ) (w : ZMod M × ZMod M → ℂ) (u : ℤ × ℤ) : ℂ :=
  w ((u.1 : ZMod M), (u.2 : ZMod M))

/-- An actual residue Frobenius on the actual radical field over a prime ideal
of its literal Eisenstein integer ring.  The exponent is the actual ideal norm. -/
structure IsResidueFrobenius (P : Ideal EisensteinInteger) (A : ValuationSubring M3)
    (σ : DihedralThetaRealization.EisensteinGaloisGroup) : Prop where
  liesOver : ∀ a : EisensteinInteger,
    A.valuation (algebraMap K M3 (a : K)) < 1 ↔ a ∈ P
  preserves : ∀ z : M3, σ z ∈ A ↔ z ∈ A
  residue_power : ∀ z : A,
    A.valuation (σ (z : M3) - (z : M3) ^ Ideal.absNorm P) < 1

/-- The arithmetic bridge that is still needed: a finite residue weight must
agree with the literal `χ_q` on Frobenius at every allowed principal prime.
This is a named proposition, not an assumed reciprocity theorem. -/
def FrobeniusBinding (q : ℚ) (hq : q ≠ 0) (M : ℕ) (w : ZMod M × ZMod M → ℂ) : Prop :=
  ∀ u : ℤ × ℤ, ∀ P : Ideal EisensteinInteger,
    P = Ideal.span {integerPoint u} → P.IsMaximal →
    IsCoprime P (Ideal.span {(M : EisensteinInteger)}) →
    ∀ (A : ValuationSubring M3) (σ : DihedralThetaRealization.EisensteinGaloisGroup),
      IsResidueFrobenius P A σ →
      residueWeight M w u =
        DihedralThetaRealization.cubicCharacter q hq (Additive.ofMul σ)

/-- Finite residue data for the exact rational cubic character.  Existence of
this structure has not been proved here.  Its fields are explicit arithmetic
requirements; none is a cusp-form existence or modular-transformation premise. -/
structure CubicResidueDatum (q : ℚ) (hq : q ≠ 0) where
  modulus : ℕ
  modulus_pos : 0 < modulus
  weight : ZMod modulus × ZMod modulus → ℂ
  weight_zero : weight (0, 0) = 0
  weight_one : weight (1, 0) = 1
  weight_cubic : ∀ r, weight r = 0 ∨ weight r ^ 3 = 1
  weight_mul : ∀ u v : ℤ × ℤ,
    residueWeight modulus weight (coordinateMul u v) =
      residueWeight modulus weight u * residueWeight modulus weight v
  weight_neg : ∀ u : ℤ × ℤ,
    residueWeight modulus weight (-u.1, -u.2) = residueWeight modulus weight u
  weight_zeta : ∀ u : ℤ × ℤ,
    residueWeight modulus weight (-u.2, u.1 - u.2) = residueWeight modulus weight u
  weight_conjugate : ∀ u : ℤ × ℤ,
    residueWeight modulus weight (u.1 - u.2, -u.2) =
      conj (residueWeight modulus weight u)
  reciprocity : FrobeniusBinding q hq modulus weight

namespace CubicResidueDatum

variable {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq)

def liftedWeight : ℤ × ℤ → ℂ := residueWeight D.modulus D.weight

theorem liftedWeight_norm_le_one (u : ℤ × ℤ) : ‖D.liftedWeight u‖ ≤ 1 := by
  rcases D.weight_cubic ((u.1 : ZMod D.modulus), (u.2 : ZMod D.modulus)) with h | h
  · simp [liftedWeight, residueWeight, h]
  · have hn : ‖D.liftedWeight u‖ ^ 3 = (1 : ℝ) ^ 3 := by
      change ‖D.weight _‖ ^ 3 = (1 : ℝ) ^ 3
      rw [← norm_pow, h, norm_one, one_pow]
    exact le_of_eq ((show Odd (3 : ℕ) by decide).pow_injective hn)

@[simp] theorem liftedWeight_zero : D.liftedWeight (0, 0) = 0 := by
  simpa [liftedWeight, residueWeight] using D.weight_zero

/-- The genuine binary theta series, divided by the six Eisenstein units. -/
def normalizedTheta (τ : ℍ) : ℂ := (6 : ℂ)⁻¹ * theta D.liftedWeight τ

theorem mdifferentiable_normalizedTheta : MDiff D.normalizedTheta := by
  exact mdifferentiable_const.mul
    (mdifferentiable_theta D.liftedWeight (by norm_num : (0 : ℝ) ≤ 1)
      D.liftedWeight_norm_le_one)

theorem isZeroAtImInfty_normalizedTheta : UpperHalfPlane.IsZeroAtImInfty D.normalizedTheta := by
  change Tendsto (fun τ : ℍ => (6 : ℂ)⁻¹ * theta D.liftedWeight τ)
    UpperHalfPlane.atImInfty (𝓝 0)
  have h := (tendsto_theta_atImInfty D.liftedWeight (by norm_num : (0 : ℝ) ≤ 1)
    D.liftedWeight_norm_le_one).const_mul ((6 : ℂ)⁻¹)
  simpa only [liftedWeight_zero, mul_zero] using h

end CubicResidueDatum

/-- `Γ₁(N)` as the actual real matrix subgroup used by Mathlib modular forms. -/
def gamma1Real (N : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

open scoped ModularForm in
/-- Exactly the two remaining analytic laws for the genuine character theta
sum: congruence invariance and vanishing at every cusp.  This proposition is
not asserted for arbitrary finite weights or for the actual cubic data. -/
structure ThetaCuspLaws {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq) (N : ℕ) : Prop where
  slash_invariant : ∀ γ ∈ gamma1Real N, D.normalizedTheta ∣[(1 : ℤ)] γ = D.normalizedTheta
  zero_at_cusps : ∀ {c : OnePoint ℝ}, IsCusp c (gamma1Real N) → c.IsZeroAt D.normalizedTheta 1

/-- Conditional assembly into Mathlib's actual cusp-form type.  Holomorphy is
proved above; the exact finite-level and all-cusp laws remain visible inputs. -/
def cuspFormOfLaws {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq) (N : ℕ)
    (h : ThetaCuspLaws D N) : CuspForm (gamma1Real N) 1 where
  toFun := D.normalizedTheta
  slash_action_eq' := h.slash_invariant
  holo' := D.mdifferentiable_normalizedTheta
  zero_at_cusps' := h.zero_at_cusps

@[simp] theorem cuspFormOfLaws_apply {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq)
    (N : ℕ) (h : ThetaCuspLaws D N) (τ : ℍ) :
    cuspFormOfLaws D N h τ = (6 : ℂ)⁻¹ *
      ∑' u : ℤ × ℤ, D.weight ((u.1 : ZMod D.modulus), (u.2 : ZMod D.modulus)) *
        cexp (2 * π * I * (binaryNorm u : ℂ) * τ) := rfl

/-- A finite, nonvacuous good-prime observable of the actual cubic polynomial.
The coefficient equation is `den(q) r³ = num(q)` in the actual finite field. -/
def cubicRootCount (q : ℚ) (p : ℕ) (hp : p.Prime) : ℕ :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  ((Finset.univ : Finset (ZMod p)).filter fun r =>
    (q.den : ZMod p) * r ^ 3 = (q.num : ZMod p)).card

/-- The quadratic determinant at good primes of the Eisenstein field. -/
def eisensteinPrimeDeterminant (p : ℕ) : ℂ := if p % 3 = 1 then 1 else -1

/-- The precise public weight-one existence target.  It asks for Mathlib's
actual cusp form, the same genuine binary theta sum, a normalized q-expansion,
and the finite splitting-character coefficient at every good rational prime.
The explicit recurrence is the weight-one good-prime Hecke eigencondition.

The terminal construction proves this proposition for its selected labels. It neither assumes nor asserts
primitivity, conductor equality, or the stronger bad-prime Euler factors. -/
def ActualWeightOneModularity (q : ℚ) (hq : q ≠ 0) : Prop :=
  ∃ (N : ℕ) (D : CubicResidueDatum q hq) (f : CuspForm (gamma1Real N) 1),
    0 < N ∧ 3 * q.num.natAbs * q.den ∣ N ∧
    (∀ τ : ℍ, f τ = D.normalizedTheta τ) ∧
    (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff 1 = 1 ∧
    ∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ N →
      (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff p = (cubicRootCount q p hp : ℂ) - 1 ∧
      ∀ n : ℕ,
        (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff (p * n) +
            eisensteinPrimeDeterminant p *
              (if p ∣ n then (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff (n / p) else 0) =
          (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff p *
            (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff n

/-- The more general all-radicands CM theta statement, beyond the calibrated terminal family.
This is a definition of the goal, not an axiom or a theorem declaration. -/
def RationalCubicCMThetaTheorem : Prop :=
  ∀ (q : ℚ) (hq : q ≠ 0), DihedralThetaRealization.cubicCharacter q hq ≠ 0 →
    ActualWeightOneModularity q hq

end Langlands.EisensteinThetaSeries
