import Langlands.BrauerSpectrumSupport
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The actual dihedral representation behind a rational cubic mode

For the literal field `M₃ = ℚ(ζ₃, ∛q : q ∈ ℚ) ⊆ ℂ`, a rational nonzero
radicand `q` gives the phase `σ(∛q)/∛q`.  The matrices below are attached to
actual `ℚ`-automorphisms of that field, and not to a four-case local model.
Their restriction to the Eisenstein-fixing automorphisms is the sum of the
two inverse cubic characters; actual complex conjugation exchanges the two
coordinates and has determinant `-1`.

This is the arithmetic input to the CM theta correspondence.  This module
does not assert the missing analytic conclusion that these representations
are realized by weight-one cusp forms.  In particular, no cusp form, theta
modularity theorem, class-field reciprocity theorem, or Frobenius comparison
is introduced as an axiom or hidden in a structure field.
-/

noncomputable section

open scoped Matrix ComplexConjugate Classical

namespace Langlands.DihedralThetaRealization

open Langlands.RadicalField

/-- Actual automorphisms of the literal radical compositum over `ℚ`. -/
abbrev RationalGaloisGroup := M3 ≃ₐ[ℚ] M3

/-- Actual automorphisms fixing the literal Eisenstein base. -/
abbrev EisensteinGaloisGroup := M3 ≃ₐ[K] M3

/-- The actual Kummer phase of a rational radical under a rational automorphism. -/
def rationalPhase (q : ℚ) (σ : RationalGaloisGroup) : M3 :=
  σ (generator q) / generator q

theorem generator_ne_zero {q : ℚ} (hq : q ≠ 0) : generator q ≠ 0 := by
  intro h
  have hc : (q : M3) = 0 := by
    simpa only [h, zero_pow (by decide : 3 ≠ 0)] using (generator_cube q).symm
  exact hq (Rat.cast_eq_zero.mp hc)

theorem rationalPhase_cube (q : ℚ) (hq : q ≠ 0) (σ : RationalGaloisGroup) :
    rationalPhase q σ ^ 3 = 1 := by
  simp only [rationalPhase, div_pow, ← map_pow, generator_cube, map_ratCast]
  exact div_self (Rat.cast_ne_zero.mpr hq)

theorem rationalPhase_ne_zero (q : ℚ) (hq : q ≠ 0) (σ : RationalGaloisGroup) :
    rationalPhase q σ ≠ 0 := by
  exact div_ne_zero ((map_ne_zero σ).mpr (generator_ne_zero hq)) (generator_ne_zero hq)

@[simp] theorem rationalPhase_one (q : ℚ) (hq : q ≠ 0) :
    rationalPhase q 1 = 1 := by
  exact div_self (generator_ne_zero hq)

/-- The phase satisfies the literal twisted cocycle identity. -/
theorem rationalPhase_mul (q : ℚ) (hq : q ≠ 0) (σ τ : RationalGaloisGroup) :
    rationalPhase q (σ * τ) = rationalPhase q σ * σ (rationalPhase q τ) := by
  simp only [rationalPhase, AlgEquiv.mul_apply, map_div₀]
  field_simp [generator_ne_zero hq, (map_ne_zero σ).mpr (generator_ne_zero hq)]

theorem zeta_sq_ne_zeta : zeta ^ 2 ≠ zeta := by
  intro h
  have hz0 := zeta_primitive.ne_zero (by decide : 3 ≠ 0)
  have hz1 : zeta = 1 := mul_right_cancel₀ hz0 (by simpa only [pow_two, one_mul] using h)
  exact (Cell.zeta_ne_one zeta zeta_relation) hz1

theorem zeta_four : (zeta ^ 2) ^ 2 = zeta := by
  calc
    (zeta ^ 2) ^ 2 = zeta ^ 3 * zeta := by ring
    _ = zeta := by rw [zeta_primitive.pow_eq_one, one_mul]

/-- Every actual rational automorphism acts on `ζ₃` by one of its two conjugates. -/
theorem zeta_image_cases (σ : RationalGaloisGroup) :
    σ zeta = zeta ∨ σ zeta = zeta ^ 2 := by
  have hc : σ zeta ^ 3 = 1 := by rw [← map_pow, zeta_primitive.pow_eq_one, map_one]
  rcases Conjugation.cubic_phase_cases zeta (σ zeta) zeta_relation hc with h | h | h
  · have hz : σ zeta = σ 1 := h.trans (map_one σ).symm
    exact False.elim ((Cell.zeta_ne_one zeta zeta_relation) (σ.injective hz))
  · exact Or.inl h
  · exact Or.inr h

theorem map_cubic_phase_of_fixes_zeta (σ : RationalGaloisGroup)
    (hσ : σ zeta = zeta) {ε : M3} (hε : ε ^ 3 = 1) : σ ε = ε := by
  rcases Conjugation.cubic_phase_cases zeta ε zeta_relation hε with rfl | rfl | rfl
  · exact map_one σ
  · exact hσ
  · rw [map_pow, hσ]

theorem map_cubic_phase_of_moves_zeta (σ : RationalGaloisGroup)
    (hσ : σ zeta ≠ zeta) {ε : M3} (hε : ε ^ 3 = 1) : σ ε = ε⁻¹ := by
  have hz : σ zeta = zeta ^ 2 := (zeta_image_cases σ).resolve_left hσ
  exact Conjugation.conjugate_cubic_phase σ.toRingEquiv zeta ε zeta_relation hz hε

theorem rationalPhase_mul_of_fixes_zeta (q : ℚ) (hq : q ≠ 0)
    (σ τ : RationalGaloisGroup) (hσ : σ zeta = zeta) :
    rationalPhase q (σ * τ) = rationalPhase q σ * rationalPhase q τ := by
  rw [rationalPhase_mul q hq,
    map_cubic_phase_of_fixes_zeta σ hσ (rationalPhase_cube q hq τ)]

theorem rationalPhase_mul_of_moves_zeta (q : ℚ) (hq : q ≠ 0)
    (σ τ : RationalGaloisGroup) (hσ : σ zeta ≠ zeta) :
    rationalPhase q (σ * τ) = rationalPhase q σ * (rationalPhase q τ)⁻¹ := by
  rw [rationalPhase_mul q hq,
    map_cubic_phase_of_moves_zeta σ hσ (rationalPhase_cube q hq τ)]

theorem mul_fixes_zeta_iff (σ τ : RationalGaloisGroup) :
    (σ * τ) zeta = zeta ↔ (σ zeta = zeta ↔ τ zeta = zeta) := by
  rcases zeta_image_cases σ with hσ | hσ <;>
    rcases zeta_image_cases τ with hτ | hτ
  · simp [AlgEquiv.mul_apply, hσ, hτ]
  · simp [AlgEquiv.mul_apply, hσ, hτ, zeta_sq_ne_zeta]
  · simp [AlgEquiv.mul_apply, hσ, hτ, zeta_sq_ne_zeta]
  · simp [AlgEquiv.mul_apply, hσ, hτ, zeta_sq_ne_zeta, zeta_four]

/-- The explicit induced matrix for the actual rational radical. -/
def dihedralMatrix (q : ℚ) (σ : RationalGaloisGroup) : Matrix (Fin 2) (Fin 2) ℂ :=
  let ε : ℂ := (rationalPhase q σ : ℂ)
  if σ zeta = zeta then !![ε, 0; 0, ε⁻¹] else !![0, ε; ε⁻¹, 0]

@[simp] theorem dihedralMatrix_one (q : ℚ) (hq : q ≠ 0) :
    dihedralMatrix q 1 = 1 := by
  simp only [dihedralMatrix, AlgEquiv.one_apply, ↓reduceIte, rationalPhase_one q hq,
    OneMemClass.coe_one, inv_one]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem dihedralMatrix_mul (q : ℚ) (hq : q ≠ 0) (σ τ : RationalGaloisGroup) :
    dihedralMatrix q (σ * τ) = dihedralMatrix q σ * dihedralMatrix q τ := by
  by_cases hσ : σ zeta = zeta <;> by_cases hτ : τ zeta = zeta
  · have hστ : (σ * τ) zeta = zeta := (mul_fixes_zeta_iff σ τ).mpr (by simp [hσ, hτ])
    rw [dihedralMatrix, if_pos hστ, rationalPhase_mul_of_fixes_zeta q hq σ τ hσ]
    simp [dihedralMatrix, hσ, hτ, mul_inv_rev, mul_comm]
  · have hστ : (σ * τ) zeta ≠ zeta := fun h =>
      hτ (((mul_fixes_zeta_iff σ τ).mp h).mp hσ)
    rw [dihedralMatrix, if_neg hστ, rationalPhase_mul_of_fixes_zeta q hq σ τ hσ]
    simp [dihedralMatrix, hσ, hτ, mul_inv_rev, mul_comm]
  · have hστ : (σ * τ) zeta ≠ zeta := fun h =>
      hσ (((mul_fixes_zeta_iff σ τ).mp h).mpr hτ)
    rw [dihedralMatrix, if_neg hστ, rationalPhase_mul_of_moves_zeta q hq σ τ hσ]
    simp [dihedralMatrix, hσ, hτ, mul_inv_rev, mul_comm]
  · have hστ : (σ * τ) zeta = zeta := (mul_fixes_zeta_iff σ τ).mpr (by simp [hσ, hτ])
    rw [dihedralMatrix, if_pos hστ, rationalPhase_mul_of_moves_zeta q hq σ τ hσ]
    simp [dihedralMatrix, hσ, hτ, mul_inv_rev, mul_comm]

/-- An actual two-dimensional representation, not merely its trace table. -/
def dihedralRepresentation (q : ℚ) (hq : q ≠ 0) :
    RationalGaloisGroup →* Matrix.GeneralLinearGroup (Fin 2) ℂ where
  toFun σ :=
    { val := dihedralMatrix q σ
      inv := dihedralMatrix q σ⁻¹
      val_inv := by rw [← dihedralMatrix_mul q hq, mul_inv_cancel, dihedralMatrix_one q hq]
      inv_val := by rw [← dihedralMatrix_mul q hq, inv_mul_cancel, dihedralMatrix_one q hq] }
  map_one' := Units.ext (dihedralMatrix_one q hq)
  map_mul' σ τ := Units.ext (dihedralMatrix_mul q hq σ τ)

/-- Complex conjugation on the actual field, as a rational algebra automorphism. -/
def rationalConjugation : RationalGaloisGroup :=
  { conjugation with commutes' := fun q => map_ratCast conjugation q }

theorem rationalConjugation_zeta : rationalConjugation zeta = zeta ^ 2 :=
  conjugation_zeta

@[simp] theorem rationalPhase_conjugation (q : ℚ) (hq : q ≠ 0) :
    rationalPhase q rationalConjugation = 1 := by
  change conjugation (generator q) / generator q = 1
  rw [conjugation_generator, div_self (generator_ne_zero hq)]

/-- The representation is odd at ordinary complex conjugation. -/
theorem dihedralMatrix_conjugation (q : ℚ) (hq : q ≠ 0) :
    dihedralMatrix q rationalConjugation = !![0, 1; 1, 0] := by
  simp [dihedralMatrix, rationalConjugation_zeta, zeta_sq_ne_zeta,
    rationalPhase_conjugation q hq]

theorem dihedralRepresentation_conjugation_det (q : ℚ) (hq : q ≠ 0) :
    ((dihedralRepresentation q hq rationalConjugation :
      Matrix (Fin 2) (Fin 2) ℂ)).det = -1 := by
  change (dihedralMatrix q rationalConjugation).det = -1
  rw [dihedralMatrix_conjugation q hq, Matrix.det_fin_two]
  norm_num

theorem dihedralRepresentation_conjugation_trace (q : ℚ) (hq : q ≠ 0) :
    ((dihedralRepresentation q hq rationalConjugation :
      Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
  change (dihedralMatrix q rationalConjugation).trace = 0
  rw [dihedralMatrix_conjugation q hq, Matrix.trace_fin_two]
  norm_num

theorem eisenstein_fixes_zeta (σ : EisensteinGaloisGroup) :
    (σ.restrictScalars ℚ) zeta = zeta := σ.commutes baseZeta

/-- Inversion by actual complex conjugation forces these automorphisms to commute. -/
theorem eisensteinGaloisGroup_mul_comm (σ τ : EisensteinGaloisGroup) : σ * τ = τ * σ := by
  have hi (a b : EisensteinGaloisGroup) : (a * b).symm = a.symm * b.symm := by
    apply AlgEquiv.ext
    intro x
    change (a * b).symm x = a.symm (b.symm x)
    rw [← conjugation_inversion (a * b) x,
      ← conjugation_inversion a (b.symm x), ← conjugation_inversion b x]
    simp only [AlgEquiv.mul_apply, conjugation_involutive]
  have h := hi σ⁻¹ τ⁻¹
  change (σ⁻¹ * τ⁻¹)⁻¹ = (σ⁻¹)⁻¹ * (τ⁻¹)⁻¹ at h
  simpa only [mul_inv_rev, inv_inv] using h.symm

instance eisensteinGaloisGroup_commGroup : CommGroup EisensteinGaloisGroup :=
  { (inferInstance : Group EisensteinGaloisGroup) with
    mul_comm := eisensteinGaloisGroup_mul_comm }

/-- The literal rational cubic character on the actual Eisenstein Galois group.
`Additive` is only the type convention used by the Fourier coefficient API. -/
def cubicCharacter (q : ℚ) (hq : q ≠ 0) : AddChar (Additive EisensteinGaloisGroup) ℂ where
  toFun σ := (rationalPhase q (σ.toMul.restrictScalars ℚ) : ℂ)
  map_zero_eq_one' := by
    change (rationalPhase q 1 : ℂ) = 1
    rw [rationalPhase_one q hq]
    rfl
  map_add_eq_mul' σ τ := by
    change (rationalPhase q ((σ.toMul.restrictScalars ℚ) * (τ.toMul.restrictScalars ℚ)) : ℂ) = _
    rw [rationalPhase_mul_of_fixes_zeta q hq _ _ (eisenstein_fixes_zeta σ.toMul)]
    rfl

theorem cubicCharacter_cube (q : ℚ) (hq : q ≠ 0) (σ : Additive EisensteinGaloisGroup) :
    cubicCharacter q hq σ ^ 3 = 1 := by
  change (rationalPhase q (σ.toMul.restrictScalars ℚ) : ℂ) ^ 3 = 1
  exact_mod_cast rationalPhase_cube q hq (σ.toMul.restrictScalars ℚ)

/-- Restriction of the actual representation is `χ_q ⊕ χ_q⁻¹`. -/
theorem dihedralRepresentation_eisenstein (q : ℚ) (hq : q ≠ 0)
    (σ : EisensteinGaloisGroup) :
    (dihedralRepresentation q hq (σ.restrictScalars ℚ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![cubicCharacter q hq (Additive.ofMul σ), 0;
        0, (cubicCharacter q hq (Additive.ofMul σ))⁻¹] := by
  change dihedralMatrix q (σ.restrictScalars ℚ) = _
  rw [dihedralMatrix, if_pos (eisenstein_fixes_zeta σ)]
  rfl

theorem dihedralRepresentation_eisenstein_trace (q : ℚ) (hq : q ≠ 0)
    (σ : EisensteinGaloisGroup) :
    ((dihedralRepresentation q hq (σ.restrictScalars ℚ) :
      Matrix (Fin 2) (Fin 2) ℂ)).trace =
      cubicCharacter q hq (Additive.ofMul σ) +
        (cubicCharacter q hq (Additive.ofMul σ))⁻¹ := by
  rw [dihedralRepresentation_eisenstein, Matrix.trace_fin_two]
  rfl

theorem cubic_eq_one_of_eq_inv {ε : ℂ} (hc : ε ^ 3 = 1) (hi : ε = ε⁻¹) : ε = 1 := by
  have he : ε ≠ 0 := by intro h; simp [h] at hc
  have hs : ε ^ 2 = 1 := by
    calc
      ε ^ 2 = ε * ε := pow_two ε
      _ = ε⁻¹ * ε := by rw [← hi]
      _ = 1 := inv_mul_cancel₀ he
  calc
    ε = ε ^ 3 := by rw [pow_succ, hs, one_mul]
    _ = 1 := hc

/-- A nontrivial actual cubic character is distinct from its inverse. -/
theorem cubicCharacter_ne_inverse (q : ℚ) (hq : q ≠ 0)
    (hχ : cubicCharacter q hq ≠ 0) : cubicCharacter q hq ≠ -cubicCharacter q hq := by
  intro hi
  apply hχ
  ext σ
  have he : cubicCharacter q hq σ = (cubicCharacter q hq σ)⁻¹ := by
    simpa only [AddChar.neg_apply'] using DFunLike.congr_fun hi σ
  exact cubic_eq_one_of_eq_inv (cubicCharacter_cube q hq σ) he

/-- Real cube roots retain division exactly, including the totalized zero cases. -/
theorem generator_div (q r : ℚ) : generator (q / r) = generator q / generator r := by
  have hreal : realRationalCubeRoot (q / r) =
      realRationalCubeRoot q / realRationalCubeRoot r := by
    apply (show Odd (3 : ℕ) by decide).pow_injective
    change realRationalCubeRoot (q / r) ^ 3 =
      (realRationalCubeRoot q / realRationalCubeRoot r) ^ 3
    rw [div_pow, realRationalCubeRoot_cube, realRationalCubeRoot_cube,
      realRationalCubeRoot_cube, Rat.cast_div]
  apply Subtype.ext
  change (realRationalCubeRoot (q / r) : ℂ) =
    (realRationalCubeRoot q : ℂ) / (realRationalCubeRoot r : ℂ)
  exact_mod_cast hreal

theorem rationalPhase_div (q r : ℚ) (σ : RationalGaloisGroup) :
    rationalPhase (q / r) σ = rationalPhase q σ / rationalPhase r σ := by
  simp only [rationalPhase, generator_div, map_div₀, div_div_div_comm]

/-- The canonical action on the actual field; there is no separately supplied model action. -/
def canonicalKummerAction : BrauerSpectrumSupport.KummerAction
    (Additive EisensteinGaloisGroup) where
  toFun σ := σ.toAdd.toMul
  map_one' := rfl
  map_mul' _ _ := rfl

theorem canonical_radicalCharacter_eq (q : ℚ) (hq : q ≠ 0) :
    BrauerSpectrumSupport.radicalCharacter canonicalKummerAction q hq =
      cubicCharacter q hq := by
  ext σ
  rfl

/-- The global label is the ratio of the literal mark radicands, before payment of constants. -/
theorem markRatioCharacter_eq_cubicCharacter (x : ℚ) (hx : 5 ≤ x) (a b : Fin 4) :
    BrauerSpectrumSupport.markRatioCharacter canonicalKummerAction x hx a b =
      cubicCharacter (BrauerSpectrumSupport.markCube x a / BrauerSpectrumSupport.markCube x b)
        (div_ne_zero (BrauerSpectrumSupport.markCube_pos hx a).ne'
          (BrauerSpectrumSupport.markCube_pos hx b).ne') := by
  ext σ
  rw [BrauerSpectrumSupport.markRatioCharacter_apply]
  change _ = (rationalPhase
    (BrauerSpectrumSupport.markCube x a / BrauerSpectrumSupport.markCube x b)
    (σ.toMul.restrictScalars ℚ) : ℂ)
  rw [rationalPhase_div]
  rfl

/-- The actual representation attached to the literal global mark-ratio mode. -/
def markRatioRepresentation (x : ℚ) (hx : 5 ≤ x) (a b : Fin 4) :
    RationalGaloisGroup →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  dihedralRepresentation
    (BrauerSpectrumSupport.markCube x a / BrauerSpectrumSupport.markCube x b)
    (div_ne_zero (BrauerSpectrumSupport.markCube_pos hx a).ne'
      (BrauerSpectrumSupport.markCube_pos hx b).ne')

/-- The restriction trace is exactly the original Fourier label plus its inverse. -/
theorem markRatioRepresentation_eisenstein_trace (x : ℚ) (hx : 5 ≤ x) (a b : Fin 4)
    (σ : EisensteinGaloisGroup) :
    ((markRatioRepresentation x hx a b (σ.restrictScalars ℚ) :
      Matrix (Fin 2) (Fin 2) ℂ)).trace =
      BrauerSpectrumSupport.markRatioCharacter canonicalKummerAction x hx a b
        (Additive.ofMul σ) +
      (BrauerSpectrumSupport.markRatioCharacter canonicalKummerAction x hx a b
        (Additive.ofMul σ))⁻¹ := by
  rw [markRatioCharacter_eq_cubicCharacter]
  exact dihedralRepresentation_eisenstein_trace _ _ σ

theorem markRatioRepresentation_conjugation_det (x : ℚ) (hx : 5 ≤ x) (a b : Fin 4) :
    ((markRatioRepresentation x hx a b rationalConjugation :
      Matrix (Fin 2) (Fin 2) ℂ)).det = -1 :=
  dihedralRepresentation_conjugation_det _ _

/-- The chosen real root of a rational cube is that rational number, with its sign. -/
theorem generator_rat_cube (s : ℚ) : generator (s ^ 3) = (s : M3) := by
  have hreal : realRationalCubeRoot (s ^ 3) = (s : ℝ) := by
    apply (show Odd (3 : ℕ) by decide).pow_injective
    change realRationalCubeRoot (s ^ 3) ^ 3 = (s : ℝ) ^ 3
    rw [realRationalCubeRoot_cube, Rat.cast_pow]
  apply Subtype.ext
  change (realRationalCubeRoot (s ^ 3) : ℂ) = (s : ℂ)
  exact_mod_cast hreal

/-- Multiplying the radicand by a rational cube preserves the actual phase. -/
theorem rationalPhase_mul_rat_cube (q : ℚ) (hq : q ≠ 0) (s : ℚ) (hs : s ≠ 0)
    (σ : RationalGaloisGroup) : rationalPhase (q * s ^ 3) σ = rationalPhase q σ := by
  simp only [rationalPhase, generator_mul, generator_rat_cube, map_mul, map_ratCast]
  field_simp [generator_ne_zero hq, Rat.cast_ne_zero.mpr hs]

/-- Cube-equivalent representatives give the same literal cubic Fourier character. -/
theorem cubicCharacter_mul_rat_cube (q : ℚ) (hq : q ≠ 0) (s : ℚ) (hs : s ≠ 0) :
    cubicCharacter (q * s ^ 3) (mul_ne_zero hq (pow_ne_zero 3 hs)) =
      cubicCharacter q hq := by
  ext σ
  change (rationalPhase (q * s ^ 3) (σ.toMul.restrictScalars ℚ) : ℂ) =
    (rationalPhase q (σ.toMul.restrictScalars ℚ) : ℂ)
  rw [rationalPhase_mul_rat_cube q hq s hs]

/-- The full matrices, rather than only traces, are unchanged by rational cubes. -/
theorem dihedralRepresentation_mul_rat_cube (q : ℚ) (hq : q ≠ 0) (s : ℚ) (hs : s ≠ 0) :
    dihedralRepresentation (q * s ^ 3) (mul_ne_zero hq (pow_ne_zero 3 hs)) =
      dihedralRepresentation q hq := by
  apply MonoidHom.ext
  intro σ
  apply Units.ext
  change dihedralMatrix (q * s ^ 3) σ = dihedralMatrix q σ
  simp only [dihedralMatrix, rationalPhase_mul_rat_cube q hq s hs]

/-- In particular an integer representative, when supplied, retains the exact mode. -/
theorem cubicCharacter_eq_integer_representative (q : ℚ) (hq : q ≠ 0)
    (A : ℤ) (hA : A ≠ 0) (s : ℚ) (hs : s ≠ 0) (hrep : q = (A : ℚ) * s ^ 3) :
    cubicCharacter q hq = cubicCharacter (A : ℚ) (Int.cast_ne_zero.mpr hA) := by
  subst q
  exact cubicCharacter_mul_rat_cube (A : ℚ) (Int.cast_ne_zero.mpr hA) s hs

/-- The exact integer representative needed when the actual mode has valuation
`-3` at three: the separate arithmetic input is that `27q` has numerator and
denominator prime to three.  No factorization or cube-free oracle is used. -/
theorem exists_integer_representative_of_scaled_three_units (q : ℚ)
    (hnum : ¬ (3 : ℤ) ∣ (27 * q).num)
    (hden : ¬ (3 : ℤ) ∣ ((27 * q).den : ℤ)) :
    ∃ (A : ℤ) (s : ℚ), A ≠ 0 ∧ ¬ (3 : ℤ) ∣ A ∧ s ≠ 0 ∧ q = (A : ℚ) * s ^ 3 := by
  let z : ℚ := 27 * q
  let A : ℤ := z.num * (z.den : ℤ) ^ 2
  let s : ℚ := 1 / (3 * (z.den : ℚ))
  have hN : z.num ≠ 0 := fun h => hnum (h ▸ dvd_zero 3)
  have hD : (z.den : ℤ) ≠ 0 := by exact_mod_cast z.den_ne_zero
  have hDQ : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
  have hp : Prime (3 : ℤ) := by norm_num
  refine ⟨A, s, mul_ne_zero hN (pow_ne_zero 2 hD), ?_,
    div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hDQ), ?_⟩
  · intro h
    rcases hp.dvd_or_dvd h with h | h
    · exact hnum h
    · exact hden (hp.dvd_of_dvd_pow h)
  · calc
      q = z / 27 := by dsimp [z]; ring
      _ = ((z.num : ℚ) / (z.den : ℚ)) / 27 :=
        congrArg (fun t : ℚ => t / 27) (Rat.num_div_den z).symm
      _ = (A : ℚ) * s ^ 3 := by
        dsimp [A, s]
        push_cast
        field_simp [hDQ]
        ring

end Langlands.DihedralThetaRealization
