import Langlands.ThetaModularTransform
import Langlands.EisensteinThetaCoefficients
import Langlands.ThetaCongruenceKernel
import Langlands.ThetaWordDescent
import Langlands.ThetaWeilMatrices
import Langlands.WeilCongruence

/-!
# Analytic consequences for the actual Eisenstein theta

The vector-theta S and T transformations are the transformations of the
literal scaled lattice sum.  The all-cusp result below uses an explicit
norm-one symmetry whose eigenvalue is nontrivial.  Congruence invariance and
the arithmetic production of this symmetry are separate obligations.
-/

noncomputable section

open scoped ModularForm Matrix MatrixGroups
open UpperHalfPlane

namespace Langlands.EisensteinThetaModularity

open EisensteinThetaSeries EisensteinDiscriminantModule ThetaCuspSymmetry
open DiscriminantTheta ThetaModularTransform
open ThetaCongruenceKernel

section DiscriminantWeil

variable (M : ℕ) [NeZero M]

/-- The actual matrices appearing in the vector-theta S and T laws. -/
def SMatrix : Matrix (D M) (D M) ℂ :=
  fourierMatrix (pairCharacterHom M) (thetaSScalar M)

def TMatrix : Matrix (D M) (D M) ℂ := phaseMatrix (qPhase M)

def WMatrix (a b : D M) : Matrix (D M) (D M) ℂ :=
  weyl (pairCharacterHom M) (half M) a b

theorem SMatrix_mulVec (f : D M → ℂ) :
    (SMatrix M).mulVec f =
      gaussTransform (fun x y => (bPhase M x y)⁻¹) (thetaSScalar M) f := by
  funext x
  change (∑ y : D M, (thetaSScalar M * bPhase M (-x) y) * f y) =
      thetaSScalar M * ∑ y : D M, (bPhase M x y)⁻¹ * f y
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [bPhase_neg_left]
  ring

theorem TMatrix_mulVec (f : D M → ℂ) :
    (TMatrix M).mulVec f = phaseTransform (qPhase M) 1 f := by
  funext x
  change (Matrix.diagonal (qPhase M)).mulVec f x = (qPhase M x) ^ (1 : ℤ) * f x
  rw [Matrix.mulVec_diagonal, zpow_one]

theorem SMatrix_neg (i j : D M) : SMatrix M (-i) (-j) = SMatrix M i j := by
  change thetaSScalar M * bPhase M (-(-i)) (-j) =
    thetaSScalar M * bPhase M (-i) j
  rw [neg_neg]
  have h : bPhase M (-i) j = bPhase M i (-j) := by
    change (pairCharacterHom M (-i)) j = (pairCharacterHom M i) (-j)
    rw [map_neg, AddChar.neg_apply]
  rw [h]

theorem TMatrix_neg (i j : D M) : TMatrix M (-i) (-j) = TMatrix M i j := by
  classical
  simp [TMatrix, phaseMatrix, Matrix.diagonal_apply, qPhase_neg]

/-- The generator covariance is literal, including the half-pairing factor. -/
theorem SMatrix_weyl (hodd : Odd M) (a b : D M) :
    SMatrix M * WMatrix M a b = WMatrix M b (-a) * SMatrix M := by
  exact fourier_mul_weyl (pairCharacterHom M) (pairCharacterHom_symmetric M)
    (half M) (half_add_self M hodd) (thetaSScalar M) a b

theorem TMatrix_weyl (hodd : Odd M) (a b : D M) :
    TMatrix M * WMatrix M a b = WMatrix M a (a + b) * TMatrix M := by
  apply phase_mul_weyl (pairCharacterHom M) (half M) (qPhase M) (qPhase_polar M)
  exact quadratic_eq_half_pairing (pairCharacterHom M) (qPhase M)
    (qPhase_zero M) (qPhase_neg M) (qPhase_polar M) (half M) (half_add_self M hodd)

theorem thetaSScalar_ne_zero : thetaSScalar M ≠ 0 := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  have hroot : (3 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hroot)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm))

theorem qPhase_ne_zero (x : D M) : qPhase M x ≠ 0 :=
  (ZMod.stdAddChar.val_isUnit (quadraticNumerator M x)).ne_zero

def coordinateVector (d : D M) : D M → ℂ := fun x => if x = d then 1 else 0

/-- The analytic vector consists of the actual coordinate theta functions. -/
def thetaVector (τ : ℍ) : D M → ℂ := fun d => vectorTheta M (coordinateVector M d) τ

theorem vectorTheta_eq_thetaVector_sum (f : D M → ℂ) (τ : ℍ) :
    vectorTheta M f τ = ∑ d : D M, f d * thetaVector M τ d := by
  classical
  have hf : f = fun x => ∑ d : D M, f d * coordinateVector M d x := by
    funext x
    simp [coordinateVector, Finset.sum_ite_eq]
  calc
    _ = vectorTheta M (fun x => ∑ d : D M, f d * coordinateVector M d x) τ :=
      congrArg (fun g => vectorTheta M g τ) hf
    _ = _ := by rw [vectorTheta_sum]; rfl

theorem gauss_coordinateVector (c : ℂ) (d x : D M) :
    gaussTransform (fun x y => (bPhase M x y)⁻¹) c (coordinateVector M d) x =
      c * (bPhase M x d)⁻¹ := by
  classical
  unfold gaussTransform coordinateVector
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The coordinate vector transforms by the same matrix, with the symmetry
of the discriminant pairing fixing the transpose convention. -/
theorem thetaVector_S (τ : ℍ) :
    (fun d : D M => (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] ModularGroup.S) τ) =
      (SMatrix M).mulVec (thetaVector M τ) := by
  funext d
  rw [vectorTheta_S, vectorTheta_eq_thetaVector_sum]
  change (∑ x : D M, gaussTransform (fun x y => (bPhase M x y)⁻¹)
      (thetaSScalar M) (coordinateVector M d) x * thetaVector M τ x) =
    ∑ x : D M, (thetaSScalar M * bPhase M (-d) x) * thetaVector M τ x
  apply Finset.sum_congr rfl
  intro x hx
  rw [gauss_coordinateVector, bPhase_neg_left]
  have hsym : bPhase M x d = bPhase M d x := by
    simp [bPhase, pairingNumerator_comm]
  rw [hsym]

theorem thetaVector_T (τ : ℍ) :
    (fun d : D M => (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] ModularGroup.T) τ) =
      (TMatrix M).mulVec (thetaVector M τ) := by
  classical
  funext d
  rw [vectorTheta_T, vectorTheta_eq_thetaVector_sum, TMatrix_mulVec]
  simp [phaseTransform, coordinateVector, Finset.sum_ite_eq']

/-- A constant matrix on the coordinate theta functions commutes with a
subsequent slash action. -/
theorem thetaVector_slash_mul (g h : SL(2, ℤ)) (A : Matrix (D M) (D M) ℂ)
    (hg : ∀ τ : ℍ,
      (fun d : D M => (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] g) τ) =
        A.mulVec (thetaVector M τ)) (τ : ℍ) :
    (fun d : D M => (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] (g * h)) τ) =
      A.mulVec (fun d : D M => (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] h) τ) := by
  have hrow (d : D M) : (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] g) =
      ∑ j : D M, A d j • vectorTheta M (coordinateVector M j) := by
    funext z
    have hz := congrFun (hg z) d
    simpa [thetaVector, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hz
  funext d
  rw [SlashAction.slash_mul, hrow]
  simp [Matrix.mulVec, dotProduct, SlashAction.sum_slash, ModularForm.SL_smul_slash]

/-- The S and T laws propagate to all words, including inverse letters. -/
theorem thetaVector_word_abstract
    (R : FreeGroup Bool →* (Matrix (D M) (D M) ℂ)ˣ)
    (hS : (R (FreeGroup.of false) : Matrix (D M) (D M) ℂ) = SMatrix M)
    (hT : (R (FreeGroup.of true) : Matrix (D M) (D M) ℂ) = TMatrix M)
    (w : FreeGroup Bool) (τ : ℍ) :
    (fun d : D M =>
      (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] ThetaWordDescent.modularWord w) τ) =
      (R w : Matrix (D M) (D M) ℂ).mulVec (thetaVector M τ) := by
  have key (a : FreeGroup Bool) : ∀ z : ℍ,
      (fun d : D M =>
        (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] ThetaWordDescent.modularWord a) z) =
        (R a : Matrix (D M) (D M) ℂ).mulVec (thetaVector M z) := by
    induction a using FreeGroup.induction_on with
    | one =>
      intro z
      simp only [map_one, Units.val_one, Matrix.one_mulVec, SlashAction.slash_one]
      rfl
    | of b =>
      cases b with
      | false =>
        intro z
        simpa only [ThetaWordDescent.modularWord_false, hS] using thetaVector_S M z
      | true =>
        intro z
        simpa only [ThetaWordDescent.modularWord_true, hT] using thetaVector_T M z
    | mul a b ha hb =>
      intro z
      have hc := thetaVector_slash_mul M (ThetaWordDescent.modularWord a)
        (ThetaWordDescent.modularWord b) (R a : Matrix (D M) (D M) ℂ) ha z
      rw [hb z] at hc
      simpa only [map_mul, Units.val_mul, Matrix.mulVec_mulVec] using hc
    | inv_of b _ =>
      intro z
      let a : FreeGroup Bool := FreeGroup.of b
      let g : SL(2, ℤ) := ThetaWordDescent.modularWord a
      let U : (Matrix (D M) (D M) ℂ)ˣ := R a
      have hgen : ∀ z : ℍ,
          (fun d : D M => (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] g) z) =
            (U : Matrix (D M) (D M) ℂ).mulVec (thetaVector M z) := by
        cases b with
        | false =>
          intro v
          simpa only [g, a, ThetaWordDescent.modularWord_false, U, hS] using thetaVector_S M v
        | true =>
          intro v
          simpa only [g, a, ThetaWordDescent.modularWord_true, U, hT] using thetaVector_T M v
      have hcancel := thetaVector_slash_mul M g g⁻¹ (U : Matrix (D M) (D M) ℂ) hgen z
      have hsys : (U : Matrix (D M) (D M) ℂ).mulVec
          (fun d : D M => (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] g⁻¹) z) =
          thetaVector M z := by
        change (U : Matrix (D M) (D M) ℂ).mulVec
            (fun d : D M => (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] g⁻¹) z) =
            (fun d : D M => vectorTheta M (coordinateVector M d) z)
        simpa using hcancel.symm
      have hinv := congrArg (fun v : D M → ℂ =>
        ((U⁻¹ : (Matrix (D M) (D M) ℂ)ˣ) : Matrix (D M) (D M) ℂ).mulVec v) hsys
      have hmul :
          ((U⁻¹ : (Matrix (D M) (D M) ℂ)ˣ) : Matrix (D M) (D M) ℂ) *
            (U : Matrix (D M) (D M) ℂ) = 1 := by
        simpa only [Units.val_mul, Units.val_one] using
          congrArg (fun v : (Matrix (D M) (D M) ℂ)ˣ => (v : Matrix (D M) (D M) ℂ))
            (inv_mul_cancel U)
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at hinv
      simpa only [g, a, U, map_inv] using hinv
  exact key w τ

def SUnit : (Matrix (D M) (D M) ℂ)ˣ :=
  ThetaWeilMatrices.fourierUnit (pairCharacterHom M) (pairCharacter_injective M)
    (pairCharacterHom_symmetric M) (thetaSScalar M) (thetaSScalar_ne_zero M)

def TUnit : (Matrix (D M) (D M) ℂ)ˣ :=
  ThetaWeilMatrices.phaseUnit (qPhase M) (qPhase_ne_zero M)

/-- The finite word representation with the literal analytic generator
matrices.  Descent to the modular group is a separate statement. -/
def wordRep : FreeGroup Bool →* (Matrix (D M) (D M) ℂ)ˣ :=
  FreeGroup.lift (fun b => if b then TUnit M else SUnit M)

@[simp] theorem wordRep_S :
    (wordRep M (FreeGroup.of false) : Matrix (D M) (D M) ℂ) = SMatrix M := by
  simp [wordRep, SUnit, ThetaWeilMatrices.fourierUnit, SMatrix]

@[simp] theorem wordRep_T :
    (wordRep M (FreeGroup.of true) : Matrix (D M) (D M) ℂ) = TMatrix M := by
  simp [wordRep, TUnit, ThetaWeilMatrices.phaseUnit, TMatrix]

theorem thetaVector_word (w : FreeGroup Bool) (τ : ℍ) :
    (fun d : D M =>
      (vectorTheta M (coordinateVector M d) ∣[(1 : ℤ)] ThetaWordDescent.modularWord w) τ) =
      (wordRep M w : Matrix (D M) (D M) ℂ).mulVec (thetaVector M τ) :=
  thetaVector_word_abstract M (wordRep M) (wordRep_S M) (wordRep_T M) w τ

theorem wordRep_kernel_fixed (w : FreeGroup Bool) (τ : ℍ)
    (hw : ThetaWordDescent.modularWord w = 1) :
    (wordRep M w : Matrix (D M) (D M) ℂ).mulVec (thetaVector M τ) = thetaVector M τ := by
  have h := (thetaVector_word M w τ).symm
  rw [hw] at h
  change (wordRep M w : Matrix (D M) (D M) ℂ).mulVec (thetaVector M τ) =
    (fun d : D M => vectorTheta M (coordinateVector M d) τ)
  simpa only [SlashAction.slash_one] using h

theorem vectorTheta_slash_word (f : D M → ℂ) (w : FreeGroup Bool) (τ : ℍ) :
    (vectorTheta M f ∣[(1 : ℤ)] ThetaWordDescent.modularWord w) τ =
      ∑ d : D M, f d *
        (wordRep M w : Matrix (D M) (D M) ℂ).mulVec (thetaVector M τ) d := by
  have hf : vectorTheta M f = ∑ d : D M, f d • vectorTheta M (coordinateVector M d) := by
    funext z
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, thetaVector] using
      vectorTheta_eq_thetaVector_sum M f z
  rw [hf, SlashAction.sum_slash]
  simp only [ModularForm.SL_smul_slash, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [congrFun (thetaVector_word M w τ) d]

theorem vectorTheta_word_invariant (f : D M → ℂ) (w : FreeGroup Bool)
    (hw : wordRep M w = 1) :
    vectorTheta M f ∣[(1 : ℤ)] ThetaWordDescent.modularWord w = vectorTheta M f := by
  funext τ
  rw [vectorTheta_slash_word, hw]
  simp only [Units.val_one, Matrix.one_mulVec]
  exact (vectorTheta_eq_thetaVector_sum M f τ).symm

/-- Exact Egorov covariance for the concrete word representation. -/
theorem wordRep_covariance (hodd : Odd M) (w : FreeGroup Bool) (v : D M × D M) :
    (wordRep M w : Matrix (D M) (D M) ℂ) * WMatrix M v.1 v.2 =
      WMatrix M
        (phaseSpaceAction (largeModulus M)
          (ThetaWeilMatrices.reduceWord (largeModulus M) w) v).1
        (phaseSpaceAction (largeModulus M)
          (ThetaWeilMatrices.reduceWord (largeModulus M) w) v).2 * wordRep M w := by
  apply ThetaWeilMatrices.word_covariance (largeModulus M) (wordRep M)
    (fun u => WMatrix M u.1 u.2) _ w v
  intro b u
  rcases u with ⟨a, c⟩
  cases b with
  | false =>
    simpa only [wordRep_S, ThetaWeilMatrices.reduceWord, MonoidHom.comp_apply,
      ThetaWordDescent.modularWord_false, phaseSpaceAction_S] using SMatrix_weyl M hodd a c
  | true =>
    simpa only [wordRep_T, ThetaWeilMatrices.reduceWord, MonoidHom.comp_apply,
      ThetaWordDescent.modularWord_true, phaseSpaceAction_T] using TMatrix_weyl M hodd a c

theorem odd_card_D (hodd : Odd M) : Odd (Fintype.card (D M)) := by
  rw [card_D]
  exact (by decide : Odd 3).mul hodd.pow

theorem wordRep_negGen (b : Bool) :
    WeilCongruence.reflections (D M) (wordRep M (FreeGroup.of b)) =
      (wordRep M (FreeGroup.of b) : Matrix (D M) (D M) ℂ) := by
  ext i j
  change (wordRep M (FreeGroup.of b) : Matrix (D M) (D M) ℂ) (-i) (-j) =
    (wordRep M (FreeGroup.of b) : Matrix (D M) (D M) ℂ) i j
  cases b with
  | false => rw [wordRep_S]; exact SMatrix_neg M i j
  | true => rw [wordRep_T]; exact TMatrix_neg M i j

end DiscriminantWeil

local instance {q : ℚ} {hq : q ≠ 0} (C : CubicResidueDatum q hq) : NeZero C.modulus :=
  ⟨C.modulus_pos.ne'⟩

/-- The original normalized lattice theta is fixed by the unit translation. -/
theorem normalizedTheta_T {q : ℚ} {hq : q ≠ 0} (C : CubicResidueDatum q hq) :
    (C.normalizedTheta ∣[(1 : ℤ)] ModularGroup.T) = C.normalizedTheta := by
  rw [← vectorTheta_original C, vectorTheta_T, discriminantPhi_phase C 1]

/-- Every cusp vanishes once the explicitly normalized norm-one eigenwitness
is supplied.  This result needs neither an odd modulus nor an assumed modular
transformation law. -/
theorem normalizedTheta_zero_at_cusps {q : ℚ} {hq : q ≠ 0}
    (C : CubicResidueDatum q hq) (N : ℕ) (a : ℤ × ℤ)
    (ha : (integralNorm a : ZMod (largeModulus C.modulus)) = 1)
    (heig : C.weight ((a.1 : ZMod C.modulus), (a.2 : ZMod C.modulus)) ≠ 1) :
    ∀ {z : OnePoint ℝ}, IsCusp z (gamma1Real N) → z.IsZeroAt C.normalizedTheta 1 := by
  intro z hz
  rw [← vectorTheta_original C]
  exact discriminantPhi_zero_at_cusps_of_native_ST C N a ha heig
    (vectorTheta C.modulus) 1 (thetaSScalar C.modulus) ((6 : ℂ)⁻¹)
    (vectorTheta_S C.modulus) (vectorTheta_T C.modulus)
    (vectorTheta_atInfinity C.modulus) hz

/-- The actual first q-coefficient prevents the normalized theta from being
the zero function. -/
theorem normalizedTheta_ne_zero {q : ℚ} {hq : q ≠ 0} (C : CubicResidueDatum q hq) :
    C.normalizedTheta ≠ 0 := by
  intro h
  have hfirst := EisensteinThetaCoefficients.normalizedTheta_first C
  rw [h, UpperHalfPlane.qExpansion_zero] at hfirst
  simp at hfirst

/-- A normalized theta supplies a genuinely nonzero analytic vector for
descent of the finite word action. -/
theorem exists_nonzero_thetaVector {q : ℚ} {hq : q ≠ 0} (C : CubicResidueDatum q hq) :
    ∃ (τ : ℍ) (d : D C.modulus), thetaVector C.modulus τ d ≠ 0 := by
  classical
  by_contra h
  have hzero : ∀ (τ : ℍ) (d : D C.modulus), thetaVector C.modulus τ d = 0 := by
    intro τ d
    by_contra hn
    exact h ⟨τ, d, hn⟩
  apply normalizedTheta_ne_zero C
  rw [← vectorTheta_original C]
  funext τ
  rw [vectorTheta_eq_thetaVector_sum]
  simp only [hzero, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

/-- For odd modulus the actual word action is trivial on the principal
congruence subgroup at level `12 * 3M²`. -/
theorem wordRep_principal_congruence {q : ℚ} {hq : q ≠ 0}
    (C : CubicResidueDatum q hq) (hodd : Odd C.modulus) :
    ∀ w : FreeGroup Bool,
      ThetaWordDescent.modularWord w ∈
        CongruenceSubgroup.Gamma (12 * largeModulus C.modulus) →
      wordRep C.modulus w = 1 := by
  classical
  obtain ⟨τ, d, hd⟩ := exists_nonzero_thetaVector C
  refine WeilCongruence.congruence_of_covariance (largeModulus C.modulus)
    (odd_card_D C.modulus hodd) (wordRep C.modulus)
    (fun v => WMatrix C.modulus v.1 v.2) (pairCharacter C.modulus)
    (pairCharacter_surjective C.modulus) ?_ ?_ ?_ (wordRep_negGen C.modulus)
    (thetaVector C.modulus τ) ⟨d, hd⟩ ?_
  · intro a
    exact weyl_zero_right (pairCharacterHom C.modulus) (half C.modulus) a
  · intro a
    exact weyl_zero_left (pairCharacterHom C.modulus) (half C.modulus)
      (half_zero C.modulus) a
  · intro b v
    exact wordRep_covariance C.modulus hodd (FreeGroup.of b) v
  · intro w hw
    exact wordRep_kernel_fixed C.modulus w τ hw

theorem vectorTheta_principal_invariant {q : ℚ} {hq : q ≠ 0}
    (C : CubicResidueDatum q hq) (hodd : Odd C.modulus) (f : D C.modulus → ℂ) :
    ∀ γ ∈ CongruenceSubgroup.Gamma (12 * largeModulus C.modulus),
      vectorTheta C.modulus f ∣[(1 : ℤ)] γ = vectorTheta C.modulus f := by
  intro γ hγ
  obtain ⟨w, rfl⟩ := ThetaWordDescent.modularWord_surjective γ
  exact vectorTheta_word_invariant C.modulus f w (wordRep_principal_congruence C hodd w hγ)

/-- Translation invariance extends the principal result to the actual real
`Γ₁(36M²)` subgroup. -/
theorem normalizedTheta_gamma1 {q : ℚ} {hq : q ≠ 0}
    (C : CubicResidueDatum q hq) (hodd : Odd C.modulus) :
    ∀ γ ∈ gamma1Real (12 * largeModulus C.modulus),
      C.normalizedTheta ∣[(1 : ℤ)] γ = C.normalizedTheta := by
  apply gamma1Real_slash_invariant
  · intro γ hγ
    have h := vectorTheta_principal_invariant C hodd (discriminantPhi C) γ hγ
    rw [vectorTheta_original C] at h
    simpa [Matrix.SpecialLinearGroup.mapGL, ← ModularForm.SL_slash] using h
  · simpa [Matrix.SpecialLinearGroup.mapGL, ← ModularForm.SL_slash] using normalizedTheta_T C

/-- Genuine cusp laws for an odd-modulus datum with its explicit nontrivial
norm-one eigenwitness.  The existence of that arithmetic witness is not an
input hidden inside a modularity assumption. -/
theorem thetaCuspLaws {q : ℚ} {hq : q ≠ 0}
    (C : CubicResidueDatum q hq) (hodd : Odd C.modulus) (a : ℤ × ℤ)
    (ha : (integralNorm a : ZMod (largeModulus C.modulus)) = 1)
    (heig : C.weight ((a.1 : ZMod C.modulus), (a.2 : ZMod C.modulus)) ≠ 1) :
    ThetaCuspLaws C (12 * largeModulus C.modulus) where
  slash_invariant := normalizedTheta_gamma1 C hodd
  zero_at_cusps := normalizedTheta_zero_at_cusps C (12 * largeModulus C.modulus) a ha heig

end Langlands.EisensteinThetaModularity
