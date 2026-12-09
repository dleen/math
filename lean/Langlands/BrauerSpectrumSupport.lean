import Langlands.Amplitude
import Langlands.RadicalField
import Langlands.Seam
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The literal seam product and its finite Fourier coefficients

This module attaches the four physical marks from
`results/integer-seam-rank.md` to Mathlib's actual elliptic point group,
uses the original readout `(Y - 1) / (Y + 1)` with value `1` at infinity,
and forms the product over every seam before a specified first hit of `1`.
The Fourier lemmas concern this product's logarithmic modulus.

The elliptic local-log expansion and the arithmetic construction of private
valuation coordinates are not library theorems here.  Quantitative expansion
and character-separation hypotheses below are explicit mathematical premises,
not assertions that a desired single-site coefficient is nonzero.  No Brauer,
automorphy, Siegel, or universal Collatz conclusion is asserted.
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate Classical

namespace Langlands.BrauerSpectrumSupport

open Langlands.RadicalField Langlands.Amplitude

-- `Cell` constructs its group homomorphisms using this same equality decision.
local instance : DecidableEq M3 := Classical.decEq M3

/-! ## The original points, readout, and complete terminal product -/

/-- The four literal cubed abscissae, with the original rational constants. -/
def markCube (x : ℚ) : Fin 4 → ℚ :=
  ![4 * (x + 1) * (x + 10) / 81,
    3 * (x + 1) * (3 * x + 1),
    4 * (x + 10) * (x + 5) / 25,
    3 * (x + 5) * (3 * x + 1) / 49]

/-- The four original ordinates, before the signs in the complete difference. -/
def markOrdinate (x : ℚ) : Fin 4 → ℚ :=
  ![-(2 * x + 11) / 9, -(3 * x + 2), -(2 * x + 15) / 5, -(3 * x + 8) / 7]

theorem mark_equation (x : ℚ) (i : Fin 4) :
    markOrdinate x i ^ 2 = markCube x i + 1 := by
  fin_cases i <;> norm_num [markOrdinate, markCube] <;> ring

theorem markCube_pos {x : ℚ} (hx : 5 ≤ x) (i : Fin 4) : 0 < markCube x i := by
  have hx0 : 0 < x := by linarith
  fin_cases i <;> dsimp [markCube] <;> positivity

/-- The supported mark ratio is the charge `A`, with its original constant. -/
theorem mark_ratio_A (x : ℚ) (hd : x + 5 ≠ 0) (hc : x + 10 ≠ 0) :
    markCube x 0 / markCube x 2 = (25 / 81) * ((x + 1) / (x + 5)) := by
  change (4 * (x + 1) * (x + 10) / 81) / (4 * (x + 10) * (x + 5) / 25) = _
  field_simp [hd, hc]

/-- The supported mark ratio is the charge `B`, with its original constant. -/
theorem mark_ratio_B (x : ℚ) (hb : x + 1 ≠ 0) :
    markCube x 0 / markCube x 1 = (2 / 243) * (2 * (x + 10) / (3 * x + 1)) := by
  change (4 * (x + 1) * (x + 10) / 81) / (3 * (x + 1) * (3 * x + 1)) = _
  field_simp [hb]
  ring

/-- An actual point of Mathlib's `E₆(M₃)` with the physical real cube root. -/
def mark (x : ℚ) (i : Fin 4) : (Cell.E6 M3).toAffine.Point :=
  Cell.point (generator (markCube x i)) (markOrdinate x i : M3) (by
    rw [generator_cube]
    exact_mod_cast mark_equation x i)

@[simp] theorem mark_x (x : ℚ) (i : Fin 4) :
    Cell.xCoord (mark x i) = generator (markCube x i) := rfl

@[simp] theorem mark_y (x : ℚ) (i : Fin 4) :
    Cell.yCoord (mark x i) = (markOrdinate x i : M3) := rfl

theorem mark_real (x : ℚ) (i : Fin 4) :
    Cell.conjugateHom conjugation (mark x i) = mark x i := by
  change Cell.conjugate conjugation (mark x i) = mark x i
  simp [mark, Cell.conjugate, Cell.point, WeierstrassCurve.Affine.Point.mk,
    conjugation_generator]

/-- The complete-cover compact difference `P₁ + P₂ - P₃ - P₄`. -/
def seamPoint (x : ℚ) : (Cell.E6 M3).toAffine.Point :=
  mark x 0 + mark x 1 - mark x 2 - mark x 3

theorem seamPoint_real (x : ℚ) :
    Cell.conjugateHom conjugation (seamPoint x) = seamPoint x := by
  simp only [seamPoint, AddMonoidHom.map_sub, AddMonoidHom.map_add, mark_real]

/-- The original rational readout, including its regular value at infinity.
Nonvanishing and avoidance of its affine pole are separate obligations. -/
def pointReadout : (Cell.E6 M3).toAffine.Point → M3
  | .zero => 1
  | .some _ y _ => Cell.readout y

@[simp] theorem pointReadout_zero : pointReadout 0 = 1 := rfl

theorem pointReadout_map (σ : M3 ≃+* M3) (P : (Cell.E6 M3).toAffine.Point) :
    pointReadout (Cell.conjugateHom σ P) = σ (pointReadout P) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some x y h =>
      change pointReadout (Cell.conjugate σ (.some x y h)) = σ (Cell.readout y)
      simp [Cell.conjugate, Cell.point, WeierstrassCurve.Affine.Point.mk,
        pointReadout, Cell.readout]

/-- The literal seam factor `aₓ = f(P₁ + P₂ - P₃ - P₄)`. -/
def seamFactor (x : ℚ) : M3 := pointReadout (seamPoint x)

theorem seamFactor_real (x : ℚ) : conjugation (seamFactor x) = seamFactor x := by
  rw [seamFactor, ← pointReadout_map, seamPoint_real]

/-- Fixing the actual four radical coordinates fixes the original factor. -/
theorem seamFactor_fixed_of_roots_fixed (σ : M3 ≃+* M3) (x : ℚ)
    (hroot : ∀ i : Fin 4, σ (generator (markCube x i)) = generator (markCube x i)) :
    σ (seamFactor x) = seamFactor x := by
  have hm (i : Fin 4) : Cell.conjugateHom σ (mark x i) = mark x i := by
    change Cell.conjugate σ (mark x i) = mark x i
    simp [mark, Cell.conjugate, Cell.point, WeierstrassCurve.Affine.Point.mk, hroot]
  rw [seamFactor, ← pointReadout_map]
  simp only [seamPoint, AddMonoidHom.map_sub, AddMonoidHom.map_add, hm]

theorem seamFactor_eq_of_root_images (σ τ : M3 ≃+* M3) (x : ℚ)
    (hroot : ∀ i : Fin 4, σ (generator (markCube x i)) = τ (generator (markCube x i))) :
    σ (seamFactor x) = τ (seamFactor x) := by
  have hf : (σ.trans τ.symm) (seamFactor x) = seamFactor x := by
    apply seamFactor_fixed_of_roots_fixed
    intro i
    change τ.symm (σ (generator (markCube x i))) = generator (markCube x i)
    rw [hroot i, τ.symm_apply_apply]
  have hh := congrArg τ hf
  simpa only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply] using hh

/-- A finite product of the original seam factors. -/
def seamProduct {I : Type*} (sites : Finset I) (middle : I → ℚ) : M3 :=
  ∏ i ∈ sites, seamFactor (middle i)

/-- A chronological `110` occurrence strictly before the given terminal cut. -/
def terminalSites (n t : ℕ) : Finset ℕ :=
  (Finset.range t).filter fun j =>
    j + 2 < t ∧ Odd ((Collatz.shortcutStep^[j]) n) ∧
      Odd ((Collatz.shortcutStep^[j + 1]) n) ∧
      Even ((Collatz.shortcutStep^[j + 2]) n)

/-- The actual middle of the block departing at clock `j`. -/
def orbitMiddle (n j : ℕ) : ℚ := (Collatz.shortcutStep^[j + 1]) n

/-- No factors are omitted: every `110` entirely before the first hit is used. -/
def terminalProduct (n t : ℕ) : M3 := seamProduct (terminalSites n t) (orbitMiddle n)

/-- The cut is a first hit, rather than an arbitrary selected observation window. -/
def FirstHitOne (n t : ℕ) : Prop :=
  (Collatz.shortcutStep^[t]) n = 1 ∧
    ∀ j < t, (Collatz.shortcutStep^[j]) n ≠ 1

/-! ## Exact Fourier facts about the logarithm of the original product -/

section FiniteFourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A real logarithmic modulus, embedded in the coefficient field `ℂ`. -/
def logModulus (a : G → ℂ) (g : G) : ℂ := Real.log ‖a g‖

theorem fourierCoeff_logModulus_inverse (χ : AddChar G ℂ) (a : G → ℂ) :
    fourierCoeff (-χ) (logModulus a) = conj (fourierCoeff χ (logModulus a)) := by
  have hc (g : G) : conj (χ g) = (χ g)⁻¹ :=
    (Complex.inv_eq_conj (χ.norm_apply g)).symm
  simp only [Amplitude.fourierCoeff, map_mul, map_inv₀, map_natCast, map_sum, map_div₀,
    logModulus, Complex.conj_ofReal, AddChar.neg_apply']
  simp_rw [hc]

/-- A character and its inverse either both survive or both vanish. -/
theorem fourierCoeff_logModulus_inverse_ne_zero_iff (χ : AddChar G ℂ) (a : G → ℂ) :
    fourierCoeff (-χ) (logModulus a) ≠ 0 ↔ fourierCoeff χ (logModulus a) ≠ 0 := by
  rw [fourierCoeff_logModulus_inverse]
  exact map_ne_zero _

/-- A separating translation kills a coefficient of any invariant profile. -/
theorem fourierCoeff_eq_zero_of_translation (χ : AddChar G ℂ) (f : G → ℂ)
    (h : G) (hχ : χ h ≠ 1) (hf : ∀ g, f (g + h) = f g) :
    fourierCoeff χ f = 0 := by
  by_contra hn
  exact hχ ((translation_fixes_iff_support_annihilates f h).mp hf χ hn)

/-- Probability normalization makes a uniform remainder bound a coefficient bound. -/
theorem norm_fourierCoeff_le (χ : AddChar G ℂ) (f : G → ℂ) {C : ℝ}
    (hf : ∀ g, ‖f g‖ ≤ C) : ‖fourierCoeff χ f‖ ≤ C := by
  have hn : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  calc
    ‖fourierCoeff χ f‖ = (Fintype.card G : ℝ)⁻¹ * ‖∑ g, f g / χ g‖ := by
      simp [Amplitude.fourierCoeff, norm_inv]
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g, ‖f g / χ g‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, C := by
      gcongr with g
      simpa only [norm_div, χ.norm_apply, div_one] using hf g
    _ = C := by simp [hn.ne']

theorem fourierCoeff_sub (χ : AddChar G ℂ) (f q : G → ℂ) :
    fourierCoeff χ (fun g => f g - q g) = fourierCoeff χ f - fourierCoeff χ q :=
  (fourierCoeffLinear χ).map_sub f q

/-- A pointwise expansion is propagated through the actual character projector. -/
theorem norm_fourierCoeff_sub_le (χ : AddChar G ℂ) (f q : G → ℂ) {C : ℝ}
    (hf : ∀ g, ‖f g - q g‖ ≤ C) :
    ‖fourierCoeff χ f - fourierCoeff χ q‖ ≤ C := by
  rw [← fourierCoeff_sub]
  exact norm_fourierCoeff_le χ _ hf

/-- A computed model coefficient survives a smaller uniform expansion error. -/
theorem fourierCoeff_ne_zero_of_uniform_error (χ : AddChar G ℂ)
    (f q : G → ℂ) {C : ℝ} (hf : ∀ g, ‖f g - q g‖ ≤ C)
    (hsmall : C < ‖fourierCoeff χ q‖) : fourierCoeff χ f ≠ 0 := by
  intro hz
  have h := norm_fourierCoeff_sub_le χ f q hf
  rw [hz, zero_sub, norm_neg] at h
  exact (not_lt_of_ge h) hsmall

omit [AddCommGroup G] [Fintype G] in
theorem logModulus_prod {I : Type*} (sites : Finset I) (a : I → G → ℂ)
    (ha : ∀ i ∈ sites, ∀ g, a i g ≠ 0) :
    logModulus (fun g => ∏ i ∈ sites, a i g) =
      ∑ i ∈ sites, logModulus (a i) := by
  funext g
  simp only [logModulus, norm_prod, Finset.sum_apply]
  rw [Real.log_prod (fun i hi => norm_ne_zero_iff.mpr (ha i hi g))]
  norm_cast

/-- The logarithm uses every original factor, with probability normalization. -/
theorem fourierCoeff_logModulus_prod {I : Type*} (sites : Finset I)
    (a : I → G → ℂ) (χ : AddChar G ℂ) (ha : ∀ i ∈ sites, ∀ g, a i g ≠ 0) :
    fourierCoeff χ (logModulus (fun g => ∏ i ∈ sites, a i g)) =
      ∑ i ∈ sites, fourierCoeff χ (logModulus (a i)) := by
  rw [logModulus_prod sites a ha]
  change (fourierCoeffLinear χ) (∑ i ∈ sites, logModulus (a i)) = _
  rw [map_sum]
  rfl

theorem fourierCoeff_inverse_argument (χ : AddChar G ℂ) (f : G → ℂ) :
    fourierCoeff χ (fun g => f (-g)) = fourierCoeff (-χ) f := by
  unfold Amplitude.fourierCoeff
  congr 1
  apply Fintype.sum_equiv (Equiv.neg G)
  intro g
  simp

end FiniteFourier

/-! ## Specialization to the actual finite terminal product -/

section ActualProduct

variable {G : Type*} [AddCommGroup G]

/-- A finite group acting through actual Eisenstein-fixing automorphisms of `M₃`. -/
abbrev KummerAction (G : Type*) [AddCommGroup G] :=
  Multiplicative G →* (M3 ≃ₐ[K] M3)

theorem generator_ne_zero {t : ℚ} (ht : t ≠ 0) : generator t ≠ 0 := by
  intro h
  have hc : (t : M3) = 0 := by simpa only [h, zero_pow (by decide : 3 ≠ 0)] using
    (generator_cube t).symm
  exact ht (Rat.cast_eq_zero.mp hc)

theorem generator_one : generator 1 = 1 := by
  apply mul_left_cancel₀ (generator_ne_zero (by norm_num : (1 : ℚ) ≠ 0))
  simpa using (generator_mul 1 1).symm

theorem generator_zero : generator 0 = 0 := by
  apply (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
  simpa using generator_cube 0

/-- Real rational cube roots preserve multiplication and division in the
literal radical field; this is a monoid homomorphism, not an additive map. -/
def radicalHom : ℚ →*₀ M3 where
  toFun := generator
  map_zero' := generator_zero
  map_one' := generator_one
  map_mul' := generator_mul

theorem generator_div (t s : ℚ) : generator (t / s) = generator t / generator s :=
  map_div₀ radicalHom t s

/-- The literal Kummer phase of a rational radical in the actual field. -/
def radicalPhase (ρ : KummerAction G) (t : ℚ) (g : G) : M3 :=
  ρ (Multiplicative.ofAdd g) (generator t) / generator t

theorem radicalPhase_cube (ρ : KummerAction G) (t : ℚ) (ht : t ≠ 0) (g : G) :
    radicalPhase ρ t g ^ 3 = 1 := by
  simp only [radicalPhase, div_pow, ← map_pow, generator_cube, map_ratCast]
  exact div_self (Rat.cast_ne_zero.mpr ht)

theorem radicalPhase_base (ρ : KummerAction G) (t : ℚ) (ht : t ≠ 0) (g : G) :
    radicalPhase ρ t g ∈ (⊥ : IntermediateField K M3) :=
  Conjugation.cubic_phase_mem presentation ⊥ (radicalPhase_cube ρ t ht g)

theorem radicalPhase_add (ρ : KummerAction G) (t : ℚ) (ht : t ≠ 0) (g h : G) :
    radicalPhase ρ t (g + h) = radicalPhase ρ t g * radicalPhase ρ t h := by
  let r := generator t
  have hr : r ≠ 0 := generator_ne_zero ht
  have hf : ρ (Multiplicative.ofAdd g) (radicalPhase ρ t h) = radicalPhase ρ t h :=
    Conjugation.fixed_of_mem_base _ (radicalPhase_base ρ t ht h)
  have hh : radicalPhase ρ t h * r = ρ (Multiplicative.ofAdd h) r :=
    div_mul_cancel₀ _ hr
  calc
    radicalPhase ρ t (g + h) =
        ρ (Multiplicative.ofAdd g) (ρ (Multiplicative.ofAdd h) r) / r := by
      simp only [radicalPhase, ofAdd_add, map_mul, AlgEquiv.mul_apply, r]
    _ = ρ (Multiplicative.ofAdd g) (radicalPhase ρ t h * r) / r :=
      congrArg (fun z : M3 => ρ (Multiplicative.ofAdd g) z / r) hh.symm
    _ = radicalPhase ρ t h * ρ (Multiplicative.ofAdd g) r / r := by rw [map_mul, hf]
    _ = radicalPhase ρ t g * radicalPhase ρ t h := by unfold radicalPhase; dsimp [r]; ring

theorem radicalPhase_div (ρ : KummerAction G) (t s : ℚ) (g : G) :
    radicalPhase ρ (t / s) g = radicalPhase ρ t g / radicalPhase ρ s g := by
  unfold radicalPhase
  rw [generator_div, map_div₀]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The actual cubic character, rather than a field or rank label. -/
def radicalCharacter (ρ : KummerAction G) (t : ℚ) (ht : t ≠ 0) : AddChar G ℂ where
  toFun g := (radicalPhase ρ t g : ℂ)
  map_zero_eq_one' := by simp [radicalPhase, generator_ne_zero ht]
  map_add_eq_mul' g h := by
    exact_mod_cast radicalPhase_add ρ t ht g h

@[simp] theorem radicalCharacter_apply (ρ : KummerAction G) (t : ℚ) (ht : t ≠ 0) (g : G) :
    radicalCharacter ρ t ht g = (radicalPhase ρ t g : ℂ) := rfl

theorem radicalCharacter_cube (ρ : KummerAction G) (t : ℚ) (ht : t ≠ 0) (g : G) :
    radicalCharacter ρ t ht g ^ 3 = 1 := by
  rw [radicalCharacter_apply]
  exact_mod_cast radicalPhase_cube ρ t ht g

theorem radicalCharacter_eq_one_iff (ρ : KummerAction G) (t : ℚ) (ht : t ≠ 0) (g : G) :
    radicalCharacter ρ t ht g = 1 ↔
      ρ (Multiplicative.ofAdd g) (generator t) = generator t := by
  change (algebraMap M3 ℂ) (radicalPhase ρ t g) = (algebraMap M3 ℂ) 1 ↔ _
  rw [(algebraMap M3 ℂ).injective.eq_iff, radicalPhase,
    div_eq_iff (generator_ne_zero ht), one_mul]

theorem radicalCharacter_div (ρ : KummerAction G) (t s : ℚ) (ht : t ≠ 0) (hs : s ≠ 0) :
    radicalCharacter ρ (t / s) (div_ne_zero ht hs) =
      radicalCharacter ρ t ht - radicalCharacter ρ s hs := by
  ext g
  rw [AddChar.sub_apply']
  change (algebraMap M3 ℂ) (radicalPhase ρ (t / s) g) =
    (algebraMap M3 ℂ) (radicalPhase ρ t g) / (algebraMap M3 ℂ) (radicalPhase ρ s g)
  rw [radicalPhase_div, map_div₀]

/-- The four characters of the literal elliptic marks at a positive seam. -/
def markCharacter (ρ : KummerAction G) (x : ℚ) (hx : 5 ≤ x) (i : Fin 4) : AddChar G ℂ :=
  radicalCharacter ρ (markCube x i) (markCube_pos hx i).ne'

/-- The character is tied to the actual CM action on the literal point. -/
theorem mark_phase_action (ρ : KummerAction G) (x : ℚ) (hx : 5 ≤ x)
    (i : Fin 4) (g : G) :
    Cell.conjugateHom (ρ (Multiplicative.ofAdd g)).toRingEquiv (mark x i) =
      Cell.rho (radicalPhase ρ (markCube x i) g)
        (radicalPhase_cube ρ _ (markCube_pos hx i).ne' g) (mark x i) := by
  change Cell.conjugate (ρ (Multiplicative.ofAdd g)).toRingEquiv (mark x i) = _
  simp [mark, Cell.conjugate, Cell.rho, Cell.point, WeierstrassCurve.Affine.Point.mk,
    radicalPhase, generator_ne_zero (markCube_pos hx i).ne']

/-- The global characters required by the Brauer argument are inverse mark
ratios; the charge-only characters require the separate constant-field payment. -/
def markRatioCharacter (ρ : KummerAction G) (x : ℚ) (hx : 5 ≤ x)
    (a b : Fin 4) : AddChar G ℂ := markCharacter ρ x hx a - markCharacter ρ x hx b

theorem markRatioCharacter_apply (ρ : KummerAction G) (x : ℚ) (hx : 5 ≤ x)
    (a b : Fin 4) (g : G) :
    markRatioCharacter ρ x hx a b g =
      ((ρ (Multiplicative.ofAdd g) (generator (markCube x a)) /
        generator (markCube x a) : M3) : ℂ) /
      ((ρ (Multiplicative.ofAdd g) (generator (markCube x b)) /
        generator (markCube x b) : M3) : ℂ) := by
  simp only [markRatioCharacter, AddChar.sub_apply', markCharacter,
    radicalCharacter_apply, radicalPhase]

theorem markRatioCharacter_eq_radicalCharacter (ρ : KummerAction G)
    (x : ℚ) (hx : 5 ≤ x) (a b : Fin 4) :
    markRatioCharacter ρ x hx a b = radicalCharacter ρ (markCube x a / markCube x b)
      (div_ne_zero (markCube_pos hx a).ne' (markCube_pos hx b).ne') :=
  (radicalCharacter_div ρ _ _ (markCube_pos hx a).ne' (markCube_pos hx b).ne').symm

/-- The complex conjugate profile of the original seam factor. -/
def factorProfile (ρ : KummerAction G) (x : ℚ) (g : G) : ℂ :=
  (ρ (Multiplicative.ofAdd g) (seamFactor x) : M3)

/-- The complex profile of the complete finite product. -/
def productProfile {I : Type*} (ρ : KummerAction G) (sites : Finset I)
    (middle : I → ℚ) (g : G) : ℂ :=
  (ρ (Multiplicative.ofAdd g) (seamProduct sites middle) : M3)

/-- A full finite model must represent every actual conjugate of all the
terminal radical coordinates.  A subgroup calculation alone supplies no such fact. -/
def CoversAllEmbeddings {I : Type*} (ρ : KummerAction G) (sites : Finset I)
    (middle : I → ℚ) : Prop :=
  ∀ σ : M3 ≃ₐ[K] M3, ∃ g : G, ∀ i ∈ sites, ∀ k : Fin 4,
    ρ (Multiplicative.ofAdd g) (generator (markCube (middle i) k)) =
      σ (generator (markCube (middle i) k))

theorem productProfile_covers_all_embeddings {I : Type*} (ρ : KummerAction G)
    (sites : Finset I) (middle : I → ℚ) (hfull : CoversAllEmbeddings ρ sites middle)
    (σ : M3 ≃ₐ[K] M3) :
    ∃ g : G, (σ (seamProduct sites middle) : ℂ) = productProfile ρ sites middle g := by
  obtain ⟨g, hg⟩ := hfull σ
  refine ⟨g, ?_⟩
  have hprod : ρ (Multiplicative.ofAdd g) (seamProduct sites middle) =
      σ (seamProduct sites middle) := by
    simp only [seamProduct, map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    exact seamFactor_eq_of_root_images (ρ (Multiplicative.ofAdd g)).toRingEquiv
      σ.toRingEquiv (middle i) (hg i hi)
  exact congrArg (fun z : M3 => (z : ℂ)) hprod.symm

theorem productProfile_eq_prod {I : Type*} (ρ : KummerAction G)
    (sites : Finset I) (middle : I → ℚ) (g : G) :
    productProfile ρ sites middle g = ∏ i ∈ sites, factorProfile ρ (middle i) g := by
  change (algebraMap M3 ℂ) (ρ (Multiplicative.ofAdd g) (∏ i ∈ sites, seamFactor (middle i))) =
    ∏ i ∈ sites, (algebraMap M3 ℂ) (ρ (Multiplicative.ofAdd g) (seamFactor (middle i)))
  simp only [map_prod]

theorem factorProfile_ne_zero (ρ : KummerAction G) (x : ℚ)
    (hx : seamFactor x ≠ 0) (g : G) : factorProfile ρ x g ≠ 0 := by
  exact (map_ne_zero (algebraMap M3 ℂ)).mpr ((map_ne_zero _).mpr hx)

theorem productProfile_ne_zero {I : Type*} (ρ : KummerAction G)
    (sites : Finset I) (middle : I → ℚ)
    (ha : ∀ i ∈ sites, seamFactor (middle i) ≠ 0) (g : G) :
    productProfile ρ sites middle g ≠ 0 := by
  rw [productProfile_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i hi => factorProfile_ne_zero ρ _ (ha i hi) g

theorem productProfile_log_fourier [Fintype G] {I : Type*} (ρ : KummerAction G)
    (sites : Finset I) (middle : I → ℚ) (χ : AddChar G ℂ)
    (ha : ∀ i ∈ sites, seamFactor (middle i) ≠ 0) :
    fourierCoeff χ (logModulus (productProfile ρ sites middle)) =
      ∑ i ∈ sites, fourierCoeff χ (logModulus (factorProfile ρ (middle i))) := by
  have hp : productProfile ρ sites middle = fun g => ∏ i ∈ sites, factorProfile ρ (middle i) g :=
    funext (productProfile_eq_prod ρ sites middle)
  rw [hp]
  exact fourierCoeff_logModulus_prod sites _ χ
    (fun i hi => factorProfile_ne_zero ρ _ (ha i hi))

theorem factorProfile_translate_of_fixed (ρ : KummerAction G) (x : ℚ) (h : G)
    (hf : ρ (Multiplicative.ofAdd h) (seamFactor x) = seamFactor x) (g : G) :
    factorProfile ρ x (g + h) = factorProfile ρ x g := by
  simp only [factorProfile, ofAdd_add, map_mul, AlgEquiv.mul_apply, hf]

/-- Private valuation coordinates are used through their exact separating
automorphisms.  Each other site's entire original factor is fixed. -/
theorem productProfile_fourier_eq_site [Fintype G] {I : Type*} [DecidableEq I]
    (ρ : KummerAction G) (sites : Finset I) (middle : I → ℚ)
    (χ : AddChar G ℂ) (i : I) (hi : i ∈ sites)
    (ha : ∀ j ∈ sites, seamFactor (middle j) ≠ 0)
    (hprivate : ∀ j ∈ sites, j ≠ i → ∃ h : G,
      χ h ≠ 1 ∧ ρ (Multiplicative.ofAdd h) (seamFactor (middle j)) = seamFactor (middle j)) :
    fourierCoeff χ (logModulus (productProfile ρ sites middle)) =
      fourierCoeff χ (logModulus (factorProfile ρ (middle i))) := by
  rw [productProfile_log_fourier ρ sites middle χ ha]
  apply Finset.sum_eq_single i
  · intro j hj hji
    obtain ⟨h, hχ, hf⟩ := hprivate j hj hji
    exact fourierCoeff_eq_zero_of_translation χ _ h hχ
      (fun g => congrArg (fun z : ℂ => (Real.log ‖z‖ : ℂ))
        (factorProfile_translate_of_fixed ρ _ h hf g))
  · exact fun hnot => (hnot hi).elim

/-- Explicit expansion control and a private coordinate prove survival in
the complete product and at the inverse character simultaneously. -/
theorem productProfile_mode_survives_of_uniform_error [Fintype G] {I : Type*} [DecidableEq I]
    (ρ : KummerAction G) (sites : Finset I) (middle : I → ℚ)
    (χ : AddChar G ℂ) (i : I) (hi : i ∈ sites)
    (ha : ∀ j ∈ sites, seamFactor (middle j) ≠ 0)
    (hprivate : ∀ j ∈ sites, j ≠ i → ∃ h : G,
      χ h ≠ 1 ∧ ρ (Multiplicative.ofAdd h) (seamFactor (middle j)) = seamFactor (middle j))
    (q : G → ℂ) (C : ℝ)
    (hexpansion : ∀ g, ‖logModulus (factorProfile ρ (middle i)) g - q g‖ ≤ C)
    (hsmall : C < ‖fourierCoeff χ q‖) :
    fourierCoeff χ (logModulus (productProfile ρ sites middle)) ≠ 0 ∧
      fourierCoeff (-χ) (logModulus (productProfile ρ sites middle)) ≠ 0 := by
  have hs : fourierCoeff χ (logModulus (productProfile ρ sites middle)) ≠ 0 := by
    rw [productProfile_fourier_eq_site ρ sites middle χ i hi ha hprivate]
    exact fourierCoeff_ne_zero_of_uniform_error χ _ q hexpansion hsmall
  exact ⟨hs, (fourierCoeff_logModulus_inverse_ne_zero_iff χ _).mpr hs⟩

end ActualProduct

/-! ## Uniform nearness to one for the same complete product -/

/-- The finite product estimate retains every factor, including an empty window. -/
theorem norm_prod_sub_one_le {I : Type*} (sites : Finset I) (a : I → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (ha : ∀ i ∈ sites, ‖a i - 1‖ ≤ δ) :
    ‖(∏ i ∈ sites, a i) - 1‖ ≤ (1 + δ) ^ sites.card - 1 := by
  classical
  induction sites using Finset.induction_on with
  | empty => simp
  | @insert i sites hi ih =>
      have hai := ha i (Finset.mem_insert_self i sites)
      have hrest : ∀ j ∈ sites, ‖a j - 1‖ ≤ δ :=
        fun j hj => ha j (Finset.mem_insert_of_mem hj)
      have hp := ih hrest
      have hnorm : ‖a i‖ ≤ 1 + δ := by
        calc
          ‖a i‖ = ‖(a i - 1) + 1‖ := by ring_nf
          _ ≤ ‖a i - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 + δ := by simpa only [norm_one, add_comm] using add_le_add_right hai 1
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      calc
        ‖a i * (∏ j ∈ sites, a j) - 1‖ =
            ‖a i * ((∏ j ∈ sites, a j) - 1) + (a i - 1)‖ := by ring_nf
        _ ≤ ‖a i‖ * ‖(∏ j ∈ sites, a j) - 1‖ + ‖a i - 1‖ := by
          simpa only [norm_mul] using norm_add_le
            (a i * ((∏ j ∈ sites, a j) - 1)) (a i - 1)
        _ ≤ (1 + δ) * ((1 + δ) ^ sites.card - 1) + δ := by
          gcongr
        _ = (1 + δ) ^ (sites.card + 1) - 1 := by ring

theorem productProfile_near_one {G I : Type*} [AddCommGroup G]
    (ρ : KummerAction G) (sites : Finset I) (middle : I → ℚ)
    (E : ℕ) (hcard : sites.card ≤ E) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ sites, ∀ g, ‖factorProfile ρ (middle i) g - 1‖ ≤ δ) (g : G) :
    ‖productProfile ρ sites middle g - 1‖ ≤ (1 + δ) ^ E - 1 := by
  rw [productProfile_eq_prod]
  exact (norm_prod_sub_one_le sites _ hδ (fun i hi => ha i hi g)).trans
    (sub_le_sub_right (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + δ) hcard) 1)

theorem productProfile_near_one_all_embeddings {G I : Type*} [AddCommGroup G]
    (ρ : KummerAction G) (sites : Finset I) (middle : I → ℚ)
    (hfull : CoversAllEmbeddings ρ sites middle)
    (E : ℕ) (hcard : sites.card ≤ E) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ sites, ∀ g, ‖factorProfile ρ (middle i) g - 1‖ ≤ δ)
    (σ : M3 ≃ₐ[K] M3) :
    ‖(σ (seamProduct sites middle) : ℂ) - 1‖ ≤ (1 + δ) ^ E - 1 := by
  obtain ⟨g, hg⟩ := productProfile_covers_all_embeddings ρ sites middle hfull σ
  rw [hg]
  exact productProfile_near_one ρ sites middle E hcard hδ ha g

/-- A bounded number of actual factors with the uniform `A/x` estimate
approaches one as every middle tends to infinity.  The threshold depends
only on `A`, the window bound `E`, and the requested precision. -/
theorem bounded_high_product_arbitrarily_near_one (A : ℝ) (hA : 0 ≤ A) (E : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {G I : Type*} [AddCommGroup G]
      (ρ : KummerAction G) (sites : Finset I) (middle : I → ℚ),
      CoversAllEmbeddings ρ sites middle → sites.card ≤ E →
      (∀ i ∈ sites, (H : ℝ) ≤ (middle i : ℝ)) →
      (∀ i ∈ sites, ∀ g,
        ‖factorProfile ρ (middle i) g - 1‖ ≤ A / (middle i : ℝ)) →
      ∀ σ : M3 ≃ₐ[K] M3, ‖(σ (seamProduct sites middle) : ℂ) - 1‖ < ε := by
  have hdiv : Filter.Tendsto (fun H : ℕ => A / (H : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat A
  have h1 : Filter.Tendsto (fun _H : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have hlim : Filter.Tendsto (fun H : ℕ => (1 + A / (H : ℝ)) ^ E - 1)
      Filter.atTop (nhds 0) := by
    simpa only [add_zero, one_pow, sub_self] using
      (((h1.add hdiv).pow E).sub h1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  let H := max N 1
  have hH : 1 ≤ H := le_max_right N 1
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  refine ⟨H, hH, ?_⟩
  intro G I _ ρ sites middle hfull hcard hmiddle hfactor σ
  have hbound : ∀ i ∈ sites, ∀ g,
      ‖factorProfile ρ (middle i) g - 1‖ ≤ A / (H : ℝ) := by
    intro i hi g
    exact (hfactor i hi g).trans
      (div_le_div_of_nonneg_left hA hHpos (hmiddle i hi))
  exact (productProfile_near_one_all_embeddings ρ sites middle hfull E hcard
    (div_nonneg hA hHpos.le) hbound σ).trans_lt (hN H (le_max_left N 1))

/-- Both the support and the approximation concern the complete first-hit
product.  This is conditional on explicit site expansions, private radical
coordinates, and all-embedding factor bounds; it constructs none of them. -/
theorem terminal_mode_and_near_one {G : Type*} [AddCommGroup G] [Fintype G]
    (ρ : KummerAction G) (n t i E : ℕ) (hfirst : FirstHitOne n t)
    (hi : i ∈ terminalSites n t) (χ : AddChar G ℂ)
    (hfull : CoversAllEmbeddings ρ (terminalSites n t) (orbitMiddle n))
    (ha : ∀ j ∈ terminalSites n t, seamFactor (orbitMiddle n j) ≠ 0)
    (hprivate : ∀ j ∈ terminalSites n t, j ≠ i → ∃ h : G,
      χ h ≠ 1 ∧ ∀ k : Fin 4,
        ρ (Multiplicative.ofAdd h) (generator (markCube (orbitMiddle n j) k)) =
          generator (markCube (orbitMiddle n j) k))
    (q : G → ℂ) (C : ℝ)
    (hexpansion : ∀ g, ‖logModulus (factorProfile ρ (orbitMiddle n i)) g - q g‖ ≤ C)
    (hsmall : C < ‖fourierCoeff χ q‖)
    (hcard : (terminalSites n t).card ≤ E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ j ∈ terminalSites n t, ∀ g,
      ‖factorProfile ρ (orbitMiddle n j) g - 1‖ ≤ δ) :
    FirstHitOne n t ∧
      fourierCoeff χ (logModulus (productProfile ρ (terminalSites n t) (orbitMiddle n))) ≠ 0 ∧
      fourierCoeff (-χ) (logModulus (productProfile ρ (terminalSites n t) (orbitMiddle n))) ≠ 0 ∧
      ∀ σ : M3 ≃ₐ[K] M3, ‖(σ (terminalProduct n t) : ℂ) - 1‖ ≤
        (1 + δ) ^ E - 1 := by
  have hp : ∀ j ∈ terminalSites n t, j ≠ i → ∃ h : G,
      χ h ≠ 1 ∧ ρ (Multiplicative.ofAdd h) (seamFactor (orbitMiddle n j)) =
        seamFactor (orbitMiddle n j) := by
    intro j hj hji
    obtain ⟨h, hχ, hroot⟩ := hprivate j hj hji
    exact ⟨h, hχ, seamFactor_fixed_of_roots_fixed
      (ρ (Multiplicative.ofAdd h)).toRingEquiv _ hroot⟩
  obtain ⟨hs, hinv⟩ := productProfile_mode_survives_of_uniform_error ρ
    (terminalSites n t) (orbitMiddle n) χ i hi ha hp q C hexpansion hsmall
  exact ⟨hfirst, hs, hinv,
    productProfile_near_one_all_embeddings ρ _ _ hfull E hcard hδ hbound⟩

end Langlands.BrauerSpectrumSupport
