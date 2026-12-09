import Collatz.ShortcutPairPadic
import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Basic

/-!
# Literal compact raw kernel for N04

The state is `ℤ₂ × ℤ₂`. The continuous exponent is the additive character
with value three at one. All divisions in the four arithmetic rows are
exact divisions in `ℤ₂`, and continuity is proved through the field embedding.

This module supplies the concrete kernel foundation. It does not assert
stationary uniqueness, occupation convergence, or a deterministic Collatz result.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Set Topology Filter MeasureTheory ProbabilityTheory
open Collatz.ShortcutPair
open scoped ENNReal

abbrev Z2 := PadicInt 2
abbrev RawState := Z2 × Z2

lemma two_pow_tendsto_zero :
    Tendsto (fun n : ℕ => (2 : Z2) ^ n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr
  have hnorm : ‖(2 : Z2)‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p
  rw [hnorm]
  norm_num

/-- The continuous binomial extension of the ordinary powers of three. -/
def threeChar : AddChar Z2 Z2 :=
  PadicInt.addChar_of_value_at_one (2 : Z2) two_pow_tendsto_zero

def threePow (s : Z2) : Z2 := threeChar s

theorem continuous_threePow : Continuous threePow :=
  PadicInt.continuous_addChar_of_value_at_one two_pow_tendsto_zero

@[simp] theorem threePow_zero : threePow 0 = 1 :=
  threeChar.map_zero_eq_one

@[simp] theorem threePow_one : threePow 1 = 3 := by
  change PadicInt.addChar_of_value_at_one (2 : Z2) two_pow_tendsto_zero 1 = 3
  rw [PadicInt.addChar_of_value_at_one_def]
  norm_num

theorem threePow_add (s t : Z2) : threePow (s + t) = threePow s * threePow t :=
  threeChar.map_add_eq_mul s t

@[simp] theorem threePow_natCast (n : ℕ) : threePow (n : Z2) = (3 : Z2) ^ n := by
  have h := threeChar.map_nsmul_eq_pow n (1 : Z2)
  change threePow (n • (1 : Z2)) = threePow 1 ^ n at h
  simpa only [nsmul_eq_mul, mul_one, threePow_one] using h

theorem threePow_add_one (s : Z2) : threePow (s + 1) = 3 * threePow s := by
  rw [threePow_add, threePow_one, mul_comm]

theorem threePow_sub_one (s : Z2) : 3 * threePow (s - 1) = threePow s := by
  rw [← threePow_add_one, sub_add_cancel]

theorem threePow_isUnit (s : Z2) : IsUnit (threePow s) :=
  threeChar.val_isUnit s

theorem threePow_ne_zero (s : Z2) : threePow s ≠ 0 :=
  (threePow_isUnit s).ne_zero

theorem threePow_mul_neg (s : Z2) : threePow s * threePow (-s) = 1 := by
  rw [← threePow_add, add_neg_cancel, threePow_zero]

/-- Every exponent value is odd, including at negative and nonintegral levels. -/
@[simp] theorem parityHom_threePow (s : Z2) : parityHom (threePow s) = 1 := by
  have hu : IsUnit (parityHom (threePow s)) := (threePow_isUnit s).map parityHom
  rcases parityHom_cases (threePow s) with h | h
  · exact False.elim (hu.ne_zero h)
  · exact h

@[simp] theorem parityP_threePow (s : Z2) : parityP (threePow s) = true :=
  (parityP_true_iff _).mpr (parityHom_threePow s)

theorem even_numerator_zero {D : Z2} (hD : parityP D = false) : (2 : Z2) ∣ D :=
  (two_dvd_iff_parityHom D).mpr ((parityP_false_iff D).mp hD)

theorem even_numerator_one (s : Z2) {D : Z2} (hD : parityP D = false) :
    (2 : Z2) ∣ 3 * D + 1 - threePow s := by
  rw [two_dvd_iff_parityHom, map_sub, map_add, map_mul,
    (parityP_false_iff D).mp hD, map_ofNat, map_one, parityHom_threePow]
  norm_num

theorem odd_numerator_zero {D : Z2} (hD : parityP D = true) :
    (2 : Z2) ∣ 3 * D + 1 := by
  rw [two_dvd_iff_parityHom, map_add, map_mul,
    (parityP_true_iff D).mp hD, map_ofNat, map_one]
  decide

theorem odd_numerator_one (s : Z2) {D : Z2} (hD : parityP D = true) :
    (2 : Z2) ∣ D - threePow (s - 1) := by
  rw [two_dvd_iff_parityHom, map_sub,
    (parityP_true_iff D).mp hD, parityHom_threePow]
  norm_num

/-- Base bit zero: the literal raw compact row. -/
def raw0 (z : RawState) : RawState :=
  if parityP z.2 then (z.1 + 1, halfP (3 * z.2 + 1))
  else (z.1, halfP z.2)

/-- Base bit one: the literal raw compact row. -/
def raw1 (z : RawState) : RawState :=
  if parityP z.2 then (z.1 - 1, halfP (z.2 - threePow (z.1 - 1)))
  else (z.1, halfP (3 * z.2 + 1 - threePow z.1))

theorem raw0_even (s D : Z2) (hD : parityP D = false) :
    raw0 (s, D) = (s, halfP D) := by simp [raw0, hD]

theorem raw0_odd (s D : Z2) (hD : parityP D = true) :
    raw0 (s, D) = (s + 1, halfP (3 * D + 1)) := by simp [raw0, hD]

theorem raw1_even (s D : Z2) (hD : parityP D = false) :
    raw1 (s, D) = (s, halfP (3 * D + 1 - threePow s)) := by simp [raw1, hD]

theorem raw1_odd (s D : Z2) (hD : parityP D = true) :
    raw1 (s, D) = (s - 1, halfP (D - threePow (s - 1))) := by simp [raw1, hD]

theorem two_mul_raw0_even (s D : Z2) (hD : parityP D = false) :
    2 * (raw0 (s, D)).2 = D := by
  rw [raw0_even s D hD]
  exact two_mul_halfP (even_numerator_zero hD)

theorem two_mul_raw0_odd (s D : Z2) (hD : parityP D = true) :
    2 * (raw0 (s, D)).2 = 3 * D + 1 := by
  rw [raw0_odd s D hD]
  exact two_mul_halfP (odd_numerator_zero hD)

theorem two_mul_raw1_even (s D : Z2) (hD : parityP D = false) :
    2 * (raw1 (s, D)).2 = 3 * D + 1 - threePow s := by
  rw [raw1_even s D hD]
  exact two_mul_halfP (even_numerator_one s hD)

theorem two_mul_raw1_odd (s D : Z2) (hD : parityP D = true) :
    2 * (raw1 (s, D)).2 = D - threePow (s - 1) := by
  rw [raw1_odd s D hD]
  exact two_mul_halfP (odd_numerator_one s hD)

lemma coe_halfP_of_dvd {x : Z2} (hx : (2 : Z2) ∣ x) :
    ((halfP x : Z2) : Padic 2) = (x : Padic 2) / 2 := by
  have h := congrArg (fun a : Z2 => (a : Padic 2)) (two_mul_halfP hx)
  push_cast at h
  have h2 : ((2 : Z2) : Padic 2) = 2 := map_ofNat PadicInt.Coe.ringHom 2
  apply (eq_div_iff (by norm_num : (2 : Padic 2) ≠ 0)).mpr
  simpa only [h2, mul_comm] using h

/-- A selector on raw states is continuous because offset parity is clopen. -/
theorem continuous_raw_if {Y : Type*} [TopologicalSpace Y]
    {f g : RawState → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => if parityP z.2 then f z else g z) := by
  apply Continuous.if _ hf hg
  intro z hz
  have hc : IsClopen {z : RawState | parityP z.2 = true} :=
    (clopen_parityP true).preimage continuous_snd
  rw [hc.frontier_eq] at hz
  exact False.elim hz

theorem raw0_snd_eq_shortcut (z : RawState) : (raw0 z).2 = padicShortcut z.2 := by
  cases h : parityP z.2 <;> simp [raw0, padicShortcut, h]

theorem continuous_raw0 : Continuous raw0 := by
  have hf : Continuous (fun z : RawState => (raw0 z).1) := by
    have heq : (fun z : RawState => (raw0 z).1) =
        (fun z : RawState => if parityP z.2 then z.1 + 1 else z.1) := by
      funext z
      cases h : parityP z.2 <;> simp [raw0, h]
    rw [heq]
    exact continuous_raw_if (continuous_fst.add continuous_const) continuous_fst
  have hg : Continuous (fun z : RawState => (raw0 z).2) := by
    simp_rw [raw0_snd_eq_shortcut]
    exact continuous_padicShortcut.comp continuous_snd
  exact hf.prodMk hg

theorem coe_raw1_snd (z : RawState) :
    (((raw1 z).2 : Z2) : Padic 2) =
      if parityP z.2 then
        ((z.2 : Padic 2) - (threePow (z.1 - 1) : Padic 2)) / 2
      else (3 * (z.2 : Padic 2) + 1 - (threePow z.1 : Padic 2)) / 2 := by
  cases h : parityP z.2
  · simp only [raw1, h, Bool.false_eq_true, ite_false]
    rw [coe_halfP_of_dvd (even_numerator_one z.1 h)]
    push_cast
    have h3 : ((3 : Z2) : Padic 2) = 3 := map_ofNat PadicInt.Coe.ringHom 3
    rw [h3]
  · simp only [raw1, h, ite_true]
    rw [coe_halfP_of_dvd (odd_numerator_one z.1 h)]
    push_cast
    rfl

theorem continuous_raw1 : Continuous raw1 := by
  have hf : Continuous (fun z : RawState => (raw1 z).1) := by
    have heq : (fun z : RawState => (raw1 z).1) =
        (fun z : RawState => if parityP z.2 then z.1 - 1 else z.1) := by
      funext z
      cases h : parityP z.2 <;> simp [raw1, h]
    rw [heq]
    exact continuous_raw_if (continuous_fst.sub continuous_const) continuous_fst
  have hg : Continuous (fun z : RawState => (raw1 z).2) := by
    apply PadicInt.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    change Continuous (fun z : RawState => (((raw1 z).2 : Z2) : Padic 2))
    simp_rw [coe_raw1_snd]
    have hD : Continuous (fun z : RawState => (z.2 : Padic 2)) :=
      PadicInt.isOpenEmbedding_coe.continuous.comp continuous_snd
    have hX : Continuous (fun z : RawState => (threePow z.1 : Padic 2)) :=
      PadicInt.isOpenEmbedding_coe.continuous.comp (continuous_threePow.comp continuous_fst)
    have hXm : Continuous (fun z : RawState => (threePow (z.1 - 1) : Padic 2)) :=
      PadicInt.isOpenEmbedding_coe.continuous.comp
        (continuous_threePow.comp (continuous_fst.sub continuous_const))
    exact continuous_raw_if ((hD.sub hXm).div_const 2)
      ((((continuous_const.mul hD).add continuous_const).sub hX).div_const 2)
  exact hf.prodMk hg

/-- The translation term in the parity-coset coordinates. -/
def shear (s : Z2) : Z2 := halfP (1 - threePow s)

theorem two_mul_shear (s : Z2) : 2 * shear s = 1 - threePow s := by
  apply two_mul_halfP
  rw [two_dvd_iff_parityHom, map_sub, map_one, parityHom_threePow]
  norm_num

theorem continuous_shear : Continuous shear := by
  apply PadicInt.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
  have hc (s : Z2) : ((shear s : Z2) : Padic 2) =
      (1 - (threePow s : Padic 2)) / 2 := by
    have h := congrArg (fun x : Z2 => (x : Padic 2)) (two_mul_shear s)
    push_cast at h
    have h2 : ((2 : Z2) : Padic 2) = 2 := map_ofNat PadicInt.Coe.ringHom 2
    apply (eq_div_iff (by norm_num : (2 : Padic 2) ≠ 0)).mpr
    simpa only [h2, mul_comm] using h
  change Continuous (fun s : Z2 => ((shear s : Z2) : Padic 2))
  simp_rw [hc]
  exact (continuous_const.sub
    (PadicInt.isOpenEmbedding_coe.continuous.comp continuous_threePow)).div_const 2

lemma parityP_two_mul (d : Z2) : parityP (2 * d) = false := by
  apply (parityP_false_iff _).mpr
  have h2 : parityHom (2 : Z2) = 0 := by
    rw [map_ofNat]
    decide
  rw [map_mul, h2, zero_mul]

lemma parityP_two_mul_add_one (d : Z2) : parityP (2 * d + 1) = true := by
  apply (parityP_true_iff _).mpr
  have h2 : parityHom (2 : Z2) = 0 := by
    rw [map_ofNat]
    decide
  rw [map_add, map_mul, h2, zero_mul, map_one, zero_add]

/-- In normalized even-offset coordinates, the zero row is the identity. -/
theorem raw0_even_chart (s d : Z2) : raw0 (s, 2 * d) = (s, d) := by
  rw [raw0_even _ _ (parityP_two_mul d), halfP_two_mul]

/-- In normalized odd-offset coordinates, the zero row has affine multiplier three. -/
theorem raw0_odd_chart (s d : Z2) : raw0 (s, 2 * d + 1) = (s + 1, 3 * d + 2) := by
  rw [raw0_odd _ _ (parityP_two_mul_add_one d)]
  congr 1
  apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
  rw [two_mul_halfP (odd_numerator_zero (parityP_two_mul_add_one d))]
  ring

/-- The even-offset one row is a continuous shear with unit multiplier three. -/
theorem raw1_even_chart (s d : Z2) : raw1 (s, 2 * d) = (s, 3 * d + shear s) := by
  rw [raw1_even _ _ (parityP_two_mul d)]
  congr 1
  apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
  rw [two_mul_halfP (even_numerator_one s (parityP_two_mul d)), mul_add, two_mul_shear]
  ring

/-- The odd-offset one row is a level translation and a continuous offset shear. -/
theorem raw1_odd_chart (s d : Z2) :
    raw1 (s, 2 * d + 1) = (s - 1, d + shear (s - 1)) := by
  rw [raw1_odd _ _ (parityP_two_mul_add_one d)]
  congr 1
  apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
  rw [two_mul_halfP (odd_numerator_one s (parityP_two_mul_add_one d)),
    mul_add, two_mul_shear]
  ring

@[simp] theorem raw0_origin : raw0 (0, 0) = (0, 0) := by
  simpa using raw0_even_chart 0 0

@[simp] theorem raw1_origin : raw1 (0, 0) = (0, 0) := by
  have hs : shear 0 = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
    rw [two_mul_shear, threePow_zero]
    ring
  simpa [hs] using raw1_even_chart 0 0

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

/-- The actual equal-weight raw transition law, with the two literal rows. -/
def rawLaw (z : RawState) : Measure RawState :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (raw0 z) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (raw1 z)

instance rawLaw_isProbabilityMeasure (z : RawState) : IsProbabilityMeasure (rawLaw z) := by
  constructor
  simpa [rawLaw, add_apply, smul_apply, smul_eq_mul]
    using ENNReal.inv_two_add_inv_two

/-- A measurable Markov kernel constructed from the literal compact arithmetic. -/
def rawKernel : Kernel RawState RawState where
  toFun := rawLaw
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [rawLaw, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hA]
    exact (measurable_const.mul
      (measurable_one.indicator (continuous_raw0.measurable hA))).add
      (measurable_const.mul
        (measurable_one.indicator (continuous_raw1.measurable hA)))

instance rawKernel_isMarkovKernel : IsMarkovKernel rawKernel :=
  ⟨fun z => rawLaw_isProbabilityMeasure z⟩

theorem rawKernel_apply (z : RawState) :
    rawKernel z = (2 : ℝ≥0∞)⁻¹ • Measure.dirac (raw0 z) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (raw1 z) := rfl

theorem lintegral_rawKernel (f : RawState → ℝ≥0∞) (z : RawState) :
    ∫⁻ x, f x ∂rawKernel z =
      (2 : ℝ≥0∞)⁻¹ * f (raw0 z) + (2 : ℝ≥0∞)⁻¹ * f (raw1 z) := by
  simp only [rawKernel_apply, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]

@[simp] theorem rawKernel_origin : rawKernel (0, 0) = Measure.dirac (0, 0) := by
  rw [rawKernel_apply, raw0_origin, raw1_origin, ← add_smul]
  rw [ENNReal.inv_two_add_inv_two, one_smul]

/-- The continuous real test-function operator of this fair-bit kernel. -/
def rawOperator (f : RawState → ℝ) (z : RawState) : ℝ :=
  (f (raw0 z) + f (raw1 z)) / 2

theorem integral_rawKernel (f : RawState → ℝ) (z : RawState) :
    ∫ x, f x ∂rawKernel z = rawOperator f z := by
  have h0 : Integrable f (Measure.dirac (raw0 z)) := integrable_dirac (by simp)
  have h1 : Integrable f (Measure.dirac (raw1 z)) := integrable_dirac (by simp)
  rw [rawKernel_apply,
    integral_add_measure (h0.smul_measure (by norm_num)) (h1.smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [rawOperator, smul_eq_mul]
  ring

theorem continuous_rawOperator {f : RawState → ℝ} (hf : Continuous f) :
    Continuous (rawOperator f) :=
  ((hf.comp continuous_raw0).add (hf.comp continuous_raw1)).div_const 2

theorem rawOperator_const (c : ℝ) (z : RawState) :
    rawOperator (fun _ => c) z = c := by simp [rawOperator]

theorem rawOperator_nonneg {f : RawState → ℝ} (hf : ∀ z, 0 ≤ f z) (z : RawState) :
    0 ≤ rawOperator f z :=
  div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num)

end
end Collatz.N04RawCompact
