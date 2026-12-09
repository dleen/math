import Collatz.N04MeasurePairing
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Fourier determination for the actual N04 raw compact space

Primitive-character vanishing is stated using the existing `cylinderCharacter`.
Finite-conductor reduction is proved, rather than assumed as a new interface.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Set MeasureTheory Topology TopologicalSpace
open Collatz.ShortcutPair
open scoped BigOperators ENNReal

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

/-- The standard character at any dyadic precision, including precision zero. -/
def dyadicCharacter (q frequency : ℕ) : AddChar Z2 ℂ :=
  ((ZMod.stdAddChar (N := 2 ^ q)).mulShift
    (frequency : ZMod (2 ^ q))).compAddMonoidHom (dyadicResidue q).toAddMonoidHom

@[simp] theorem dyadicCharacter_succ (k frequency : ℕ) :
    dyadicCharacter (k + 1) frequency = offsetChar k frequency := rfl

@[simp] theorem dyadicCharacter_zero_frequency (q : ℕ) (x : Z2) :
    dyadicCharacter q 0 x = 1 := by
  simp [dyadicCharacter]

theorem continuous_dyadicCharacter (q frequency : ℕ) :
    Continuous (dyadicCharacter q frequency) := by
  change Continuous (fun x : Z2 =>
    ZMod.stdAddChar ((frequency : ZMod (2 ^ q)) * dyadicResidue q x))
  exact (continuous_of_discreteTopology : Continuous
    (fun a : ZMod (2 ^ q) => ZMod.stdAddChar ((frequency : ZMod (2 ^ q)) * a))).comp
      (continuous_toZModPow q)

theorem dyadicCharacter_natCast (q frequency n : ℕ) :
    dyadicCharacter q frequency (n : Z2) =
      Complex.exp (2 * Real.pi * Complex.I * (frequency * n : ℕ) / (2 ^ q : ℕ)) := by
  change ZMod.stdAddChar ((frequency : ZMod (2 ^ q)) * dyadicResidue q (n : Z2)) = _
  rw [map_natCast, ← Nat.cast_mul]
  simpa only [Int.cast_natCast] using
    (ZMod.stdAddChar_coe (N := 2 ^ q) ((frequency * n : ℕ) : ℤ))

/-- An even frequency at precision `q+1` is the same actual character at precision `q`. -/
theorem dyadicCharacter_two_frequency (q frequency : ℕ) :
    dyadicCharacter (q + 1) (2 * frequency) = dyadicCharacter q frequency := by
  apply DFunLike.ext
  have heq := PadicInt.denseRange_natCast.equalizer
    (continuous_dyadicCharacter (q + 1) (2 * frequency))
    (continuous_dyadicCharacter q frequency) (funext fun n => by
      simp only [Function.comp_apply]
      rw [dyadicCharacter_natCast, dyadicCharacter_natCast]
      congr 1
      push_cast
      rw [pow_succ]
      field_simp)
  exact fun x => congrFun heq x

/-- Exact source-facing hypothesis: all primitive offset cylinder characters vanish. -/
def HasVanishingOffsetCharacters (mu : Measure RawState) : Prop :=
  ∀ (L k frequency : ℕ) (c : ZMod (2 ^ L) → ℂ), Odd frequency →
    ∫ z, cylinderCharacter L k frequency c z ∂mu = 0

/-- The primitive hypothesis covers every nonzero finite dyadic frequency. -/
theorem integral_dyadicCharacter_eq_zero (mu : Measure RawState)
    (hmu : HasVanishingOffsetCharacters mu) (L q frequency : ℕ)
    (c : ZMod (2 ^ L) → ℂ) (hpos : 0 < frequency) (hlt : frequency < 2 ^ q) :
    ∫ z, c (dyadicResidue L z.1) * dyadicCharacter q frequency z.2 ∂mu = 0 := by
  induction q generalizing frequency with
  | zero => simp only [pow_zero] at hlt; omega
  | succ q ih =>
    rcases Nat.even_or_odd frequency with heven | hodd
    · rcases heven with ⟨m, hm⟩
      have hm' : frequency = 2 * m := by omega
      rw [hm']
      rw [dyadicCharacter_two_frequency]
      apply ih m (by omega)
      rw [pow_succ] at hlt
      omega
    · exact hmu L q frequency c hodd

/-- A finite function is recovered from its actual standard finite Fourier coefficients. -/
theorem jointGrid_fourier_expansion (q : ℕ) (F : ResiduePair q → ℂ) (z : RawState) :
    F (jointResidue q z) = (2 ^ q : ℂ)⁻¹ *
      ∑ j : ZMod (2 ^ q),
        (ZMod.dft (fun d => F (dyadicResidue q z.1, d)) j) *
          dyadicCharacter q j.val z.2 := by
  have h := congrFun
    ((ZMod.dft (N := 2 ^ q) (E := ℂ)).symm_apply_apply
      (fun d => F (dyadicResidue q z.1, d))) (dyadicResidue q z.2)
  rw [ZMod.invDFT_apply] at h
  have hc (j : ZMod (2 ^ q)) : dyadicCharacter q j.val z.2 =
      ZMod.stdAddChar (j * dyadicResidue q z.2) := by
    change ZMod.stdAddChar ((j.val : ZMod (2 ^ q)) * dyadicResidue q z.2) = _
    rw [ZMod.natCast_zmod_val]
  simpa only [jointResidue, smul_eq_mul, hc, mul_comm, Nat.cast_pow, Nat.cast_ofNat] using h.symm

/-- Equality of actual finite-character pairings determines all finite joint test integrals. -/
theorem integral_jointGrid_eq_of_character_pairings
    (mu nu : Measure RawState) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (q : ℕ)
    (h : ∀ (frequency : ℕ) (c : ZMod (2 ^ q) → ℂ), frequency < 2 ^ q →
      ∫ z, c (dyadicResidue q z.1) * dyadicCharacter q frequency z.2 ∂mu =
      ∫ z, c (dyadicResidue q z.1) * dyadicCharacter q frequency z.2 ∂nu)
    (F : ResiduePair q → ℂ) :
    ∫ z, F (jointResidue q z) ∂mu = ∫ z, F (jointResidue q z) ∂nu := by
  let g (j : ZMod (2 ^ q)) (z : RawState) : ℂ :=
    (ZMod.dft (fun d => F (dyadicResidue q z.1, d)) j) * dyadicCharacter q j.val z.2
  have hg (j : ZMod (2 ^ q)) : Continuous (g j) := by
    exact (((continuous_of_discreteTopology : Continuous
      (fun a : ZMod (2 ^ q) => ZMod.dft (fun d => F (a, d)) j)).comp
      (continuous_toZModPow q)).comp continuous_fst).mul
        ((continuous_dyadicCharacter q j.val).comp continuous_snd)
  have hi (rho : Measure RawState) [IsFiniteMeasure rho] :
      (∫ z, F (jointResidue q z) ∂rho) =
        (2 ^ q : ℂ)⁻¹ * ∑ j : ZMod (2 ^ q), ∫ z, g j z ∂rho := by
    simp_rw [jointGrid_fourier_expansion q F]
    rw [integral_const_mul]
    congr 1
    exact integral_finsetSum _ (fun j _ =>
      (hg j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hi mu, hi nu]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact h j.val (fun a => ZMod.dft (fun d => F (a, d)) j) j.val_lt

/-- Normalized offset Haar annihilates every nonzero dyadic character. -/
theorem integral_dyadicCharacter_haar_eq_zero (q frequency : ℕ)
    (hpos : 0 < frequency) (hlt : frequency < 2 ^ q) :
    ∫ D, dyadicCharacter q frequency D ∂haar = 0 := by
  have hf : dyadicCharacter q frequency 1 ≠ 1 := by
    change ZMod.stdAddChar ((frequency : ZMod (2 ^ q)) * dyadicResidue q 1) ≠ 1
    rw [map_one, mul_one]
    intro heq
    have hz : (frequency : ZMod (2 ^ q)) = 0 := by
      apply ZMod.injective_stdAddChar
      simpa only [AddChar.map_zero_eq_one] using heq
    exact Nat.not_dvd_of_pos_of_lt hpos hlt
      ((ZMod.natCast_eq_zero_iff frequency (2 ^ q)).mp hz)
  have ht := integral_add_left_eq_self (μ := haar) (dyadicCharacter q frequency) (1 : Z2)
  simp_rw [AddChar.map_add_eq_mul] at ht
  rw [integral_const_mul] at ht
  have hz : (dyadicCharacter q frequency 1 - 1) *
      (∫ D, dyadicCharacter q frequency D ∂haar) = 0 := by
    linear_combination ht
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hf)

/-- Product of any finite level law with offset Haar has zero nonzero offset pairings. -/
theorem integral_dyadicCylinder_prod_haar_eq_zero (sigma : Measure Z2)
    [IsFiniteMeasure sigma] (L q frequency : ℕ) (c : ZMod (2 ^ L) → ℂ)
    (hpos : 0 < frequency) (hlt : frequency < 2 ^ q) :
    ∫ z : RawState, c (dyadicResidue L z.1) * dyadicCharacter q frequency z.2
      ∂sigma.prod haar = 0 := by
  have hc : Continuous (fun z : RawState =>
      c (dyadicResidue L z.1) * dyadicCharacter q frequency z.2) :=
    (((continuous_of_discreteTopology : Continuous c).comp
      (continuous_toZModPow L)).comp continuous_fst).mul
        ((continuous_dyadicCharacter q frequency).comp continuous_snd)
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_const_mul, integral_dyadicCharacter_haar_eq_zero q frequency hpos hlt,
    mul_zero]
  exact integral_zero Z2 ℂ

/-- Pure level test integrals are preserved by replacing conditional offsets by Haar. -/
theorem integral_level_prod_haar (mu : Measure RawState) [IsFiniteMeasure mu]
    (L : ℕ) (c : ZMod (2 ^ L) → ℂ) :
    ∫ z : RawState, c (dyadicResidue L z.1) ∂(Measure.map Prod.fst mu).prod haar =
      ∫ z, c (dyadicResidue L z.1) ∂mu := by
  let sigma := Measure.map (Prod.fst : RawState → Z2) mu
  let : IsFiniteMeasure sigma := mu.isFiniteMeasure_map Prod.fst
  have hc : Continuous (fun s : Z2 => c (dyadicResidue L s)) :=
    (continuous_of_discreteTopology : Continuous c).comp (continuous_toZModPow L)
  have hz : Continuous (fun z : RawState => c (dyadicResidue L z.1)) :=
    hc.comp continuous_fst
  rw [integral_prod _ (hz.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [integral_const, probReal_univ, one_smul]
  exact integral_map_of_stronglyMeasurable measurable_fst hc.stronglyMeasurable

/-- Primitive-character vanishing fixes every finite joint test to the product law. -/
theorem integral_jointGrid_eq_level_prod_haar (mu : Measure RawState) [IsFiniteMeasure mu]
    (hmu : HasVanishingOffsetCharacters mu) (q : ℕ) (F : ResiduePair q → ℂ) :
    ∫ z, F (jointResidue q z) ∂mu =
      ∫ z, F (jointResidue q z) ∂(Measure.map Prod.fst mu).prod haar := by
  let sigma := Measure.map (Prod.fst : RawState → Z2) mu
  let : IsFiniteMeasure sigma := mu.isFiniteMeasure_map Prod.fst
  apply integral_jointGrid_eq_of_character_pairings mu (sigma.prod haar) q _ F
  intro frequency c hlt
  by_cases hz : frequency = 0
  · subst frequency
    simp only [dyadicCharacter_zero_frequency, mul_one]
    exact (integral_level_prod_haar mu q c).symm
  · have hpos : 0 < frequency := Nat.pos_of_ne_zero hz
    rw [integral_dyadicCharacter_eq_zero mu hmu q q frequency c hpos hlt,
      integral_dyadicCylinder_prod_haar_eq_zero sigma q q frequency c hpos hlt]

private def jointCylinder (q : ℕ) (x : RawState) : Set RawState :=
  jointResidue q ⁻¹' {jointResidue q x}

private def jointCylinders : Set (Set RawState) :=
  {s | ∃ (q : ℕ) (x : RawState), s = jointCylinder q x}

private lemma jointCylinder_eq_closedBall (q : ℕ) (x : RawState) :
    jointCylinder q x = Metric.closedBall x ((2 : ℝ) ^ (-(q : ℤ))) := by
  have heq : jointCylinder q x =
      (PadicInt.toZModPow (p := 2) q ⁻¹' {PadicInt.toZModPow q x.1}) ×ˢ
      (PadicInt.toZModPow (p := 2) q ⁻¹' {PadicInt.toZModPow q x.2}) := by
    ext z
    simp only [jointCylinder, jointResidue, dyadicResidue,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
  rw [heq, toZModPow_fiber_eq_closedBall, toZModPow_fiber_eq_closedBall]
  exact closedBall_prod_same x.1 x.2 _

private lemma jointCylinders_basis : IsTopologicalBasis jointCylinders := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨q, x, rfl⟩
    exact (isOpen_discrete ({jointResidue q x} : Set (ResiduePair q))).preimage
      (continuous_jointResidue q)
  · intro x u hxu hu
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu x hxu
    obtain ⟨q, hq⟩ := PadicInt.exists_pow_neg_lt (p := 2) hε
    refine ⟨jointCylinder q x, ⟨q, x, rfl⟩, ?_, ?_⟩
    · change jointResidue q x ∈ ({jointResidue q x} : Set (ResiduePair q))
      exact Set.mem_singleton _
    · rw [jointCylinder_eq_closedBall]
      intro y hy
      apply hball
      exact lt_of_le_of_lt hy hq

private lemma jointCylinders_pi : IsPiSystem jointCylinders := by
  rintro _ ⟨q, x, rfl⟩ _ ⟨r, y, rfl⟩ ⟨w, hwq, hwr⟩
  change jointResidue q w = jointResidue q x at hwq
  change jointResidue r w = jointResidue r y at hwr
  rcases le_total q r with hqr | hrq
  · refine ⟨r, y, Set.inter_eq_right.mpr ?_⟩
    intro z hz
    change jointResidue r z = jointResidue r y at hz
    change jointResidue q z = jointResidue q x
    exact (jointResidue_refine hqr (hz.trans hwr.symm)).trans hwq
  · refine ⟨q, x, Set.inter_eq_left.mpr ?_⟩
    intro z hz
    change jointResidue q z = jointResidue q x at hz
    change jointResidue r z = jointResidue r y
    exact (jointResidue_refine hrq (hz.trans hwq.symm)).trans hwr


/-- Equality of actual finite joint test integrals determines a finite raw measure. -/
theorem measure_eq_of_jointGrid_integral (mu nu : Measure RawState)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hgrid : ∀ (q : ℕ) (F : ResiduePair q → ℂ),
      ∫ z, F (jointResidue q z) ∂mu = ∫ z, F (jointResidue q z) ∂nu) : mu = nu := by
  have hgen : (inferInstance : MeasurableSpace RawState) =
      MeasurableSpace.generateFrom jointCylinders := by
    have hb : (inferInstance : MeasurableSpace RawState) = borel RawState :=
      BorelSpace.measurable_eq
    exact hb.trans jointCylinders_basis.borel_eq_generateFrom
  have hmass (q : ℕ) (x : RawState) : mu (jointCylinder q x) = nu (jointCylinder q x) := by
    let F : ResiduePair q → ℂ :=
      ({jointResidue q x} : Set (ResiduePair q)).indicator (fun _ => 1)
    have htest : (fun z => F (jointResidue q z)) =
        (jointCylinder q x).indicator (fun _ : RawState => (1 : ℂ)) := by
      funext z
      by_cases hz : jointResidue q z = jointResidue q x <;>
        simp [F, jointCylinder, Set.indicator, hz]
    have hs : MeasurableSet (jointCylinder q x) :=
      (continuous_jointResidue q).measurable (measurableSet_singleton _)
    have hh := hgrid q F
    rw [htest, integral_indicator hs, integral_indicator hs] at hh
    simp only [setIntegral_const, Complex.real_smul, mul_one] at hh
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top mu _) (measure_ne_top nu _)).mp
    exact Complex.ofReal_injective hh
  apply MeasureTheory.ext_of_generate_finite jointCylinders hgen jointCylinders_pi
  · rintro _ ⟨q, x, rfl⟩
    exact hmass q x
  · have hh := hgrid 0 (fun _ => (1 : ℂ))
    simp only [integral_const, Complex.real_smul, mul_one] at hh
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top mu _) (measure_ne_top nu _)).mp
    exact Complex.ofReal_injective hh

/-- Character vanishing gives literal independence and conditional offset Haar. -/
theorem measure_eq_level_prod_haar (mu : Measure RawState) [IsFiniteMeasure mu]
    (hmu : HasVanishingOffsetCharacters mu) : mu = mu.fst.prod haar := by
  let : IsFiniteMeasure (Measure.map (Prod.fst : RawState → Z2) mu) :=
    mu.isFiniteMeasure_map Prod.fst
  apply measure_eq_of_jointGrid_integral
  exact integral_jointGrid_eq_level_prod_haar mu hmu

/-- The primitive conductor-two character is exactly the literal offset parity sign. -/
theorem offsetChar_parity (D : Z2) :
    offsetChar 0 1 D = if parityP D then -1 else 1 := by
  have heq : dyadicResidue 1 = parityHom := by
    apply ZMod.ringHom_eq_of_ker_eq
    rw [PadicInt.ker_toZModPow, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    simp
  change ZMod.stdAddChar ((1 : ZMod 2) * dyadicResidue 1 D) = _
  rw [one_mul, heq]
  cases hD : parityP D
  · rw [(parityP_false_iff D).mp hD]
    simp only [Bool.false_eq_true, ite_false, AddChar.map_zero_eq_one]
  · rw [(parityP_true_iff D).mp hD]
    simpa only [pow_zero, ite_true] using stdAddChar_dyadic_half 0

/-- The literal raw operator on a pure level character, including its parity correction. -/
theorem rawComplexOperator_level_character (q frequency : ℕ) (z : RawState) :
    rawComplexOperator (fun w => dyadicCharacter q frequency w.1) z =
      ((2 + dyadicCharacter q frequency 1 + dyadicCharacter q frequency (-1)) / 4) *
        dyadicCharacter q frequency z.1 +
      ((2 - dyadicCharacter q frequency 1 - dyadicCharacter q frequency (-1)) / 4) *
        (dyadicCharacter q frequency z.1 * offsetChar 0 1 z.2) := by
  rcases z with ⟨s, D⟩
  rw [offsetChar_parity]
  cases hD : parityP D
  · simp only [rawComplexOperator, raw0_even s D hD, raw1_even s D hD,
      Bool.false_eq_true, ite_false, mul_one]
    ring
  · simp only [rawComplexOperator, raw0_odd s D hD, raw1_odd s D hD,
      ite_true]
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring

/-- Actual raw stationarity removes every nonconstant pure level Fourier mode. -/
theorem integral_level_character_stationary_eq_zero (mu : Measure RawState)
    [IsFiniteMeasure mu] (hstationary : Collatz.N04AffineCurveStationary.RawStationary mu)
    (hmu : HasVanishingOffsetCharacters mu) (q frequency : ℕ)
    (hpos : 0 < frequency) (hlt : frequency < 2 ^ q) :
    ∫ z, dyadicCharacter q frequency z.1 ∂mu = 0 := by
  let f : RawState → ℂ := fun z => dyadicCharacter q frequency z.1
  let r : ℂ := dyadicCharacter q frequency 1
  let t : ℂ := dyadicCharacter q frequency (-1)
  let a : ℂ := (2 + r + t) / 4
  let b : ℂ := (2 - r - t) / 4
  have hf : Continuous f := (continuous_dyadicCharacter q frequency).comp continuous_fst
  have hg : Continuous (fun z : RawState => f z * offsetChar 0 1 z.2) :=
    hf.mul ((continuous_offsetChar 0 1).comp continuous_snd)
  have hvan : ∫ z, f z * offsetChar 0 1 z.2 ∂mu = 0 := by
    exact hmu q 0 1 (fun j => ZMod.stdAddChar ((frequency : ZMod (2 ^ q)) * j))
      (by norm_num)
  have heq : rawComplexOperator f =
      fun z => a * f z + b * (f z * offsetChar 0 1 z.2) :=
    funext (rawComplexOperator_level_character q frequency)
  have hstat := integral_rawComplexOperator_stationary mu hstationary f hf
  rw [heq, integral_add
    ((hf.const_mul a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hg.const_mul b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const_mul, integral_const_mul, hvan, mul_zero, add_zero] at hstat
  have hr : r ≠ 1 := by
    change ZMod.stdAddChar ((frequency : ZMod (2 ^ q)) * dyadicResidue q 1) ≠ 1
    rw [map_one, mul_one]
    intro hh
    have hz : (frequency : ZMod (2 ^ q)) = 0 := by
      apply ZMod.injective_stdAddChar
      simpa only [AddChar.map_zero_eq_one] using hh
    exact Nat.not_dvd_of_pos_of_lt hpos hlt
      ((ZMod.natCast_eq_zero_iff frequency (2 ^ q)).mp hz)
  have hrt : r * t = 1 := by
    dsimp [r, t]
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have ha : a ≠ 1 := by
    intro hh
    have hsum : r + t = 2 := by dsimp [a] at hh; linear_combination 4 * hh
    have hsq : (r - 1) * (r - 1) = 0 := by
      linear_combination r * hsum - hrt
    exact hr (sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id))
  have hprod : (a - 1) * (∫ z, f z ∂mu) = 0 := by linear_combination hstat
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr ha)

/-- One-variable finite Fourier inversion transfers equality of the actual character means. -/
theorem integral_residue_test_eq_of_character_means
    (mu nu : Measure RawState) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (p : RawState → Z2) (hp : Continuous p) (q : ℕ)
    (hmean : ∀ frequency : ℕ, frequency < 2 ^ q →
      ∫ z, dyadicCharacter q frequency (p z) ∂mu =
      ∫ z, dyadicCharacter q frequency (p z) ∂nu)
    (c : ZMod (2 ^ q) → ℂ) :
    ∫ z, c (dyadicResidue q (p z)) ∂mu =
      ∫ z, c (dyadicResidue q (p z)) ∂nu := by
  have hx (z : RawState) : c (dyadicResidue q (p z)) = (2 ^ q : ℂ)⁻¹ *
      ∑ j : ZMod (2 ^ q), ZMod.dft c j * dyadicCharacter q j.val (p z) := by
    simpa only [jointResidue] using
      jointGrid_fourier_expansion q (fun a => c a.2) (0, p z)
  have hg (j : ZMod (2 ^ q)) : Continuous
      (fun z : RawState => ZMod.dft c j * dyadicCharacter q j.val (p z)) :=
    ((continuous_dyadicCharacter q j.val).comp hp).const_mul _
  have hi (rho : Measure RawState) [IsFiniteMeasure rho] :
      (∫ z, c (dyadicResidue q (p z)) ∂rho) =
        (2 ^ q : ℂ)⁻¹ * ∑ j : ZMod (2 ^ q),
          ZMod.dft c j * (∫ z, dyadicCharacter q j.val (p z) ∂rho) := by
    simp_rw [hx]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ =>
      (hg j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [integral_const_mul]
  rw [hi mu, hi nu]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hmean j.val j.val_lt]

/-- The actual normalized raw product Haar has the same level character means as level Haar. -/
theorem integral_level_character_rawHaar (q frequency : ℕ) :
    ∫ z, dyadicCharacter q frequency z.1 ∂rawHaar =
      ∫ s, dyadicCharacter q frequency s ∂haar := by
  have hc : Continuous (fun z : RawState => dyadicCharacter q frequency z.1) :=
    (continuous_dyadicCharacter q frequency).comp continuous_fst
  rw [rawHaar, integral_prod _ (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [integral_const, probReal_univ, one_smul]

/-- Actual stationary character vanishing fixes every finite level test to normalized Haar. -/
theorem integral_level_grid_stationary_eq_rawHaar (mu : Measure RawState)
    [IsProbabilityMeasure mu] (hstationary : Collatz.N04AffineCurveStationary.RawStationary mu)
    (hmu : HasVanishingOffsetCharacters mu) (q : ℕ) (c : ZMod (2 ^ q) → ℂ) :
    ∫ z, c (dyadicResidue q z.1) ∂mu = ∫ z, c (dyadicResidue q z.1) ∂rawHaar := by
  apply integral_residue_test_eq_of_character_means mu rawHaar Prod.fst continuous_fst q _ c
  intro frequency hlt
  by_cases hz : frequency = 0
  · subst frequency
    simp only [dyadicCharacter_zero_frequency, integral_const, probReal_univ, one_smul]
  · have hpos := Nat.pos_of_ne_zero hz
    rw [integral_level_character_stationary_eq_zero mu hstationary hmu q frequency hpos hlt,
      integral_level_character_rawHaar,
      integral_dyadicCharacter_haar_eq_zero q frequency hpos hlt]

/-- Source-facing stationary uniqueness from the exact existing primitive character hypothesis. -/
theorem raw_stationary_eq_rawHaar_of_character_vanishing (mu : Measure RawState)
    [IsProbabilityMeasure mu] (hstationary : Collatz.N04AffineCurveStationary.RawStationary mu)
    (hmu : HasVanishingOffsetCharacters mu) : mu = rawHaar := by
  apply measure_eq_of_jointGrid_integral
  intro q F
  apply integral_jointGrid_eq_of_character_pairings mu rawHaar q _ F
  intro frequency c hlt
  by_cases hz : frequency = 0
  · subst frequency
    simp only [dyadicCharacter_zero_frequency, mul_one]
    exact integral_level_grid_stationary_eq_rawHaar mu hstationary hmu q c
  · have hpos := Nat.pos_of_ne_zero hz
    rw [integral_dyadicCharacter_eq_zero mu hmu q q frequency c hpos hlt]
    exact (integral_dyadicCylinder_prod_haar_eq_zero haar q q frequency c hpos hlt).symm

/-- The level marginal Haar consequence uses the literal raw stationary equation. -/
theorem raw_stationary_fst_eq_haar_of_character_vanishing (mu : Measure RawState)
    [IsProbabilityMeasure mu] (hstationary : Collatz.N04AffineCurveStationary.RawStationary mu)
    (hmu : HasVanishingOffsetCharacters mu) : mu.fst = haar := by
  rw [raw_stationary_eq_rawHaar_of_character_vanishing mu hstationary hmu]
  change Measure.map Prod.fst (haar.prod haar) = haar
  simp only [Measure.map_fst_prod, measure_univ, one_smul]

end
end Collatz.N04RawCompact
