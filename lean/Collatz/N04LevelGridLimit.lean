import Collatz.N04ActualEpochFourier
import Collatz.N04EpochStartup
import Collatz.N04FourierDetermination

/-! Fixed finite-grid level limits of actual expected epoch occupation.
Fourier inversion is applied at fixed precision, retaining the actual expected
count denominator and every signed integer initial offset. -/

namespace Collatz.N04LevelGridLimit

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockMartingale
open Collatz.N04ExcursionProcess Collatz.N04EpochRestartLaw Collatz.N04EpochLevelLaw
open Collatz.N04EpochStartup Collatz.N04ActualEpochNormalizer Collatz.N04ActualEpochFourier
open Collatz.N04LazyEpochNormalizer Collatz.N04LazyEpochFourier
open scoped ENNReal BigOperators Topology Classical

local instance gridLimitMeasurableState : MeasurableSpace State := ⊤
local instance gridLimitMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance gridLimitBorelZ2 : BorelSpace Z2 := ⟨rfl⟩
local instance gridLimitFiniteEpoch (p : State) (v : ℕ) : IsFiniteMeasure (epochStateLaw p v) :=
  ⟨by rw [epochStateLaw_mass]; exact measure_lt_top clockTapeLaw _⟩
local instance gridLimitFiniteChartEpoch (p : State) (v : ℕ) : IsFiniteMeasure (epochLaw p v) :=
  ⟨by rw [epochLaw_mass]; exact measure_lt_top clockTapeLaw _⟩
local instance gridLimitFiniteOccupation (p : State) (m : ℕ) : IsFiniteMeasure (epochOccupation p m) :=
  ⟨(epochOccupation_mass_le p m).trans_lt (by finiteness)⟩

theorem all_offset_real_level_expectation_nonneg (D : ℤ) (v : ℕ) (f : ℕ → ℝ)
    (B : ℝ) (hf : ∀ j, |f j| ≤ B) (hf0 : ∀ j, 0 ≤ f j) :
    (∫ y, f (epochIndex y) ∂epochStateLaw ⟨1, D⟩ v) = levelExpect v f 0 := by
  have h := all_offset_epoch_level_expectation D v (fun j => ENNReal.ofReal (f j))
  rw [← ofReal_levelExpect hf0] at h
  have hr := ofReal_integral_eq_lintegral_ofReal
    (integrable_epoch_level ⟨1, D⟩ v f B hf) (Eventually.of_forall (fun y => hf0 (epochIndex y)))
  have heq := congrArg ENNReal.toReal (hr.trans h)
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun y => hf0 (epochIndex y))),
    ENNReal.toReal_ofReal (levelExpect_nonneg hf0 v 0)] at heq
  exact heq

theorem all_offset_real_level_expectation (D : ℤ) (v : ℕ) (f : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ j, |f j| ≤ B) :
    (∫ y, f (epochIndex y) ∂epochStateLaw ⟨1, D⟩ v) = levelExpect v f 0 := by
  have hg0 (j : ℕ) : 0 ≤ f j + B := by linarith [(abs_le.mp (hf j)).1]
  have hg (j : ℕ) : |f j + B| ≤ 2 * B := by
    have h := abs_add_le (f j) B
    rw [abs_of_nonneg hB] at h
    linarith [hf j]
  have hc (j : ℕ) : |B| ≤ B := by rw [abs_of_nonneg hB]
  have hs := all_offset_real_level_expectation_nonneg D v (fun j => f j + B) (2 * B) hg hg0
  have ht := all_offset_real_level_expectation_nonneg D v (fun _ => B) B hc (fun _ => hB)
  rw [integral_add (integrable_epoch_level _ v f B hf) (integrable_const B), levelExpect_add] at hs
  linarith

theorem all_offset_actualLevelPayment (D : ℤ) (m : ℕ) (f : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ j, |f j| ≤ B) :
    actualLevelPayment ⟨1, D⟩ m f = testPayment f m := by
  unfold actualLevelPayment testPayment
  apply Finset.sum_congr rfl
  intro v _
  exact all_offset_real_level_expectation D v f B hB hf

def mode (q k n : ℕ) : ℂ :=
  ZMod.stdAddChar ((k : ZMod (2 ^ q)) * (n : ZMod (2 ^ q)))

def complexPayment (p : State) (m : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ v ∈ Finset.range m, ∫ y, f (epochIndex y) ∂epochStateLaw p v

def normalizedMode (D : ℤ) (q k m : ℕ) : ℂ :=
  complexPayment ⟨1, D⟩ m (mode q k) / (epochNormalizer ⟨1, D⟩ m : ℂ)

theorem complexPayment_ofReal (p : State) (m : ℕ) (f : ℕ → ℝ) :
    complexPayment p m (fun j => (f j : ℂ)) = (actualLevelPayment p m f : ℂ) := by
  simp only [complexPayment, actualLevelPayment, integral_complex_ofReal, Complex.ofReal_sum]

theorem mode_trig (q k n : ℕ) :
    mode q k n = (cosineTest (dyadicAngle q k) n : ℂ) +
      (sineTest (dyadicAngle q k) n : ℂ) * Complex.I := by
  have hc : mode q k n = dyadicCharacter q k (n : Z2) := by
    change ZMod.stdAddChar ((k : ZMod (2 ^ q)) * (n : ZMod (2 ^ q))) =
      ZMod.stdAddChar ((k : ZMod (2 ^ q)) * dyadicResidue q (n : Z2))
    rw [map_natCast]
  rw [hc, dyadicCharacter_natCast]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (k * n : ℕ) / (2 ^ q : ℕ) =
      (((n : ℝ) * dyadicAngle q k : ℝ) : ℂ) * Complex.I := by
    unfold dyadicAngle
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I]
  rfl

set_option maxHeartbeats 800000 in
theorem complexPayment_mode (p : State) (m q k : ℕ) :
    complexPayment p m (mode q k) =
      (actualLevelPayment p m (cosineTest (dyadicAngle q k)) : ℂ) +
        (actualLevelPayment p m (sineTest (dyadicAngle q k)) : ℂ) * Complex.I := by
  have hi0 (v : ℕ) : Integrable
      (fun y => (cosineTest (dyadicAngle q k) (epochIndex y) : ℂ)) (epochStateLaw p v) := by
    have hr : Integrable (fun y => cosineTest (dyadicAngle q k) (epochIndex y))
        (epochStateLaw p v) :=
      integrable_epoch_level p v (cosineTest (dyadicAngle q k)) 1
        (fun j => Real.abs_cos_le_one _)
    exact hr.ofReal
  have hi1 (v : ℕ) : Integrable
      (fun y => (sineTest (dyadicAngle q k) (epochIndex y) : ℂ) * Complex.I) (epochStateLaw p v) := by
    have hr : Integrable (fun y => sineTest (dyadicAngle q k) (epochIndex y))
        (epochStateLaw p v) :=
      integrable_epoch_level p v (sineTest (dyadicAngle q k)) 1 (fun j => Real.abs_sin_le_one _)
    have hz : Integrable (fun y => (sineTest (dyadicAngle q k) (epochIndex y) : ℂ))
        (epochStateLaw p v) := hr.ofReal
    exact hz.mul_const Complex.I
  unfold complexPayment actualLevelPayment
  simp_rw [mode_trig, integral_add (hi0 _) (hi1 _), integral_mul_const, integral_complex_ofReal]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Complex.ofReal_sum]

theorem normalizedMode_nonzero_limit (D : ℤ) (q k : ℕ) (hk : 0 < k) (hkq : k < 2 ^ q) :
    Tendsto (normalizedMode D q k) atTop (𝓝 0) := by
  have hc : Tendsto (fun m => actualLevelPayment ⟨1, D⟩ m (cosineTest (dyadicAngle q k)) /
      epochNormalizer ⟨1, D⟩ m) atTop (𝓝 0) := by
    have hpay (m : ℕ) := all_offset_actualLevelPayment D m (cosineTest (dyadicAngle q k)) 1
      (by norm_num) (fun j => Real.abs_cos_le_one _)
    simpa only [hpay, all_offset_epochNormalizer_eq] using normalized_dyadic_cosine q k hk hkq
  have hs : Tendsto (fun m => actualLevelPayment ⟨1, D⟩ m (sineTest (dyadicAngle q k)) /
      epochNormalizer ⟨1, D⟩ m) atTop (𝓝 0) := by
    have hpay (m : ℕ) := all_offset_actualLevelPayment D m (sineTest (dyadicAngle q k)) 1
      (by norm_num) (fun j => Real.abs_sin_le_one _)
    simpa only [hpay, all_offset_epochNormalizer_eq] using normalized_dyadic_sine q k hk hkq
  have h := ((Complex.continuous_ofReal.tendsto 0).comp hc).add
    (((Complex.continuous_ofReal.tendsto 0).comp hs).mul_const Complex.I)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
  have heq (m : ℕ) : normalizedMode D q k m =
      ((actualLevelPayment ⟨1, D⟩ m (cosineTest (dyadicAngle q k)) /
        epochNormalizer ⟨1, D⟩ m : ℝ) : ℂ) +
      ((actualLevelPayment ⟨1, D⟩ m (sineTest (dyadicAngle q k)) /
        epochNormalizer ⟨1, D⟩ m : ℝ) : ℂ) * Complex.I := by
    rw [normalizedMode, complexPayment_mode]
    push_cast
    ring
  apply h.congr'
  exact Eventually.of_forall (fun m => (heq m).symm)

theorem normalizedMode_zero_limit (D : ℤ) (q : ℕ) :
    Tendsto (normalizedMode D q 0) atTop (𝓝 1) := by
  have heq (m : ℕ) : complexPayment ⟨1, D⟩ m (mode q 0) =
      (epochNormalizer ⟨1, D⟩ m : ℂ) := by
    have hm : mode q 0 = fun _ => (1 : ℂ) := by funext n; simp [mode]
    rw [hm]
    have h := complexPayment_ofReal ⟨1, D⟩ m (fun _ => 1)
    rw [all_offset_actualLevelPayment D m (fun _ => 1) 1 (by norm_num)
      (fun _ => by norm_num)] at h
    rw [all_offset_epochNormalizer_eq]
    simpa only [Complex.ofReal_one, testPayment, levelNormalizer, levelSurvival] using h
  apply tendsto_const_nhds.congr'
  filter_upwards [(all_offset_epochNormalizer_tendsto_atTop D).eventually_gt_atTop 0] with m hm
  rw [normalizedMode, heq, div_self (by exact_mod_cast ne_of_gt hm)]

theorem integrable_grid (p : State) (v q : ℕ) (F : ZMod (2 ^ q) → ℂ) :
    Integrable (fun y => F (epochIndex y : ZMod (2 ^ q))) (epochStateLaw p v) := by
  apply Integrable.of_bound (measurable_from_top
    (f := fun y => F (epochIndex y : ZMod (2 ^ q)))).aestronglyMeasurable
      (∑ a : ZMod (2 ^ q), ‖F a‖)
  exact Eventually.of_forall (fun y => Finset.single_le_sum (fun a _ => norm_nonneg (F a))
    (Finset.mem_univ (epochIndex y : ZMod (2 ^ q))))

theorem grid_expansion (q : ℕ) (F : ZMod (2 ^ q) → ℂ) (n : ℕ) :
    F (n : ZMod (2 ^ q)) = (2 ^ q : ℂ)⁻¹ *
      ∑ k : ZMod (2 ^ q), ZMod.dft F k * mode q k.val n := by
  have h := congrFun ((ZMod.dft (N := 2 ^ q) (E := ℂ)).symm_apply_apply F) (n : ZMod (2 ^ q))
  rw [ZMod.invDFT_apply] at h
  have hk (k : ZMod (2 ^ q)) : mode q k.val n = ZMod.stdAddChar (k * (n : ZMod (2 ^ q))) := by
    simp only [mode, ZMod.natCast_zmod_val]
  simpa only [smul_eq_mul, hk, mul_comm, Nat.cast_pow, Nat.cast_ofNat] using h.symm

theorem complexPayment_grid_expansion (p : State) (m q : ℕ) (F : ZMod (2 ^ q) → ℂ) :
    complexPayment p m (fun n => F (n : ZMod (2 ^ q))) = (2 ^ q : ℂ)⁻¹ *
      ∑ k : ZMod (2 ^ q), ZMod.dft F k * complexPayment p m (mode q k.val) := by
  have hi (v : ℕ) : (∫ y, F (epochIndex y : ZMod (2 ^ q)) ∂epochStateLaw p v) =
      (2 ^ q : ℂ)⁻¹ * ∑ k : ZMod (2 ^ q), ZMod.dft F k *
        (∫ y, mode q k.val (epochIndex y) ∂epochStateLaw p v) := by
    simp_rw [grid_expansion q F]
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => by
      simpa only [mode, ZMod.natCast_zmod_val] using
        integrable_grid p v q (fun a => ZMod.dft F k * ZMod.stdAddChar (k * a)))]
    simp_rw [integral_const_mul]
  unfold complexPayment
  simp_rw [hi]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]

theorem normalized_grid_expansion (D : ℤ) (m q : ℕ) (F : ZMod (2 ^ q) → ℂ) :
    complexPayment ⟨1, D⟩ m (fun n => F (n : ZMod (2 ^ q))) /
      (epochNormalizer ⟨1, D⟩ m : ℂ) = (2 ^ q : ℂ)⁻¹ *
        ∑ k : ZMod (2 ^ q), ZMod.dft F k * normalizedMode D q k.val m := by
  rw [complexPayment_grid_expansion, mul_div_assoc, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold normalizedMode
  ring

/-- Every fixed finite level-grid observer converges to its uniform grid
average under the actual expected-count occupation, for all signed offsets. -/
theorem actual_fixed_grid_limit (D : ℤ) (q : ℕ) (F : ZMod (2 ^ q) → ℂ) :
    Tendsto (fun m => complexPayment ⟨1, D⟩ m (fun n => F (n : ZMod (2 ^ q))) /
      (epochNormalizer ⟨1, D⟩ m : ℂ)) atTop (𝓝 ((∑ a, F a) / (2 ^ q : ℂ))) := by
  have hm (k : ZMod (2 ^ q)) : Tendsto (normalizedMode D q k.val) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
    by_cases hk : k = 0
    · subst k
      simpa using normalizedMode_zero_limit D q
    · have hpos : 0 < k.val := by
        by_contra h
        have hz : k.val = 0 := by omega
        have hc := ZMod.natCast_zmod_val k
        rw [hz, Nat.cast_zero] at hc
        exact hk hc.symm
      simpa only [hk, ite_false] using normalizedMode_nonzero_limit D q k.val hpos k.val_lt
  have hsum := tendsto_finsetSum Finset.univ (fun k _ => (hm k).const_mul (ZMod.dft F k))
  have h := hsum.const_mul ((2 ^ q : ℂ)⁻¹)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ZMod.dft_apply_zero] at h
  have hlimit : (2 ^ q : ℂ)⁻¹ * ∑ a, F a = (∑ a, F a) / (2 ^ q : ℂ) := by ring
  rw [hlimit] at h
  apply h.congr'
  exact Eventually.of_forall (fun m => (normalized_grid_expansion D m q F).symm)

/-- In particular each fixed residue cell has its exact Haar limit. -/
theorem actual_fixed_grid_cell_limit (D : ℤ) (q : ℕ) (a : ZMod (2 ^ q)) :
    Tendsto (fun m => actualLevelPayment ⟨1, D⟩ m
      (fun n => if (n : ZMod (2 ^ q)) = a then 1 else 0) / epochNormalizer ⟨1, D⟩ m)
      atTop (𝓝 ((2 : ℝ) ^ q)⁻¹) := by
  let F : ZMod (2 ^ q) → ℂ := fun b => if b = a then 1 else 0
  have h := actual_fixed_grid_limit D q F
  have heq (m : ℕ) : complexPayment ⟨1, D⟩ m (fun n => F (n : ZMod (2 ^ q))) =
      (actualLevelPayment ⟨1, D⟩ m (fun n => if (n : ZMod (2 ^ q)) = a then 1 else 0) : ℂ) := by
    simpa only [F, apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using
      complexPayment_ofReal ⟨1, D⟩ m
        (fun n : ℕ => if (n : ZMod (2 ^ q)) = a then (1 : ℝ) else 0)
  simp only [heq] at h
  have hF : (∑ b, F b) = 1 := by simp [F]
  rw [hF] at h
  have ht : (2 ^ q : ℂ) = (((2 : ℝ) ^ q : ℝ) : ℂ) := by norm_cast
  rw [ht] at h
  have hr := (Complex.continuous_re.tendsto _).comp h
  simpa only [Function.comp_def, Complex.div_ofReal_re, one_div,
    ← Complex.ofReal_inv, Complex.ofReal_re] using hr

def levelCell (q : ℕ) (a : ZMod (2 ^ q)) : Set RawState :=
  {z | dyadicResidue q z.1 = a}

theorem clopen_levelCell (q : ℕ) (a : ZMod (2 ^ q)) : IsClopen (levelCell q a) :=
  (show IsClopen ({a} : Set (ZMod (2 ^ q))) from
    ⟨isClosed_discrete _, isOpen_discrete _⟩).preimage
      ((continuous_toZModPow q).comp continuous_fst)

theorem measurableSet_levelCell (q : ℕ) (a : ZMod (2 ^ q)) : MeasurableSet (levelCell q a) :=
  (clopen_levelCell q a).isClosed.measurableSet

theorem continuous_levelCell_indicator (q : ℕ) (a : ZMod (2 ^ q)) :
    Continuous ((levelCell q a).indicator (fun _ : RawState => (1 : ℝ))) := by
  change Continuous (fun z => if z ∈ levelCell q a then (1 : ℝ) else 0)
  apply Continuous.if _ continuous_const continuous_const
  intro z hz
  change z ∈ frontier (levelCell q a) at hz
  rw [(clopen_levelCell q a).frontier_eq] at hz
  exact False.elim hz

theorem epochLaw_levelCell_real (p : State) (v q : ℕ) (a : ZMod (2 ^ q)) :
    (epochLaw p v).real (levelCell q a) =
      ∫ y, (if (epochIndex y : ZMod (2 ^ q)) = a then 1 else 0 : ℝ) ∂epochStateLaw p v := by
  have hA := measurableSet_levelCell q a
  have htest : (fun y => (levelCell q a).indicator (fun _ : RawState => (1 : ℝ))
      (epochCoordinate y)) = fun y => (if (epochIndex y : ZMod (2 ^ q)) = a then 1 else 0 : ℝ) := by
    funext y
    simp only [levelCell, Set.indicator, Set.mem_ofPred_eq, epochCoordinate,
      epochIndex, map_natCast]
    rfl
  calc
    _ = ∫ z, (levelCell q a).indicator (fun _ : RawState => (1 : ℝ)) z ∂epochLaw p v :=
      (integral_indicator_one hA).symm
    _ = ∫ y, (levelCell q a).indicator (fun _ : RawState => (1 : ℝ)) (epochCoordinate y)
        ∂epochStateLaw p v := by
      rw [← map_epochCoordinate_epochStateLaw]
      exact integral_map_of_stronglyMeasurable (measurable_from_top (f := epochCoordinate))
        (measurable_const.indicator hA).stronglyMeasurable
    _ = _ := by rw [htest]

theorem occupation_levelCell_real (p : State) (m q : ℕ) (a : ZMod (2 ^ q)) :
    (epochOccupation p m).real (levelCell q a) = actualLevelPayment p m
      (fun n => if (n : ZMod (2 ^ q)) = a then 1 else 0) := by
  rw [measureReal_def, epochOccupation, sum_apply,
    ENNReal.toReal_sum (fun v _ => measure_ne_top (epochLaw p v) _)]
  unfold actualLevelPayment
  apply Finset.sum_congr rfl
  intro v _
  exact epochLaw_levelCell_real p v q a

/-- Exact measure-facing normalizer adapter, including the harmless zero cap. -/
theorem normalized_levelCell_real (p : State) (m q : ℕ) (a : ZMod (2 ^ q)) :
    (normalizedEpochOccupation p m).real (levelCell q a) = actualLevelPayment p m
      (fun n => if (n : ZMod (2 ^ q)) = a then 1 else 0) / epochNormalizer p m := by
  rw [measureReal_def, normalizedEpochOccupation, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (epochNormalizer p m)⁻¹ * (epochOccupation p m).real (levelCell q a) = _
  rw [occupation_levelCell_real]
  ring

theorem actual_normalized_levelCell_limit (D : ℤ) (q : ℕ) (a : ZMod (2 ^ q)) :
    Tendsto (fun m => (normalizedEpochOccupation ⟨1, D⟩ m).real (levelCell q a))
      atTop (𝓝 ((2 : ℝ) ^ q)⁻¹) := by
  simpa only [normalized_levelCell_real] using actual_fixed_grid_cell_limit D q a

theorem normalizedOccupation_probability (D : ℤ) (m : ℕ) (hm : 0 < m) :
    IsProbabilityMeasure (normalizedEpochOccupation ⟨1, D⟩ m) := by
  have hfirst : epochLaw ⟨1, D⟩ 0 univ = 1 := by
    rw [epochLaw_mass, ← epochStateLaw_mass]
    exact first_epoch_mass_one ⟨1, D⟩ (by change (0 : ℕ) < 1; decide)
  have hle : (1 : ℝ≥0∞) ≤ epochOccupation ⟨1, D⟩ m univ := by
    rw [epochOccupation, sum_apply, ← hfirst]
    exact Finset.single_le_sum (fun v _ => (zero_le : (0 : ℝ≥0∞) ≤ epochLaw ⟨1, D⟩ v univ))
      (show 0 ∈ Finset.range m from Finset.mem_range.mpr hm)
  have hpos : epochOccupation ⟨1, D⟩ m univ ≠ 0 := by
    intro h
    rw [h] at hle
    norm_num at hle
  constructor
  rw [normalizedEpochOccupation, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos (measure_ne_top (epochOccupation ⟨1, D⟩ m) univ)

theorem normalizedOccupation_finite (D : ℤ) (m : ℕ) :
    IsFiniteMeasure (normalizedEpochOccupation ⟨1, D⟩ m) := by
  by_cases hm : m = 0
  · subst m
    have hz : normalizedEpochOccupation ⟨1, D⟩ 0 = 0 := by
      simp [normalizedEpochOccupation, epochOccupation]
    rw [hz]
    infer_instance
  · let := normalizedOccupation_probability D m (Nat.pos_of_ne_zero hm)
    infer_instance

end
end Collatz.N04LevelGridLimit
