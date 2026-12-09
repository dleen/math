import Collatz.N04ActualEpochNormalizer
import Collatz.N04ConsecutiveEpochLaw

/-!
# Vanishing transition defect of actual expected epoch occupation

The complete observed integer state and its literal next-epoch law remain
inside the integrals. Exact successor transport telescopes across the epoch
cap. Its normalized defect tends to zero using the actual diverging expected
count. Transfer to the compact literal return kernel is a separate boundary
comparison, rather than a stationarity premise hidden in this statement.
-/

namespace Collatz.N04ActualEpochDefect

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04ExcursionProcess Collatz.N04EpochRestartLaw
open Collatz.N04ClockMartingale
open Collatz.N04ConsecutiveEpochLaw Collatz.N04ActualEpochNormalizer
open scoped ENNReal BigOperators Topology

local instance defectMeasurableState : MeasurableSpace State := ⊤
local instance finite_epochStateLaw (p : State) (v : ℕ) : IsFiniteMeasure (epochStateLaw p v) :=
  ⟨by rw [epochStateLaw_mass]; exact measure_lt_top clockTapeLaw _⟩

def epochIntegral (p : State) (v : ℕ) (f : State → ℝ) : ℝ :=
  ∫ y, f y ∂epochStateLaw p v

def restartIntegral (f : State → ℝ) (q : State) : ℝ := epochIntegral q 1 f

theorem integrable_epoch_test (p : State) (v : ℕ) (f : State → ℝ) (B : ℝ)
    (hf : ∀ q, |f q| ≤ B) : Integrable f (epochStateLaw p v) := by
  apply Integrable.of_bound (measurable_from_top (f := f)).aestronglyMeasurable B
  exact Eventually.of_forall (fun q => by simpa only [Real.norm_eq_abs] using hf q)

theorem epochStateLaw_real_mass_le_one (p : State) (v : ℕ) :
    (epochStateLaw p v).real univ ≤ 1 := by
  change (epochStateLaw p v univ).toReal ≤ 1
  rw [epochStateLaw_mass]
  simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_mono (by finiteness) (prob_le_one :
      clockTapeLaw (⋃ n, epochCut p v n) ≤ 1))

theorem epochIntegral_abs_le (p : State) (v : ℕ) (f : State → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B) : |epochIntegral p v f| ≤ B := by
  have hi := integrable_epoch_test p v f B hf
  calc
    _ ≤ ∫ y, |f y| ∂epochStateLaw p v := by
      simpa only [epochIntegral, Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ ∫ _ : State, B ∂epochStateLaw p v :=
      integral_mono (by simpa only [Real.norm_eq_abs] using hi.norm) (integrable_const B) hf
    _ = (epochStateLaw p v).real univ * B := by simp only [integral_const, smul_eq_mul]
    _ ≤ B := by nlinarith [epochStateLaw_real_mass_le_one p v]

theorem actual_successor_integral_nonneg (p : State) (v : ℕ) (f : State → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B) (hf0 : ∀ q, 0 ≤ f q) :
    epochIntegral p (v + 1) f = ∫ q, restartIntegral f q ∂epochStateLaw p v := by
  have hb (q : State) : |restartIntegral f q| ≤ B := epochIntegral_abs_le q 1 f B hB hf
  have hnonneg (q : State) : 0 ≤ restartIntegral f q := integral_nonneg hf0
  have hs := actual_epoch_successor_lintegral p v (fun y => ENNReal.ofReal (f y))
  have hp (q : State) : ENNReal.ofReal (restartIntegral f q) =
      ∫⁻ y, ENNReal.ofReal (f y) ∂epochStateLaw q 1 :=
    ofReal_integral_eq_lintegral_ofReal (integrable_epoch_test q 1 f B hf)
      (Eventually.of_forall hf0)
  simp_rw [← hp] at hs
  have hl := ofReal_integral_eq_lintegral_ofReal (integrable_epoch_test p (v + 1) f B hf)
    (Eventually.of_forall hf0)
  have hr := ofReal_integral_eq_lintegral_ofReal
    (integrable_epoch_test p v (restartIntegral f) B hb) (Eventually.of_forall hnonneg)
  have heq := congrArg ENNReal.toReal (hl.trans (hs.trans hr.symm))
  rw [ENNReal.toReal_ofReal (integral_nonneg hf0),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)] at heq
  exact heq

/-- Real successor transport for all bounded signed full-state tests. -/
theorem actual_successor_integral (p : State) (v : ℕ) (f : State → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B) :
    epochIntegral p (v + 1) f = ∫ q, restartIntegral f q ∂epochStateLaw p v := by
  have hg (q : State) : |f q + B| ≤ 2 * B := by
    have h := abs_add_le (f q) B
    rw [abs_of_nonneg hB] at h
    linarith [hf q]
  have hg0 (q : State) : 0 ≤ f q + B := by linarith [(abs_le.mp (hf q)).1]
  have hc (q : State) : |B| ≤ B := by rw [abs_of_nonneg hB]
  have hs := actual_successor_integral_nonneg p v (fun q => f q + B)
    (2 * B) (by positivity) hg hg0
  have ht := actual_successor_integral_nonneg p v (fun _ => B) B hB hc (fun _ => hB)
  have hfun : restartIntegral (fun q => f q + B) =
      (fun q => restartIntegral f q + restartIntegral (fun _ => B) q) := by
    funext q
    exact integral_add (integrable_epoch_test q 1 f B hf) (integrable_const B)
  rw [hfun] at hs
  unfold epochIntegral at hs ht
  rw [integral_add (integrable_epoch_test p (v + 1) f B hf) (integrable_const B),
    integral_add
      (integrable_epoch_test p v (restartIntegral f) B
        (fun q => epochIntegral_abs_le q 1 f B hB hf))
      (integrable_epoch_test p v (restartIntegral (fun _ => B)) B
        (fun q => epochIntegral_abs_le q 1 _ B hB hc))] at hs
  unfold epochIntegral
  linarith

def occupationDefect (p : State) (m : ℕ) (f : State → ℝ) : ℝ :=
  ∑ v ∈ Finset.range m,
    ((∫ q, restartIntegral f q ∂epochStateLaw p v) - epochIntegral p v f)

theorem occupationDefect_telescope (p : State) (m : ℕ) (f : State → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B) :
    occupationDefect p m f = epochIntegral p m f - epochIntegral p 0 f := by
  induction m with
  | zero => simp [occupationDefect]
  | succ m ih =>
      rw [occupationDefect, Finset.sum_range_succ]
      change occupationDefect p m f + _ = _
      rw [ih, ← actual_successor_integral p m f B hB hf]
      ring

theorem occupationDefect_abs_le (p : State) (m : ℕ) (f : State → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B) : |occupationDefect p m f| ≤ 2 * B := by
  rw [occupationDefect_telescope p m f B hB hf]
  have h := abs_add_le (epochIntegral p m f) (-epochIntegral p 0 f)
  rw [abs_neg] at h
  have hm := epochIntegral_abs_le p m f B hB hf
  have h0 := epochIntegral_abs_le p 0 f B hB hf
  rw [sub_eq_add_neg]
  linarith

theorem actual_normalized_occupationDefect_limit (D : ℤ) (hD : D % 2 ≠ 0)
    (f : State → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B) :
    Tendsto (fun m => occupationDefect ⟨1, D⟩ m f / epochNormalizer ⟨1, D⟩ m)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hnorm := actual_epochNormalizer_tendsto_atTop D hD
  have hlimit : Tendsto (fun m => (2 * B) / epochNormalizer ⟨1, D⟩ m)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnorm
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ hlimit
  filter_upwards [hnorm.eventually_gt_atTop 0] with m hm
  rw [abs_div, abs_of_pos hm]
  exact div_le_div_of_nonneg_right (occupationDefect_abs_le _ m f B hB hf) hm.le

end
end Collatz.N04ActualEpochDefect
