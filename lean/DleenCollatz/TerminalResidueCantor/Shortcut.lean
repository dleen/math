import Mathlib

/-!
# Paper 19, Section 7: census-free shortcut consequences

The distributional derivative identity is an input here; the Jordan variation
calculation and the empty-clock limit are proved. The latter applies on the
period circle to any occupied-set formula bounded by shrinking neighborhoods
of the null closed support.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace Collatz.TerminalResidueCantor

/-- A mutually singular positive/negative decomposition computes genuine
signed-measure total variation. -/
theorem totalVariation_sub_of_mutuallySingular
    {X : Type*} [MeasurableSpace X] (positive negative : Measure X)
    [IsFiniteMeasure positive] [IsFiniteMeasure negative]
    (hs : positive ⟂ₘ negative) :
    (positive.toSignedMeasure - negative.toSignedMeasure).totalVariation =
      positive + negative := by
  let j : JordanDecomposition X := ⟨positive, negative, hs⟩
  change j.toSignedMeasure.totalVariation = _
  rw [SignedMeasure.totalVariation, JordanDecomposition.toJordanDecomposition_toSignedMeasure]

/-- The two variation masses of the shortcut derivative give `2 log 3`.
This theorem does not assume an orbit census or that the basin has mass one. -/
theorem shortcut_total_variation
    {X : Type*} [MeasurableSpace X] (positive negative : Measure X)
    [IsFiniteMeasure positive] [IsFiniteMeasure negative]
    (hs : positive ⟂ₘ negative)
    (hpos : positive.real univ = Real.log 3)
    (hneg : negative.real univ = Real.log 3) :
    (positive.toSignedMeasure - negative.toSignedMeasure).totalVariation.real univ =
      2 * Real.log 3 := by
  rw [totalVariation_sub_of_mutuallySingular positive negative hs,
    measureReal_add_apply, hpos, hneg]
  ring

/-- The normalization used by the two masses above. -/
theorem shortcut_period_mass :
    (Real.log 3 / Real.log 2) * Real.log 2 = Real.log 3 := by
  exact div_mul_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))

/-- Away from its seam the rotation kernel has the claimed exponential
derivative. Convolving across the seam requires the singular derivative input. -/
theorem kernel_derivative (c z : ℝ) :
    HasDerivAt (fun x => c * Real.exp (Real.log 2 * x))
      (Real.log 2 * (c * Real.exp (Real.log 2 * z))) z := by
  convert (((hasDerivAt_id z).const_mul (Real.log 2)).exp.const_mul c) using 1 <;> simp only [id_eq]; ring

/-- The kernel's exponential formula on gaps proves the a.e. ODE once its
seams are contained in a null closed support. The convolution-to-gap-formula
step is the explicit premise. -/
theorem modulation_ae_derivative_of_gap_formula (Ω : ℝ → ℝ) (seams : Set ℝ)
    (hnull : volume seams = 0)
    (hgap : ∀ x ∉ seams, ∃ c : ℝ,
      Ω =ᶠ[𝓝 x] (fun z => c * Real.exp (Real.log 2 * z))) :
    ∀ᵐ x, HasDerivAt Ω (Real.log 2 * Ω x) x := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
  obtain ⟨c, hc⟩ := hgap x hx
  have heq : Ω x = c * Real.exp (Real.log 2 * x) := hc.eq_of_nhds
  rw [heq]
  exact (kernel_derivative c x).congr_of_eventuallyEq hc

/-- Positivity and the a.e. ODE rule out constant shortcut modulation. -/
theorem modulation_nonconstant_of_ae_derivative (Ω : ℝ → ℝ)
    (hpos : ∀ x, 0 < Ω x)
    (hderiv : ∀ᵐ x, HasDerivAt Ω (Real.log 2 * Ω x) x) :
    ¬ ∃ c : ℝ, Ω = fun _ => c := by
  rintro ⟨c, heq⟩
  obtain ⟨x, hx⟩ := hderiv.exists
  have hz : Real.log 2 * Ω x = 0 := hx.unique (heq ▸ hasDerivAt_const x c)
  exact (ne_of_gt (mul_pos (Real.log_pos (by norm_num)) (hpos x))) hz

/-- The actual shortcut-window width shrinks to zero. -/
theorem shortcut_window_width_tendsto_zero :
    Tendsto (fun δ : ℝ => Real.log (1 + δ) / Real.log 2) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun δ : ℝ => Real.log (1 + δ) / Real.log 2) 0 := by
    have hbase : ContinuousAt (fun δ : ℝ => 1 + δ) 0 :=
      continuousAt_const.add continuousAt_id
    have hl : ContinuousAt (fun δ : ℝ => Real.log (1 + δ)) 0 :=
      hbase.log (by norm_num)
    exact hl.div_const _
  simpa using hc.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

/-- Closed null sets have neighborhoods whose measures tend to zero. -/
theorem null_closed_neighborhoods
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsFiniteMeasure m] {S : Set X}
    (hclosed : IsClosed S) (hnull : m S = 0) :
    Tendsto (fun r => m (cthickening r S)) (𝓝 0) (𝓝 0) := by
  simpa [hnull] using tendsto_measure_cthickening_of_isClosed
    (μ := m) ⟨1, by norm_num, measure_ne_top _ _⟩ hclosed

/-- Abstract form of `E(δ) → 1`. The P03 occupied-set identity only needs
to put occupied clocks inside a shrinking closed neighborhood of support. -/
theorem empty_clock_proportion_tendsto_one
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsFiniteMeasure m] {S : Set X}
    (hclosed : IsClosed S) (hnull : m S = 0)
    (occupied : ℝ → Set X) (width : ℝ → ℝ) (period : ℝ)
    (hwidth : Tendsto width (𝓝[>] 0) (𝓝 0))
    (hsub : ∀ᶠ δ in 𝓝[>] 0, occupied δ ⊆ cthickening (width δ) S) :
    Tendsto (fun δ => 1 - (m (occupied δ)).toReal / period)
      (𝓝[>] 0) (𝓝 1) := by
  have hupper := (null_closed_neighborhoods m hclosed hnull).comp hwidth
  have hoc : Tendsto (fun δ => m (occupied δ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => zero_le) (hsub.mono fun _ h => measure_mono h)
  have hreal := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hoc
  simpa using tendsto_const_nhds.sub (hreal.div_const period)

end Collatz.TerminalResidueCantor
