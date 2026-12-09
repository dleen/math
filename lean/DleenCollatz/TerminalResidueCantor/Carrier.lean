import DleenCollatz.TerminalResidueCantor.Gauge

/-!
# Constructing a sigma-finite critical carrier

Besicovitch selection turns arbitrarily small balls with a mass charge
into sets of finite genuine generalized Hausdorff measure. Measurable
envelopes then produce a Borel carrier. The arithmetic all-scale census
which gives positive upper density is still a separate obligation.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace Collatz.TerminalResidueCantor

/-- A local lower mass charge yields a finite generalized Hausdorff bound.
The charge uses the actual ball diameter, with no unproved doubling rule. -/
theorem finite_gauge_of_arbitrarily_small_ball_charge
    (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ≥0∞ → ℝ≥0∞)
    (E : Set ℝ) (C : ℝ≥0∞)
    (hball : ∀ x ∈ E, ∀ δ > 0, ∃ r ∈ Ioo 0 δ,
      g (ediam (closedBall x r)) ≤ C * μ (closedBall x r)) :
    Measure.mkMetric g E ≤ C * (μ E + 1) := by
  classical
  let f (n : ℕ) (x : ℝ) : Set ℝ :=
    {r | r ∈ Ioo 0 ((n + 1 : ℝ)⁻¹) ∧
      g (ediam (closedBall x r)) ≤ C * μ (closedBall x r)}
  have hf (n : ℕ) (x : ℝ) (hx : x ∈ E) (δ : ℝ) (hδ : 0 < δ) :
      (f n x ∩ Ioo 0 δ).Nonempty := by
    obtain ⟨r, hr, hc⟩ := hball x hx (min δ ((n + 1 : ℝ)⁻¹))
      (lt_min hδ (by positivity))
    exact ⟨r, ⟨⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩, hc⟩,
      hr.1, hr.2.trans_le (min_le_left _ _)⟩
  choose t r ht hsub hmem hcover hcost using
    fun n => Besicovitch.exists_closedBall_covering_tsum_measure_le μ
      (ε := 1) one_ne_zero (f n) E (hf n)
  let (n : ℕ) : Countable (t n) := (ht n).to_subtype
  let cover (n : ℕ) (x : t n) : Set ℝ := closedBall x.val (r n x.val)
  have hr (n : ℕ) (x : t n) : ediam (cover n x) ≤
      ENNReal.ofReal (2 * (n + 1 : ℝ)⁻¹) := by
    apply ediam_le_of_forall_dist_le
    intro y hy z hz
    have hyr := (mem_closedBall.mp hy)
    have hzr := (mem_closedBall.mp hz)
    have hrad := (hmem n x.val x.property).1.2
    calc
      dist y z ≤ dist y x.val + dist z x.val := dist_triangle_right _ _ _
      _ ≤ 2 * (n + 1 : ℝ)⁻¹ := by linarith
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (n + 1 : ℝ)⁻¹))
      atTop (𝓝 0) := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    have h := (tendsto_inv_atTop_zero.comp hcast).const_mul 2
    simp only [mul_zero, Function.comp_def] at h
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  refine (Measure.mkMetric_le_liminf_tsum E _ hlim cover
    (Eventually.of_forall hr) (Eventually.of_forall fun n => ?_) g).trans ?_
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover n hx)
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩
  · apply liminf_le_of_frequently_le
      (hu_le := ⟨0, Eventually.of_forall fun _ => zero_le⟩)
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    calc
      (∑' x : t n, g (ediam (cover n x))) ≤
          ∑' x : t n, C * μ (cover n x) :=
        tsum_le_tsum fun x => (hmem n x.val x.property).2
      _ = C * ∑' x : t n, μ (cover n x) := ENNReal.tsum_mul_left
      _ ≤ C * (μ E + 1) := mul_le_mul' le_rfl (hcost n)

/-- The countable positive-upper-density decomposition gives a Borel
sigma-finite carrier. The ball-charge coefficient may depend on the point. -/
theorem gauge_carrier_of_ae_ball_charges
    (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ≥0∞ → ℝ≥0∞)
    (hpositive : ∀ᵐ x ∂μ, ∃ n : ℕ, ∀ δ > 0, ∃ r ∈ Ioo 0 δ,
      g (ediam (closedBall x r)) ≤ (n + 1 : ℝ≥0∞) * μ (closedBall x r)) :
    ∃ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) ∧
      (∀ n, Measure.mkMetric g (E n) ≠ ∞) ∧ μ (⋃ n, E n)ᶜ = 0 := by
  classical
  let S (n : ℕ) : Set ℝ := {x | ∀ δ > 0, ∃ r ∈ Ioo 0 δ,
    g (ediam (closedBall x r)) ≤ (n + 1 : ℝ≥0∞) * μ (closedBall x r)}
  choose E hsub hmeas heq using fun n => exists_measurable_superset (Measure.mkMetric g) (S n)
  refine ⟨E, hmeas, fun n => ?_, ?_⟩
  · rw [heq n]
    apply ne_top_of_le_ne_top _
      (finite_gauge_of_arbitrarily_small_ball_charge μ g (S n) (n + 1)
        (fun x hx => hx))
    exact ENNReal.mul_ne_top (by finiteness) (by finiteness)
  · change ∀ᵐ x ∂μ, x ∈ ⋃ n, E n
    filter_upwards [hpositive] with x hx
    obtain ⟨n, hn⟩ := hx
    exact mem_iUnion.mpr ⟨n, hsub n hn⟩

/-- The critical-gauge carrier is constructed from local ball charges;
its measurability and finite-gauge decomposition are conclusions. -/
theorem critical_carrier_of_ae_ball_charges
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpositive : ∀ᵐ x ∂μ, ∃ n : ℕ, ∀ δ > 0, ∃ r ∈ Ioo 0 δ,
      ENNReal.ofReal (criticalGauge (2 * r)) ≤
        (n + 1 : ℝ≥0∞) * μ (closedBall x r)) :
    ∃ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) ∧
      (∀ n, criticalHausdorff (E n) ≠ ∞) ∧ μ (⋃ n, E n)ᶜ = 0 := by
  apply gauge_carrier_of_ae_ball_charges
  filter_upwards [hpositive] with x hx
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, fun δ hδ => ?_⟩
  obtain ⟨r, hr, hc⟩ := hn δ hδ
  refine ⟨r, hr, ?_⟩
  change ENNReal.ofReal (criticalGauge (diam (closedBall x r))) ≤ _
  simpa only [diam_closedBall_eq x hr.1.le] using hc

/-- In particular the constructed critical carrier proves singularity. -/
theorem singular_of_ae_critical_ball_charges
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpositive : ∀ᵐ x ∂μ, ∃ n : ℕ, ∀ δ > 0, ∃ r ∈ Ioo 0 δ,
      ENNReal.ofReal (criticalGauge (2 * r)) ≤
        (n + 1 : ℝ≥0∞) * μ (closedBall x r)) : μ ⟂ₘ volume := by
  obtain ⟨E, hE, hfinite, hcarrier⟩ := critical_carrier_of_ae_ball_charges μ hpositive
  exact singular_of_critical_carrier μ E hE hfinite hcarrier

end Collatz.TerminalResidueCantor
