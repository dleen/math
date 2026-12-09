import Mathlib

/-!
# Paper 19: critical logarithmic scale and Hausdorff null transfer

The gauge formulas are used only near zero. The logarithmic coordinate
`t = exp (-L)` makes the critical exponent exactly `1/2`. The measure
comparison below uses Mathlib's genuine generalized Hausdorff construction,
not an interval-mass estimate (which would be stronger and unjustified).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Collatz.TerminalResidueCantor

def logarithmicGauge (s t : ℝ) : ℝ := t * (Real.log (1 / t)) ^ s

def criticalGauge (t : ℝ) : ℝ := t * Real.sqrt (Real.log (1 / t))

def upperGauge (t : ℝ) : ℝ :=
  t * Real.sqrt (Real.log (1 / t) * Real.log (2 + Real.log (Real.log (1 / t))))

theorem criticalGauge_eq_half (t : ℝ) :
    criticalGauge t = logarithmicGauge (1 / 2) t := by
  simp [criticalGauge, logarithmicGauge, Real.sqrt_eq_rpow]

@[simp] theorem criticalGauge_zero : criticalGauge 0 = 0 := by simp [criticalGauge]

@[simp] theorem logarithmicGauge_zero (s : ℝ) : logarithmicGauge s 0 = 0 := by
  simp [logarithmicGauge]

@[simp] theorem logarithmicGauge_exp (s L : ℝ) :
    logarithmicGauge s (Real.exp (-L)) = Real.exp (-L) * L ^ s := by
  simp [logarithmicGauge, one_div, ← Real.exp_neg]

@[simp] theorem criticalGauge_exp (L : ℝ) :
    criticalGauge (Real.exp (-L)) = Real.exp (-L) * Real.sqrt L := by
  simp [criticalGauge, one_div, ← Real.exp_neg]

/-- The exact ratio identifies the logarithmic threshold, without a CLT input. -/
theorem logarithmicGauge_div_critical {L : ℝ} (hL : 0 < L) (s : ℝ) :
    logarithmicGauge s (Real.exp (-L)) / criticalGauge (Real.exp (-L)) =
      L ^ (s - 1 / 2) := by
  rw [logarithmicGauge_exp, criticalGauge_exp,
    mul_div_mul_left _ _ (Real.exp_ne_zero _), Real.sqrt_eq_rpow,
    Real.rpow_sub hL]

theorem subcritical_gauge_ratio_zero {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun L => logarithmicGauge s (Real.exp (-L)) /
      criticalGauge (Real.exp (-L))) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (show 0 < 1 / 2 - s by linarith)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [logarithmicGauge_div_critical hL]
  congr 1
  ring

theorem supercritical_gauge_ratio_infinite {s : ℝ} (hs : 1 / 2 < s) :
    Tendsto (fun L => logarithmicGauge s (Real.exp (-L)) /
      criticalGauge (Real.exp (-L))) atTop atTop := by
  apply (tendsto_rpow_atTop (show 0 < s - 1 / 2 by linarith)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (logarithmicGauge_div_critical hL s).symm

theorem criticalGauge_exp_tendsto_zero :
    Tendsto (fun L => criticalGauge (Real.exp (-L))) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) 1 (by norm_num)
  simpa [criticalGauge_exp, Real.sqrt_eq_rpow, mul_comm] using h

/-- The elementary optimization needed in the first-failed-descent proof:
both errors still beat `a^γ` after choosing a strictly smaller `χ` and a
positive source-scale loss `η`. -/
theorem power_modulus_exponent_room {σ γ : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hbound : γ < σ / (1 + σ)) :
    ∃ χ η : ℝ, 0 < χ ∧ χ < σ ∧ 0 < η ∧
      γ < χ / (1 + σ) - 2 * η ∧ γ < σ / (1 + σ) - η := by
  have hden : 0 < 1 + σ := by linarith
  have hmargin : 0 < σ - γ * (1 + σ) := by
    have := (lt_div_iff₀ hden).mp hbound
    linarith
  refine ⟨(σ + γ * (1 + σ)) / 2,
    (σ - γ * (1 + σ)) / (16 * (1 + σ)), ?_, ?_, by positivity, ?_, ?_⟩
  · positivity
  · linarith
  · apply (lt_sub_iff_add_lt).mpr
    apply (lt_div_iff₀ hden).mpr
    field_simp
    nlinarith
  · apply (lt_sub_iff_add_lt).mpr
    apply (lt_div_iff₀ hden).mpr
    field_simp
    nlinarith

/-- Small-scale gauge comparison in the extended nonnegative reals. -/
def GaugeSmaller (small large : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ c : ℝ≥0∞, c ≠ 0 → c ≠ ∞ → small ≤ᶠ[𝓝[≥] 0] c • large

/-- Lift a real little-o comparison at positive diameters to the gauges
used by Mathlib's metric Hausdorff construction. -/
theorem gaugeSmaller_of_real_littleO {f g : ℝ → ℝ} (hf : f 0 = 0)
    (hg : ∀ᶠ t in 𝓝[>] 0, 0 ≤ g t)
    (hsmall : f =o[𝓝[>] 0] g) :
    GaugeSmaller (fun r => ENNReal.ofReal (f r.toReal))
      (fun r => ENNReal.ofReal (g r.toReal)) := by
  intro c hc hct
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc hct
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → f t ≤ c.toReal * g t := by
    have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ c.toReal * g t := by
      filter_upwards [hsmall.bound hcpos, hg] with t ht hgt
      exact (le_abs_self (f t)).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg hgt] using ht)
    exact eventually_nhdsWithin_iff.mp hb
  have ht : Tendsto (fun r : ℝ≥0∞ => r.toReal) (𝓝[≥] 0) (𝓝 (0 : ℝ)) := by
    have htfull : Tendsto ENNReal.toReal (𝓝 0) (𝓝 (0 : ℝ)) := by
      simpa only [ENNReal.toReal_zero] using ENNReal.tendsto_toReal ENNReal.zero_ne_top
    exact htfull.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually he] with r hr
  change ENNReal.ofReal (f r.toReal) ≤ c * ENNReal.ofReal (g r.toReal)
  by_cases hz : r.toReal = 0
  · simp [hz, hf]
  · calc
      _ ≤ ENNReal.ofReal (c.toReal * g r.toReal) :=
        ENNReal.ofReal_le_ofReal (hr (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)))
      _ = _ := by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hct]

/-- The iterated logarithm is eventually dominated by the ordinary logarithm. -/
theorem upperGauge_le_t_log {t : ℝ} (ht : 0 < t)
    (hL : 1 ≤ Real.log (1 / t)) :
    upperGauge t ≤ t * Real.log (1 / t) := by
  let L := Real.log (1 / t)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlog : Real.log (2 + Real.log L) ≤ L := by
    have h₁ := Real.log_le_sub_one_of_pos (show 0 < 2 + Real.log L by
      have := Real.log_nonneg hL
      positivity)
    have h₂ := Real.log_le_sub_one_of_pos hLpos
    linarith
  apply mul_le_mul_of_nonneg_left _ ht.le
  apply Real.sqrt_le_iff.mpr
  exact ⟨hLpos.le, by nlinarith⟩

theorem log_inverse_tendsto_atTop :
    Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
  simpa only [one_div, Real.log_inv, Function.comp_def] using
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- The actual `g_+` formula is smaller than every subcritical power. -/
theorem upperGauge_div_power_zero {s : ℝ} (hs : s < 1) :
    Tendsto (fun t => upperGauge t / t ^ s) (𝓝[>] 0) (𝓝 0) := by
  have hlim := (tendsto_log_mul_rpow_nhdsGT_zero (show 0 < 1 - s by linarith)).neg
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (mul_nonneg (le_of_lt ht) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (le_of_lt ht) _)
  · filter_upwards [self_mem_nhdsWithin, log_inverse_tendsto_atTop.eventually_ge_atTop 1] with t ht htL
    have heq : t * Real.log (1 / t) / t ^ s = -(Real.log t * t ^ (1 - s)) := by
      rw [Real.rpow_sub ht, Real.rpow_one, one_div, Real.log_inv]
      ring
    rw [← heq]
    exact div_le_div_of_nonneg_right (upperGauge_le_t_log ht htL)
      (Real.rpow_nonneg ht.le _)

/-- The genuine generalized Hausdorff measure of the paper's `g_+`. -/
def upperGaugeHausdorff : Measure ℝ :=
  Measure.mkMetric (fun r => ENNReal.ofReal (upperGauge r.toReal))

/-- Gauge domination implies absolute continuity with respect to *every*
subcritical power Hausdorff measure. -/
theorem upperGaugeHausdorff_ac_power {s : ℝ} (hspos : 0 < s) (hs : s < 1) :
    upperGaugeHausdorff ≪ (Measure.hausdorffMeasure s : Measure ℝ) := by
  have hlo : upperGauge =o[𝓝[>] 0] (fun t : ℝ => t ^ s) := by
    apply Asymptotics.isLittleO_of_tendsto' _ (upperGauge_div_power_zero hs)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun hz => (Real.rpow_pos_of_pos ht s).ne' hz |>.elim
  have hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t ^ s := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.rpow_nonneg (le_of_lt ht) s
  have hsmall := gaugeSmaller_of_real_littleO (f := upperGauge)
    (by simp [upperGauge]) hg hlo
  have hle : upperGaugeHausdorff ≤ (1 : ℝ≥0∞) • Measure.hausdorffMeasure s := by
    apply Measure.mkMetric_mono_smul ENNReal.one_ne_top one_ne_zero
    filter_upwards [hsmall 1 one_ne_zero ENNReal.one_ne_top,
      nhdsWithin_le_nhds (Iio_mem_nhds ENNReal.zero_lt_top)] with r hr hrtop
    simpa only [Pi.smul_apply, smul_eq_mul, one_mul,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hspos.le,
      ENNReal.ofReal_toReal (ne_of_lt hrtop)] using hr
  exact (by simpa using hle : upperGaugeHausdorff ≤ Measure.hausdorffMeasure s).absolutelyContinuous

/-- `h=o(g)` makes every set of finite `H^g` measure `H^h`-null. -/
theorem gauge_measure_zero_of_finite {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {small large : ℝ≥0∞ → ℝ≥0∞} (hsmall : GaugeSmaller small large)
    {E : Set X} (hfinite : Measure.mkMetric large E ≠ ∞) :
    Measure.mkMetric small E = 0 := by
  have hb (c : ℝ≥0∞) (hc : c ≠ 0) (hct : c ≠ ∞) :
      Measure.mkMetric small E ≤ c * Measure.mkMetric large E :=
    Measure.mkMetric_mono_smul hct hc (hsmall c hc hct) E
  apply bot_unique
  have ht : Tendsto (fun c : ℝ≥0∞ => c * Measure.mkMetric large E)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.continuous_mul_const hfinite).continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ≥0∞) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ≥0∞) < ∞ from ENNReal.zero_lt_top))] with c hc hct
  exact hb c (ne_of_gt hc) (ne_of_lt hct)

/-- A sigma-finite critical-gauge carrier is null at every smaller gauge. -/
theorem gauge_null_countable_carrier {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {small large : ℝ≥0∞ → ℝ≥0∞} (hsmall : GaugeSmaller small large)
    (E : ℕ → Set X) (hfinite : ∀ n, Measure.mkMetric large (E n) ≠ ∞) :
    Measure.mkMetric small (⋃ n, E n) = 0 :=
  measure_iUnion_null fun n => gauge_measure_zero_of_finite hsmall (hfinite n)

/-- Domination by a smaller gauge excludes any countable finite-large-gauge
carrier of a nonzero measure. This is the non-sigma-finiteness deduction in
Theorem `thm:gauge`. -/
theorem no_large_gauge_carrier {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {small large : ℝ≥0∞ → ℝ≥0∞} (hac : μ ≪ Measure.mkMetric small)
    (hsmall : GaugeSmaller small large) (hμ : μ ≠ 0)
    (E : ℕ → Set X) (hfinite : ∀ n, Measure.mkMetric large (E n) ≠ ∞) :
    μ (⋃ n, E n)ᶜ ≠ 0 := by
  intro hcarrier
  have hnull := hac (gauge_null_countable_carrier hsmall E hfinite)
  have hwhole : μ univ = 0 := by
    rw [← union_compl_self (⋃ n, E n)]
    exact measure_union_null hnull hcarrier
  exact hμ (Measure.measure_univ_eq_zero.mp hwhole)

/-- Genericity transfers through null absolute continuity, simultaneously
for any fixed countable family of exceptional sets. -/
theorem countable_exceptional_transfer {X : Type*} [MeasurableSpace X]
    {μ κ : Measure X} (hac : μ ≪ κ) (E : ℕ → Set X)
    (hE : ∀ n, κ (E n) = 0) : μ (⋃ n, E n) = 0 :=
  hac (measure_iUnion_null hE)

/-- In particular, countable algebraic (or rational) exceptional sets are null. -/
theorem countable_null_of_atomless {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NullSingletonClass μ] {E : Set X} (hE : E.Countable) : μ E = 0 :=
  hE.measure_zero μ

def logarithmicHausdorff (s : ℝ) : Measure ℝ :=
  Measure.mkMetric (fun r => ENNReal.ofReal (logarithmicGauge s r.toReal))

def criticalHausdorff : Measure ℝ :=
  Measure.mkMetric (fun r => ENNReal.ofReal (criticalGauge r.toReal))

/-- The upper gauge's extra iterated logarithm loses to every positive
power of the logarithmic coordinate. -/
theorem upperGauge_div_supercritical_log_zero {s : ℝ} (hs : 1 / 2 < s) :
    Tendsto (fun L => upperGauge (Real.exp (-L)) /
      logarithmicGauge s (Real.exp (-L))) atTop (𝓝 0) := by
  have hp : 0 < s - 1 / 2 := by linarith
  have hlog := (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
  have hone : Tendsto (fun L : ℝ => 1 / L ^ (s - 1 / 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hp)
  have hlim : Tendsto (fun L : ℝ => (1 + Real.log L) / L ^ (s - 1 / 2))
      atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using hone.add hlog
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    exact div_nonneg (by dsimp [upperGauge]; positivity)
      (by rw [logarithmicGauge_exp]; positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have hlogpos : 0 ≤ Real.log L := Real.log_nonneg hL
    have hψ := Real.log_le_sub_one_of_pos (show 0 < 2 + Real.log L by positivity)
    have hsqrt : Real.sqrt (Real.log (2 + Real.log L)) ≤ 1 + Real.log L := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · linarith
      · nlinarith
    have hexp : upperGauge (Real.exp (-L)) =
        Real.exp (-L) * (Real.sqrt L * Real.sqrt (Real.log (2 + Real.log L))) := by
      simp only [upperGauge, one_div, ← Real.exp_neg, neg_neg, Real.log_exp,
        Real.sqrt_mul hLpos.le]
    rw [hexp, logarithmicGauge_exp, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
    calc
      _ ≤ Real.sqrt L * (1 + Real.log L) / L ^ s :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)) (by positivity)
      _ = (1 + Real.log L) / L ^ (s - 1 / 2) := by
        rw [Real.rpow_sub hLpos, Real.sqrt_eq_rpow]
        field_simp

theorem upperGauge_div_supercritical_log_at_zero {s : ℝ} (hs : 1 / 2 < s) :
    Tendsto (fun t => upperGauge t / logarithmicGauge s t) (𝓝[>] 0) (𝓝 0) := by
  have h := (upperGauge_div_supercritical_log_zero hs).comp log_inverse_tendsto_atTop
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have heq : Real.exp (-Real.log (1 / t)) = t := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log ht]
  exact congrArg (fun x => upperGauge x / logarithmicGauge s x) heq

theorem upper_gauge_smaller_than_supercritical {s : ℝ} (hs : 1 / 2 < s) :
    GaugeSmaller (fun r => ENNReal.ofReal (upperGauge r.toReal))
      (fun r => ENNReal.ofReal (logarithmicGauge s r.toReal)) := by
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < logarithmicGauge s t := by
    filter_upwards [self_mem_nhdsWithin,
      log_inverse_tendsto_atTop.eventually_ge_atTop 1] with t ht hL
    exact mul_pos ht (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL) s)
  apply gaugeSmaller_of_real_littleO (by simp [upperGauge])
    (hpositive.mono fun _ h => h.le)
  exact Asymptotics.isLittleO_of_tendsto' (hpositive.mono fun _ h hz => (h.ne' hz).elim)
    (upperGauge_div_supercritical_log_at_zero hs)

/-- No positive law dominated by `H^{g_+}` can have a sigma-finite carrier
for a logarithmic gauge above the critical exponent. -/
theorem supercritical_no_sigmafinite_carrier {μ : Measure ℝ}
    (hac : μ ≪ upperGaugeHausdorff) (hμ : μ ≠ 0)
    {s : ℝ} (hs : 1 / 2 < s) (E : ℕ → Set ℝ)
    (hfinite : ∀ n, logarithmicHausdorff s (E n) ≠ ∞) : μ (⋃ n, E n)ᶜ ≠ 0 :=
  no_large_gauge_carrier hac (upper_gauge_smaller_than_supercritical hs) hμ E hfinite

/-- The subcritical logarithmic ratio in the original diameter variable. -/
theorem subcritical_gauge_ratio_at_zero {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun t => logarithmicGauge s t / criticalGauge t) (𝓝[>] 0) (𝓝 0) := by
  have h := (subcritical_gauge_ratio_zero hs).comp log_inverse_tendsto_atTop
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have heq : Real.exp (-Real.log (1 / t)) = t := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log ht]
  exact congrArg (fun x => logarithmicGauge s x / criticalGauge x) heq

theorem subcritical_logarithmic_gauge_smaller {s : ℝ} (hs : s < 1 / 2) :
    GaugeSmaller (fun r => ENNReal.ofReal (logarithmicGauge s r.toReal))
      (fun r => ENNReal.ofReal (criticalGauge r.toReal)) := by
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < criticalGauge t := by
    filter_upwards [self_mem_nhdsWithin,
      log_inverse_tendsto_atTop.eventually_ge_atTop 1] with t ht hL
    exact mul_pos ht (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hL))
  apply gaugeSmaller_of_real_littleO (logarithmicGauge_zero s)
    (hpositive.mono fun _ h => h.le)
  exact Asymptotics.isLittleO_of_tendsto' (hpositive.mono fun _ h hz => (h.ne' hz).elim)
    (subcritical_gauge_ratio_at_zero hs)

theorem subcritical_logarithmic_carrier_null {s : ℝ} (hs : s < 1 / 2)
    (E : ℕ → Set ℝ) (hfinite : ∀ n, criticalHausdorff (E n) ≠ ∞) :
    logarithmicHausdorff s (⋃ n, E n) = 0 :=
  gauge_null_countable_carrier (subcritical_logarithmic_gauge_smaller hs) E hfinite

theorem logarithmicHausdorff_zero_eq_volume : logarithmicHausdorff 0 = volume := by
  rw [← hausdorffMeasure_real]
  apply le_antisymm <;> apply Measure.mkMetric_mono
  · filter_upwards [Iio_mem_nhds ENNReal.zero_lt_top] with r hr
    simp [logarithmicGauge, ENNReal.ofReal_toReal (ne_of_lt hr)]
  · filter_upwards [Iio_mem_nhds ENNReal.zero_lt_top] with r hr
    simp [logarithmicGauge, ENNReal.ofReal_toReal (ne_of_lt hr)]

/-- The sigma-finite critical carrier gives singularity of each actual cell;
constructing that carrier is the remaining marked-source analytic input. -/
theorem singular_of_critical_carrier (μ : Measure ℝ) (E : ℕ → Set ℝ)
    (hE : ∀ n, MeasurableSet (E n)) (hfinite : ∀ n, criticalHausdorff (E n) ≠ ∞)
    (hcarrier : μ (⋃ n, E n)ᶜ = 0) : μ ⟂ₘ volume := by
  have hz := subcritical_logarithmic_carrier_null (s := 0) (by norm_num) E hfinite
  rw [logarithmicHausdorff_zero_eq_volume] at hz
  exact ⟨(⋃ n, E n)ᶜ, (MeasurableSet.iUnion hE).compl, hcarrier, by simpa using hz⟩

end Collatz.TerminalResidueCantor
