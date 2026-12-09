import DleenCollatz.TiltedSyracuseLaws.LogScale
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# P12: ScaleDecay

Adapted from the author's `N03ScaleDecay` as an independent analytic component.
The finite entropy-row hypothesis is explicit. This module proves no
stationary-law entropy row, and assumes no density or decay theorem.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Collatz.TiltedSyracuseLaws.ScaleDecay

/-- Continuous extension of an envelope given only on nonnegative inputs. -/
def extendedEnvelope (g : ℝ → ℝ) (x : ℝ) : ℝ := g (max 0 x)

theorem continuous_extendedEnvelope {g : ℝ → ℝ}
    (hgc : ContinuousOn g (Ici 0)) : Continuous (extendedEnvelope g) :=
  hgc.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)

/-- The cutoff incorporates the discarded interval next to the singular
endpoint. Values off the support play no role in the scale argument. -/
def cutoffScaleEnvelope (g : ℝ → ℝ) (ε η K t : ℝ) : ℝ :=
  if 1 + ε < t then
    extendedEnvelope g (K * Real.log ((t + η) / (t - 1 - η))) else 0

/-- The scalar comparison before the rounding and cutoff parameters vanish. -/
def cutoffScaleIntegral (g : ℝ → ℝ) (c ε η K : ℝ) : ℝ :=
  ∫ t in 1..c, cutoffScaleEnvelope g ε η K t

theorem measurable_cutoffScaleEnvelope {g : ℝ → ℝ}
    (hgc : ContinuousOn g (Ici 0)) (ε η K : ℝ) :
    Measurable (cutoffScaleEnvelope g ε η K) := by
  have hx : Measurable (fun t : ℝ => K * Real.log ((t + η) / (t - 1 - η))) :=
    measurable_const.mul (Real.measurable_log.comp
      ((measurable_id.add measurable_const).div
        ((measurable_id.sub measurable_const).sub measurable_const)))
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((continuous_extendedEnvelope hgc).measurable.comp hx) measurable_const

theorem norm_cutoffScaleEnvelope_le {g : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hgB : ∀ x, 0 ≤ x → |g x| ≤ B) (ε η K t : ℝ) :
    ‖cutoffScaleEnvelope g ε η K t‖ ≤ B := by
  by_cases ht : 1 + ε < t
  · simp only [cutoffScaleEnvelope, ht, ite_true, extendedEnvelope, Real.norm_eq_abs]
    exact hgB _ (le_max_left _ _)
  · simp only [cutoffScaleEnvelope, ht, ite_false, norm_zero]
    exact hB

theorem integrable_cutoffScaleEnvelope {g : ℝ → ℝ} {B : ℝ}
    (hgc : ContinuousOn g (Ici 0)) (hB : 0 ≤ B)
    (hgB : ∀ x, 0 ≤ x → |g x| ≤ B) (c ε η K : ℝ) :
    Integrable (cutoffScaleEnvelope g ε η K) (volume.restrict (Ioc 1 c)) :=
  (intervalIntegrable_const (c := B) (a := 1) (b := c)).1.mono'
    (measurable_cutoffScaleEnvelope hgc ε η K).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_cutoffScaleEnvelope_le hB hgB ε η K))

theorem monotone_extendedEnvelope {g : ℝ → ℝ} (hgm : MonotoneOn g (Ici 0)) :
    Monotone (extendedEnvelope g) := by
  intro x y hxy
  exact hgm (show 0 ≤ max 0 x from le_max_left 0 x)
    (show 0 ≤ max 0 y from le_max_left 0 y) (max_le_max le_rfl hxy)

theorem perturbed_ratio_log_nonneg {ε η t : ℝ}
    (hη : 0 ≤ η) (hηε : η < ε) (ht : 1 + ε < t) :
    0 ≤ Real.log ((t + η) / (t - 1 - η)) := by
  have hden : 0 < t - 1 - η := by linarith
  apply Real.log_nonneg
  apply (le_div_iff₀ hden).mpr
  linarith

/-- The finite scalar integral increases with the endpoint slope. -/
theorem cutoffScaleIntegral_monotone {g : ℝ → ℝ} {c ε η B : ℝ}
    (hc : 1 ≤ c) (hgc : ContinuousOn g (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    (hB : 0 ≤ B) (hgB : ∀ x, 0 ≤ x → |g x| ≤ B)
    (hη : 0 ≤ η) (hηε : η < ε) :
    Monotone (cutoffScaleIntegral g c ε η) := by
  intro K L hKL
  rw [cutoffScaleIntegral, cutoffScaleIntegral,
    intervalIntegral.integral_of_le hc, intervalIntegral.integral_of_le hc]
  apply integral_mono_ae
    (integrable_cutoffScaleEnvelope hgc hB hgB c ε η K)
    (integrable_cutoffScaleEnvelope hgc hB hgB c ε η L)
  exact Filter.Eventually.of_forall fun t => by
    by_cases ht : 1 + ε < t
    · simp only [cutoffScaleEnvelope, ht, ite_true]
      exact monotone_extendedEnvelope hgm
        (mul_le_mul_of_nonneg_right hKL (perturbed_ratio_log_nonneg hη hηε ht))
    · simp only [cutoffScaleEnvelope, ht, ite_false, le_refl]

/-- Scalar integral at the target exponent. -/
def scaleIntegral (g : ℝ → ℝ) (c κ : ℝ) : ℝ :=
  ∫ t in 1..c, g (κ * Real.log (t / (t - 1)))

theorem ratio_log_nonneg {t : ℝ} (ht : 1 < t) :
    0 ≤ Real.log (t / (t - 1)) := by
  apply Real.log_nonneg
  apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
  linarith

theorem extended_scaleIntegral_eq {g : ℝ → ℝ} {c κ : ℝ}
    (hc : 1 ≤ c) (hκ : 0 ≤ κ) :
    (∫ t in 1..c, extendedEnvelope g (κ * Real.log (t / (t - 1)))) =
      scaleIntegral g c κ := by
  rw [scaleIntegral, intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_of_le hc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact congrArg g (max_eq_right (mul_nonneg hκ (ratio_log_nonneg ht.1)))

theorem integrable_extendedScaleEnvelope {g : ℝ → ℝ} {B : ℝ}
    (hgc : ContinuousOn g (Ici 0)) (hgB : ∀ x, 0 ≤ x → |g x| ≤ B)
    (c κ : ℝ) :
    Integrable (fun t => extendedEnvelope g (κ * Real.log (t / (t - 1))))
      (volume.restrict (Ioc 1 c)) := by
  have hm : Measurable (fun t : ℝ =>
      extendedEnvelope g (κ * Real.log (t / (t - 1)))) :=
    (continuous_extendedEnvelope hgc).measurable.comp
      (measurable_const.mul (Real.measurable_log.comp
        (measurable_id.div (measurable_id.sub measurable_const))))
  apply (intervalIntegrable_const (c := B) (a := 1) (b := c)).1.mono'
    hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    simpa only [extendedEnvelope, Real.norm_eq_abs] using
      hgB (max 0 (κ * Real.log (t / (t - 1)))) (le_max_left _ _)

/-- The reviewed exponent corollary uses this scalar dilation inequality.
Concavity is applied pointwise; the singular lower endpoint is handled by
the continuous nonnegative-input extension and its uniform bound. -/
theorem scaleIntegral_dilation_le {g : ℝ → ℝ} {c κ B : ℝ}
    (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hgc : ContinuousOn g (Ici 0))
    (hg : ConcaveOn ℝ (Ici 0) g) (hg₀ : g 0 = 0)
    (hgB : ∀ x, 0 ≤ x → |g x| ≤ B) :
    scaleIntegral g c κ ≤ κ * scaleIntegral g c 1 := by
  have hκ₀ : 0 ≤ κ := zero_le_one.trans hκ
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioc 1 c),
      extendedEnvelope g (κ * Real.log (t / (t - 1))) ≤
        κ * extendedEnvelope g (1 * Real.log (t / (t - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hT := ratio_log_nonneg ht.1
    simp only [extendedEnvelope, one_mul, max_eq_right hT,
      max_eq_right (mul_nonneg hκ₀ hT)]
    exact LogScale.concave_dilation_le hg hg₀ hκ hT
  have hi := integral_mono_ae (integrable_extendedScaleEnvelope hgc hgB c κ)
    ((integrable_extendedScaleEnvelope hgc hgB c 1).const_mul κ) hpoint
  rw [integral_const_mul] at hi
  simpa only [← intervalIntegral.integral_of_le hc,
    extended_scaleIntegral_eq hc hκ₀, extended_scaleIntegral_eq hc zero_le_one] using hi

/-- The exact rational comparisons retained in E6.13 give the strict
scalar gap at the original exponent `115/114`, without an effective onset. -/
theorem scalar_gap_original_exponent {g : ℝ → ℝ} {c B Δ : ℝ}
    (hc : 1 ≤ c) (hgc : ContinuousOn g (Ici 0))
    (hg : ConcaveOn ℝ (Ici 0) g) (hg₀ : g 0 = 0)
    (hgB : ∀ x, 0 ≤ x → |g x| ≤ B)
    (hupper : scaleIntegral g c 1 < 114 / 100)
    (hlower : 115 / 100 < Δ) :
    scaleIntegral g c (115 / 114) < Δ := by
  calc
    scaleIntegral g c (115 / 114) ≤ (115 / 114) * scaleIntegral g c 1 :=
      scaleIntegral_dilation_le hc (by norm_num) hgc hg hg₀ hgB
    _ < (115 / 114) * (114 / 100) :=
      mul_lt_mul_of_pos_left hupper (by norm_num)
    _ = 115 / 100 := by norm_num
    _ < Δ := hlower

/-- The cutoff encoding is exactly the truncated integral used in E6.9,
with no ambiguity at either endpoint. -/
theorem cutoffScaleIntegral_eq {g : ℝ → ℝ} {c ε η K : ℝ}
    (hε : 0 ≤ ε) (hc : 1 + ε ≤ c) :
    cutoffScaleIntegral g c ε η K =
      ∫ t in (1 + ε)..c,
        extendedEnvelope g (K * Real.log ((t + η) / (t - 1 - η))) := by
  have hc₁ : 1 ≤ c := by linarith
  have heq : cutoffScaleEnvelope g ε η K = (Ioi (1 + ε)).indicator
      (fun t => extendedEnvelope g (K * Real.log ((t + η) / (t - 1 - η)))) := by
    funext t
    simp only [cutoffScaleEnvelope, indicator_apply, mem_Ioi]
  have hsets : Ioi (1 + ε) ∩ Ioc 1 c = Ioc (1 + ε) c := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · intro ht
      exact ⟨ht.1, ht.2.2⟩
    · intro ht
      exact ⟨ht.1, by constructor <;> linarith [ht.1, ht.2]⟩
  rw [cutoffScaleIntegral, intervalIntegral.integral_of_le hc₁,
    intervalIntegral.integral_of_le hc, heq, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, hsets]

/-- For a nonnegative endpoint ratio the cutoff encoding equals the raw
log-difference integral returned by the finite-row/Jensen producer. -/
theorem cutoffScaleIntegral_eq_of_nonneg {g : ℝ → ℝ} {c ε η K : ℝ}
    (hε : 0 ≤ ε) (hc : 1 + ε ≤ c)
    (hη : 0 ≤ η) (hηε : η < ε) (hK : 0 ≤ K) :
    cutoffScaleIntegral g c ε η K = ∫ t in (1 + ε)..c,
      g ((Real.log (t + η) - Real.log (t - 1 - η)) * K) := by
  rw [cutoffScaleIntegral_eq hε hc,
    intervalIntegral.integral_of_le hc, intervalIntegral.integral_of_le hc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hden : 0 < t - 1 - η := by linarith [ht.1]
  have hnum : 0 < t + η := by linarith [ht.1]
  have hlog := perturbed_ratio_log_nonneg hη hηε ht.1
  rw [extendedEnvelope, max_eq_right (mul_nonneg hK hlog),
    Real.log_div hnum.ne' hden.ne', mul_comm]

/-- Simultaneously send the cutoff, rounding error and slope perturbation to
their target values. Boundedness supplies domination at the singular endpoint
`t = 1`, which is excluded by the exact integration domain `Ioc 1 c`. -/
theorem tendsto_cutoffScaleIntegral {g : ℝ → ℝ} {c κ B : ℝ}
    (hc : 1 ≤ c) (hgc : ContinuousOn g (Ici 0))
    (hB : 0 ≤ B) (hgB : ∀ x, 0 ≤ x → |g x| ≤ B)
    {ε η K : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hK : Tendsto K atTop (𝓝 κ)) :
    Tendsto (fun n => cutoffScaleIntegral g c (ε n) (η n) (K n)) atTop
      (𝓝 (∫ t in 1..c, extendedEnvelope g (κ * Real.log (t / (t - 1))))) := by
  have hext := continuous_extendedEnvelope hgc
  have hmeas : ∀ n, AEStronglyMeasurable
      (cutoffScaleEnvelope g (ε n) (η n) (K n)) (volume.restrict (Ioc 1 c)) := by
    intro n
    exact (measurable_cutoffScaleEnvelope hgc _ _ _).aestronglyMeasurable
  have hb : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 1 c),
      ‖cutoffScaleEnvelope g (ε n) (η n) (K n) t‖ ≤ B := by
    intro n
    exact Filter.Eventually.of_forall (norm_cutoffScaleEnvelope_le hB hgB _ _ _)
  have hlim : ∀ᵐ t ∂volume.restrict (Ioc 1 c), Tendsto
      (fun n => cutoffScaleEnvelope g (ε n) (η n) (K n) t) atTop
      (𝓝 (extendedEnvelope g (κ * Real.log (t / (t - 1))))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht₁ : 0 < t - 1 := sub_pos.mpr ht.1
    have hcut := hε.eventually (gt_mem_nhds ht₁)
    have hnum : Tendsto (fun n => t + η n) atTop (𝓝 t) := by
      simpa only [add_zero] using tendsto_const_nhds.add hη
    have hden : Tendsto (fun n => t - 1 - η n) atTop (𝓝 (t - 1)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hη
    have hratio := hnum.div hden ht₁.ne'
    have hratio₀ : t / (t - 1) ≠ 0 :=
      div_ne_zero (ne_of_gt (lt_trans zero_lt_one ht.1)) ht₁.ne'
    have hlog := (Real.continuousAt_log hratio₀).tendsto.comp hratio
    have henvelope := hext.continuousAt.tendsto.comp (hK.mul hlog)
    apply henvelope.congr'
    filter_upwards [hcut] with n hn
    have hnt : 1 + ε n < t := by linarith
    simp only [cutoffScaleEnvelope, hnt, ite_true, Function.comp_apply, Pi.div_apply]
  have hi := tendsto_integral_of_dominated_convergence (fun _ : ℝ => B)
    hmeas (intervalIntegrable_const (c := B) (a := 1) (b := c)).1 hb hlim
  simpa only [cutoffScaleIntegral, intervalIntegral.integral_of_le hc] using hi

/-- A strict unperturbed scalar comparison survives a positive cutoff,
positive rounding margin, and a slope strictly larger than the target. The
choice and onset are existential, as in the reviewed quantitative proof. -/
theorem exists_perturbed_scalar_gap {g : ℝ → ℝ} {c κ B Δ : ℝ}
    (hc : 1 < c) (hκ : 0 ≤ κ) (hgc : ContinuousOn g (Ici 0))
    (hB : 0 ≤ B) (hgB : ∀ x, 0 ≤ x → |g x| ≤ B)
    (hgap : scaleIntegral g c κ < Δ) :
    ∃ ε η K : ℝ, 0 < ε ∧ ε < c - 1 ∧ ε < 1 ∧
      0 < η ∧ η < ε / 2 ∧ κ < K ∧
      ε * B + cutoffScaleIntegral g c ε η K < Δ := by
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hεpos : ∀ n, 0 < ε n := by intro n; dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hηlim : Tendsto (fun n => ε n / 4) atTop (𝓝 0) := by
    simpa only [zero_div] using hεlim.div_const 4
  have hKlim : Tendsto (fun n => κ + ε n) atTop (𝓝 κ) := by
    simpa only [add_zero] using tendsto_const_nhds.add hεlim
  have hI := tendsto_cutoffScaleIntegral hc.le hgc hB hgB hεlim hηlim hKlim
  rw [extended_scaleIntegral_eq hc.le hκ] at hI
  have htotal : Tendsto (fun n => ε n * B +
      cutoffScaleIntegral g c (ε n) (ε n / 4) (κ + ε n)) atTop
      (𝓝 (scaleIntegral g c κ)) := by
    simpa only [zero_mul, zero_add] using (hεlim.mul_const B).add hI
  have hlt := htotal.eventually (gt_mem_nhds hgap)
  have hcε := hεlim.eventually (gt_mem_nhds (sub_pos.mpr hc))
  have hεone := hεlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨n, hn⟩ := (hlt.and (hcε.and hεone)).exists
  refine ⟨ε n, ε n / 4, κ + ε n, hεpos n, hn.2.1, hn.2.2, ?_, ?_, ?_, hn.1⟩
  · positivity
  · linarith [hεpos n]
  · linarith [hεpos n]

/-- A strict scalar gap excludes every sufficiently late small endpoint.
The hypotheses say exactly what the averaged entropy row must provide. -/
theorem eventually_endpoint_gt {q e Φ : ℝ → ℝ} {Δ K : ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hrow : ∀ᶠ S in atTop, Δ ≤ e S + Φ (q S))
    (hq : ∀ᶠ S in atTop, 0 ≤ q S)
    (hΦ : MonotoneOn Φ (Ici 0)) (hK : 0 ≤ K) (hgap : Φ K < Δ) :
    ∀ᶠ S in atTop, K < q S := by
  have herr : ∀ᶠ S in atTop, e S < Δ - Φ K :=
    he.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hrow, hq, herr] with S hS hqS heS
  by_contra h
  have hle : q S ≤ K := le_of_not_gt h
  have hΦle := hΦ hqS hK hle
  linarith

/-- The literal endpoint ratio occurring after the scale telescope. -/
def endpointRatio (F : ℝ → ℝ) (A s₀ S : ℝ) : ℝ :=
  F (S + A) / (S - s₀)

/-- Endpoint exclusion gives eventual linear growth of the exact profile. -/
theorem eventually_profile_growth {F e Φ : ℝ → ℝ} {Δ K A s₀ : ℝ}
    (hF : ∀ s, 0 ≤ F s) (he : Tendsto e atTop (𝓝 0))
    (hrow : ∀ᶠ S in atTop, Δ ≤ e S + Φ (endpointRatio F A s₀ S))
    (hΦ : MonotoneOn Φ (Ici 0)) (hK : 0 ≤ K) (hgap : Φ K < Δ) :
    ∀ᶠ S in atTop, K * (S - s₀) < F (S + A) := by
  have hden : ∀ᶠ S : ℝ in atTop, s₀ < S := eventually_gt_atTop s₀
  have hq : ∀ᶠ S in atTop, 0 ≤ endpointRatio F A s₀ S := by
    filter_upwards [hden] with S hS
    exact div_nonneg (hF _) (sub_pos.mpr hS).le
  have hlarge := eventually_endpoint_gt he hrow hq hΦ hK hgap
  filter_upwards [hden, hlarge] with S hS hlargeS
  exact (lt_div_iff₀ (sub_pos.mpr hS)).mp hlargeS

/-- In particular no sequence tending to infinity can obey the excluded
endpoint bound. This states the subsequence contradiction without a liminf
convention or an unstated subsequence domain. -/
theorem no_small_endpoint_sequence {q e Φ : ℝ → ℝ} {Δ K : ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hrow : ∀ᶠ S in atTop, Δ ≤ e S + Φ (q S))
    (hq : ∀ᶠ S in atTop, 0 ≤ q S)
    (hΦ : MonotoneOn Φ (Ici 0)) (hK : 0 ≤ K) (hgap : Φ K < Δ)
    {S : ℕ → ℝ} (hS : Tendsto S atTop atTop)
    (hsmall : ∀ᶠ n in atTop, q (S n) ≤ K) : False := by
  have hlarge := hS.eventually (eventually_endpoint_gt he hrow hq hΦ hK hgap)
  obtain ⟨n, hnlarge, hnsmall⟩ := (hlarge.and hsmall).exists
  exact (not_lt_of_ge hnsmall) hnlarge

/-- The exact `κ + o(1)` endpoint bound in E6.8 is also excluded. No limit
of the endpoint ratio itself is required, only a vanishing upper error. -/
theorem no_endpoint_sequence_with_asymptotic_upper {q e Φ : ℝ → ℝ} {Δ K κ : ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hrow : ∀ᶠ S in atTop, Δ ≤ e S + Φ (q S))
    (hq : ∀ᶠ S in atTop, 0 ≤ q S)
    (hΦ : MonotoneOn Φ (Ici 0)) (hK : 0 ≤ K) (hgap : Φ K < Δ)
    (hκK : κ < K) {S u : ℕ → ℝ}
    (hS : Tendsto S atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hsmall : ∀ᶠ n in atTop, q (S n) ≤ κ + u n) : False := by
  have herr := hu.eventually (gt_mem_nhds (sub_pos.mpr hκK))
  apply no_small_endpoint_sequence he hrow hq hΦ hK hgap hS
  filter_upwards [hsmall, herr] with n hn hun
  linarith

/-- Failure of an eventual endpoint lower bound has a sequence witness
indexed by natural numbers with an explicit growth lower bound. This
avoids compactification or extended-real liminf boundary conventions. -/
theorem exists_small_endpoint_sequence {q : ℝ → ℝ} {K : ℝ}
    (hnot : ¬∀ᶠ S in atTop, K < q S) :
    ∃ S : ℕ → ℝ, Tendsto S atTop atTop ∧
      (∀ n : ℕ, (n : ℝ) ≤ S n) ∧ (∀ n : ℕ, q (S n) ≤ K) := by
  have h : ∀ n : ℕ, ∃ s : ℝ, (n : ℝ) ≤ s ∧ q s ≤ K := by
    intro n
    by_contra hn
    have hall : ∀ s : ℝ, (n : ℝ) ≤ s → K < q s := by
      intro s hs
      by_contra hsq
      exact hn ⟨s, hs, le_of_not_gt hsq⟩
    exact hnot (eventually_atTop.mpr ⟨(n : ℝ), hall⟩)
  choose S hSle hSq using h
  exact ⟨S, tendsto_atTop_mono hSle tendsto_natCast_atTop_atTop, hSle, hSq⟩

/-- A slope strictly above `κ` produces the original polynomial exponent,
including the additive endpoint translations and the constant extension at
small indices. The result is eventual, with no effective onset asserted. -/
theorem eventually_rpow_le_of_profile_growth {J : ℕ → ℝ} {K κ A s₀ : ℝ}
    (hpos : ∀ n, 1 ≤ n → 0 < J n) (hκK : κ < K)
    (hgrowth : ∀ᶠ S in atTop,
      K * (S - s₀) < LogScale.logProfile J (S + A)) :
    ∀ᶠ n : ℕ in atTop, J n ≤ (n : ℝ) ^ (-κ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun n : ℕ => Real.log (n : ℝ) - A) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-A) hlog
  have hg := hshift.eventually hgrowth
  have hthreshold := hlog.eventually_ge_atTop (K * (A + s₀) / (K - κ))
  filter_upwards [hg, hthreshold, eventually_ge_atTop (1 : ℕ)] with n hn hthr hn₁
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn₁)
  have hprofile : LogScale.logProfile J (Real.log (n : ℝ) - A + A) =
      -Real.log (J n) := by
    rw [sub_add_cancel, LogScale.logProfile, Real.exp_log hnpos,
      LogScale.logSample_nat J hn₁]
  rw [hprofile] at hn
  have hslope : K * (A + s₀) ≤ (K - κ) * Real.log (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr hκK)).mp hthr
  have hlogle : Real.log (J n) ≤ Real.log (n : ℝ) * (-κ) := by nlinarith
  rw [Real.rpow_def_of_pos hnpos]
  exact (Real.exp_log (hpos n hn₁)) ▸ Real.exp_le_exp.mpr hlogle

/-- Summability is a consequence of any eventual power bound of exponent
strictly greater than one, with the finite initial segment unrestricted. -/
theorem summable_of_eventually_rpow_le {J : ℕ → ℝ} {κ : ℝ}
    (hJ : ∀ n, 0 ≤ J n) (hκ : 1 < κ)
    (hbound : ∀ᶠ n : ℕ in atTop, J n ≤ (n : ℝ) ^ (-κ)) : Summable J := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-κ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply hp.of_norm_bounded_eventually_nat
  filter_upwards [hbound] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hJ n)] using hn

/-- The exact averaged row interface consumed after rounding, Fubini,
telescope and Jensen. For each admissible cutoff and margin there is a fixed
lower averaging endpoint and an error tending to zero. This proposition is
not the discrete E6.7 prefix entropy row: a producer must prove the conversion.
`A` is the common upper endpoint shift (in E6c, `log (c + 1)`). -/
def AveragedScaleRow (F g : ℝ → ℝ) (c Δ B A : ℝ) : Prop :=
  ∀ ε η : ℝ, 0 < ε → ε < c - 1 → ε < 1 → 0 < η → η < ε / 2 →
    ∃ s₀ : ℝ, ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ S in atTop, Δ ≤ e S + ε * B +
        cutoffScaleIntegral g c ε η (endpointRatio F A s₀ S)

/-- An equivalent-useful interface for producing the decay bound: fix any
positive error first, then choose one lower endpoint where the pointwise row
has that error bound. This avoids assuming real measurability of a discrete
error sequence or invoking a Cesàro theorem for its average. -/
def ApproxAveragedScaleRow (F g : ℝ → ℝ) (c Δ B A : ℝ) : Prop :=
  ∀ ε η δ : ℝ, 0 < ε → ε < c - 1 → ε < 1 → 0 < η → η < ε / 2 → 0 < δ →
    ∃ s₀ : ℝ, ∀ S : ℝ, s₀ < S → Δ ≤ δ + ε * B +
      cutoffScaleIntegral g c ε η (endpointRatio F A s₀ S)

/-- The original finite prefix entropy row produces the exact averaged-row
interface. Every integral, floor/ceil and endpoint adapter is proved in the
two modules; no averaged row or scale-decay conclusion is assumed here. -/
theorem approxAveragedScaleRow_of_raw_rows {J : ℕ → ℝ} {g : ℝ → ℝ}
    {c Δ B : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hone : J 1 ≤ 1) (hc : 1 < c)
    (hg : ConcaveOn ℝ (Ici 0) g) (hgc : ContinuousOn g (Ici 0))
    (hgm : MonotoneOn g (Ici 0))
    (hg₀ : ∀ T, 0 ≤ T → 0 ≤ g T) (hgB : ∀ T, 0 ≤ T → g T ≤ B)
    (hrow : LogScale.RawRowLowerBound J g c Δ) :
    ApproxAveragedScaleRow (LogScale.logProfile J) g c Δ B (Real.log (c + 1)) := by
  intro ε η δ hε hεc hεone hη hηhalf hδ
  obtain ⟨s₀, hfinite⟩ := LogScale.raw_rows_produce_averaged_scale
    hJ hpos hone hg hgc hgm hc hg₀ hgB hrow
    ε η δ hε hεc hεone hη hηhalf hδ
  refine ⟨s₀, ?_⟩
  intro S hS
  have hηε : η < ε := by linarith
  have hεc' : 1 + ε ≤ c := by linarith
  have hq : 0 ≤ endpointRatio (LogScale.logProfile J) (Real.log (c + 1)) s₀ S :=
    div_nonneg (LogScale.logProfile_nonneg hJ hpos hone _)
      (sub_pos.mpr hS).le
  rw [cutoffScaleIntegral_eq_of_nonneg hε.le hεc' hη.le hηε hq]
  exact hfinite S hS

/-- The fixed-small-error form of the averaged row gives the same original
exponent. The strict scalar gap chooses the error before the lower endpoint
is chosen, so all dependence and parameter order are explicit. -/
theorem eventually_rpow_le_of_approxAveragedScaleRow {J : ℕ → ℝ} {g : ℝ → ℝ}
    {c Δ B A κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hone : J 1 ≤ 1) (hc : 1 < c) (hκ : 0 ≤ κ)
    (hgc : ContinuousOn g (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    (hB : 0 ≤ B) (hgB : ∀ x, 0 ≤ x → |g x| ≤ B)
    (hscalar : scaleIntegral g c κ < Δ)
    (hrow : ApproxAveragedScaleRow (LogScale.logProfile J) g c Δ B A) :
    ∀ᶠ n : ℕ in atTop, J n ≤ (n : ℝ) ^ (-κ) := by
  obtain ⟨ε, η, K, hε, hεc, hεone, hη, hηhalf, hκK, hgap⟩ :=
    exists_perturbed_scalar_gap hc hκ hgc hB hgB hscalar
  let δ : ℝ := (Δ - (ε * B + cutoffScaleIntegral g c ε η K)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨s₀, hfinite⟩ := hrow ε η δ hε hεc hεone hη hηhalf hδ
  have hηε : η < ε := by linarith
  let Φ : ℝ → ℝ := fun q => δ + ε * B + cutoffScaleIntegral g c ε η q
  have hΦ : MonotoneOn Φ (Ici 0) := by
    intro q r _ _ hqr
    exact add_le_add_right
      (cutoffScaleIntegral_monotone hc.le hgc hgm hB hgB hη.le hηε hqr) _
  have hΦgap : Φ K < Δ := by dsimp [Φ, δ]; linarith
  have he : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hfinite' : ∀ᶠ S in atTop, Δ ≤ (0 : ℝ) +
      Φ (endpointRatio (LogScale.logProfile J) A s₀ S) := by
    filter_upwards [eventually_gt_atTop s₀] with S hS
    simpa only [Φ, zero_add] using hfinite S hS
  have hgrowth := eventually_profile_growth
    (LogScale.logProfile_nonneg hJ hpos hone) he hfinite' hΦ
    (hκ.trans hκK.le) hΦgap
  exact eventually_rpow_le_of_profile_growth hpos hκK hgrowth

theorem isBigO_rpow_of_approxAveragedScaleRow {J : ℕ → ℝ} {g : ℝ → ℝ}
    {c Δ B A κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hone : J 1 ≤ 1) (hc : 1 < c) (hκ : 0 ≤ κ)
    (hgc : ContinuousOn g (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    (hB : 0 ≤ B) (hgB : ∀ x, 0 ≤ x → |g x| ≤ B)
    (hscalar : scaleIntegral g c κ < Δ)
    (hrow : ApproxAveragedScaleRow (LogScale.logProfile J) g c Δ B A) :
    Asymptotics.IsBigO atTop J (fun n : ℕ => (n : ℝ) ^ (-κ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_rpow_le_of_approxAveragedScaleRow hJ hpos hone hc hκ
    hgc hgm hB hgB hscalar hrow, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (hpos n hn₁).le,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-κ))] using hn

theorem summable_of_approxAveragedScaleRow {J : ℕ → ℝ} {g : ℝ → ℝ}
    {c Δ B A κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hone : J 1 ≤ 1) (hc : 1 < c) (hκ : 1 < κ)
    (hgc : ContinuousOn g (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    (hB : 0 ≤ B) (hgB : ∀ x, 0 ≤ x → |g x| ≤ B)
    (hscalar : scaleIntegral g c κ < Δ)
    (hrow : ApproxAveragedScaleRow (LogScale.logProfile J) g c Δ B A) :
    Summable J := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-κ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply hp.of_norm_bounded_eventually_nat
  filter_upwards [eventually_rpow_le_of_approxAveragedScaleRow hJ hpos hone hc
    (zero_lt_one.trans hκ).le hgc hgm hB hgB hscalar hrow,
    eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos n hn₁).le] using hn

/-- The quantitative E6c consumer. All properties of the actual probability
law are explicit input obligations; in particular the averaged row must be
produced from its finite prefix entropy inequality. -/
theorem eventually_rpow_le_of_averagedScaleRow {J : ℕ → ℝ} {g : ℝ → ℝ}
    {c Δ B A κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hone : J 1 ≤ 1) (hc : 1 < c) (hκ : 0 ≤ κ)
    (hgc : ContinuousOn g (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    (hB : 0 ≤ B) (hgB : ∀ x, 0 ≤ x → |g x| ≤ B)
    (hscalar : scaleIntegral g c κ < Δ)
    (hrow : AveragedScaleRow (LogScale.logProfile J) g c Δ B A) :
    ∀ᶠ n : ℕ in atTop, J n ≤ (n : ℝ) ^ (-κ) := by
  obtain ⟨ε, η, K, hε, hεc, hεone, hη, hηhalf, hκK, hgap⟩ :=
    exists_perturbed_scalar_gap hc hκ hgc hB hgB hscalar
  obtain ⟨s₀, e, he, hfinite⟩ := hrow ε η hε hεc hεone hη hηhalf
  have hηε : η < ε := by linarith
  let Φ : ℝ → ℝ := fun q => ε * B + cutoffScaleIntegral g c ε η q
  have hΦ : MonotoneOn Φ (Ici 0) := by
    intro q r _ _ hqr
    exact add_le_add_right
      (cutoffScaleIntegral_monotone hc.le hgc hgm hB hgB hη.le hηε hqr) _
  have hfinite' : ∀ᶠ S in atTop, Δ ≤ e S +
      Φ (endpointRatio (LogScale.logProfile J) A s₀ S) := by
    simpa only [Φ, add_assoc] using hfinite
  have hgrowth := eventually_profile_growth
    (LogScale.logProfile_nonneg hJ hpos hone) he hfinite' hΦ
    (hκ.trans hκK.le) hgap
  exact eventually_rpow_le_of_profile_growth hpos hκK hgrowth

/-- The same hypotheses supply the stated big-O rate, with existential
constant and onset and no asserted effective value for either. -/
theorem isBigO_rpow_of_averagedScaleRow {J : ℕ → ℝ} {g : ℝ → ℝ}
    {c Δ B A κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hone : J 1 ≤ 1) (hc : 1 < c) (hκ : 0 ≤ κ)
    (hgc : ContinuousOn g (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    (hB : 0 ≤ B) (hgB : ∀ x, 0 ≤ x → |g x| ≤ B)
    (hscalar : scaleIntegral g c κ < Δ)
    (hrow : AveragedScaleRow (LogScale.logProfile J) g c Δ B A) :
    Asymptotics.IsBigO atTop J (fun n : ℕ => (n : ℝ) ^ (-κ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_rpow_le_of_averagedScaleRow hJ hpos hone hc hκ
    hgc hgm hB hgB hscalar hrow, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (hpos n hn₁).le,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-κ))] using hn

/-- The actual series, including its unrestricted zeroth term, is summable
when the scalar gap holds at an exponent strictly above one. -/
theorem summable_of_averagedScaleRow {J : ℕ → ℝ} {g : ℝ → ℝ}
    {c Δ B A κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hone : J 1 ≤ 1) (hc : 1 < c) (hκ : 1 < κ)
    (hgc : ContinuousOn g (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    (hB : 0 ≤ B) (hgB : ∀ x, 0 ≤ x → |g x| ≤ B)
    (hscalar : scaleIntegral g c κ < Δ)
    (hrow : AveragedScaleRow (LogScale.logProfile J) g c Δ B A) :
    Summable J := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-κ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply hp.of_norm_bounded_eventually_nat
  filter_upwards [eventually_rpow_le_of_averagedScaleRow hJ hpos hone hc
    (zero_lt_one.trans hκ).le hgc hgm hB hgB hscalar hrow,
    eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos n hn₁).le] using hn

/-- Direct quantitative consumer of the exact finite prefix entropy row.
The result applies to the original-law J only after its row and the stated
scalar/envelope hypotheses have been supplied by the actual-law producers. -/
theorem eventually_rpow_le_of_raw_rows {J : ℕ → ℝ} {g : ℝ → ℝ}
    {c Δ B κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hone : J 1 ≤ 1) (hc : 1 < c) (hκ : 0 ≤ κ)
    (hg : ConcaveOn ℝ (Ici 0) g) (hgc : ContinuousOn g (Ici 0))
    (hgm : MonotoneOn g (Ici 0))
    (hg₀ : ∀ T, 0 ≤ T → 0 ≤ g T) (hgB : ∀ T, 0 ≤ T → g T ≤ B)
    (hscalar : scaleIntegral g c κ < Δ)
    (hrow : LogScale.RawRowLowerBound J g c Δ) :
    ∀ᶠ n : ℕ in atTop, J n ≤ (n : ℝ) ^ (-κ) := by
  have hB : 0 ≤ B := (hg₀ 0 le_rfl).trans (hgB 0 le_rfl)
  have habs : ∀ T, 0 ≤ T → |g T| ≤ B := fun T hT => by
    rw [abs_of_nonneg (hg₀ T hT)]
    exact hgB T hT
  exact eventually_rpow_le_of_approxAveragedScaleRow hJ hpos hone hc hκ hgc hgm
    hB habs hscalar (approxAveragedScaleRow_of_raw_rows hJ hpos hone hc hg hgc hgm hg₀ hgB hrow)

theorem isBigO_rpow_of_raw_rows {J : ℕ → ℝ} {g : ℝ → ℝ}
    {c Δ B κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hone : J 1 ≤ 1) (hc : 1 < c) (hκ : 0 ≤ κ)
    (hg : ConcaveOn ℝ (Ici 0) g) (hgc : ContinuousOn g (Ici 0))
    (hgm : MonotoneOn g (Ici 0))
    (hg₀ : ∀ T, 0 ≤ T → 0 ≤ g T) (hgB : ∀ T, 0 ≤ T → g T ≤ B)
    (hscalar : scaleIntegral g c κ < Δ)
    (hrow : LogScale.RawRowLowerBound J g c Δ) :
    Asymptotics.IsBigO atTop J (fun n : ℕ => (n : ℝ) ^ (-κ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_rpow_le_of_raw_rows hJ hpos hone hc hκ hg hgc hgm
    hg₀ hgB hscalar hrow, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (hpos n hn₁).le,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-κ))] using hn

theorem summable_of_raw_rows {J : ℕ → ℝ} {g : ℝ → ℝ}
    {c Δ B κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hone : J 1 ≤ 1) (hc : 1 < c) (hκ : 1 < κ)
    (hg : ConcaveOn ℝ (Ici 0) g) (hgc : ContinuousOn g (Ici 0))
    (hgm : MonotoneOn g (Ici 0))
    (hg₀ : ∀ T, 0 ≤ T → 0 ≤ g T) (hgB : ∀ T, 0 ≤ T → g T ≤ B)
    (hscalar : scaleIntegral g c κ < Δ)
    (hrow : LogScale.RawRowLowerBound J g c Δ) : Summable J := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-κ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply hp.of_norm_bounded_eventually_nat
  filter_upwards [eventually_rpow_le_of_raw_rows hJ hpos hone hc
    (zero_lt_one.trans hκ).le hg hgc hgm hg₀ hgB hscalar hrow,
    eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos n hn₁).le] using hn

end Collatz.TiltedSyracuseLaws.ScaleDecay
