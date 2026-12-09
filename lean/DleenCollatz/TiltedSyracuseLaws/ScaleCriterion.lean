import DleenCollatz.TiltedSyracuseLaws.ScaleDecay
import DleenCollatz.TiltedSyracuseLaws.Envelope

/-!
# P12: ScaleCriterion

Adapted from the author's `N03GeneralScale` as an independent analytic component.
The finite entropy-row hypothesis is explicit. This module proves no
stationary-law entropy row, and assumes no density or decay theorem.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Collatz.TiltedSyracuseLaws.ScaleCriterion

/-- Full nonlinear envelope integral in the source's physical coordinates. -/
def Phi (c κ : ℝ) : ℝ :=
  ∫ t in 1..c, Envelope.barf (((t - 1) / t) ^ κ)

theorem potential_rpow_eq {t κ : ℝ} (ht : 1 < t) :
    Envelope.g (κ * Real.log (t / (t - 1))) =
      Envelope.barf (((t - 1) / t) ^ κ) := by
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have hd₀ : 0 < t - 1 := sub_pos.mpr ht
  have hx : 0 < (t - 1) / t := div_pos hd₀ ht₀
  rw [Envelope.g, Real.rpow_def_of_pos hx,
    Real.log_div ht₀.ne' hd₀.ne', Real.log_div hd₀.ne' ht₀.ne']
  congr 2
  ring

theorem scaleIntegral_eq_Phi {c κ : ℝ} (hc : 1 ≤ c) :
    ScaleDecay.scaleIntegral Envelope.g c κ = Phi c κ := by
  rw [ScaleDecay.scaleIntegral, Phi, intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_of_le hc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact potential_rpow_eq ht.1

/-- Normalizing by a finite positive seed pays only an eventual constant. -/
def seed (J : ℕ → ℝ) : ℝ := max 1 (J 1)

def normalized (J : ℕ → ℝ) (n : ℕ) : ℝ := J n / seed J

theorem seed_pos (J : ℕ → ℝ) : 0 < seed J :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem normalized_pos {J : ℕ → ℝ} (hpos : ∀ n, 1 ≤ n → 0 < J n)
    {n : ℕ} (hn : 1 ≤ n) : 0 < normalized J n :=
  div_pos (hpos n hn) (seed_pos J)

theorem normalized_antitone {J : ℕ → ℝ} (hJ : AntitoneOn J (Ici 1)) :
    AntitoneOn (normalized J) (Ici 1) := by
  intro m hm n hn hmn
  exact div_le_div_of_nonneg_right (hJ hm hn hmn) (seed_pos J).le

theorem normalized_one_le (J : ℕ → ℝ) : normalized J 1 ≤ 1 := by
  rw [normalized, div_le_iff₀ (seed_pos J), one_mul]
  exact le_max_right _ _

theorem normalized_ratio (J : ℕ → ℝ) (m n : ℕ) :
    normalized J m / normalized J n = J m / J n :=
  div_div_div_cancel_right₀ (seed_pos J).ne' _ _

theorem raw_rows_normalized {J : ℕ → ℝ} {g : ℝ → ℝ} {c Δ : ℝ}
    (hrow : LogScale.RawRowLowerBound J g c Δ) :
    LogScale.RawRowLowerBound (normalized J) g c Δ := by
  simpa only [LogScale.RawRowLowerBound, normalized_ratio] using hrow

/-- Generic conductor criterion: the full barf integral controls any
positive antitone sequence satisfying the exact finite row. No particular
source law, source mean, or initial numerical seed is assumed. -/
theorem eventual_rate_of_full_integral {J : ℕ → ℝ} {c Δ κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hc : 1 < c) (hκ : 0 ≤ κ) (hscalar : Phi c κ < Δ)
    (hrow : LogScale.RawRowLowerBound J Envelope.g c Δ) :
    ∀ᶠ n : ℕ in atTop, J n ≤ seed J * (n : ℝ) ^ (-κ) := by
  have hscalar' : ScaleDecay.scaleIntegral Envelope.g c κ < Δ := by
    rwa [scaleIntegral_eq_Phi hc.le]
  have hn := ScaleDecay.eventually_rpow_le_of_raw_rows
    (normalized_antitone hJ) (fun n hn => normalized_pos hpos hn) (normalized_one_le J)
    hc hκ Envelope.g_concave Envelope.continuous_g.continuousOn
    Envelope.g_monotone
    (fun _ hT => (Envelope.g_mem_entropy_range hT).1)
    (fun _ hT => (Envelope.g_mem_entropy_range hT).2)
    hscalar' (raw_rows_normalized hrow)
  filter_upwards [hn] with n hn'
  have h := (div_le_iff₀ (seed_pos J)).mp hn'
  simpa only [mul_comm] using h

theorem isBigO_of_full_integral {J : ℕ → ℝ} {c Δ κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hc : 1 < c) (hκ : 0 ≤ κ) (hscalar : Phi c κ < Δ)
    (hrow : LogScale.RawRowLowerBound J Envelope.g c Δ) :
    Asymptotics.IsBigO atTop J (fun n : ℕ => (n : ℝ) ^ (-κ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨seed J, ?_⟩
  filter_upwards [eventual_rate_of_full_integral hJ hpos hc hκ hscalar hrow,
    eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos n hn₁).le,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-κ))] using hn

theorem summable_of_full_integral {J : ℕ → ℝ} {c Δ κ : ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hc : 1 < c) (hκ : 1 < κ) (hscalar : Phi c κ < Δ)
    (hrow : LogScale.RawRowLowerBound J Envelope.g c Δ) : Summable J := by
  have hp : Summable (fun n : ℕ => seed J * (n : ℝ) ^ (-κ)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  apply hp.of_norm_bounded_eventually_nat
  filter_upwards [eventual_rate_of_full_integral hJ hpos hc (zero_lt_one.trans hκ).le
    hscalar hrow, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos n hn₁).le] using hn

end Collatz.TiltedSyracuseLaws.ScaleCriterion
