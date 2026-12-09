import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

open Filter
open scoped Topology

namespace Collatz.ShortcutPair.AsymptoticTransfer

/-- The logarithmic offset hypothesis makes the complete logarithmic size negligible. -/
theorem offset_ratio_tendsto_zero (D : ℕ → ℤ)
    (hD : Asymptotics.IsLittleO atTop
      (fun N : ℕ => Real.log (1 + |(D N : ℝ)|)) (fun N : ℕ => Real.log N)) :
    Tendsto (fun N : ℕ => (1 + Real.log (1 + |(D N : ℝ)|)) / Real.log N)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfirst : Tendsto (fun N : ℕ => (1:ℝ) / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  simpa only [add_div, zero_add] using hfirst.add hD.tendsto_div_nhds_zero

theorem sqrt_nat_ratio_tendsto_zero :
    Tendsto (fun N : ℕ => Real.sqrt N / N) atTop (𝓝 (0:ℝ)) := by
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun N : ℕ => (1:ℝ) / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  simpa only [Real.sqrt_div_self'] using h

/-- Uniform finite-count bounds allow one offset per cutoff with subpolynomial logarithmic size. -/
theorem count_profile_isLittleO (F : ℕ → ℤ → ℝ)
    (hF : ∀ N D, 0 ≤ F N D)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 16 ≤ N → ∀ D : ℤ,
      F N D ≤ C * ((N:ℝ) *
        Real.sqrt ((1 + Real.log (1 + |(D:ℝ)|)) / Real.log N) + Real.sqrt N))
    (D : ℕ → ℤ)
    (hD : Asymptotics.IsLittleO atTop
      (fun N : ℕ => Real.log (1 + |(D N : ℝ)|)) (fun N : ℕ => Real.log N)) :
    Asymptotics.IsLittleO atTop (fun N : ℕ => F N (D N)) (fun N : ℕ => (N:ℝ)) := by
  obtain ⟨C, _, hb⟩ := hbound
  apply (Asymptotics.isLittleO_iff_tendsto' (show ∀ᶠ N : ℕ in atTop,
      (N:ℝ) = 0 → F N (D N) = 0 from ?_)).mpr
  · have hroot : Tendsto (fun N : ℕ =>
        Real.sqrt ((1 + Real.log (1 + |(D N:ℝ)|)) / Real.log N)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp (offset_ratio_tendsto_zero D hD)
    have hupper : Tendsto (fun N : ℕ => C *
        (Real.sqrt ((1 + Real.log (1 + |(D N:ℝ)|)) / Real.log N) +
          Real.sqrt N / N)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using
        (hroot.add sqrt_nat_ratio_tendsto_zero).const_mul C
    apply squeeze_zero' ?_ ?_ hupper
    · filter_upwards with N
      exact div_nonneg (hF N (D N)) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop (16:ℕ)] with N hN
      have hN0 : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      have hh := div_le_div_of_nonneg_right (hb N hN (D N)) (Nat.cast_nonneg N : (0:ℝ)≤N)
      calc
        F N (D N) / N ≤ (C * ((N:ℝ) *
            Real.sqrt ((1 + Real.log (1 + |(D N:ℝ)|)) / Real.log N) + Real.sqrt N)) / N := hh
        _ = C * (Real.sqrt ((1 + Real.log (1 + |(D N:ℝ)|)) / Real.log N) +
            Real.sqrt N / N) := by field_simp [hN0]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN hn
    have : (0:ℝ) < N := by exact_mod_cast hN
    exact (ne_of_gt this hn).elim

end Collatz.ShortcutPair.AsymptoticTransfer
