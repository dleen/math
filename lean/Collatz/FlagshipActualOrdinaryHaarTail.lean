import Collatz.FlagshipActualOrdinaryEndpoint

/-!
# Exact actual ordinary Haar survival coefficient

The finite balanced-absorption dictionary gives the literal first ordinary
meeting at its completed grid minus one. Deterministic endpoints and the
unconditional Haar parity-prefix concentration bound yield perturbed upper
and lower coefficients. Floors, ceilings, the literal minus-one correction
and all variance errors are retained. Removing a positive perturbation gives
`kappa * sqrt(3/2)` for the actual ordinary survival event. No stopped IID,
substitute observable, or infinite-clock identity is assumed.
-/

namespace Collatz.FlagshipActualHaarTail
noncomputable section
open Set MeasureTheory Filter Function
open Collatz.ShortcutPair
open scoped Topology Classical ENNReal

local instance ordinaryTailMeasurableZ2 : MeasurableSpace (PadicInt 2) := borel (PadicInt 2)
local instance ordinaryTailBorelZ2 : BorelSpace (PadicInt 2) := ⟨rfl⟩

/-- Upper deterministic endpoint. -/
def ordinaryUpperEndpoint (c t : ℝ) : ℕ := Nat.floor (t / c)
/-- Lower endpoint; the unit pays the literal first-clock minus-one shift. -/
def ordinaryLowerEndpoint (c t : ℝ) : ℕ := Nat.ceil ((t + 1) / c)

theorem ordinaryUpperEndpoint_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (ordinaryUpperEndpoint c) atTop atTop := by
  unfold ordinaryUpperEndpoint
  simpa only [Function.comp_def, id_eq] using
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hc)

theorem ordinaryLowerEndpoint_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (ordinaryLowerEndpoint c) atTop atTop := by
  unfold ordinaryLowerEndpoint
  simpa only [Function.comp_def, id_eq] using
    tendsto_nat_ceil_atTop.comp
      ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).atTop_div_const hc)

theorem ordinaryUpperEndpoint_div_t_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => (ordinaryUpperEndpoint c t : ℝ) / t) atTop (𝓝 (1 / c)) := by
  have harg : Tendsto (fun t : ℝ => t / c) atTop atTop := tendsto_id.atTop_div_const hc
  have hfloor : Tendsto (fun t : ℝ => (Nat.floor (t / c) : ℝ) / (t / c)) atTop (𝓝 1) := by
    simpa only [Function.comp_def] using (tendsto_nat_floor_div_atTop (R := ℝ)).comp harg
  have h := hfloor.div_const c
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [ordinaryUpperEndpoint]
  field_simp [hc.ne', ht.ne']

theorem ordinaryLowerEndpoint_div_t_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => (ordinaryLowerEndpoint c t : ℝ) / t) atTop (𝓝 (1 / c)) := by
  have harg : Tendsto (fun t : ℝ => (t + 1) / c) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).atTop_div_const hc
  have hceil : Tendsto (fun t : ℝ => (Nat.ceil ((t + 1) / c) : ℝ) / ((t + 1) / c))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def] using (tendsto_nat_ceil_div_atTop (R := ℝ)).comp harg
  have hshift : Tendsto (fun t : ℝ => (t + 1) / t) atTop (𝓝 1) := by
    have h : Tendsto (fun t : ℝ => t⁻¹ + 1) atTop (𝓝 1) := by
      simpa only [zero_add] using
        (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).add_const 1
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [ht.ne']
    ring
  have h : Tendsto (fun t : ℝ =>
      ((Nat.ceil ((t + 1) / c) : ℝ) / ((t + 1) / c) / c) * ((t + 1) / t))
      atTop (𝓝 (1 / c)) := by
    simpa only [mul_one] using (hceil.div_const c).mul hshift
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have htone : t + 1 ≠ 0 := by linarith
  dsimp only [ordinaryLowerEndpoint]
  field_simp [hc.ne', ht.ne', htone]

theorem t_div_ordinaryUpperEndpoint_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t / (ordinaryUpperEndpoint c t : ℝ)) atTop (𝓝 c) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).div
    (ordinaryUpperEndpoint_div_t_tendsto hc) (one_div_ne_zero hc.ne')
  change Tendsto (fun t : ℝ => 1 / ((ordinaryUpperEndpoint c t : ℝ) / t)) atTop (𝓝 (1 / (1 / c))) at h
  simpa only [one_div, inv_div, inv_inv] using h

theorem t_div_ordinaryLowerEndpoint_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t / (ordinaryLowerEndpoint c t : ℝ)) atTop (𝓝 c) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).div
    (ordinaryLowerEndpoint_div_t_tendsto hc) (one_div_ne_zero hc.ne')
  change Tendsto (fun t : ℝ => 1 / ((ordinaryLowerEndpoint c t : ℝ) / t)) atTop (𝓝 (1 / (1 / c))) at h
  simpa only [one_div, inv_div, inv_inv] using h

/-- Existing actual balanced tail along a diverging endpoint with a proved time ratio.
The ratio premise is discharged at both literal endpoints below. -/
theorem actual_balanced_tail_at_endpoint
    (n : ℝ → ℕ) (hn : Tendsto n atTop atTop) {c : ℝ}
    (hscale : Tendsto (fun t : ℝ => t / (n t : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => Real.sqrt t * haar.real (actualSurvival (n t : ℝ)))
      atTop (𝓝 (kappa * Real.sqrt c)) := by
  have hactual : Tendsto (fun s : ℝ => Real.sqrt s * haar.real (actualSurvival s))
      atTop (𝓝 kappa) := actual_tail_and_mean.2.2.2
  have htail : Tendsto (fun t : ℝ => Real.sqrt (n t : ℝ) * haar.real (actualSurvival (n t : ℝ)))
      atTop (𝓝 kappa) := by
    simpa only [Function.comp_def] using hactual.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hroot : Tendsto (fun t : ℝ => Real.sqrt (t / (n t : ℝ)))
      atTop (𝓝 (Real.sqrt c)) := by
    simpa only [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hscale
  have hproduct := htail.mul hroot
  apply hproduct.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ), hn.eventually_gt_atTop 0] with t ht hnt
  have hnreal : 0 < (n t : ℝ) := by exact_mod_cast hnt
  have hsqrt : Real.sqrt (n t : ℝ) ≠ 0 := (Real.sqrt_pos.2 hnreal).ne'
  rw [Real.sqrt_div ht (n t : ℝ)]
  field_simp [hsqrt]

/-- Unconditional deterministic-prefix variance error is negligible at square-root scale. -/
theorem endpoint_variance_payment_scaled_tendsto_zero
    (n : ℝ → ℕ) (hn : Tendsto n atTop atTop) {c δ : ℝ} (hδ : 0 < δ)
    (hscale : Tendsto (fun t : ℝ => t / (n t : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => Real.sqrt t * (1 / (4 * δ ^ 2 * (n t : ℝ)))) atTop (𝓝 0) := by
  have hroot : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0)).comp
        Real.tendsto_sqrt_atTop
  have hproduct : Tendsto (fun t : ℝ =>
      (1 / (4 * δ ^ 2)) * (t / (n t : ℝ)) * (Real.sqrt t)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using (hscale.mul hroot).const_mul (1 / (4 * δ ^ 2))
  apply hproduct.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hn.eventually_gt_atTop 0] with t ht hnt
  have hnreal : 0 < (n t : ℝ) := by exact_mod_cast hnt
  have hsqrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hrootIdentity : Real.sqrt t = t / Real.sqrt t :=
    (eq_div_iff hsqrt).mpr (Real.mul_self_sqrt ht.le)
  have heq : Real.sqrt t * (1 / (4 * δ ^ 2 * (n t : ℝ))) =
      (1 / (4 * δ ^ 2)) * (t / (n t : ℝ)) * (Real.sqrt t)⁻¹ := by
    calc
      _ = (t / Real.sqrt t) * (1 / (4 * δ ^ 2 * (n t : ℝ))) :=
        congrArg (fun z : ℝ => z * (1 / (4 * δ ^ 2 * (n t : ℝ)))) hrootIdentity
      _ = _ := by
        field_simp [hδ.ne', hnreal.ne', hsqrt]
  exact heq.symm

/-- Perturbed upper coefficient for the literal ordinary survival event. -/
theorem actual_ordinary_tail_eventually_lt {δ b : ℝ}
    (hδ : 0 < δ) (hb : kappa * Real.sqrt (3 / 2 + δ) < b) :
    ∀ᶠ t : ℝ in atTop, Real.sqrt t * haar.real (actualOrdinarySurvival t) < b := by
  let c : ℝ := 3 / 2 + δ
  let n : ℝ → ℕ := ordinaryUpperEndpoint c
  have hc : 0 < c := by dsimp [c]; linarith
  have hn : Tendsto n atTop atTop := ordinaryUpperEndpoint_tendsto_atTop hc
  have hscale : Tendsto (fun t : ℝ => t / (n t : ℝ)) atTop (𝓝 c) :=
    t_div_ordinaryUpperEndpoint_tendsto hc
  have htail := actual_balanced_tail_at_endpoint n hn hscale
  have herror := endpoint_variance_payment_scaled_tendsto_zero n hn hδ hscale
  have hsum : Tendsto (fun t : ℝ => Real.sqrt t * haar.real (actualSurvival (n t : ℝ)) +
      Real.sqrt t * (1 / (4 * δ ^ 2 * (n t : ℝ)))) atTop (𝓝 (kappa * Real.sqrt c)) := by
    simpa only [add_zero] using htail.add herror
  have hlimit := hsum.eventually_lt_const hb
  filter_upwards [hlimit, hn.eventually_gt_atTop 0, eventually_ge_atTop (0 : ℝ)] with t ht hnt htzero
  have hfloor : (n t : ℝ) ≤ t / c := Nat.floor_le (div_nonneg htzero hc.le)
  have hproduct : c * (n t : ℝ) ≤ t := by
    have h := (le_div_iff₀ hc).mp hfloor
    nlinarith
  have hdeadline : (3 / 2 + δ) * (n t : ℝ) - 1 ≤ t := by
    change c * (n t : ℝ) - 1 ≤ t
    linarith
  have hprob := actualOrdinarySurvival_probability_endpoint_upper hδ hnt hdeadline
  have hscaled := mul_le_mul_of_nonneg_left hprob (Real.sqrt_nonneg t)
  have hbound : Real.sqrt t * haar.real (actualOrdinarySurvival t) ≤
      Real.sqrt t * haar.real (actualSurvival (n t : ℝ)) +
        Real.sqrt t * (1 / (4 * δ ^ 2 * (n t : ℝ))) := by
    simpa only [mul_add] using hscaled
  exact hbound.trans_lt ht

/-- Perturbed lower coefficient, retaining the first-clock minus-one deadline. -/
theorem actual_ordinary_tail_eventually_gt {δ b : ℝ}
    (hδ : 0 < δ) (hδsmall : δ < 1 / 2) (hb : b < kappa * Real.sqrt (3 / 2 - δ)) :
    ∀ᶠ t : ℝ in atTop, b < Real.sqrt t * haar.real (actualOrdinarySurvival t) := by
  let c : ℝ := 3 / 2 - δ
  let n : ℝ → ℕ := ordinaryLowerEndpoint c
  have hc : 0 < c := by dsimp [c]; linarith
  have hn : Tendsto n atTop atTop := ordinaryLowerEndpoint_tendsto_atTop hc
  have hscale : Tendsto (fun t : ℝ => t / (n t : ℝ)) atTop (𝓝 c) :=
    t_div_ordinaryLowerEndpoint_tendsto hc
  have htail := actual_balanced_tail_at_endpoint n hn hscale
  have herror := endpoint_variance_payment_scaled_tendsto_zero n hn hδ hscale
  have hdiff : Tendsto (fun t : ℝ => Real.sqrt t * haar.real (actualSurvival (n t : ℝ)) -
      Real.sqrt t * (1 / (4 * δ ^ 2 * (n t : ℝ)))) atTop (𝓝 (kappa * Real.sqrt c)) := by
    simpa only [sub_zero] using htail.sub herror
  have hlimit := hdiff.eventually_const_lt hb
  filter_upwards [hlimit, hn.eventually_gt_atTop 0] with t ht hnt
  have hceil : (t + 1) / c ≤ (n t : ℝ) := Nat.le_ceil _
  have hproduct : t + 1 ≤ c * (n t : ℝ) := by
    have h := (div_le_iff₀ hc).mp hceil
    nlinarith
  have hdeadline : t ≤ (3 / 2 - δ) * (n t : ℝ) - 1 := by
    change t ≤ c * (n t : ℝ) - 1
    linarith
  have hprob := actualOrdinarySurvival_probability_endpoint_lower hδ hnt hdeadline
  have hscaled := mul_le_mul_of_nonneg_left hprob (Real.sqrt_nonneg t)
  have hbound : Real.sqrt t * haar.real (actualSurvival (n t : ℝ)) -
      Real.sqrt t * (1 / (4 * δ ^ 2 * (n t : ℝ))) ≤
        Real.sqrt t * haar.real (actualOrdinarySurvival t) := by
    rw [mul_add] at hscaled
    linarith
  exact ht.trans_le hbound

/-- Concrete positive perturbations for the final squeeze. -/
def ordinaryTailPerturbation (j : ℕ) : ℝ := 1 / ((j + 3 : ℕ) : ℝ)

theorem ordinaryTailPerturbation_pos (j : ℕ) : 0 < ordinaryTailPerturbation j := by
  unfold ordinaryTailPerturbation
  positivity

theorem ordinaryTailPerturbation_lt_half (j : ℕ) : ordinaryTailPerturbation j < 1 / 2 := by
  have hden : (3 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ j + 3 by omega)
  unfold ordinaryTailPerturbation
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < ((j + 3 : ℕ) : ℝ))).mpr
  linarith

theorem ordinaryTailPerturbation_tendsto_zero : Tendsto ordinaryTailPerturbation atTop (𝓝 0) := by
  unfold ordinaryTailPerturbation
  simpa only [Function.comp_def] using
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 3)

/-- Exact literal ordinary coefficient, with all probabilistic and time-change inputs discharged. -/
theorem actual_ordinary_haar_survival_tail :
    Tendsto (fun t : ℝ => Real.sqrt t * haar.real (actualOrdinarySurvival t))
      atTop (𝓝 (kappa * Real.sqrt (3 / 2))) := by
  have hplus : Tendsto (fun j : ℕ => (3 / 2 : ℝ) + ordinaryTailPerturbation j)
      atTop (𝓝 (3 / 2 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (3 / 2 : ℝ)) atTop (𝓝 (3 / 2 : ℝ))).add
        ordinaryTailPerturbation_tendsto_zero
  have hminus : Tendsto (fun j : ℕ => (3 / 2 : ℝ) - ordinaryTailPerturbation j)
      atTop (𝓝 (3 / 2 : ℝ)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (3 / 2 : ℝ)) atTop (𝓝 (3 / 2 : ℝ))).sub
        ordinaryTailPerturbation_tendsto_zero
  have hupper : Tendsto (fun j : ℕ => kappa * Real.sqrt (3 / 2 + ordinaryTailPerturbation j))
      atTop (𝓝 (kappa * Real.sqrt (3 / 2))) := by
    simpa only [Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hplus).const_mul kappa
  have hlower : Tendsto (fun j : ℕ => kappa * Real.sqrt (3 / 2 - ordinaryTailPerturbation j))
      atTop (𝓝 (kappa * Real.sqrt (3 / 2))) := by
    simpa only [Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hminus).const_mul kappa
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨j, hj⟩ := (hlower.eventually_const_lt hb).exists
    exact actual_ordinary_tail_eventually_gt
      (ordinaryTailPerturbation_pos j) (ordinaryTailPerturbation_lt_half j) hj
  · intro b hb
    obtain ⟨j, hj⟩ := (hupper.eventually_lt_const hb).exists
    exact actual_ordinary_tail_eventually_lt (ordinaryTailPerturbation_pos j) hj

/-- Positive exact coefficient from the established literal balanced coefficient. -/
theorem ordinary_haar_coefficient_pos : 0 < kappa * Real.sqrt (3 / 2) :=
  mul_pos kappa_pos (Real.sqrt_pos.2 (by norm_num))

end
end Collatz.FlagshipActualHaarTail
