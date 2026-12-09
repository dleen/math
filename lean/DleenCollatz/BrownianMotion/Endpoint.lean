import DleenCollatz.BrownianMotion.Core
import DleenCollatz.BrownianMotion.Density
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Endpoint consequences of a Gaussian law. The Gaussian endpoint law of
arithmetic Collatz trajectories is an explicit input, not a theorem asserted
by this file. The moving-threshold squeeze, including every little-o shift,
is proved here. -/
namespace Collatz.BrownianMotion
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

/-- Standard normal distribution function, in its symmetric integral form. -/
def Phi (t : ℝ) : ℝ := 1 / 2 + ∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x

theorem Phi_zero : Phi 0 = 1 / 2 := by simp [Phi]

theorem Phi_continuous : Continuous Phi := by
  apply continuous_const.add
  exact intervalIntegral.continuous_primitive
    (fun _ _ => (integrable_gaussianPDFReal 0 1).intervalIntegrable) 0

theorem gaussian_zero_half : (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hs : gaussianReal 0 1 (Set.Iic (0 : ℝ)) = gaussianReal 0 1 (Set.Ici (0 : ℝ)) := by
    calc
      _ = ((gaussianReal 0 1).map (fun x : ℝ => -x)) (Set.Iic 0) := by rw [hneg]
      _ = _ := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
        congr 1
        ext x
        simp
  have hi := congrArg ENNReal.toReal (measure_congr
    (Ioi_ae_eq_Ici (μ := gaussianReal 0 1) (a := (0 : ℝ))))
  have hc := measureReal_add_measureReal_compl (μ := gaussianReal 0 1) (s := Set.Iic (0 : ℝ)) measurableSet_Iic
  have hsreal := congrArg ENNReal.toReal hs
  change (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) = (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) at hi
  change (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) = (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) at hsreal
  simp only [Set.compl_Iic, probReal_univ] at hc
  linarith

theorem Phi_eq_gaussian_mass (t : ℝ) : Phi t = (gaussianReal 0 1).real (Set.Iic t) := by
  have hm (u : ℝ) : (gaussianReal 0 1).real (Set.Iic u) =
      ∫ x in Set.Iic u, gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num)]
    exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      (fun x _ => gaussianPDFReal_nonneg 0 1 x))
  have h := intervalIntegral.integral_Iic_sub_Iic
    ((integrable_gaussianPDFReal 0 1).integrableOn (s := Set.Iic (0 : ℝ)))
    ((integrable_gaussianPDFReal 0 1).integrableOn (s := Set.Iic t))
  rw [← hm t, ← hm 0, gaussian_zero_half] at h
  unfold Phi
  linarith

theorem Phi_eq_gaussian_cdf (t : ℝ) : Phi t = cdf (gaussianReal 0 1) t := by
  rw [cdf_eq_real, Phi_eq_gaussian_mass]

/-- Gaussian endpoint input, in natural density and on the actual capped clock. -/
structure EndpointGaussianInput : Prop where
  cdf : ∀ t : ℝ, HasDensity {n | ZHat n 1 ≤ t} (Phi t)

private def eta (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
private theorem eta_pos (k : ℕ) : 0 < eta k := by unfold eta; positivity
private theorem eta_tendsto : Tendsto eta atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- A moving threshold tending to zero captures exactly half the endpoint law. -/
theorem endpoint_half_density (law : EndpointGaussianInput) (v : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 0)) : HasDensity {n | v n ≤ ZHat n 1} (1 / 2) := by
  have hlo (k : ℕ) : HasDensity {n | eta k < ZHat n 1} (1 - Phi (eta k)) := by
    simpa only [Set.compl_ofPred, not_le] using density_compl (law.cdf (eta k))
  have hhi (k : ℕ) : HasDensity {n | -eta k < ZHat n 1} (1 - Phi (-eta k)) := by
    simpa only [Set.compl_ofPred, not_le] using density_compl (law.cdf (-eta k))
  apply density_of_eventual_sandwich _ _ _ _ _ (1 / 2) hlo hhi
  · convert (tendsto_const_nhds (x := (1 : ℝ))).sub
      (Phi_continuous.continuousAt.tendsto.comp eta_tendsto) using 1 <;> norm_num [Phi_zero, Function.comp_def]
  · convert (tendsto_const_nhds (x := (1 : ℝ))).sub
      (Phi_continuous.continuousAt.tendsto.comp eta_tendsto.neg) using 1 <;> norm_num [Phi_zero, Function.comp_def]
  · intro k
    filter_upwards [(tendsto_order.1 hv).2 (eta k) (eta_pos k)] with n hn
    intro hz
    exact hn.le.trans hz.le
  · intro k
    filter_upwards [(tendsto_order.1 hv).1 (-eta k) (by linarith [eta_pos k])] with n hn
    intro hz
    exact hn.trans_le hz

/-- `cor:min`: the total shortcut time to the attained minimum has half density
above its mean plus every `o(sqrt(log n))` perturbation, given its endpoint law. -/
theorem time_to_minimum_half_density (law : EndpointGaussianInput) (r : ℕ → ℝ)
    (hr : Asymptotics.IsLittleO atTop r (fun n => Real.sqrt (Real.log n))) :
    HasDensity {n | mu * Real.log n + r n ≤ (tauStar n : ℝ)} (1 / 2) := by
  let v : ℕ → ℝ := fun n => r n / (sigma * Real.sqrt (Real.log n))
  have hv : Tendsto v atTop (𝓝 0) := by
    have h := hr.tendsto_div_nhds_zero.div_const sigma
    simpa only [v, div_div, mul_comm, zero_div] using h
  have hd := endpoint_half_density law v hv
  have heq : ∀ᶠ (n : ℕ) in atTop,
      (mu * Real.log n + r n ≤ (tauStar n : ℝ)) ↔ v n ≤ ZHat n 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hden : 0 < sigma * Real.sqrt (Real.log n) :=
      mul_pos sigma_pos (Real.sqrt_pos.mpr (Real.log_pos hnreal))
    rw [ZHat_one (by omega)]
    dsimp [v]
    rw [div_le_div_iff_of_pos_right hden]
    constructor <;> intro h <;> linarith
  exact density_congr_eventually hd (heq.mono (fun _ hn => hn.symm))

/-- Gaussian endpoint laws transfer to any clock with a vanishing normalized
error on the set under consideration. -/
theorem gaussian_clock_transfer {A : Set ℕ} {a : ℝ} {X Y ε : ℕ → ℝ}
    (hX : ∀ t, HasDensity {n | n ∈ A ∧ X n ≤ t} (a * Phi t))
    (hε : Tendsto ε atTop (𝓝 0)) (hXY : ∀ n ∈ A, |Y n - X n| ≤ ε n) (t : ℝ) :
    HasDensity {n | n ∈ A ∧ Y n ≤ t} (a * Phi t) := by
  apply density_of_eventual_sandwich _
    (fun k => {n | n ∈ A ∧ X n ≤ t - eta k})
    (fun k => {n | n ∈ A ∧ X n ≤ t + eta k})
    (fun k => a * Phi (t - eta k)) (fun k => a * Phi (t + eta k)) (a * Phi t)
    (fun k => hX _) (fun k => hX _)
  · exact tendsto_const_nhds.mul (Phi_continuous.continuousAt.tendsto.comp
      (by simpa using (tendsto_const_nhds (x := t)).sub eta_tendsto))
  · exact tendsto_const_nhds.mul (Phi_continuous.continuousAt.tendsto.comp
      (by simpa using (tendsto_const_nhds (x := t)).add eta_tendsto))
  · intro k
    filter_upwards [(tendsto_order.1 hε).2 (eta k) (eta_pos k)] with n hn
    rintro ⟨hA, h⟩
    exact ⟨hA, by have hh := (abs_le.1 (hXY n hA)).2; linarith⟩
  · intro k
    filter_upwards [(tendsto_order.1 hε).2 (eta k) (eta_pos k)] with n hn
    rintro ⟨hA, h⟩
    exact ⟨hA, by have hh := (abs_le.1 (hXY n hA)).1; linarith⟩

end
end Collatz.BrownianMotion
