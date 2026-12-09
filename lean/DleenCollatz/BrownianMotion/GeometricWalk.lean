import DleenCollatz.BrownianMotion.Core
import DleenCollatz.BrownianMotion.TargetLaw
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Normed

/-! The idealized Syracuse random walk: positive geometric valuations of
parameter `1/2`, their exact first two moments, and the functional CLT. -/
namespace Collatz.BrownianMotion
open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.DonskerWanted
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section

def halfParameter : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
def geometricFailures : Measure ℕ := geometricMeasure halfParameter
instance : IsProbabilityMeasure geometricFailures := by unfold geometricFailures; infer_instance

private theorem half_ne_zero : halfParameter ≠ 0 := by
  intro h
  have hh := congrArg (fun x : unitInterval => (x : ℝ)) h
  norm_num [halfParameter] at hh

private theorem first_series : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k * (1 / 2) * k) 1 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).mul_right (1 / 2)
  norm_num at h
  convert h using 1
  funext k
  ring

private theorem second_series : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k * (1 / 2) * (k : ℝ) ^ 2) 3 := by
  have h := (hasSum_sq_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).mul_right (1 / 2)
  norm_num at h
  convert h using 1
  funext k
  ring

theorem geometric_mean : (∫ k, (k : ℝ) ∂geometricFailures) = 1 := by
  rw [geometricFailures, integral_geometricMeasure half_ne_zero]
  convert first_series.tsum_eq using 1; norm_num [halfParameter, smul_eq_mul]

theorem geometric_second_moment : (∫ k, (k : ℝ) ^ 2 ∂geometricFailures) = 3 := by
  rw [geometricFailures, integral_geometricMeasure half_ne_zero]
  convert second_series.tsum_eq using 1; norm_num [halfParameter, smul_eq_mul]

theorem geometric_memLp : MemLp (fun k : ℕ => (k : ℝ)) 2 geometricFailures := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  rw [geometricFailures, integrable_geometricMeasure_iff half_ne_zero]
  convert second_series.summable using 1
  norm_num [halfParameter, Real.norm_eq_abs, abs_sq]

theorem geometric_variance : Var[(fun k : ℕ => (k : ℝ)); geometricFailures] = 2 := by
  rw [variance_eq_sub geometric_memLp, geometric_mean]
  change (∫ k, (k : ℝ) ^ 2 ∂geometricFailures) - 1 ^ 2 = 2
  rw [geometric_second_moment]
  norm_num

theorem geometric_singleton (k : ℕ) :
    geometricFailures.real {k} = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [geometricFailures, geometricMeasure_real_singleton half_ne_zero]
  norm_num [halfParameter, pow_succ]

/-- `k+1` is the positive valuation; its mean is two. -/
def standardizedValuation (k : ℕ) : ℝ := ((k : ℝ) - 1) / Real.sqrt 2

/-- Actual logarithmic walk increment associated to a positive valuation. -/
def syracuseIncrement (k : ℕ) : ℝ := ((k : ℝ) + 1) * Real.log 2 - Real.log 3

theorem syracuse_increment_mean : (∫ k, syracuseIncrement k ∂geometricFailures) = d := by
  unfold syracuseIncrement
  have hk : Integrable (fun k : ℕ => (k : ℝ)) geometricFailures := geometric_memLp.integrable (by norm_num)
  have hplus : Integrable (fun k : ℕ => (k : ℝ) + 1) geometricFailures := hk.add (integrable_const 1)
  rw [integral_sub (hplus.mul_const _) (integrable_const _), integral_mul_const,
    integral_add hk (integrable_const 1), geometric_mean]
  simp only [integral_const, probReal_univ, one_smul]
  rw [d_eq]
  ring

theorem syracuse_increment_variance :
    Var[syracuseIncrement; geometricFailures] = 2 * (Real.log 2) ^ 2 := by
  unfold syracuseIncrement
  rw [variance_sub_const (by fun_prop), variance_mul_const,
    variance_add_const (by fun_prop), geometric_variance]

theorem increment_standardization (k : ℕ) :
    (syracuseIncrement k - d) / (Real.sqrt 2 * Real.log 2) = standardizedValuation k := by
  rw [syracuseIncrement, d_eq, standardizedValuation]
  field_simp [log_two_pos.ne']
  ring

theorem standardized_memLp : MemLp standardizedValuation 2 geometricFailures := by
  change MemLp (fun k : ℕ => ((k : ℝ) - 1) / Real.sqrt 2) 2 geometricFailures
  simpa only [div_eq_mul_inv, Pi.sub_apply] using
    (geometric_memLp.sub (memLp_const 1)).mul_const (Real.sqrt 2)⁻¹

theorem standardized_mean : (∫ k, standardizedValuation k ∂geometricFailures) = 0 := by
  unfold standardizedValuation
  rw [integral_div, integral_sub (geometric_memLp.integrable (by norm_num)) (integrable_const 1),
    geometric_mean]
  simp

theorem standardized_variance : Var[standardizedValuation; geometricFailures] = 1 := by
  unfold standardizedValuation
  simp_rw [div_eq_mul_inv]
  rw [variance_mul_const, variance_sub_const (by fun_prop), geometric_variance]
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Canonical independent positive-geometric tape (stored as failures). -/
def geometricTape : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ => geometricFailures)
instance : IsProbabilityMeasure geometricTape := by unfold geometricTape; infer_instance

def geometricNoise (i : ℕ) (ω : ℕ → ℕ) : ℝ := standardizedValuation (ω i)

theorem geometricNoise_law (i : ℕ) :
    HasLaw (geometricNoise i) (geometricFailures.map standardizedValuation) geometricTape := by
  exact (hasLaw_map (show AEMeasurable standardizedValuation geometricFailures by fun_prop)).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => geometricFailures) i).hasLaw

theorem geometricNoise_independent : iIndepFun geometricNoise geometricTape :=
  iIndepFun_infinitePi (fun _ => (show Measurable standardizedValuation by fun_prop))

/-- Functional CLT for i.i.d. geometric Syracuse increments, after the exact
centering by `d` and scaling by `sqrt(2) log(2)` proved above. -/
theorem geometric_syracuse_donsker
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∃ Y : Ω → C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ᵐ ω ∂P, ∀ t, Y ω t = B (iccToNNReal t) ω) ∧
      TendstoInDistribution (fun n ω => donskerProcess n geometricNoise ω) atTop Y
        (fun _ => geometricTape) P := by
  have hlaw : HasLaw (geometricNoise 0) (geometricFailures.map standardizedValuation) geometricTape :=
    geometricNoise_law 0
  have hid : IdentDistrib (geometricNoise 0) standardizedValuation geometricTape geometricFailures :=
    hlaw.identDistrib (hasLaw_map (by fun_prop))
  apply iid_invariance_principle geometricTape P geometricNoise (fun _ => by unfold geometricNoise; fun_prop)
    geometricNoise_independent (fun i => (geometricNoise_law i).identDistrib hlaw)
  · exact hid.memLp_iff.2 standardized_memLp
  · exact hid.integral_eq.trans standardized_mean
  · exact hid.variance_eq.trans standardized_variance
  · exact hB

end
end Collatz.BrownianMotion
