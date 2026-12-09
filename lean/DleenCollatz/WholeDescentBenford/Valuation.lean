import DleenCollatz.WholeDescentBenford.Syracuse
import DleenCollatz.WholeDescentBenford.Transfer

/-!
# Paper 23: the geometric product law and valuation-block tests

The law below is genuinely `Geom(1/2)` on positive integers, not the zero-based
geometric law. The whole-descent convergence theorem proved here is conditional
on centered-window convergence and a negligible empty-sample event. Deriving
these inputs from the coupled geometric prefix and the interlaced Doob bound is
not yet formalized in this module.
-/

namespace Collatz.WholeDescentBenford

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical

noncomputable def halfProbability : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Positive geometric waiting time: `a ≥ 1` has mass `2⁻ᵃ`. -/
noncomputable def positiveGeometric : Measure ℕ :=
  (geometricMeasure halfProbability).map Nat.succ

instance : IsProbabilityMeasure positiveGeometric := by
  unfold positiveGeometric
  infer_instance

theorem positiveGeometric_singleton_succ (a : ℕ) :
    positiveGeometric.real {a + 1} = 1 / (2 : ℝ) ^ (a + 1) := by
  have hpre : Nat.succ ⁻¹' ({a + 1} : Set ℕ) = {a} := by ext n; simp
  have hm : positiveGeometric {a + 1} = geometricMeasure halfProbability {a} := by
    rw [positiveGeometric, Measure.map_apply (by fun_prop) (measurableSet_singleton _), hpre]
  rw [measureReal_def, hm]
  change (geometricMeasure halfProbability).real {a} = _
  have hhalf : halfProbability ≠ 0 := by
    intro h
    have hval := congrArg (fun p : unitInterval => (p : ℝ)) h
    norm_num [halfProbability] at hval
  rw [geometricMeasure_real_singleton hhalf]
  change (1 - (1 / 2 : ℝ)) ^ a * (1 / 2) = 1 / (2 : ℝ) ^ (a + 1)
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_succ, div_pow, one_pow]

theorem positiveGeometric_singleton_zero : positiveGeometric {0} = 0 := by
  rw [positiveGeometric, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext n; simp
  rw [hpre, measure_empty]

noncomputable def geometricBlockLaw (j : ℕ) : Measure (Fin j → ℕ) :=
  Measure.pi (fun _ => positiveGeometric)

instance (j : ℕ) : IsProbabilityMeasure (geometricBlockLaw j) := by
  unfold geometricBlockLaw
  infer_instance

/-- A representative of a square-integrable block test. All atoms in the positive
support have positive mass, so the paper's averages may evaluate this representative. -/
structure GeometricBlockTest (j : ℕ) where
  value : (Fin j → ℕ) → ℝ
  square_integrable : MemLp value 2 (geometricBlockLaw j)

noncomputable def GeometricBlockTest.mean {j : ℕ} (f : GeometricBlockTest j) : ℝ :=
  ∫ a, f.value a ∂geometricBlockLaw j

noncomputable def centeredValuationAverage {j : ℕ} (f : GeometricBlockTest j) (n : ℕ) : ℝ :=
  (∑ i ∈ range (syracuseStop n), (f.value (valuationBlock j n i) - f.mean)) / syracuseStop n

noncomputable def emptyValuationIndicator (n : ℕ) : ℝ := if syracuseStop n = 0 then 1 else 0

/-- Exact correction for the zero-average convention on empty samples. -/
theorem valuation_centering_identity {j : ℕ} (f : GeometricBlockTest j) (n : ℕ) :
    valuationAverage j f.value n - f.mean =
      centeredValuationAverage f n - f.mean * emptyValuationIndicator n := by
  by_cases hn : syracuseStop n = 0
  · simp [valuationAverage, centeredValuationAverage, emptyValuationIndicator, hn]
  · have hnr : (syracuseStop n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [valuationAverage, centeredValuationAverage, emptyValuationIndicator,
      ite_eq_right hn, mul_zero, sub_zero, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul]
    field_simp

/-- Theorem `thm:valuation` after the two probabilistic obligations are supplied. -/
theorem valuation_ergodicity_of_centered_controls {j : ℕ} (f : GeometricBlockTest j)
    (hcenter : Vanishes naturalSource (fun _ n => centeredValuationAverage f n))
    (hempty : Vanishes naturalSource (fun _ n => emptyValuationIndicator n)) :
    ConvergesInDensity (valuationAverage j f.value) f.mean := by
  have h := hcenter.add (hempty.const_mul (-f.mean))
  intro ε hε
  convert h ε hε using 1
  funext X
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  rw [valuation_centering_identity]
  simp only [neg_mul, sub_eq_add_neg]

/-- Whole-descent valuation convergence from the structured stopped-window
estimates, with the empty-sample correction kept explicit. -/
theorem valuation_ergodicity_of_window_estimates {j : ℕ} (f : GeometricBlockTest j)
    (hwindow : StoppedWindowEstimates naturalSource
      (fun n => ∑ i ∈ range (syracuseStop n), (f.value (valuationBlock j n i) - f.mean))
      (fun n => (syracuseStop n : ℝ)))
    (hempty : Vanishes naturalSource (fun _ n => emptyValuationIndicator n)) :
    ConvergesInDensity (valuationAverage j f.value) f.mean :=
  valuation_ergodicity_of_centered_controls f hwindow.vanishes hempty

/-- The bounded-bottom hypothesis is automatic for every finite-valued test,
even when the test is unbounded on the full block space. -/
theorem finite_bottom_bound (A : ℕ → ℝ) (R : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ≤ R, |A u| ≤ M := by
  refine ⟨∑ u ∈ range (R + 1), |A u|, sum_nonneg (by intros; positivity), ?_⟩
  intro u hu
  exact single_le_sum (fun i _ => abs_nonneg (A i)) (mem_range.mpr (by omega))

/-- The actual centered block sum has a bounded bottom for every fixed cutoff. -/
theorem valuation_bottom_bound {j : ℕ} (f : GeometricBlockTest j) (R : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ≤ R,
      |∑ i ∈ range (syracuseStop u), (f.value (valuationBlock j u i) - f.mean)| ≤ M :=
  finite_bottom_bound _ R

end Collatz.WholeDescentBenford
