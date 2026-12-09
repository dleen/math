import DleenCollatz.TerminalResidueCantor.Power
import DleenCollatz.TerminalResidueCantor.Genericity

/-!
# Paper 19: positive-cell and root-support synthesis

The analytic producers are a sigma-finite critical carrier and domination by
the upper gauge. These are explicit structured hypotheses, not constructed
terminal laws. The theorems derive singular continuity, positive-mass dimension
one, folded transcendence, and, with the tree comparison, closed-support Cantor
geometry from those producers.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Collatz.TerminalResidueCantor

structure CellGaugeInput (μ : Measure ℝ) where
  carrier : ℕ → Set ℝ
  measurable : ∀ n, MeasurableSet (carrier n)
  finite_gauge : ∀ n, criticalHausdorff (carrier n) ≠ ∞
  full_mass : μ (⋃ n, carrier n)ᶜ = 0
  upper_domination : μ ≪ upperGaugeHausdorff

theorem cell_singular_of_gauge {μ : Measure ℝ} (input : CellGaugeInput μ) : μ ⟂ₘ volume :=
  singular_of_critical_carrier μ input.carrier input.measurable input.finite_gauge input.full_mass

theorem cell_atomless_of_gauge {μ : Measure ℝ} (input : CellGaugeInput μ) :
    NullSingletonClass μ := by
  have hac := input.upper_domination.trans
    (upperGaugeHausdorff_ac_power (s := 1 / 2) (by norm_num) (by norm_num))
  let : NullSingletonClass (Measure.hausdorffMeasure (1 / 2) : Measure ℝ) :=
    Measure.nullSingletonClass_hausdorff ℝ (by norm_num)
  exact ⟨fun x => hac (measure_singleton x)⟩

/-- Singular continuity on every positive cell, with its two genuine gauge
inputs factored out. The deduction also applies to a zero cell. -/
theorem cell_singular_continuous_of_gauge {μ : Measure ℝ} (input : CellGaugeInput μ) :
    μ ⟂ₘ volume ∧ NullSingletonClass μ :=
  ⟨cell_singular_of_gauge input, cell_atomless_of_gauge input⟩

theorem cell_positive_mass_dimH_one {μ : Measure ℝ} (input : CellGaugeInput μ)
    {E : Set ℝ} (hE : μ E ≠ 0) : dimH E = 1 :=
  positive_mass_dimH_one input.upper_domination hE

theorem cell_folded_transcendental {μ : Measure ℝ} (input : CellGaugeInput μ) :
    ∀ᵐ x ∂μ.map Int.fract, Transcendental ℚ x := by
  let : NullSingletonClass μ := cell_atomless_of_gauge input
  exact folded_transcendental_ae μ

/-- The complete nullity, topology and dimension deduction of the headline
theorem. The actual terminal law and its tree/gauge inputs remain explicit. -/
theorem root_support_cantor_of_gauge_and_comparison {μ : Measure ℝ}
    (input : CellGaugeInput μ) (hμ : μ ≠ 0)
    (hbounded : Bornology.IsBounded μ.support)
    (hcomparison : ∃ A : ℝ≥0∞, ∀ E, MeasurableSet E →
      volume (μ.support ∩ E) ≤ A * μ E) :
    μ.support.Nonempty ∧ IsCompact μ.support ∧ Perfect μ.support ∧
      IsTotallyDisconnected μ.support ∧ volume μ.support = 0 ∧ dimH μ.support = 1 := by
  have hgeom := closed_support_cantor_geometry
    (ν := μ) ⟨hμ, hbounded, cell_atomless_of_gauge input,
      cell_singular_of_gauge input, hcomparison⟩
  have hmass : μ μ.support ≠ 0 := by
    intro hz
    apply hμ
    apply Measure.measure_univ_eq_zero.mp
    rw [← union_compl_self μ.support]
    exact measure_union_null hz Measure.measure_compl_support
  exact ⟨hgeom.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2.1, hgeom.2.2.2.2,
    cell_positive_mass_dimH_one input hmass⟩

end Collatz.TerminalResidueCantor
