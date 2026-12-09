import DleenCollatz.TerminalResidueCantor.Gauge

/-!
# Paper 19: folding, transcendence, and simultaneous exceptional-set transfer

The folding map is represented on `[0,1)` by `Int.fract`. Its countable
fibers preserve point atomlessness. Quantitative normality and approximation
claims still need the corresponding null-cover estimates; the common full
measure set is obtained here without requiring uniform exceptional sets in
uncountably many parameters.
-/

noncomputable section

open Set Filter MeasureTheory

namespace Collatz.TerminalResidueCantor

theorem fractional_part_fibers_countable (y : ℝ) :
    {x : ℝ | Int.fract x = y}.Countable := by
  apply (Set.countable_range (fun k : ℤ => y + (k : ℝ))).mono
  intro x hx
  refine ⟨⌊x⌋, ?_⟩
  have hxy : Int.fract x = y := hx
  rw [← hxy]
  exact Int.fract_add_floor x

/-- A measurable map with countable fibers preserves point atomlessness. -/
theorem map_atomless_of_countable_fibers {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [NullSingletonClass μ] (f : X → Y) (hf : Measurable f)
    (hfibers : ∀ y, (f ⁻¹' {y}).Countable) : NullSingletonClass (μ.map f) := by
  constructor
  intro y
  rw [Measure.map_apply hf (measurableSet_singleton y)]
  exact (hfibers y).measure_zero μ

theorem folded_law_atomless (μ : Measure ℝ) [NullSingletonClass μ] :
    NullSingletonClass (μ.map Int.fract) :=
  map_atomless_of_countable_fibers μ Int.fract measurable_fract fractional_part_fibers_countable

/-- Countability of the algebraic numbers proves the transcendence assertion
for any point-atomless terminal law, independently of its gauge estimates. -/
theorem transcendental_ae (μ : Measure ℝ) [NullSingletonClass μ] :
    ∀ᵐ x ∂μ, Transcendental ℚ x := by
  have hz : μ {x : ℝ | IsAlgebraic ℚ x} = 0 := (Algebraic.countable ℚ ℝ).measure_zero μ
  exact measure_eq_zero_iff_ae_notMem.mp hz

theorem folded_transcendental_ae (μ : Measure ℝ) [NullSingletonClass μ] :
    ∀ᵐ x ∂μ.map Int.fract, Transcendental ℚ x := by
  let : NullSingletonClass (μ.map Int.fract) := folded_law_atomless μ
  exact transcendental_ae (μ.map Int.fract)

/-- Countably many full-gauge-measure properties hold on one full cell set.
This is the transfer step used for all bases, words and a fixed countable
family of approximation functions in Theorem `thm:generic`. -/
theorem simultaneous_genericity_transfer {X : Type*} [MeasurableSpace X]
    (μ κ : Measure X) (hac : μ ≪ κ) (property : ℕ → X → Prop)
    (hexception : ∀ n, κ {x | ¬ property n x} = 0) :
    ∀ᵐ x ∂μ, ∀ n, property n x := by
  have hz := countable_exceptional_transfer hac (fun n => {x | ¬ property n x}) hexception
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx n
  by_contra hn
  exact hx (mem_iUnion.mpr ⟨n, hn⟩)

/-- Borel--Cantelli transfer for reference-measure-summable events.
For Diophantine intervals, the separate gauge-cover cost argument is needed;
no claim that their reference Hausdorff measures are finite is made here. -/
theorem approximation_events_eventually_avoided {X : Type*} [MeasurableSpace X]
    (μ κ : Measure X) (hac : μ ≪ κ) (bad : ℕ → Set X)
    (hsum : (∑' n, κ (bad n)) ≠ ⊤) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ bad n :=
  hac.ae_le (ae_eventually_notMem hsum)

end Collatz.TerminalResidueCantor
