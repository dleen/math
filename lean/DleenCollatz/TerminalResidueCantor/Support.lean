import Mathlib

/-!
# Paper 19: closed-support nullity and Cantor geometry

These are measure-theoretic deductions, independent of the Brownian or Tao
suite. `ClosedSupportInput` explicitly separates comparison, singularity,
atomlessness and boundedness from their arithmetic producers.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Collatz.TerminalResidueCantor

/-- The key closed-support deduction. A singular measure which dominates
Lebesgue measure restricted to `S` forces the entire set `S` to be null. -/
theorem closed_support_nullity {ν : Measure ℝ} {S : Set ℝ} {A : ℝ≥0∞}
    (hdom : ∀ E, MeasurableSet E → volume (S ∩ E) ≤ A * ν E)
    (hsing : ν ⟂ₘ volume) : volume S = 0 := by
  obtain ⟨N, hN, hνN, hvN⟩ := hsing
  have h₁ : volume (S ∩ N) = 0 := by
    apply bot_unique
    simpa [hνN] using hdom N hN
  have h₂ : volume (S ∩ Nᶜ) = 0 := measure_mono_null inter_subset_right hvN
  apply bot_unique
  calc
    volume S = volume ((S ∩ N) ∪ (S ∩ Nᶜ)) := by rw [inter_union_compl]
    _ ≤ volume (S ∩ N) + volume (S ∩ Nᶜ) := measure_union_le _ _
    _ = 0 := by rw [h₁, h₂, add_zero]

/-- Every Lebesgue-null subset of the line is totally disconnected. -/
theorem totallyDisconnected_of_volume_zero {S : Set ℝ} (hS : volume S = 0) :
    IsTotallyDisconnected S := by
  rw [isTotallyDisconnected_iff_lt]
  intro x _ y _ hxy
  by_contra! h
  have hsub : Ioo x y ⊆ S := fun z hz => by
    by_contra hn
    exact h z hn hz
  have hz := measure_mono_null hsub hS
  rw [Real.volume_Ioo] at hz
  have : y - x ≤ 0 := ENNReal.ofReal_eq_zero.mp hz
  linarith

/-- An atomless Borel measure on the line has perfect closed support. -/
theorem perfect_support (ν : Measure ℝ) [NullSingletonClass ν] : Perfect ν.support := by
  refine ⟨Measure.isClosed_support, preperfect_iff_nhds.mpr ?_⟩
  intro x hx U hU
  by_contra! h
  have hsub : U ⊆ {x} ∪ ν.supportᶜ := by
    intro y hy
    by_cases hs : y ∈ ν.support
    · exact Or.inl (mem_singleton_iff.mpr (h y ⟨hy, hs⟩))
    · exact Or.inr hs
  have hzero : ν U = 0 := measure_mono_null hsub
    (measure_union_null (measure_singleton x) Measure.measure_compl_support)
  exact (ne_of_gt ((Measure.mem_support_iff_forall x).mp hx U hU)) hzero

/-- An eventual local power bound already suffices for point atomlessness. -/
theorem nullSingletons_of_eventual_power_bound (ν : Measure ℝ) (C γ : ℝ) (hγ : 0 < γ)
    (hbound : ∀ x, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ν (Icc x (x + a)) ≤ ENNReal.ofReal (C * a ^ γ)) : NullSingletonClass ν := by
  constructor
  intro x
  have hp := (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto
  have ht : Tendsto (fun a : ℝ => ENNReal.ofReal (C * a ^ γ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hγ.ne'] using
      (ENNReal.continuous_ofReal.tendsto (C * (0 : ℝ) ^ γ)).comp
        ((hp.const_mul C).mono_left nhdsWithin_le_nhds)
  apply bot_unique
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, hbound x] with a ha hab
  exact (measure_mono (show ({x} : Set ℝ) ⊆ Icc x (x + a) from
    singleton_subset_iff.mpr ⟨le_rfl, le_add_of_nonneg_right (le_of_lt ha)⟩)).trans hab

/-- Any positive power modulus rules out point atoms. -/
theorem nullSingletons_of_power_modulus (ν : Measure ℝ) (C γ : ℝ) (hγ : 0 < γ)
    (hmod : ∀ x a : ℝ, 0 < a → a < 1 →
      ν (Icc x (x + a)) ≤ ENNReal.ofReal (C * a ^ γ)) : NullSingletonClass ν := by
  apply nullSingletons_of_eventual_power_bound ν C γ hγ
  intro x
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with a ha haone
  exact hmod x a ha haone

/-- Explicit analytic boundary for the root law. No positivity of the basin
is silently replaced by a probability-one convergence assertion. -/
structure ClosedSupportInput (ν : Measure ℝ) : Prop where
  nonzero : ν ≠ 0
  bounded : Bornology.IsBounded ν.support
  atomless : NullSingletonClass ν
  singular : ν ⟂ₘ volume
  comparison : ∃ A : ℝ≥0∞, ∀ E, MeasurableSet E →
    volume (ν.support ∩ E) ≤ A * ν E

/-- The topological part of Theorem `thm:headline`, conditional only on the
named terminal-law properties. Hausdorff dimension is treated separately. -/
theorem closed_support_cantor_geometry {ν : Measure ℝ} (input : ClosedSupportInput ν) :
    ν.support.Nonempty ∧ IsCompact ν.support ∧ Perfect ν.support ∧
      IsTotallyDisconnected ν.support ∧ volume ν.support = 0 := by
  let : NullSingletonClass ν := input.atomless
  obtain ⟨A, hA⟩ := input.comparison
  have hnull := closed_support_nullity hA input.singular
  exact ⟨Measure.nonempty_support input.nonzero,
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨Measure.isClosed_support, input.bounded⟩),
    perfect_support ν, totallyDisconnected_of_volume_zero hnull, hnull⟩

/-- Positive cell laws inherit singularity under domination by a singular
terminal law; a power modulus supplies their atomlessness. -/
theorem positive_cell_singular_continuous
    {μ ν : Measure ℝ} (hcell : μ ≪ ν) (hsing : ν ⟂ₘ volume)
    (C γ : ℝ) (hγ : 0 < γ)
    (hmod : ∀ x a : ℝ, 0 < a → a < 1 →
      μ (Icc x (x + a)) ≤ ENNReal.ofReal (C * a ^ γ)) :
    μ ⟂ₘ volume ∧ NullSingletonClass μ :=
  ⟨hsing.mono_ac hcell Measure.AbsolutelyContinuous.rfl,
    nullSingletons_of_power_modulus μ C γ hγ hmod⟩

/-- Subcritical Hausdorff absolute continuity gives dimension one for
*every* set of positive cell mass, hence also for the closed support. -/
theorem dimH_eq_one_of_subcritical_ac {μ : Measure ℝ} {S : Set ℝ}
    (hpos : μ S ≠ 0)
    (hac : ∀ s : ℝ≥0, 0 < s → s < 1 → μ ≪ MeasureTheory.Measure.hausdorffMeasure s) :
    dimH S = 1 := by
  apply le_antisymm
  · exact (dimH_mono (subset_univ S)).trans_eq Real.dimH_univ
  · by_contra! hdim
    obtain ⟨s, hs₁, hs₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
    have hspos : 0 < s := by
      exact ENNReal.coe_pos.mp ((bot_le : (0 : ℝ≥0∞) ≤ dimH S).trans_lt hs₁)
    have hslt : s < 1 := by exact_mod_cast hs₂
    exact hpos (measure_zero_of_dimH_lt (hac s hspos hslt) hs₁)

end Collatz.TerminalResidueCantor
