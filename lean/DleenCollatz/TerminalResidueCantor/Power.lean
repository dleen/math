import DleenCollatz.TerminalResidueCantor.Gauge
import DleenCollatz.TerminalResidueCantor.Support

/-!
# Paper 19: power modulus from the transported failed-descent estimate

`PowerTransportInput` is the intermediate analytic bound in Section 4.
Its constants are uniform in the shift `f(M)` and the interval position.
The density-one transport and parity counting which produce that bound
are deliberately not imported.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Collatz.TerminalResidueCantor

structure PowerTransportInput (law : (ℕ → ℝ) → Measure ℝ) (σ : ℝ) : Prop where
  positive : 0 < σ
  estimate : ∀ χ η : ℝ, 0 < χ → χ < σ → 0 < η →
    ∃ C a₀ : ℝ, 0 ≤ C ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧
      ∀ (f : ℕ → ℝ) (x a : ℝ), 0 < a → a < a₀ →
        law f (Icc x (x + a)) ≤ ENNReal.ofReal
          (C * (a ^ (σ / (1 + σ) - η) + a ^ (χ / (1 + σ) - 2 * η)))

/-- The exponent in Theorem `thm:power`, with genuinely uniform constants. -/
theorem uniform_power_modulus {law : (ℕ → ℝ) → Measure ℝ} {σ γ : ℝ}
    (input : PowerTransportInput law σ) (hγ : 0 < γ) (hbound : γ < σ / (1 + σ)) :
    ∃ C a₀ : ℝ, 0 ≤ C ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧
      ∀ (f : ℕ → ℝ) (x a : ℝ), 0 < a → a < a₀ →
        law f (Icc x (x + a)) ≤ ENNReal.ofReal (C * a ^ γ) := by
  obtain ⟨χ, η, hχ, hχσ, hη, hroom₁, hroom₂⟩ :=
    power_modulus_exponent_room input.positive hγ hbound
  obtain ⟨C, a₀, hC, ha₀, ha₀one, hest⟩ := input.estimate χ η hχ hχσ hη
  refine ⟨2 * C, a₀, by positivity, ha₀, ha₀one, ?_⟩
  intro f x a ha haa₀
  refine (hest f x a ha haa₀).trans (ENNReal.ofReal_le_ofReal ?_)
  have haone : a ≤ 1 := haa₀.le.trans ha₀one
  have hp₁ := Real.rpow_le_rpow_of_exponent_ge ha haone hroom₁.le
  have hp₂ := Real.rpow_le_rpow_of_exponent_ge ha haone hroom₂.le
  nlinarith

theorem shifted_laws_atomless {law : (ℕ → ℝ) → Measure ℝ} {σ : ℝ}
    (input : PowerTransportInput law σ) (f : ℕ → ℝ) : NullSingletonClass (law f) := by
  let γ := σ / (1 + σ) / 2
  have hfrac : 0 < σ / (1 + σ) := div_pos input.positive (by linarith [input.positive])
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγbound : γ < σ / (1 + σ) := by dsimp [γ]; linarith
  obtain ⟨C, a₀, _, ha₀, _, hmod⟩ := uniform_power_modulus input hγ hγbound
  apply nullSingletons_of_eventual_power_bound (law f) C γ hγ
  intro x
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds ha₀)] with a ha haa₀
  exact hmod f x a ha haa₀

/-- Every positive-mass set of a `g_+`-dominated cell has Hausdorff dimension one. -/
theorem positive_mass_dimH_one {μ : Measure ℝ} (hμ : μ ≪ upperGaugeHausdorff)
    {E : Set ℝ} (hE : μ E ≠ 0) : dimH E = 1 := by
  apply dimH_eq_one_of_subcritical_ac hE
  intro s hs hsone
  exact hμ.trans (upperGaugeHausdorff_ac_power (by exact_mod_cast hs) (by exact_mod_cast hsone))

end Collatz.TerminalResidueCantor
