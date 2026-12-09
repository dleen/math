import Collatz.ShortcutPairDensity
import Collatz.ShortcutPairHaarEndpoints
import Collatz.ShortcutPairAbsorption
import Collatz.ShortcutPairQuantitative
import Collatz.ShortcutPairIntegerCount
import Collatz.ShortcutPairAsymptotics

/-!
# Canonical shortcut-pair absorption and exact actual-map consequences

All analytic premises in the intermediate transfer lemmas are discharged here.
The Haar statement concerns the actual pair on the 2-adic integers. The density
and counting statements concern the existing ordinary natural-number Collatz map
at a common clock. No individual-integer convergence or termination assertion is
made.
-/

open MeasureTheory Filter
open scoped Topology

namespace Collatz.ShortcutPair

noncomputable section
local instance : MeasurableSpace (PadicInt 2) := borel (PadicInt 2)
local instance : BorelSpace (PadicInt 2) := ⟨rfl⟩

/-- The complete uniform discounted bound, with its analytic premise discharged. -/
theorem uniform_discount_bound : Quantitative.UniformDiscountBound := by
  obtain ⟨C, hC, hb⟩ := Absorption.uniform_discountCost_bound
  refine ⟨C+1, by linarith, ?_⟩
  intro β hβ0 hβ1 N p
  have hbound := hb (1-β) (by linarith) (by linarith) N p
  simp only [sub_sub_cancel] at hbound
  have hmoment : 0 ≤ 1+(p.level:ℝ)+Moments.normalizedMoment p := by
    have := Moments.normalizedMoment_nonneg p
    positivity
  have hm := mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith)
    (mul_nonneg hmoment (Real.sqrt_nonneg (1-β)))
  nlinarith only [hbound, hm]

/-- The logarithmic binary tail estimate, uniform over every signed offset. -/
theorem square_root_binary_tail : UniformBinarySurvivalBound :=
  Quantitative.square_root_survival_int_of_discount_bound uniform_discount_bound

theorem survival_tendsto_zero (p : State) :
    Tendsto (fun n => Binary.survival advance (fun q => q = absorbed) n p) atTop (𝓝 0) :=
  Quantitative.survival_tendsto_zero_of_discount_bound uniform_discount_bound p

/-- Every canonical affine shortcut pair is absorbed for normalized-Haar almost every seed. -/
theorem haar_absorption (s : ℕ) (D : ℤ) :
    ∀ᵐ x ∂haar, ∃ n : ℕ, stateAt s D x n = absorbed :=
  haar_absorption_of_survival_limit s D (survival_tendsto_zero ⟨s,D⟩)

/-- Almost-sure equality of the actual simultaneous shortcut iterates. -/
theorem haar_coalescence (s : ℕ) (D : ℤ) :
    ∀ᵐ x ∂haar, ∃ n : ℕ,
      padicShortcut^[n] x = padicShortcut^[n] ((3 : PadicInt 2)^s*x+D) :=
  haar_coalescence_of_survival_limit s D (survival_tendsto_zero ⟨s,D⟩)

/-- Density one at a common ordinary-map clock under any prescribed diverging deadline. -/
theorem same_clock_density (d : ℤ) (g : ℕ → ℝ)
    (hg : Tendsto g atTop atTop) :
    Collatz.Terras.HasNatDensity
      {x : ℕ | 0 < x ∧ 0 < (x : ℤ)+d ∧ ∃ m : ℕ,
        (m : ℝ) ≤ g x ∧
          Collatz.step^[m] x = Collatz.step^[m] ((x : ℤ)+d).toNat} 1 :=
  same_clock_density_of_survival_limit d g hg (survival_tendsto_zero ⟨0,d⟩)

/-- The uniform square-root logarithmic tail at every real physical-clock deadline. -/
theorem square_root_tail :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : ℤ) (t : ℝ), 1 ≤ t →
      (haar {x | ∀ n : ℕ, (n : ℝ) ≤ t → stateAt 0 D x n ≠ absorbed}).toReal ≤
        min 1 (C * Real.sqrt ((1 + Real.log (1 + |(D : ℝ)|)) / t)) :=
  square_root_tail_of_survival_bound square_root_binary_tail

/-- Exact finite positive-integer failure count for the ordinary logarithmic clock. -/
theorem finite_count_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 16 ≤ N → ∀ D : ℤ,
      (failureCount N D : ℝ) ≤
        min (N : ℝ) (C * ((N : ℝ) *
          Real.sqrt ((1 + Real.log (1 + |(D : ℝ)|)) / Real.log N) + Real.sqrt N)) :=
  finite_count_bound_of_survival_bound square_root_binary_tail

/-- One offset per cutoff may vary with subpolynomial logarithmic size. -/
theorem subpolynomial_offset (D : ℕ → ℤ)
    (hD : Asymptotics.IsLittleO atTop
      (fun N : ℕ => Real.log (1 + |(D N : ℝ)|)) (fun N : ℕ => Real.log N)) :
    Asymptotics.IsLittleO atTop
      (fun N : ℕ => (failureCount N (D N) : ℝ)) (fun N : ℕ => (N : ℝ)) := by
  apply AsymptoticTransfer.count_profile_isLittleO
    (fun N D => (failureCount N D : ℝ)) (fun _ _ => by positivity) ?_ D hD
  obtain ⟨C, hC, hb⟩ := finite_count_bound
  refine ⟨C, hC, ?_⟩
  intro N hN d
  exact (hb N hN d).trans (min_le_right _ _)

#print axioms haar_absorption
#print axioms haar_coalescence
#print axioms same_clock_density
#print axioms square_root_tail
#print axioms finite_count_bound
#print axioms subpolynomial_offset

end
end Collatz.ShortcutPair
