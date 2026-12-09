import DleenCollatz.BrownianMotion.Core
import DleenCollatz.BrownianMotion.GaussianSemigroup
import DleenCollatz.BrownianMotion.RelativeLanding
import DleenCollatz.BrownianMotion.Invariant
import DleenCollatz.BrownianMotion.Endpoint
import DleenCollatz.BrownianMotion.Entrance
import DleenCollatz.BrownianMotion.GeometricWalk

/-!
# Collatz Brownian integration

Exact shortcut constants, attained minimum and capped clocks; Gaussian convolution
and relative-error iteration; invariant-set density and clock transfers; the
half-density consequence of an endpoint Gaussian law; a Brownian/discrete-fate
target; and Donsker for the canonical independent geometric valuation tape.

Analytic obligations are explicit hypotheses: `FiniteLandingDensityInput`,
`JointRelativePassageInput`, `RelativeLandingInput`, `FateLaw`, `FateClockInput`, and `EndpointGaussianInput`. In particular no
arithmetic functional CLT or relative P01 landing theorem is asserted without
its input. The geometric functional CLT is proved for the independent model.
-/

namespace Collatz.BrownianMotion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

/-- The discrete probability measure attached to the limiting minimum masses. -/
def FateLaw.measure (law : FateLaw) : Measure ℕ :=
  Measure.sum (fun r => ENNReal.ofReal (law.p r) • Measure.dirac r)

instance FateLaw.measure_isProbability (law : FateLaw) : IsProbabilityMeasure law.measure :=
  law.total.isProbabilityMeasure_sum_dirac law.nonneg

theorem FateLaw.measure_singleton (law : FateLaw) (r : ℕ) :
    law.measure {r} = ENNReal.ofReal (law.p r) := by
  exact Measure.sum_smul_dirac_singleton

/-- The target `(B,M)` of `thm:main`, with precisely the supplied fate masses.
This is an existence theorem about the target probability space, independently
of the unproved arithmetic convergence to that space. -/
theorem exists_brownian_minimum_target (law : FateLaw) :
    ∃ P : Measure TargetSample, ∃ B : ℝ≥0 → TargetSample → ℝ, ∃ M : TargetSample → ℕ,
      IsProbabilityMeasure P ∧ IsBrownianReal B P ∧ HasLaw M law.measure P ∧
        IndepFun (fun ω t => B t ω) M P :=
  exists_brownian_independent_fate law.measure

/-- The geometric invariance principle can use the very same Brownian motion
that is independent of the minimum target. -/
theorem exists_geometric_limit_with_fate (law : FateLaw) :
    ∃ P : Measure TargetSample, ∃ hP : IsProbabilityMeasure P,
      letI : IsProbabilityMeasure P := hP
      ∃ B : ℝ≥0 → TargetSample → ℝ, ∃ M : TargetSample → ℕ,
      ∃ Y : TargetSample → C(Set.Icc (0 : ℝ) 1, ℝ),
      IsBrownianReal B P ∧ HasLaw M law.measure P ∧
        IndepFun (fun ω t => B t ω) M P ∧
        (∀ᵐ ω ∂P, ∀ t, Y ω t = B (MathlibExt.Probability.DonskerWanted.iccToNNReal t) ω) ∧
        TendstoInDistribution
          (fun n ω => MathlibExt.Probability.DonskerWanted.donskerProcess n geometricNoise ω)
          Filter.atTop Y (fun _ => geometricTape) P := by
  obtain ⟨P, B, M, hP, hB, hM, hind⟩ := exists_brownian_minimum_target law
  have : IsProbabilityMeasure P := hP
  obtain ⟨Y, hY, hlim⟩ := geometric_syracuse_donsker P B hB
  exact ⟨P, hP, B, M, Y, hB, hM, hind, hY, hlim⟩

end
end Collatz.BrownianMotion
