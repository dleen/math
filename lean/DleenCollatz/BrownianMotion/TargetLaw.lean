import MathlibExt.Probability.Donsker
import MathlibExt.Probability.BrownianMotionExistence
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-! A genuine Brownian motion paired independently with any discrete fate law.
This constructs the target law; it does not assert a functional limit for
arithmetic Collatz trajectories. -/
namespace Collatz.BrownianMotion

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.DonskerWanted
open Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

noncomputable section

abbrev WienerSample := ℝ≥0 → ℝ
abbrev TargetSample := WienerSample × ℕ

/-- The target of the paper's main theorem exists for every discrete fate law. -/
theorem exists_brownian_independent_fate (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∃ P : Measure TargetSample, ∃ B : ℝ≥0 → TargetSample → ℝ, ∃ M : TargetSample → ℕ,
      IsProbabilityMeasure P ∧ IsBrownianReal B P ∧ HasLaw M ν P ∧
        IndepFun (fun ω t => B t ω) M P := by
  obtain ⟨μ, hpre⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure μ := hpre.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W, hWm, hWc, _, hW⟩ :=
    hpre.exists_isBrownianReal_modification (fun t => measurable_pi_apply t)
  refine ⟨μ.prod ν, fun t ω => W t ω.1, Prod.snd, inferInstance, ?_, ?_, ?_⟩
  · constructor
    · constructor
      intro I
      exact (hW.hasLaw I).comp (measurePreserving_fst (μ := μ) (ν := ν)).hasLaw
    · exact Filter.Eventually.of_forall (fun ω => hWc ω.1)
  · exact (measurePreserving_snd (μ := μ) (ν := ν)).hasLaw
  · exact indepFun_prod (measurable_pi_iff.mpr hWm) measurable_id

/-- Direct adapter to the imported, kernel-checked functional CLT. The hypotheses
are the classical i.i.d. hypotheses, not an assumed CLT conclusion. -/
theorem iid_invariance_principle
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → ℝ) (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : ∫ ω, X 0 ω ∂P = 0)
    (hVar : Var[X 0; P] = 1) (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B P') :
    ∃ Y : Ω' → C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ᵐ ω ∂P', ∀ t, Y ω t = B (iccToNNReal t) ω) ∧
      TendstoInDistribution (fun n ω => donskerProcess n X ω) atTop Y (fun _ => P) P' :=
  donsker_invariance_principle X hMeas hIndep hIdent (hMemLp.integrable (by norm_num)) hMemLp hMean hVar B hB

end
end Collatz.BrownianMotion
