import Collatz.N04ConditionalAtoms
import Collatz.N04FinitePrecision
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Critical joint collisions from actual conditional kernels

Jensen on each level cell bounds joint collisions by offset collisions of the
actual conditional kernel. Shrinking offset cylinders and dominated convergence
then give the critical little-o gain. No martingale or collision-decay hypothesis
is used. The finite level-density cap and conditional atomlessness are explicit.
-/

namespace Collatz.N04ConditionalCollision

noncomputable section
attribute [local instance] Classical.propDecidable

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ConditionalAtoms

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

theorem cylinder_antitone (D : Z2) :
    Antitone (fun q => cylinder q (dyadicResidue q D)) := by
  intro q r hqr x hx
  have hr : dyadicResidue r x = dyadicResidue r D := hx
  apply dyadicResidue_eq_of_dvd
  exact (pow_dvd_pow (2 : Z2) hqr).trans ((dyadicResidue_eq_iff_dvd r x D).mp hr)

theorem iInter_cylinder (D : Z2) :
    (⋂ q : ℕ, cylinder q (dyadicResidue q D)) = {D} := by
  ext x
  constructor
  · intro hx
    apply Set.mem_singleton_iff.mpr
    apply PadicInt.ext_of_toZModPow.mp
    intro q
    exact Set.mem_iInter.mp hx q
  · intro hx
    rw [Set.mem_singleton_iff.mp hx]
    apply Set.mem_iInter.mpr
    intro q
    rfl

/-- Shrinking literal offset cylinders converge to a singleton. -/
theorem cylinder_mass_tendsto_zero (ν : Measure Z2) [IsFiniteMeasure ν]
    [NullSingletonClass ν] (D : Z2) :
    Tendsto (fun q => ν (cylinder q (dyadicResidue q D))) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop
    (μ := ν) (fun q => (measurable_cylinder q (dyadicResidue q D)).nullMeasurableSet)
    (cylinder_antitone D) ⟨0, measure_ne_top ν _⟩
  simpa only [iInter_cylinder, measure_singleton, Function.comp_def] using h

/-- Collision of the actual finite offset partition under one measure. -/
def offsetCollision (q : ℕ) (ν : Measure Z2) : ℝ≥0∞ :=
  ∑ d : ZMod (2 ^ q), ν (cylinder q d) ^ 2

theorem measurable_cylinder_mass (q : ℕ) (ν : Measure Z2) :
    Measurable (fun D => ν (cylinder q (dyadicResidue q D))) :=
  ((continuous_of_discreteTopology :
    Continuous (fun d : ZMod (2 ^ q) => ν (cylinder q d))).comp
      (continuous_toZModPow q)).measurable

/-- Integrate a cell-constant mass over its own cell: this is the exact collision sum. -/
theorem offsetCollision_eq_lintegral (q : ℕ) (ν : Measure Z2) :
    offsetCollision q ν = ∫⁻ D, ν (cylinder q (dyadicResidue q D)) ∂ν := by
  calc
    offsetCollision q ν = ∑ d : ZMod (2 ^ q),
        ∫⁻ D, (cylinder q d).indicator (fun _ => ν (cylinder q d)) D ∂ν := by
      apply Finset.sum_congr rfl
      intro d _
      rw [lintegral_indicator_const (measurable_cylinder q d), pow_two]
    _ = ∫⁻ D, ∑ d : ZMod (2 ^ q),
        (cylinder q d).indicator (fun _ => ν (cylinder q d)) D ∂ν := by
      exact (lintegral_finsetSum Finset.univ
        (fun d _ => measurable_const.indicator (measurable_cylinder q d))).symm
    _ = ∫⁻ D, ν (cylinder q (dyadicResidue q D)) ∂ν := by
      apply lintegral_congr
      intro D
      simp [ShortcutPair.cylinder, Set.indicator_apply, dyadicResidue, eq_comm]

/-- Every actual nonatomic probability has vanishing offset collision. -/
theorem offsetCollision_tendsto_zero (ν : Measure Z2) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : Tendsto (fun q => offsetCollision q ν) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := ν)
    (fun _ => (1 : ℝ≥0∞))
    (fun q => measurable_cylinder_mass q ν)
    (fun _ => Filter.Eventually.of_forall (fun _ =>
      (measure_mono (Set.subset_univ _)).trans_eq (measure_univ : ν Set.univ = 1)))
    (by simp)
    (Filter.Eventually.of_forall (fun D => cylinder_mass_tendsto_zero ν D))
  simpa only [← offsetCollision_eq_lintegral, lintegral_zero] using h

theorem offsetCollision_le_one (q : ℕ) (ν : Measure Z2) [IsProbabilityMeasure ν] :
    offsetCollision q ν ≤ 1 := by
  rw [offsetCollision_eq_lintegral]
  calc
    (∫⁻ D, ν (cylinder q (dyadicResidue q D)) ∂ν) ≤ ∫⁻ _D, (1 : ℝ≥0∞) ∂ν :=
      lintegral_mono (fun _ =>
        (measure_mono (Set.subset_univ _)).trans_eq (measure_univ : ν Set.univ = 1))
    _ = 1 := by simp

/-- Kernel measurability for the squared collision observable. -/
theorem measurable_offsetCollision (q : ℕ) (κ : Kernel Z2 Z2) :
    Measurable (fun s => offsetCollision q (κ s)) :=
  Finset.measurable_fun_sum _ fun d _ =>
    (κ.measurable_coe (measurable_cylinder q d)).pow_const 2

/-- Bounded convergence across a finite level measure, with actual conditional kernels. -/
theorem conditional_collision_integral_tendsto_zero (σ : Measure Z2) [IsFiniteMeasure σ]
    (κ : Kernel Z2 Z2) [IsMarkovKernel κ]
    (hatomless : ∀ᵐ s ∂σ, NullSingletonClass (κ s)) :
    Tendsto (fun q => ∫⁻ s, offsetCollision q (κ s) ∂σ) atTop (𝓝 0) := by
  have hpoint : ∀ᵐ s ∂σ, Tendsto (fun q => offsetCollision q (κ s)) atTop (𝓝 0) := by
    filter_upwards [hatomless] with s hs
    let : NullSingletonClass (κ s) := hs
    exact offsetCollision_tendsto_zero (κ s)
  have h := tendsto_lintegral_of_dominated_convergence (μ := σ)
    (fun _ => (1 : ℝ≥0∞))
    (fun q => measurable_offsetCollision q κ)
    (fun q => Filter.Eventually.of_forall (fun s => offsetCollision_le_one q (κ s)))
    (by rw [lintegral_one]; exact measure_ne_top σ Set.univ)
    hpoint
  simpa only [lintegral_zero] using h

/-- Cauchy–Schwarz for a nonnegative integral, with its exact total-mass factor. -/
theorem lintegral_sq_le_mass_mul (ν : Measure Z2) (g : Z2 → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s, g s ∂ν) ^ 2 ≤ ν Set.univ * ∫⁻ s, g s ^ 2 ∂ν := by
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
    (f := fun _ => (1 : ℝ≥0∞)) (g := g)
    measurable_const.aemeasurable hg.aemeasurable
  have hs := pow_le_pow_left' h 2
  have hroot (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow, one_pow, lintegral_one,
    ENNReal.rpow_two, mul_pow, hroot] using hs

theorem sum_cylinder_lintegral (q : ℕ) (σ : Measure Z2)
    (g : Z2 → ℝ≥0∞) (hg : Measurable g) :
    (∑ l : ZMod (2 ^ q), ∫⁻ s in cylinder q l, g s ∂σ) = ∫⁻ s, g s ∂σ := by
  calc
    (∑ l : ZMod (2 ^ q), ∫⁻ s in cylinder q l, g s ∂σ) =
        ∫⁻ s, ∑ l : ZMod (2 ^ q), (cylinder q l).indicator g s ∂σ := by
      rw [lintegral_finsetSum Finset.univ
        (fun l _ => hg.indicator (measurable_cylinder q l))]
      apply Finset.sum_congr rfl
      intro l _
      exact (lintegral_indicator (measurable_cylinder q l) g).symm
    _ = ∫⁻ s, g s ∂σ := by
      apply lintegral_congr
      intro s
      simp [ShortcutPair.cylinder, Set.indicator_apply, eq_comm]

/-- Actual joint cells, represented by the pair of literal dyadic residues. -/
def jointCell (q : ℕ) (a : ResiduePair q) : Set RawState :=
  jointResidue q ⁻¹' {a}

theorem jointCell_eq_prod (q : ℕ) (a : ResiduePair q) :
    jointCell q a = cylinder q a.1 ×ˢ cylinder q a.2 := by
  rcases a with ⟨a, b⟩
  ext z
  simp only [jointCell, jointResidue, Set.mem_preimage, Set.mem_singleton_iff,
    Prod.mk.injEq, ShortcutPair.cylinder, dyadicResidue, Set.mem_prod]

/-- Critical joint-cell collision, kept in nonnegative extended reals. -/
def jointCriticalCollision (q : ℕ) (α : Measure RawState) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ q * ∑ a : ResiduePair q, α (jointCell q a) ^ 2

/-- Jensen's bound with the literal level-density cap. The conditional kernel
is evaluated at the full level, so unresolved level digits need no martingale. -/
theorem jointCriticalCollision_le (q : ℕ) (σ : Measure Z2) [IsFiniteMeasure σ]
    (κ : Kernel Z2 Z2) [IsMarkovKernel κ] (K : ℝ≥0∞)
    (hcap : ∀ l : ZMod (2 ^ q), (2 : ℝ≥0∞) ^ q * σ (cylinder q l) ≤ K) :
    jointCriticalCollision q (σ ⊗ₘ κ) ≤ K * ∫⁻ s, offsetCollision q (κ s) ∂σ := by
  have hcell (l d : ZMod (2 ^ q)) :
      (2 : ℝ≥0∞) ^ q * (σ ⊗ₘ κ) (jointCell q (l,d)) ^ 2 ≤
        K * ∫⁻ s in cylinder q l, κ s (cylinder q d) ^ 2 ∂σ := by
    rw [jointCell_eq_prod, Measure.compProd_apply_prod
      (measurable_cylinder q l) (measurable_cylinder q d)]
    have hj := lintegral_sq_le_mass_mul (σ.restrict (cylinder q l))
      (fun s => κ s (cylinder q d)) (κ.measurable_coe (measurable_cylinder q d))
    rw [Measure.restrict_apply_univ] at hj
    calc
      _ ≤ (2 : ℝ≥0∞) ^ q *
          (σ (cylinder q l) * ∫⁻ s in cylinder q l, κ s (cylinder q d) ^ 2 ∂σ) :=
        mul_le_mul_right hj _
      _ = ((2 : ℝ≥0∞) ^ q * σ (cylinder q l)) *
          ∫⁻ s in cylinder q l, κ s (cylinder q d) ^ 2 ∂σ := by rw [mul_assoc]
      _ ≤ K * ∫⁻ s in cylinder q l, κ s (cylinder q d) ^ 2 ∂σ :=
        mul_le_mul_left (hcap l) _
  calc
    jointCriticalCollision q (σ ⊗ₘ κ) = ∑ l : ZMod (2 ^ q), ∑ d : ZMod (2 ^ q),
        (2 : ℝ≥0∞) ^ q * (σ ⊗ₘ κ) (jointCell q (l,d)) ^ 2 := by
      unfold jointCriticalCollision
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
    _ ≤ ∑ l : ZMod (2 ^ q), ∑ d : ZMod (2 ^ q),
        K * ∫⁻ s in cylinder q l, κ s (cylinder q d) ^ 2 ∂σ := by
      exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun d _ => hcell l d
    _ = K * ∑ l : ZMod (2 ^ q),
        ∫⁻ s in cylinder q l, offsetCollision q (κ s) ∂σ := by
      simp only [← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      exact (lintegral_finsetSum Finset.univ (fun d _ =>
        (κ.measurable_coe (measurable_cylinder q d)).pow_const 2)).symm
    _ = K * ∫⁻ s, offsetCollision q (κ s) ∂σ := by
      rw [sum_cylinder_lintegral q σ _ (measurable_offsetCollision q κ)]

/-- U7 for an actual finite measure given by its full conditional kernel.
The level-density bound is required only on literal dyadic cells. -/
theorem jointCriticalCollision_tendsto_zero (σ : Measure Z2) [IsFiniteMeasure σ]
    (κ : Kernel Z2 Z2) [IsMarkovKernel κ] (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hcap : ∀ q : ℕ, ∀ l : ZMod (2 ^ q),
      (2 : ℝ≥0∞) ^ q * σ (cylinder q l) ≤ K)
    (hatomless : ∀ᵐ s ∂σ, NullSingletonClass (κ s)) :
    Tendsto (fun q => jointCriticalCollision q (σ ⊗ₘ κ)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun q => K * ∫⁻ s, offsetCollision q (κ s) ∂σ)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (conditional_collision_integral_tendsto_zero σ κ hatomless) (Or.inr hK)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) (fun q => jointCriticalCollision_le q σ κ K (hcap q))

/-- Concrete stationary consumer: conditional atomlessness is now produced by
the raw stationary graph-null theorem rather than assumed. -/
theorem stationary_jointCriticalCollision_tendsto_zero
    (μ : Measure RawState) [IsProbabilityMeasure μ]
    [NullSingletonClass (Measure.map (Prod.fst : RawState → Z2) μ)]
    (hμ : Collatz.N04AffineCurveStationary.RawStationary μ)
    (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hcap : ∀ q : ℕ, ∀ l : ZMod (2 ^ q),
      (2 : ℝ≥0∞) ^ q * μ.fst (cylinder q l) ≤ K) :
    Tendsto (fun q => jointCriticalCollision q μ) atTop (𝓝 0) := by
  have h := jointCriticalCollision_tendsto_zero μ.fst μ.condKernel K hK hcap
    (ae_condKernel_nullSingletonClass μ hμ)
  simpa only [μ.disintegrate μ.condKernel] using h

/-- Bounded Haar density supplies the exact dyadic cap required by Jensen. -/
theorem level_cell_cap_of_le_haar (σ : Measure Z2) (K : ℝ≥0∞)
    (hσ : σ ≤ K • haar) (q : ℕ) (l : ZMod (2 ^ q)) :
    (2 : ℝ≥0∞) ^ q * σ (cylinder q l) ≤ K := by
  have hmass : σ (cylinder q l) ≤ K * ((2 : ℝ≥0∞) ^ q)⁻¹ := by
    simpa only [smul_apply, smul_eq_mul, haar_cylinder] using hσ (cylinder q l)
  calc
    (2 : ℝ≥0∞) ^ q * σ (cylinder q l) ≤
        (2 : ℝ≥0∞) ^ q * (K * ((2 : ℝ≥0∞) ^ q)⁻¹) := mul_le_mul_right hmass _
    _ = K * ((2 : ℝ≥0∞) ^ q * ((2 : ℝ≥0∞) ^ q)⁻¹) := by
      rw [mul_left_comm]
    _ = K := by
      rw [ENNReal.mul_inv_cancel (by positivity)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mul_one]

/-- Full bounded-density U7 for a finite level law and an actual atomless
Markov conditional kernel, with the standard measure-domination premise. -/
theorem jointCriticalCollision_tendsto_zero_of_bounded_density
    (σ : Measure Z2) [IsFiniteMeasure σ]
    (κ : Kernel Z2 Z2) [IsMarkovKernel κ]
    (K : ℝ≥0∞) (hK : K ≠ ∞) (hσ : σ ≤ K • haar)
    (hatomless : ∀ᵐ s ∂σ, NullSingletonClass (κ s)) :
    Tendsto (fun q => jointCriticalCollision q (σ ⊗ₘ κ)) atTop (𝓝 0) :=
  jointCriticalCollision_tendsto_zero σ κ K hK
    (fun q l => level_cell_cap_of_le_haar σ K hσ q l) hatomless

/-- The critical collision estimate in real scalars, as consumed by finite-cell
Cauchy–Schwarz. Taking `toReal` is continuous at the zero limit. -/
theorem real_jointCriticalCollision_tendsto_zero_of_bounded_density
    (σ : Measure Z2) [IsFiniteMeasure σ]
    (κ : Kernel Z2 Z2) [IsMarkovKernel κ]
    (K : ℝ≥0∞) (hK : K ≠ ∞) (hσ : σ ≤ K • haar)
    (hatomless : ∀ᵐ s ∂σ, NullSingletonClass (κ s)) :
    Tendsto (fun q => (jointCriticalCollision q (σ ⊗ₘ κ)).toReal) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_toReal ENNReal.zero_ne_top
  simpa only [ENNReal.toReal_zero, Function.comp_def] using h.comp
    (jointCriticalCollision_tendsto_zero_of_bounded_density σ κ K hK hσ hatomless)

/-- Real cell masses agree exactly with the earlier Cauchy–Schwarz normalization. -/
theorem toReal_jointCriticalCollision (q : ℕ) (α : Measure RawState) [IsFiniteMeasure α] :
    (jointCriticalCollision q α).toReal =
      (2 : ℝ) ^ q * ∑ a : ResiduePair q, (α (jointCell q a)).toReal ^ 2 := by
  unfold jointCriticalCollision
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  · intro a _
    exact ENNReal.pow_ne_top (measure_ne_top α _)

/-- Concrete real U7 on the literal residue grid. -/
theorem real_joint_collision_tendsto_zero_of_bounded_density
    (σ : Measure Z2) [IsFiniteMeasure σ]
    (κ : Kernel Z2 Z2) [IsMarkovKernel κ]
    (K : ℝ≥0∞) (hK : K ≠ ∞) (hσ : σ ≤ K • haar)
    (hatomless : ∀ᵐ s ∂σ, NullSingletonClass (κ s)) :
    Tendsto (fun q => (2 : ℝ) ^ q *
      ∑ a : ResiduePair q, ((σ ⊗ₘ κ) (jointCell q a)).toReal ^ 2) atTop (𝓝 0) := by
  simpa only [toReal_jointCriticalCollision] using
    real_jointCriticalCollision_tendsto_zero_of_bounded_density σ κ K hK hσ hatomless

end
end Collatz.N04ConditionalCollision
