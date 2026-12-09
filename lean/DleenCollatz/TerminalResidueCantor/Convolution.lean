import DleenCollatz.TerminalResidueCantor.Shortcut

/-!
# The shortcut convolution on gaps

We use a real-line lift of the period-circle kernel. For a compact null
support its periodic lift is closed and null. The actual convolution has
an exponential formula on every gap, hence satisfies the a.e. ODE without
assuming the gap formula. The distributional derivative is not asserted.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Pointwise

namespace Collatz.TerminalResidueCantor

def periodicSeams (p : ℝ) (K : Set ℝ) : Set ℝ :=
  {x | ∃ r ∈ K, ∃ k : ℤ, x = r + p * k}

theorem periodicSeams_closed {p : ℝ} (hp : p ≠ 0) {K : Set ℝ}
    (hK : IsCompact K) : IsClosed (periodicSeams p K) := by
  have hL : IsClosed (range (fun k : ℤ => p * k)) := by
    simpa only [Homeomorph.coe_mulLeft₀, ← range_comp, Function.comp_def]
      using (Homeomorph.mulLeft₀ p hp).isClosedMap _ Real.isClosed_range_intCast
  have heq : periodicSeams p K = K +ᵥ range (fun k : ℤ => p * k) := by
    ext x
    simp only [periodicSeams, mem_ofPred_eq, Set.mem_vadd]
    constructor
    · rintro ⟨r, hr, k, rfl⟩
      exact ⟨r, hr, p * k, mem_range_self k, rfl⟩
    · rintro ⟨r, hr, _, ⟨k, rfl⟩, rfl⟩
      exact ⟨r, hr, k, rfl⟩
  rw [heq]
  exact hL.vadd_left_of_isCompact hK

theorem periodicSeams_null (p : ℝ) {K : Set ℝ} (hK : volume K = 0) :
    volume (periodicSeams p K) = 0 := by
  have heq : periodicSeams p K = ⋃ k : ℤ, (fun r => r + p * k) '' K := by
    ext x
    simp only [periodicSeams, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨r, hr, k, rfl⟩
      exact ⟨k, r, hr, rfl⟩
    · rintro ⟨k, r, hr, rfl⟩
      exact ⟨r, hr, k, rfl⟩
  rw [heq]
  apply measure_iUnion_null
  intro k
  rw [show (fun r => r + p * (k : ℝ)) '' K =
    (fun r => r - p * (k : ℝ)) ⁻¹' K by ext x; simp; constructor <;> grind]
  simpa only [sub_eq_add_neg, measure_preimage_add_right] using hK

def rotationKernel (p x : ℝ) : ℝ :=
  (Real.log 2 / (Real.exp (Real.log 2 * p) - 1)) *
    Real.exp (Real.log 2 * (x - p * ⌊x / p⌋))

def convolutionModulation (μ : Measure ℝ) (p scale x : ℝ) : ℝ :=
  scale * ∫ r, rotationKernel p (x - r) ∂μ

/-- The wrapped kernel is uniformly bounded above and strictly bounded
away from zero for every positive period. -/
theorem rotationKernel_bounds {p : ℝ} (hp : 0 < p) (x : ℝ) :
    Real.log 2 / (Real.exp (Real.log 2 * p) - 1) ≤ rotationKernel p x ∧
    rotationKernel p x ≤ (Real.log 2 / (Real.exp (Real.log 2 * p) - 1)) *
      Real.exp (Real.log 2 * p) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < Real.exp (Real.log 2 * p) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hlog hp))
  have hlo := (le_div_iff₀ hp).mp (Int.floor_le (x / p))
  have hhi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))
  have hw₀ : 0 ≤ x - p * (⌊x / p⌋ : ℝ) := by nlinarith
  have hw₁ : x - p * (⌊x / p⌋ : ℝ) ≤ p := by nlinarith
  unfold rotationKernel
  constructor
  · exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg hlog.le hw₀))
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw₁ hlog.le)) (by positivity)

theorem rotationKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {p : ℝ} (hp : 0 < p) (x : ℝ) : Integrable (fun r => rotationKernel p (x - r)) μ := by
  have hm : Measurable (fun r => rotationKernel p (x - r)) := by
    unfold rotationKernel
    fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable
    ((Real.log 2 / (Real.exp (Real.log 2 * p) - 1)) * Real.exp (Real.log 2 * p))
  apply Eventually.of_forall
  intro r
  have hden : 0 < Real.exp (Real.log 2 * p) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (Real.log_pos (by norm_num)) hp))
  have hk := rotationKernel_bounds hp (x - r)
  rw [Real.norm_eq_abs, abs_of_nonneg ((by positivity :
    0 ≤ Real.log 2 / (Real.exp (Real.log 2 * p) - 1)).trans hk.1)]
  exact hk.2

theorem convolution_modulation_positive (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {p scale : ℝ} (hp : 0 < p) (hscale : 0 < scale) (x : ℝ) :
    0 < convolutionModulation μ p scale x := by
  have hden : 0 < Real.exp (Real.log 2 * p) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (Real.log_pos (by norm_num)) hp))
  have hmass : μ Set.univ ≠ 0 := fun hz => hμ (Measure.measure_univ_eq_zero.mp hz)
  have hpos : 0 < ∫ _r : ℝ, Real.log 2 / (Real.exp (Real.log 2 * p) - 1) ∂μ := by
    rw [integral_const]
    exact mul_pos (ENNReal.toReal_pos hmass (measure_ne_top μ Set.univ)) (by positivity)
  have hlo := integral_mono (integrable_const _) (rotationKernel_integrable μ hp x)
    (fun r => (rotationKernel_bounds hp (x - r)).1)
  exact mul_pos hscale (hpos.trans_le hlo)

private theorem floor_eq_on_gap {p a b r x y : ℝ} (hp : 0 < p)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hgap : ∀ k : ℤ, r + p * k ∉ Ioo a b) :
    ⌊(y - r) / p⌋ = ⌊(x - r) / p⌋ := by
  have hlo := (le_div_iff₀ hp).mp (Int.floor_le ((x - r) / p))
  have hhi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((x - r) / p))
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hp).mpr
    by_contra! h
    exact hgap ⌊(x - r) / p⌋ ⟨by nlinarith [hy.1], by nlinarith [hx.2]⟩
  · apply (div_lt_iff₀ hp).mpr
    by_contra! h
    apply hgap (⌊(x - r) / p⌋ + 1)
    push_cast
    exact ⟨by nlinarith [hx.1], by nlinarith [hy.2]⟩

/-- The seam-free kernel identity, including all wrap-around factors. -/
theorem rotationKernel_gap_identity {p a b r x y : ℝ} (hp : 0 < p)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hgap : ∀ k : ℤ, r + p * k ∉ Ioo a b) :
    rotationKernel p (y - r) =
      Real.exp (Real.log 2 * (y - x)) * rotationKernel p (x - r) := by
  unfold rotationKernel
  rw [floor_eq_on_gap hp hx hy hgap]
  rw [show Real.log 2 * (y - r - p * (⌊(x - r) / p⌋ : ℝ)) =
    Real.log 2 * (y - x) + Real.log 2 * (x - r - p * (⌊(x - r) / p⌋ : ℝ)) by ring,
    Real.exp_add]
  ring

/-- Integration of the actual rotation kernel gives the local gap formula. -/
theorem convolution_gap_identity (μ : Measure ℝ) {p a b x y : ℝ} (hp : 0 < p)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (scale : ℝ)
    (hgap : Disjoint (Ioo a b) (periodicSeams p μ.support)) :
    convolutionModulation μ p scale y =
      Real.exp (Real.log 2 * (y - x)) * convolutionModulation μ p scale x := by
  have heq : (fun r => rotationKernel p (y - r)) =ᵐ[μ]
      fun r => Real.exp (Real.log 2 * (y - x)) * rotationKernel p (x - r) := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with r hr
    apply rotationKernel_gap_identity hp hx hy
    intro k hk
    exact Set.disjoint_left.mp hgap hk ⟨r, hr, k, rfl⟩
  unfold convolutionModulation
  rw [integral_congr_ae heq, integral_const_mul]
  ring

/-- Compactness and nullity of the law's support suffice for the a.e.
exponential ODE of its convolution modulation. -/
theorem convolution_modulation_ae_derivative (μ : Measure ℝ) {p : ℝ} (hp : 0 < p)
    (hcompact : IsCompact μ.support) (hnull : volume μ.support = 0) (scale : ℝ) :
    ∀ᵐ x, HasDerivAt (convolutionModulation μ p scale)
      (Real.log 2 * convolutionModulation μ p scale x) x := by
  apply modulation_ae_derivative_of_gap_formula _ (periodicSeams p μ.support)
    (periodicSeams_null p hnull)
  intro x hx
  obtain ⟨a, b, ⟨hax, hxb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((periodicSeams_closed hp.ne' hcompact).isOpen_compl.mem_nhds hx)
  refine ⟨convolutionModulation μ p scale x * Real.exp (-(Real.log 2 * x)), ?_⟩
  filter_upwards [Ioo_mem_nhds hax hxb] with y hy
  have hg : Disjoint (Ioo a b) (periodicSeams p μ.support) :=
    disjoint_left.mpr fun z hz hs => hsub hz hs
  rw [convolution_gap_identity μ hp ⟨hax, hxb⟩ hy scale hg]
  rw [mul_assoc, ← Real.exp_add,
    show -(Real.log 2 * x) + Real.log 2 * y = Real.log 2 * (y - x) by ring]
  exact mul_comm _ _

/-- Nonconstancy for the actual convolution follows from its positivity
and a.e. derivative; neither is an additional modulation hypothesis. -/
theorem convolution_modulation_nonconstant (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {p scale : ℝ} (hp : 0 < p) (hscale : 0 < scale)
    (hcompact : IsCompact μ.support) (hnull : volume μ.support = 0) :
    ¬ ∃ c : ℝ, convolutionModulation μ p scale = fun _ => c :=
  modulation_nonconstant_of_ae_derivative _
    (convolution_modulation_positive μ hμ hp hscale)
    (convolution_modulation_ae_derivative μ hp hcompact hnull scale)

end Collatz.TerminalResidueCantor
