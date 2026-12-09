/-
Adapted from OpenAI's public math library, commit fd4aeeb2e,
lean/OAI/Probability/SLE/Geometry/HarmonicMaximal.lean.
Released under the Apache License 2.0, as in the upstream repository.
The namespace and verification commands are local adaptations.
-/
import Mathlib

/-!
# A finite-horizon martingale maximal estimate for the N04 clock

This is an extracted general probability tool. The actual N04 clock process
must still be proved to satisfy its explicit martingale hypothesis.
-/

namespace Collatz.N04MartingaleTools

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

lemma martingale_abs_sub_initial {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) :
    Submartingale (fun n b => |X n b - X 0 b|) ℱ μ := by
  have hM : Martingale (fun n b => X n b - X 0 b) ℱ μ :=
    hX.sub (martingale_const_fun ℱ μ (hX.1 0) (hX.integrable 0))
  refine ⟨fun n => by simpa only [Real.norm_eq_abs] using (hM.1 n).norm,
    fun i j hij => ?_, fun n => (hM.integrable n).abs⟩
  filter_upwards [hM.2 i j hij,
    abs_condExp_ae_le_condExp_abs (μ := μ) (m := ℱ i) (fun b => X j b - X 0 b)]
    with b hb hle
  change |μ[(fun b => X j b - X 0 b) | ℱ i] b| ≤
    μ[(fun b => |X j b - X 0 b|) | ℱ i] b at hle
  rwa [hb] at hle

lemma martingale_finite_maximal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) (ε : ℝ≥0) (N : ℕ) :
    ε * μ {b | ∃ k ≤ N, (ε : ℝ) ≤ |X k b - X 0 b|} ≤
      ENNReal.ofReal (∫ b, |X N b - X 0 b| ∂μ) := by
  have hm := martingale_abs_sub_initial hX
  have hh := maximal_ineq hm (fun n b => abs_nonneg _) (ε := ε) N
  have he : {b | (ε : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun k => |X k b - X 0 b|)} = {b | ∃ k ≤ N, (ε : ℝ) ≤ |X k b - X 0 b|} := by
    ext b
    simp only [mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
  rw [he] at hh
  exact hh.trans (ENNReal.ofReal_le_ofReal (setIntegral_le_integral
    (hm.integrable N) (Eventually.of_forall fun b => abs_nonneg _)))

/-- Extracted from GaussianSmallScale.lean: bounded martingale squares form
a submartingale. The boundedness may depend on the chosen finite horizon. -/
lemma bounded_martingale_norm_sq {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E} (hX : Martingale X ℱ μ)
    {R : ℝ} (hR : ∀ j, ∀ᵐ ω ∂μ, ‖X j ω‖ ≤ R) :
    Submartingale (fun j ω => ‖X j ω‖ ^ 2) ℱ μ := by
  have hi j : Integrable (fun ω => ‖X j ω‖ ^ 2) μ := by
    apply Integrable.of_bound
      (((hX.1 j).mono (ℱ.le j)).norm.pow 2).aestronglyMeasurable (R ^ 2)
    filter_upwards [hR j] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω _
  refine ⟨fun j => (hX.1 j).norm.pow 2, ?_, hi⟩
  intro i j hij
  have hint : Integrable (fun ω => ‖X j ω‖ ^ (2 : ℝ)) μ := by
    simpa only [Real.rpow_two] using hi j
  have h := Integrable.norm_condExp_rpow_le (m := ℱ i) (f := X j)
    (by norm_num : (1 : ℝ) ≤ 2) hint
  filter_upwards [h, hX.condExp_ae_eq hij] with ω hω he
  simpa only [Real.rpow_two, he] using hω

/-- A second-moment maximal estimate with the critical square threshold. -/
lemma bounded_martingale_squared_maximal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    {R : ℝ} (hR : ∀ j, ∀ᵐ ω ∂μ, ‖X j ω‖ ≤ R) (ε : ℝ≥0) (N : ℕ) :
    (ε ^ 2) * μ {ω | ∃ k ≤ N, (ε : ℝ) ≤ |X k ω - X 0 ω|} ≤
      ENNReal.ofReal (∫ ω, (X N ω - X 0 ω) ^ 2 ∂μ) := by
  let Y : ℕ → Ω → ℝ := fun j ω => X j ω - X 0 ω
  have hY : Martingale Y ℱ μ :=
    hX.sub (martingale_const_fun ℱ μ (hX.1 0) (hX.integrable 0))
  have hRY j : ∀ᵐ ω ∂μ, ‖Y j ω‖ ≤ 2 * R := by
    filter_upwards [hR j, hR 0] with ω hj h0
    exact (norm_sub_le _ _).trans ((add_le_add hj h0).trans_eq (by ring))
  have hm := bounded_martingale_norm_sq hY hRY
  have hh := maximal_ineq hm (fun j ω => sq_nonneg _) (ε := ε ^ 2) N
  have he : {ω | ((ε ^ 2 : ℝ≥0) : ℝ) ≤
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k => ‖Y k ω‖ ^ 2)} =
      {ω | ∃ k ≤ N, (ε : ℝ) ≤ |X k ω - X 0 ω|} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range,
      Nat.lt_succ_iff, NNReal.coe_pow]
    constructor
    · rintro ⟨k, hk, hε⟩
      refine ⟨k, hk, ?_⟩
      convert (sq_le_sq₀ ε.property (norm_nonneg (Y k ω))).mp hε using 1; rfl
    · rintro ⟨k, hk, hε⟩
      refine ⟨k, hk, ?_⟩
      apply (sq_le_sq₀ ε.property (norm_nonneg (Y k ω))).mpr
      convert hε using 1; rfl
  rw [he] at hh
  have hbound := hh.trans (ENNReal.ofReal_le_ofReal (setIntegral_le_integral
    (hm.integrable N) (Eventually.of_forall fun ω => sq_nonneg _)))
  convert hbound using 1 <;>
    first | rfl | simp only [Y, Real.norm_eq_abs, sq_abs]

end
end Collatz.N04MartingaleTools
