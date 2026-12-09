import DleenCollatz.WholeDescentBenford.Valuation

/-!
# Coupled lookahead and deterministic interlacing

The coupling law and the per-residue Doob estimates remain separate obligations.
This file checks the exact lookahead convention and assembles the interlaced
second-moment bound from those per-residue estimates, with the factor `j`.
-/

namespace Collatz.WholeDescentBenford

open Finset MeasureTheory
open scoped Classical

/-- Agreement through `M` supplies every forward block starting before `V`,
including blocks that cross the stopping cut. -/
theorem coupled_valuation_blocks (n j V M : ℕ) (G : ℕ → ℕ)
    (hprefix : ∀ i < M, valuationAt n i = G i) (hlook : V + j - 1 ≤ M) :
    ∀ i < V, valuationBlock j n i = fun r : Fin j => G (i + r) := by
  intro i hi
  funext r
  apply hprefix
  have hr := r.isLt
  omega

/-- Exact equality of arbitrary centered prefix sums on the coupling event. -/
theorem coupled_valuation_sum (n j V M : ℕ) (G : ℕ → ℕ)
    (f : (Fin j → ℕ) → ℝ) (c : ℝ)
    (hprefix : ∀ i < M, valuationAt n i = G i) (hlook : V + j - 1 ≤ M) :
    (∑ i ∈ range V, (f (valuationBlock j n i) - c)) =
      ∑ i ∈ range V, (f (fun r : Fin j => G (i + r)) - c) := by
  apply sum_congr rfl
  intro i hi
  rw [coupled_valuation_blocks n j V M G hprefix hlook i (mem_range.mp hi)]

/-- A residue-class prefix; the cut is still the original time index. -/
noncomputable def interlacedSum (j r m : ℕ) (Z : ℕ → ℝ) : ℝ :=
  ∑ t ∈ (range m).filter (fun t => t % j = r), Z t

/-- Partition of a stopped prefix by residues. No divisibility of the cut is needed. -/
theorem interlaced_sum_partition {j : ℕ} (hj : 0 < j) (m : ℕ) (Z : ℕ → ℝ) :
    ∑ r ∈ range j, interlacedSum j r m Z = ∑ t ∈ range m, Z t := by
  exact sum_fiberwise_of_maps_to (fun t _ => mem_range.mpr (Nat.mod_lt t hj)) Z

/-- Counts of increments in the residue classes sum exactly to the horizon. -/
theorem interlaced_counts {j : ℕ} (hj : 0 < j) (H : ℕ) :
    ∑ r ∈ range j, ((range H).filter (fun t => t % j = r)).card = H := by
  have h := sum_fiberwise_of_maps_to (fun t (_ : t ∈ range H) => mem_range.mpr (Nat.mod_lt t hj)) (fun _ => (1 : ℕ))
  simpa using h

/-- The pathwise Cauchy–Schwarz step for interlaced maximal bounds. -/
theorem interlaced_prefix_sq_bound {j : ℕ} (hj : 0 < j) (Z : ℕ → ℝ)
    (A : ℕ → ℝ) (m : ℕ) (hA : ∀ r < j, |interlacedSum j r m Z| ≤ A r) :
    (∑ t ∈ range m, Z t) ^ 2 ≤ j * ∑ r ∈ range j, (A r) ^ 2 := by
  rw [← interlaced_sum_partition hj]
  apply (sq_sum_le_card_mul_sum_sq (s := range j) (f := fun r => interlacedSum j r m Z)).trans
  simp only [card_range]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg j)
  apply sum_le_sum
  intro r hr
  have h := hA r (mem_range.mp hr)
  nlinarith [abs_nonneg (interlacedSum j r m Z), le_abs_self (interlacedSum j r m Z), neg_le_abs (interlacedSum j r m Z)]

/-- The second-moment assembly behind the interlaced Doob estimate. The
per-class maximal functions and their Doob bounds are explicit hypotheses;
the count and Cauchy–Schwarz steps, and the final factor `4jH`, are proved. -/
theorem interlaced_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {j : ℕ} (hj : 0 < j) (H : ℕ) (σ : ℝ) (Z : ℕ → Ω → ℝ)
    (A : ℕ → Ω → ℝ) (Q : Ω → ℝ)
    (hA : ∀ r < j, Integrable (fun ω => (A r ω) ^ 2) μ)
    (hQ : Integrable Q μ)
    (hmax : ∀ ω, ∃ m ≤ H, Q ω = (∑ t ∈ range m, Z t ω) ^ 2)
    (hbound : ∀ r < j, ∀ m ≤ H, ∀ ω, |interlacedSum j r m (fun t => Z t ω)| ≤ A r ω)
    (hDoob : ∀ r < j, (∫ ω, (A r ω) ^ 2 ∂μ) ≤
      4 * (((range H).filter (fun t => t % j = r)).card : ℝ) * σ) :
    (∫ ω, Q ω ∂μ) ≤ 4 * j * H * σ := by
  have hsum : Integrable (fun ω => (j : ℝ) * ∑ r ∈ range j, (A r ω) ^ 2) μ :=
    (integrable_finsetSum _ (fun r hr => hA r (mem_range.mp hr))).const_mul j
  calc
    (∫ ω, Q ω ∂μ) ≤ ∫ ω, (j : ℝ) * ∑ r ∈ range j, (A r ω) ^ 2 ∂μ := by
      apply integral_mono hQ hsum
      intro ω
      obtain ⟨m, hm, heq⟩ := hmax ω
      rw [heq]
      exact interlaced_prefix_sq_bound hj _ _ m (fun r hr => hbound r hr m hm ω)
    _ = (j : ℝ) * ∑ r ∈ range j, ∫ ω, (A r ω) ^ 2 ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun r hr => hA r (mem_range.mp hr))]
    _ ≤ (j : ℝ) * ∑ r ∈ range j,
        4 * (((range H).filter (fun t => t % j = r)).card : ℝ) * σ :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun r hr => hDoob r (mem_range.mp hr))) (Nat.cast_nonneg j)
    _ = 4 * j * H * σ := by
      simp_rw [mul_right_comm (4 : ℝ) _ σ]
      rw [← mul_sum, ← Nat.cast_sum, interlaced_counts hj]
      ring

/-- The actual finite prefix maximum of squared centered sums. -/
noncomputable def prefixSquareMax (H : ℕ) (Z : ℕ → ℝ) : ℝ :=
  (range (H + 1)).sup' nonempty_range_add_one (fun m => (∑ t ∈ range m, Z t) ^ 2)

/-- The literal interlaced maximal second-moment conclusion, conditional only
on integrability and the separate per-class maximal/Doob bounds. -/
theorem interlaced_maximal_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {j : ℕ} (hj : 0 < j) (H : ℕ) (σ : ℝ) (Z : ℕ → Ω → ℝ)
    (A : ℕ → Ω → ℝ)
    (hA : ∀ r < j, Integrable (fun ω => (A r ω) ^ 2) μ)
    (hQ : Integrable (fun ω => prefixSquareMax H (fun t => Z t ω)) μ)
    (hbound : ∀ r < j, ∀ m ≤ H, ∀ ω, |interlacedSum j r m (fun t => Z t ω)| ≤ A r ω)
    (hDoob : ∀ r < j, (∫ ω, (A r ω) ^ 2 ∂μ) ≤
      4 * (((range H).filter (fun t => t % j = r)).card : ℝ) * σ ^ 2) :
    (∫ ω, prefixSquareMax H (fun t => Z t ω) ∂μ) ≤ 4 * j * H * σ ^ 2 := by
  apply interlaced_second_moment μ hj H (σ ^ 2) Z A _ hA hQ _ hbound hDoob
  intro ω
  obtain ⟨m, hm, heq⟩ := (range (H + 1)).exists_mem_eq_sup' nonempty_range_add_one
    (fun m => (∑ t ∈ range m, Z t ω) ^ 2)
  exact ⟨m, by have := mem_range.mp hm; omega, heq⟩

end Collatz.WholeDescentBenford
