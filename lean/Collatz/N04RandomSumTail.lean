import Collatz.N04ExcursionTail

/-!
# Adapted random-sum tail components

No independence of departures, offsets, or excursion lengths is assumed.
The finite covering is pathwise. The later-departure mark and its integrable
second-moment payment are retained. The mixture theorem permits arbitrary
past-selected offsets and deadlines. Actual canonical conditional-law and
moment adapters are still needed to combine these components into N04.
-/

namespace Collatz.N04RandomSumTail

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

/-- Pathwise one-big-jump covering. The pair is ordered so its first
excursion is known at the second departure. -/
theorem one_big_jump_cover (s : Finset ℕ) (R : ℕ → ℝ) (ε z cutoff : ℝ)
    (hdebit : 0 ≤ (1 - ε) * z)
    (htotal : z < ∑ i ∈ s, R i) :
    (∃ i ∈ s, (1 - ε) * z < R i) ∨
      (∃ i ∈ s, ∃ j ∈ s, i < j ∧ cutoff < R i ∧ cutoff < R j) ∨
      ε * z < ∑ i ∈ s, if R i ≤ cutoff then R i else 0 := by
  classical
  by_contra h
  have hbig : ∀ i ∈ s, R i ≤ (1 - ε) * z := by
    intro i hi
    by_contra hh
    exact h (Or.inl ⟨i, hi, lt_of_not_ge hh⟩)
  have hpair : ∀ i ∈ s, ∀ j ∈ s,
      i < j → ¬ (cutoff < R i ∧ cutoff < R j) := by
    intro i hi j hj hij hp
    exact h (Or.inr (Or.inl ⟨i, hi, j, hj, hij, hp.1, hp.2⟩))
  have hsmall : (∑ i ∈ s, if R i ≤ cutoff then R i else 0) ≤ ε * z := by
    by_contra hh
    exact h (Or.inr (Or.inr (lt_of_not_ge hh)))
  by_cases hex : ∃ i ∈ s, cutoff < R i
  · obtain ⟨i, hi, hlong⟩ := hex
    have hshort : ∀ j ∈ s, j ≠ i → R j ≤ cutoff := by
      intro j hj hji
      by_contra hh
      have hjlong := lt_of_not_ge hh
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact hpair j hj i hi hlt ⟨hjlong, hlong⟩
      · exact hpair i hi j hj hgt ⟨hlong, hjlong⟩
    have heq : (∑ j ∈ s, R j) =
        (∑ j ∈ s, if R j ≤ cutoff then R j else 0) + R i := by
      calc
        (∑ j ∈ s, R j) = ∑ j ∈ s,
            ((if R j ≤ cutoff then R j else 0) + if j = i then R i else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hji : j = i
          · subst j
            simp [not_le_of_gt hlong]
          · simp [hji, hshort j hj hji]
        _ = _ := by simp [Finset.sum_add_distrib, hi]
    have hb := hbig i hi
    linarith
  · have heq : (∑ i ∈ s, R i) =
        ∑ i ∈ s, if R i ≤ cutoff then R i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hs : R i ≤ cutoff := by
        by_contra hh
        exact hex ⟨i, hi, lt_of_not_ge hh⟩
      simp [hs]
    have hb : ∑ i ∈ s, R i ≤ (1 - ε) * z + ε * z := by
      rw [heq]
      linarith
    linarith

/-- Finite departure clock, with every departure included in the range. -/
def excursionSum {Ω : Type*} (M : Ω → ℕ) (R : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (M ω), R i ω

def markedSquare {Ω : Type*} (M : Ω → ℕ) (R : ℕ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  if ∃ i < M ω, t < R i ω then (M ω : ℝ) ^ 2 else 0

theorem excursion_le_sum {Ω : Type*} (M : Ω → ℕ) (R : ℕ → Ω → ℝ)
    (hR : ∀ i ω, 0 ≤ R i ω) (ω : Ω) {i : ℕ} (hi : i < M ω) :
    R i ω ≤ excursionSum M R ω := by
  exact Finset.single_le_sum (fun j _ => hR j ω) (Finset.mem_range.2 hi)

/-- The number of earlier marked departures, summed at their later
departure, is dominated by the full finite second-moment mark. -/
theorem later_pair_mark_bound {Ω : Type*} (M : Ω → ℕ) (R : ℕ → Ω → ℝ)
    (t : ℝ) (ω : Ω) :
    (∑ j ∈ Finset.range (M ω),
      ((Finset.range j).filter (fun i => t < R i ω)).card : ℝ) ≤
      markedSquare M R t ω := by
  classical
  by_cases hex : ∃ i < M ω, t < R i ω
  · simp only [markedSquare, ite_eq_left hex]
    have hcard j : (((Finset.range j).filter (fun i => t < R i ω)).card : ℝ) ≤ j := by
      have h := Finset.card_filter_le (Finset.range j) (fun i => t < R i ω)
      have hn : ((Finset.range j).filter (fun i => t < R i ω)).card ≤ j := by
        simpa only [Finset.card_range] using h
      exact_mod_cast hn
    calc
      _ ≤ ∑ j ∈ Finset.range (M ω), (M ω : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact (hcard j).trans (by exact_mod_cast (Finset.mem_range.1 hj).le)
      _ = (M ω : ℝ) ^ 2 := by simp [pow_two]
  · have hempty : ∀ j < M ω,
        (Finset.range j).filter (fun i => t < R i ω) = ∅ := by
      intro j hj
      apply Finset.eq_empty_iff_forall_notMem.2
      intro i hi
      obtain ⟨hi', hlong⟩ := Finset.mem_filter.1 hi
      exact hex ⟨i, (Finset.mem_range.1 hi').trans hj, hlong⟩
    have hz : (∑ j ∈ Finset.range (M ω),
        ((Finset.range j).filter (fun i => t < R i ω)).card : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [hempty j (Finset.mem_range.1 hj)]
    simp [hz, markedSquare, hex]

variable {Ω D : Type*} [MeasurableSpace Ω]

/-- Finite maximum and integrable M² pay every marked pair. -/
theorem marked_second_moment_tendsto_zero (μ : Measure Ω)
    (M : Ω → ℕ) (R : ℕ → Ω → ℝ) (hR : ∀ i ω, 0 ≤ R i ω)
    (hint : Integrable (fun ω => (M ω : ℝ) ^ 2) μ)
    (hmeas : ∀ t, AEStronglyMeasurable (markedSquare M R t) μ) :
    Tendsto (fun t => ∫ ω, markedSquare M R t ω ∂μ) atTop (𝓝 0) := by
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ᵐ ω ∂μ,
      ‖markedSquare M R t ω‖ ≤ (M ω : ℝ) ^ 2 := by
    exact Eventually.of_forall (fun t => ae_of_all _ (fun ω => by
      dsimp [markedSquare]
      split_ifs
      · have hsq : 0 ≤ (M ω : ℝ) ^ 2 := sq_nonneg _
        change |(M ω : ℝ) ^ 2| ≤ (M ω : ℝ) ^ 2
        rw [abs_of_nonneg hsq]
      · rw [abs_zero]
        exact sq_nonneg _))
  have hpoint : ∀ᵐ ω ∂μ,
      Tendsto (fun t : ℝ => markedSquare M R t ω) atTop (𝓝 0) := by
    apply ae_of_all
    intro ω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (excursionSum M R ω)] with t ht
    have hn : ¬ ∃ i < M ω, t < R i ω := by
      rintro ⟨i, hi, hlong⟩
      exact (not_lt_of_ge ((excursion_le_sum M R hR ω hi).trans ht)) hlong
    simp [markedSquare, hn]
  simpa using tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℝ)) (F := fun t => markedSquare M R t)
    (f := fun _ : Ω => (0 : ℝ)) (fun ω => (M ω : ℝ) ^ 2)
    (Eventually.of_forall hmeas) hbound hint hpoint

/-- Arbitrary random departure offsets and finite past deadlines are
legal in the mixture limit; the integrable active weight is retained. -/
theorem departure_mixture_limit (μ : Measure Ω)
    (φ : ℝ → D → ℝ) (d : Ω → D) (g deadline : Ω → ℝ) (c C : ℝ)
    (hC : 0 ≤ C)
    (hg : ∀ ω, 0 ≤ g ω) (hgint : Integrable g μ)
    (hφ : ∀ t d, 0 ≤ Real.sqrt t * φ t d)
    (hbound : ∀ t d, Real.sqrt t * φ t d ≤ C)
    (hlim : ∀ d, Tendsto (fun t => Real.sqrt t * φ t d) atTop (𝓝 c))
    (hmeas : ∀ t, AEStronglyMeasurable (fun ω =>
      if deadline ω ≤ t then g ω * (Real.sqrt t * φ t (d ω)) else 0) μ) :
    Tendsto (fun t => ∫ ω,
      (if deadline ω ≤ t then g ω * (Real.sqrt t * φ t (d ω)) else 0) ∂μ)
      atTop (𝓝 (c * ∫ ω, g ω ∂μ)) := by
  have hdom : ∀ᶠ t : ℝ in atTop, ∀ᵐ ω ∂μ,
      ‖if deadline ω ≤ t then g ω * (Real.sqrt t * φ t (d ω)) else 0‖ ≤
        C * g ω := by
    exact Eventually.of_forall (fun t => ae_of_all _ (fun ω => by
      dsimp
      split_ifs
      · have hp : 0 ≤ g ω * (Real.sqrt t * φ t (d ω)) :=
          mul_nonneg (hg ω) (hφ t (d ω))
        rw [abs_of_nonneg hp]
        nlinarith [hbound t (d ω), hg ω]
      · simpa using mul_nonneg hC (hg ω)))
  have hpoint : ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ =>
      if deadline ω ≤ t then g ω * (Real.sqrt t * φ t (d ω)) else 0)
      atTop (𝓝 (c * g ω)) := by
    apply ae_of_all
    intro ω
    have hh : Tendsto (fun t => g ω * (Real.sqrt t * φ t (d ω))) atTop
        (𝓝 (c * g ω)) := by
      simpa only [mul_comm] using (hlim (d ω)).const_mul (g ω)
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (deadline ω)] with t ht
    simp [ht]
  simpa only [integral_const_mul] using
    tendsto_integral_filter_of_dominated_convergence
      (l := (atTop : Filter ℝ)) (f := fun ω => c * g ω)
      (fun ω => C * g ω) (Eventually.of_forall hmeas) hdom (hgint.const_mul C) hpoint

/-- Integrable zero-level coast is negligible on the square-root scale. -/
theorem coast_tail_negligible (μ : Measure Ω) [IsFiniteMeasure μ]
    (coast : Ω → ℝ) (hcoast : ∀ ω, 0 ≤ coast ω)
    (hint : Integrable coast μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t => Real.sqrt t * μ.real {ω | ε * t < coast ω})
      atTop (𝓝 0) := by
  have hroot : Tendsto (fun t : ℝ => Real.sqrt t) atTop atTop :=
    Real.tendsto_sqrt_atTop
  have hupper : Tendsto (fun t : ℝ =>
      (∫ ω, coast ω ∂μ) / ε / Real.sqrt t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hroot
  apply squeeze_zero' ?_ ?_ hupper
  · exact Eventually.of_forall (fun t =>
      mul_nonneg (Real.sqrt_nonneg t) measureReal_nonneg)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hs := Real.sqrt_pos.2 ht
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hcoast) hint (ε * t)
    have hsub : {ω | ε * t < coast ω} ⊆ {ω | ε * t ≤ coast ω} := by
      intro ω hω
      change ε * t < coast ω at hω
      exact hω.le
    have hh := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub)
      (mul_nonneg hε.le ht.le)).trans hm
    apply (le_div_iff₀ hs).2
    apply (le_div_iff₀ hε).2
    calc
      Real.sqrt t * μ.real {ω | ε * t < coast ω} * Real.sqrt t * ε =
          ε * t * μ.real {ω | ε * t < coast ω} := by
            calc
              _ = (Real.sqrt t) ^ 2 * ε * μ.real {ω | ε * t < coast ω} := by ring
              _ = _ := by rw [Real.sq_sqrt ht.le]; ring
      _ ≤ ∫ x, coast x ∂μ := hh

end
end Collatz.N04RandomSumTail
