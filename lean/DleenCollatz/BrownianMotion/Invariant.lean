import DleenCollatz.BrownianMotion.Core
import DleenCollatz.BrownianMotion.Density

/-! Invariant-set density existence from finite-bottom landing densities and a
proper fate law. These analytic inputs are hypotheses, never global declarations.
The truncation and density-gap argument is proved here. -/
namespace Collatz.BrownianMotion
open Filter Topology
noncomputable section

/-- The minimum limit law. `tail_density` is the discrete-law convergence on
upper tails; `total` rules out escape of mass. -/
structure FateLaw where
  p : ℕ → ℝ
  nonneg : ∀ r, 0 ≤ p r
  total : HasSum p 1
  tail_density : ∀ R, HasDensity {n | R < m n} (1 - ∑ r ∈ Finset.range (R + 1), p r)

def FateLaw.tail (law : FateLaw) (R : ℕ) : ℝ := 1 - ∑ r ∈ Finset.range (R + 1), law.p r

theorem FateLaw.tail_eq_tsum (law : FateLaw) (R : ℕ) :
    law.tail R = ∑' k : ℕ, law.p (k + (R + 1)) := by
  have h := law.total.summable.sum_add_tsum_nat_add (R + 1)
  rw [law.total.tsum_eq] at h
  unfold FateLaw.tail
  linarith

theorem FateLaw.tail_tendsto (law : FateLaw) : Tendsto law.tail atTop (𝓝 0) := by
  change Tendsto (fun R => 1 - ∑ r ∈ Finset.range (R + 1), law.p r) atTop (𝓝 0)
  have h := law.total.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa [FateLaw.tail, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

theorem FateLaw.tail_nonneg (law : FateLaw) (R : ℕ) : 0 ≤ law.tail R :=
  density_nonneg (law.tail_density R)

theorem FateLaw.cutoff_density (law : FateLaw) (R : ℕ) :
    HasDensity {n | m n ≤ R} (∑ r ∈ Finset.range (R + 1), law.p r) := by
  have h := density_compl (law.tail_density R)
  simpa only [Set.compl_ofPred, not_lt, sub_sub_cancel] using h

theorem FateLaw.cell_density_succ (law : FateLaw) (r : ℕ) :
    HasDensity {n | m n = r + 1} (law.p (r + 1)) := by
  have h := density_diff (law.cutoff_density (r + 1)) (law.cutoff_density r)
    (show {n | m n ≤ r} ⊆ {n | m n ≤ r + 1} from fun n hn => Nat.le_trans hn (Nat.le_succ r))
  have he : {n | m n ≤ r + 1} \ {n | m n ≤ r} = {n | m n = r + 1} := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  rw [he, Finset.sum_range_succ] at h
  simpa only [add_sub_cancel_left] using h

/-- Analytic landing input: the finite-bottom case of the density lemma.
It is substantially weaker than density existence for arbitrary invariant sets.
Deriving this from P01's timed landing law remains an analytic obligation. -/
structure FiniteLandingDensityInput : Prop where
  density : ∀ R A, InvariantAbove R A → (∀ n ∈ A, Enters R n) →
    ∃ a, HasDensity A a

/-- The density clause and exact `A'` error estimate of `thm:invariant`.
Only finite-entering sets are covered by the landing-density hypothesis. -/
theorem invariant_density (landing : FiniteLandingDensityInput) (law : FateLaw)
    {R₀ : ℕ} {A : Set ℕ} (hA : InvariantAbove R₀ A) :
    ∃ a a', HasDensity A a ∧ HasDensity (enteredPart R₀ A) a' ∧
      InvariantAbove R₀ (enteredPart R₀ A) ∧
      0 ≤ a - a' ∧ a - a' ≤ law.tail R₀ := by
  have hfinite (R : ℕ) : ∃ a, HasDensity (A ∩ {n | m n ≤ R}) a := by
    apply landing.density (max R₀ R)
    · intro n hn
      exact and_congr (hA n ((le_max_left _ _).trans_lt hn))
        (m_le_step_iff ((le_max_right _ _).trans_lt hn))
    · intro n hn
      exact (enters_iff_m_le _ _).2 (hn.2.trans (le_max_right _ _))
  have hE (R : ℕ) : HasDensity {n | m n ≤ R}ᶜ (law.tail R) := by
    simpa only [Set.compl_ofPred, not_le, FateLaw.tail] using law.tail_density R
  obtain ⟨a, ha, htrunc⟩ := density_of_truncations A (fun R => {n | m n ≤ R}) law.tail
    (by intro R S hRS n hn; exact hn.trans hRS) hE law.tail_tendsto hfinite
  obtain ⟨a', ha', hgap0, hgap⟩ := htrunc R₀
  refine ⟨a, a', ha, ?_, enteredPart_invariant hA, hgap0, hgap⟩
  simpa only [enteredPart_eq] using ha'

theorem invariant_density_gap_tsum (landing : FiniteLandingDensityInput) (law : FateLaw)
    {R₀ : ℕ} {A : Set ℕ} (hA : InvariantAbove R₀ A) :
    ∃ a a', HasDensity A a ∧ HasDensity (enteredPart R₀ A) a' ∧
      0 ≤ a - a' ∧ a - a' ≤ ∑' k : ℕ, law.p (k + (R₀ + 1)) := by
  obtain ⟨a, a', ha, ha', _, h0, h1⟩ := invariant_density landing law hA
  exact ⟨a, a', ha, ha', h0, by simpa only [law.tail_eq_tsum] using h1⟩

/-- When every member enters the bottom interval, there is no density gap. -/
theorem enteredPart_eq_self {R : ℕ} {A : Set ℕ} (h : ∀ n ∈ A, Enters R n) :
    enteredPart R A = A := by
  ext n
  exact ⟨And.left, fun hn => ⟨hn, h n hn⟩⟩

end
end Collatz.BrownianMotion
