import DleenCollatz.WholeDescentBenford.Transfer

/-!
# Paper 23: prime and semiprime transfer, conditional on source inputs

The sieve/translation estimate is required for *every* event. It is not an
assumed empirical limit. Coupled-observable stability is a separate obligation;
for valuation tests it requires the paper's discarded-block integrability bound,
not just bounded-test coalescence.
-/

namespace Collatz.WholeDescentBenford

open Finset Filter
open scoped Topology Classical

noncomputable def Source.map (μ : Source) (f : ℕ → ℕ) : Source where
  mass E := μ.mass (f ⁻¹' E)
  nonneg _ := μ.nonneg _
  mono h := μ.mono (Set.preimage_mono h)
  subadd _ _ := μ.subadd _ _
  empty := μ.empty

/-- Uniform sampling in the real paper is represented by integer octave endpoints. -/
inductive ThinKind
  | primes
  | semiprimes
  | squarefreeSemiprimes
  deriving DecidableEq

def IsSemiprime (n : ℕ) : Prop := ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p * q

def IsSquarefreeSemiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ n = p * q

def ThinKind.accepts : ThinKind → ℕ → Prop
  | .primes => Nat.Prime
  | .semiprimes => IsSemiprime
  | .squarefreeSemiprimes => IsSquarefreeSemiprime

noncomputable def thinSource (kind : ThinKind) (X : ℕ) : Source :=
  uniformSource ((Ico X (2 * X)).filter kind.accepts)

/-- Classical source input, modeled on (thin-translate). All unformalized
prime-distribution information is visible in this structure. -/
structure ThinDistributionInput (kind : ThinKind) where
  coupling : ℕ → Source
  original : ℕ → ℕ → ℕ
  translated : ℕ → ℕ → ℕ
  original_law : ∀ X, (coupling X).map (original X) = thinSource kind X
  K : ℝ
  K_nonneg : 0 ≤ K
  error : ℕ → ℝ
  error_limit : Tendsto error atTop (𝓝 0)
  translate_bound : ∀ X E,
    (coupling X).mass ((translated X) ⁻¹' E) ≤
      K * Real.sqrt ((naturalSource (2 * X)).mass E) + error X

/-- The sieve upper bound suffices because the target empirical law is deterministic. -/
theorem translated_vanishes (kind : ThinKind) (h : ThinDistributionInput kind)
    {F : ℕ → ℝ} (hF : ConvergesInDensity F 0) :
    Vanishes h.coupling (fun X n => F (h.translated X n)) := by
  intro ε hε
  have hscale : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono (fun X => show X ≤ 2 * X by omega) tendsto_id
  have hbase := (hF ε hε).comp hscale
  have hbound := (hbase.sqrt.const_mul h.K).add h.error_limit
  simp only [Real.sqrt_zero, mul_zero, add_zero] at hbound
  apply squeeze_zero (fun X => (h.coupling X).nonneg _) _ hbound
  intro X
  simpa only [sub_zero, Function.comp_apply, Set.preimage_ofPred_eq] using h.translate_bound X {n | ε < |F n|}

/-- Transfer through a common future, including the unbounded-test stability obligation. -/
theorem thin_source_transfer (kind : ThinKind) (h : ThinDistributionInput kind)
    {F : ℕ → ℝ} (hF : ConvergesInDensity F 0)
    (hstable : Vanishes h.coupling
      (fun X n => F (h.original X n) - F (h.translated X n))) :
    Vanishes (thinSource kind) (fun _ n => F n) := by
  have hright := translated_vanishes kind h hF
  have hleft := hstable.add hright
  intro ε hε
  have heq : (fun X => (thinSource kind X).mass {n | ε < |F n|}) =
      (fun X => (h.coupling X).mass
        {n | ε < |F (h.original X n) - F (h.translated X n) + F (h.translated X n)|}) := by
    funext X
    rw [← h.original_law X]
    simp [Source.map]
  rw [heq]
  exact hleft ε hε

/-- A vanishing deterministic envelope outside a vanishing merger event proves stability. -/
theorem stability_of_good_event (μ : ℕ → Source) (F : ℕ → ℕ → ℝ)
    (bad : ℕ → Set ℕ) (error : ℕ → ℝ)
    (hb : Tendsto (fun X => (μ X).mass (bad X)) atTop (𝓝 0))
    (he : Tendsto error atTop (𝓝 0))
    (hgood : ∀ X n, n ∉ bad X → |F X n| ≤ error X) : Vanishes μ F := by
  intro ε hε
  apply squeeze_zero' (Filter.Eventually.of_forall (fun X => (μ X).nonneg _)) _ hb
  filter_upwards [(tendsto_order.1 he).2 ε hε] with X hX
  apply (μ X).mono
  intro n hn
  by_contra hnb
  have h := hgood X n hnb
  change ε < |F X n| at hn
  linarith

/-- Finite common-tail comparison for bounded observations, uniformly in the test. -/
theorem common_tail_sum_bound {α : Type*} (f g : ℕ → α) (test : α → ℝ)
    (N t : ℕ) (htest : ∀ x, |test x| ≤ 1)
    (hcommon : ∀ k, t ≤ k → k < N → f k = g k) :
    |(∑ k ∈ range N, test (f k)) - ∑ k ∈ range N, test (g k)| ≤ 2 * t := by
  rw [← sum_sub_distrib]
  calc
    |∑ k ∈ range N, (test (f k) - test (g k))| ≤
        ∑ k ∈ range N, |test (f k) - test (g k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range N, if k < t then (2 : ℝ) else 0 := by
      apply sum_le_sum
      intro k hk
      by_cases hkt : k < t
      · simp only [ite_eq_left hkt]
        exact (abs_sub _ _).trans (by linarith [htest (f k), htest (g k)])
      · rw [hcommon k (by omega) (mem_range.mp hk)]
        simp [hkt]
    _ ≤ ∑ k ∈ range t, (2 : ℝ) := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (by intro k hk; simp_all) (by intros; positivity)
    _ = 2 * t := by simp [mul_comm]

/-- Dividing the common-tail estimate gives the manuscript's `2t/τ` bound. -/
theorem common_tail_average_bound {α : Type*} (f g : ℕ → α) (test : α → ℝ)
    (N t : ℕ) (htest : ∀ x, |test x| ≤ 1)
    (hcommon : ∀ k, t ≤ k → k < N → f k = g k) :
    |(∑ k ∈ range N, test (f k)) / N - (∑ k ∈ range N, test (g k)) / N| ≤
      2 * t / N := by
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (common_tail_sum_bound f g test N t htest hcommon)
    (Nat.cast_nonneg _)

end Collatz.WholeDescentBenford
