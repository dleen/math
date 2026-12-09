import DleenCollatz.BrownianMotion.Core
import DleenCollatz.BrownianMotion.GaussianSemigroup
import DleenCollatz.BrownianMotion.Invariant

/-! Relative landing comparison and its finite-chain minimum-tail decay engine.
The relative one-window approximation and the one-window passage bound are
analytic hypotheses. Relative-error multiplication and leakage accumulation
are proved explicitly; they are not fields of an assumed conclusion. -/
namespace Collatz.BrownianMotion
open Function WholeDescentBenford
noncomputable section
open scoped Classical

/-- Odd-only passage below `R`, starting at the odd part. -/
def SyracusePasses (R n : ℕ) : Prop := ∃ j, syracuse^[j] (oddPart n) ≤ R

theorem syracuse_passes_iff_minimum (R n : ℕ) : SyracusePasses R n ↔ m n ≤ R := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases hn : 0 < n
    · obtain ⟨k, hk⟩ := syracuse_iterate_reachable (oddPart_pos hn) (oddPart_odd hn) j
      have hh : minimum n ≤ syracuse^[j] (oddPart n) := by
        rw [← hk, ← minimum_oddPart hn]
        exact minimum_le _ _
      exact hh.trans hj
    · have hz : n = 0 := by omega
      subst n
      exact (minimum_le 0 0).trans (by simp)
  · intro h
    exact ⟨syracuseStop n, by simpa only [syracuse_stop_hits_minimum] using h⟩

/-- `cor:md-landing`'s single-window relative estimate. This structure is a
local analytic input; there is no declaration of an inhabitant. -/
structure RelativeLandingEstimate (value shell relative additive : ℝ) : Prop where
  lower : (1 - relative) * shell - additive ≤ value
  upper : value ≤ (1 + relative) * shell + additive

/-- First odd-only passage, totalized by zero on failure. -/
def syracusePassageTime (R n : ℕ) : ℕ :=
  if h : SyracusePasses R n then Nat.find h else 0

def syracuseLanding (R n : ℕ) : ℕ := syracuse^[syracusePassageTime R n] (oddPart n)

/-- The actual joint clock/landing expectation in a finite source window. -/
def jointPassageAverage (source : Finset ℕ) (R : ℕ) (Ψ : ℕ → ℕ → ℝ) : ℝ :=
  (∑ n ∈ source, if SyracusePasses R n then
    Ψ (syracusePassageTime R n) (syracuseLanding R n) else 0) / source.card

/-- Unproved joint relative passage input (`thm:md-joint`), stated for the
actual arithmetic passage expectation and a finite nonnegative kernel. A
source/threshold family may supply this structure with its explicit analytic
error parameters; no inhabitant is postulated here. -/
structure JointRelativePassageInput (source : Finset ℕ) (R : ℕ) where
  support : Finset (ℕ × ℕ)
  weight : ℕ × ℕ → ℝ
  weight_nonneg : ∀ p ∈ support, 0 ≤ weight p
  relative : ℝ
  additive : ℝ
  relative_nonneg : 0 ≤ relative
  additive_nonneg : 0 ≤ additive
  error : ∀ Ψ : ℕ → ℕ → ℝ, (∀ j P, |Ψ j P| ≤ 1) →
    |jointPassageAverage source R Ψ - ∑ p ∈ support, Ψ p.1 p.2 * weight p| ≤
      relative * (∑ p ∈ support, |Ψ p.1 p.2| * weight p) + additive

/-- `cor:md-landing` in a single window is the clock-constant specialization
of the joint relative input. Nonnegativity of the landing test removes the
absolute value in the error's kernel mass. -/
theorem relative_landing_of_joint {source : Finset ℕ} {R : ℕ}
    (input : JointRelativePassageInput source R) (g : ℕ → ℝ)
    (hg0 : ∀ P, 0 ≤ g P) (hg1 : ∀ P, g P ≤ 1) :
    RelativeLandingEstimate (jointPassageAverage source R (fun _ P => g P))
      (∑ p ∈ input.support, g p.2 * input.weight p) input.relative input.additive := by
  have h := input.error (fun _ P => g P) (fun _ P => by rw [abs_of_nonneg (hg0 P)]; exact hg1 P)
  simp only [abs_of_nonneg (hg0 _)] at h
  constructor
  · have hh := (abs_le.1 h).1
    nlinarith
  · have hh := (abs_le.1 h).2
    nlinarith

/-- Two sources share the same shell law, so their landing tests can be
compared relatively. This is the precise one-window step used in the chain. -/
theorem relative_landing_comparison {u v H e δ : ℝ} (he : 0 ≤ e) (he1 : e < 1)
    (hu : RelativeLandingEstimate u H e δ) (hv : RelativeLandingEstimate v H e δ) :
    (1 - e) / (1 + e) * v - 2 * δ / (1 + e) ≤ u ∧
      u ≤ (1 + e) / (1 - e) * v + 2 * δ / (1 - e) := by
  have hp : 0 < 1 + e := by linarith
  have hm : 0 < 1 - e := by linarith
  constructor
  · have hb : (1 - e) * v - 2 * δ ≤ u * (1 + e) := by
      nlinarith [hu.lower, hv.upper]
    convert (div_le_iff₀ hp).2 hb using 1; field_simp
  · have hb : u * (1 - e) ≤ (1 + e) * v + 2 * δ := by
      nlinarith [hu.upper, hv.lower]
    convert (le_div_iff₀ hm).2 hb using 1; field_simp

/-- Multi-window relative landing transport for an arbitrary landing test.
The two local sources use the same shell functional in every window. -/
theorem md_landing_iteration (value shell e δ : ℕ → ℝ)
    (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, e i < 1)
    (hleft : ∀ i, RelativeLandingEstimate (value (i + 1)) (shell i) (e i) (δ i))
    (hright : ∀ i, RelativeLandingEstimate (value i) (shell i) (e i) (δ i)) (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - e i) / (1 + e i)) * value 0 -
        propagatedError (fun i => (1 - e i) / (1 + e i)) (fun i => 2 * δ i / (1 + e i)) k ≤ value k ∧
    value k ≤ (∏ i ∈ Finset.range k, (1 + e i) / (1 - e i)) * value 0 +
        propagatedError (fun i => (1 + e i) / (1 - e i)) (fun i => 2 * δ i / (1 - e i)) k := by
  have hlocal (i : ℕ) := relative_landing_comparison (he0 i) (he1 i) (hleft i) (hright i)
  constructor
  · exact multi_window_lower value _ _
      (fun i => div_nonneg (by linarith [he1 i]) (by linarith [he0 i]))
      (fun i => (hlocal i).1) k
  · exact multi_window_upper value _ _
      (fun i => div_nonneg (by linarith [he0 i]) (by linarith [he1 i]))
      (fun i => (hlocal i).2) k

/-- Passage failure plus continuation landing is enough to propagate the
minimum tail. Only the local source comparison is used. -/
theorem landing_failure_step {f next pass u v H e δ : ℝ}
    (he : 0 ≤ e) (he1 : e < 1) (hdecomp : f ≤ pass + u) (hnext : v ≤ next)
    (hu : RelativeLandingEstimate u H e δ) (hv : RelativeLandingEstimate v H e δ) :
    f ≤ ((1 + e) / (1 - e)) * next + (pass + 2 * δ / (1 - e)) := by
  have h := (relative_landing_comparison he he1 hu hv).2
  have hp : 0 ≤ (1 + e) / (1 - e) := div_nonneg (by linarith) (by linarith)
  have hn := mul_le_mul_of_nonneg_left hnext hp
  linarith

theorem relative_product_bound (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 + e i)) ≤ Real.exp (∑ i ∈ Finset.range k, e i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    exact mul_le_mul ih (by linarith [Real.add_one_le_exp (e k)])
      (by linarith [he k]) (Real.exp_nonneg _)

theorem propagatedError_bound (e δ : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    (hδ : ∀ i, 0 ≤ δ i) (k : ℕ) :
    propagatedError (fun i => 1 + e i) δ k ≤
      (∏ i ∈ Finset.range k, (1 + e i)) * (∑ i ∈ Finset.range k, δ i) := by
  induction k with
  | zero => simp [propagatedError]
  | succ k ih =>
    have hp : 1 ≤ ∏ i ∈ Finset.range k, (1 + e i) :=
      Finset.one_le_prod₀ (fun i _ => by linarith [he i])
    have hc : 1 ≤ 1 + e k := by linarith [he k]
    have hstep := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + e k)
    have hmass : δ k ≤ ((∏ i ∈ Finset.range k, (1 + e i)) * (1 + e k)) * δ k := by
      exact le_mul_of_one_le_left (hδ k) (one_le_mul_of_one_le_of_one_le hp hc)
    simp only [propagatedError, Finset.prod_range_succ, Finset.sum_range_succ]
    nlinarith

/-- Whole-chain minimum-tail bound. Summable relative errors cost an
exponential of their sum; summable leakage stays additive inside that factor.
This is the iteration proof behind `cor:md-landing` and `cor:md-tail`. -/
theorem relative_chain_tail_bound (f e δ : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    (hδ : ∀ i, 0 ≤ δ i) (hf0 : 0 ≤ f 0)
    (hstep : ∀ i, f (i + 1) ≤ (1 + e i) * f i + δ i)
    (k : ℕ) (E D : ℝ) (hE : ∑ i ∈ Finset.range k, e i ≤ E)
    (hD : ∑ i ∈ Finset.range k, δ i ≤ D) :
    f k ≤ Real.exp E * (f 0 + D) := by
  have h := multi_window_upper f (fun i => 1 + e i) δ (fun i => by linarith [he i]) hstep k
  have herr := propagatedError_bound e δ he hδ k
  have hprod := (relative_product_bound e he k).trans (Real.exp_le_exp.mpr hE)
  have hsum : 0 ≤ f 0 + ∑ i ∈ Finset.range k, δ i :=
    add_nonneg hf0 (Finset.sum_nonneg (fun i _ => hδ i))
  calc
    f k ≤ (∏ i ∈ Finset.range k, (1 + e i)) * (f 0 + ∑ i ∈ Finset.range k, δ i) := by nlinarith
    _ ≤ Real.exp E * (f 0 + ∑ i ∈ Finset.range k, δ i) := mul_le_mul_of_nonneg_right hprod hsum
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg E)

/-- Concrete log-power decay from the landing-chain estimates. Arbitrary
`A > 0` is available whenever the local passage input supplies that exponent. -/
theorem minimum_tail_decay_from_landing (f e δ : ℕ → ℝ)
    (he : ∀ i, 0 ≤ e i) (hδ : ∀ i, 0 ≤ δ i) (hf0 : 0 ≤ f 0)
    (hstep : ∀ i, f (i + 1) ≤ (1 + e i) * f i + δ i)
    (k : ℕ) (R A C₀ C₁ E : ℝ)
    (hE : ∑ i ∈ Finset.range k, e i ≤ E)
    (hbase : f 0 ≤ C₀ / (Real.log R) ^ A)
    (hleak : ∑ i ∈ Finset.range k, δ i ≤ C₁ / (Real.log R) ^ A) :
    f k ≤ (Real.exp E * (C₀ + C₁)) / (Real.log R) ^ A := by
  have h := relative_chain_tail_bound f e δ he hδ hf0 hstep k E _ hE hleak
  calc
    f k ≤ Real.exp E * (f 0 + C₁ / (Real.log R) ^ A) := h
    _ ≤ Real.exp E * (C₀ / (Real.log R) ^ A + C₁ / (Real.log R) ^ A) :=
      mul_le_mul_of_nonneg_left (add_le_add hbase le_rfl) (Real.exp_nonneg E)
    _ = _ := by ring

/-- Odd octave used for the paper's `W_Y` (integer source parameters). -/
def oddOctave (Y : ℕ) : Finset ℕ := (Finset.Ico Y (2 * Y)).filter Odd

def oddMinimumTail (Y R : ℕ) : ℝ :=
  (((oddOctave Y).filter (fun n => R < m n)).card : ℝ) / (oddOctave Y).card

theorem oddMinimumTail_nonneg (Y R : ℕ) : 0 ≤ oddMinimumTail Y R := by
  unfold oddMinimumTail
  positivity

/-- Exact arithmetic link between nonpassage and the minimum-tail event. -/
theorem oddMinimumTail_eq_nonpassage (Y R : ℕ) :
    oddMinimumTail Y R =
      (((oddOctave Y).filter (fun n => ¬ SyracusePasses R n)).card : ℝ) / (oddOctave Y).card := by
  simp only [syracuse_passes_iff_minimum, not_le, oddMinimumTail]

/-- Local data supplied by the relative P01 landing law along a finite chain.
The field `split` is the failure/landing decomposition, not a whole-chain
bound. `base`, `relative_budget` and `leakage_budget` below remain separately
visible obligations, so a theorem cannot silently assume its own tail bound. -/
structure LandingChain (Y R : ℕ) where
  length : ℕ
  failure : ℕ → ℝ
  landingLeft : ℕ → ℝ
  landingRight : ℕ → ℝ
  shell : ℕ → ℝ
  relative : ℕ → ℝ
  additive : ℕ → ℝ
  passageFailure : ℕ → ℝ
  top : failure length = oddMinimumTail Y R
  failure_nonneg : ∀ i, 0 ≤ failure i
  relative_nonneg : ∀ i, 0 ≤ relative i
  relative_lt_one : ∀ i, relative i < 1
  additive_nonneg : ∀ i, 0 ≤ additive i
  passage_nonneg : ∀ i, 0 ≤ passageFailure i
  left_law : ∀ i, RelativeLandingEstimate (landingLeft i) (shell i) (relative i) (additive i)
  right_law : ∀ i, RelativeLandingEstimate (landingRight i) (shell i) (relative i) (additive i)
  split : ∀ i, failure (i + 1) ≤ passageFailure i + landingLeft i
  continuation : ∀ i, landingRight i ≤ failure i

def LandingChain.error {Y R : ℕ} (chain : LandingChain Y R) (i : ℕ) : ℝ :=
  (1 + chain.relative i) / (1 - chain.relative i) - 1

def LandingChain.leakage {Y R : ℕ} (chain : LandingChain Y R) (i : ℕ) : ℝ :=
  chain.passageFailure i + 2 * chain.additive i / (1 - chain.relative i)

theorem LandingChain.error_nonneg {Y R : ℕ} (chain : LandingChain Y R) (i : ℕ) :
    0 ≤ chain.error i := by
  unfold LandingChain.error
  have hp : 0 < 1 - chain.relative i := by linarith [chain.relative_lt_one i]
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hp).2
  linarith [chain.relative_nonneg i]

theorem LandingChain.leakage_nonneg {Y R : ℕ} (chain : LandingChain Y R) (i : ℕ) :
    0 ≤ chain.leakage i := by
  unfold LandingChain.leakage
  exact add_nonneg (chain.passage_nonneg i) (div_nonneg
    (mul_nonneg (by norm_num) (chain.additive_nonneg i))
    (by linarith [chain.relative_lt_one i]))

theorem LandingChain.step {Y R : ℕ} (chain : LandingChain Y R) (i : ℕ) :
    chain.failure (i + 1) ≤ (1 + chain.error i) * chain.failure i + chain.leakage i := by
  have h := landing_failure_step (chain.relative_nonneg i) (chain.relative_lt_one i)
    (chain.split i) (chain.continuation i) (chain.left_law i) (chain.right_law i)
  simpa only [LandingChain.error, LandingChain.leakage, add_sub_cancel] using h

/-- `cor:md-tail`, with the arithmetic sampling and each analytic chain budget
explicit. The conclusion is derived from local landing laws, rather than
assumed as an unexplained failure recurrence. -/
theorem odd_minimum_tail_from_relative_landing {Y R : ℕ} (chain : LandingChain Y R)
    (A C₀ C₁ E : ℝ)
    (relative_budget : ∑ i ∈ Finset.range chain.length, chain.error i ≤ E)
    (base : chain.failure 0 ≤ C₀ / (Real.log R) ^ A)
    (leakage_budget : ∑ i ∈ Finset.range chain.length, chain.leakage i ≤ C₁ / (Real.log R) ^ A) :
    oddMinimumTail Y R ≤ (Real.exp E * (C₀ + C₁)) / (Real.log R) ^ A := by
  rw [← chain.top]
  exact minimum_tail_decay_from_landing chain.failure chain.error chain.leakage
    chain.error_nonneg chain.leakage_nonneg (chain.failure_nonneg 0) chain.step
    chain.length R A C₀ C₁ E relative_budget base leakage_budget

/-- The geometric-series budget used when logarithmic source scales grow
geometrically. Its bound is independent of the number of windows. -/
theorem geometric_window_budget (e : ℕ → ℝ) {C q : ℝ}
    (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) (he : ∀ i, e i ≤ C * q ^ i) (k : ℕ) :
    ∑ i ∈ Finset.range k, e i ≤ C / (1 - q) := by
  calc
    _ ≤ ∑ i ∈ Finset.range k, C * q ^ i := Finset.sum_le_sum (fun i _ => he i)
    _ = C * ∑ i ∈ Finset.range k, q ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ C * ∑' i : ℕ, q ^ i := mul_le_mul_of_nonneg_left
      (Summable.sum_le_tsum (Finset.range k) (fun i _ => pow_nonneg hq0 i)
        (hasSum_geometric_of_lt_one hq0 hq1).summable) hC
    _ = C / (1 - q) := by rw [(hasSum_geometric_of_lt_one hq0 hq1).tsum_eq, div_eq_mul_inv]

/-- Remaining analytic data for the relative landing argument. The input gives
local landing comparisons, a terminal passage estimate, and summable window
budgets. It does not contain a minimum-tail conclusion. -/
structure RelativeLandingInput where
  chain : ∀ Y R : ℕ, 2 ≤ R → R ≤ Y → LandingChain Y R
  budgets : ∀ A : ℝ, 0 < A → ∃ C₀ C₁ E : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ Y R : ℕ, ∀ hR : 2 ≤ R, ∀ hY : R ≤ Y,
      let c := chain Y R hR hY
      (∑ i ∈ Finset.range c.length, c.error i ≤ E) ∧
      c.failure 0 ≤ C₀ / (Real.log R) ^ A ∧
      (∑ i ∈ Finset.range c.length, c.leakage i ≤ C₁ / (Real.log R) ^ A)

/-- Uniform minimum-tail decay on odd octaves, with the exact quantifier order
of `cor:md-tail`, from explicit relative-landing analytic obligations. -/
theorem md_tail (input : RelativeLandingInput) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y R : ℕ, 2 ≤ R → R ≤ Y →
      oddMinimumTail Y R ≤ C / (Real.log R) ^ A := by
  obtain ⟨C₀, C₁, E, hC₀, hC₁, hbudget⟩ := input.budgets A hA
  refine ⟨Real.exp E * (C₀ + C₁) + 1, by positivity, ?_⟩
  intro Y R hR hY
  obtain ⟨he, hb, hl⟩ := hbudget Y R hR hY
  have h := odd_minimum_tail_from_relative_landing (input.chain Y R hR hY) A C₀ C₁ E he hb hl
  apply h.trans
  apply div_le_div_of_nonneg_right (by linarith)
  exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))) A

/-- Transfer of the uniform tail estimate to the discrete minimum masses.
The odd-source convergence is displayed explicitly; deriving it from the
natural-density fate law is a separate source-transfer obligation. -/
theorem minimum_law_tail_decay (input : RelativeLandingInput) (law : FateLaw)
    (odd_limit : ∀ R, Filter.Tendsto (fun Y => oddMinimumTail Y R) Filter.atTop (nhds (law.tail R)))
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 2 ≤ R →
      (∑' k : ℕ, law.p (k + (R + 1))) ≤ C / (Real.log R) ^ A := by
  obtain ⟨C, hC, hbound⟩ := md_tail input A hA
  refine ⟨C, hC, fun R hR => ?_⟩
  rw [← law.tail_eq_tsum]
  apply le_of_tendsto (odd_limit R)
  filter_upwards [Filter.eventually_ge_atTop R] with Y hY
  exact hbound Y R hR hY

end
end Collatz.BrownianMotion
