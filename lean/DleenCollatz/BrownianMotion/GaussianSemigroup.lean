import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The actual Gaussian convolution semigroup (including variance zero),
and finite-window comparison with exact propagated relative and additive errors. -/
namespace Collatz.BrownianMotion

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

/-- Bounded Borel tests suffice for both tails and landing tests. -/
def BoundedTest (F : ℝ → ℝ) : Prop := Measurable F ∧ ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C

/-- Convolution against the centered Gaussian measure of variance `a`.
For `a > 0` this is precisely integration against the usual density `φ_a`.
At zero it is the identity kernel. -/
def gaussianConv (a : ℝ≥0) (F : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ w, F (h - w) ∂gaussianReal 0 a

private theorem test_integrable {F : ℝ → ℝ} (hF : BoundedTest F)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (h : ℝ) :
    Integrable (fun w => F (h - w)) ν := by
  obtain ⟨hm, C, hC⟩ := hF
  exact Integrable.of_bound (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    C (Filter.Eventually.of_forall fun w => hC (h - w))

theorem gaussian_measure_semigroup (a b : ℝ≥0) :
    (gaussianReal 0 a) ∗ (gaussianReal 0 b) = gaussianReal 0 (a + b) := by
  simpa using (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := a) (v₂ := b))

theorem gaussianConv_semigroup (a b : ℝ≥0) {F : ℝ → ℝ} (hF : BoundedTest F) (h : ℝ) :
    gaussianConv a (gaussianConv b F) h = gaussianConv (a + b) F h := by
  symm
  unfold gaussianConv
  rw [← gaussian_measure_semigroup a b, integral_conv]
  · congr 1
    funext w
    congr 1
    funext v
    congr 1
    ring
  · rw [gaussian_measure_semigroup]
    exact test_integrable hF _ h

theorem gaussianConv_const (a : ℝ≥0) (c h : ℝ) : gaussianConv a (fun _ => c) h = c := by
  simp [gaussianConv]

theorem gaussianConv_zero (F : ℝ → ℝ) (h : ℝ) : gaussianConv 0 F h = F h := by
  simp [gaussianConv]

theorem gaussianConv_mono (a : ℝ≥0) {F G : ℝ → ℝ}
    (hF : BoundedTest F) (hG : BoundedTest G) (hFG : ∀ x, F x ≤ G x) (h : ℝ) :
    gaussianConv a F h ≤ gaussianConv a G h :=
  integral_mono (test_integrable hF _ h) (test_integrable hG _ h) (fun w => hFG (h - w))

theorem gaussianConv_affine (a : ℝ≥0) {F : ℝ → ℝ} (hF : BoundedTest F)
    (c e h : ℝ) : gaussianConv a (fun x => c * F x + e) h = c * gaussianConv a F h + e := by
  simp only [gaussianConv]
  rw [integral_add ((test_integrable hF _ h).const_mul c) (integrable_const e),
    integral_const_mul]
  simp

theorem BoundedTest.affine {F : ℝ → ℝ} (hF : BoundedTest F) (c e : ℝ) :
    BoundedTest (fun x => c * F x + e) := by
  refine ⟨(measurable_const.mul hF.1).add measurable_const, ?_⟩
  obtain ⟨C, hC⟩ := hF.2
  refine ⟨|c| * C + |e|, fun x => ?_⟩
  calc
    _ ≤ ‖c * F x‖ + ‖e‖ := norm_add_le _ _
    _ ≤ _ := by simpa only [norm_mul, Real.norm_eq_abs] using
      add_le_add (mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)) le_rfl

/-- Comparison of two admissible sources through a shared shell model. The
input is the relative shell approximation, not the desired source comparison.
The exact ratios avoid hiding a small-error restriction in big-O notation. -/
theorem one_window_comparison (a : ℝ≥0) {Q H : ℝ → ℝ}
    (hQ : BoundedTest Q) (hH : BoundedTest H) (e δ : ℝ) (he : e < 1)
    (hlo : ∀ h, (1 - e) * H h - δ ≤ Q h)
    (hhi : ∀ h, Q h ≤ (1 + e) * H h + δ)
    (q model h : ℝ) (hmodel : model = gaussianConv a H h)
    (hqlo : (1 - e) * model - δ ≤ q) (hqhi : q ≤ (1 + e) * model + δ)
    (he0 : 0 ≤ e) :
    (1 - e) / (1 + e) * gaussianConv a Q h - 2 * δ / (1 + e) ≤ q ∧
      q ≤ (1 + e) / (1 - e) * gaussianConv a Q h + 2 * δ / (1 - e) := by
  have bounds (c d : ℝ) : BoundedTest (fun x => c * H x + d) := hH.affine c d
  have hl := gaussianConv_mono a (bounds (1 - e) (-δ)) hQ
    (fun x => by simpa only [sub_eq_add_neg] using hlo x) h
  have hu := gaussianConv_mono a hQ (bounds (1 + e) δ) hhi h
  rw [gaussianConv_affine a hH, ← hmodel] at hl hu
  have hminus : 0 < 1 - e := by linarith
  have hplus : 0 < 1 + e := by linarith
  constructor
  · have hb : (1 - e) * gaussianConv a Q h - 2 * δ ≤ q * (1 + e) := by nlinarith
    convert (div_le_iff₀ hplus).2 hb using 1; field_simp
  · have hb : q * (1 - e) ≤ (1 + e) * gaussianConv a Q h + 2 * δ := by nlinarith
    apply (le_div_iff₀ hminus).2 at hb
    convert hb using 1; field_simp

/-- Exact finite-window error iteration. Products accumulate relative errors;
additive errors are weighted by the subsequent products. -/
def propagatedError (c e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => c k * propagatedError c e k + e k

theorem multi_window_upper (q : ℕ → ℝ) (c e : ℕ → ℝ)
    (hc : ∀ k, 0 ≤ c k) (hq : ∀ k, q (k + 1) ≤ c k * q k + e k) (k : ℕ) :
    q k ≤ (∏ i ∈ Finset.range k, c i) * q 0 + propagatedError c e k := by
  induction k with
  | zero => simp [propagatedError]
  | succ k ih =>
    calc
      _ ≤ c k * q k + e k := hq k
      _ ≤ c k * ((∏ i ∈ Finset.range k, c i) * q 0 + propagatedError c e k) + e k :=
        add_le_add (mul_le_mul_of_nonneg_left ih (hc k)) le_rfl
      _ = _ := by simp only [Finset.prod_range_succ, propagatedError]; ring

theorem multi_window_lower (q : ℕ → ℝ) (c e : ℕ → ℝ)
    (hc : ∀ k, 0 ≤ c k) (hq : ∀ k, c k * q k - e k ≤ q (k + 1)) (k : ℕ) :
    (∏ i ∈ Finset.range k, c i) * q 0 - propagatedError c e k ≤ q k := by
  have h := multi_window_upper (fun i => -q i) c e hc (fun i => by nlinarith [hq i]) k
  linarith

/-- `cor:md-tail`'s iteration step: a relative landing transfer plus a
one-window passage failure bound gives the whole-chain minimum-tail bound. -/
theorem minimum_tail_iteration (failure relative leakage : ℕ → ℝ)
    (hrel : ∀ i, 0 ≤ relative i)
    (hstep : ∀ i, failure (i + 1) ≤ relative i * failure i + leakage i)
    (k : ℕ) :
    failure k ≤ (∏ i ∈ Finset.range k, relative i) * failure 0 +
      propagatedError relative leakage k :=
  multi_window_upper failure relative leakage hrel hstep k

theorem gaussianConv_boundedTest (a : ℝ≥0) {F : ℝ → ℝ} (hF : BoundedTest F) :
    BoundedTest (gaussianConv a F) := by
  constructor
  · exact (hF.1.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  · obtain ⟨C, hC⟩ := hF.2
    refine ⟨C, fun h => ?_⟩
    simpa [gaussianConv] using
      (norm_integral_le_of_norm_le_const (μ := gaussianReal 0 a)
        (Filter.Eventually.of_forall (fun w => hC (h - w))))

/-- Nested Gaussian windows, in their actual functional form. -/
def gaussianWindows (a : ℕ → ℝ≥0) (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => F
  | k + 1 => gaussianConv (a k) (gaussianWindows a F k)

theorem gaussianWindows_eq (a : ℕ → ℝ≥0) {F : ℝ → ℝ} (hF : BoundedTest F) (k : ℕ) :
    gaussianWindows a F k = gaussianConv (∑ i ∈ Finset.range k, a i) F := by
  induction k with
  | zero => funext h; simp [gaussianWindows, gaussianConv_zero]
  | succ k ih =>
    funext h
    rw [gaussianWindows, ih, gaussianConv_semigroup _ _ hF, Finset.sum_range_succ, add_comm]

/-- Functional multi-window upper comparison: Gaussian variances add while
relative multipliers and additive errors propagate exactly. -/
theorem multi_gaussian_window_upper (Q : ℕ → ℝ → ℝ) (a : ℕ → ℝ≥0) (c e : ℕ → ℝ)
    (hQ : ∀ k, BoundedTest (Q k)) (hc : ∀ k, 0 ≤ c k)
    (hstep : ∀ k h, Q (k + 1) h ≤ c k * gaussianConv (a k) (Q k) h + e k)
    (k : ℕ) (h : ℝ) :
    Q k h ≤ (∏ i ∈ Finset.range k, c i) *
      gaussianConv (∑ i ∈ Finset.range k, a i) (Q 0) h + propagatedError c e k := by
  induction k generalizing h with
  | zero => simp [gaussianConv_zero, propagatedError]
  | succ k ih =>
    have hbase := gaussianConv_boundedTest (∑ i ∈ Finset.range k, a i) (hQ 0)
    have hi := gaussianConv_mono (a k) (hQ k)
      (hbase.affine (∏ i ∈ Finset.range k, c i) (propagatedError c e k)) ih h
    rw [gaussianConv_affine _ hbase, gaussianConv_semigroup _ _ (hQ 0)] at hi
    have hmul := mul_le_mul_of_nonneg_left hi (hc k)
    have hsum : a k + ∑ i ∈ Finset.range k, a i = ∑ i ∈ Finset.range (k + 1), a i := by
      rw [Finset.sum_range_succ, add_comm]
    rw [hsum] at hmul
    have hs := hstep k h
    simp only [Finset.prod_range_succ, propagatedError]
    nlinarith

/-- Functional lower comparison, with the same exact error recurrence. -/
theorem multi_gaussian_window_lower (Q : ℕ → ℝ → ℝ) (a : ℕ → ℝ≥0) (c e : ℕ → ℝ)
    (hQ : ∀ k, BoundedTest (Q k)) (hc : ∀ k, 0 ≤ c k)
    (hstep : ∀ k h, c k * gaussianConv (a k) (Q k) h - e k ≤ Q (k + 1) h)
    (k : ℕ) (h : ℝ) :
    (∏ i ∈ Finset.range k, c i) * gaussianConv (∑ i ∈ Finset.range k, a i) (Q 0) h -
      propagatedError c e k ≤ Q k h := by
  induction k generalizing h with
  | zero => simp [gaussianConv_zero, propagatedError]
  | succ k ih =>
    have hbase := gaussianConv_boundedTest (∑ i ∈ Finset.range k, a i) (hQ 0)
    have hi := gaussianConv_mono (a k)
      (hbase.affine (∏ i ∈ Finset.range k, c i) (-propagatedError c e k)) (hQ k)
      (fun x => by simpa only [sub_eq_add_neg] using ih x) h
    rw [gaussianConv_affine _ hbase, gaussianConv_semigroup _ _ (hQ 0)] at hi
    have hmul := mul_le_mul_of_nonneg_left hi (hc k)
    have hsum : a k + ∑ i ∈ Finset.range k, a i = ∑ i ∈ Finset.range (k + 1), a i := by
      rw [Finset.sum_range_succ, add_comm]
    rw [hsum] at hmul
    have hs := hstep k h
    simp only [Finset.prod_range_succ, propagatedError]
    nlinarith

end
end Collatz.BrownianMotion
