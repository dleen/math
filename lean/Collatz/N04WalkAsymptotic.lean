import Collatz.N04WalkTail

/-!
# Exact central-binomial and shifted-walk tail asymptotics

The analytic asymptotic is proved from mathlib's Wallis limit, rather than
assuming an asymptotic for the walk. The remaining stochastic input is the
exact reflection count for `K+1`, stated explicitly in the last theorem.
-/

namespace Collatz.N04WalkAsymptotic

noncomputable section

open Filter MeasureTheory
open scoped Topology

def centralProbability (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n

theorem centralProbability_nonneg (n : ℕ) : 0 ≤ centralProbability n := by
  unfold centralProbability
  positivity

theorem central_factorial_identity (n : ℕ) :
    (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) ^ 2 = ((2 * n).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n)
    (by omega : n ≤ 2 * n)
  have hn : 2 * n - n = n := by omega
  simpa only [hn, ← Nat.centralBinom_eq_two_mul_choose, pow_two, Nat.cast_mul, mul_assoc]
    using congrArg (fun m : ℕ => (m : ℝ)) h

theorem centralProbability_sq_wallis (n : ℕ) :
    centralProbability n ^ 2 * Real.Wallis.W n = 1 / (2 * (n : ℝ) + 1) := by
  have hp : (2 : ℝ) ^ (4 * n) = ((4 : ℝ) ^ n) ^ 2 := by
    rw [show 4 * n = 2 * (n * 2) by omega, pow_mul]
    norm_num
    rw [pow_mul]
  have hf := central_factorial_identity n
  rw [Real.Wallis.W_eq_factorial_ratio, hp, ← hf]
  unfold centralProbability
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hfour : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hcentral : (n.centralBinom : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero n
  field_simp [hn, hfour, hden, hcentral]

theorem central_normalized_square (n : ℕ) :
    (Real.sqrt (n : ℝ) * centralProbability n) ^ 2 =
      ((n : ℝ) / (2 * n + 1)) / Real.Wallis.W n := by
  apply (eq_div_iff (ne_of_gt (Real.Wallis.W_pos n))).2
  calc
    (Real.sqrt (n : ℝ) * centralProbability n) ^ 2 * Real.Wallis.W n =
        (n : ℝ) * (centralProbability n ^ 2 * Real.Wallis.W n) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    _ = (n : ℝ) / (2 * n + 1) := by
      rw [centralProbability_sq_wallis]
      ring

theorem central_probability_limit :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * centralProbability n) atTop
      (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hquot := Stirling.tendsto_self_div_two_mul_self_add_one.div
    Real.Wallis.tendsto_W_nhds_pi_div_two (ne_of_gt Real.pi_div_two_pos)
  have hsquare : Tendsto (fun n : ℕ =>
      (Real.sqrt (n : ℝ) * centralProbability n) ^ 2) atTop (𝓝 (1 / Real.pi)) := by
    convert hquot using 1
    · funext n
      exact central_normalized_square n
    · field_simp [ne_of_gt Real.pi_pos]
  have hroot := hsquare.sqrt
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at hroot
  apply hroot.congr'
  exact Eventually.of_forall (fun n => Real.sqrt_sq
    (mul_nonneg (Real.sqrt_nonneg _) (centralProbability_nonneg n)))

def halfFloor (t : ℝ) : ℕ := ⌊t / 2⌋₊

theorem halfFloor_tendsto : Tendsto halfFloor atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (2 * (n : ℝ))] with t ht
  exact (Nat.le_floor_iff (by nlinarith : (0 : ℝ) ≤ t / 2)).2 (by linarith)

theorem halfFloor_error {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - 2 * (halfFloor t : ℝ) ∧ t - 2 * (halfFloor t : ℝ) ≤ 2 := by
  have hlo := Nat.floor_le (show (0 : ℝ) ≤ t / 2 by positivity)
  have hup := Nat.lt_floor_add_one (t / 2)
  dsimp [halfFloor]
  constructor <;> linarith

theorem deadline_div_halfFloor_limit :
    Tendsto (fun t : ℝ => t / (halfFloor t : ℝ)) atTop (𝓝 2) := by
  have hn : Tendsto (fun t => (halfFloor t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp halfFloor_tendsto
  have he : Tendsto (fun t : ℝ => (t - 2 * (halfFloor t : ℝ)) /
      (halfFloor t : ℝ)) atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero
      (b := (0 : ℝ)) (B := (2 : ℝ)) _ _ hn
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (halfFloor_error ht).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (halfFloor_error ht).2
  have h : Tendsto (fun t : ℝ => 2 +
      (t - 2 * (halfFloor t : ℝ)) / (halfFloor t : ℝ)) atTop (𝓝 2) := by
    simpa using he.const_add 2
  apply h.congr'
  filter_upwards [hn.eventually_gt_atTop 0] with t ht
  field_simp [ne_of_gt ht]
  ring

/-- The endpoint-shifted walk tail has its exact real-time coefficient. -/
theorem shifted_central_probability_limit :
    Tendsto (fun t : ℝ => Real.sqrt t * centralProbability (halfFloor t)) atTop
      (𝓝 (Real.sqrt (2 / Real.pi))) := by
  have hn : Tendsto (fun t => (halfFloor t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp halfFloor_tendsto
  have h := deadline_div_halfFloor_limit.sqrt.mul
    (central_probability_limit.comp halfFloor_tendsto)
  have hc : Real.sqrt 2 * (1 / Real.sqrt Real.pi) = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hc] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ), hn.eventually_gt_atTop 0] with t ht hn'
  dsimp
  rw [← mul_assoc, mul_comm (Real.sqrt (t / (halfFloor t : ℝ))),
    N04WalkTail.sqrt_scale_cancel hn' ht]

/-- This consumes only the exact reflection count, not a tail asymptotic. -/
theorem shifted_walk_tail_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Ω → ℕ)
    (hreflection : ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t < (K ω : ℝ) + 1} = centralProbability (halfFloor t)) :
    Tendsto (fun t : ℝ => Real.sqrt t * μ.real {ω | t < (K ω : ℝ) + 1}) atTop
      (𝓝 (Real.sqrt (2 / Real.pi))) := by
  apply shifted_central_probability_limit.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hreflection t ht]

end
end Collatz.N04WalkAsymptotic
