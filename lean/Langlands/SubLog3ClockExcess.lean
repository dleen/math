import Langlands.OpenCircuitDescent
import Langlands.AdelicEndpointInversion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Breaking the `log₂ 3` Geometric Base in Syracuse Clock-Excess via Height-Weighted Three-Logarithm Matveev

This module proves a strict, all-start, all-`r`, unrestricted-cofactor improvement of the
exponential base `α = log₂ 3` in `Langlands.SyracuseClockExcess`, `Langlands.AdelicEndpointInversion`,
and `Langlands.OpenCircuitDescent`, conditional **only** on an explicit statement of Bugeaud's
height-weighted rational three-logarithm corollary of Matveev's theorem
(Y. Bugeaud, *On the digital representation of integers with bounded prime factors*,
Osaka J. Math. 55(2), 2018, Theorem 2.2, p. 318 — zero axioms, zero `sorry`, zero `native_decide`):

1. **Two-Run Strict Slope Drop (`twoRun_strict_slope_drop`):**
   Setting `α = log₂ 3` and `δ = 2^(-48)`, for EVERY positive odd integer `y` (with unrestricted
   odd cofactors `u = circuitParam y` and `m = circuitParam (circuitNext y)`),
   `circuitRiseStep y + circuitRiseStep (circuitNext y) ≤ (1 + α - δ) * log₂(y + 1)`.
   The crucial mechanism is that squeezing the two-run defect `D = (1 + α) H - (p + q)` below
   `δ H` forces ALL THREE error budgets (`log₂ u`, `log₂ m`, and `ℓ`) below `δ H` simultaneously,
   so the third height `ln A₃ = 2 δ H` cancels `H` in Bugeaud's height-weighted exponent parameter
   `B = max(1, max_j |b_j| ln A_j / ln A₃) ≤ 2 / δ`, yielding a contradiction uniformly in `H`.
2. **Two-Circuit Height Contraction (`twoCircuit_height_contraction`):**
   With `γ = √(α² - (α - 1) δ) < log₂ 3`, EVERY positive odd `y` obeys
   `log₂(circuitNext^[2] y + 1) ≤ γ² * log₂(y + 1)`.
3. **All-Start, All-`r` Sub-`log₂ 3` Syracuse Clock-Excess (`syracuse_clock_excess_subLog3`,
   `syracuse_clock_excess_geom_subLog3`):**
   For EVERY positive odd `y`, EVERY Syracuse horizon `k`, and `r = syracuseGeTwoCount y k`,
   `k + 1 ≤ log₂(y + 1) * ∑_{i ≤ r} γ^i = log₂(y + 1) * (γ^(r + 1) - 1) / (γ - 1)`,
   with `γ < log₂ 3` strictly (an exponential factor `(α / γ)^r` sharper as `r → ∞`).
4. **Immediate Propagations (`open_circuit_effective_K_bound_subLog3`,
   `positive_window_emptiness_subLog3`):**
   Replaces `α = log₂ 3` by `γ < log₂ 3` in both general `r`-circuit effective finiteness and
   Tao's `3`-adic positive-window emptiness.
-/

namespace Langlands.SubLog3ClockExcess

open Real Finset
open Langlands.SyracuseClockExcess
open Langlands.OpenCircuitDescent
open Langlands.AdelicEndpointInversion

/-! ## Section 1: Explicit Height-Weighted Three-Logarithm Hypothesis (Bugeaud 2018, Thm 2.2) -/

/-- Explicit statement of Bugeaud's height-weighted rational 3-logarithm corollary of Matveev
(Y. Bugeaud, *Osaka J. Math.* 55(2), 2018, Theorem 2.2, p. 318), specialized to the three
positive rationals `2/1, 3/1, m/u` with exponents `(b₁, -b₂, 1)`. Zero axioms. -/
def MatveevThreeLogHyp : Prop :=
  ∀ (m u : ℕ) (b1 b2 : ℕ) (A1 A2 A3 B : ℝ),
    0 < m → 0 < u →
    Real.exp 1 ≤ A1 → (2 : ℝ) ≤ A1 →
    Real.exp 1 ≤ A2 → (3 : ℝ) ≤ A2 →
    Real.exp 1 ≤ A3 → (m : ℝ) ≤ A3 → (u : ℝ) ≤ A3 →
    1 ≤ B →
    ((b1 : ℝ) * Real.log A1) / Real.log A3 ≤ B →
    ((b2 : ℝ) * Real.log A2) / Real.log A3 ≤ B →
    (2 : ℝ) ^ b1 * (3 : ℝ) ^ (-(b2 : ℤ)) * ((m : ℝ) / (u : ℝ)) ≠ 1 →
    -(8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
      Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) <
    Real.log |(2 : ℝ) ^ b1 * (3 : ℝ) ^ (-(b2 : ℤ)) * ((m : ℝ) / (u : ℝ)) - 1|

/-- `α = log₂ 3`. -/
noncomputable def α : ℝ := Real.logb 2 3

/-- Defect margin `δ = 2^(-48)`. -/
noncomputable def δ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (48 : ℕ)

/-- Strictly sub-`log₂ 3` geometric base `γ = √(α² - (α - 1) δ)`. -/
noncomputable def γ : ℝ := Real.sqrt (α ^ 2 - (α - 1) * δ)

/-! ## Section 2: Elementary real brackets on `log 2`, `log 3`, `α`, `δ`, `γ` -/

private theorem log_two_lt : Real.log 2 < (7 : ℝ) / 10 := by
  have he : (271828 : ℝ) / 100000 < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have h10 : ((2 : ℝ) ^ (10 : ℕ)) < (Real.exp 1) ^ (7 : ℕ) := by
    have hpow : ((271828 : ℝ) / 100000) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hnum : (2 : ℝ) ^ (10 : ℕ) < ((271828 : ℝ) / 100000) ^ (7 : ℕ) := by norm_num
    linarith
  have h2 : (2 : ℝ) ^ (10 : ℕ) < Real.exp 7 := by
    rwa [← Real.exp_nat_mul, mul_one] at h10
  have hlog := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private theorem log_two_gt : (69 : ℝ) / 100 < Real.log 2 := by
  have he : Real.exp 1 < (2718282 : ℝ) / 1000000 := by
    have := Real.exp_one_lt_d9; linarith
  have h1 : (Real.exp 1) ^ (69 : ℕ) < (2 : ℝ) ^ (100 : ℕ) := by
    have hpow : (Real.exp 1) ^ (69 : ℕ) < ((2718282 : ℝ) / 1000000) ^ (69 : ℕ) :=
      pow_lt_pow_left₀ he (by positivity) (by norm_num)
    have hnum : ((2718282 : ℝ) / 1000000) ^ (69 : ℕ) < (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith
  have h2 : Real.exp 69 < (2 : ℝ) ^ (100 : ℕ) := by
    rwa [← Real.exp_nat_mul, mul_one] at h1
  have hlog := Real.log_lt_log (by positivity) h2
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private theorem log_three_lt : Real.log 3 < (11 : ℝ) / 10 := by
  have he : (271828 : ℝ) / 100000 < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have h10 : ((3 : ℝ) ^ (10 : ℕ)) < (Real.exp 1) ^ (11 : ℕ) := by
    have hpow : ((271828 : ℝ) / 100000) ^ (11 : ℕ) < (Real.exp 1) ^ (11 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hnum : (3 : ℝ) ^ (10 : ℕ) < ((271828 : ℝ) / 100000) ^ (11 : ℕ) := by norm_num
    linarith
  have h2 : (3 : ℝ) ^ (10 : ℕ) < Real.exp 11 := by
    rwa [← Real.exp_nat_mul, mul_one] at h10
  have hlog := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private theorem alpha_gt_three_halves : (3 : ℝ) / 2 < α := by
  unfold α Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) hlog2]
  have hpow : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private theorem alpha_lt_eight_fifths : α < (8 : ℝ) / 5 := by
  unfold α Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ hlog2 (by norm_num)]
  have hpow : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem delta_pos : 0 < δ := by unfold δ; positivity

theorem gamma_sq_eq : γ ^ 2 = α ^ 2 - (α - 1) * δ := by
  unfold γ
  have hα := alpha_gt_three_halves
  have hδ : δ < 1 := by unfold δ; norm_num
  exact Real.sq_sqrt (by nlinarith)

theorem gamma_gt_one : 1 < γ := by
  have hα := alpha_gt_three_halves
  have hδ : δ < 1 := by unfold δ; norm_num
  unfold γ
  have hsq : (1 : ℝ) < α ^ 2 - (α - 1) * δ := by nlinarith
  calc (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ < Real.sqrt (α ^ 2 - (α - 1) * δ) := Real.sqrt_lt_sqrt (by norm_num) hsq

/-- Strictly sub-`log₂ 3` base: `γ < log₂ 3`. -/
theorem gamma_lt_alpha : γ < α := by
  have hα := alpha_gt_three_halves
  have hδ := delta_pos
  have hsq : α ^ 2 - (α - 1) * δ < α ^ 2 := by nlinarith
  unfold γ
  calc Real.sqrt (α ^ 2 - (α - 1) * δ)
      < Real.sqrt (α ^ 2) := Real.sqrt_lt_sqrt (by unfold δ at *; nlinarith) hsq
    _ = α := Real.sqrt_sq (by linarith)

theorem one_add_alpha_sub_delta_le : 1 + α - δ ≤ 1 + γ := by
  have hα := alpha_gt_three_halves
  have hγ1 := gamma_gt_one
  have hγlt := gamma_lt_alpha
  have hsq := gamma_sq_eq
  -- (α - γ) * (α + γ) = (α - 1) * δ < (α + γ) * δ since α - 1 < α + γ
  have hdiff : (α - γ) * (α + γ) = (α - 1) * δ := by nlinarith
  have hδ := delta_pos
  have hle : α - γ ≤ δ := by nlinarith
  linarith

private theorem three_rpow_nine_halves_lt : (3 : ℝ) ^ ((9 : ℝ) / 2) < 141 := by
  have hsplit : (3 : ℝ) ^ ((9 : ℝ) / 2) = 81 * Real.sqrt 3 := by
    have h1 : ((9 : ℝ) / 2) = (4 : ℕ) + (1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    norm_num
  rw [hsplit]
  have hsqrt : Real.sqrt 3 < (174 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private theorem matveev_coeff_lt_half :
    8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
      Real.log (Real.exp 1 * (2 / δ)) * 1 * Real.log 3 * (2 * δ) < (1 : ℝ) / 2 := by
  have h2δ : Real.exp 1 * (2 / δ) = Real.exp 1 * (2 : ℝ) ^ (49 : ℕ) := by
    unfold δ; field_simp
  have hlogB : Real.log (Real.exp 1 * (2 / δ)) < (353 : ℝ) / 10 := by
    rw [h2δ, Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
    push_cast
    have := log_two_lt
    linarith
  have h39 : (3 : ℝ) ^ ((9 : ℝ) / 2) < 141 := three_rpow_nine_halves_lt
  have hlog3 : Real.log 3 < (11 : ℝ) / 10 := log_three_lt
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogB_pos : 0 < Real.log (Real.exp 1 * (2 / δ)) := by
    apply Real.log_pos
    rw [h2δ]
    have : (1 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (49 : ℕ) := by norm_num
    nlinarith
  have h39_pos : (0 : ℝ) < (3 : ℝ) ^ ((9 : ℝ) / 2) := by positivity
  have hδ_pos : 0 < δ := delta_pos
  have hprod :
      (3 : ℝ) ^ ((9 : ℝ) / 2) * Real.log (Real.exp 1 * (2 / δ)) * Real.log 3 <
      141 * ((353 : ℝ) / 10) * ((11 : ℝ) / 10) := by
    have h1 : (3 : ℝ) ^ ((9 : ℝ) / 2) * Real.log (Real.exp 1 * (2 / δ)) <
        141 * ((353 : ℝ) / 10) := mul_lt_mul'' h39 hlogB h39_pos.le hlogB_pos.le
    exact mul_lt_mul'' h1 hlog3 (by positivity) hlog3_pos.le
  have hnum : 8 * (30 : ℝ) ^ 6 * (141 * ((353 : ℝ) / 10) * ((11 : ℝ) / 10)) * (2 * δ) < (1 : ℝ) / 2 := by
    unfold δ; norm_num
  nlinarith

/-! ## Section 3: Core Two-Run Strict Slope Drop & Two-Circuit Height Contraction -/

/-- **Two-Run Strict Slope Drop (`p + q ≤ (1 + α - 2^(-48)) log₂(y + 1)`):**
Under `MatveevThreeLogHyp`, EVERY positive odd integer `y` (with unrestricted odd cofactors
`u = circuitParam y` and `m = circuitParam (circuitNext y)`) obeys a strict slope drop below
`1 + log₂ 3` across two consecutive full odd runs. -/
theorem twoRun_strict_slope_drop (hMat : MatveevThreeLogHyp) {y : ℕ} (hy : Odd y) :
    (circuitRiseStep y : ℝ) + (circuitRiseStep (circuitNext y) : ℝ) ≤
      (1 + α - δ) * Real.logb 2 ((y : ℝ) + 1) := by
  by_contra hgt
  push Not at hgt
  set p := circuitRiseStep y
  set u := circuitParam y
  set ℓ := circuitDropStep y
  set z := circuitNext y
  set q := circuitRiseStep z
  set m := circuitParam z
  set H := Real.logb 2 ((y : ℝ) + 1)
  have hy_pos : 1 ≤ y := by obtain ⟨t, rfl⟩ := hy; omega
  have hp_pos : 1 ≤ p := circuitRiseStep_pos hy
  obtain ⟨_, hu_pos, hy_eq⟩ := circuitParam_spec hy
  obtain ⟨hℓ_pos, hz_odd, hz_pos, hnext_eq⟩ := circuitNext_spec hy
  obtain ⟨_, hm_pos, hz_eq⟩ := circuitParam_spec hz_odd
  have hq_pos : 1 ≤ q := circuitRiseStep_pos hz_odd
  set Y := u * 3 ^ p
  have hY_ge3 : 3 ≤ Y := by
    have : 3 ≤ 3 ^ p := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hp_pos)
    dsimp only [Y, u]
    exact le_trans this (Nat.le_mul_of_pos_left _ hu_pos)
  -- Exact two-run identity: 2^(q + ℓ) * m = Y + (2^ℓ - 1)
  have h2run : 2 ^ (q + ℓ) * m = Y + (2 ^ ℓ - 1) := by
    have h1 : 2 ^ ℓ * (z + 1) = Y - 1 + 2 ^ ℓ := by
      have : 2 ^ ℓ * z = Y - 1 := hnext_eq.symm
      nlinarith
    have h2 : 2 ^ (q + ℓ) * m = 2 ^ ℓ * (z + 1) := by
      rw [hz_eq, pow_add]; ring
    have h2ℓ : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hH_eq : H = (p : ℝ) + Real.logb 2 (u : ℝ) := by
    have hy_r : (y : ℝ) + 1 = (u : ℝ) * (2 : ℝ) ^ p := by exact_mod_cast hy_eq
    dsimp only [H]
    rw [hy_r, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
  have hlog_u_nonneg : 0 ≤ Real.logb 2 (u : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hu_pos)
  have hlog_m_nonneg : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hm_pos)
  have hH_pos : 0 < H := by linarith [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp_pos]
  -- Bound 1: z + 1 ≤ (Y + 1) / 2 ≤ 2 Y / 3 ⇒ α * logb 2 u + logb 2 m + (α - 1) ≤ (1 + α) H - (p + q)
  have hz1_le_2Y3 : 3 * (z + 1) ≤ 2 * Y := by
    have h2ℓ : 2 ≤ 2 ^ ℓ := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hℓ_pos)
    have h1 : 2 * z ≤ Y - 1 := by nlinarith
    omega
  have hD_lb1 : α * Real.logb 2 (u : ℝ) + Real.logb 2 (m : ℝ) + (α - 1) ≤
      (1 + α) * H - ((p : ℝ) + (q : ℝ)) := by
    have hr_nat : 3 * (m * 2 ^ q) ≤ 2 * (u * 3 ^ p) := by
      have hmq : m * 2 ^ q = z + 1 := hz_eq.symm
      rw [hmq]; exact hz1_le_2Y3
    have hr : (3 : ℝ) * ((m : ℝ) * (2 : ℝ) ^ q) ≤ 2 * ((u : ℝ) * (3 : ℝ) ^ p) := by
      exact_mod_cast hr_nat
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hr
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    change α + (Real.logb 2 (m : ℝ) + (q : ℝ)) ≤ 1 + (Real.logb 2 (u : ℝ) + (p : ℝ) * α) at hlog
    rw [hH_eq]
    linarith
  -- Bound 2: 2^(q + ℓ) * m = Y + 2^ℓ - 1 < 2 * Y ⇒ α * logb 2 u + logb 2 m + ℓ - 1 < (1 + α) H - (p + q)
  have h2ℓ_lt_Y : 2 ^ ℓ < Y := by
    have h1 : 2 ^ ℓ * z = Y - 1 := hnext_eq.symm
    have h2 : 2 ^ ℓ ≤ 2 ^ ℓ * z := Nat.le_mul_of_pos_right _ hz_pos
    omega
  have h2run_lt_2Y : 2 ^ (q + ℓ) * m < 2 * Y := by omega
  have hD_lb2 : α * Real.logb 2 (u : ℝ) + Real.logb 2 (m : ℝ) + (ℓ : ℝ) - 1 <
      (1 + α) * H - ((p : ℝ) + (q : ℝ)) := by
    have hr : (2 : ℝ) ^ (q + ℓ) * (m : ℝ) < 2 * ((u : ℝ) * (3 : ℝ) ^ p) := by
      exact_mod_cast h2run_lt_2Y
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hr
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    change ((q + ℓ : ℕ) : ℝ) + Real.logb 2 (m : ℝ) < 1 + (Real.logb 2 (u : ℝ) + (p : ℝ) * α) at hlog
    push_cast at hlog
    rw [hH_eq]
    linarith
  -- From hgt: D = (1 + α) H - (p + q) < δ H
  have hD_lt : (1 + α) * H - ((p : ℝ) + (q : ℝ)) < δ * H := by linarith only [hgt]
  have hα_gt := alpha_gt_three_halves
  have hα_lt := alpha_lt_eight_fifths
  have hδ_pos := delta_pos
  have hαu_nn : 0 ≤ α * Real.logb 2 (u : ℝ) := mul_nonneg (by linarith) hlog_u_nonneg
  have hδH_gt_half : (1 : ℝ) / 2 < δ * H := by linarith only [hD_lb1, hD_lt, hαu_nn, hlog_m_nonneg, hα_gt]
  have h2δH_gt_one : 1 < 2 * δ * H := by linarith only [hδH_gt_half]
  have hH_large : (2 : ℝ) ^ (47 : ℕ) < H := by
    unfold δ at hδH_gt_half
    have h1 : (2 : ℝ) ^ (48 : ℕ) = 2 * (2 : ℝ) ^ (47 : ℕ) := by ring
    rw [h1] at hδH_gt_half
    have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ (47 : ℕ) := by positivity
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hpos] at hδH_gt_half
    linarith
  have hlog_u_lt : Real.logb 2 (u : ℝ) < δ * H := by
    have h1 : Real.logb 2 (u : ℝ) ≤ α * Real.logb 2 (u : ℝ) := by
      nlinarith only [hlog_u_nonneg, hα_gt]
    linarith only [hD_lb1, hD_lt, hlog_m_nonneg, hα_gt, h1]
  have hlog_m_lt : Real.logb 2 (m : ℝ) < δ * H := by
    linarith only [hD_lb1, hD_lt, hαu_nn, hα_gt]
  have hℓ_lt : (ℓ : ℝ) < 1 + δ * H := by
    linarith only [hD_lb2, hD_lt, hαu_nn, hlog_m_nonneg]
  have hp_gt : (1 - δ) * H < (p : ℝ) := by linarith only [hH_eq, hlog_u_lt]
  have hp_le_H : (p : ℝ) ≤ H := by linarith only [hH_eq, hlog_u_nonneg]
  have hqℓ_lt : ((q + ℓ : ℕ) : ℝ) < 1 + α * H := by
    have hr : (2 : ℝ) ^ (q + ℓ) * (m : ℝ) < 2 * ((u : ℝ) * (3 : ℝ) ^ p) := by
      exact_mod_cast h2run_lt_2Y
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hr
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    change ((q + ℓ : ℕ) : ℝ) + Real.logb 2 (m : ℝ) < 1 + (Real.logb 2 (u : ℝ) + (p : ℝ) * α) at hlog
    have hlu_le : Real.logb 2 (u : ℝ) + (p : ℝ) * α ≤ α * H := by
      have : Real.logb 2 (u : ℝ) ≤ α * Real.logb 2 (u : ℝ) := by
        nlinarith only [hlog_u_nonneg, hα_gt]
      rw [hH_eq]
      linarith
    linarith only [hlog, hlog_m_nonneg, hlu_le]
  -- Apply MatveevThreeLogHyp with A1 = exp 1, A2 = 3, A3 = exp(2 * δ * H), B = 2 / δ
  let A1 : ℝ := Real.exp 1
  let A2 : ℝ := 3
  let A3 : ℝ := Real.exp (2 * δ * H)
  let B : ℝ := 2 / δ
  have hA1_2 : (2 : ℝ) ≤ A1 := by
    dsimp only [A1]; have := Real.exp_one_gt_d9; linarith
  have hA2_e : Real.exp 1 ≤ A2 := by
    dsimp only [A2]; have := Real.exp_one_lt_d9; linarith
  have hA3_e : Real.exp 1 ≤ A3 := Real.exp_le_exp.mpr h2δH_gt_one.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt := log_two_lt
  have hm_le_A3 : (m : ℝ) ≤ A3 := by
    have hlm : Real.log (m : ℝ) < 2 * δ * H := by
      have : Real.log (m : ℝ) = Real.log 2 * Real.logb 2 (m : ℝ) := by
        unfold Real.logb; field_simp [hlog2_pos.ne']
      rw [this]; nlinarith only [hlog2_pos, hlog2_lt, hlog_m_lt, hlog_m_nonneg, hδ_pos, hH_pos]
    calc (m : ℝ) = Real.exp (Real.log (m : ℝ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (2 * δ * H) := Real.exp_le_exp.mpr hlm.le
  have hu_le_A3 : (u : ℝ) ≤ A3 := by
    have hlu : Real.log (u : ℝ) < 2 * δ * H := by
      have : Real.log (u : ℝ) = Real.log 2 * Real.logb 2 (u : ℝ) := by
        unfold Real.logb; field_simp [hlog2_pos.ne']
      rw [this]; nlinarith only [hlog2_pos, hlog2_lt, hlog_u_lt, hlog_u_nonneg, hδ_pos, hH_pos]
    calc (u : ℝ) = Real.exp (Real.log (u : ℝ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (2 * δ * H) := Real.exp_le_exp.mpr hlu.le
  have hB_ge1 : 1 ≤ B := by dsimp only [B, δ]; norm_num
  have hlogA1 : Real.log A1 = 1 := Real.log_exp 1
  have hlogA3 : Real.log A3 = 2 * δ * H := Real.log_exp _
  have hB1 : (((q + ℓ : ℕ) : ℝ) * Real.log A1) / Real.log A3 ≤ B := by
    rw [hlogA1, mul_one, hlogA3, div_le_iff₀ (by positivity)]
    have h1 : B * (2 * δ * H) = 4 * H := by dsimp only [B]; field_simp [hδ_pos.ne']; ring
    rw [h1]
    have hH1 : (1 : ℝ) < H := lt_trans (by norm_num) hH_large
    nlinarith only [hqℓ_lt, hα_lt, hH1]
  have hB2 : ((p : ℝ) * Real.log A2) / Real.log A3 ≤ B := by
    rw [hlogA3, div_le_iff₀ (by positivity)]
    have h1 : B * (2 * δ * H) = 4 * H := by dsimp only [B]; field_simp [hδ_pos.ne']; ring
    rw [h1]
    have hlog3_lt := log_three_lt
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    dsimp only [A2]
    nlinarith only [hp_le_H, hlog3_lt, hlog3_pos, hH_pos]
  -- Compute exact relative error R = (2^ℓ - 1) / Y > 0
  let R : ℝ := (2 : ℝ) ^ (q + ℓ) * (3 : ℝ) ^ (-(p : ℤ)) * ((m : ℝ) / (u : ℝ)) - 1
  have hR_eq : R = ((2 ^ ℓ - 1 : ℕ) : ℝ) / (Y : ℝ) := by
    have h2run_r : (2 : ℝ) ^ (q + ℓ) * (m : ℝ) = (Y : ℝ) + ((2 ^ ℓ - 1 : ℕ) : ℝ) := by
      exact_mod_cast h2run
    have hY_r : (Y : ℝ) = (u : ℝ) * (3 : ℝ) ^ p := by exact_mod_cast rfl
    have h3z : (3 : ℝ) ^ (-(p : ℤ)) = ((3 : ℝ) ^ p)⁻¹ := by rw [zpow_neg, zpow_natCast]
    dsimp only [R]
    rw [h3z]
    have hu_ne : (u : ℝ) ≠ 0 := by positivity
    have h3_ne : (3 : ℝ) ^ p ≠ 0 := by positivity
    have hY_ne : (Y : ℝ) ≠ 0 := by positivity
    calc
      (2 : ℝ) ^ (q + ℓ) * ((3 : ℝ) ^ p)⁻¹ * ((m : ℝ) / (u : ℝ)) - 1
          = ((2 : ℝ) ^ (q + ℓ) * (m : ℝ) - (u : ℝ) * (3 : ℝ) ^ p) / ((u : ℝ) * (3 : ℝ) ^ p) := by
              field_simp [hu_ne, h3_ne]
      _ = ((2 ^ ℓ - 1 : ℕ) : ℝ) / (Y : ℝ) := by rw [← hY_r, h2run_r]; ring
  have hR_pos : 0 < R := by
    rw [hR_eq]
    have h2ℓ_ge2 : 2 ≤ 2 ^ ℓ := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hℓ_pos)
    have hnum_pos : (0 : ℝ) < ((2 ^ ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ ℓ - 1)
    positivity
  have hne1 : (2 : ℝ) ^ (q + ℓ) * (3 : ℝ) ^ (-(p : ℤ)) * ((m : ℝ) / (u : ℝ)) ≠ 1 := by
    intro h1; dsimp only [R] at hR_pos; linarith
  -- Lower bound from MatveevThreeLogHyp: -(1/2) * H < log R
  have hMat_lb := hMat m u (q + ℓ) p A1 A2 A3 B hm_pos hu_pos le_rfl hA1_2 hA2_e le_rfl
    hA3_e hm_le_A3 hu_le_A3 hB_ge1 hB1 hB2 hne1
  change -(8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
    Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) < Real.log |R| at hMat_lb
  rw [abs_of_pos hR_pos, hlogA1, hlogA3] at hMat_lb
  have hlb_half : -((1 : ℝ) / 2) * H < Real.log R := by
    have hcoeff := matveev_coeff_lt_half
    have hfactor :
        8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
          Real.log (Real.exp 1 * (2 / δ)) * 1 * Real.log 3 * (2 * δ * H) =
        (8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
          Real.log (Real.exp 1 * (2 / δ)) * 1 * Real.log 3 * (2 * δ)) * H := by ring
    dsimp only [A2, B] at hMat_lb
    rw [hfactor] at hMat_lb
    nlinarith only [hcoeff, hMat_lb, hH_pos]
  -- Upper bound on log R: R < 2^ℓ / 3^p ⇒ log R < -(1/2) * H
  have hR_ub : R < (2 : ℝ) ^ ℓ / (3 : ℝ) ^ p := by
    rw [hR_eq]
    have hnum_lt : ((2 ^ ℓ - 1 : ℕ) : ℝ) < (2 : ℝ) ^ ℓ := by
      have h2ℓ : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
      have : (2 ^ ℓ - 1 : ℕ) < 2 ^ ℓ := by omega
      exact_mod_cast this
    have hY_ge : (3 : ℝ) ^ p ≤ (Y : ℝ) := by
      have : 3 ^ p ≤ Y := Nat.le_mul_of_pos_left _ hu_pos
      exact_mod_cast this
    calc ((2 ^ ℓ - 1 : ℕ) : ℝ) / (Y : ℝ)
        < (2 : ℝ) ^ ℓ / (Y : ℝ) := div_lt_div_of_pos_right hnum_lt (by positivity)
      _ ≤ (2 : ℝ) ^ ℓ / (3 : ℝ) ^ p := div_le_div_of_nonneg_left (by positivity) (by positivity) hY_ge
  have hlogR_ub : Real.log R < -((1 : ℝ) / 2) * H := by
    have h1 := Real.log_lt_log hR_pos hR_ub
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    have hlog3_eq : Real.log 3 = α * Real.log 2 := by
      unfold α Real.logb; field_simp [hlog2_pos.ne']
    rw [hlog3_eq] at h1
    have hlog2_gt := log_two_gt
    have hδ_tiny : δ < (1 : ℝ) / 1000 := by unfold δ; norm_num
    have hH_gt10 : (10 : ℝ) < H := lt_trans (by norm_num) hH_large
    have hαp : α * ((1 - δ) * H) < (p : ℝ) * α := by
      have := mul_lt_mul_of_pos_left hp_gt (by linarith only [hα_gt] : (0 : ℝ) < α)
      linarith only [this]
    have h2 : (ℓ : ℝ) - (p : ℝ) * α < 1 + δ * H - α * ((1 - δ) * H) := by
      linarith only [hℓ_lt, hαp]
    have h1mδ : (999 : ℝ) / 1000 < 1 - δ := by linarith only [hδ_tiny]
    have hα1mδ : (3 : ℝ) / 2 * ((999 : ℝ) / 1000) < α * (1 - δ) :=
      mul_lt_mul'' hα_gt h1mδ (by norm_num) (by norm_num)
    have hrate_c : (4 : ℝ) / 3 + (1 : ℝ) / 10 < α * (1 - δ) - δ := by
      linarith only [hα1mδ, hδ_tiny]
    have hrate_H : ((4 : ℝ) / 3 + (1 : ℝ) / 10) * H < (α * (1 - δ) - δ) * H :=
      mul_lt_mul_of_pos_right hrate_c hH_pos
    have hrate : 1 + δ * H - α * ((1 - δ) * H) < -((4 : ℝ) / 3) * H := by
      have : α * ((1 - δ) * H) = α * (1 - δ) * H := by ring
      linarith only [hrate_H, hH_gt10, this]
    have hneg_mul : (1 + δ * H - α * ((1 - δ) * H)) * Real.log 2 < (-((4 : ℝ) / 3) * H) * Real.log 2 :=
      mul_lt_mul_of_pos_right hrate hlog2_pos
    have h43 : (-((4 : ℝ) / 3) * H) * Real.log 2 < -((1 : ℝ) / 2) * H := by
      have hposH : (0 : ℝ) < (4 : ℝ) / 3 * H := by linarith only [hH_pos]
      have hmul := mul_lt_mul_of_pos_left hlog2_gt hposH
      linarith only [hmul, hH_pos]
    have h4 : (ℓ : ℝ) * Real.log 2 - (p : ℝ) * (α * Real.log 2) = ((ℓ : ℝ) - (p : ℝ) * α) * Real.log 2 := by ring
    rw [h4] at h1
    have h5 : ((ℓ : ℝ) - (p : ℝ) * α) * Real.log 2 < (1 + δ * H - α * ((1 - δ) * H)) * Real.log 2 :=
      mul_lt_mul_of_pos_right h2 hlog2_pos
    linarith only [h1, h5, hneg_mul, h43]
  linarith only [hlb_half, hlogR_ub]

/-- One-circuit height step: `log₂(circuitNext y + 1) ≤ log₂(y + 1) + (α - 1) * circuitRiseStep y`. -/
theorem oneCircuit_log_height_step {y : ℕ} (hy : Odd y) :
    Real.logb 2 ((circuitNext y : ℝ) + 1) ≤
      Real.logb 2 ((y : ℝ) + 1) + (α - 1) * (circuitRiseStep y : ℝ) := by
  obtain ⟨_, hu_pos, hy_eq⟩ := circuitParam_spec hy
  obtain ⟨hℓ_pos, _, _, hnext_eq⟩ := circuitNext_spec hy
  have hp_pos : 1 ≤ circuitRiseStep y := circuitRiseStep_pos hy
  have hz1_le_Y : circuitNext y + 1 ≤ circuitParam y * 3 ^ circuitRiseStep y := by
    have h2ℓ : 2 ≤ 2 ^ circuitDropStep y :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hℓ_pos)
    have h3 : 3 ≤ circuitParam y * 3 ^ circuitRiseStep y := by
      have : 3 ≤ 3 ^ circuitRiseStep y :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hp_pos)
      exact le_trans this (Nat.le_mul_of_pos_left _ hu_pos)
    have h1 : 2 * circuitNext y ≤ 2 ^ circuitDropStep y * circuitNext y :=
      Nat.mul_le_mul_right _ h2ℓ
    omega
  have hr : (circuitNext y : ℝ) + 1 ≤ (circuitParam y : ℝ) * (3 : ℝ) ^ circuitRiseStep y := by
    exact_mod_cast hz1_le_Y
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hr
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at hlog
  have hHy : Real.logb 2 ((y : ℝ) + 1) = (circuitRiseStep y : ℝ) + Real.logb 2 (circuitParam y : ℝ) := by
    have hyr : (y : ℝ) + 1 = (circuitParam y : ℝ) * (2 : ℝ) ^ circuitRiseStep y := by
      exact_mod_cast hy_eq
    rw [hyr, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
  change Real.logb 2 ((circuitNext y : ℝ) + 1) ≤
    Real.logb 2 (circuitParam y : ℝ) + (circuitRiseStep y : ℝ) * α at hlog
  linarith

/-- **Two-Circuit Height Contraction (`H₂ ≤ γ² H₀` with `γ < log₂ 3`):** -/
theorem twoCircuit_height_contraction (hMat : MatveevThreeLogHyp) {y : ℕ} (hy : Odd y) :
    Real.logb 2 ((circuitNext^[2] y : ℝ) + 1) ≤ γ ^ 2 * Real.logb 2 ((y : ℝ) + 1) := by
  have hy1 : Odd (circuitNext y) := (circuitNext_spec hy).2.1
  have h1 := oneCircuit_log_height_step hy
  have h2 := oneCircuit_log_height_step hy1
  have h2r := twoRun_strict_slope_drop hMat hy
  have hα := alpha_gt_three_halves
  have hγ2 := gamma_sq_eq
  have hstep2 : circuitNext^[2] y = circuitNext (circuitNext y) := rfl
  rw [hstep2]
  have hcomb : Real.logb 2 ((circuitNext (circuitNext y) : ℝ) + 1) ≤
      Real.logb 2 ((y : ℝ) + 1) + (α - 1) * ((circuitRiseStep y : ℝ) + (circuitRiseStep (circuitNext y) : ℝ)) := by
    linarith
  have hmul : (α - 1) * ((circuitRiseStep y : ℝ) + (circuitRiseStep (circuitNext y) : ℝ)) ≤
      (α - 1) * ((1 + α - δ) * Real.logb 2 ((y : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h2r (by linarith)
  calc Real.logb 2 ((circuitNext (circuitNext y) : ℝ) + 1)
      ≤ Real.logb 2 ((y : ℝ) + 1) + (α - 1) * ((1 + α - δ) * Real.logb 2 ((y : ℝ) + 1)) := by
          linarith
    _ = (α ^ 2 - (α - 1) * δ) * Real.logb 2 ((y : ℝ) + 1) := by ring
    _ = γ ^ 2 * Real.logb 2 ((y : ℝ) + 1) := by rw [hγ2]

/-- Iterated even-circuit height bound: `log₂(circuitNext^[2t] y + 1) ≤ γ^(2t) log₂(y + 1)`. -/
theorem evenCircuit_iter_height_le (hMat : MatveevThreeLogHyp) {y : ℕ} (hy : Odd y) (t : ℕ) :
    Real.logb 2 ((circuitNext^[2 * t] y : ℝ) + 1) ≤ γ ^ (2 * t) * Real.logb 2 ((y : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hiter : circuitNext^[2 * (t + 1)] y = circuitNext^[2] (circuitNext^[2 * t] y) := by
      rw [show 2 * (t + 1) = 2 + 2 * t by omega, Function.iterate_add_apply]
    rw [hiter]
    have hstep := twoCircuit_height_contraction hMat (odd_circuitNext_iter hy (2 * t))
    have hγ2_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
    calc Real.logb 2 ((circuitNext^[2] (circuitNext^[2 * t] y) : ℝ) + 1)
        ≤ γ ^ 2 * Real.logb 2 ((circuitNext^[2 * t] y : ℝ) + 1) := hstep
      _ ≤ γ ^ 2 * (γ ^ (2 * t) * Real.logb 2 ((y : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ih hγ2_nn
      _ = γ ^ (2 * (t + 1)) * Real.logb 2 ((y : ℝ) + 1) := by
          rw [← mul_assoc, ← pow_add, show 2 + 2 * t = 2 * (t + 1) by omega]

/-- `circuitRiseStep y ≤ log₂(y + 1)` for every odd `y`. -/
private theorem circuitRiseStep_le_logb {y : ℕ} (hy : Odd y) :
    (circuitRiseStep y : ℝ) ≤ Real.logb 2 ((y : ℝ) + 1) := by
  obtain ⟨_, hu_pos, hy_eq⟩ := circuitParam_spec hy
  have h1 : (2 : ℝ) ^ circuitRiseStep y ≤ (y : ℝ) + 1 := by
    have : 2 ^ circuitRiseStep y ≤ y + 1 := by nlinarith
    exact_mod_cast this
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

/-! ## Section 4: Sub-`log₂ 3` Circuit Rise & All-Start Syracuse Clock-Excess Theorem -/

/-- **Sub-`log₂ 3` Total Rise Bound for `m` Circuits:**
For EVERY odd `y` and EVERY `m : ℕ`:
`circuitRise y m ≤ log₂(y + 1) * ∑_{i < m} γ^i`. -/
theorem circuitRise_le_subLog3 (hMat : MatveevThreeLogHyp) {y : ℕ} (hy : Odd y) (m : ℕ) :
    (circuitRise y m : ℝ) ≤ Real.logb 2 ((y : ℝ) + 1) * ∑ i ∈ Finset.range m, γ ^ i := by
  induction m using Nat.strong_induction_on generalizing y with
  | h m ih =>
    match m with
    | 0 => simp [circuitRise]
    | 1 =>
      simp only [circuitRise, Finset.sum_range_one, Function.iterate_zero, id_eq, pow_zero, mul_one]
      exact circuitRiseStep_le_logb hy
    | m + 2 =>
      have hsplit : circuitRise y (m + 2) =
          (circuitRiseStep y + circuitRiseStep (circuitNext y)) +
            circuitRise (circuitNext^[2] y) m := by
        unfold circuitRise
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.zero_add, Function.iterate_zero, Function.iterate_one, id_eq]
        have hshift :
            ∑ x ∈ Finset.range m, circuitRiseStep (circuitNext^[x + 1 + 1] y) =
            ∑ x ∈ Finset.range m, circuitRiseStep (circuitNext^[x] (circuitNext^[2] y)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [show x + 1 + 1 = x + 2 by omega, Function.iterate_add_apply]
        rw [hshift]
        ring
      have hsum_split :
          ∑ i ∈ Finset.range (m + 2), γ ^ i =
          (1 + γ) + γ ^ 2 * ∑ i ∈ Finset.range m, γ ^ i := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.zero_add, pow_zero, pow_one, Finset.mul_sum]
        have hcongr : ∑ x ∈ Finset.range m, γ ^ (x + 1 + 1) = ∑ x ∈ Finset.range m, γ ^ 2 * γ ^ x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [show x + 1 + 1 = 2 + x by omega, pow_add]
        rw [hcongr]
        ring
      rw [hsplit, hsum_split]
      push_cast
      have hpair : (circuitRiseStep y : ℝ) + (circuitRiseStep (circuitNext y) : ℝ) ≤
          (1 + γ) * Real.logb 2 ((y : ℝ) + 1) := by
        have h1 := twoRun_strict_slope_drop hMat hy
        have h2 := one_add_alpha_sub_delta_le
        have hH_nn : 0 ≤ Real.logb 2 ((y : ℝ) + 1) :=
          Real.logb_nonneg (by norm_num) (by obtain ⟨t, rfl⟩ := hy; norm_cast; omega)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hH_nn)
      have htail := ih m (by omega) (odd_circuitNext_iter hy 2)
      have hH2 := twoCircuit_height_contraction hMat hy
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range m, γ ^ i :=
        Finset.sum_nonneg (fun i _ => pow_nonneg (by linarith [gamma_gt_one]) i)
      have htail_bound :
          (circuitRise (circuitNext^[2] y) m : ℝ) ≤
          γ ^ 2 * Real.logb 2 ((y : ℝ) + 1) * ∑ i ∈ Finset.range m, γ ^ i :=
        htail.trans (mul_le_mul_of_nonneg_right hH2 hsum_nn)
      linarith

/-- Closed geometric sum identity: `∑_{i < m} γ^i = (γ^m - 1) / (γ - 1)`. -/
theorem geom_sum_gamma (m : ℕ) :
    ∑ i ∈ Finset.range m, γ ^ i = (γ ^ m - 1) / (γ - 1) := by
  have hne : γ ≠ 1 := ne_of_gt gamma_gt_one
  exact geom_sum_eq hne m

/-- **All-Start, All-`r` Sub-`log₂ 3` Syracuse Clock-Excess Theorem:**
Under `MatveevThreeLogHyp`, for EVERY positive odd `y`, EVERY Syracuse horizon `k`, and
`r = syracuseGeTwoCount y k`:
`k + 1 ≤ log₂(y + 1) * (γ^(r + 1) - 1) / (γ - 1)`, with `γ < log₂ 3` strictly! -/
theorem syracuse_clock_excess_subLog3 (hMat : MatveevThreeLogHyp) {y k : ℕ} (hy : Odd y) :
    ((k + 1 : ℕ) : ℝ) ≤
      Real.logb 2 ((y : ℝ) + 1) *
        ((γ ^ (syracuseGeTwoCount y k + 1) - 1) / (γ - 1)) := by
  set r := syracuseGeTwoCount y k
  have hcnt := (circuitNext_iter_eq_syracuse hy (r + 1)).2.1
  have hk_lt : k < circuitRise y (r + 1) := by
    by_contra hge
    have hle : circuitRise y (r + 1) ≤ k := by omega
    have hmono : syracuseGeTwoCount y (circuitRise y (r + 1)) ≤ syracuseGeTwoCount y k := by
      unfold syracuseGeTwoCount
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))
    rw [hcnt] at hmono
    omega
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (circuitRise y (r + 1) : ℝ) := by exact_mod_cast hk_lt
  have hrise := circuitRise_le_subLog3 hMat hy (r + 1)
  rw [geom_sum_gamma] at hrise
  exact hk1_le.trans hrise

/-- Exponential form of `syracuse_clock_excess_subLog3`:
`2^(k + 1) ≤ (y + 1)^((γ^(r + 1) - 1) / (γ - 1))` with `γ < log₂ 3`. -/
theorem syracuse_clock_excess_geom_subLog3 (hMat : MatveevThreeLogHyp) {y k : ℕ} (hy : Odd y) :
    (2 : ℝ) ^ (k + 1) ≤
      ((y : ℝ) + 1) ^ ((γ ^ (syracuseGeTwoCount y k + 1) - 1) / (γ - 1)) := by
  have hy1 : (1 : ℝ) < (y : ℝ) + 1 := by obtain ⟨t, rfl⟩ := hy; norm_cast; omega
  have hlin := syracuse_clock_excess_subLog3 hMat (k := k) hy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : Real.log ((2 : ℝ) ^ (k + 1)) ≤
      Real.log (((y : ℝ) + 1) ^ ((γ ^ (syracuseGeTwoCount y k + 1) - 1) / (γ - 1))) := by
    rw [Real.log_pow, Real.log_rpow (by linarith)]
    have hmul := mul_le_mul_of_nonneg_right hlin hlog2.le
    have hlogb : Real.logb 2 ((y : ℝ) + 1) * Real.log 2 = Real.log ((y : ℝ) + 1) := by
      unfold Real.logb; field_simp [hlog2.ne']
    calc ((k + 1 : ℕ) : ℝ) * Real.log 2
        ≤ Real.logb 2 ((y : ℝ) + 1) * ((γ ^ (syracuseGeTwoCount y k + 1) - 1) / (γ - 1)) * Real.log 2 := hmul
      _ = ((γ ^ (syracuseGeTwoCount y k + 1) - 1) / (γ - 1)) * (Real.logb 2 ((y : ℝ) + 1) * Real.log 2) := by ring
      _ = ((γ ^ (syracuseGeTwoCount y k + 1) - 1) / (γ - 1)) * Real.log ((y : ℝ) + 1) := by rw [hlogb]
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_eq

/-! ## Section 5: Propagations to `OpenCircuitDescent` and `AdelicEndpointInversion` -/

/-- **Sub-`log₂ 3` General `r`-Circuit Effective Finiteness:**
Replaces `α = log₂ 3` by `γ < log₂ 3` in `open_circuit_effective_K_bound`:
`2^(K_r) < (r · 2^824 · K_r^10)^((γ^r - 1) / (γ - 1))` for every `r ≥ 1`. -/
theorem open_circuit_effective_K_bound_subLog3 (hMat : MatveevThreeLogHyp) {n r : ℕ}
    (hn : Odd n) (hr : 1 ≤ r)
    (hnd : ∀ j ∈ Finset.Icc 1 r, n ≤ circuitNext^[j] n)
    (hc : 3 ^ circuitRise n r < 2 ^ circuitClock n r) :
    (2 : ℝ) ^ circuitRise n r <
      ((r : ℝ) * (2 : ℝ) ^ (824 : ℕ) * (circuitRise n r : ℝ) ^ (10 : ℕ)) ^
        ((γ ^ r - 1) / (γ - 1)) := by
  have hrise := circuitRise_le_subLog3 hMat hn r
  rw [geom_sum_gamma] at hrise
  have hrhin := open_circuit_rhin_upper hn hr hnd hc
  have hrhin_r : (n : ℝ) + 1 < (r : ℝ) * (2 : ℝ) ^ (824 : ℕ) * (circuitRise n r : ℝ) ^ (10 : ℕ) := by
    exact_mod_cast hrhin
  have hE_pos : 0 < (γ ^ r - 1) / (γ - 1) := by
    have hγ1 := gamma_gt_one
    have hpow : 1 < γ ^ r := one_lt_pow₀ hγ1 (by omega)
    exact div_pos (by linarith) (by linarith)
  have hpow_le : (2 : ℝ) ^ circuitRise n r ≤ ((n : ℝ) + 1) ^ ((γ ^ r - 1) / (γ - 1)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_eq : Real.log ((2 : ℝ) ^ circuitRise n r) ≤
        Real.log (((n : ℝ) + 1) ^ ((γ ^ r - 1) / (γ - 1))) := by
      rw [Real.log_pow, Real.log_rpow (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hrise hlog2.le
      have hlogb : Real.logb 2 ((n : ℝ) + 1) * Real.log 2 = Real.log ((n : ℝ) + 1) := by
        unfold Real.logb; field_simp [hlog2.ne']
      calc (circuitRise n r : ℝ) * Real.log 2
          ≤ Real.logb 2 ((n : ℝ) + 1) * ((γ ^ r - 1) / (γ - 1)) * Real.log 2 := hmul
        _ = ((γ ^ r - 1) / (γ - 1)) * (Real.logb 2 ((n : ℝ) + 1) * Real.log 2) := by ring
        _ = ((γ ^ r - 1) / (γ - 1)) * Real.log ((n : ℝ) + 1) := by rw [hlogb]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_eq
  exact lt_of_le_of_lt hpow_le (Real.rpow_lt_rpow (by positivity) hrhin_r hE_pos)

/-- **Sub-`log₂ 3` Tao `3`-Adic Positive-Window Emptiness:**
Replaces `α = log₂ 3` by `γ < log₂ 3` in `AdelicEndpointInversion.positive_window_emptiness`:
for any positive valuation word `w : List ℕ` of length `k`, excess `t = wordExcess w`,
and `r = wordGeTwoCount w`, if an odd `v ≤ M · (3/2)^k` satisfies the exact `3`-adic
endpoint congruence `2^S * v ≡ wordCarry w [MOD 3^k]`, then
`k + 1 ≤ G_r(γ) * log₂(M · 2^t + 1) ≤ G_t(γ) * log₂(M · 2^t + 1)`
with `G_m(γ) = (γ^(m + 1) - 1) / (γ - 1)` and strictly smaller base `γ < log₂ 3`. -/
theorem positive_window_emptiness_subLog3 (hMat : MatveevThreeLogHyp)
    {w : List ℕ} (hw : ∀ e ∈ w, 1 ≤ e) {v : ℕ} (hv : Odd v)
    (hcongr : 2 ^ wordSum w * v ≡ wordCarry w [MOD 3 ^ w.length])
    {M : ℝ} (hM : 0 < M)
    (hwin : (v : ℝ) ≤ M * ((3 : ℝ) / 2) ^ w.length) :
    let k := w.length
    let r := wordGeTwoCount w
    let t := wordExcess w
    let G_r := (γ ^ (r + 1) - 1) / (γ - 1)
    let G_t := (γ ^ (t + 1) - 1) / (γ - 1)
    ((k : ℝ) + 1) ≤ G_r * Real.logb 2 (M * (2 : ℝ) ^ t + 1) ∧
    ((k : ℝ) + 1) ≤ G_t * Real.logb 2 (M * (2 : ℝ) ^ t + 1) := by
  intro k r t G_r G_t
  obtain ⟨_, hy_odd, _, hy_eq, _, _, hge2⟩ := adelic_endpoint_inversion hw hv hcongr
  set y := (2 ^ wordSum w * v - wordCarry w) / 3 ^ k
  have hcarry_lo : 3 ^ k ≤ wordCarry w + 2 ^ k := wordCarry_lower_bound hw
  have hint : 3 ^ k * (y + 1) ≤ 2 ^ wordSum w * v + 2 ^ k := by
    have hmul : 3 ^ k * (y + 1) = 3 ^ k * y + 3 ^ k := by ring
    change 3 ^ k * y + wordCarry w = 2 ^ wordSum w * v at hy_eq
    omega
  have hS_ge_k : k ≤ wordSum w := by
    have : w.length ≤ w.sum := by
      clear * - hw
      induction w with
      | nil => simp
      | cons a l ih =>
        simp only [List.length_cons, List.sum_cons]
        have ha : 1 ≤ a := hw a (by simp)
        have hl : l.length ≤ l.sum := ih (fun e he => hw e (by simp [he]))
        omega
    exact this
  have hy1_le : (y : ℝ) + 1 ≤ M * (2 : ℝ) ^ t + 1 := by
    have hr_int : (3 : ℝ) ^ k * ((y : ℝ) + 1) ≤ (2 : ℝ) ^ wordSum w * (v : ℝ) + (2 : ℝ) ^ k := by
      exact_mod_cast hint
    have h2S : (2 : ℝ) ^ wordSum w = (2 : ℝ) ^ t * (2 : ℝ) ^ k := by
      dsimp only [t, wordExcess, wordSum]
      have hlen : w.length ≤ w.sum := hS_ge_k
      rw [← pow_add, show w.sum - w.length + k = w.sum by dsimp only [k]; omega]
    have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have h32_ge1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ k := one_le_pow₀ (by norm_num)
    have h2_le_3 : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k := by
      exact_mod_cast (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) k)
    have hrhs : (2 : ℝ) ^ wordSum w * (v : ℝ) + (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k * (M * (2 : ℝ) ^ t + 1) := by
      have hv_mul : (2 : ℝ) ^ wordSum w * (v : ℝ) ≤ (2 : ℝ) ^ wordSum w * (M * ((3 : ℝ) / 2) ^ k) :=
        mul_le_mul_of_nonneg_left hwin (by positivity)
      have heq : (2 : ℝ) ^ wordSum w * (M * ((3 : ℝ) / 2) ^ k) = (3 : ℝ) ^ k * (M * (2 : ℝ) ^ t) := by
        rw [h2S, div_pow]
        field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
      linarith
    exact le_of_mul_le_mul_left (hr_int.trans hrhs) h3k_pos
  have hclock := syracuse_clock_excess_subLog3 hMat (k := k) hy_odd
  rw [hge2] at hclock
  have hlog_le : Real.logb 2 ((y : ℝ) + 1) ≤ Real.logb 2 (M * (2 : ℝ) ^ t + 1) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hy1_le
  have hγ_gt1 := gamma_gt_one
  have hG_r_nn : 0 ≤ G_r := by
    dsimp only [G_r]
    have hpow : (1 : ℝ) ≤ γ ^ (r + 1) := one_le_pow₀ hγ_gt1.le
    exact div_nonneg (by linarith) (by linarith)
  have hr_bound : ((k : ℝ) + 1) ≤ G_r * Real.logb 2 (M * (2 : ℝ) ^ t + 1) := by
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [← hk_cast]
    calc ((k + 1 : ℕ) : ℝ)
        ≤ Real.logb 2 ((y : ℝ) + 1) * G_r := hclock
      _ ≤ Real.logb 2 (M * (2 : ℝ) ^ t + 1) * G_r := mul_le_mul_of_nonneg_right hlog_le hG_r_nn
      _ = G_r * Real.logb 2 (M * (2 : ℝ) ^ t + 1) := mul_comm _ _
  have hr_le_t : r ≤ t := wordGeTwoCount_le_wordExcess hw
  have hG_mono : G_r ≤ G_t := by
    dsimp only [G_r, G_t]
    have hpow : γ ^ (r + 1) ≤ γ ^ (t + 1) := pow_le_pow_right₀ hγ_gt1.le (by omega)
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.logb 2 (M * (2 : ℝ) ^ t + 1) := by
    apply Real.logb_nonneg (by norm_num)
    have : 0 < M * (2 : ℝ) ^ t := by positivity
    linarith
  exact ⟨hr_bound, hr_bound.trans (mul_le_mul_of_nonneg_right hG_mono hlog_nn)⟩

end Langlands.SubLog3ClockExcess
