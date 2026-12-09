import DleenCollatz.WholeDescentBenford.Syracuse

/-!
# Paper 23: matched-base logarithmic dynamics

The exact rotation/correction identities below are unconditional. This file does
not identify the local Rhin exponents 10 or 11 with the manuscript's exponent
7.616. `Analytic`, `CharacterBounds`, and `Deterministic` now prove the analytic
chain and an unconditional exponent-ten shortcut rate. The final sharp exponent
still needs the external 7.616 linear-form bound.
-/

namespace Collatz.WholeDescentBenford

open Finset Function
open scoped Classical

noncomputable def logCorrection (B : ℝ) (n : ℕ) : ℝ :=
  Real.logb B (1 + 1 / (3 * (n : ℝ)))

theorem logb_three_mul_add_one (B : ℝ) {n : ℕ} (hn : 0 < n) :
    Real.logb B ((3 * n + 1 : ℕ) : ℝ) =
      Real.logb B n + Real.logb B 3 + logCorrection B n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcorr : (1 + 1 / (3 * (n : ℝ))) ≠ 0 := ne_of_gt (by positivity)
  have hfactor : ((3 * n + 1 : ℕ) : ℝ) =
      (n : ℝ) * 3 * (1 + 1 / (3 * (n : ℝ))) := by push_cast; field_simp
  rw [hfactor, Real.logb_mul (mul_ne_zero hnR (by norm_num)) hcorr,
    Real.logb_mul hnR (by norm_num)]
  rfl

theorem shortcut_log_increment (B : ℝ) {n : ℕ} (hn : 0 < n) :
    Real.logb B (shortcut n : ℝ) = Real.logb B n - Real.logb B 2 +
      (if Odd n then Real.logb B 3 + logCorrection B n else 0) := by
  have hpos : 0 < (shortcut n : ℝ) := Nat.cast_pos.mpr (shortcut_pos hn)
  have hlog := Real.logb_mul (b := B) (by norm_num : (2 : ℝ) ≠ 0) hpos.ne'
  by_cases ho : Odd n
  · have ht : 2 * shortcut n = 3 * n + 1 :=
      Terras.two_mul_accelerated_eq_of_not_even (Nat.not_even_iff_odd.mpr ho)
    have hcast : 2 * (shortcut n : ℝ) = ((3 * n + 1 : ℕ) : ℝ) := by exact_mod_cast ht
    rw [hcast, logb_three_mul_add_one B hn] at hlog
    simp only [ite_eq_left ho]
    linarith
  · have ht : 2 * shortcut n = n :=
      Terras.two_mul_accelerated_eq_of_even (Nat.not_odd_iff_even.mp ho)
    have hcast : 2 * (shortcut n : ℝ) = (n : ℝ) := by exact_mod_cast ht
    rw [hcast] at hlog
    simp only [ite_eq_right ho]
    linarith

/-- Exact shortcut rotation in matched base 3, including its integer lift. -/
theorem shortcut_matched_rotation {n : ℕ} (hn : 0 < n) (N : ℕ) :
    Real.logb 3 (orbit n N : ℝ) = Real.logb 3 n - N * Real.logb 3 2 +
      (oddCount n N : ℝ) +
      ∑ k ∈ range N, if Odd (orbit n k) then logCorrection 3 (orbit n k) else 0 := by
  induction N with
  | zero => simp [oddCount]
  | succ N ih =>
      have hstep := shortcut_log_increment 3 (orbit_pos hn N)
      have hc : oddCount n (N + 1) = oddCount n N +
          (if Odd (orbit n N) then 1 else 0) := by simp only [oddCount, sum_range_succ]
      rw [orbit_succ, hstep, ih, sum_range_succ, hc]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3)]
      split_ifs <;> push_cast <;> ring

/-- Exact ordinary-map matched increment in base 6. -/
theorem ordinary_matched_increment {n : ℕ} (hn : 0 < n) :
    Real.logb 6 (ordinary n : ℝ) = Real.logb 6 n - Real.logb 6 2 +
      (if Odd n then 1 + logCorrection 6 n else 0) := by
  have h23 : Real.logb 6 2 + Real.logb 6 3 = 1 := by
    rw [← Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num [Real.logb_self_eq_one]
  by_cases ho : Odd n
  · have he := Nat.not_even_iff_odd.mpr ho
    have hstep : ordinary n = 3 * n + 1 := by simp [ordinary, Terras.collatzStep, he]
    rw [hstep, logb_three_mul_add_one 6 hn]
    simp only [ite_eq_left ho]
    linarith
  · have he := Nat.not_odd_iff_even.mp ho
    have hstep : ordinary n = shortcut n := by
      change Terras.standard n = Terras.accelerated n
      exact (Terras.accelerated_eq_standard_of_even he).symm
    rw [hstep, shortcut_log_increment 6 hn]
    simp only [ite_eq_right ho, add_zero]

/-- Exact logarithmic Syracuse increment in an arbitrary real base. -/
theorem syracuse_log_increment (B : ℝ) {v : ℕ} (hv : 0 < v) :
    Real.logb B (syracuse v : ℝ) = Real.logb B v + Real.logb B 3 -
      Terras.twoAdicExponent (3 * v + 1) * Real.logb B 2 + logCorrection B v := by
  have hspos : 0 < syracuse v := by rw [syracuse_eq_oddPart]; exact oddPart_pos (by omega)
  have hedge : (2 : ℝ) ^ Terras.twoAdicExponent (3 * v + 1) * (syracuse v : ℝ) =
      ((3 * v + 1 : ℕ) : ℝ) := by
    rw [syracuse_eq_oddPart]
    exact_mod_cast oddPart_factorization (3 * v + 1)
  have hlog := Real.logb_mul (b := B)
    (pow_ne_zero (Terras.twoAdicExponent (3 * v + 1)) (by norm_num : (2 : ℝ) ≠ 0))
    (Nat.cast_ne_zero.mpr hspos.ne')
  rw [hedge, Real.logb_pow, logb_three_mul_add_one B hv] at hlog
  linarith

/-- Exact Syracuse matched increment in base 2; the valuation is an integer lift. -/
theorem syracuse_matched_increment {v : ℕ} (hv : 0 < v) :
    Real.logb 2 (syracuse v : ℝ) = Real.logb 2 v + Real.logb 2 3 -
      Terras.twoAdicExponent (3 * v + 1) + logCorrection 2 v := by
  simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] using
    syracuse_log_increment 2 hv

/-- Equation (product), with the correction retained exactly for every finite prefix. -/
theorem syracuse_log_product {n : ℕ} (hn : 0 < n) (t : ℕ) :
    Real.log (syracuse^[t] (oddPart n) : ℝ) = Real.log (oddPart n : ℝ) -
      (∑ i ∈ range t, ((valuationAt n i : ℝ) * Real.log 2 - Real.log 3)) +
      ∑ i ∈ range t, Real.log (1 + 1 / (3 * (syracuse^[i] (oddPart n) : ℝ))) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hp := (syracuse_iterate_pos_odd (oddPart_pos hn) (oddPart_odd hn) t).1
      have hs := syracuse_log_increment (Real.exp 1) hp
      simp only [Real.logb, Real.log_exp, div_one, logCorrection] at hs
      rw [iterate_succ_apply', hs, ih, sum_range_succ, sum_range_succ]
      unfold valuationAt
      ring

/-- Nonnegative correction with the exact reciprocal majorant used for variation. -/
theorem logCorrection_bounds {B : ℝ} (hB : 1 < B) {n : ℕ} (hn : 0 < n) :
    0 ≤ logCorrection B n ∧ logCorrection B n ≤ 1 / (3 * (n : ℝ) * Real.log B) := by
  have hlogB := Real.log_pos hB
  have hx : 0 < (1 + 1 / (3 * (n : ℝ))) := by positivity
  constructor
  · exact Real.logb_nonneg hB (le_add_of_nonneg_right (by positivity))
  · unfold logCorrection Real.logb
    have h := Real.log_le_sub_one_of_pos hx
    calc
      Real.log (1 + 1 / (3 * (n : ℝ))) / Real.log B ≤
          (1 / (3 * (n : ℝ))) / Real.log B :=
        div_le_div_of_nonneg_right (by linarith) hlogB.le
      _ = 1 / (3 * (n : ℝ) * Real.log B) := by ring

/-- Generic telescoping of the exact matched-base lift. -/
theorem rotation_lift_sum (x : ℕ → ℝ) (z : ℕ → ℤ) (c : ℕ → ℝ) (ω : ℝ)
    (hstep : ∀ k, x (k + 1) = x k + ω + (z k : ℝ) + c k) (N : ℕ) :
    x N = x 0 + N * ω + ((∑ k ∈ range N, z k : ℤ) : ℝ) + ∑ k ∈ range N, c k := by
  induction N with
  | zero => simp
  | succ N ih => rw [hstep, ih, sum_range_succ, sum_range_succ]; push_cast; ring

noncomputable def rhinExponent : ℝ := 952 / 125
noncomputable def discrepancyExponent : ℝ := 125 / 1077

/-- Exact decimal/rational dictionary; no weaker in-tree exponent is substituted. -/
theorem discrepancy_exponent_identity :
    rhinExponent = 7.616 ∧ discrepancyExponent = 1 / 8.616 ∧
      discrepancyExponent = 1 / (rhinExponent + 1) := by
  norm_num [rhinExponent, discrepancyExponent]

/-- The precise missing 7.616 linear-form input, recorded as a proposition rather
than an axiom or an unconditional theorem. -/
def Rhin7616Input : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p q : ℤ, (p, q) ≠ (0, 0) →
    c * Real.rpow (max |(p : ℝ)| |(q : ℝ)|) (-rhinExponent) ≤
      |p * Real.log 2 - q * Real.log 3|

/-- Finite end of the discrepancy argument: separating Fourier modes and inserting
a small-divisor aggregate bound. `a h` is a nonnegative Fourier majorant after
Abel summation; these are explicit analytic inputs, not a discrepancy conclusion. -/
theorem discrepancy_from_fourier_bounds (D C V N H η : ℝ) (s : Finset ℕ)
    (a d : ℕ → ℝ) (hC : 0 ≤ C) (hV : 0 ≤ V) (hN : 0 < N)
    (hET : D ≤ C * (1 / (H + 1) + (∑ h ∈ s, a h) / N))
    (hAbel : ∀ h ∈ s, a h ≤ (1 + V) / d h)
    (hsmall : ∑ h ∈ s, 1 / d h ≤ H ^ η * (1 + Real.log H)) :
    D ≤ C * (1 / (H + 1) + (1 + V) * H ^ η * (1 + Real.log H) / N) := by
  apply hET.trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ hN.le
  calc
    ∑ h ∈ s, a h ≤ ∑ h ∈ s, (1 + V) / d h := sum_le_sum hAbel
    _ = (1 + V) * ∑ h ∈ s, 1 / d h := by rw [mul_sum]; congr 1; funext h; ring
    _ ≤ (1 + V) * (H ^ η * (1 + Real.log H)) :=
      mul_le_mul_of_nonneg_left hsmall (by linarith)
    _ = (1 + V) * H ^ η * (1 + Real.log H) := by ring

/-- The exponent optimization in Theorem `thm:matched`. The supplied cutoff
estimate is the output still required from the small-divisor, Abel, and
Erdős--Turán argument. It is not asserted unconditionally here. -/
theorem discrepancy_rate_of_real_cutoff (D C N : ℝ) (hC : 0 ≤ C) (hN : 2 ≤ N)
    (hcut : ∀ H : ℝ, 1 ≤ H →
      D ≤ C * (1 / H + H ^ rhinExponent * (1 + Real.log N) ^ 2 / N)) :
    D ≤ (2 * C * (1 + 1 / Real.log 2) ^ 2) *
      N ^ (-discrepancyExponent) * (Real.log N) ^ 2 := by
  have hNp : 0 < N := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  have hlogN0 : 0 ≤ Real.log N := by linarith
  have hr : 0 ≤ discrepancyExponent := by norm_num [discrepancyExponent]
  have hH : 1 ≤ N ^ discrepancyExponent := Real.one_le_rpow (by linarith) hr
  have hpow : (N ^ discrepancyExponent) ^ rhinExponent / N = N ^ (-discrepancyExponent) := by
    calc
      (N ^ discrepancyExponent) ^ rhinExponent / N =
          N ^ (discrepancyExponent * rhinExponent) / N := by rw [Real.rpow_mul hNp.le]
      _ = N ^ (discrepancyExponent * rhinExponent - 1) := by
        rw [Real.rpow_sub hNp, Real.rpow_one]
      _ = N ^ (-discrepancyExponent) := by
        congr 1
        norm_num [discrepancyExponent, rhinExponent]
  have hinv : 1 / N ^ discrepancyExponent = N ^ (-discrepancyExponent) := by
    rw [Real.rpow_neg hNp.le, one_div]
  have hb := hcut (N ^ discrepancyExponent) hH
  have hrearr : (N ^ discrepancyExponent) ^ rhinExponent * (1 + Real.log N) ^ 2 / N =
      (N ^ (-discrepancyExponent)) * (1 + Real.log N) ^ 2 := by
    rw [mul_div_right_comm, hpow]
  rw [hinv, hrearr] at hb
  have hsq : 1 ≤ (1 + Real.log N) ^ 2 := by nlinarith
  have hpow0 : 0 ≤ N ^ (-discrepancyExponent) := (Real.rpow_pos_of_pos hNp _).le
  have hfirst : D ≤ 2 * C * N ^ (-discrepancyExponent) * (1 + Real.log N) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC hpow0)
    nlinarith
  have hratio : 1 ≤ Real.log N / Real.log 2 := (one_le_div hlog2).mpr hlogN
  have hlin : 1 + Real.log N ≤ (1 + 1 / Real.log 2) * Real.log N := by
    have heq : Real.log N / Real.log 2 = (1 / Real.log 2) * Real.log N := by ring
    rw [heq] at hratio
    nlinarith
  have hsq' := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log N) hlin 2
  have hm := mul_le_mul_of_nonneg_left hsq' (mul_nonneg (by positivity : 0 ≤ 2 * C) hpow0)
  calc
    D ≤ 2 * C * N ^ (-discrepancyExponent) * (1 + Real.log N) ^ 2 := hfirst
    _ ≤ 2 * C * N ^ (-discrepancyExponent) *
        ((1 + 1 / Real.log 2) * Real.log N) ^ 2 := hm
    _ = (2 * C * (1 + 1 / Real.log 2) ^ 2) *
        N ^ (-discrepancyExponent) * (Real.log N) ^ 2 := by ring

/-- The literal `O(N^(-1/8.616) (log N)^2)` statement from the supplied analytic
cutoff bound. The cutoff bound is still a hypothesis. -/
theorem discrepancy_isBigO_of_real_cutoff (D : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hD : ∀ N, 0 ≤ D N)
    (hcut : ∀ N : ℕ, 2 ≤ N → ∀ H : ℝ, 1 ≤ H →
      D N ≤ C * (1 / H + H ^ rhinExponent * (1 + Real.log N) ^ 2 / N)) :
    Asymptotics.IsBigO Filter.atTop D
      (fun N : ℕ => (N : ℝ) ^ (-discrepancyExponent) * (Real.log N) ^ 2) := by
  apply Asymptotics.IsBigO.of_bound (2 * C * (1 + 1 / Real.log 2) ^ 2)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hD N),
    abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ (-discrepancyExponent) * (Real.log N) ^ 2)]
  have h := discrepancy_rate_of_real_cutoff (D N) C N hC (by exact_mod_cast hN) (hcut N hN)
  nlinarith

end Collatz.WholeDescentBenford
