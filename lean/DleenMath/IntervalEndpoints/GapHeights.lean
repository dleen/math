import DleenMath.IntervalEndpoints.Canonical
import DleenMath.IntervalEndpoints.Explicit

/-!
# Signed height bounds from early repetitions

This file completes the numerical height and tail-exclusion step for the
71/100 repetition witnesses used by `thm:gaps-sturmian`. The combinatorial
existence of those witnesses (`lem:gaps-early-repeat`) is not assumed silently:
it is an explicit premise of the exclusion theorem.
-/
namespace DleenMath.IntervalEndpoints
open scoped Topology

/-- The growth envelope used in the gap arguments, for both signs and zero. -/
theorem ceilingOrbit_five_abs_growth (z : ℤ) (n : ℕ) :
    |(ceilingOrbit 5 2 z n : ℝ)| + 1 / 3 ≤
      (|(z : ℝ)| + 1 / 3) * (5 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (2 : ℝ) * ceilingOrbit 5 2 z (n + 1) =
        5 * ceilingOrbit 5 2 z n + ceilingDigit 5 2 (ceilingOrbit 5 2 z n) := by
      exact_mod_cast ceilingOrbit_equation 5 2 z n
    have hb := ceilingDigit_bounds 5 2 (ceilingOrbit 5 2 z n) (by norm_num)
    have hb0 : (0 : ℝ) ≤ ceilingDigit 5 2 (ceilingOrbit 5 2 z n) := by exact_mod_cast hb.1
    have hb1 : (ceilingDigit 5 2 (ceilingOrbit 5 2 z n) : ℝ) ≤ 1 := by exact_mod_cast hb.2
    have hab := abs_add_le (5 * (ceilingOrbit 5 2 z n : ℝ))
      (ceilingDigit 5 2 (ceilingOrbit 5 2 z n) : ℝ)
    rw [← he, abs_mul, abs_mul, abs_of_nonneg hb0] at hab
    norm_num at hab
    change 2 * |(ceilingOrbit 5 2 z (n + 1) : ℝ)| ≤
      5 * |(ceilingOrbit 5 2 z n : ℝ)| + ceilingDigit 5 2 (ceilingOrbit 5 2 z n) at hab
    rw [pow_succ]
    nlinarith

/-- Negative integer orbits strictly decrease at multiplier five. -/
theorem ceilingOrbit_five_strictAnti (z : ℤ) (hz : z < 0) :
    StrictAnti (ceilingOrbit 5 2 z) := by
  have hneg (n : ℕ) : ceilingOrbit 5 2 z n < 0 := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      exact (ceilingStep_lt_of_negative 5 _ (by omega) ih).trans ih
  exact strictAnti_nat_of_succ_lt (fun n =>
    ceilingStep_lt_of_negative 5 _ (by omega) (hneg n))

/-- Equal parity blocks give the manuscript's signed clean-factor height
inequality; the nonzero-start condition excludes the stationary zero orbit. -/
theorem five_signed_repeated_factor_bound (z : ℤ) (hz : z ≠ 0) (i j L : ℕ)
    (hij : i < j)
    (hmatch : ∀ k < L, carry 5 2 (ceilingOrbit 5 2 z) (j + k) =
      carry 5 2 (ceilingOrbit 5 2 z) (i + k)) :
    (2 : ℝ) ^ L ≤ |((ceilingOrbit 5 2 z j - ceilingOrbit 5 2 z i : ℤ) : ℝ)| ∧
    |((ceilingOrbit 5 2 z j - ceilingOrbit 5 2 z i : ℤ) : ℝ)| <
      (|(z : ℝ)| + 1 / 3) * (5 / 2 : ℝ) ^ j := by
  have hcop : IsCoprime (5 : ℤ) 2 := by norm_num
  have hdvd := equal_factor_dvd 5 2 hcop (ceilingOrbit 5 2 z) i j L hmatch
  have hdiff : ceilingOrbit 5 2 z j - ceilingOrbit 5 2 z i ≠ 0 ∧
      |((ceilingOrbit 5 2 z j - ceilingOrbit 5 2 z i : ℤ) : ℝ)| <
        |(ceilingOrbit 5 2 z j : ℝ)| := by
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hm := ceilingOrbit_five_strictAnti z hneg
      have hji := hm hij
      have hi : ceilingOrbit 5 2 z i < 0 :=
        (hm.antitone (Nat.zero_le i)).trans_lt hneg
      have hjiR : (ceilingOrbit 5 2 z j : ℝ) < ceilingOrbit 5 2 z i := by exact_mod_cast hji
      have hiR : (ceilingOrbit 5 2 z i : ℝ) < 0 := by exact_mod_cast hi
      refine ⟨sub_ne_zero.mpr (ne_of_lt hji), ?_⟩
      push_cast
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    · have hm := ceilingOrbit_strictMono 5 2 z (by norm_num) (by norm_num) hpos
      have hji := hm hij
      have hi : 0 < ceilingOrbit 5 2 z i := hpos.trans_le (hm.monotone (Nat.zero_le i))
      have hjiR : (ceilingOrbit 5 2 z i : ℝ) < ceilingOrbit 5 2 z j := by exact_mod_cast hji
      have hiR : (0 : ℝ) < ceilingOrbit 5 2 z i := by exact_mod_cast hi
      refine ⟨sub_ne_zero.mpr (ne_of_gt hji), ?_⟩
      push_cast
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
  constructor
  · exact_mod_cast Int.le_abs_of_dvd hdiff.1 hdvd
  · linarith [ceilingOrbit_five_abs_growth z j]

set_option maxRecDepth 4000 in
/-- The strictly positive gain supplied by the exact 71/100 constant. -/
theorem sturmian_height_gain_positive :
    0 < Real.log 2 - (71 / 100 : ℝ) * Real.log (5 / 2 : ℝ) := by
  have hpow : (5 / 2 : ℝ) ^ 71 < (2 : ℝ) ^ 100 := by
    have h : (5 : ℝ) ^ 71 < 2 ^ 171 := by exact_mod_cast sturmian_gap_constant
    rw [div_pow]
    apply (div_lt_iff₀ (by positivity)).mpr
    calc
      (5 : ℝ) ^ 71 < 2 ^ 171 := h
      _ = (2 : ℝ) ^ 100 * 2 ^ 71 := by norm_num
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (5 / 2 : ℝ) ^ 71) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith

/-- The full analytic height step after an encoded early repeat has been
located. `mu` and `delta` are the manuscript's mean tile length and discrepancy. -/
theorem sturmian_height_of_early_repeat (z : ℤ) (hz : z ≠ 0)
    (mu delta : ℝ) (m i j L : ℕ) (hij : i < j)
    (hL : mu * m - delta ≤ L)
    (hJ : (j : ℝ) ≤ (71 / 100 : ℝ) * mu * m + delta)
    (hmatch : ∀ k < L, carry 5 2 (ceilingOrbit 5 2 z) (j + k) =
      carry 5 2 (ceilingOrbit 5 2 z) (i + k)) :
    (Real.log 2 - (71 / 100 : ℝ) * Real.log (5 / 2 : ℝ)) * mu * m -
      (Real.log 2 + Real.log (5 / 2 : ℝ)) * delta <
        Real.log (|(z : ℝ)| + 1 / 3) := by
  have hb := five_signed_repeated_factor_bound z hz i j L hij hmatch
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)
    (lt_of_le_of_lt hb.1 hb.2)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : 0 < Real.log (5 / 2 : ℝ) := Real.log_pos (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hL hlog2.le,
    mul_le_mul_of_nonneg_right hJ hlogb.le]

/-- Arbitrarily long 71/100 encoded repetitions exclude a nonzero integer
start. The existence of those repetitions is the explicit missing
combinatorial premise for the full Sturmian exclusion. -/
theorem early_repetitions_exclude_integer (z : ℤ) (hz : z ≠ 0)
    (mu delta : ℝ) (hmu : 0 < mu)
    (hrepeats : ∀ M : ℕ, ∃ m ≥ M, ∃ i j L : ℕ, i < j ∧
      mu * m - delta ≤ L ∧ (j : ℝ) ≤ (71 / 100 : ℝ) * mu * m + delta ∧
      ∀ k < L, carry 5 2 (ceilingOrbit 5 2 z) (j + k) =
        carry 5 2 (ceilingOrbit 5 2 z) (i + k)) : False := by
  let gain := (Real.log 2 - (71 / 100 : ℝ) * Real.log (5 / 2 : ℝ)) * mu
  have hg : 0 < gain := mul_pos sturmian_height_gain_positive hmu
  let B := Real.log (|(z : ℝ)| + 1 / 3) +
    (Real.log 2 + Real.log (5 / 2 : ℝ)) * delta
  obtain ⟨M, hM⟩ := exists_nat_gt (B / gain)
  obtain ⟨m, hm, i, j, L, hij, hL, hJ, hmatch⟩ := hrepeats M
  have hh := sturmian_height_of_early_repeat z hz mu delta m i j L hij hL hJ hmatch
  have hmR : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hbound : B < gain * m := by
    have := (div_lt_iff₀ hg).mp hM
    nlinarith
  dsimp [B, gain] at hbound
  linarith

end DleenMath.IntervalEndpoints
