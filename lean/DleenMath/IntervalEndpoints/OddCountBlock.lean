import DleenMath.IntervalEndpoints.GapHeights

/-!
# A baseline multiplicative interval for odd times

This supplies the initial existence-of-an-odd-time step of the odd-count
block proof, with the exact `[u,3u)` window.
-/

namespace DleenMath.IntervalEndpoints

/-- At the size threshold used in the odd-count block argument there is
an odd time in the interval from `u` to `3u`. -/
theorem five_odd_time_in_triple_interval (z : ℤ) (hz : z ≠ 0) (u : ℕ) (hu : 0 < u)
    (hsize : (5 * |(z : ℝ)| + 3) ^ (10 : ℕ) ≤ (2 : ℝ) ^ u) :
    ∃ n, u ≤ n ∧ n < 3 * u ∧ ceilingOrbit 5 2 z n % 2 = 1 := by
  by_contra! h
  let Y := ceilingOrbit 5 2 z
  have hcarry (j : ℕ) (hj : j < 2 * u) : carry 5 2 Y (u + j) = 0 := by
    have hnot := h (u + j) (by omega) (by omega)
    have hmod₀ := Int.emod_nonneg (Y (u + j)) (by norm_num : (2 : ℤ) ≠ 0)
    have hmod₁ := Int.emod_lt_of_pos (Y (u + j)) (by norm_num : (0 : ℤ) < 2)
    change Y (u + j) % 2 ≠ 1 at hnot
    have hzero : Y (u + j) % 2 = 0 := by omega
    simpa only [Y, carry_ceilingOrbit, ceilingDigit_two 5 _ (by decide)] using hzero
  have he := finite_iteration 5 2 Y (fun j => carry 5 2 Y (u + j)) u (2 * u)
    (fun j _ => by unfold carry; ring)
  rw [wordCode_eq_zero 5 2 _ _ hcarry, add_zero] at he
  have hcp : IsCoprime (2 : ℤ) 5 := by norm_num
  have hdvd : (2 : ℤ) ^ (2 * u) ∣ Y u :=
    (hcp.pow (m := 2 * u) (n := 2 * u)).dvd_of_dvd_mul_left ⟨Y (u + 2 * u), he.symm⟩
  have hne : Y u ≠ 0 := by
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · exact ne_of_lt ((ceilingOrbit_five_strictAnti z hneg).antitone (Nat.zero_le u) |>.trans_lt hneg)
    · exact ne_of_gt (hpos.trans_le
        ((ceilingOrbit_strictMono 5 2 z (by norm_num) (by norm_num) hpos).monotone (Nat.zero_le u)))
  have hlow : (4 : ℝ) ^ u ≤ |(Y u : ℝ)| := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul]
    exact_mod_cast Int.le_abs_of_dvd hne hdvd
  have hg := ceilingOrbit_five_abs_growth z u
  have hhigh : |(Y u : ℝ)| ≤ (5 * |(z : ℝ)| + 3) * (5 / 2 : ℝ) ^ u := by
    change |(Y u : ℝ)| + 1 / 3 ≤ _ at hg
    have hle : |(z : ℝ)| + 1 / 3 ≤ 5 * |(z : ℝ)| + 3 := by linarith [abs_nonneg (z : ℝ)]
    linarith only [hg, mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (5 / 2 : ℝ) ^ u)]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (4 : ℝ) ^ u) (hlow.trans hhigh) 10
  rw [mul_pow, ← pow_mul, Nat.mul_comm u 10, pow_mul] at hpow
  have hup := mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ ((5 / 2 : ℝ) ^ u) ^ (10 : ℕ))
  have hcomm : ((5 / 2 : ℝ) ^ u) ^ (10 : ℕ) = ((5 / 2 : ℝ) ^ (10 : ℕ)) ^ u := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hcomm, ← mul_pow] at hup
  rw [hcomm] at hpow
  exact (not_le_of_gt (pow_lt_pow_left₀
    (by norm_num : 2 * (5 / 2 : ℝ) ^ (10 : ℕ) < 4 ^ (10 : ℕ))
    (by positivity) (by omega))).elim (hpow.trans hup)

end DleenMath.IntervalEndpoints
