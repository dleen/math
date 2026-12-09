import DleenMath.IntervalEndpoints.Canonical

/-!
# Exact clean stretches and isolated errors

These are the integral divisibility steps of `thm:canonical-shift-errors`.
In particular the two local targets are constructed, with the exact exponents,
from the orbit recurrence. The asymptotic two-target estimate from the appendix
is not assumed or proved in this file.
-/
namespace DleenMath.IntervalEndpoints

/-- A clean stretch has both denominator divisibility at its start and
numerator divisibility at its end. -/
theorem clean_stretch_powers (P q : ℤ) (hq : q ≠ 0) (hcop : IsCoprime P q)
    (u d : ℕ → ℤ) (a g : ℕ)
    (hrec : ∀ j < g, q * u (a + j + 1) = P * u (a + j) + d (a + j))
    (hclean : ∀ j < g, d (a + j) = 0) :
    ∃ k : ℤ, u a = q ^ g * k ∧ u (a + g) = P ^ g * k := by
  have he := finite_iteration P q u (fun j => d (a + j)) a g hrec
  rw [wordCode_eq_zero P q _ g hclean, add_zero] at he
  have hd : q ^ g ∣ P ^ g * u a := ⟨u (a + g), he.symm⟩
  obtain ⟨k, hk⟩ := hcop.pow.symm.dvd_of_dvd_mul_left hd
  refine ⟨k, hk, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero g hq)
  rw [he, hk]
  ring

/-- The two integer targets surrounding an isolated error. There are g clean
steps before the error and h-1 clean steps after it, including h=1.
This proves the exact divisibilities used before the two-target estimate. -/
theorem isolated_error_targets (P q : ℤ) (hq : q ≠ 0) (hcop : IsCoprime P q)
    (u d : ℕ → ℤ) (a g h : ℕ) (hh : 1 ≤ h)
    (hrec : ∀ j < g + h, q * u (a + j + 1) = P * u (a + j) + d (a + j))
    (hbefore : ∀ j < g, d (a + j) = 0)
    (hafter : ∀ j, 0 < j → j < h → d (a + g + j) = 0) :
    P ^ (g + 1) ∣ P * u (a + g) ∧ q ^ h ∣ P * u (a + g) + d (a + g) := by
  obtain ⟨k, _, hk⟩ := clean_stretch_powers P q hq hcop u d a g
    (fun j hj => hrec j (by omega)) hbefore
  constructor
  · refine ⟨k, ?_⟩
    rw [hk, pow_succ]
    ring
  · have he := finite_iteration P q u (fun j => d (a + g + j)) (a + g) h
      (fun j hj => by simpa only [Nat.add_assoc] using hrec (g + j) (by omega))
    have hcode : wordCode P q (fun j => d (a + g + j)) h = P ^ (h - 1) * d (a + g) := by
      rw [wordCode_eq_sum, Finset.sum_eq_single 0]
      · simp
      · intro j hj hj0
        rw [hafter j (by omega) (Finset.mem_range.mp hj), mul_zero]
      · intro hn
        exact (hn (Finset.mem_range.mpr (by omega))).elim
    rw [hcode] at he
    have hp : P ^ h = P ^ (h - 1) * P := by rw [← pow_succ, Nat.sub_add_cancel hh]
    have hd : q ^ h ∣ P ^ (h - 1) * (P * u (a + g) + d (a + g)) := by
      refine ⟨u (a + g + h), ?_⟩
      rw [he, hp]
      ring
    exact hcop.pow.symm.dvd_of_dvd_mul_left hd

/-- Restarting the canonical orbit at any time, not just one step. -/
theorem ceilingOrbit_restart_add (P q z : ℤ) (a n : ℕ) :
    ceilingOrbit P q (ceilingOrbit P q z a) n = ceilingOrbit P q z (a + n) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [← Nat.add_assoc, ceilingOrbit_succ, ih]

/-- Integer state difference used in the canonical shift-error theorem. -/
def canonicalDifference (P q z : ℤ) (r t : ℕ) : ℤ :=
  ceilingOrbit P q z (r + t) - ceilingOrbit P q z t

/-- The exact difference recurrence, including the signed carry error. -/
theorem canonicalDifference_equation (P q z : ℤ) (r t : ℕ) :
    q * canonicalDifference P q z r (t + 1) = P * canonicalDifference P q z r t +
      (carry P q (ceilingOrbit P q z) (r + t) - carry P q (ceilingOrbit P q z) t) := by
  unfold canonicalDifference carry
  simp only [Nat.add_assoc]
  ring

/-- Strict positivity of every shifted state difference. -/
theorem canonicalDifference_pos (P q z : ℤ) (hq : 0 < q) (hP : q < P)
    (hz : 0 < z) (r t : ℕ) (hr : 1 ≤ r) : 0 < canonicalDifference P q z r t := by
  exact sub_pos.mpr (ceilingOrbit_strictMono P q z hq hP hz (by omega : t < r + t))

/-- Both geometric bounds for the positive difference in
`eq:canonical-differences` and the E>=1 proof. -/
theorem canonicalDifference_bounds (P q z : ℤ) (hq : 0 < q) (hP : q < P)
    (hz : 0 < z) (r t : ℕ) :
    (((P / q : ℝ) ^ r - 1) * ceilingOrbit P q z t) ≤ (canonicalDifference P q z r t : ℝ) ∧
    (canonicalDifference P q z r t : ℝ) ≤
      ((z : ℝ) + (q - 1 : ℝ) / (P - q)) * (P / q : ℝ) ^ (r + t) := by
  have hmono := (ceilingOrbit_strictMono P q z hq hP hz).monotone
  have hpos : 0 < ceilingOrbit P q z t := lt_of_lt_of_le hz (by simpa using hmono (show 0 ≤ t by omega))
  have hg := (ceilingOrbit_growth P q (ceilingOrbit P q z t) hq hP hpos r).1
  rw [ceilingOrbit_restart_add, Nat.add_comm t r] at hg
  have hu := (ceilingOrbit_growth P q z hq hP hz (r + t)).2
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
  have hpq : (q : ℝ) < P := by exact_mod_cast hP
  have hB : 0 ≤ (q - 1 : ℝ) / (P - q) := div_nonneg (by linarith) (by linarith)
  have htpos : (0 : ℝ) < ceilingOrbit P q z t := by exact_mod_cast hpos
  dsimp [canonicalDifference]
  push_cast
  constructor <;> nlinarith

end DleenMath.IntervalEndpoints
