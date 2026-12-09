import Langlands.HistoryOrbitHorizon
import Mathlib.Data.Nat.Log

/-!
# The exact first-hit clock from the history polynomial height

If the actual shortcut orbit first hits one at clock `t`, the polynomial
right-hand side `B` of `W_n^4 + W_n = B` has degree in `[2^t, 2^(t+1))`.
Thus the floor of its binary logarithm recovers the first-hit clock exactly.
-/

open scoped Polynomial PowerSeries.WithPiTopology

namespace Langlands.History

/-- Clock-weighted shortcut states are nondecreasing. -/
theorem weighted_shortcut_monotone (n : ℕ) :
    Monotone (fun j : ℕ => 2 ^ j * ((shortcut^[j]) n)) := by
  apply monotone_nat_of_le_succ
  intro j
  rcases Nat.even_or_odd ((shortcut^[j]) n) with he | ho
  · rw [weighted_shortcut_even n j he]
  · rw [weighted_shortcut_odd n j ho]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (Nat.le_add_right _ _)

/-- Before a hit of one, every odd-event exponent is at most a third of
the weighted state at that hit. -/
theorem headPolynomial_natDegree_le_of_hits_one (n t : ℕ)
    (ht : (shortcut^[t]) n = 1) :
    (headPolynomial shortcut n t).natDegree ≤ 2 ^ t / 3 := by
  classical
  unfold headPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  by_cases ho : Odd ((shortcut^[j]) n)
  · rw [if_pos ho, Polynomial.natDegree_X_pow]
    have hjt : j < t := Finset.mem_range.mp hj
    have hw := weighted_shortcut_monotone n (show j + 1 ≤ t by omega)
    dsimp only at hw
    rw [weighted_shortcut_odd n j ho, ht, mul_one] at hw
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    calc
      (2 ^ j * ((shortcut^[j]) n)) * 3 = 3 * (2 ^ j * ((shortcut^[j]) n)) := Nat.mul_comm _ _
      _ ≤ 3 * (2 ^ j * ((shortcut^[j]) n)) + 2 ^ j := Nat.le_add_right _ _
      _ ≤ 2 ^ t := hw
  · simp only [if_neg ho, Polynomial.natDegree_zero, Nat.zero_le]

/-- After a hit of one, the degree-four history equation has an explicit
finite-head right-hand side. -/
theorem eventualRhs_of_hits_one (n t : ℕ) (ht : (shortcut^[t]) n = 1) :
    eventualRhs shortcut n t 2 = (headPolynomial shortcut n t) ^ 4 +
      headPolynomial shortcut n t + Polynomial.X ^ (2 ^ t) := by
  have hh : headPolynomial shortcut 1 2 = Polynomial.X := by
    norm_num [headPolynomial, Finset.sum_range_succ, Function.iterate_succ_apply,
      shortcut, Collatz.shortcutStep]
  simp only [eventualRhs, ht, hh, show 2 ^ 2 = 4 by decide]

/-- At the first hit of one, the exponent `2^t` survives in the degree-four
history equation: a cancelling Frobenius term would be an earlier hit. -/
theorem coeff_eventualRhs_at_first_hit_one (n t : ℕ) (ht : (shortcut^[t]) n = 1)
    (hfirst : ∀ j < t, (shortcut^[j]) n ≠ 1) :
    (eventualRhs shortcut n t 2).coeff (2 ^ t) = 1 := by
  classical
  have hbase : PowerSeries.coeff (2 ^ t) (history shortcut n) = 1 := by
    have he : ∃ j : ℕ, Odd ((shortcut^[j]) n) ∧
        2 ^ (j + 0) * ((shortcut^[j]) n) = 2 ^ t := ⟨t, by simp [ht]⟩
    simpa only [pow_zero, pow_one, if_pos he] using coeff_history_pow_event shortcut n 0 (2 ^ t)
  have hshift : PowerSeries.coeff (2 ^ t) ((history shortcut n) ^ (2 ^ 2)) = 0 := by
    rw [coeff_history_pow_event]
    apply if_neg
    rintro ⟨j, ho, hj⟩
    obtain ⟨hclock, hstate⟩ := odd_dyadic_unique ho (by decide : Odd (1 : ℕ))
      (show 2 ^ (j + 2) * ((shortcut^[j]) n) = 2 ^ t * 1 by simpa only [mul_one] using hj)
    exact hfirst j (by omega) hstate
  have hc : (shortcut^[2]) ((shortcut^[t]) n) = (shortcut^[t]) n := by
    rw [ht]
    exact shortcut_unit_cycle
  have he := congrArg (PowerSeries.coeff (2 ^ t)) (eventual_rhs_equation shortcut n t 2 hc)
  rw [map_add, hshift, hbase, zero_add, Polynomial.coeff_coe] at he
  exact he.symm

/-- The degree of the actual degree-four history equation lies in the
dyadic interval indexed by the first-hit clock. -/
theorem first_hit_one_natDegree_bounds (n t : ℕ) (ht : (shortcut^[t]) n = 1)
    (hfirst : ∀ j < t, (shortcut^[j]) n ≠ 1) :
    2 ^ t ≤ (eventualRhs shortcut n t 2).natDegree ∧
      (eventualRhs shortcut n t 2).natDegree < 2 ^ (t + 1) := by
  constructor
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_eventualRhs_at_first_hit_one n t ht hfirst]
    exact one_ne_zero
  · have hh := headPolynomial_natDegree_le_of_hits_one n t ht
    have hthree : 3 * (headPolynomial shortcut n t).natDegree ≤ 2 ^ t := by
      have hm := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp hh
      omega
    have hpos : 0 < 2 ^ t := by positivity
    rw [eventualRhs_of_hits_one n t ht]
    apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · rw [Polynomial.natDegree_pow, pow_succ]
        omega
      · rw [pow_succ]
        omega
    · rw [Polynomial.natDegree_X_pow, pow_succ]
      omega

/-- The floor of the binary logarithm of the actual history polynomial degree is exactly
the first shortcut clock at which the source reaches one. -/
theorem log2_eventualRhs_natDegree_eq_first_hit (n t : ℕ)
    (ht : (shortcut^[t]) n = 1) (hfirst : ∀ j < t, (shortcut^[j]) n ≠ 1) :
    (eventualRhs shortcut n t 2).natDegree.log2 = t := by
  obtain ⟨hl, hu⟩ := first_hit_one_natDegree_bounds n t ht hfirst
  rw [Nat.log2_eq_log_two]
  exact Nat.log_eq_of_pow_le_of_lt_pow hl hu

end Langlands.History
