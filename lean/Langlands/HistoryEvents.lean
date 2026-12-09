import Langlands.History
import Collatz.Rank

/-!
# Coefficients and odd events of the actual history

Frobenius multiplies each history exponent by its power of two. Distinct odd
events cannot cancel: their original clocks are recovered as the two-adic
valuations of their exponents. Every positive shortcut orbit has odd events
beyond every prescribed clock.
-/

open scoped PowerSeries.WithPiTopology

namespace Langlands.History

attribute [local instance] Classical.propDecidable

/-- Equality of odd dyadic factorizations determines both factors. -/
theorem odd_dyadic_unique {a b j k : ℕ} (ha : Odd a) (hb : Odd b)
    (h : 2 ^ j * a = 2 ^ k * b) : j = k ∧ a = b := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hpa : multiplicity 2 a = 0 :=
    multiplicity_eq_zero_of_not_dvd
      ((not_congr even_iff_two_dvd).mp (Nat.not_even_iff_odd.mpr ha))
  have hpb : multiplicity 2 b = 0 :=
    multiplicity_eq_zero_of_not_dvd
      ((not_congr even_iff_two_dvd).mp (Nat.not_even_iff_odd.mpr hb))
  have he := congrArg (multiplicity 2) h
  rw [Nat.multiplicity_mul (pow_ne_zero _ (by decide)) ha0,
    Nat.multiplicity_mul (pow_ne_zero _ (by decide)) hb0,
    Nat.multiplicity_prime_pow, Nat.multiplicity_prime_pow, hpa, hpb, add_zero, add_zero] at he
  refine ⟨he, ?_⟩
  rw [he] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) h

private theorem coeff_term_pow_event (f : ℕ → ℕ) (n i m j : ℕ) :
    PowerSeries.coeff m ((term f n j) ^ (2 ^ i)) =
      if Odd ((f^[j]) n) ∧ 2 ^ (j + i) * ((f^[j]) n) = m then 1 else 0 := by
  classical
  by_cases ho : Odd ((f^[j]) n)
  · have he : (2 ^ j * ((f^[j]) n)) * 2 ^ i =
        2 ^ (j + i) * ((f^[j]) n) := by rw [pow_add]; ring
    simp only [term, ho, if_true, ← pow_mul, he, PowerSeries.coeff_X_pow,
      true_and, eq_comm]
  · simp [term, ho]

/-- A coefficient in any Frobenius power records exactly one actual odd event,
with its original iterate and clock. -/
theorem coeff_history_pow_event (f : ℕ → ℕ) (n i m : ℕ) :
    PowerSeries.coeff m ((history f n) ^ (2 ^ i)) =
      if ∃ j : ℕ, Odd ((f^[j]) n) ∧ 2 ^ (j + i) * ((f^[j]) n) = m
        then 1 else 0 := by
  classical
  have hs : Summable (fun j => (term f n j) ^ (2 ^ i)) :=
    (summable_term f n).map (iterateFrobenius Series 2 i) (continuous_pow (2 ^ i))
  have hp : (history f n) ^ (2 ^ i) = ∑' j, (term f n j) ^ (2 ^ i) :=
    (summable_term f n).map_tsum
      (iterateFrobenius Series 2 i) (continuous_pow (2 ^ i))
  rw [hp, hs.map_tsum (PowerSeries.coeff m)
    (PowerSeries.WithPiTopology.continuous_coeff F₂ m)]
  simp_rw [coeff_term_pow_event]
  by_cases he : ∃ j : ℕ, Odd ((f^[j]) n) ∧ 2 ^ (j + i) * ((f^[j]) n) = m
  · rw [if_pos he]
    obtain ⟨j, ho, hj⟩ := he
    rw [tsum_eq_single j]
    · simp [ho, hj]
    · intro k hkj
      apply if_neg
      rintro ⟨hok, hk⟩
      have hclock := (odd_dyadic_unique hok ho (hk.trans hj.symm)).1
      exact hkj (by omega)
  · rw [if_neg he]
    have hz (j : ℕ) : ¬ (Odd ((f^[j]) n) ∧
        2 ^ (j + i) * ((f^[j]) n) = m) := fun hj => he ⟨j, hj⟩
    simp only [hz, if_false, tsum_zero]

/-- Positive shortcut trajectories encounter odd states arbitrarily late. -/
theorem exists_odd_clock_ge (n : ℕ) (hn : 0 < n) (N : ℕ) :
    ∃ j ≥ N, Odd ((shortcut^[j]) n) := by
  have hpos : ∀ k, 0 < (shortcut^[k]) n := by
    intro k
    induction k with
    | zero => simpa using hn
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact Collatz.shortcutStep_pos ih
  let a := (shortcut^[N]) n
  let e := padicValNat 2 a
  have he : (shortcut^[e]) a = Collatz.TargetPredecessorSeed.oddPart a := by
    calc
      (shortcut^[e]) a =
          (shortcut^[e]) (2 ^ e * Collatz.TargetPredecessorSeed.oddPart a) :=
        congrArg _ (Collatz.TargetPredecessorSeed.oddPart_factorization a).symm
      _ = Collatz.TargetPredecessorSeed.oddPart a :=
        Collatz.HercherCycleData.iterate_halve _ _
  refine ⟨e + N, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  change Odd ((shortcut^[e]) a)
  rw [he]
  exact Collatz.TargetPredecessorSeed.oddPart_odd (hpos N)

end Langlands.History
