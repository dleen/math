import Collatz.FirstReturn
import Collatz.SeamAffineWord
import Collatz.Rank
import Langlands.SourceRank

/-!
# The ordered carry is the integer word-ideal readout

The FIRST test in `problems/langlands/question.md` uses the raw carry, not
the normalized staircase numerator.  Here the natural and signed word
models agree on actual positive sources, and a strict carry law on some
admitted cut at every source implies ordinary Collatz convergence.
No existence or success of a coefficient-FIRST cut is assumed implicitly.
-/

namespace Langlands.Dynamics

open Collatz FirstReturn SeamAffineWord

theorem carry_cast (w : List Bool) : (cocycle w : ℤ) = wordC w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [cocycle, wordC, wordQ, oddCount, ih]

theorem denom_eq (w : List Bool) : denom w = wordD w := rfl

theorem shortcut_cast (n : ℕ) : shortcut (n : ℤ) = (shortcutStep n : ℤ) := by
  unfold shortcut DReflection.U shortcutStep
  by_cases h : Even n
  · simp [h]
  · simp [h]

theorem itinerary_admitted (n k : ℕ) : Admissible (parityWord n k) (n : ℤ) := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih => simpa [parityWord_succ, Admissible, shortcut_cast] using ih (shortcutStep n)

theorem length_itinerary (n k : ℕ) : (parityWord n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [parityWord_succ, ih]

/-- The based integer word used by the word-ideal construction is precisely
the chronological word of the natural shortcut, even at length zero. -/
theorem itinerary_eq_integer_word (n k : ℕ) :
    DReflection.word 3 1 (n : ℤ) k = parityWord n k := by
  simpa only [length_itinerary] using
    (admissible_iff_actualWord (parityWord n k) (n : ℤ)).mp (itinerary_admitted n k)

/-- The signed distance from the diagonal is exactly the ordered carry
minus the multiplier deficit. This identity handles all three comparisons. -/
theorem actual_endpoint_identity (n k : ℕ) :
    wordD (parityWord n k) * (n : ℤ) = wordC (parityWord n k) -
      ((shortcutStep^[k] n : ℤ) - n) * 2 ^ k := by
  let w := parityWord n k
  have len : w.length = k := length_itinerary n k
  have hc : InCylinder w n := by change parityWord n w.length = w; rw [len]
  simpa only [denom_eq, carry_cast, shift, len] using endpoint_identity hc

/-- One strict inequality, valid on every actual cut and also when D ≤ 0. -/
theorem descent_iff (n k : ℕ) :
    shortcutStep^[k] n < n ↔
      wordC (parityWord n k) < wordD (parityWord n k) * (n : ℤ) := by
  have hp : 0 < (2 : ℤ) ^ k := by positivity
  rw [actual_endpoint_identity, lt_sub_iff_add_lt, add_lt_iff_neg_left]
  simp only [mul_neg_iff, hp.not_gt, hp, and_false, and_true, false_or, sub_neg]
  exact_mod_cast Iff.rfl

/-- Equality is a FIRST failure, including when this cut actually closes. -/
theorem closed_iff_carry_eq (n k : ℕ) :
    shortcutStep^[k] n = n ↔ wordC (parityWord n k) = wordD (parityWord n k) * (n : ℤ) := by
  have hp : (2 : ℤ) ^ k ≠ 0 := by positivity
  rw [actual_endpoint_identity]
  constructor
  · intro e; rw [e]; ring
  · intro e
    have hzero : ((shortcutStep^[k] n : ℤ) - n) * 2 ^ k = 0 := by linarith
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hp)

/-- This is a test at a *given* FIRST; equality belongs to failure. -/
theorem firstFailure_iff_carry {n k : ℕ} (hn : 2 ≤ n)
    (hk : Langlands.SourceRank.IsCoefficientFirst n k) :
    Langlands.SourceRank.FirstFailure n k ↔
      wordD (parityWord n k) * (n : ℤ) ≤ wordC (parityWord n k) := by
  simp only [Langlands.SourceRank.FirstFailure, hn, hk, true_and]
  exact le_iff_le_iff_lt_iff_lt.mpr (descent_iff n k)

/-- A strict paid cut at every positive nonunit would suffice; each cut may
have its own length. The proof does not assume a common stopping time. -/
theorem ordinary_reaches_one_of_carry_law
    (law : ∀ n : ℕ, 1 < n → ∃ k, wordC (parityWord n k) < wordD (parityWord n k) * (n : ℤ)) :
    ∀ n : ℕ, 0 < n → ∃ j, step^[j] n = 1 := by
  intro n hn
  apply step_terminates_of_shortcut_terminates
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases one : n = 1
    · exact ⟨0, by simpa using one⟩
    · obtain ⟨k, hk⟩ := law n (by omega)
      have pos : ∀ j, 0 < shortcutStep^[j] n := by
        intro j; induction j with
        | zero => exact hn
        | succ j hr => exact (Function.iterate_succ_apply' shortcutStep j n).symm ▸ shortcutStep_pos hr
      obtain ⟨j, hj⟩ := ih _ ((descent_iff n k).mpr hk) (pos k)
      exact ⟨j + k, by rwa [Function.iterate_add_apply]⟩

/-- Copied from `Collatz/FixedRegionEquivalence.lean` at the pinned Collatz commit.
Only this orbit lemma is needed; it does not require that file's density theory. -/
theorem ordinary_iterate_dominates_shortcut (n j : ℕ) :
    ∃ k : ℕ, shortcutStep^[k] n ≤ step^[j] n := by
  induction j using Nat.strong_induction_on generalizing n with
  | ind j ih =>
      cases j with
      | zero => exact ⟨0, le_refl n⟩
      | succ j =>
          by_cases he : Even n
          · obtain ⟨k, hk⟩ := ih j (by omega) (shortcutStep n)
            refine ⟨k + 1, ?_⟩
            simpa only [Function.iterate_succ_apply,
              step_eq_shortcut_of_even he] using hk
          · have ho : Odd n := Nat.not_even_iff_odd.mp he
            cases j with
            | zero =>
                refine ⟨0, ?_⟩
                simp only [Function.iterate_zero_apply, Function.iterate_succ_apply,
                  step, if_neg he]
                omega
            | succ j =>
                obtain ⟨k, hk⟩ := ih j (by omega) (shortcutStep n)
                refine ⟨k + 1, ?_⟩
                change shortcutStep^[k + 1] n ≤ step^[j + 2] n
                calc
                  shortcutStep^[k + 1] n = shortcutStep^[k] (shortcutStep n) := by
                    rw [Function.iterate_succ_apply]
                  _ ≤ step^[j] (shortcutStep n) := hk
                  _ = step^[j] (step^[2] n) := by
                    rw [step_sq_eq_shortcut_of_odd ho]
                  _ = step^[j + 2] n := by
                    rw [Function.iterate_add_apply]

/-- An *arbitrary* strict paid cut at each nonunit is equivalent to ordinary
convergence. Requiring the cut to be the coefficient-FIRST is stronger. -/
theorem carry_law_iff_ordinary_convergence :
    (∀ n : ℕ, 1 < n → ∃ k, wordC (parityWord n k) < wordD (parityWord n k) * (n : ℤ)) ↔
      ∀ n : ℕ, 0 < n → ∃ j, step^[j] n = 1 := by
  refine ⟨ordinary_reaches_one_of_carry_law, ?_⟩
  intro hit n hn
  obtain ⟨j, hj⟩ := hit n (by omega)
  obtain ⟨k, hk⟩ := ordinary_iterate_dominates_shortcut n j
  exact ⟨k, (descent_iff n k).mp (lt_of_le_of_lt (hj ▸ hk) hn)⟩

end Langlands.Dynamics
