import Collatz.ShortcutPairKernel

/-!
# Finite absorbing words for every boundary offset

These are the decreasing signed-offset words from the accepted qualitative
proof. Existence of a finite word is not a pointwise assertion about actual
integers: only the seeds in that word's cylinder follow it.
-/

namespace Collatz.ShortcutPair

theorem run_zero_even (D : ℤ) (hD : D % 2 = 0) :
    run ⟨0, D⟩ [false] = ⟨0, D / 2⟩ := by
  simp [hD]

theorem run_zero_mod_four_three (D : ℤ) (hD : D % 4 = 3) :
    run ⟨0, D⟩ [false, true] = ⟨0, (3 * D - 1) / 4⟩ := by
  have hodd : D % 2 ≠ 0 := by omega
  have hnext : ((3 * D + 1) / 2) % 2 ≠ 0 := by omega
  simp only [run_cons, advance_odd_false 0 D hodd, advance_odd_true_succ 0 _ hnext,
    run_nil, pow_zero]
  congr 1
  omega

theorem run_zero_mod_four_one (D : ℤ) (hD : D % 4 = 1) :
    run ⟨0, D⟩ [true, true] = ⟨0, -(3 * D + 1) / 4⟩ := by
  have hodd : D % 2 ≠ 0 := by omega
  have hnext : ((1 - 3 * D) / 2) % 2 ≠ 0 := by omega
  simp only [run_cons, advance_odd_true_zero D hodd, advance_odd_true_succ 0 _ hnext,
    run_nil, pow_zero]
  congr 1
  omega

theorem run_zero_one : run ⟨0, 1⟩ [false, false, true] = absorbed := by decide

theorem run_zero_neg_one : run ⟨0, -1⟩ [true, false, true] = absorbed := by decide

private theorem natAbs_half_lt {D : ℤ} (hD : 1 < D.natAbs) :
    (D / 2).natAbs < D.natAbs := by
  have ha : |D / 2| < |D| := by
    rw [abs_lt]
    rcases le_total 0 D with h | h
    · simp only [abs_of_nonneg h]
      have hn : (D.natAbs : ℤ) = D := by simpa using (abs_of_nonneg h)
      omega
    · simp only [abs_of_nonpos h]
      have hn : (D.natAbs : ℤ) = -D := by simpa using (abs_of_nonpos h)
      omega
  have ha' : ((D / 2).natAbs : ℤ) < (D.natAbs : ℤ) := by simpa using ha
  exact_mod_cast ha'

private theorem natAbs_three_sub_one_lt {D : ℤ} (hD : 1 < D.natAbs)
    (hmod : D % 4 = 3) : ((3 * D - 1) / 4).natAbs < D.natAbs := by
  have ha : |(3 * D - 1) / 4| < |D| := by
    rw [abs_lt]
    rcases le_total 0 D with h | h
    · simp only [abs_of_nonneg h]
      have hn : (D.natAbs : ℤ) = D := by simpa using (abs_of_nonneg h)
      omega
    · simp only [abs_of_nonpos h]
      have hn : (D.natAbs : ℤ) = -D := by simpa using (abs_of_nonpos h)
      omega
  have ha' : (((3 * D - 1) / 4).natAbs : ℤ) < (D.natAbs : ℤ) := by simpa using ha
  exact_mod_cast ha'

private theorem natAbs_neg_three_add_one_lt {D : ℤ} (hD : 1 < D.natAbs)
    (hmod : D % 4 = 1) : (-(3 * D + 1) / 4).natAbs < D.natAbs := by
  have ha : |-(3 * D + 1) / 4| < |D| := by
    rw [abs_lt]
    rcases le_total 0 D with h | h
    · simp only [abs_of_nonneg h]
      have hn : (D.natAbs : ℤ) = D := by simpa using (abs_of_nonneg h)
      omega
    · simp only [abs_of_nonpos h]
      have hn : (D.natAbs : ℤ) = -D := by simpa using (abs_of_nonpos h)
      omega
  have ha' : ((-(3 * D + 1) / 4).natAbs : ℤ) < (D.natAbs : ℤ) := by simpa using ha
  exact_mod_cast ha'

/-- Every integer boundary offset has a finite labelled absorbing word. -/
theorem exists_absorbing_word (D : ℤ) :
    ∃ w : List Bool, run ⟨0, D⟩ w = absorbed := by
  induction hn : D.natAbs using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    by_cases h0 : D = 0
    · subst D
      exact ⟨[], rfl⟩
    by_cases h1 : D = 1
    · subst D
      exact ⟨[false, false, true], run_zero_one⟩
    by_cases hm1 : D = -1
    · subst D
      exact ⟨[true, false, true], run_zero_neg_one⟩
    have hbig : 1 < D.natAbs := by omega
    by_cases heven : D % 2 = 0
    · obtain ⟨w, hw⟩ := ih (D / 2).natAbs (by simpa [hn] using natAbs_half_lt hbig)
        (D / 2) rfl
      refine ⟨[false] ++ w, ?_⟩
      rw [run_append, run_zero_even D heven, hw]
    · have hmods : D % 4 = 1 ∨ D % 4 = 3 := by omega
      rcases hmods with hmod | hmod
      · obtain ⟨w, hw⟩ := ih (-(3 * D + 1) / 4).natAbs
          (by simpa [hn] using natAbs_neg_three_add_one_lt hbig hmod)
          (-(3 * D + 1) / 4) rfl
        refine ⟨[true, true] ++ w, ?_⟩
        rw [run_append, run_zero_mod_four_one D hmod, hw]
      · obtain ⟨w, hw⟩ := ih ((3 * D - 1) / 4).natAbs
          (by simpa [hn] using natAbs_three_sub_one_lt hbig hmod)
          ((3 * D - 1) / 4) rfl
        refine ⟨[false, true] ++ w, ?_⟩
        rw [run_append, run_zero_mod_four_three D hmod, hw]

end Collatz.ShortcutPair
