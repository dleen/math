import DleenCollatz.GaoCountRigidity.Mass

namespace Collatz.GaoCountRigidity

open Collatz.Terras

theorem FirstHit.tail {n h : ℕ} (hf : FirstHit n (h + 1)) : FirstHit (Collatz.step n) h := by
  refine ⟨step_pos hf.1, ?_, ?_⟩
  · simpa only [Function.iterate_succ_apply] using hf.2.1
  · intro j hj hh
    exact hf.2.2 (j + 1) (by omega) (by simpa only [Function.iterate_succ_apply] using hh)

/-- Compression preserves both first hitting and the endpoint-excluded unit mass. -/
theorem firstHit_compression {n h : ℕ} (hf : FirstHit n h) :
    ShortcutFirstHit n (halvingCount n h) ∧
      unitReciprocalMass n h = shortcutUnitMass n (halvingCount n h) := by
  induction h using Nat.strong_induction_on generalizing n with
  | ind h ih =>
      cases h with
      | zero =>
          have hn : n = 1 := hf.2.1
          subst n
          exact ⟨by simp [ShortcutFirstHit, halvingCount], rfl⟩
      | succ h =>
          have hne : n ≠ 1 := hf.2.2 0 (by omega)
          by_cases he : Even n
          · have ht : accelerated n = Collatz.step n := by simp [accelerated, Collatz.step, he]
            have hs := ih h (by omega) hf.tail
            have hc : ShortcutFirstHit (accelerated n) (halvingCount (Collatz.step n) h) := by
              simpa only [ht] using hs.1
            have hp := hc.prepend hf.1 hne
            constructor
            · simpa only [halvingCount, ite_eq_left he, Nat.add_comm 1] using hp
            · simpa only [unitReciprocalMass, halvingCount, he, not_true_eq_false, false_and,
                ite_false, ite_true, zero_add, Nat.add_comm 1, shortcutUnitMass, shortcutSum, ht] using hs.2
          · have he' : Even (Collatz.step n) := by
              rw [Collatz.step, ite_eq_right he, Nat.even_iff]
              rw [Nat.even_iff] at he
              omega
            cases h with
            | zero =>
                have hh := hf.2.1
                have hnpos := hf.1
                simp [Collatz.step, he] at hh
                omega
            | succ h =>
                have ht : accelerated n = Collatz.step (Collatz.step n) := by
                  rw [accelerated, ite_eq_right he, Collatz.step, ite_eq_left he',
                    Collatz.step, ite_eq_right he]
                have hs := ih h (by omega) hf.tail.tail
                have hc : ShortcutFirstHit (accelerated n)
                    (halvingCount (Collatz.step (Collatz.step n)) h) := by
                  simpa only [ht] using hs.1
                have hp := hc.prepend hf.1 hne
                constructor
                · simpa only [halvingCount, ite_eq_right he, ite_eq_left he', zero_add,
                    Nat.add_comm 1] using hp
                · have hm := congrArg (fun x : ℝ =>
                    (if ¬Even n ∧ ¬3 ∣ n then 1 / (n : ℝ) else 0) + x) hs.2
                  simpa only [unitReciprocalMass, halvingCount, he, he', not_false_eq_true,
                    not_true_eq_false, true_and, false_and, ite_true, ite_false, zero_add,
                    add_zero, Nat.add_comm 1, shortcutUnitMass, shortcutSum, ht] using hm

/-- Uniform bound for the actual odd ternary-unit reciprocal mass of every
positive ordinary first-hit path. -/
theorem firstHit_unit_mass_lt_five {n h : ℕ} (hf : FirstHit n h) :
    unitReciprocalMass n h < 5 := by
  obtain ⟨hshortcut, hmass⟩ := firstHit_compression hf
  rw [hmass]
  exact shortcut_unit_mass_lt_five hshortcut

/-- Theorem 1, in the supplied finite first-hit witness formulation. -/
theorem uniform_correction_bound_firstHit {n h : ℕ} (hf : FirstHit n h) :
    1 ≤ correctionProduct n h ∧
      correctionProduct n h < (10 / 9 : ℝ) * Real.exp (5 / 3) ∧
      (10 / 9 : ℝ) * Real.exp (5 / 3) < 6 :=
  product_bound_of_unit_mass hf.1 (firstHit_unit_mass_lt_five hf)

/-- Theorem 1: uniform endpoint-excluded correction bound. -/
theorem uniform_correction_bound {n : ℕ} (hn : 0 < n) (hfinite : height n ≠ ⊤) :
    1 ≤ P n ∧ P n < (10 / 9 : ℝ) * Real.exp (5 / 3) ∧
      (10 / 9 : ℝ) * Real.exp (5 / 3) < 6 := by
  obtain ⟨h, hf⟩ := finite_height_iff.mp hfinite
  rw [hf.P_eq]
  exact product_bound_of_unit_mass hn (firstHit_unit_mass_lt_five hf)

/-- Theorem 2: Gao's equal-finite-height question, for the ordinary clock. -/
theorem gao_equal_height_count_rigidity {n : ℕ} (hn : 0 < n)
    (heq : height n = height (n + 1)) (hfinite : height n ≠ ⊤) :
    K n = K (n + 1) ∧ H n = H (n + 1) := by
  have hfinite₁ : height (n + 1) ≠ ⊤ := by rw [← heq]; exact hfinite
  have hp₀ := uniform_correction_bound hn hfinite
  have hp₁ := uniform_correction_bound (show 0 < n + 1 by omega) hfinite₁
  exact local_cap_rigidity_height hn heq hfinite
    (hp₀.2.1.trans hp₀.2.2).le (hp₁.2.1.trans hp₁.2.2).le

end Collatz.GaoCountRigidity
