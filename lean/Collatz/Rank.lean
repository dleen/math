import Collatz.Corridor

namespace Collatz

/-- The shortcut map preserves positivity. -/
theorem shortcutStep_pos {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
  by_cases he : Even n
  · rw [shortcutStep_of_even he]
    rcases he with ⟨k, hk⟩
    rw [hk]
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]
    omega
  · rw [shortcutStep_of_odd (Nat.not_even_iff_odd.mp he)]
    have hle : 2 ≤ 3 * n + 1 := by omega
    exact Nat.div_pos hle (by decide : 0 < 2)

/-- If a natural-valued rank strictly decreases at every nonterminal shortcut
step, then every positive integer reaches `1` under the shortcut map.

This is the generic well-foundedness half of the regular-rank certificate
program: the finite product graph supplies the descent hypothesis for a
concrete rank, and this theorem turns that hypothesis into termination. -/
theorem reaches_one_of_rank_descent
    (f : ℕ → ℕ)
    (hdesc : ∀ n, 1 < n → f (shortcutStep n) < f n) :
    ∀ n, 0 < n → ∃ k, (shortcutStep^[k]) n = 1 := by
  intro n hnpos
  let p : ℕ → Prop := fun r => ∀ m, 0 < m → f m = r → ∃ k, (shortcutStep^[k]) m = 1
  have hmain : ∀ r, (∀ s, s < r → p s) → p r := by
    intro r ih m hmpos hmr
    by_cases h1 : m = 1
    · subst h1
      exact ⟨0, rfl⟩
    · have hm : 1 < m := by omega
      have hlt : f (shortcutStep m) < r := by
        rw [← hmr]
        exact hdesc m hm
      have hmpos' : 0 < shortcutStep m := shortcutStep_pos hmpos
      rcases ih (f (shortcutStep m)) hlt (shortcutStep m) hmpos' rfl with ⟨k, hk⟩
      exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩
  exact Nat.strong_induction_on (motive := p) (f n) hmain n hnpos rfl

/-- A shortcut step equals one ordinary step on even inputs. -/
theorem step_eq_shortcut_of_even {n : ℕ} (hn : Even n) :
    step n = shortcutStep n :=
  (shortcutStep_eq_step_of_even hn).symm

/-- A shortcut step equals two ordinary steps on odd inputs. -/
theorem step_sq_eq_shortcut_of_odd {n : ℕ} (hn : Odd n) :
    (step^[2]) n = shortcutStep n := by
  have hstep : step n = 3 * n + 1 := by
    rw [step, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  have heven : Even (3 * n + 1) := by
    rcases hn with ⟨k, hk⟩
    rw [hk]
    refine ⟨3 * k + 2, ?_⟩
    ring
  have h2 : step (step n) = shortcutStep n := by
    rw [hstep]
    simp [step, heven, shortcutStep_of_odd hn]
  simpa [Function.iterate_succ_apply] using h2

/-- Reaching `1` under the shortcut map implies reaching `1` under the ordinary
Collatz map: each shortcut step is one or two ordinary steps. -/
theorem step_terminates_of_shortcut_terminates {n : ℕ}
    (h : ∃ k, (shortcutStep^[k]) n = 1) :
    ∃ m, (step^[m]) n = 1 := by
  rcases h with ⟨k, hk⟩
  induction k generalizing n with
  | zero =>
      simp at hk
      subst hk
      exact ⟨0, rfl⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      by_cases he : Even n
      · have hstep : shortcutStep n = step n := shortcutStep_eq_step_of_even he
        rw [hstep] at hk
        rcases ih hk with ⟨m, hm⟩
        exact ⟨m + 1, by simpa [Function.iterate_succ_apply] using hm⟩
      · have ho : Odd n := Nat.not_even_iff_odd.mp he
        have hsq : (step^[2]) n = shortcutStep n := step_sq_eq_shortcut_of_odd ho
        rw [← hsq] at hk
        rcases ih hk with ⟨m, hm⟩
        exact ⟨m + 2, by simpa [Function.iterate_add_apply] using hm⟩

end Collatz
