import Collatz.Basic

namespace Collatz

/-- The shortcut Collatz map: even steps are halved once, while odd steps
include the forced halving after `3 * n + 1`. -/
def shortcutStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

@[simp]
theorem shortcutStep_of_even {n : ℕ} (hn : Even n) : shortcutStep n = n / 2 := by
  simp [shortcutStep, hn]

@[simp]
theorem shortcutStep_of_odd {n : ℕ} (hn : Odd n) :
    shortcutStep n = (3 * n + 1) / 2 := by
  simp [shortcutStep, Nat.not_even_iff_odd.mpr hn]

/-- On even inputs, the shortcut map agrees with the ordinary Collatz step. -/
theorem shortcutStep_eq_step_of_even {n : ℕ} (hn : Even n) :
    shortcutStep n = step n := by
  simp [shortcutStep, step, hn]

/-- On odd inputs, the shortcut map is the ordinary Collatz step followed by
its forced halving. -/
theorem shortcutStep_eq_step_div_two_of_odd {n : ℕ} (hn : Odd n) :
    shortcutStep n = step n / 2 := by
  simp [shortcutStep, step, Nat.not_even_iff_odd.mpr hn]

private theorem odd_two_mul_sub_one (q : ℕ) (hq : 0 < q) : Odd (2 * q - 1) := by
  rw [show 2 * q - 1 = 2 * (q - 1) + 1 by omega]
  exact odd_two_mul_add_one (q - 1)

private theorem shortcutStep_two_mul_sub_one (q : ℕ) (hq : 0 < q) :
    shortcutStep (2 * q - 1) = 3 * q - 1 := by
  rw [shortcutStep_of_odd (odd_two_mul_sub_one q hq)]
  have hnumerator : 3 * (2 * q - 1) + 1 = 2 * (3 * q - 1) := by omega
  rw [hnumerator]
  rw [Nat.mul_comm 2 (3 * q - 1)]
  exact Nat.mul_div_left (3 * q - 1) (n := 2) (by decide)

/-- A single shortcut step advances the closed form for the positive corridor. -/
theorem shortcutStep_corridor_step {m j : ℕ} (hj : j < m) :
    shortcutStep (3 ^ j * 2 ^ (m - j) - 1) =
      3 ^ (j + 1) * 2 ^ (m - (j + 1)) - 1 := by
  let q := 3 ^ j * 2 ^ (m - (j + 1))
  have hq : 0 < q := by positivity
  have hexponent : m - j = (m - (j + 1)) + 1 := by omega
  have hfactor : 3 ^ j * 2 ^ (m - j) = 2 * q := by
    simp only [q, hexponent, pow_succ]
    ring_nf
  rw [hfactor, shortcutStep_two_mul_sub_one q hq]
  simp only [q, pow_succ]
  ring_nf

/-- The first `j` shortcut steps from `2 ^ m - 1` have a closed form, including
the boundary `j = m`. -/
theorem shortcutStep_iterate_two_pow_sub_one (m j : ℕ) (hj : j ≤ m) :
    (shortcutStep^[j]) (2 ^ m - 1) = 3 ^ j * 2 ^ (m - j) - 1 := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
      have hjm : j ≤ m := Nat.le_of_succ_le hj
      rw [Function.iterate_succ_apply', ih m hjm]
      simpa [Nat.succ_eq_add_one] using
        (shortcutStep_corridor_step (j := j) (m := m) (Nat.lt_of_succ_le hj))

/-- Every input encountered before the boundary of the corridor is odd. -/
theorem odd_shortcutStep_iterate_two_pow_sub_one {m j : ℕ} (hj : j < m) :
    Odd ((shortcutStep^[j]) (2 ^ m - 1)) := by
  rw [shortcutStep_iterate_two_pow_sub_one m j hj.le]
  let q := 3 ^ j * 2 ^ (m - (j + 1))
  have hq : 0 < q := by positivity
  have hexponent : m - j = (m - (j + 1)) + 1 := by omega
  have hfactor : 3 ^ j * 2 ^ (m - j) = 2 * q := by
    simp only [q, hexponent, pow_succ]
    ring_nf
  rw [hfactor]
  exact odd_two_mul_sub_one q hq

/-- The shortcut orbit increases strictly at every step inside the corridor. -/
theorem shortcutStep_iterate_strictMono_two_pow_sub_one {m j : ℕ} (hj : j < m) :
    (shortcutStep^[j]) (2 ^ m - 1) <
      (shortcutStep^[j + 1]) (2 ^ m - 1) := by
  rw [shortcutStep_iterate_two_pow_sub_one m j hj.le]
  rw [shortcutStep_iterate_two_pow_sub_one m (j + 1) (Nat.succ_le_iff.mpr hj)]
  let q := 3 ^ j * 2 ^ (m - (j + 1))
  have hq : 0 < q := by positivity
  have hexponent : m - j = (m - (j + 1)) + 1 := by omega
  have hleft : 3 ^ j * 2 ^ (m - j) = 2 * q := by
    simp only [q, hexponent, pow_succ]
    ring_nf
  have hright : 3 ^ (j + 1) * 2 ^ (m - (j + 1)) = 3 * q := by
    simp only [q, pow_succ]
    ring_nf
  rw [hleft, hright]
  omega

end Collatz
