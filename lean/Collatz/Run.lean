import Collatz.Corridor

namespace Collatz

/-- A single shortcut step advances the closed form for every positive
multiplier corridor. -/
theorem shortcutStep_corridor_mul_step {m j t : ℕ} (ht : 0 < t) (hj : j < m) :
    shortcutStep (3 ^ j * 2 ^ (m - j) * t - 1) =
      3 ^ (j + 1) * 2 ^ (m - (j + 1)) * t - 1 := by
  let q := 3 ^ j * 2 ^ (m - (j + 1)) * t
  have hq : 0 < q := by positivity
  have hexponent : m - j = (m - (j + 1)) + 1 := by omega
  have hfactor : 3 ^ j * 2 ^ (m - j) * t = 2 * q := by
    simp only [q, hexponent, pow_succ]
    ring_nf
  have hodd : Odd (2 * q - 1) := by
    rw [show 2 * q - 1 = 2 * (q - 1) + 1 by omega]
    exact odd_two_mul_add_one (q - 1)
  have hnumerator : 3 * (2 * q - 1) + 1 = 2 * (3 * q - 1) := by omega
  have hnext : 3 ^ (j + 1) * 2 ^ (m - (j + 1)) * t = 3 * q := by
    simp only [q, pow_succ]
    ring_nf
  rw [hfactor, shortcutStep_of_odd hodd, hnumerator]
  rw [Nat.mul_comm 2 (3 * q - 1)]
  rw [Nat.mul_div_left (3 * q - 1) (n := 2) (by decide), hnext]

/-- The first `j` shortcut steps from `2 ^ m * t - 1` have a closed form for
every positive multiplier `t`, including the boundary `j = m`. -/
theorem shortcutStep_iterate_two_pow_mul_sub_one
    (m j t : ℕ) (ht : 0 < t) (hj : j ≤ m) :
    (shortcutStep^[j]) (2 ^ m * t - 1) =
      3 ^ j * 2 ^ (m - j) * t - 1 := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
      have hjm : j ≤ m := Nat.le_of_succ_le hj
      rw [Function.iterate_succ_apply', ih m hjm]
      simpa [Nat.succ_eq_add_one] using
        (shortcutStep_corridor_mul_step
          (m := m) (j := j) (t := t) ht (Nat.lt_of_succ_le hj))

/-- Every input before the boundary of a positive multiplier corridor is odd. -/
theorem odd_shortcutStep_iterate_two_pow_mul_sub_one
    {m j t : ℕ} (ht : 0 < t) (hj : j < m) :
    Odd ((shortcutStep^[j]) (2 ^ m * t - 1)) := by
  rw [shortcutStep_iterate_two_pow_mul_sub_one m j t ht hj.le]
  let q := 3 ^ j * 2 ^ (m - (j + 1)) * t
  have hq : 0 < q := by positivity
  have hexponent : m - j = (m - (j + 1)) + 1 := by omega
  have hfactor : 3 ^ j * 2 ^ (m - j) * t = 2 * q := by
    simp only [q, hexponent, pow_succ]
    ring_nf
  rw [hfactor]
  rw [show 2 * q - 1 = 2 * (q - 1) + 1 by omega]
  exact odd_two_mul_add_one (q - 1)

/-- The shortcut orbit increases strictly at every adjacent step inside every
positive multiplier corridor. -/
theorem shortcutStep_iterate_strictMono_two_pow_mul_sub_one
    {m j t : ℕ} (ht : 0 < t) (hj : j < m) :
    (shortcutStep^[j]) (2 ^ m * t - 1) <
      (shortcutStep^[j + 1]) (2 ^ m * t - 1) := by
  rw [shortcutStep_iterate_two_pow_mul_sub_one m j t ht hj.le]
  rw [shortcutStep_iterate_two_pow_mul_sub_one
    m (j + 1) t ht (Nat.succ_le_iff.mpr hj)]
  let q := 3 ^ j * 2 ^ (m - (j + 1)) * t
  have hq : 0 < q := by positivity
  have hexponent : m - j = (m - (j + 1)) + 1 := by omega
  have hleft : 3 ^ j * 2 ^ (m - j) * t = 2 * q := by
    simp only [q, hexponent, pow_succ]
    ring_nf
  have hright : 3 ^ (j + 1) * 2 ^ (m - (j + 1)) * t = 3 * q := by
    simp only [q, pow_succ]
    ring_nf
  rw [hleft, hright]
  omega

end Collatz
