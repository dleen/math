import DleenMath.NegativeHaarDrift.TernaryBounds
import DleenMath.NegativeHaarDrift.TernaryIntermediate

/-! # The square-root lower bound in Theorem `twin` -/
namespace DleenMath.NegativeHaarDrift
open Polynomial

theorem R_seed_ne_zero (n : ℕ) : Collatz.F3Twin.R^[n] (1 : (ZMod 3)[X]) ≠ 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have hr : Collatz.F3Twin.R (1 : (ZMod 3)[X]) = X := by
      simpa using Collatz.F3Twin.R_X_mul_add_C_one (0 : (ZMod 3)[X])
    have hm := R_degree_monotone (1 : (ZMod 3)[X]) (show 1 ≤ n + 1 by omega)
    change (Collatz.F3Twin.R 1).natDegree ≤ _ at hm
    rw [hr, natDegree_X] at hm
    intro hz
    simp [hz] at hm

/-- Theorem `twin`, the exact stated bound, with natural division and
`Nat.sqrt` spelling the two floors and the square root. -/
theorem ternary_seed_sqrt_bound (n : ℕ) :
    6 * Nat.sqrt (n / 6 / 3) + 5 ≤
      (Collatz.F3Twin.S^[n] (1 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6)).natDegree := by
  have hs : Nat.sqrt (n / 6 / 3) ^ 2 ≤ n / 6 / 3 := by
    simpa [pow_two] using Nat.sqrt_le (n / 6 / 3)
  have hmul : 3 * (n / 6 / 3) ≤ n / 6 := by omega
  have hB := twin_seed_degree_after_square (Nat.sqrt (n / 6 / 3)) (n / 6) (by nlinarith)
  have hd := S_iota_intermediate_degree (R_seed_ne_zero (n / 6)) (n % 6) (by omega)
  have he : Collatz.F3Twin.S^[n] (Collatz.F3Twin.iota 1) =
      Collatz.F3Twin.S^[n % 6] (Collatz.F3Twin.iota (Collatz.F3Twin.R^[n / 6] 1)) := by
    conv_lhs => rw [← Nat.mod_add_div n 6]
    rw [Function.iterate_add_apply, Collatz.F3Twin.S_iterate_six_mul_iota]
  rw [← Collatz.F3Twin.iota_one, he]
  omega

end DleenMath.NegativeHaarDrift
