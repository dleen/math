import Mathlib

/-! # Paper 20: the exact small-period state bound -/

namespace Collatz.FlatCycles.SmallStateBound

/-- The least integer clock with `3^R < 2^K`. -/
def leastClock (R : ℕ) : ℕ := Nat.log2 (3^R)+1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The full 306-period maximum certificate, as a strict cleared inequality. -/
theorem all_small_bounds : ∀ r : Fin 307, 0 < r.val →
    4*r.val*2^(leastClock r.val) <
      399328*3*(2^(leastClock r.val)-3^r.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The displayed maximum is attained at `(R,K)=(306,485)`. -/
theorem maximum_attained : leastClock 306 = 485 ∧
    (4*306*2^(leastClock 306))/(3*(2^(leastClock 306)-3^306)) = 399327 := by decide +kernel

theorem leastClock_le {R K : ℕ} (h : 3^R < 2^K) : leastClock R ≤ K := by
  unfold leastClock
  rw [Nat.log2_eq_log_two]
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

theorem leastClock_gap (R : ℕ) : 3^R < 2^(leastClock R) := by
  unfold leastClock
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) _

/-- Monotonicity in the total halving clock extends the finite table to every level. -/
theorem bound_at_every_level {R K : ℕ} (hR : 0 < R) (hRmax : R ≤ 306)
    (hgap : 3^R < 2^K) :
    4*R*2^K < 399328*3*(2^K-3^R) := by
  have hc := all_small_bounds ⟨R, by omega⟩ hR
  have hlo := leastClock_gap R
  have hpow : 2^(leastClock R) ≤ 2^K := Nat.pow_le_pow_right (by decide) (leastClock_le hgap)
  have hd0 : 2^(leastClock R)-3^R+3^R = 2^(leastClock R) := Nat.sub_add_cancel hlo.le
  have hd : 2^K-3^R+3^R = 2^K := Nat.sub_add_cancel hgap.le
  have hp := Nat.mul_le_mul_right (399328*3-4*R) hpow
  have hcoeff : 399328*3-4*R+4*R = 399328*3 := by omega
  change 4*R*2^(leastClock R) < 399328*3*(2^(leastClock R)-3^R) at hc
  nlinarith

/-- Applying the table to the height-one numerator estimate bounds every odd state. -/
theorem state_le {R K x : ℕ} (hR : 0 < R) (hRmax : R ≤ 306) (hgap : 3^R < 2^K)
    (hsize : 3*(2^K-3^R)*x < 4*R*2^K) : x ≤ 399327 := by
  have hc := bound_at_every_level hR hRmax hgap
  have hg : 0 < 2^K-3^R := Nat.sub_pos_of_lt hgap
  nlinarith

end Collatz.FlatCycles.SmallStateBound
