import DleenMath.NegativeHaarDrift.Drift

/-! # The polynomial starts and the cubic map in the binary return ladder -/
namespace DleenMath.NegativeHaarDrift.Binary
open Polynomial

noncomputable def Q : (ZMod 2)[X] := 1 + X + X ^ 3
noncomputable def cubic : (ZMod 2)[X] := (1 + X) ^ 3
noncomputable def returnState (M : ℕ) : (ZMod 2)[X] := X ^ (4 * M) * (1 + X) ^ M
noncomputable def start (M : ℕ) : (ZMod 2)[X] := (returnState M + 1) /ₘ Q

/-- The actual map `V`, equation `V` of Paper 22. -/
noncomputable def V (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  divX (divX ((if f.coeff 0 = 1 then cubic else 1) * f))

theorem Q_monic : Q.Monic := by
  unfold Q
  rw [add_comm]
  apply monic_X_pow_add
  compute_degree!

theorem Q_natDegree : Q.natDegree = 3 := by unfold Q; compute_degree!

theorem returnState_eq_pow (M : ℕ) : returnState M = (X ^ 4 * (1 + X)) ^ M := by
  simp [returnState, mul_pow, ← pow_mul]

/-- The divisibility assertion at the start of Theorem `ladder` holds for
all nonnegative integers `M`, not only the powers of two. -/
theorem Q_dvd_returnState_add_one (M : ℕ) : Q ∣ returnState M + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero (ZMod 2)[X] 2
  have hn : (-1 : (ZMod 2)[X]) = 1 := by linear_combination -h2
  have hbase : Q ∣ X ^ 4 * (1 + X) - 1 := by
    refine ⟨1 + X + X ^ 2, ?_⟩
    unfold Q
    linear_combination (-(1 + X + X ^ 2 + X ^ 3)) * h2
  have hp := hbase.trans (sub_dvd_pow_sub_pow (X ^ 4 * (1 + X)) 1 M)
  simpa [returnState_eq_pow, sub_eq_add_neg, hn] using hp

/-- Exact polynomial quotient, rather than an assumed rational state. -/
theorem Q_mul_start (M : ℕ) : Q * start M = returnState M + 1 := by
  have hmod := (modByMonic_eq_zero_iff_dvd Q_monic).mpr (Q_dvd_returnState_add_one M)
  have he := modByMonic_add_div (returnState M + 1) Q
  rw [hmod, zero_add] at he
  exact he

theorem returnState_natDegree (M : ℕ) : (returnState M).natDegree = 5 * M := by
  have hm : (1 + X : (ZMod 2)[X]) ≠ 0 := by
    simpa [multiplier] using multiplier_ne_zero (1 : ZMod 2)
  rw [returnState, natDegree_mul (by simp) (pow_ne_zero M hm), natDegree_X_pow,
    natDegree_pow]
  have hd : (1 + X : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
  rw [hd]
  omega

/-- The degree of the return-ladder starts. -/
theorem start_natDegree {M : ℕ} (hM : 0 < M) : (start M).natDegree = 5 * M - 3 := by
  rw [start, natDegree_divByMonic _ Q_monic, Q_natDegree]
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp [returnState_natDegree]; omega),
    returnState_natDegree]

theorem start_sixteen_degree : (start 16).natDegree = 77 := by
  norm_num [start_natDegree (by decide : 0 < 16)]

end DleenMath.NegativeHaarDrift.Binary
