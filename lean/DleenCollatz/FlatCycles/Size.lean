import DleenCollatz.FlatCycles.Numerator

/-! # Paper 20: the height-one numerator size estimate, using only integer powers -/

namespace Collatz.FlatCycles

open scoped BigOperators

/-- A summand of the cycle numerator is bounded by raising to the odd period.
This avoids any irrational or real-power estimates in the size bound. -/
theorem numerator_term_bound {R K j p : ℕ} (hR : 0 < R) (hj : j < R)
    (hgap : 3^R < 2^K) (hp : p*R < j*K+2*R) :
    3*(3^(R-1-j)*2^p) < 4*2^K := by
  have hRj : 0 < R-j := Nat.sub_pos_of_lt hj
  have he : R-j = R-1-j+1 := by omega
  have hpwr : (3*(3^(R-1-j)*2^p))^R = (3^R)^(R-j)*2^(p*R) := by
    rw [show 3*(3^(R-1-j)*2^p) = 3^(R-j)*2^p by rw [he, pow_succ]; ring,
      mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    rw [Nat.mul_comm (R-j) R]
  have hpow := Nat.pow_lt_pow_left hgap hRj.ne'
  have hexp : K*(R-j)+p*R ≤ (K+2)*R := by
    have hsub : R-j+j = R := Nat.sub_add_cancel hj.le
    nlinarith
  have hbound : (3*(3^(R-1-j)*2^p))^R < (2^(K+2))^R := by
    rw [hpwr]
    calc
      _ < (2^K)^(R-j)*2^(p*R) := Nat.mul_lt_mul_of_pos_right hpow (by positivity)
      _ = 2^(K*(R-j)+p*R) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2^((K+2)*R) := Nat.pow_le_pow_right (by decide) hexp
      _ = _ := pow_mul _ _ _
  have hh := (Nat.pow_lt_pow_iff_left hR.ne').mp hbound
  simpa only [pow_add, show (2 : ℕ)^2 = 4 by decide, mul_comm] using hh

/-- A height-one floor formula implies the strict clock bound used above. -/
theorem clock_bound_of_height_one {R K a j p d₀ dⱼ : ℕ} (hR : 0 < R) (hd : d₀ ≤ 1)
    (hp : p+dⱼ+a*K/R = (a+j)*K/R+d₀) : p*R < j*K+2*R := by
  have hdiv0 := Nat.div_add_mod (a*K) R
  have hdivj := Nat.div_add_mod ((a+j)*K) R
  have hrem0 := Nat.mod_lt (a*K) hR
  have hmul := congrArg (fun n : ℕ => n*R) hp
  have hdR := Nat.mul_le_mul_right R hd
  have hdj : 0 ≤ dⱼ*R := Nat.zero_le _
  have hremj : 0 ≤ (a+j)*K%R := Nat.zero_le _
  nlinarith

namespace OddCycle

variable {R : ℕ} [NeZero R]

/-- Lemma `lem:wobble`, the height-one state-size estimate in cleared integer form. -/
theorem height_one_size (C : OddCycle R) (i : ZMod R)
    (hclock : ∀ j < R, C.clock i j*R < j*C.clock i R+2*R) :
    3*(2^(C.clock i R)-3^R)*C.state i < 4*R*2^(C.clock i R) := by
  have hnum := C.numerator_identity i
  have hsum : 3*cycleNumerator (C.clock i) R < R*(4*2^(C.clock i R)) := by
    unfold cycleNumerator
    rw [Finset.mul_sum]
    have hh := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (NeZero.ne R))
      (fun j hj => numerator_term_bound (NeZero.pos R) (Finset.mem_range.mp hj)
        (C.clock_denominator_pos i) (hclock j (Finset.mem_range.mp hj)))
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] using hh
  rw [← hnum] at hsum
  nlinarith

/-- The size bound directly from a floor-normalized profile at any odd origin. -/
theorem floor_profile_size (C : OddCycle R) (i : ZMod R) (a : ℕ) (d : ℕ → ℕ)
    (hd : d 0 ≤ 1)
    (hprofile : ∀ j < R, C.clock i j+d j+a*C.clock i R/R = (a+j)*C.clock i R/R+d 0) :
    3*(2^(C.clock i R)-3^R)*C.state i < 4*R*2^(C.clock i R) := by
  apply C.height_one_size i
  intro j hj
  exact clock_bound_of_height_one (NeZero.pos R) hd (hprofile j hj)

end OddCycle
end Collatz.FlatCycles
