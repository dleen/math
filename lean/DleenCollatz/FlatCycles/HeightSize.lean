import DleenCollatz.FlatCycles.NormalizedProfile

/-! # The arbitrary-height state bound in Lemma `lem:wobble` -/

namespace Collatz.FlatCycles
open scoped BigOperators

theorem numerator_term_bound_height {R K j p h : ℕ} (hR : 0 < R) (hj : j < R)
    (hgap : 3^R < 2^K) (hp : p*R < j*K+(1+h)*R) :
    3*(3^(R-1-j)*2^p) < 2^(1+h)*2^K := by
  have hRj : 0 < R-j := Nat.sub_pos_of_lt hj
  have he : R-j = R-1-j+1 := by omega
  have hpwr : (3*(3^(R-1-j)*2^p))^R = (3^R)^(R-j)*2^(p*R) := by
    rw [show 3*(3^(R-1-j)*2^p) = 3^(R-j)*2^p by rw [he, pow_succ]; ring,
      mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    rw [Nat.mul_comm (R-j) R]
  have hpow := Nat.pow_lt_pow_left hgap hRj.ne'
  have hexp : K*(R-j)+p*R ≤ (K+(1+h))*R := by
    have hsub : R-j+j = R := Nat.sub_add_cancel hj.le
    nlinarith
  have hbound : (3*(3^(R-1-j)*2^p))^R < (2^(K+(1+h)))^R := by
    rw [hpwr]
    calc
      _ < (2^K)^(R-j)*2^(p*R) := Nat.mul_lt_mul_of_pos_right hpow (by positivity)
      _ = 2^(K*(R-j)+p*R) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2^((K+(1+h))*R) := Nat.pow_le_pow_right (by decide) hexp
      _ = _ := pow_mul _ _ _
  have hh := (Nat.pow_lt_pow_iff_left hR.ne').mp hbound
  simpa only [pow_add, mul_comm] using hh

/-- The floor clock estimate with an arbitrary defect at the starting column. -/
theorem clock_bound_of_height {R K a j p d₀ dⱼ : ℕ} (hR : 0 < R)
    (hp : p+dⱼ+a*K/R = (a+j)*K/R+d₀) : p*R < j*K+(1+d₀)*R := by
  have hdiv0 := Nat.div_add_mod (a*K) R
  have hdivj := Nat.div_add_mod ((a+j)*K) R
  have hrem0 := Nat.mod_lt (a*K) hR
  have hmul := congrArg (fun n : ℕ => n*R) hp
  have hdj : 0 ≤ dⱼ*R := Nat.zero_le _
  have hremj : 0 ≤ (a+j)*K%R := Nat.zero_le _
  nlinarith

namespace OddCycle
variable {R : ℕ} [NeZero R]

/-- Lemma `lem:wobble`, arbitrary-height size, in exact cleared integer form. -/
theorem arbitrary_height_size (C : OddCycle R) (i : ZMod R) (h : ℕ)
    (hclock : ∀ j < R, C.clock i j*R < j*C.clock i R+(1+h)*R) :
    3*(2^(C.clock i R)-3^R)*C.state i < 2^(1+h)*R*2^(C.clock i R) := by
  have hnum := C.numerator_identity i
  have hsum : 3*cycleNumerator (C.clock i) R < R*(2^(1+h)*2^(C.clock i R)) := by
    unfold cycleNumerator
    rw [Finset.mul_sum]
    have hh := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (NeZero.ne R))
      (fun j hj => numerator_term_bound_height (NeZero.pos R) (Finset.mem_range.mp hj)
        (C.clock_denominator_pos i) (hclock j (Finset.mem_range.mp hj)))
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] using hh
  rw [← hnum] at hsum
  nlinarith

/-- The size bound at every starting column of an arbitrary-height normalized profile. -/
theorem FloorProfile.arbitrary_height_size {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) (a : ℕ) :
    3*(2^C.period-3^R)*C.state (i+a) < 2^(1+P.defect a)*R*2^C.period := by
  have hh := C.arbitrary_height_size (i+a) (P.defect a) (fun j _ => ?_)
  · simpa only [C.clock_full] using hh
  · rw [C.clock_full]
    apply clock_bound_of_height (a := a) (dⱼ := P.defect (a+j)) (NeZero.pos R)
    have he := P.equation (a+j)
    rw [C.clock_add] at he
    have h0 := P.equation a
    omega

/-- The arbitrary-height formula in the manuscript's quotient notation. -/
theorem FloorProfile.state_size_at_height {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) (a : ℕ) :
    (C.state (i+a) : ℝ) <
      (2 : ℝ)^(1+P.defect a)*R*(2 : ℝ)^C.period/
        (3*((2^C.period-3^R : ℕ) : ℝ)) := by
  have hh := Nat.cast_lt (α := ℝ).mpr (P.arbitrary_height_size a)
  push_cast at hh
  have hgap : (0 : ℝ) < ((2^C.period-3^R : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt C.three_pow_lt_two_pow)
  apply (lt_div_iff₀ (show 0 < 3*((2^C.period-3^R : ℕ) : ℝ) by positivity)).mpr
  nlinarith only [hh]

end OddCycle
end Collatz.FlatCycles
