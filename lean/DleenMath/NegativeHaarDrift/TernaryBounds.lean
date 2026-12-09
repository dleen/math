import DleenMath.NegativeHaarDrift.TernaryGrowth

/-! # Quantitative climb times for the ternary seed -/
namespace DleenMath.NegativeHaarDrift
open Polynomial
open scoped Classical

/-- A state immediately after a climb, including the evaluation datum that
forces the next penultimate digit to be two. -/
def TwinClimbOutput (a : (ZMod 3)[X]) : Prop :=
  ∃ u : (ZMod 3)[X], twinCoordinate a = multiplier 1 ^ 2 * u ∧ eval (-1) u = 1

theorem twinCoordinate_coeff (a : (ZMod 3)[X]) :
    (twinCoordinate a).coeff 0 = a.coeff 0 + 1 := by
  simp [twinCoordinate, mul_coeff_zero]

theorem twin_climb_output {a : (ZMod 3)[X]} (ha : a.coeff 0 = 1) :
    TwinClimbOutput (Collatz.F3Twin.R a) := by
  let e := twinCoordinate a
  have hc : e.coeff 0 = 2 := by norm_num [e, twinCoordinate_coeff, ha]
  refine ⟨divX e - 1, ?_, ?_⟩
  · rw [← twinStep_coordinate, twinStep, ite_eq_left hc]
  · have he : eval (-1) e = 0 := by simp [e, twinCoordinate, multiplier]
    have hx := congrArg (eval (-1 : ZMod 3)) (X_mul_divX_add e)
    simp only [eval_add, eval_mul, eval_X, eval_C, he, hc] at hx
    simp only [eval_sub, eval_one]
    linear_combination -hx

theorem R_coeff_eq_one_of_linearDigit_eq_two (a : (ZMod 3)[X]) (n : ℕ)
    (hp : ∀ i < n, linearDigit 1 (twinCoordinate a) i ≠ 2)
    (hz : linearDigit 1 (twinCoordinate a) n = 2) :
    (Collatz.F3Twin.R^[n] a).coeff 0 = 1 := by
  have he := twinStep_iterate_eq_K_of_no_two a n hp
  have hc : (twinCoordinate (Collatz.F3Twin.R^[n] a)).coeff 0 = 2 := by
    rw [← twinStep_iterate_coordinate, he]
    exact hz
  rw [twinCoordinate_coeff] at hc
  linear_combination hc

theorem R_degree_of_no_two (a : (ZMod 3)[X]) (n : ℕ)
    (h : ∀ i < n, linearDigit 1 (twinCoordinate a) i ≠ 2) :
    (Collatz.F3Twin.R^[n] a).natDegree = a.natDegree := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := fun i (hi : i < n) => h i (by omega)
    have he := twinStep_iterate_eq_K_of_no_two a n hp
    have hc : (Collatz.F3Twin.R^[n] a).coeff 0 ≠ 1 := by
      intro hc
      apply h n (by omega)
      change (((K 1)^[n] (twinCoordinate a)).coeff 0) = 2
      rw [← he, twinStep_iterate_coordinate, twinCoordinate_coeff, hc]
      decide
    rw [Function.iterate_succ_apply', R_natDegree, ite_eq_right hc, add_zero, ih hp]

theorem neg_one_pow_ternary_block (J : ℕ) (hN : 2 ≤ 3 ^ J) :
    (-1 : ZMod 3) ^ (3 ^ J - 2) = 2 := by
  have hh := neg_one_pow_char_pow (ZMod 3) 3 J
  rw [show 3 ^ J = (3 ^ J - 2) + 2 by omega, pow_add] at hh
  norm_num at hh ⊢
  exact hh

/-- From degree `d ≥ 1` immediately after a climb, the next climb takes
at most `3d` induced steps. -/
theorem twin_next_climb_bounded {a : (ZMod 3)[X]} (ha : TwinClimbOutput a)
    (hd : 0 < a.natDegree) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 3 * a.natDegree ∧
      (Collatz.F3Twin.R^[n] a).natDegree = a.natDegree + 1 ∧
      TwinClimbOutput (Collatz.F3Twin.R^[n] a) := by
  obtain ⟨u, hu, heval⟩ := ha
  let J := Nat.clog 3 (a.natDegree + 1)
  have hJ : 0 < J := Nat.clog_pos (by decide) (by omega)
  have hN : a.natDegree + 1 ≤ 3 ^ J := Nat.le_pow_clog (by decide) _
  have hN2 : 2 ≤ 3 ^ J := by omega
  have hupper : 3 ^ J ≤ 3 * a.natDegree := by
    have hp : 3 ^ (J - 1) < a.natDegree + 1 := Nat.pow_pred_clog_lt_self 3 (by omega)
    have he : 3 ^ J = 3 * 3 ^ (J - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hJ]
    rw [he]
    omega
  have hstate : multiplier 1 * u = a + 1 := by
    apply mul_left_cancel₀ (multiplier_ne_zero (1 : ZMod 3))
    rw [← mul_assoc, ← pow_two, ← hu]
    rfl
  have hdeg : (multiplier (1 : ZMod 3) * u).natDegree < 3 ^ J := by
    rw [hstate, natDegree_add_eq_left_of_natDegree_lt (by simpa using hd)]
    omega
  have hzero : linearDigit 1 (twinCoordinate a) (3 ^ J - 2) = 2 := by
    rw [hu]
    have hh := penultimate_digit 3 (μ := (1 : ZMod 3)) (by decide) u J hN2 hdeg
    simpa [heval, neg_one_pow_ternary_block J hN2] using hh
  have hex : HitsTwo a := ⟨3 ^ J - 2, hzero⟩
  let n := Nat.find hex
  have hz : linearDigit 1 (twinCoordinate a) n = 2 := Nat.find_spec hex
  have hp : ∀ i < n, linearDigit 1 (twinCoordinate a) i ≠ 2 :=
    fun i hi => Nat.find_min hex hi
  have hnb : n ≤ 3 ^ J - 2 := Nat.find_min' hex hzero
  have hc := R_coeff_eq_one_of_linearDigit_eq_two a n hp hz
  refine ⟨n + 1, by omega, by omega, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', R_natDegree, hc, ite_eq_left rfl,
      R_degree_of_no_two a n hp]
  · rw [Function.iterate_succ_apply']
    exact twin_climb_output hc

/-- The seed reaches induced degree `B` within `1 + 3B(B-1)/2` steps,
expressed without division as `2t ≤ 2 + 3B(B-1)`. -/
theorem twin_seed_reaches_degree (B : ℕ) (hB : 1 ≤ B) :
    ∃ t : ℕ, 2 * t ≤ 2 + 3 * B * (B - 1) ∧
      (Collatz.F3Twin.R^[t] 1).natDegree = B ∧
      TwinClimbOutput (Collatz.F3Twin.R^[t] 1) := by
  induction B, hB using Nat.le_induction with
  | base =>
    refine ⟨1, by norm_num, ?_, ?_⟩
    · have hr := Collatz.F3Twin.R_X_mul_add_C_one (0 : (ZMod 3)[X])
      simpa using congrArg natDegree hr
    · exact twin_climb_output (by simp)
  | succ B hB ih =>
    obtain ⟨t, ht, hd, hc⟩ := ih
    obtain ⟨n, _, hn, hnd, hnc⟩ := twin_next_climb_bounded hc (by omega)
    refine ⟨n + t, ?_, ?_, ?_⟩
    · rw [hd] at hn
      have hpred : B - 1 + 1 = B := by omega
      have hmul := congrArg (fun x : ℕ => 3 * B * x) hpred
      simp only [Nat.mul_add, Nat.mul_one] at hmul
      simp only [Nat.add_sub_cancel]
      nlinarith
    · rw [Function.iterate_add_apply, hnd, hd]
    · rwa [Function.iterate_add_apply]

/-- The quadratic hitting-time estimate quoted in the proof of Theorem `twin`. -/
theorem twin_seed_degree_after_square (B n : ℕ) (hn : 3 * B ^ 2 ≤ n) :
    B ≤ (Collatz.F3Twin.R^[n] 1).natDegree := by
  by_cases hB : B = 0
  · subst B; omega
  · obtain ⟨t, ht, hd, _⟩ := twin_seed_reaches_degree B (by omega)
    have htn : t ≤ n := by
      have hp : B * (B - 1) ≤ B ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul_left B (Nat.sub_le B 1)
      have hpos : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hm := R_degree_monotone 1 htn
    simpa [hd] using hm

end DleenMath.NegativeHaarDrift
