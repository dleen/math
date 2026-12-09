import DleenMath.NegativeHaarDrift.TernaryGrowth

/-! # The degree floor inside each six-step return -/
namespace DleenMath.NegativeHaarDrift
open Polynomial
open Collatz.F3Twin (ofList stepL onesL S)

theorem S_degree_step {f : (ZMod 3)[X]} (hf : 0 < f.natDegree) :
    (S f).natDegree + 1 = f.natDegree + if f.coeff 0 = 1 then 2 else 0 := by
  have hne : f ≠ 0 := by intro h; simp [h] at hf
  unfold S
  split_ifs
  · have hx : (X * f).natDegree = f.natDegree + 1 := by
      rw [natDegree_mul X_ne_zero hne, natDegree_X]
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by
      have h := natDegree_divX_le (p := f)
      omega), hx]
  · rw [add_zero, natDegree_divX_eq_natDegree_tsub_one]
    omega

theorem onesL_succ_last (n : ℕ) (l : List (ZMod 3)) :
    onesL (n + 1) l = onesL n l + if (stepL^[n] l).headD 0 = 1 then 1 else 0 := by
  induction n generalizing l with
  | zero => simp [onesL]
  | succ n ih =>
    change (if l.headD 0 = 1 then 1 else 0) + onesL (n + 1) (stepL l) =
      ((if l.headD 0 = 1 then 1 else 0) + onesL n (stepL l)) +
      if (stepL^[n + 1] l).headD 0 = 1 then 1 else 0
    rw [ih, Function.iterate_succ_apply]
    omega

theorem S_prefix_coeff (l : List (ZMod 3)) (Q : (ZMod 3)[X]) (j : ℕ) (hj : j < 6) :
    (S^[j] (ofList l + X ^ 6 * Q)).coeff 0 = (stepL^[j] l).headD 0 := by
  have hx : X ^ 6 * Q = X ^ j * (X ^ (6 - j) * Q) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : j ≤ 6)]
  rw [hx, Collatz.F3Twin.S_iterate_ofList_add, coeff_add, mul_coeff_zero,
    mul_coeff_zero]
  have hp : (X ^ (6 - j) : (ZMod 3)[X]).coeff 0 = 0 := by
    rw [coeff_X_pow, ite_eq_right (by omega : ¬ 0 = 6 - j)]
  rw [hp, zero_mul, mul_zero, add_zero, Collatz.F3Twin.coeff_zero_ofList]

theorem S_prefix_degree (l : List (ZMod 3)) (Q : (ZMod 3)[X])
    (hf : 6 ≤ (ofList l + X ^ 6 * Q).natDegree) (j : ℕ) (hj : j ≤ 6) :
    (S^[j] (ofList l + X ^ 6 * Q)).natDegree + j =
      (ofList l + X ^ 6 * Q).natDegree + 2 * onesL j l := by
  induction j with
  | zero => simp [onesL]
  | succ j ih =>
    have hj6 : j < 6 := by omega
    have hd := S_iterate_degree_lower (ofList l + X ^ 6 * Q) j
    have hp : 0 < (S^[j] (ofList l + X ^ 6 * Q)).natDegree := by omega
    have hs := S_degree_step hp
    rw [S_prefix_coeff l Q j hj6] at hs
    rw [Function.iterate_succ_apply', onesL_succ_last]
    have hi := ih (by omega)
    split_ifs at hs ⊢ <;> omega

theorem three_words_floor (l : List (ZMod 3))
    (hl : l = [1] ∨ l = [1, 1, 0, 2, 2, 0, 1] ∨ l = [1, 2, 0, 1, 1, 0, 2])
    (j : ℕ) (hj : j < 6) : j ≤ 2 * onesL j l + 1 := by
  rcases hl with rfl | rfl | rfl <;> interval_cases j <;> decide

theorem S_prefix_degree_lower (l : List (ZMod 3))
    (hl : l = [1] ∨ l = [1, 1, 0, 2, 2, 0, 1] ∨ l = [1, 2, 0, 1, 1, 0, 2])
    (Q : (ZMod 3)[X]) (hf : 6 ≤ (ofList l + X ^ 6 * Q).natDegree)
    (j : ℕ) (hj : j < 6) :
    (ofList l + X ^ 6 * Q).natDegree ≤ (S^[j] (ofList l + X ^ 6 * Q)).natDegree + 1 := by
  have hd := S_prefix_degree l Q hf j (by omega)
  have hw := three_words_floor l hl j hj
  omega

/-- The three branch words used in Theorem `twin` lose at most one degree
inside a six-step block. -/
theorem S_iota_intermediate_degree {a : (ZMod 3)[X]} (ha : a ≠ 0)
    (j : ℕ) (hj : j < 6) :
    6 * a.natDegree + 5 ≤ (S^[j] (Collatz.F3Twin.iota a)).natDegree := by
  have hdeg := iota_natDegree ha
  have hf : 6 ≤ (Collatz.F3Twin.iota a).natDegree := by omega
  have hbase := Collatz.F3Twin.iota_X_mul_add_C (divX a) (a.coeff 0)
  rw [X_mul_divX_add] at hbase
  obtain hc | hc | hc := Collatz.F3Twin.zmod3_cases (a.coeff 0)
  · have hl : (1 + C (a.coeff 0) * Collatz.F3Twin.D) = ofList [1] := by
      simp [hc, ofList]
    rw [hl] at hbase
    rw [hbase] at hf
    have hh := S_prefix_degree_lower [1] (Or.inl rfl) _ hf j hj
    rw [← hbase, hdeg] at hh
    omega
  · have hl : (1 + C (a.coeff 0) * Collatz.F3Twin.D) = ofList [1, 1, 0, 2, 2, 0, 1] := by
      simp only [hc, C_1, one_mul, ofList, C_0, C_ofNat, Collatz.F3Twin.D]
      ring
    rw [hl] at hbase
    rw [hbase] at hf
    have hh := S_prefix_degree_lower [1, 1, 0, 2, 2, 0, 1] (Or.inr (Or.inl rfl)) _ hf j hj
    rw [← hbase, hdeg] at hh
    omega
  · have hl : (1 + C (a.coeff 0) * Collatz.F3Twin.D) = ofList [1, 2, 0, 1, 1, 0, 2] := by
      simp only [hc, ofList, C_0, C_1, C_ofNat, Collatz.F3Twin.D]
      linear_combination (X ^ 3 + X ^ 4) * Collatz.F3Twin.three_eq_zero
    rw [hl] at hbase
    rw [hbase] at hf
    have hh := S_prefix_degree_lower [1, 2, 0, 1, 1, 0, 2] (Or.inr (Or.inr rfl)) _ hf j hj
    rw [← hbase, hdeg] at hh
    omega

end DleenMath.NegativeHaarDrift
