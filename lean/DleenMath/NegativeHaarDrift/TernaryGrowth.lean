import DleenMath.NegativeHaarDrift.Ternary

/-! # Recurrent climbs and the ternary divergence criterion -/
namespace DleenMath.NegativeHaarDrift
open Polynomial Filter
open scoped Classical

/-- The exceptional linear digit in Theorem `twin`. -/
def HitsTwo (a : (ZMod 3)[X]) : Prop := ∃ j, linearDigit 1 (twinCoordinate a) j = 2

/-- A climb cannot land in the digit-avoiding set. The hypothesis that the
input lies in `(1+X)k[X]` is supplied by `twinCoordinate`. -/
theorem twin_climb_hitsTwo (a : (ZMod 3)[X]) (hc : (twinCoordinate a).coeff 0 = 2) :
    ∃ j, linearDigit 1 (twinStep (twinCoordinate a)) j = 2 := by
  let e := twinCoordinate a
  let u := divX e - 1
  change e.coeff 0 = 2 at hc
  have he : eval (-1) e = 0 := by simp [e, twinCoordinate, multiplier]
  have hu : eval (-1) u = 1 := by
    have hx := congrArg (eval (-1 : ZMod 3)) (X_mul_divX_add e)
    simp only [eval_add, eval_mul, eval_X, eval_C, he, hc] at hx
    dsimp [u]
    simp only [eval_sub, eval_one]
    linear_combination -hx
  let J := (multiplier (1 : ZMod 3) * u).natDegree + 1
  have hN : 2 ≤ 3 ^ J := by
    have hh : 1 < 3 ^ J := Nat.one_lt_pow (by dsimp [J]; omega) (by decide)
    omega
  have hdeg : (multiplier (1 : ZMod 3) * u).natDegree < 3 ^ J := by
    have hh : J < 3 ^ J := Nat.lt_pow_self (by decide)
    dsimp [J] at hh ⊢
    omega
  have hp := penultimate_digit 3 (μ := (1 : ZMod 3)) (by decide) u J hN hdeg
  have hsign : (-1 : ZMod 3) ^ (3 ^ J - 2) = 2 := by
    have hh := neg_one_pow_char_pow (ZMod 3) 3 J
    rw [show 3 ^ J = (3 ^ J - 2) + 2 by omega, pow_add] at hh
    norm_num at hh ⊢
    exact hh
  refine ⟨3 ^ J - 2, ?_⟩
  rw [twinStep, ite_eq_left hc]
  change linearDigit 1 (multiplier 1 ^ 2 * u) _ = _
  simpa [hu, hsign] using hp

theorem twinStep_iterate_eq_K_of_no_two (a : (ZMod 3)[X]) (n : ℕ)
    (h : ∀ i < n, linearDigit 1 (twinCoordinate a) i ≠ 2) :
    twinStep^[n] (twinCoordinate a) = (K 1)^[n] (twinCoordinate a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (fun i hi => h i (by omega))]
    exact ite_eq_right (h n (by omega))

/-- The digit criterion is preserved at each induced step. -/
theorem hitsTwo_R {a : (ZMod 3)[X]} (h : HitsTwo a) : HitsTwo (Collatz.F3Twin.R a) := by
  rw [HitsTwo, ← twinStep_coordinate]
  by_cases hc : (twinCoordinate a).coeff 0 = 2
  · exact twin_climb_hitsTwo a hc
  · obtain ⟨j, hj⟩ := h
    cases j with
    | zero => exact (hc hj).elim
    | succ j =>
      refine ⟨j, ?_⟩
      rw [twinStep, ite_eq_right hc]
      exact hj

/-- Exact induced degree increment: one at a climb, zero otherwise. -/
theorem R_natDegree (a : (ZMod 3)[X]) :
    (Collatz.F3Twin.R a).natDegree = a.natDegree + if a.coeff 0 = 1 then 1 else 0 := by
  have hm : (1 + X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
  have hmn : (1 + X : (ZMod 3)[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
    simp at this
  have hv := X_mul_divX_add a
  by_cases ha : a = 0
  · subst a
    simp [Collatz.F3Twin.R]
  · obtain hc | hc | hc := Collatz.F3Twin.zmod3_cases (a.coeff 0)
    · have hx := Collatz.F3Twin.X_mul_R_of_coeff_zero_eq_zero hc
      have hr : Collatz.F3Twin.R a ≠ 0 := by
        intro h
        rw [h, mul_zero] at hx
        exact (mul_ne_zero hmn ha) hx.symm
      have hh := congrArg natDegree hx
      rw [natDegree_mul (X_ne_zero) hr, natDegree_X, natDegree_mul hmn ha, hm] at hh
      simp only [hc, show (0 : ZMod 3) ≠ 1 by decide, ite_false, add_zero]
      omega
    · have hx := Collatz.F3Twin.X_mul_R_of_coeff_zero_eq_one hc
      have hd : ((1 + X) ^ 2 * a : (ZMod 3)[X]).natDegree = 2 + a.natDegree := by
        rw [natDegree_mul (pow_ne_zero _ hmn) ha, natDegree_pow, hm]
      have hlow : (2 + X : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
      have hsum : ((1 + X) ^ 2 * a + 2 + X).natDegree = 2 + a.natDegree := by
        rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (by rw [hlow, hd]; omega), hd]
      have hr : Collatz.F3Twin.R a ≠ 0 := by
        intro h
        have hh := congrArg natDegree hx
        rw [h, mul_zero, natDegree_zero, hsum] at hh
        omega
      have hh := congrArg natDegree hx
      rw [natDegree_mul X_ne_zero hr, natDegree_X, hsum] at hh
      simp only [hc, ite_true]
      omega
    · have hx := Collatz.F3Twin.X_mul_R_of_coeff_zero_eq_two hc
      have hd : ((1 + X) * a : (ZMod 3)[X]).natDegree = 1 + a.natDegree := by
        rw [natDegree_mul hmn ha, hm]
      have hsum : ((1 + X) * a + 1).natDegree = 1 + a.natDegree := by
        rw [natDegree_add_eq_left_of_natDegree_lt (by simp [hd]), hd]
      have hr : Collatz.F3Twin.R a ≠ 0 := by
        intro h
        have hh := congrArg natDegree hx
        rw [h, mul_zero, natDegree_zero, hsum] at hh
        omega
      have hh := congrArg natDegree hx
      rw [natDegree_mul X_ne_zero hr, natDegree_X, hsum] at hh
      simp only [hc, show (2 : ZMod 3) ≠ 1 by decide, ite_false, add_zero]
      omega


theorem R_degree_monotone (a : (ZMod 3)[X]) :
    Monotone (fun n => (Collatz.F3Twin.R^[n] a).natDegree) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply', R_natDegree]
  omega

theorem hitsTwo_R_iterate {a : (ZMod 3)[X]} (h : HitsTwo a) (n : ℕ) :
    HitsTwo (Collatz.F3Twin.R^[n] a) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact hitsTwo_R ih

theorem hitsTwo_future_gain {a : (ZMod 3)[X]} (h : HitsTwo a) :
    ∃ n, a.natDegree < (Collatz.F3Twin.R^[n] a).natDegree := by
  let n := Nat.find h
  have hz : linearDigit 1 (twinCoordinate a) n = 2 := Nat.find_spec h
  have he := twinStep_iterate_eq_K_of_no_two a n (fun i hi => Nat.find_min h hi)
  have hc : (twinCoordinate (Collatz.F3Twin.R^[n] a)).coeff 0 = 2 := by
    rw [← twinStep_iterate_coordinate, he]
    exact hz
  have ha : (Collatz.F3Twin.R^[n] a).coeff 0 = 1 := by
    simp only [twinCoordinate, mul_coeff_zero, multiplier_coeff_zero, one_mul,
      coeff_add, coeff_one, ite_true] at hc
    linear_combination hc
  refine ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply', R_natDegree, ha, ite_eq_left rfl]
  exact Nat.lt_succ_of_le (R_degree_monotone a (Nat.zero_le n))

/-- Divergence at the induced times, with exactly the manuscript's digit hypothesis. -/
theorem R_degree_tendsto_of_hitsTwo {a : (ZMod 3)[X]} (h : HitsTwo a) :
    Tendsto (fun n => (Collatz.F3Twin.R^[n] a).natDegree) atTop atTop := by
  apply (R_degree_monotone a).tendsto_atTop_atTop
  intro B
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨j, hj⟩ := hitsTwo_future_gain (hitsTwo_R_iterate h n)
    refine ⟨j + n, ?_⟩
    rw [Function.iterate_add_apply]
    omega

/-- A robust intermediate-time estimate for the original map. -/
theorem S_degree_lower (f : (ZMod 3)[X]) :
    f.natDegree ≤ (Collatz.F3Twin.S f).natDegree + 1 := by
  by_cases hf : f = 0
  · subst f; simp
  · unfold Collatz.F3Twin.S
    split_ifs
    · have hd : (X * f).natDegree = f.natDegree + 1 := by
        rw [natDegree_mul X_ne_zero hf, natDegree_X]
        omega
      rw [natDegree_add_eq_right_of_natDegree_lt (by
        have h := natDegree_divX_le (p := f)
        omega), hd]
      omega
    · rw [add_zero, natDegree_divX_eq_natDegree_tsub_one]
      omega

theorem S_iterate_degree_lower (f : (ZMod 3)[X]) (n : ℕ) :
    f.natDegree ≤ (Collatz.F3Twin.S^[n] f).natDegree + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := S_degree_lower (Collatz.F3Twin.S^[n] f)
    rw [Function.iterate_succ_apply']
    omega

theorem iota_natDegree {a : (ZMod 3)[X]} (ha : a ≠ 0) :
    (Collatz.F3Twin.iota a).natDegree = 6 * a.natDegree + 6 := by
  have hD : Collatz.F3Twin.D.natDegree = 6 := by
    unfold Collatz.F3Twin.D
    compute_degree!
  have hDn : Collatz.F3Twin.D ≠ 0 := by intro h; simp [h] at hD
  have he : expand (ZMod 3) 6 a ≠ 0 := (expand_injective (R := ZMod 3) (by decide : 0 < 6)).ne ha
  have hp : (expand (ZMod 3) 6 a * Collatz.F3Twin.D).natDegree = 6 * a.natDegree + 6 := by
    rw [natDegree_mul he hDn, natDegree_expand, hD]
    omega
  rw [Collatz.F3Twin.iota, natDegree_add_eq_right_of_natDegree_lt (by simp [hp]), hp]

/-- The divergent half of Theorem `twin`, at every time of the actual `S` orbit. -/
theorem S_degree_tendsto_of_hitsTwo {a : (ZMod 3)[X]} (h : HitsTwo a) :
    Tendsto (fun n => (Collatz.F3Twin.S^[n] (Collatz.F3Twin.iota a)).natDegree)
      atTop atTop := by
  have ht := R_degree_tendsto_of_hitsTwo h
  rw [tendsto_atTop_atTop] at ht ⊢
  intro B
  obtain ⟨N, hN⟩ := ht (B + 1)
  refine ⟨6 * N, fun n hn => ?_⟩
  have hB := hN (n / 6) (by omega)
  have ha : Collatz.F3Twin.R^[n / 6] a ≠ 0 := by
    intro hz
    simp [hz] at hB
  have hd := iota_natDegree ha
  have hs := S_iterate_degree_lower (Collatz.F3Twin.iota (Collatz.F3Twin.R^[n / 6] a)) (n % 6)
  have he : Collatz.F3Twin.S^[n] (Collatz.F3Twin.iota a) =
      Collatz.F3Twin.S^[n % 6] (Collatz.F3Twin.iota (Collatz.F3Twin.R^[n / 6] a)) := by
    conv_lhs => rw [← Nat.mod_add_div n 6]
    rw [Function.iterate_add_apply, Collatz.F3Twin.S_iterate_six_mul_iota]
  rw [he]
  have hm := Nat.mod_lt n (by decide : 0 < 6)
  omega

/-- Theorem `twin`: the complete divergence / pure-periodicity dichotomy.
The separate quantitative square-root estimate is not part of this statement. -/
theorem ternary_dichotomy (a : (ZMod 3)[X]) :
    (HitsTwo a ∧ Tendsto (fun n => (Collatz.F3Twin.S^[n] (Collatz.F3Twin.iota a)).natDegree)
      atTop atTop) ∨
    (¬ HitsTwo a ∧ ∃ N : ℕ, 0 < N ∧
      Collatz.F3Twin.S^[N] (Collatz.F3Twin.iota a) = Collatz.F3Twin.iota a) := by
  by_cases h : HitsTwo a
  · exact Or.inl ⟨h, S_degree_tendsto_of_hitsTwo h⟩
  · exact Or.inr ⟨h, S_purely_periodic_of_avoid a (by simpa [HitsTwo] using h)⟩

/-- The manuscript's explicit ternary seed diverges. -/
theorem ternary_seed_divergence :
    Tendsto (fun n => (Collatz.F3Twin.S^[n]
      (1 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6)).natDegree) atTop atTop := by
  rw [← Collatz.F3Twin.iota_one]
  apply S_degree_tendsto_of_hitsTwo
  refine ⟨0, ?_⟩
  norm_num [linearDigit, twinCoordinate, mul_coeff_zero]

end DleenMath.NegativeHaarDrift
