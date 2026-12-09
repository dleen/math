import DleenCollatz.GaoCountRigidity.Core

open scoped BigOperators

namespace Collatz.GaoCountRigidity

open Collatz.Terras

private def wordConsEquiv (k : ℕ) : Bool × ParityWord k ≃ ParityWord (k + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, fun i => w i.succ)
  left_inv p := by rcases p with ⟨b, w⟩; rfl
  right_inv w := by ext i; exact Fin.cases rfl (fun _ => rfl) i

theorem numOdd_eq_sum {k : ℕ} (w : ParityWord k) :
    numOdd w = ∑ i : Fin k, if w i then 1 else 0 := by
  simp only [numOdd, Finset.card_filter]

theorem numOdd_cons {k : ℕ} (b : Bool) (w : ParityWord k) :
    numOdd (Fin.cons b w) = (if b then 1 else 0) + numOdd w := by
  rw [numOdd_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← numOdd_eq_sum]

/-- The nominal multiplier attached to a formal parity word. -/
noncomputable def wordMultiplier {k : ℕ} (w : ParityWord k) : ℝ :=
  (3 : ℝ) ^ numOdd w / (2 : ℝ) ^ k

theorem wordMultiplier_pos {k : ℕ} (w : ParityWord k) : 0 < wordMultiplier w := by
  unfold wordMultiplier
  positivity

theorem wordMultiplier_cons {k : ℕ} (b : Bool) (w : ParityWord k) :
    wordMultiplier (Fin.cons b w) = (if b then (3 / 2 : ℝ) else 1 / 2) * wordMultiplier w := by
  unfold wordMultiplier
  rw [numOdd_cons, pow_add, pow_succ]
  cases b <;> norm_num <;> ring

/-- Exact counting average over all words of a fixed finite length. -/
noncomputable def wordAverage (k : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ k * ∑ w : ParityWord k, f (t * wordMultiplier w)

theorem wordAverage_zero (f : ℝ → ℝ) (t : ℝ) : wordAverage 0 f t = f t := by
  simp [wordAverage, wordMultiplier, numOdd]

theorem wordAverage_succ (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    wordAverage (k + 1) f t =
      (wordAverage k f (t / 2) + wordAverage k f (3 * t / 2)) / 2 := by
  unfold wordAverage
  rw [← (wordConsEquiv k).sum_comp (fun w => f (t * wordMultiplier w)),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [wordConsEquiv, Equiv.coe_fn_mk, wordMultiplier_cons,
    Bool.false_eq_true, ite_true, ite_false]
  have h₀ : ∀ w : ParityWord k, t * ((1 / 2 : ℝ) * wordMultiplier w) =
      t / 2 * wordMultiplier w := by intro w; ring
  have h₁ : ∀ w : ParityWord k, t * ((3 / 2 : ℝ) * wordMultiplier w) =
      3 * t / 2 * wordMultiplier w := by intro w; ring
  simp only [h₀, h₁, pow_succ]
  ring

theorem binaryOccupation_eq_sum (N : ℕ) (t : ℝ) :
    binaryOccupation N t = ∑ k ∈ Finset.range N,
      wordAverage k (fun x => max (1 - x⁻¹) 0) t := by
  induction N generalizing t with
  | zero => simp [binaryOccupation]
  | succ N ih =>
      rw [binaryOccupation, ih, ih, Finset.sum_range_succ']
      simp_rw [wordAverage_succ]
      rw [wordAverage_zero, ← Finset.sum_div, Finset.sum_add_distrib]
      ring

theorem parityPrefix_succ (k n : ℕ) :
    parityPrefix (k + 1) n = Fin.cons (parityBit n) (parityPrefix k (accelerated n)) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [parityPrefix, Fin.cons_succ, Fin.val_succ, Function.iterate_succ_apply]

theorem numOdd_le_length {k : ℕ} (w : ParityWord k) : numOdd w ≤ k :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k)

theorem wordMultiplier_le_max {k : ℕ} (w : ParityWord k) :
    wordMultiplier w ≤ (3 / 2 : ℝ) ^ numOdd w := by
  unfold wordMultiplier
  rw [div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (numOdd_le_length w))

/-- The positive affine intercept is explicitly paid, rather than discarded. -/
theorem affine_intercept_bound (k n : ℕ) :
    0 ≤ (accelerated^[k] n : ℝ) - wordMultiplier (parityPrefix k n) * n ∧
    (accelerated^[k] n : ℝ) - wordMultiplier (parityPrefix k n) * n ≤
      (3 / 2 : ℝ) ^ numOdd (parityPrefix k n) - 1 := by
  induction k generalizing n with
  | zero => simp [wordMultiplier, numOdd]
  | succ k ih =>
      have ht := ih (accelerated n)
      have hm := wordMultiplier_le_max (parityPrefix k (accelerated n))
      have hp := (wordMultiplier_pos (parityPrefix k (accelerated n))).le
      rw [Function.iterate_succ_apply, parityPrefix_succ, wordMultiplier_cons, numOdd_cons]
      by_cases he : Even n
      · have hy : (2 : ℝ) * (accelerated n : ℝ) = n := by
          exact_mod_cast two_mul_accelerated_eq_of_even he
        have heq := congrArg (fun t : ℝ => wordMultiplier (parityPrefix k (accelerated n)) * t) hy
        simp only [parityBit, he, not_true_eq_false, decide_false, Bool.false_eq_true,
          ite_false, zero_add]
        constructor <;> nlinarith only [ht.1, ht.2, heq]
      · have hy : (2 : ℝ) * (accelerated n : ℝ) = 3 * n + 1 := by
          exact_mod_cast two_mul_accelerated_eq_of_not_even he
        have heq := congrArg (fun t : ℝ => wordMultiplier (parityPrefix k (accelerated n)) * t) hy
        simp only [parityBit, he, not_false_eq_true, decide_true, ite_true, add_comm 1,
          pow_succ]
        constructor <;> nlinarith only [ht.1, ht.2, hm, hp, heq]

theorem sum_odd_power (k : ℕ) (z : ℝ) :
    (∑ w : ParityWord k, z ^ numOdd w) = (1 + z) ^ k := by
  induction k with
  | zero => simp [numOdd]
  | succ k ih =>
      rw [← (wordConsEquiv k).sum_comp (fun w => z ^ numOdd w),
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [wordConsEquiv, Equiv.coe_fn_mk, numOdd_cons, Bool.false_eq_true,
        ite_true, ite_false, zero_add, pow_add, pow_one]
      rw [← Finset.mul_sum, ih]
      ring

/-- Finite sum of the affine-intercept taxes for all odd-starting words. -/
noncomputable def wordTax (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) *
    ∑ w : ParityWord j,
      ((1 / 2 : ℝ) ^ (numOdd w + 1) - (1 / 3 : ℝ) ^ (numOdd w + 1))

theorem wordTax_term (j : ℕ) :
    (1 / 2 : ℝ) ^ (j + 1) * (∑ w : ParityWord j,
      ((1 / 2 : ℝ) ^ (numOdd w + 1) - (1 / 3 : ℝ) ^ (numOdd w + 1))) =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j - (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ j := by
  simp only [pow_succ, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_odd_power]
  norm_num
  have h₀ : (1 / 2 : ℝ) ^ j * (3 / 2 : ℝ) ^ j = (3 / 4 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have h₁ : (1 / 2 : ℝ) ^ j * (4 / 3 : ℝ) ^ j = (2 / 3 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  nlinarith only [h₀, h₁]

theorem wordTax_exact (N : ℕ) :
    wordTax N = (1 / 2 : ℝ) - (3 / 4 : ℝ) ^ N + (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ N := by
  induction N with
  | zero => norm_num [wordTax]
  | succ N ih =>
      simp only [wordTax, Finset.sum_range_succ, wordTax_term] at ih ⊢
      rw [ih]
      simp only [pow_succ]
      ring

theorem wordTax_le_half (N : ℕ) : wordTax N ≤ (1 / 2 : ℝ) := by
  rw [wordTax_exact]
  have hp : (2 / 3 : ℝ) ^ N ≤ (3 / 4 : ℝ) ^ N :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) N
  have hn : 0 ≤ (3 / 4 : ℝ) ^ N := by positivity
  linarith

/-- Complete finite formal residual allowance, before applying it to a path. -/
noncomputable def wordResidualBudget (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((19 / 90 : ℝ) * binaryOccupation N 6 +
    (7 / 48 : ℝ) * binaryOccupation N (48 / 13) +
    (28 / 195 : ℝ) * binaryOccupation N 2) +
    wordTax N * (∑ q ∈ Finset.Ico (9 : ℕ) 18, (1 : ℝ) / (q : ℝ) ^ 2)

theorem wordResidualBudget_lt (N : ℕ) : wordResidualBudget N < (20 / 7 : ℝ) := by
  have hd := occupationDrift_bounds.2.1
  have h₀ := binaryOccupation_bound N (by norm_num : (0 : ℝ) < 6)
  have h₁ := binaryOccupation_bound N (by norm_num : (0 : ℝ) < 48 / 13)
  have h₂ := binaryOccupation_bound N (by norm_num : (0 : ℝ) < 2)
  have hm : (1 / 2 : ℝ) * ((19 / 90 : ℝ) * binaryOccupation N 6 +
      (7 / 48 : ℝ) * binaryOccupation N (48 / 13) +
      (28 / 195 : ℝ) * binaryOccupation N 2) ≤
      ((19 / 90 : ℝ) * residualPotential 6 +
      (7 / 48 : ℝ) * residualPotential (48 / 13) +
      (28 / 195 : ℝ) * residualPotential 2) / (2 * occupationDrift) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [h₀, h₁, h₂]
  have ht := mul_le_mul_of_nonneg_right (wordTax_le_half N)
    (show 0 ≤ ∑ q ∈ Finset.Ico (9 : ℕ) 18, (1 : ℝ) / (q : ℝ) ^ 2 by positivity)
  unfold wordResidualBudget
  linarith only [hm, ht, affine_tax_scalar, weighted_residual_bound]

end Collatz.GaoCountRigidity
