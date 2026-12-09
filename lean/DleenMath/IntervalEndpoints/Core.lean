import Mathlib

/-!
# Integer lifts for Paper 18

The finite identities in `eq:finite`, the geometric shadow in `eq:growth`, and
clean-factor divisibility. No infinite Diophantine approximation input is used.
The numerator is signed, so the identities cover both signs of the base.
-/
namespace DleenMath.IntervalEndpoints

open Filter
open scoped BigOperators Topology

/-- The integer numerator of the affine map associated with a finite carry word. -/
def wordCode (P q : ℤ) (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => P * wordCode P q c m + q ^ m * c m

@[simp] theorem wordCode_zero (P q : ℤ) (c : ℕ → ℤ) : wordCode P q c 0 = 0 := rfl

@[simp] theorem wordCode_succ (P q : ℤ) (c : ℕ → ℤ) (m : ℕ) :
    wordCode P q c (m + 1) = P * wordCode P q c m + q ^ m * c m := rfl

/-- The carry of an integer lift. -/
def carry (P q : ℤ) (x : ℕ → ℤ) (n : ℕ) : ℤ := q * x (n + 1) - P * x n

/-- `eq:finite`, with denominators cleared, valid for a finite history. -/
theorem finite_iteration (P q : ℤ) (x c : ℕ → ℤ) (a m : ℕ)
    (h : ∀ j < m, q * x (a + j + 1) = P * x (a + j) + c j) :
    q ^ m * x (a + m) = P ^ m * x a + wordCode P q c m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi := ih (fun j hj => h j (by omega))
    have hs := h m (by omega)
    rw [wordCode_succ, pow_succ, pow_succ]
    calc
      q ^ m * q * x (a + (m + 1)) = q ^ m * (q * x (a + m + 1)) := by
        rw [Nat.add_assoc]
        ring
      _ = q ^ m * (P * x (a + m) + c m) := by rw [hs]
      _ = P * (q ^ m * x (a + m)) + q ^ m * c m := by ring
      _ = _ := by rw [hi]; ring

/-- The weighted digit formula used for starting residues in `thm:sft-horizon`. -/
theorem wordCode_eq_sum (P q : ℤ) (c : ℕ → ℤ) (m : ℕ) :
    wordCode P q c m = ∑ j ∈ Finset.range m, P ^ (m - 1 - j) * q ^ j * c j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordCode_succ, ih, Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, pow_succ]
      ring
    · simp

/-- Subtracting finite histories produces the sparse congruence in `thm:moving`. -/
theorem difference_congruence (P q : ℤ) (x : ℕ → ℤ) (a t m : ℕ) :
    q ^ m ∣ P ^ m * (x t - x a) +
      wordCode P q (fun j => carry P q x (t + j) - carry P q x (a + j)) m := by
  let u j := x (t + j) - x (a + j)
  have h := finite_iteration P q u
    (fun j => carry P q x (t + j) - carry P q x (a + j)) 0 m
    (fun j _ => by simp only [u, carry, zero_add, Nat.add_assoc]; ring)
  refine ⟨u m, ?_⟩
  simpa only [u, zero_add, Nat.add_zero] using h.symm

/-- Matching factors force divisibility of the state difference by `q^m`.
This is the integer divisibility step in `prop:four-thirds-balanced` and
`thm:gaps-sturmian`. -/
theorem equal_factor_dvd (P q : ℤ) (hc : IsCoprime P q) (x : ℕ → ℤ)
    (a t m : ℕ) (h : ∀ j < m, carry P q x (t + j) = carry P q x (a + j)) :
    q ^ m ∣ x t - x a := by
  have hz : wordCode P q (fun j => carry P q x (t + j) - carry P q x (a + j)) m = 0 := by
    rw [wordCode_eq_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [h j (Finset.mem_range.mp hj), sub_self, mul_zero]
  have hd := difference_congruence P q x a t m
  rw [hz, add_zero] at hd
  exact (hc.pow (m := m) (n := m)).symm.dvd_of_dvd_mul_left hd

/-- Real shadow of a bounded-carry integer lift, `eq:growth`.
The error constant is the exact geometric bound `A / (|P| - q)`. -/
theorem exists_shadow (P q : ℤ) (x : ℕ → ℤ) (A : ℝ)
    (hq : 0 < q) (hP : (q : ℝ) < |(P : ℝ)|)
    (hA : ∀ n, |(carry P q x n : ℝ)| ≤ A) :
    ∃ γ : ℝ,
      Tendsto (fun n => (q / P : ℝ) ^ n * (x n : ℝ)) atTop (𝓝 γ) ∧
      ∀ n, |(x n : ℝ) - γ * (P / q : ℝ) ^ n| ≤ A / (|(P : ℝ)| - q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpa : 0 < |(P : ℝ)| := lt_trans hqr hP
  have hp : (P : ℝ) ≠ 0 := abs_pos.mp hpa
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqr
  let r : ℝ := q / |(P : ℝ)|
  let f : ℕ → ℝ := fun n => (q / P : ℝ) ^ n * (x n : ℝ)
  have hr0 : 0 < r := div_pos hqr hpa
  have hr1 : r < 1 := (div_lt_one hpa).mpr hP
  have hab : |(q / P : ℝ)| = r := by simp [r, abs_div, abs_of_pos hqr]
  have hstep (n : ℕ) : f (n + 1) - f n =
      (q / P : ℝ) ^ n * (carry P q x n : ℝ) / P := by
    simp only [f, carry, Int.cast_sub, Int.cast_mul, pow_succ]
    field_simp
  have hd (n : ℕ) : dist (f n) (f (n + 1)) ≤ (A / |(P : ℝ)|) * r ^ n := by
    rw [dist_comm, Real.dist_eq, hstep, abs_div, abs_mul, abs_pow, hab]
    calc
      r ^ n * |(carry P q x n : ℝ)| / |(P : ℝ)| ≤ r ^ n * A / |(P : ℝ)| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hA n) (by positivity)) hpa.le
      _ = _ := by ring
  obtain ⟨γ, hγ⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr1 hd)
  refine ⟨γ, hγ, fun n => ?_⟩
  have hb := dist_le_of_le_geometric_of_tendsto r _ hr1 hd hγ n
  have heq : dist (f n) γ =
      r ^ n * |(x n : ℝ) - γ * (P / q : ℝ) ^ n| := by
    have hinv : (q / P : ℝ) ^ n * (P / q : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      field_simp
      simp
    have hf : f n - γ = (q / P : ℝ) ^ n *
        ((x n : ℝ) - γ * (P / q : ℝ) ^ n) := by
      dsimp [f]
      rw [mul_sub, show (q / P : ℝ) ^ n * (γ * (P / q : ℝ) ^ n) = γ by
        calc
          _ = γ * ((q / P : ℝ) ^ n * (P / q : ℝ) ^ n) := by ring
          _ = γ := by rw [hinv, mul_one]]
    rw [Real.dist_eq, hf, abs_mul, abs_pow, hab]
  rw [heq] at hb
  have hrn : 0 < r ^ n := pow_pos hr0 n
  have hconst : (A / |(P : ℝ)|) / (1 - r) = A / (|(P : ℝ)| - q) := by
    dsimp [r]
    field_simp
  have hb' : r ^ n * |(x n : ℝ) - γ * (P / q : ℝ) ^ n| ≤
      r ^ n * (A / (|(P : ℝ)| - q)) := by
    calc
      _ ≤ _ := hb
      _ = r ^ n * ((A / |(P : ℝ)|) / (1 - r)) := by ring
      _ = _ := by rw [hconst]
  exact (mul_le_mul_iff_right₀ hrn).mp hb'

end DleenMath.IntervalEndpoints
