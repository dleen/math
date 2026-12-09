import DleenMath.NegativeHaarDrift.OddAverages
import DleenMath.NegativeHaarDrift.OddNormalization

/-! # The all-time odd-prime linear degree inequality -/
namespace DleenMath.NegativeHaarDrift
open Polynomial
open scoped Classical
variable {k : Type*} [Field k]

/-- Even original-time degree in the normalized coordinate. -/
theorem T_seed_even_degree (a : k) (t : ℕ) :
    ((T a 1)^[2 * t] (C a + (1 - X) * X ^ 2)).natDegree =
      2 * ((W (1 : k))^[t] X).natDegree + 1 := by
  have hs : embed a (X : k[X]) = C a + (1 - X) * X ^ 2 := by simp [embed, center]
  rw [← hs, T_even_embed, embed_natDegree]
  intro h
  have hh := W_iterate_positive (μ := (1 : k)) (by simp) (by simp : 0 < (X : k[X]).natDegree) t
  simp [h] at hh

theorem T_seed_odd_degree (a : k) (t : ℕ) :
    ((T a 1)^[2 * t + 1] (C a + (1 - X) * X ^ 2)).natDegree =
      2 * ((W (1 : k))^[t] X).natDegree +
        if ((W (1 : k))^[t] X).coeff 0 = 0 then 2 else 0 := by
  have hs : embed a (X : k[X]) = C a + (1 - X) * X ^ 2 := by simp [embed, center]
  rw [← hs, Function.iterate_succ_apply', T_even_embed]
  exact T_embed_odd_degree a (by simp) (W_iterate_positive (by simp) (by simp) t)

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

/-- Each Frobenius block begins with a climb, so no original-time degree
falls below the degree at the start of that block. -/
theorem T_seed_block_floor (hp : Odd p) (a : k) (n : ℕ) :
    2 * ((W (1 : k))^[p * (n / (2 * p))] X).natDegree + 1 ≤
      ((T a 1)^[n] (C a + (1 - X) * X ^ 2)).natDegree := by
  let j := n / (2 * p)
  let t := n / 2
  change 2 * ((W (1 : k))^[p * j] X).natDegree + 1 ≤ _
  have hdiv : t / p = j := by dsimp [t, j]; rw [Nat.div_div_eq_div_mul]
  have hpt : p * j ≤ t := by rw [← hdiv]; exact Nat.mul_div_le _ _
  obtain ⟨h, l, b, A, _, _, _, hstate, _⟩ := odd_block_degree_accounting (k := k) p hp j
  have hzero : (((W (1 : k))^[p * j] X)).coeff 0 = 0 := by rw [hstate]; simp [mul_coeff_zero]
  have hmono := W_degree_monotone (μ := (1 : k)) (e := (X : k[X])) (by simp) (by simp)
  have hpos := W_iterate_positive (μ := (1 : k)) (e := (X : k[X])) (by simp) (by simp) (p * j)
  have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hcases with he | he
  · have hn : n = 2 * t := by dsimp [t]; omega
    conv_rhs => rw [hn, T_seed_even_degree]
    have hm := hmono hpt
    change ((W (1 : k))^[p * j] X).natDegree ≤ ((W (1 : k))^[t] X).natDegree at hm
    omega
  · have hn : n = 2 * t + 1 := by dsimp [t]; omega
    conv_rhs => rw [hn, T_seed_odd_degree]
    by_cases ht : t = p * j
    · rw [ht, hzero, ite_eq_left rfl]
      omega
    · have hlt : p * j + 1 ≤ t := by omega
      have hstep : ((W (1 : k))^[p * j + 1] X).natDegree =
          ((W (1 : k))^[p * j] X).natDegree + 1 := by
        rw [Function.iterate_succ_apply', W_natDegree (by simp) hpos, hzero, ite_eq_left rfl]
      have hm := hmono hlt
      change ((W (1 : k))^[p * j + 1] X).natDegree ≤ ((W (1 : k))^[t] X).natDegree at hm
      rw [hstep] at hm
      split_ifs <;> omega

/-- Theorem `rate`, the stated simple intercept `-C_p = 3 - 2∑r_j`, for
all fields of odd characteristic, every center and every nonzero multiplier. -/
theorem odd_prime_linear_bound (hp : Odd p) (a : k) {μ : k} (hμ : μ ≠ 0) (n : ℕ) :
    alpha p * n - (2 * (residueSum p : ℝ) - 3) ≤
      (((T a μ)^[n] (C a + (1 - X) * X ^ 2)).natDegree : ℝ) := by
  rw [normalized_T_degree a hμ]
  let j := n / (2 * p)
  let D := ((T a (1 : k))^[n] (C a + (1 - X) * X ^ 2)).natDegree
  let w := ((W (1 : k))^[p * j] X).natDegree
  have hd := twoOrder_pos p hp
  have hSp := (residueSum_lt p hp).1
  have hb := odd_block_linear_bound (k := k) p hp j
  have hD := T_seed_block_floor (k := k) p hp a n
  change 2 * w + 1 ≤ D at hD
  have hbR : (residueSum p : ℝ) * j + twoOrder p ≤
      (twoOrder p : ℝ) * w + ((twoOrder p : ℝ) - 1) * residueSum p := by
    have hh := (Nat.cast_le (α := ℝ)).mpr hb
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ twoOrder p), Nat.cast_one] at hh
    exact hh
  have hDR : (2 : ℝ) * w + 1 ≤ D := by exact_mod_cast hD
  have hn : n < 2 * p * (j + 1) := by
    have hmod := Nat.mod_lt n (show 0 < 2 * p by have := (Fact.out : Nat.Prime p).pos; omega)
    have he := Nat.mod_add_div n (2 * p)
    change n % (2 * p) + 2 * p * j = n at he
    nlinarith
  have hnR : (n : ℝ) ≤ 2 * p * (j + 1) := by exact_mod_cast hn.le
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hdR : (0 : ℝ) < twoOrder p := by exact_mod_cast hd
  have hSR : (0 : ℝ) ≤ residueSum p := by positivity
  change ((residueSum p : ℝ) / (p * twoOrder p)) * n - (2 * residueSum p - 3) ≤ D
  rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hpR hdR)]
  have hbScaled := mul_le_mul_of_nonneg_left hbR (show (0 : ℝ) ≤ 2 * p by positivity)
  have hDScaled := mul_le_mul_of_nonneg_left hDR (show (0 : ℝ) ≤ p * twoOrder p by positivity)
  have hnScaled := mul_le_mul_of_nonneg_left hnR hSR
  nlinarith

end DleenMath.NegativeHaarDrift
