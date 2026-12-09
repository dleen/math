import DleenMath.NegativeHaarDrift.Digits
import DleenMath.NegativeHaarDrift.Dynamics

/-! # Binomial digits and the normalized Frobenius-block return -/
namespace DleenMath.NegativeHaarDrift
open Polynomial
open scoped Classical
variable {k : Type*} [Field k]

/-- The number of degree-raising branches in the first `n` induced steps. -/
noncomputable def climbCount (μ : k) : ℕ → k[X] → ℕ
  | 0, _ => 0
  | n + 1, e => (if e.coeff 0 = 0 then 1 else 0) + climbCount μ n (W μ e)

theorem W_add_X_mul (μ : k) (f g : k[X]) :
    W μ (f + X * g) = W μ f +
      (if f.coeff 0 = 0 then multiplier μ ^ 2 else multiplier μ) * g := by
  simp only [W, coeff_add, coeff_X_mul_zero, add_zero, divX_add, divX_X_mul]
  ring

theorem W_iterate_affine (μ : k) (n : ℕ) (f g : k[X]) :
    (W μ)^[n] (f + X ^ n * g) = (W μ)^[n] f + multiplier μ ^ (n + climbCount μ n f) * g := by
  induction n generalizing f g with
  | zero => simp [climbCount]
  | succ n ih =>
    rw [show X ^ (n + 1) * g = X * (X ^ n * g) by ring,
      Function.iterate_succ_apply, W_add_X_mul]
    have hc : (if f.coeff 0 = 0 then multiplier μ ^ 2 else multiplier μ) * (X ^ n * g) =
      X ^ n * ((if f.coeff 0 = 0 then multiplier μ ^ 2 else multiplier μ) * g) := by ring
    rw [hc, ih, climbCount, Function.iterate_succ_apply]
    split_ifs
    · ring
    · ring

theorem climbCount_add (μ : k) (n j : ℕ) (f : k[X]) :
    climbCount μ (n + j) f = climbCount μ j f + climbCount μ n ((W μ)^[j] f) := by
  induction j generalizing f with
  | zero => simp [climbCount]
  | succ j ih =>
    rw [show n + (j + 1) = (n + j) + 1 by omega, climbCount, ih, climbCount,
      Function.iterate_succ_apply]
    omega

/-- A run of `n` climbs, established from divisibility, including its count. -/
theorem W_run_X_pow (μ : k) (n : ℕ) (h : k[X]) :
    (W μ)^[n] (X ^ n * h) = multiplier μ ^ (2 * n) * h ∧
      climbCount μ n (X ^ n * h) = n := by
  induction n generalizing h with
  | zero => simp [climbCount]
  | succ n ih =>
    have hzero : (X ^ (n + 1) * h : k[X]).coeff 0 = 0 := by
      rw [show X ^ (n + 1) * h = X * (X ^ n * h) by ring, coeff_X_mul_zero]
    have hw : W μ (X ^ (n + 1) * h) = X ^ n * (multiplier μ ^ 2 * h) := by
      rw [W, ite_eq_left hzero, show X ^ (n + 1) * h = X * (X ^ n * h) by ring,
        divX_X_mul]
      ring
    rw [Function.iterate_succ_apply, climbCount, ite_eq_left hzero, hw]
    obtain ⟨hi, hc⟩ := ih (multiplier μ ^ 2 * h)
    rw [hi, hc]
    constructor
    · ring
    · omega

/-- The binomial constant terms underlying the non-climb part of a block. -/
theorem L_one_coeff (j n r : ℕ) :
    ((L (1 : k) ^ j) ((1 + X) ^ n)).coeff r =
      if r ≤ n then (Nat.choose (j + n) (n - r) : k) else 0 := by
  induction j generalizing r with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, coeff_one_add_X_pow, zero_add]
    split_ifs with h
    · rw [Nat.choose_symm h]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, L_apply, coeff_add, coeff_divX]
    simp only [C_1, one_mul]
    rw [ih, ih]
    by_cases hr : r < n
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      rw [show j + 1 + n = (j + n) + 1 by omega,
        Nat.choose_succ_left _ _ (by omega), Nat.cast_add]
      rw [show n - r - 1 = n - (r + 1) by omega]
    · by_cases he : r = n
      · subst r
        simp
      · simp only [ite_eq_right (by omega : ¬ r ≤ n),
          ite_eq_right (by omega : ¬ r + 1 ≤ n), add_zero]

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem choose_cast_ne_zero_of_lt {n r : ℕ} (hn : n < p) (hr : r ≤ n) :
    (Nat.choose n r : k) ≠ 0 := by
  intro hz
  have hd := (CharP.cast_eq_zero_iff k p (Nat.choose n r)).mp hz
  have hf : p ∣ n.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hr]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  have hle := (Fact.out : Nat.Prime p).dvd_factorial.mp hf
  omega

/-- After the prescribed string of nonzero digits the low block is a
monomial times `1+X`. -/
theorem K_low_block (b : ℕ) (hb : b ≤ p - 2) (hp : 2 ≤ p) :
    (K (1 : k))^[p - b - 1] ((1 + X) ^ (b + 2)) = X ^ (b + 1) * (1 + X) := by
  have hpow : ((1 + X) ^ (b + 2) : k[X]) = multiplier 1 * (1 + X) ^ (b + 1) := by
    simp only [multiplier, C_1, one_mul]
    ring
  rw [hpow, K_iterate_mul_multiplier]
  have hL : (L (1 : k) ^ (p - b - 1)) ((1 + X) ^ (b + 1)) = X ^ (b + 1) := by
    ext r
    rw [L_one_coeff, show p - b - 1 + (b + 1) = p by omega, coeff_X_pow]
    by_cases hr : r ≤ b + 1
    · rw [ite_eq_left hr]
      by_cases he : r = b + 1
      · subst r
        simp
      · rw [ite_eq_right he, CharP.cast_eq_zero_iff]
        exact (Fact.out : Nat.Prime p).dvd_choose_self (by omega) (by omega)
    · rw [ite_eq_right hr, ite_eq_right (by omega)]
  rw [hL]
  simp only [multiplier, C_1, one_mul]
  ring

/-- Every digit before that endpoint is nonzero. -/
theorem K_low_block_digits (b j : ℕ) (hj : j < p - b - 1) :
    linearDigit (1 : k) ((1 + X) ^ (b + 2)) j ≠ 0 := by
  have hpow : ((1 + X) ^ (b + 2) : k[X]) = multiplier 1 * (1 + X) ^ (b + 1) := by
    simp only [multiplier, C_1, one_mul]
    ring
  rw [hpow, linearDigit_mul_multiplier, L_one_coeff, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
  exact choose_cast_ne_zero_of_lt p (by omega) (by omega)

end DleenMath.NegativeHaarDrift
