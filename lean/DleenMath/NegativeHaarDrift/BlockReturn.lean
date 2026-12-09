import DleenMath.NegativeHaarDrift.Returns
import DleenMath.NegativeHaarDrift.Orbit

/-! # The `p`-step return in Paper 22, Lemma `block` -/
namespace DleenMath.NegativeHaarDrift
open Polynomial
open scoped Classical
variable {k : Type*} [Field k]

@[simp] theorem multiplier_one : multiplier (1 : k) = 1 + X := by simp [multiplier]

theorem W_C_mul (μ c : k) (hc : c ≠ 0) (e : k[X]) :
    W μ (C c * e) = C c * W μ e := by
  simp only [W, mul_coeff_zero, coeff_C_zero, mul_eq_zero, hc, false_or, divX_C_mul]
  ring

theorem W_iterate_C_mul (μ c : k) (hc : c ≠ 0) (e : k[X]) (n : ℕ) :
    (W μ)^[n] (C c * e) = C c * (W μ)^[n] e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, W_C_mul μ c hc, ih, Function.iterate_succ_apply]

theorem climbCount_C_mul (μ c : k) (hc : c ≠ 0) (e : k[X]) (n : ℕ) :
    climbCount μ n (C c * e) = climbCount μ n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp only [climbCount, mul_coeff_zero, coeff_C_zero, mul_eq_zero, hc, false_or,
      W_C_mul μ c hc, ih]

theorem climbCount_affine (μ : k) (n : ℕ) (f g : k[X]) :
    climbCount μ n (f + X ^ n * g) = climbCount μ n f := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hx : X ^ (n + 1) * g = X * (X ^ n * g) := by ring
    have hc : (if f.coeff 0 = 0 then multiplier μ ^ 2 else multiplier μ) * (X ^ n * g) =
      X ^ n * ((if f.coeff 0 = 0 then multiplier μ ^ 2 else multiplier μ) * g) := by ring
    rw [climbCount, hx, coeff_add, coeff_X_mul_zero, add_zero, W_add_X_mul, hc, ih, climbCount]

theorem climbCount_zero_of_no_zero (μ : k) (e : k[X]) (n : ℕ)
    (h : ∀ j < n, linearDigit μ e j ≠ 0) : climbCount μ n e = 0 := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    have h0 : e.coeff 0 ≠ 0 := h 0 (by omega)
    rw [climbCount, ite_eq_right h0, zero_add, W_eq_K h0]
    apply ih
    intro j hj
    exact h (j + 1) (by omega)

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

/-- The low part of a nonzero block, including its exact climb count. -/
theorem low_nonzero_block (b : ℕ) (hb : b ≤ p - 2) :
    (W (1 : k))^[p] (X * (1 + X) ^ b) = X * (1 + X) ^ (2 * b + 1) ∧
      climbCount (1 : k) p (X * (1 + X) ^ b) = b + 1 := by
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  let j := p - b - 1
  have hfirst : W (1 : k) (X * (1 + X) ^ b) = (1 + X) ^ (b + 2) := by
    simp only [W, coeff_X_mul_zero, ite_true, divX_X_mul, multiplier_one]
    ring
  have hmiddle : (W (1 : k))^[j] ((1 + X) ^ (b + 2)) = X ^ (b + 1) * (1 + X) := by
    rw [W_iterate_eq_K_of_no_zero 1 _ j (fun i hi => K_low_block_digits p b i hi)]
    exact K_low_block p b hb hp
  have hcount : climbCount (1 : k) j ((1 + X) ^ (b + 2)) = 0 :=
    climbCount_zero_of_no_zero 1 _ j (fun i hi => K_low_block_digits p b i hi)
  have hlast := W_run_X_pow (1 : k) b (X * (1 + X))
  have hshape : (X ^ (b + 1) * (1 + X) : k[X]) = X ^ b * (X * (1 + X)) := by ring
  rw [← hshape] at hlast
  have he : p = (b + j) + 1 := by dsimp [j]; omega
  constructor
  · rw [he, Function.iterate_add_apply, Function.iterate_one, hfirst,
      Function.iterate_add_apply, hmiddle, hlast.1, multiplier_one]
    ring
  · rw [he, climbCount_add 1 (b + j) 1, Function.iterate_one, hfirst,
      climbCount_add 1 b j, hcount, hmiddle, hlast.2]
    simp [climbCount, Nat.add_comm]

/-- Lemma `block`, zero constant coefficient: every step climbs. -/
theorem p_step_return_zero (b : ℕ) (A : k[X]) (hA : A.coeff 0 = 0) :
    (W (1 : k))^[p] (X * (1 + X) ^ b * expand k p A) =
      X * (1 + X) ^ b * expand k p ((1 + X) ^ 2 * divX A) ∧
    climbCount (1 : k) p (X * (1 + X) ^ b * expand k p A) = p := by
  have ha := X_mul_divX_add A
  rw [hA, C_0, add_zero] at ha
  have hin : X * (1 + X) ^ b * expand k p A =
      X ^ p * (X * (1 + X) ^ b * expand k p (divX A)) := by
    conv_lhs => rw [← ha, map_mul, expand_X]
    ring
  rw [hin]
  have hh := W_run_X_pow (1 : k) p (X * (1 + X) ^ b * expand k p (divX A))
  rw [multiplier_one] at hh
  refine ⟨?_, hh.2⟩
  rw [hh.1]
  simp only [map_mul, map_pow, map_add, map_one, expand_X]
  have hf : (1 + X : k[X]) ^ p = 1 + X ^ p := by
    simpa using add_pow_char (1 : k[X]) X p
  rw [← hf]
  ring

/-- Lemma `block`, nonzero constant coefficient. -/
theorem p_step_return_nonzero (b : ℕ) (hb : b ≤ p - 2) (A : k[X]) (hA : A.coeff 0 ≠ 0) :
    (W (1 : k))^[p] (X * (1 + X) ^ b * expand k p A) =
      X * (1 + X) ^ (2 * b + 1) * expand k p (C (A.coeff 0) + (1 + X) * divX A) ∧
    climbCount (1 : k) p (X * (1 + X) ^ b * expand k p A) = b + 1 := by
  let c := A.coeff 0
  let low : k[X] := C c * (X * (1 + X) ^ b)
  let high : k[X] := X * (1 + X) ^ b * expand k p (divX A)
  have hin : X * (1 + X) ^ b * expand k p A = low + X ^ p * high := by
    have ha := congrArg (expand k p) (X_mul_divX_add A)
    simp only [map_add, map_mul, expand_X, expand_C] at ha
    dsimp [low, high, c]
    linear_combination -(X * (1 + X) ^ b) * ha
  have hl := low_nonzero_block (k := k) p b hb
  have hlout : (W (1 : k))^[p] low = C c * (X * (1 + X) ^ (2 * b + 1)) := by
    rw [W_iterate_C_mul 1 c hA, hl.1]
  have hlcount : climbCount (1 : k) p low = b + 1 := by
    rw [climbCount_C_mul 1 c hA, hl.2]
  rw [hin]
  refine ⟨?_, ?_⟩
  · rw [W_iterate_affine, hlcount, hlout, multiplier_one]
    simp only [map_add, expand_C, map_mul, map_one, expand_X]
    have hf : (1 + X : k[X]) ^ p = 1 + X ^ p := by
      simpa using add_pow_char (1 : k[X]) X p
    rw [← hf]
    dsimp [high, c]
    ring
  · rw [climbCount_affine, hlcount]

end DleenMath.NegativeHaarDrift
