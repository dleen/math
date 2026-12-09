import DleenMath.NegativeHaarDrift.Dynamics
import DleenMath.NegativeHaarDrift.Drift

/-! # The exact-rate construction over the binary field

This is the characteristic-two specialization of the polynomial degree
assertion of Theorem `exact`. It uses the actual two-exceptional-residue
map, with fixed divisor `X^b` and multiplier `1 + X^(2b)`.
-/
namespace DleenMath.NegativeHaarDrift.ExactBinary
open Polynomial Filter

/-- Discard the first `b` coefficients. -/
noncomputable def drop (b : ℕ) (f : (ZMod 2)[X]) : (ZMod 2)[X] := divX^[b] f
/-- The representative of degree less than `b`. -/
noncomputable def residue (b : ℕ) (f : (ZMod 2)[X]) : (ZMod 2)[X] := f - X ^ b * drop b f

noncomputable def U (b : ℕ) (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  drop b ((if residue b f = 0 ∨ residue b f = 1 then 1 + X ^ (2 * b) else 1) * f)

noncomputable def auxiliary (g : (ZMod 2)[X]) : (ZMod 2)[X] := divX g + X * g

theorem drop_add (b : ℕ) (f g : (ZMod 2)[X]) : drop b (f + g) = drop b f + drop b g := by
  ext j
  simp [drop, coeff_divX_iterate]

theorem drop_X_pow (b : ℕ) (f : (ZMod 2)[X]) : drop b (X ^ b * f) = f := by
  induction b generalizing f with
  | zero => simp [drop]
  | succ b ih =>
    change divX^[b] (divX (X ^ (b + 1) * f)) = f
    rw [show X ^ (b + 1) * f = X * (X ^ b * f) by ring, divX_X_mul]
    exact ih f

theorem drop_C {b : ℕ} (hb : 0 < b) (c : ZMod 2) : drop b (C c) = 0 := by
  ext j
  simp only [drop, coeff_divX_iterate, coeff_zero]
  rw [coeff_C, ite_eq_right (by omega : j + b ≠ 0)]

theorem drop_expand {b : ℕ} (hb : 0 < b) (g : (ZMod 2)[X]) :
    drop b (expand (ZMod 2) b g) = expand (ZMod 2) b (divX g) := by
  have h := congrArg (expand (ZMod 2) b) (X_mul_divX_add g)
  simp only [map_add, map_mul, expand_X, expand_C] at h
  rw [← h, drop_add, drop_X_pow, drop_C hb, add_zero]

theorem residue_expand {b : ℕ} (hb : 0 < b) (g : (ZMod 2)[X]) :
    residue b (expand (ZMod 2) b g) = C (g.coeff 0) := by
  rw [residue, drop_expand hb]
  have h := congrArg (expand (ZMod 2) b) (X_mul_divX_add g)
  simp only [map_add, map_mul, expand_X, expand_C] at h
  linear_combination -h

/-- The fixed-divisor remainder really has degree less than the divisor. -/
theorem residue_coeff_eq_zero (b : ℕ) (f : (ZMod 2)[X]) (j : ℕ) (hj : b ≤ j) :
    (residue b f).coeff j = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [residue, coeff_sub, show b + j = j + b by omega, coeff_X_pow_mul]
  simp only [drop, coeff_divX_iterate, sub_self]

theorem U_expand {b : ℕ} (hb : 0 < b) (g : (ZMod 2)[X]) :
    U b (expand (ZMod 2) b g) = expand (ZMod 2) b (auxiliary g) := by
  have hc : g.coeff 0 = 0 ∨ g.coeff 0 = 1 := by
    have hh : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    exact hh _
  have hr : residue b (expand (ZMod 2) b g) = 0 ∨
      residue b (expand (ZMod 2) b g) = 1 := by
    rw [residue_expand hb]
    rcases hc with hc | hc <;> simp [hc]
  rw [U, ite_eq_left hr, add_mul, one_mul, drop_add, drop_expand hb]
  have hx : X ^ (2 * b) * expand (ZMod 2) b g =
      X ^ b * (X ^ b * expand (ZMod 2) b g) := by
    rw [← mul_assoc, ← pow_add, show b + b = 2 * b by omega]
  rw [hx, drop_X_pow]
  simp [auxiliary]

theorem auxiliary_natDegree {g : (ZMod 2)[X]} (hg : g ≠ 0) :
    (auxiliary g).natDegree = g.natDegree + 1 := by
  have hx : (X * g).natDegree = g.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero hg, natDegree_X]
    omega
  rw [auxiliary, natDegree_add_eq_right_of_natDegree_lt (by
    have hh := natDegree_divX_le (p := g)
    omega), hx]

theorem auxiliary_iterate_degree (n : ℕ) :
    (auxiliary^[n] (1 : (ZMod 2)[X])).natDegree = n ∧ auxiliary^[n] (1 : (ZMod 2)[X]) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hd := auxiliary_natDegree ih.2
    refine ⟨by omega, ?_⟩
    intro hz
    rw [hz, natDegree_zero] at hd
    omega

theorem U_iterate_expand {b : ℕ} (hb : 0 < b) (g : (ZMod 2)[X]) (n : ℕ) :
    (U b)^[n] (expand (ZMod 2) b g) = expand (ZMod 2) b (auxiliary^[n] g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, U_expand hb, ih, Function.iterate_succ_apply]

/-- Equation `exact-degree` over `F₂`, including time zero. -/
theorem exact_binary_degree {b : ℕ} (hb : 0 < b) (n : ℕ) :
    ((U b)^[n] 1).natDegree = b * n := by
  have hh := U_iterate_expand hb 1 n
  simp only [map_one] at hh
  rw [hh, natDegree_expand, (auxiliary_iterate_degree n).1, Nat.mul_comm]

/-- The paper's binary example with divisor `x³`: strictly negative
branch drift and exact escape `deg Uⁿ(1) = 3n`. -/
theorem binary_divisor_three :
    (3 : ℝ) * (4 / 2 ^ 3 - 1) = -(3 / 2 : ℝ) ∧
    ∀ n, ((U 3)^[n] 1).natDegree = 3 * n := by
  refine ⟨by norm_num, fun n => exact_binary_degree (by decide) n⟩

end DleenMath.NegativeHaarDrift.ExactBinary
