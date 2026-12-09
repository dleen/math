import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! The Jacobian-ring coefficient formulas, with `e = d - 1`. -/

namespace Langlands.HypersurfaceConstant

open Finset
open scoped BigOperators

/-- The degree, in the Jacobian ring, for a doubled weight on the parity lattice. -/
def hodgeIndex (n d : ℕ) (i : ℤ) : ℤ :=
  ((n : ℤ) - i) * d / 2 - n

/-- The rank formula, with (n) the number of homogeneous coordinates. -/
def primitiveRank (n d : ℕ) : ℕ :=
  if n % 2 = 0 then ((d - 1) ^ n + (d - 1)) / d
  else ((d - 1) ^ n - (d - 1)) / d

noncomputable def jacobian (n e : ℕ) : Polynomial ℤ :=
  (∑ j ∈ range e, (Polynomial.X : Polynomial ℤ) ^ j) ^ n

def inclusionCoefficient (n e k : ℕ) : ℤ :=
  ∑ j ∈ range (k / e + 1),
    (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((n - 1 + (k - j * e)).choose (n - 1) : ℤ)

/-- Coefficients at negative indices are zero. -/
noncomputable def extendedCoeff (p : Polynomial ℤ) (k : ℤ) : ℤ :=
  if 0 ≤ k then p.coeff k.toNat else 0

def recurrenceRhs (a : ℤ → ℤ) (n e : ℕ) (k : ℤ) : ℤ :=
  (k + n - 1) * a (k - 1) +
  (k - ((n : ℤ) + 1) * e) * a (k - e) +
  ((n : ℤ) * ((e : ℤ) - 1) + e + 1 - k) * a (k - e - 1)

private theorem geom_mul_one_sub_X (e : ℕ) :
    (∑ j ∈ range e, (Polynomial.X : Polynomial ℤ) ^ j) * (1 - Polynomial.X) =
      1 - Polynomial.X ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ]
    ring

open PowerSeries in
theorem jacobian_as_series (n e : ℕ) :
    (jacobian n e : PowerSeries ℤ) =
      (1 - X ^ e) ^ n * (invOneSubPow ℤ n).val := by
  have castGeom : ((∑ j ∈ range e, (Polynomial.X : Polynomial ℤ) ^ j :
      Polynomial ℤ) : PowerSeries ℤ) = ∑ j ∈ range e, X ^ j := by
    change Polynomial.coeToPowerSeries.ringHom _ = _
    simp only [map_sum, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have h : (∑ j ∈ range e, (X : PowerSeries ℤ) ^ j) * (1 - X) = 1 - X ^ e := by
    simpa [castGeom] using congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
      (geom_mul_one_sub_X e)
  have hpow : (jacobian n e : PowerSeries ℤ) * (1 - X) ^ n = (1 - X ^ e) ^ n := by
    unfold jacobian
    change Polynomial.coeToPowerSeries.ringHom (_ ^ n) * _ = _
    rw [map_pow]
    change ((↑(∑ j ∈ range e, (Polynomial.X : Polynomial ℤ) ^ j) : PowerSeries ℤ) ^ n) * _ = _
    rw [castGeom, ← mul_pow, h]
  rw [← hpow, mul_assoc, ← invOneSubPow_inv_eq_one_sub_pow ℤ n, Units.inv_val, mul_one]

open PowerSeries in
theorem jacobian_as_inclusion (n e k : ℕ) (hn : 0 < n) (he : 0 < e) :
    (jacobian n e).coeff k = inclusionCoefficient n e k := by
  rw [← Polynomial.coeff_coe, jacobian_as_series, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ n hn]
  rw [show (1 - X ^ e : PowerSeries ℤ) ^ n =
      ∑ j ∈ range (n + 1), C (((-1 : ℤ) ^ j) * (n.choose j : ℤ)) * X ^ (j * e) by
    rw [sub_eq_add_neg, add_comm, add_pow]
    apply sum_congr rfl
    intro j hj
    rw [neg_pow, ← pow_mul, ← map_natCast C, map_mul, map_pow, map_neg, map_one]
    simp only [mul_comm e j]
    ring]
  simp only [sum_mul, map_sum]
  simp_rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_mk]
  unfold inclusionCoefficient
  rw [← sum_range_add_sum_Ico (Nat.min_le_left (n + 1) (k / e + 1))
      (f := fun j => (-1 : ℤ) ^ j * (n.choose j : ℤ) *
        (if j * e ≤ k then ((n - 1 + (k - j * e)).choose (n - 1) : ℤ) else 0)),
    ← sum_range_add_sum_Ico (Nat.min_le_right (n + 1) (k / e + 1))
      (f := fun j => (-1 : ℤ) ^ j * (n.choose j : ℤ) *
        ((n - 1 + (k - j * e)).choose (n - 1) : ℤ))]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have h : j * e ≤ k := (Nat.le_div_iff_mul_le he).mp
      (by have := mem_range.mp hj; omega)
    rw [ite_eq_left h]
  · rw [sum_eq_zero, sum_eq_zero]
    · intro j hj
      have h := mem_Ico.mp hj
      have hj' : n < j := by omega
      simp [Nat.choose_eq_zero_of_lt hj']
    · intro j hj
      have h := mem_Ico.mp hj
      have hj' : ¬ j * e ≤ k := by
        rw [← Nat.le_div_iff_mul_le he]
        omega
      simp [hj']

open Polynomial in
private theorem jacobian_euler (n e : ℕ) (he : 0 < e) :
    let A := jacobian (n + 1) e
    let D := X * A.derivative
    (1 - X) * (1 - X ^ e) * D =
      C ((n : ℤ) + 1) * (X - C (e : ℤ) * X ^ e + C ((e : ℤ) - 1) * X ^ (e + 1)) * A := by
  let P : Polynomial ℤ := ∑ j ∈ range e, X ^ j
  have hP : P * (1 - X) = 1 - X ^ e := geom_mul_one_sub_X e
  have hd := congrArg derivative hP
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, zero_sub, mul_neg,
    mul_one, derivative_X_pow] at hd
  have hD : (1 - X) * P.derivative = P - C (e : ℤ) * X ^ (e - 1) := by
    linear_combination hd
  have heX : X * (X : Polynomial ℤ) ^ (e - 1) = X ^ e := by
    rw [← pow_succ', Nat.sub_add_cancel he]
  dsimp [jacobian]
  change (1 - X) * (1 - X ^ e) * (X * derivative (P ^ (n + 1))) = _
  rw [derivative_pow_succ]
  calc
    _ = C ((n : ℤ) + 1) * (X * ((1 - X) * P.derivative) * (1 - X ^ e)) * P ^ n := by ring
    _ = C ((n : ℤ) + 1) *
        (X * (P - C (e : ℤ) * X ^ (e - 1)) * (P * (1 - X))) * P ^ n := by rw [hD, hP]
    _ = C ((n : ℤ) + 1) *
        ((X * (P * (1 - X)) - C (e : ℤ) * (X * X ^ (e - 1)) * (1 - X))) *
        (P ^ n * P) := by ring
    _ = _ := by
      rw [hP, heX, ← pow_succ, pow_succ (X : Polynomial ℤ), map_sub, map_one]
      ring

open Polynomial in
private theorem extendedCoeff_shift (p : Polynomial ℤ) (e : ℕ) (k : ℤ) :
    extendedCoeff (X ^ e * p) k = extendedCoeff p (k - e) := by
  unfold extendedCoeff
  split_ifs with hk he he
  · rw [coeff_X_pow_mul', ite_eq_left]
    · congr 1
      omega
    · omega
  · rw [coeff_X_pow_mul', ite_eq_right]
    omega
  · omega
  · rfl

open Polynomial in
private theorem extendedCoeff_euler (p : Polynomial ℤ) (k : ℤ) :
    extendedCoeff (X * p.derivative) k = k * extendedCoeff p k := by
  rw [← pow_one (X : Polynomial ℤ), extendedCoeff_shift]
  unfold extendedCoeff
  split_ifs with ha hb hb
  · rw [coeff_derivative]
    have h : (k - (↑(1 : ℕ) : ℤ)).toNat.succ = k.toNat := by omega
    rw [← Nat.cast_succ, h, show (k.toNat : ℤ) = k by omega, mul_comm]
    exact congrArg (fun j => k * p.coeff j) h
  · omega
  · have : k = 0 := by omega
    simp [this]
  · simp

open Polynomial in
private theorem extendedCoeff_C_mul (p : Polynomial ℤ) (a k : ℤ) :
    extendedCoeff (C a * p) k = a * extendedCoeff p k := by
  simp only [extendedCoeff]
  split_ifs <;> simp

open Polynomial in
private theorem extendedCoeff_add (p q : Polynomial ℤ) (k : ℤ) :
    extendedCoeff (p + q) k = extendedCoeff p k + extendedCoeff q k := by
  simp only [extendedCoeff]
  split_ifs <;> simp

open Polynomial in
private theorem extendedCoeff_sub (p q : Polynomial ℤ) (k : ℤ) :
    extendedCoeff (p - q) k = extendedCoeff p k - extendedCoeff q k := by
  simp only [extendedCoeff]
  split_ifs <;> simp

open Polynomial in
theorem jacobian_recurrence (n e : ℕ) (hn : 0 < n) (he : 0 < e) (k : ℤ) :
    k * extendedCoeff (jacobian n e) k =
      recurrenceRhs (extendedCoeff (jacobian n e)) n e k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let A := jacobian (m + 1) e
  let D : Polynomial ℤ := X * A.derivative
  have hh : (1 - X) * (1 - X ^ e) * D =
      C ((m : ℤ) + 1) * (X - C (e : ℤ) * X ^ e + C ((e : ℤ) - 1) * X ^ (e + 1)) * A :=
    jacobian_euler m e he
  have hh' : D - X ^ 1 * D - X ^ e * D + X ^ (e + 1) * D =
      C ((m : ℤ) + 1) * (X ^ 1 * A - C (e : ℤ) * (X ^ e * A) +
        C ((e : ℤ) - 1) * (X ^ (e + 1) * A)) := by
    rw [pow_one, pow_succ' (X : Polynomial ℤ) e] at *
    linear_combination hh
  have hc := congrArg (fun p => extendedCoeff p k) hh'
  simp only [extendedCoeff_add, extendedCoeff_sub, extendedCoeff_C_mul, extendedCoeff_shift,
    Nat.cast_one, Nat.cast_add] at hc
  dsimp [D] at hc
  simp only [extendedCoeff_euler] at hc
  unfold recurrenceRhs
  change _ = (k + ((m : ℤ) + 1) - 1) * extendedCoeff A (k - 1) +
    (k - ((m : ℤ) + 1 + 1) * e) * extendedCoeff A (k - e) +
    (((m : ℤ) + 1) * ((e : ℤ) - 1) + e + 1 - k) * extendedCoeff A (k - e - 1)
  have hindex : k - ((e : ℤ) + 1) = k - e - 1 := by ring
  rw [hindex] at hc
  linear_combination hc

theorem jacobian_initial (n e : ℕ) (he : 0 < e) :
    extendedCoeff (jacobian n e) 0 = 1 := by
  have h := jacobian_as_inclusion n e 0
  cases n with
  | zero => simp [extendedCoeff, jacobian]
  | succ n =>
    simp [extendedCoeff, h (Nat.succ_pos _) he, inclusionCoefficient]

/-- The recurrence, including the zero convention, uniquely determines the coefficients. -/
theorem recurrence_unique (n e : ℕ) (he : 0 < e) {a b : ℤ → ℤ}
    (ha : ∀ k < 0, a k = 0) (hb : ∀ k < 0, b k = 0)
    (hzero : a 0 = b 0)
    (hra : ∀ k > 0, k * a k = recurrenceRhs a n e k)
    (hrb : ∀ k > 0, k * b k = recurrenceRhs b n e k) : a = b := by
  have h : ∀ k : ℕ, a k = b k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have prior : ∀ j : ℤ, j < k → a j = b j := by
        intro j hj
        by_cases hn : j < 0
        · rw [ha _ hn, hb _ hn]
        · simpa [show (j.toNat : ℤ) = j by omega] using ih j.toNat (by omega)
      by_cases hk : k = 0
      · simpa [hk] using hzero
      have hpos : (0 : ℤ) < k := by omega
      apply mul_left_cancel₀ (show (k : ℤ) ≠ 0 by omega)
      rw [hra _ hpos, hrb _ hpos, recurrenceRhs, recurrenceRhs,
        prior _ (by omega), prior _ (by omega), prior _ (by omega)]
  funext k
  by_cases hk : k < 0
  · rw [ha _ hk, hb _ hk]
  · simpa [show (k.toNat : ℤ) = k by omega] using h k.toNat

attribute [irreducible] jacobian

end Langlands.HypersurfaceConstant
