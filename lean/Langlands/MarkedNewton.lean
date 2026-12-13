import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-!
# The reduced window of a Newton edge

A finite word satisfies a reversible recurrence after the boundary strips
have been trimmed. Equal nonzero differences a period apart are impossible
in the application to three signed powers of 3 at a common scale.
-/

open Polynomial

namespace MarkedNewton

variable {K : Type*} [Field K]

def shift : Module.End K (ℕ → K) where
  toFun a i := a (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_pow (a : ℕ → K) (k i : ℕ) :
    (shift ^ k) a i = a (i+k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shift ^ k) a (i+1) = _
    rw [ih, show i+1+k = i+(k+1) by omega]

theorem evalAt (R : K[X]) (a : ℕ → K) (i : ℕ) :
    aeval shift R a i =
    ∑ j ∈ Finset.range (R.natDegree+1), R.coeff j * a (i+j) := by
  rw [aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, shift_pow]

theorem reduced_window (a : ℕ → K) (R : K[X]) (hR : R ≠ 0)
    (B : ℕ) (hB : 0 < B) (period : R ∣ X ^ B - 1)
    (recurrence : ∀ i < B, aeval shift R a i = 0)
    (contact : ∀ i < R.natDegree, a (i+B) = a i → a i = 0)
    (j : ℕ) (hj : j < B + R.natDegree) : a j = 0 := by
  obtain ⟨Q, hQ⟩ := period
  have ne : (X ^ B - 1 : K[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hB (1 : K)
  have nq : Q ≠ 0 := by
    intro h
    exact ne (by rw [hQ, h, mul_zero])
  have deg : R.natDegree + Q.natDegree = B := by
    rw [← natDegree_mul hR nq, ← hQ]
    simpa using (natDegree_X_pow_sub_C (n := B) (1 : K))
  have first (i : ℕ) (hi : i < R.natDegree) : a i = 0 := by
    apply contact i hi
    apply sub_eq_zero.mp
    have he : aeval shift (X ^ B - 1 : K[X]) a i = 0 := by
      rw [hQ, mul_comm, map_mul, mul_apply_eq_comp, evalAt]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [recurrence (i+k) (by omega), mul_zero]
    simpa only [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply,
      Pi.sub_apply, shift_pow, one_apply_eq_self] using he
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : j < R.natDegree
    · exact first j h
    let i := j - R.natDegree
    have he : i + R.natDegree = j := by unfold i; omega
    have hz := recurrence i (by omega)
    rw [evalAt, Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
      have := Finset.mem_range.mp hk
      rw [ih (i+k) (by omega) (by omega), mul_zero]), zero_add, he,
      coeff_natDegree] at hz
    exact (mul_eq_zero.mp hz).resolve_left (leadingCoeff_ne_zero.mpr hR)

theorem no_three (x y z : ZMod 3)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (eq : z - y = y - x) : y - x = 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> revert eq <;> decide

end MarkedNewton
