import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic

/-!
# Propagation of the two-branch law in a linear realization

The tensor square version uses d² observations in dimension d. This
suffices for the square-root obstruction. The written symmetric-square
argument reduces the sufficient length to d(d+1)/2.
-/

open scoped TensorProduct
open Module

namespace MarkedRigidity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]

theorem propagate (A : Module.End K V) (x : V) (f : V →ₗ[K] K)
    (zero : ∀ i < finrank K V, f ((A ^ i) x) = 0) (n : ℕ) :
    f ((A ^ n) x) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < finrank K V
    · exact zero n hn
    let j := n - finrank K V
    have hj : finrank K V + j = n := by unfold j; omega
    have hz := congrArg (fun M : Module.End K V => f (M ((A ^ j) x))) A.aeval_self_charpoly
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
      A.charpoly_monic.coeff_natDegree, one_smul, A.charpoly_natDegree] at hz
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, map_add, map_sum, map_smul, map_zero] at hz
    have vanish (i : ℕ) (hi : i ∈ Finset.range (finrank K V)) :
        f ((A ^ i) ((A ^ j) x)) = 0 := by
      rw [← mul_apply_eq_comp (A ^ i) (A ^ j), ← pow_add]
      apply ih
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.sum_eq_zero (fun i hi => by rw [vanish i hi, smul_zero]),
        zero_add, ← mul_apply_eq_comp (A ^ finrank K V) (A ^ j), ← pow_add, hj] at hz
    exact hz

theorem product_propagate (A : Module.End K V) (x : V) (f g : V →ₗ[K] K)
    (zero : ∀ i < finrank K V ^ 2, f ((A ^ i) x) * g ((A ^ i) x) = 0) (n : ℕ) :
    f ((A ^ n) x) * g ((A ^ n) x) = 0 := by
  let B : Module.End K (V ⊗[K] V) := TensorProduct.map A A
  let l : (V ⊗[K] V) →ₗ[K] K :=
    (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map f g)
  have sq (i : ℕ) :
      (B ^ i) (x ⊗ₜ[K] x) = (A ^ i) x ⊗ₜ[K] (A ^ i) x := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, hi, mul_apply_eq_comp]
      exact TensorProduct.map_tmul A A _ _
  have eval (i : ℕ) :
      l ((B ^ i) (x ⊗ₜ[K] x)) = f ((A ^ i) x) * g ((A ^ i) x) := by
    rw [sq]
    simp [l]
  rw [← eval]
  apply propagate
  intro i hi
  rw [eval]
  apply zero
  simpa only [finrank_tensorProduct, pow_two] using hi

/-- With a linear observation T of the state, checking the two possible
successive ratios initially forces the law at every later index. -/
theorem branch_law (A : Module.End K V) (x : V) (T : V →ₗ[K] K)
    (u : ℕ → K) (state : ∀ i, u i = T ((A ^ i) x))
    (base : ∀ i < finrank K V ^ 2, u (i+1) = u i ∨ 3 * u (i+1) = u i)
    (n : ℕ) : u (n+1) = u n ∨ 3 * u (n+1) = u n := by
  let f := T.comp A - T
  let g := (3 : K) • T.comp A - T
  have form (i : ℕ) : (u (i+1) = u i ∨ 3 * u (i+1) = u i) ↔
      f ((A ^ i) x) * g ((A ^ i) x) = 0 := by
    simp only [state, pow_succ', mul_apply_eq_comp, f, g, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, sub_eq_zero]
  exact (form n).mpr (product_propagate A x f g (fun i hi => (form i).mp (base i hi)) n)

end MarkedRigidity
