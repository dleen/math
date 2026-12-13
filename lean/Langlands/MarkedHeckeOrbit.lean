import Mathlib.Tactic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# A lower bound from one rational operator

Apply this to the restriction to the rational cyclic span of the
cyclotomic sum. The identification of the operator with a normalized
Hecke operator on labelled twists is a separate written argument.
-/

open Polynomial

namespace MarkedHeckeOrbit

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem cyclo_two (k : ℕ) :
    Irreducible (X ^ (2 ^ k) + 1 : ℚ[X]) := by
  have h := cyclotomic.irreducible_rat (n := 2 ^ (k + 1)) (by positivity)
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two] at h
  simpa [Finset.sum_range_succ, add_comm] using h

/-- A rational annihilator of an anti-periodic vector pays for the
whole cyclotomic factor, not just one complex eigenvalue. -/
theorem factor (A : Module.End ℚ V) (v : V) (k : ℕ)
    (nz : v ≠ 0) (anti : (A ^ (2 ^ k)) v + v = 0)
    (p : ℚ[X]) (vanish : aeval A p v = 0) :
    X ^ (2 ^ k) + 1 ∣ p := by
  have hv : aeval A (X ^ (2 ^ k) + 1 : ℚ[X]) v = 0 := by
    simpa using anti
  by_contra bad
  obtain ⟨u,w,eq⟩ := (cyclo_two k).coprime_iff_not_dvd.mpr bad
  have he := congrArg (fun q : ℚ[X] => aeval A q v) eq
  rw [map_add, map_mul, map_mul, LinearMap.add_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, hv, vanish, map_zero, map_zero, add_zero, map_one, one_apply_eq_self] at he
  exact nz he.symm

theorem dimension [FiniteDimensional ℚ V] (A : Module.End ℚ V)
    (v : V) (k : ℕ) (moves : (A ^ (2 ^ k)) v ≠ v)
    (returns : (A ^ (2 ^ (k+1))) v = v) :
    2 ^ k ≤ Module.finrank ℚ V := by
  let B := A ^ (2 ^ k)
  have inv : B (B v) = v := by
    rw [pow_succ, pow_mul, pow_two, mul_apply_eq_comp] at returns
    exact returns
  have anti : (A ^ (2 ^ k)) (B v - v) + (B v - v) = 0 := by
    change B (B v - v) + (B v - v) = 0
    rw [map_sub, inv]
    abel
  have div := factor A (B v - v) k (sub_ne_zero.mpr moves) anti A.charpoly
    (by rw [A.aeval_self_charpoly, LinearMap.zero_apply])
  have h := natDegree_le_of_dvd div A.charpoly_monic.ne_zero
  have deg : (X ^ (2 ^ k) + 1 : ℚ[X]).natDegree = 2 ^ k := by
    simp
  rwa [deg, A.charpoly_natDegree] at h

end MarkedHeckeOrbit
