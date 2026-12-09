import DleenMath.NegativeHaarDrift.Orbit
import DleenMath.NegativeHaarDrift.Digits
import Collatz.F3Twin.Renormalization
import Collatz.F3Twin.FrobeniusTime

/-! # The ternary six-step family: polynomial and digit coordinates -/
namespace DleenMath.NegativeHaarDrift
open Polynomial
open scoped Classical

noncomputable def twinCoordinate (a : (ZMod 3)[X]) : (ZMod 3)[X] :=
  multiplier 1 * (a + 1)

noncomputable def twinStep (e : (ZMod 3)[X]) : (ZMod 3)[X] :=
  if e.coeff 0 = 2 then multiplier 1 ^ 2 * (divX e - 1) else K 1 e

theorem divX_mul_multiplier {k : Type*} [Field k] (μ : k) (e : k[X]) :
    divX (multiplier μ * e) = L μ e := by
  apply mul_left_cancel₀ (multiplier_ne_zero μ)
  exact K_mul_multiplier μ e

theorem twinStep_coordinate (a : (ZMod 3)[X]) :
    twinStep (twinCoordinate a) = twinCoordinate (Collatz.F3Twin.R a) := by
  have hcoeff : (twinCoordinate a).coeff 0 = a.coeff 0 + 1 := by
    simp [twinCoordinate, mul_coeff_zero, add_comm]
  have hdiv : divX (twinCoordinate a) = divX a + a + 1 := by
    rw [twinCoordinate, divX_mul_multiplier, L_apply, divX_add, divX_one]
    simp only [add_zero, C_1, one_mul]
    ring
  have hv := X_mul_divX_add a
  unfold twinStep
  rw [hcoeff]
  have hk : K 1 (twinCoordinate a) = multiplier 1 * (divX a + a + 1) := by
    rw [K, hdiv]
  rw [hdiv, hk]
  obtain h | h | h := Collatz.F3Twin.zmod3_cases (a.coeff 0)
  all_goals rw [h] at hv
  · have hr : Collatz.F3Twin.R a = (1 + X) * divX a := by
      conv_lhs => rw [← hv]
      exact Collatz.F3Twin.R_X_mul_add_C_zero _
    rw [h, hr]
    norm_num only [zero_add, show (1 : ZMod 3) ≠ 2 from by decide, ite_false]
    simp only [C_0, add_zero] at hv
    dsimp [twinCoordinate, multiplier]
    simp only [C_1, one_mul]
    linear_combination -(1 + X) * hv
  · have hr : Collatz.F3Twin.R a = (1 + X) ^ 2 * divX a + X := by
      conv_lhs => rw [← hv]
      exact Collatz.F3Twin.R_X_mul_add_C_one _
    rw [h, hr]
    norm_num only [show (1 + 1 : ZMod 3) = 2 from by decide, ite_true]
    dsimp [twinCoordinate, multiplier]
    simp only [C_1, one_mul] at *
    linear_combination -(1 + X) ^ 2 * hv
  · have hr : Collatz.F3Twin.R a = (1 + X) * divX a + 2 := by
      conv_lhs => rw [← hv]
      exact Collatz.F3Twin.R_X_mul_add_C_two _
    rw [h, hr]
    rw [ite_eq_right (by decide : (2 + 1 : ZMod 3) ≠ 2)]
    dsimp [twinCoordinate, multiplier]
    simp only [C_1, C_ofNat, one_mul] at *
    linear_combination -(1 + X) * hv

theorem twinStep_iterate_coordinate (a : (ZMod 3)[X]) (n : ℕ) :
    twinStep^[n] (twinCoordinate a) = twinCoordinate (Collatz.F3Twin.R^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, twinStep_coordinate, ih, Function.iterate_succ_apply]

/-- Pure periodicity of the linear digit operator on its invariant ideal. -/
theorem ternary_K_period (δ : (ZMod 3)[X]) :
    (K 1)^[3 ^ δ.natDegree] (multiplier 1 * δ) = multiplier 1 * δ := by
  simpa using K_block 3 (1 : ZMod 3) δ δ.natDegree (Nat.lt_pow_self (by decide))

/-- The non-climb orbit is periodic from time zero. -/
theorem twinStep_periodic_of_avoid (a : (ZMod 3)[X])
    (h : ∀ j, linearDigit 1 (twinCoordinate a) j ≠ 2) :
    ∃ N : ℕ, 0 < N ∧ twinStep^[N] (twinCoordinate a) = twinCoordinate a := by
  have heq : ∀ n, twinStep^[n] (twinCoordinate a) = (K 1)^[n] (twinCoordinate a) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, twinStep, ite_eq_right (show (((K 1)^[n] (twinCoordinate a)).coeff 0) ≠ 2 from h n),
        Function.iterate_succ_apply']
  refine ⟨3 ^ (a + 1).natDegree, by positivity, ?_⟩
  rw [heq]
  exact ternary_K_period (a + 1)

/-- Injectivity of the state coordinate used in the manuscript. -/
theorem twinCoordinate_injective : Function.Injective twinCoordinate := by
  intro a b h
  have h' := mul_left_cancel₀ (multiplier_ne_zero (1 : ZMod 3)) h
  exact add_right_cancel h'

/-- The periodic half of Theorem `twin`, for the actual polynomial map `S`. -/
theorem S_purely_periodic_of_avoid (a : (ZMod 3)[X])
    (h : ∀ j, linearDigit 1 (twinCoordinate a) j ≠ 2) :
    ∃ N : ℕ, 0 < N ∧ Collatz.F3Twin.S^[N] (Collatz.F3Twin.iota a) =
      Collatz.F3Twin.iota a := by
  obtain ⟨N, hN, he⟩ := twinStep_periodic_of_avoid a h
  rw [twinStep_iterate_coordinate] at he
  have hr := twinCoordinate_injective he
  exact ⟨6 * N, by omega, by rw [Collatz.F3Twin.S_iterate_six_mul_iota, hr]⟩

end DleenMath.NegativeHaarDrift
