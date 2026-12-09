import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib

/-!
# The exact Hilbert-space energy step in the N04 uniqueness proof

The literal raw kernel averages two Haar-preserving Koopman operators. A
high-level translation fixes the first branch term and negates the second.
This file proves the resulting orthogonality and exact energy halving, and
its geometric iteration. It proves the functional-analytic inference itself;
identifying the operators and translation on the actual raw L2 space remains
a separate obligation, rather than an axiom or an implicit premise.
-/

namespace Collatz.N04.HaarEnergy

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A common isometry with opposite eigen-signs makes the two vectors orthogonal. -/
theorem inner_eq_zero_of_fixed_neg (T : E →ₗᵢ[ℂ] E) (x y : E)
    (hx : T x = x) (hy : T y = -y) : ⟪x, y⟫_ℂ = 0 := by
  have h : ⟪x, y⟫_ℂ = -⟪x, y⟫_ℂ := by
    calc
      ⟪x, y⟫_ℂ = ⟪T x, T y⟫_ℂ := (T.inner_map_map x y).symm
      _ = -⟪x, y⟫_ℂ := by rw [hx, hy, inner_neg_right]
  have htwo : (2 : ℂ) * ⟪x, y⟫_ℂ = 0 := by linear_combination h
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- The fair average of the two branch isometries; no surjectivity is needed. -/
noncomputable def average (U₀ U₁ : E →ₗᵢ[ℂ] E) (v : E) : E :=
  (1 / 2 : ℂ) • (U₀ v + U₁ v)

/-- Exact halving, rather than a qualitative contraction estimate. -/
theorem average_energy_eq_half (U₀ U₁ T : E →ₗᵢ[ℂ] E) (v : E)
    (h₀ : T (U₀ v) = U₀ v) (h₁ : T (U₁ v) = -(U₁ v)) :
    ‖average U₀ U₁ v‖ ^ 2 = ‖v‖ ^ 2 / 2 := by
  have horth := inner_eq_zero_of_fixed_neg T (U₀ v) (U₁ v) h₀ h₁
  have hsum : ‖U₀ v + U₁ v‖ ^ 2 = ‖U₀ v‖ ^ 2 + ‖U₁ v‖ ^ 2 := by
    simpa only [pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (U₀ v) (U₁ v) horth
  have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [average, norm_smul, hnorm, mul_pow, hsum, U₀.norm_map, U₁.norm_map]
  ring

/-- An exact eventual energy recurrence gives an exact geometric tail. -/
theorem energy_geometric_of_halving (e : ℕ → ℝ) (n₀ : ℕ)
    (he : ∀ n, n₀ ≤ n → e (n + 1) = e n / 2) (m : ℕ) :
    e (n₀ + m) = (1 / 2 : ℝ) ^ m * e n₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.add_succ, he (n₀ + m) (by omega), ih, pow_succ]
      ring

/-- The complete high-bit application: each step may have its own translation. -/
theorem iterate_energy_geometric (U₀ U₁ : E →ₗᵢ[ℂ] E) (v : E) (n₀ : ℕ)
    (htranslation : ∀ n, n₀ ≤ n → ∃ T : E →ₗᵢ[ℂ] E,
      T (U₀ ((average U₀ U₁)^[n] v)) = U₀ ((average U₀ U₁)^[n] v) ∧
      T (U₁ ((average U₀ U₁)^[n] v)) = -(U₁ ((average U₀ U₁)^[n] v)))
    (m : ℕ) :
    ‖(average U₀ U₁)^[n₀ + m] v‖ ^ 2 =
      (1 / 2 : ℝ) ^ m * ‖(average U₀ U₁)^[n₀] v‖ ^ 2 := by
  refine energy_geometric_of_halving
    (fun n => ‖(average U₀ U₁)^[n] v‖ ^ 2) n₀ ?_ m
  intro n hn
  obtain ⟨T, h₀, h₁⟩ := htranslation n hn
  rw [Function.iterate_succ_apply']
  exact average_energy_eq_half U₀ U₁ T _ h₀ h₁

end Collatz.N04.HaarEnergy
