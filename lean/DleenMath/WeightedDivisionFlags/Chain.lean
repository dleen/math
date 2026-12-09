import Mathlib

/-!
Algebra of Paper 17, Theorem 5.1 (`thm:chain`).  The classes here are arbitrary
linear functionals; the arithmetic identification of native Kummer classes with
these functionals is a separate input.  In particular no independence is needed
for the telescope or the vanishing of its boundary contraction.
-/

namespace DleenMath.WeightedDivisionFlags

open scoped BigOperators

section Chain

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The determinant wedge, as an actual bilinear form on `V`. -/
def wedge (a b : V →ₗ[K] K) : LinearMap.BilinForm K V where
  toFun u :=
    { toFun := fun v => a u * b v - a v * b u
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp; ring

@[simp] theorem wedge_apply (a b : V →ₗ[K] K) (u v : V) :
    wedge a b u v = a u * b v - a v * b u := rfl

theorem wedge_self (a : V →ₗ[K] K) : wedge a a = 0 := by
  ext u v
  simp [mul_comm]

theorem wedge_skew (a b : V →ₗ[K] K) : wedge a b = -wedge b a := by
  ext u v
  simp
  ring

theorem wedge_add_left (a b c : V →ₗ[K] K) :
    wedge (a + b) c = wedge a c + wedge b c := by
  ext u v
  simp
  ring

theorem wedge_add_right (a b c : V →ₗ[K] K) :
    wedge a (b + c) = wedge a b + wedge a c := by
  ext u v
  simp
  ring

/-- The principal and auxiliary classes in state coordinates. -/
def principal (x : ℕ → V →ₗ[K] K) (i : ℕ) := x i + x (i + 1) + x (i + 2)
def auxiliary (x : ℕ → V →ₗ[K] K) (i : ℕ) := x i + x (i + 2)
def edge (x : ℕ → V →ₗ[K] K) (i : ℕ) := wedge (x i) (x (i + 1))
def flagForm (x : ℕ → V →ₗ[K] K) (i : ℕ) := wedge (principal x i) (auxiliary x i)

theorem principal_sub_auxiliary (x : ℕ → V →ₗ[K] K) (i : ℕ) :
    principal x i - auxiliary x i = x (i + 1) := by
  simp only [principal, auxiliary]
  abel

/-- Paper 17, Theorem `thm:chain`(2), with indices shifted by one. -/
theorem flagForm_eq_edge_difference (x : ℕ → V →ₗ[K] K) (i : ℕ) :
    flagForm x i = edge x (i + 1) - edge x i := by
  ext u v
  simp [flagForm, principal, auxiliary, edge]
  ring

/-- Paper 17, Theorem `thm:chain`(3): the full consecutive block telescope. -/
theorem chain_telescope (x : ℕ → V →ₗ[K] K) (a N : ℕ) :
    ∑ i ∈ Finset.range N, flagForm x (a + i) = edge x (a + N) - edge x a := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    exact (sub_self (edge x a)).symm
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, flagForm_eq_edge_difference]
    simp only [Nat.add_assoc]
    abel

/-- Contraction of a two-term boundary form. -/
theorem boundary_contraction (x : ℕ → V →ₗ[K] K) (a N : ℕ) (u v : V) :
    (∑ i ∈ Finset.range N, flagForm x (a + i)) u v =
      x (a + N) u * x (a + N + 1) v - x (a + N) v * x (a + N + 1) u -
      (x a u * x (a + 1) v - x a v * x (a + 1) u) := by
  rw [chain_telescope]
  rfl

theorem interior_contraction_vanishes (x : ℕ → V →ₗ[K] K) (a N : ℕ) (u : V)
    (h₀ : x a u = 0) (h₁ : x (a + 1) u = 0)
    (h₂ : x (a + N) u = 0) (h₃ : x (a + N + 1) u = 0) :
    (∑ i ∈ Finset.range N, flagForm x (a + i)) u = 0 := by
  apply LinearMap.ext
  intro v
  rw [boundary_contraction]
  simp [h₀, h₁, h₂, h₃]

/-- The image of boundary contraction is in the span of four boundary classes. -/
theorem boundary_contraction_mem_span (x : ℕ → V →ₗ[K] K) (a N : ℕ) (u : V) :
    (∑ i ∈ Finset.range N, flagForm x (a + i)) u ∈
      Submodule.span K {x a, x (a + 1), x (a + N), x (a + N + 1)} := by
  have he : (∑ i ∈ Finset.range N, flagForm x (a + i)) u =
      x (a + N) u • x (a + N + 1) - x (a + N + 1) u • x (a + N) -
      (x a u • x (a + 1) - x (a + 1) u • x a) := by
    apply LinearMap.ext
    intro v
    rw [boundary_contraction]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [he]
  apply Submodule.sub_mem
  · apply Submodule.sub_mem <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply Submodule.sub_mem <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- The rank-four assertion is about the rank of the contraction map. -/
theorem boundary_rank_le_four (x : ℕ → V →ₗ[K] K) (a N : ℕ) :
    Module.finrank K (LinearMap.range (∑ i ∈ Finset.range N, flagForm x (a + i))) ≤ 4 := by
  classical
  let S : Finset (V →ₗ[K] K) := {x a, x (a + 1), x (a + N), x (a + N + 1)}
  have hle : LinearMap.range (∑ i ∈ Finset.range N, flagForm x (a + i)) ≤
      Submodule.span K (S : Set (V →ₗ[K] K)) := by
    rintro _ ⟨u, rfl⟩
    simpa [S] using boundary_contraction_mem_span x a N u
  have hdim : Module.finrank K (Submodule.span K (S : Set (V →ₗ[K] K))) ≤ S.card := by
    simpa using (finrank_span_le_card (R := K) (S : Set (V →ₗ[K] K)))
  have hcard : S.card ≤ 4 := by
    dsimp [S]
    exact (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le (x (a + 1)) {x (a + N), x (a + N + 1)}
      have := Finset.card_insert_le (x (a + N)) {x (a + N + 1)}
      simp only [Finset.card_singleton] at *
      omega)
  exact (Submodule.finrank_mono hle).trans (hdim.trans hcard)

/-- Finite summation by parts, used for every binary record mask. -/
theorem mask_summation_by_parts {A : Type*} [AddCommGroup A] [Module K A]
    (l : ℕ → K) (β : ℕ → A) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), l i • (β (i + 1) - β i) =
      l N • β (N + 1) - l 0 • β 0 +
      ∑ i ∈ Finset.range N, (l i - l (i + 1)) • β (i + 1) := by
  induction N with
  | zero => simp [smul_sub]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [smul_sub, sub_smul]
    abel

/-- The flags recover the two endpoints as soon as at least two flags are present. -/
theorem recover_boundary_classes (x : ℕ → V →ₗ[K] K) (N : ℕ) (hN : 2 ≤ N) :
    auxiliary x 0 - (principal x 1 - auxiliary x 1) = x 0 ∧
    auxiliary x (N - 1) - (principal x (N - 2) - auxiliary x (N - 2)) = x (N + 1) := by
  rw [principal_sub_auxiliary, principal_sub_auxiliary]
  simp only [auxiliary]
  have h₁ : N - 1 + 2 = N + 1 := by omega
  have h₂ : N - 2 + 1 = N - 1 := by omega
  rw [h₁, h₂]
  constructor <;> abel

end Chain

end DleenMath.WeightedDivisionFlags
