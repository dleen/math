import Mathlib.Tactic

/-!
# Comparing two transported secants

These are finite algebraic steps of the separation argument.
The asymptotic valuation lemma and the application of the Subspace
Theorem are not asserted here.
-/

namespace MarkedSecants

/-- Both differences experience the same multiplier across a common label.
The additive contribution cancels before estimating either endpoint. -/
theorem transported {K : Type*} [Field K] (a b A B p q z : K)
    (ha : A = z * p) (hb : B = z * q) (hz : z ≠ 0) (hq : q ≠ 0)
    (h : b - a = z * (q - p)) :
    (b - a) / B = 1 - A / B := by
  rw [ha, hb, h]
  field_simp

/-- Isolate the two errors with the unknown real endpoint eliminated. -/
theorem eliminate {K : Type*} [CommRing K] (x y u v t : K) :
    x * (1 - v) - y * (1 - u) =
      (x - t * (1 - u)) * (1 - v) - (y - t * (1 - v)) * (1 - u) := by
  ring

/-- After dividing by the earlier secant the determinant is an odd unit
whenever the second discrepancy has strictly larger order at two. -/
theorem dyadic {K : Type*} [CommRing K] (red : K →+* ZMod 2)
    (u v r : K) (hu : red u = 0) (hv : red v = 0) (hr : red r = 0) :
    red ((1 - v) - r * (1 - u)) = 1 := by
  simp [hu, hv, hr]

/-- Independence of the translated replacement rows, by taking the first
active translate in a linear order increasing in the displacement. -/
theorem pivot {K I : Type*} [Field K] [LinearOrder I] [Fintype I]
    (A : I → I → K) (diag : ∀ i, A i i ≠ 0)
    (tri : ∀ i j, j < i → A i j = 0) :
    LinearIndependent K A := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter fun j => c j ≠ 0
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := s.min' hs
  have hj : j ∈ s := s.min'_mem hs
  have h := congrFun hc j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
  · exact mul_ne_zero (Finset.mem_filter.mp hj).2 (diag j) h
  · intro k _ hk
    by_cases h0 : c k = 0
    · rw [h0, zero_mul]
    have le : j ≤ k := s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    rw [tri k j (lt_of_le_of_ne le (Ne.symm hk)), mul_zero]

/-- Finite bookkeeping once the translated estimate on the primitive
cofactors of the two secants is supplied. All time arguments here have
been cast to the reals. -/
theorem two_breaks (μ i j m n D e₁ e₂ e₃ : ℝ)
    (lower : μ * (i+m) ≤ D + e₁)
    (upper : D ≤ (μ * i - m + e₂) + (μ * j - n + e₃)) :
    (1+μ) * (m+n) ≤ μ * (j+n) + e₁ + e₂ + e₃ := by
  linarith

end MarkedSecants
