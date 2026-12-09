import DleenMath.WeightedDivisionFlags.Chain

/-!
The coordinate path underlying Lemma `lem:common-iso` and Theorem `thm:labelled`.
Natural-number coordinates make all boundary tests explicit.  Results concern
the finite window `0,...,N+1`; no independence of actual arithmetic classes is
silently inferred from these universal-coordinate computations.
-/

namespace DleenMath.WeightedDivisionFlags

open scoped BigOperators

section Path

variable {K : Type*} [Field K]

def pathArea (v w : ℕ → K) (i : ℕ) : K := v i * w (i + 1) - w i * v (i + 1)

def pathFlag (v w : ℕ → K) (i : ℕ) : K :=
  v (i + 1) * (w i + w (i + 2)) - w (i + 1) * (v i + v (i + 2))

theorem pathFlag_eq_difference (v w : ℕ → K) (i : ℕ) :
    pathFlag v w i = pathArea v w (i + 1) - pathArea v w i := by
  simp only [pathFlag, pathArea]
  ring

theorem pathFlag_test_left (v : ℕ → K) (i : ℕ) :
    pathFlag v (Pi.single i 1) i = v (i + 1) := by
  simp [pathFlag]

theorem pathFlag_test_middle (v : ℕ → K) (i : ℕ) :
    pathFlag v (Pi.single (i + 1) 1) i = -(v i + v (i + 2)) := by
  simp [pathFlag]

/-- Paper 17, Lemma `lem:common-iso`, the common-radical assertion. -/
theorem path_common_radical {N : ℕ} (hN : 2 ≤ N) (v : ℕ → K)
    (hv : ∀ i < N, ∀ w : ℕ → K, pathFlag v w i = 0) :
    ∀ j < N + 2, v j = 0 := by
  have hmid (i : ℕ) (hi : i < N) : v (i + 1) = 0 := by
    simpa only [pathFlag_test_left] using hv i hi (Pi.single i 1)
  have hrec (i : ℕ) (hi : i < N) : v i + v (i + 2) = 0 := by
    simpa only [pathFlag_test_middle, neg_eq_zero] using hv i hi (Pi.single (i + 1) 1)
  have hv₀ : v 0 = 0 := by
    have := hrec 0 (by omega)
    have h₂ := hmid 1 (by omega)
    simpa only [Nat.zero_add, h₂, add_zero] using this
  have hvlast : v (N + 1) = 0 := by
    have he := hrec (N - 1) (by omega)
    have hm := hmid (N - 2) (by omega)
    rw [show N - 2 + 1 = N - 1 by omega] at hm
    simpa only [show N - 1 + 2 = N + 1 by omega, hm, zero_add] using he
  intro j hj
  by_cases hj₀ : j = 0
  · simpa [hj₀] using hv₀
  by_cases hjlast : j = N + 1
  · simpa [hjlast] using hvlast
  simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using hmid (j - 1) (by omega)

/-- Even-coordinate vectors are simultaneously isotropic for every flag. -/
theorem even_coordinates_isotropic (v w : ℕ → K)
    (hv : ∀ j, j % 2 = 1 → v j = 0) (hw : ∀ j, j % 2 = 1 → w j = 0) (i : ℕ) :
    pathFlag v w i = 0 := by
  by_cases hi : i % 2 = 0
  · have hodd : (i + 1) % 2 = 1 := by omega
    simp [pathFlag, hv (i + 1) hodd, hw (i + 1) hodd]
  · have hodd : i % 2 = 1 := by omega
    have hodd₂ : (i + 2) % 2 = 1 := by omega
    simp [pathFlag, hv i hodd, hw i hodd, hv (i + 2) hodd₂, hw (i + 2) hodd₂]

/-- The coefficient on an edge in a sum of flag forms is a consecutive difference. -/
theorem pathFlag_edge_test (c : ℕ → K) (N j : ℕ) (hj : j ≤ N) :
    (∑ i ∈ Finset.range N,
      c i * pathFlag (Pi.single j 1) (Pi.single (j + 1) 1) i) =
      (if 0 < j then c (j - 1) else 0) - (if j < N then c j else 0) := by
  have he (i : ℕ) : pathFlag (Pi.single j (1 : K)) (Pi.single (j + 1) 1) i =
      (if i + 1 = j then 1 else 0) - (if i = j then 1 else 0) := by
    simp only [pathFlag, Pi.single_apply]
    split_ifs <;> simp_all
    omega
  simp_rw [he, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  have hleft : (∑ i ∈ Finset.range N, if i + 1 = j then c i else 0) =
      if 0 < j then c (j - 1) else 0 := by
    by_cases hj₀ : 0 < j
    · rw [ite_eq_left hj₀, Finset.sum_eq_single (j - 1)]
      · simp [show j - 1 + 1 = j by omega]
      · intro b _ hbj
        exact ite_eq_right (by omega)
      · simp only [Finset.mem_range]
        omega
    · simp [show j = 0 by omega]
  rw [hleft]
  simp

/-- The `N` consecutive flag forms are linearly independent in universal coordinates. -/
theorem pathFlag_coefficients_zero (c : ℕ → K) (N : ℕ)
    (hc : ∀ v w : ℕ → K, ∑ i ∈ Finset.range N, c i * pathFlag v w i = 0) :
    ∀ i < N, c i = 0 := by
  intro i hi
  induction i with
  | zero =>
    have := hc (Pi.single 0 1) (Pi.single 1 1)
    rw [pathFlag_edge_test c N 0 (by omega)] at this
    simpa [show 0 < N by omega] using this
  | succ i ih =>
    have hprev := ih (by omega)
    have := hc (Pi.single (i + 1) 1) (Pi.single (i + 2) 1)
    rw [pathFlag_edge_test c N (i + 1) (by omega)] at this
    simpa [hi, hprev] using this

/-- A triple-consecutive principal-class relation has trivial coefficients. -/
theorem principal_coefficients_zero (c : ℕ → K) (N : ℕ)
    (hc : ∀ j < N + 2, (∑ i ∈ Finset.range N,
      c i * ((if j = i then 1 else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i + 2 then 1 else 0))) = 0) :
    ∀ i < N, c i = 0 := by
  have he (j : ℕ) (hj : j < N) :
      (∑ i ∈ Finset.range N,
        c i * ((if j = i then 1 else 0) + (if j = i + 1 then 1 else 0) +
          (if j = i + 2 then 1 else 0))) =
        c j + (if 1 ≤ j then c (j - 1) else 0) + (if 2 ≤ j then c (j - 2) else 0) := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    have hsum (r : ℕ) : (∑ i ∈ Finset.range N, if j = i + r then c i else 0) =
        if r ≤ j then c (j - r) else 0 := by
      by_cases hrj : r ≤ j
      · rw [ite_eq_left hrj, Finset.sum_eq_single (j - r)]
        · simp [Nat.sub_add_cancel hrj]
        · intro b _ hb
          exact ite_eq_right (by omega)
        · simp only [Finset.mem_range]
          omega
      · rw [ite_eq_right hrj]
        apply Finset.sum_eq_zero
        intro i _
        simp [show j ≠ i + r by omega]
    simpa using congrArg₂ (· + ·) (congrArg₂ (· + ·) (hsum 0) (hsum 1)) (hsum 2)
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have h := hc i (by omega)
    rw [he i hi] at h
    have h₁ : (if 1 ≤ i then c (i - 1) else 0) = 0 := by
      split_ifs with h₁
      · exact ih (i - 1) (by omega) (by omega)
      · rfl
    have h₂ : (if 2 ≤ i then c (i - 2) else 0) = 0 := by
      split_ifs with h₂
      · exact ih (i - 2) (by omega) (by omega)
      · rfl
    simpa [h₁, h₂] using h

end Path

end DleenMath.WeightedDivisionFlags
