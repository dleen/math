import Mathlib

/-! The rational character-plane mechanism in Theorem `thm:labelled`(2).
This proves the stabilizer and orbit-size statements in the direct sum of
nontrivial cubic character planes.  The Kummer and Mordell--Weil identifications
of actual native points with these planes are not assumed to be already proved.
-/

namespace DleenMath.WeightedDivisionFlags

def cubicRotation (v : Fin 2 → ℚ) : Fin 2 → ℚ := ![-v 1, v 0 - v 1]

theorem cubicRotation_three (v : Fin 2 → ℚ) :
    cubicRotation (cubicRotation (cubicRotation v)) = v := by
  ext i
  fin_cases i <;> dsimp [cubicRotation] <;> ring

theorem cubicRotation_trace_zero (v : Fin 2 → ℚ) :
    v + cubicRotation v + cubicRotation (cubicRotation v) = 0 := by
  ext i
  fin_cases i <;> dsimp [cubicRotation, Matrix.vecHead, Matrix.vecTail] <;> ring

def cyclicRotate (k : Fin 3) (v : Fin 2 → ℚ) : Fin 2 → ℚ :=
  if k = 0 then v else if k = 1 then cubicRotation v else cubicRotation (cubicRotation v)

/-- Every nonzero vector in a nontrivial rational cubic plane has an orbit of size three. -/
theorem cyclicRotate_injective (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    Function.Injective (fun k : Fin 3 => cyclicRotate k v) := by
  intro a b he
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    norm_num [cyclicRotate, cubicRotation] at h₀ h₁
    exfalso
    apply hv
    funext i
    fin_cases i
    · change v 0 = 0
      linarith
    · change v 1 = 0
      linarith

/-- Independent plane rotations cannot cancel in a weighted ordinary point sum.
Every nonzero coefficient is retained; divisibility by three is irrelevant here. -/
theorem weighted_ordinary_orbit_injective {N : ℕ} (q : Fin N → Fin 2 → ℚ)
    (m : Fin N → ℚ) (hq : ∀ i, q i ≠ 0) (hm : ∀ i, m i ≠ 0) :
    Function.Injective (fun k : Fin N → Fin 3 => fun i => m i • cyclicRotate (k i) (q i)) := by
  intro a b he
  funext i
  apply cyclicRotate_injective (q i) (hq i)
  ext j
  have h := congrFun (congrFun he i) j
  change m i * cyclicRotate (a i) (q i) j = m i * cyclicRotate (b i) (q i) j at h
  exact mul_left_cancel₀ (hm i) h

/-- The exact `3^N` orbit count behind the ordinary-point degree contrast. -/
theorem weighted_ordinary_orbit_card {N : ℕ} (q : Fin N → Fin 2 → ℚ)
    (m : Fin N → ℚ) (hq : ∀ i, q i ≠ 0) (hm : ∀ i, m i ≠ 0) :
    Nat.card (Set.range (fun k : Fin N → Fin 3 => fun i => m i • cyclicRotate (k i) (q i))) =
      3 ^ N := by
  rw [Nat.card_range_of_injective (weighted_ordinary_orbit_injective q m hq hm)]
  simp [Nat.card_eq_fintype_card]

end DleenMath.WeightedDivisionFlags
