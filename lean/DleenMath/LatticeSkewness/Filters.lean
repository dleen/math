import DleenMath.LatticeSkewness.Basic

/-!
# The geometric filter from a cyclic weighted congruence

This is the filter step after equation (4.3) of Paper 26. It is valid in
arbitrary commutative rings, so in particular in `ZMod M`.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ} [NeZero n]

/-- Cyclic shift of an ordinary sum. -/
theorem cyclic_sum_shift (h : ZMod n → R) (u : ZMod n) :
    ∑ j, h (u + j) = ∑ j, h j := by
  exact Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)

/-- The weighted zero-sum condition is preserved by every cyclic shift. -/
theorem cyclic_weighted_sum_shift (χ : AddChar (ZMod n) R) (h : ZMod n → R)
    (hh : ∑ j, χ j * h j = 0) (u : ZMod n) :
    ∑ j, χ j * h (u + j) = 0 := by
  have heq : ∑ j, χ j * h (u + j) = χ (-u) * ∑ k, χ k * h k := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ j, χ (-u) * (χ (u + j) * h (u + j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc, ← χ.map_add_eq_mul]
        simp
      _ = _ := Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)
  rw [heq, hh, mul_zero]

/-- Normalized geometric coefficients. The unit hypothesis is precisely what
allows division by `1 - ρ^(n-1)` over a composite modulus. -/
def cyclicFilter (χ : AddChar (ZMod n) R) (d : Rˣ) (i : ZMod n) : R :=
  (χ i - χ (-1)) * ↑d⁻¹

omit [NeZero n] in
theorem cyclicFilter_zero (χ : AddChar (ZMod n) R) (d : Rˣ)
    (hd : (d : R) = 1 - χ (-1)) : cyclicFilter χ d 0 = 1 := by
  simp only [cyclicFilter, χ.map_zero_eq_one]
  rw [← hd]
  simp

omit [NeZero n] in
theorem cyclicFilter_last (χ : AddChar (ZMod n) R) (d : Rˣ) :
    cyclicFilter χ d (-1) = 0 := by simp [cyclicFilter]

/-- The full-period geometric filter has constant output on every shift. -/
theorem cyclicFilter_constant (χ : AddChar (ZMod n) R) (d : Rˣ)
    (h : ZMod n → R) (hh : ∑ j, χ j * h j = 0) (u : ZMod n) :
    ∑ j, cyclicFilter χ d j * h (u + j) =
      -(χ (-1) * ↑d⁻¹ * ∑ j, h j) := by
  calc
    _ = ↑d⁻¹ * (∑ j, χ j * h (u + j)) -
        (χ (-1) * ↑d⁻¹) * (∑ j, h (u + j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, cyclicFilter]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [cyclic_weighted_sum_shift χ h hh u, cyclic_sum_shift h u]; ring

/-- Integer lifts with the required first and last coefficients, producing the
same constant congruence on all cyclic starts. -/
theorem exists_integer_cyclicFilter {M : ℕ} [NeZero M] (hn : 2 ≤ n)
    (χ : AddChar (ZMod n) (ZMod M)) (d : (ZMod M)ˣ)
    (hd : (d : ZMod M) = 1 - χ (-1)) (h : ZMod n → ℤ)
    (hh : ∑ j, χ j * (h j : ZMod M) = 0) :
    ∃ a : ZMod n → ℤ, a 0 = 1 ∧ a (-1) = 0 ∧
      ∃ c : ZMod M, ∀ u : ZMod n,
        ∑ j, (a j : ZMod M) * (h (u + j) : ZMod M) = c := by
  let a : ZMod n → ℤ := fun i => if i = 0 then 1 else (cyclicFilter χ d i).val
  have ha : ∀ i, (a i : ZMod M) = cyclicFilter χ d i := by
    intro i
    by_cases hi : i = 0
    · subst i
      simp [a, cyclicFilter_zero χ d hd]
    · simp [a, hi]
  have hlast : (-1 : ZMod n) ≠ 0 := by
    have hne : (1 : ZMod n) ≠ 0 := by
      intro heq
      have := ZMod.one_eq_zero_iff.mp heq
      omega
    exact neg_ne_zero.mpr hne
  refine ⟨a, by simp [a], ?_, -(χ (-1) * ↑d⁻¹ * ∑ j, (h j : ZMod M)), ?_⟩
  · simp [a, hlast, cyclicFilter_last]
  · intro u
    simp_rw [ha]
    exact cyclicFilter_constant χ d (fun j => (h j : ZMod M)) hh u

end

end DleenMath.LatticeSkewness
