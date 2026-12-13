import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# A fixed row operation for a marked pair

For X and Y with a joint right inverse, distinguish C = X from U = X - sY.
All constructions are over the coefficient ring. In the divided-difference
application, s = 2^d and Y contains the rows displaced by d.
-/

namespace MarkedRowDecoder

variable {K A H : Type*} [CommRing K] [Fintype H] [Fintype A] [DecidableEq A]

/-- The decoder acts on the column coordinate alone. -/
def decoder (s : K) (X : Matrix A H K) (L R : Matrix H A K) : Matrix H H K :=
  (s • L + R) * X

theorem outputs (s : K) (X Y : Matrix A H K) (L R : Matrix H A K)
    (xl : X * L = 1) (xr : X * R = 0) (yl : Y * L = 0) (yr : Y * R = 1) :
    (X - s • Y) * decoder s X L R = 0 ∧ X * decoder s X L R = s • X := by
  simp [decoder, Matrix.sub_mul, ← Matrix.mul_assoc, Matrix.mul_add,
    Matrix.mul_smul, Matrix.smul_mul, xl, xr, yl, yr]

omit [Fintype A] in
/-- Primitivity of X makes s an unavoidable divisor of the output multiplier. -/
theorem necessary [Nonempty A] (s b : K) (X Y : Matrix A H K) (L : Matrix H A K)
    (xl : X * L = 1) (D : Matrix H H K)
    (kill : (X - s • Y) * D = 0) (keep : X * D = b • X) : s ∣ b := by
  have h : b • X = s • (Y * D) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, keep] at kill
    exact sub_eq_zero.mp kill
  have hb := congrArg (fun Z : Matrix A H K => Z * L) h
  simp only [Matrix.smul_mul, xl] at hb
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨(Y * D * L) a a, ?_⟩
  simpa using congrArg (fun Z : Matrix A A K => Z a a) hb

theorem exact_ideal [Nonempty A] (s b : K) (X Y : Matrix A H K) (L R : Matrix H A K)
    (xl : X * L = 1) (xr : X * R = 0) (yl : Y * L = 0) (yr : Y * R = 1) :
    (∃ D : Matrix H H K, (X - s • Y) * D = 0 ∧ X * D = b • X) ↔ s ∣ b := by
  constructor
  · rintro ⟨D, kill, keep⟩
    exact necessary s b X Y L xl D kill keep
  · rintro ⟨c, rfl⟩
    obtain ⟨kill, keep⟩ := outputs s X Y L R xl xr yl yr
    refine ⟨c • decoder s X L R, ?_, ?_⟩
    · rw [Matrix.mul_smul, kill, smul_zero]
    · rw [Matrix.mul_smul, keep, smul_smul, mul_comm c s]

end MarkedRowDecoder
