import DleenMath.NegativeHaarDrift.Drift
import DleenMath.NegativeHaarDrift.Completion

/-! # Drift from the actual polynomial multipliers on complete residue classes -/
namespace DleenMath.NegativeHaarDrift.Completion
open Polynomial
open scoped Classical
variable {k : Type*} [Field k]

noncomputable def polynomialMultiplier (b p : ℕ) (r : Fin b → k) : k[X] :=
  if r = 0 ∨ r = oneResidue b then 1 + X ^ (b * p) else 1

theorem residue_zero_ne_one {b : ℕ} (hb : 0 < b) : (0 : Fin b → k) ≠ oneResidue b := by
  intro he
  have hh := congrFun he ⟨0, hb⟩
  simpa [oneResidue, head] using hh

theorem polynomialMultiplier_degree {b p : ℕ} (hb : 0 < b) (hp : 0 < p) (r : Fin b → k) :
    (polynomialMultiplier b p r).natDegree = if r = 0 ∨ r = oneResidue b then b * p else 0 := by
  have hd : (1 + X ^ (b * p) : k[X]).natDegree = b * p := by
    rw [natDegree_add_eq_right_of_natDegree_lt (by simpa using Nat.mul_pos hb hp), natDegree_X_pow]
  unfold polynomialMultiplier
  split_ifs <;> simp [hd]

/-- Equation `exact-drift`, using the degrees of the actual multipliers,
not merely an assigned numerical degree function. -/
theorem exact_haar_drift [Fintype k] {b p : ℕ} (hb : 0 < b) (hp : 0 < p) :
    haarDrift b (fun r : Fin b → k => (polynomialMultiplier b p r).natDegree) =
      (b : ℝ) * (2 * p / (Fintype.card k) ^ b - 1) := by
  simp_rw [polynomialMultiplier_degree hb hp]
  simpa using two_branch_drift (0 : Fin b → k) (oneResidue b) (residue_zero_ne_one hb) b p

end DleenMath.NegativeHaarDrift.Completion
