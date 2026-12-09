import Langlands.JointHasse
import Langlands.JointShift

open MvPolynomial

namespace Langlands.JointHasse

variable {σ K : Type*} [Field K]

/-- The formal increment and an ordinary recentering commute. -/
theorem increment_shift (i : σ) (h : σ → K) (P : MvPolynomial σ K) :
    increment i (JointShift.shift h P) =
      (increment i P).map (JointShift.shift h).toRingHom := by
  classical
  have he : (increment i).comp (JointShift.shift h).toRingHom =
      (Polynomial.mapRingHom (JointShift.shift h).toRingHom).comp (increment i) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [increment, JointShift.shift]
    · intro j
      by_cases hj : j = i <;>
        simp [increment, JointShift.shift, hj, add_comm, add_left_comm]
  exact RingHom.congr_fun he P

/-- Coordinate Hasse derivatives commute with recentering all variables. -/
theorem hasse_shift (i : σ) (k : ℕ) (h : σ → K) (P : MvPolynomial σ K) :
    hasse i k (JointShift.shift h P) = JointShift.shift h (hasse i k P) := by
  calc
    hasse i k (JointShift.shift h P) = (increment i (JointShift.shift h P)).coeff k :=
      (coeff_increment i k _).symm
    _ = ((increment i P).map (JointShift.shift h).toRingHom).coeff k := by rw [increment_shift]
    _ = JointShift.shift h ((increment i P).coeff k) := by simp
    _ = JointShift.shift h (hasse i k P) := by rw [coeff_increment]

end Langlands.JointHasse
