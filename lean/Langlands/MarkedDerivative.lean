import Mathlib.Tactic

/-!
# Simultaneous interpolation and recovery of the marked derivative

Two coefficient lists act on the same shift. In the expression for the
normalization, the finite square where both are correct disappears. The
opposite square, where both may fail, cancels by commutation.
-/

namespace MarkedDerivative

variable {K : Type*} [CommRing K] {I J : Type*} [Fintype I] [Fintype J]

def readAt (x : I → ℕ) (p : I → K) (g : ℕ → K) (t : ℕ) : K :=
  ∑ i, p i * g (x i + t)

theorem commute (x : I → ℕ) (p : I → K) (y : J → ℕ) (q : J → K) (g : ℕ → K) :
    readAt x p (readAt y q g) 0 = readAt y q (readAt x p g) 0 := by
  simp only [readAt, add_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm (y j) (x i), mul_left_comm]

/-- Restrict a coefficient list to shifts strictly below the depth. -/
def early (m : ℕ) (x : I → ℕ) (p : I → K) (i : I) : K :=
  if x i < m then p i else 0

theorem read_sub (z : I → ℕ) (a b : I → K) (v : ℕ → K) :
    readAt z (a - b) v 0 = readAt z a v 0 - readAt z b v 0 := by
  simp only [readAt, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem boundary (m : ℕ) (x : I → ℕ) (p : I → K) (y : J → ℕ) (q : J → K)
    (g e : ℕ → K)
    (mark : readAt x p g 0 = 1)
    (detect : ∀ j < m, readAt x p e j = 0)
    (lift : ∀ i < m, readAt y q e i = g i) :
    1 = readAt x (p - early m x p) g 0
        - readAt x (p - early m x p) (readAt y (early m y q) e) 0
        + readAt y (q - early m y q) (readAt x (early m x p) e) 0 := by
  have hx : readAt x (early m x p) g 0 =
      readAt x (early m x p) (readAt y q e) 0 := by
    unfold readAt
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i < m
    · simpa only [add_zero, readAt] using
        congrArg (fun z => early m x p i * z) (lift (x i) hi).symm
    · simp [early, hi]
  have hy : readAt y (early m y q) (readAt x p e) 0 = 0 := by
    rw [readAt]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : y j < m
    · rw [add_zero, detect (y j) hj, mul_zero]
    · simp [early, hj]
  rw [read_sub, read_sub, read_sub, mark, hx, commute x p, hy,
    commute x (early m x p) y q, commute x (early m x p) y (early m y q)]
  ring

end MarkedDerivative
