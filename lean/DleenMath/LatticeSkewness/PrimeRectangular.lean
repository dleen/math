import DleenMath.LatticeSkewness.PrimeCyclicBlock
import DleenMath.LatticeSkewness.CyclicBits
import DleenMath.LatticeSkewness.Kernel

/-!
# The prime rectangular binary Hankel block

This supplies the nonsingular clean block and exact rational nullity used in
the first paragraph of Corollary 5.1.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- A clean square tail block makes the first kernel coordinate injective. -/
theorem rectangular_first_coordinate_injective {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (hclean : ((A.map (Int.castRingHom ℚ)).submatrix id Fin.succ).det ≠ 0)
    (v : Fin (n + 1) → ℤ) (hv : ∀ i, ∑ j, A i j * v j = 0) (hv₀ : v 0 = 0) : v = 0 := by
  let C := (A.map (Int.castRingHom ℚ)).submatrix id Fin.succ
  have hunit : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hclean)
  have htail : C.mulVec (fun j : Fin n => (v j.succ : ℚ)) = 0 := by
    funext i
    change (∑ j : Fin n, (A i j.succ : ℚ) * (v j.succ : ℚ)) = 0
    have h := hv i
    rw [Fin.sum_univ_succ, hv₀, mul_zero, zero_add] at h
    have hcast := congrArg (fun z : ℤ => (z : ℚ)) h
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using hcast
  have hz : (fun j : Fin n => (v j.succ : ℚ)) = 0 :=
    Matrix.mulVec_injective_of_isUnit hunit (by simpa using htail)
  funext j
  change v j = 0
  refine Fin.cases hv₀ (fun j => ?_) j
  have h := congrFun hz j
  change (v j.succ : ℚ) = 0 at h
  exact_mod_cast h

/-- The same clean block also fixes the exact rational nullity. -/
theorem rectangular_nullity_one {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (hclean : ((A.map (Int.castRingHom ℚ)).submatrix id Fin.succ).det ≠ 0) :
    Module.finrank ℚ (LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin) = 1 := by
  let B := A.map (Int.castRingHom ℚ)
  let C := B.submatrix id Fin.succ
  have hunit : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hclean)
  have hC : C.rank = n := by simpa using Matrix.rank_of_isUnit C hunit
  have hlower : n ≤ B.rank := by
    have h := Matrix.rank_submatrix_le B id Fin.succ
    change C.rank ≤ B.rank at h
    rwa [hC] at h
  have hupper : B.rank ≤ n := by simpa using B.rank_le_card_height
  have hrank : B.rank = n := Nat.le_antisymm hupper hlower
  have hdim := B.mulVecLin.finrank_range_add_finrank_ker
  have hdim' : B.rank + Module.finrank ℚ B.mulVecLin.ker = n + 1 := by
    simpa only [Matrix.rank, Module.finrank_pi, Module.finrank_self, Fintype.card_fin, Nat.mul_one] using hdim
  rw [hrank] at hdim'
  change Module.finrank ℚ B.mulVecLin.ker = 1
  omega

def primeFlippedBit (p : ℕ) [Fact p.Prime] (j : ℕ) : ℤ :=
  if j = 0 then 0 else primeCyclicBit p j

def primeRectangularBlock (p : ℕ) [Fact p.Prime] :
    Matrix (Fin (4 * p)) (Fin (4 * p + 1)) ℤ :=
  fun i j => primeFlippedBit p (i.val + j.val)

theorem primeFlippedBit_binary (p : ℕ) [Fact p.Prime] (j : ℕ) :
    primeFlippedBit p j = 0 ∨ primeFlippedBit p j = 1 := by
  by_cases hj : j = 0
  · simp [primeFlippedBit, hj]
  · simpa only [primeFlippedBit, ite_eq_right hj, primeCyclicBit] using
      primePairBit_binary p ((j : ZMod 4), (j : ZMod p))

theorem primeRectangularBlock_binary (p : ℕ) [Fact p.Prime] (i : Fin (4 * p)) (j : Fin (4 * p + 1)) :
    primeRectangularBlock p i j = 0 ∨ primeRectangularBlock p i j = 1 :=
  primeFlippedBit_binary p _

theorem primeRectangularBlock_clean (p : ℕ) [Fact p.Prime] :
    ((primeRectangularBlock p).map (Int.castRingHom ℚ)).submatrix id Fin.succ = primeCleanBlock p := by
  ext i j
  simp [primeRectangularBlock, primeFlippedBit, primeCleanBlock, Nat.add_assoc]

theorem primeRectangularBlock_nullity (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Module.finrank ℚ (LinearMap.ker ((primeRectangularBlock p).map (Int.castRingHom ℚ)).mulVecLin) = 1 := by
  apply rectangular_nullity_one
  rw [primeRectangularBlock_clean]
  exact primeCleanBlock_det_ne_zero p hp

theorem primeRectangularBlock_first_coordinate_injective (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (v : Fin (4 * p + 1) → ℤ) (hv : ∀ i, ∑ j, primeRectangularBlock p i j * v j = 0)
    (hv₀ : v 0 = 0) : v = 0 := by
  apply rectangular_first_coordinate_injective (primeRectangularBlock p) _ v hv hv₀
  rw [primeRectangularBlock_clean]
  exact primeCleanBlock_det_ne_zero p hp

end

end DleenMath.LatticeSkewness
