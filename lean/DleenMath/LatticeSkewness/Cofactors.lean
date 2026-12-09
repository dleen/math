import DleenMath.LatticeSkewness.Determinant
import DleenMath.LatticeSkewness.Geometry

/-!
# Signed maximal minors

The cofactor construction in Lemma 2.1 for a fixed augmented square block.
The selection of such a block for every deficient-rank window matrix is separate.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators InnerProductSpace

noncomputable section

/-- Signed maximal minors of a matrix with one more column than rows. -/
def signedCofactors {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 2)) ℤ) :
    Fin (k + 2) → ℤ :=
  fun j => (-1) ^ j.val * (A.submatrix id j.succAbove).det

/-- The signed cofactor pairing is the augmented determinant. -/
theorem cofactor_pairing_eq_det {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 2)) ℤ) (z : Fin (k + 2) → ℤ) :
    (∑ j, signedCofactors A j * z j) = (Matrix.of (Fin.cons z A)).det := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hminor : (Matrix.of (Fin.cons z A)).submatrix Fin.succ j.succAbove =
      A.submatrix id j.succAbove := by ext i u; rfl
  rw [hminor]
  change (-1 : ℤ) ^ j.val * (A.submatrix id j.succAbove).det * z j =
    (-1 : ℤ) ^ j.val * z j * (A.submatrix id j.succAbove).det
  ring

/-- Every row annihilates the cofactor vector. -/
theorem cofactor_annihilates_rows {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 2)) ℤ) (i : Fin (k + 1)) :
    ∑ j, signedCofactors A j * A i j = 0 := by
  rw [cofactor_pairing_eq_det]
  apply Matrix.det_zero_of_row_eq (show (0 : Fin (k + 2)) ≠ i.succ by
    intro heq
    have hval := congrArg Fin.val heq
    change 0 = i.val + 1 at hval
    omega)
  ext j
  rfl

/-- The real row span of an integer matrix. -/
def integerRowSpace {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℤ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ (Set.range (fun i => intVector (A i)))

/-- Signed cofactors are integral relations on the entire row span. -/
theorem cofactor_mem_orthogonal {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 2)) ℤ) :
    intVector (signedCofactors A) ∈ (integerRowSpace A).orthogonal := by
  rw [(integerRowSpace A).mem_orthogonal']
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [inner_intVector, cofactor_annihilates_rows, Int.cast_zero]
  | zero => simp
  | add v w _ _ hv hw => simp [inner_add_right, hv, hw]
  | smul r v _ hv => simp [inner_smul_right, hv]

/-- The scaled square of each binary cofactor is bounded by Hadamard. -/
theorem signedCofactors_sq_bound {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 2)) ℤ)
    (hfirst : ∀ j, A 0 j = 1) (hbits : ∀ i j, A i j = 0 ∨ A i j = 1)
    (j : Fin (k + 2)) :
    ((2 : ℝ) ^ k * (signedCofactors A j : ℝ)) ^ 2 ≤ (k + 1 : ℝ) ^ (k + 1) := by
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun i u => (A i (j.succAbove u) : ℝ)
  have hb : ((2 : ℝ) ^ k * B.det) ^ 2 ≤ (k + 1 : ℝ) ^ (k + 1) :=
    binary_cofactor_sq_bound B
      (fun u => by simp [B, hfirst])
      (fun i u => by rcases hbits i (j.succAbove u) with h | h <;> simp [B, h])
  have hdet : ((A.submatrix id j.succAbove).det : ℝ) = B.det := by
    exact (Int.castRingHom ℝ).map_det _
  have hc : (signedCofactors A j : ℝ) = (-1 : ℝ) ^ j.val * B.det := by
    simp only [signedCofactors, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hdet]
  have hsign : ((-1 : ℝ) ^ j.val) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm j.val 2, pow_mul]
    norm_num
  rw [hc]
  calc
    _ = ((-1 : ℝ) ^ j.val) ^ 2 * ((2 : ℝ) ^ k * B.det) ^ 2 := by ring
    _ = ((2 : ℝ) ^ k * B.det) ^ 2 := by rw [hsign, one_mul]
    _ ≤ _ := hb

/-- The Euclidean cofactor norm estimate on `k+2` starts. -/
theorem signedCofactors_norm_bound {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 2)) ℤ)
    (hfirst : ∀ j, A 0 j = 1) (hbits : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ‖intVector (signedCofactors A)‖ ≤
      Real.sqrt ((k + 2 : ℝ) * (k + 1 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ k := by
  have hsum : ∑ j, ((2 : ℝ) ^ k * (signedCofactors A j : ℝ)) ^ 2 ≤
      (k + 2 : ℝ) * (k + 1 : ℝ) ^ (k + 1) := by
    calc
      _ ≤ ∑ _j : Fin (k + 2), (k + 1 : ℝ) ^ (k + 1) :=
        Finset.sum_le_sum fun j _ => signedCofactors_sq_bound A hfirst hbits j
      _ = _ := by simp
  have heq : ∑ j, ((2 : ℝ) ^ k * (signedCofactors A j : ℝ)) ^ 2 =
      ((2 : ℝ) ^ k * ‖intVector (signedCofactors A)‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [intVector, mul_pow]
  rw [heq] at hsum
  have hsqrt := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_sq (by positivity)] at hsqrt
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mpr (by nlinarith)

/-- The lower bound from Lemma 2.1 on a fixed nonsingular augmented block.
The denominator is written as a single square root of an integer power. -/
theorem cofactor_infEDist_lower {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 2)) ℤ)
    (hfirst : ∀ j, A 0 j = 1) (hbits : ∀ i j, A i j = 0 ∨ A i j = 1)
    (z : Fin (k + 2) → ℤ) (hz : (Matrix.of (Fin.cons z A)).det ≠ 0) :
    ENNReal.ofReal ((2 : ℝ) ^ k /
      Real.sqrt ((k + 2 : ℝ) * (k + 1 : ℝ) ^ (k + 1))) ≤
      Metric.infEDist (intVector z) (integerRowSpace A : Set _) := by
  have h := integer_separator_infEDist_lower (integerRowSpace A) (signedCofactors A) z
    (cofactor_mem_orthogonal A) (by rwa [cofactor_pairing_eq_det])
    (by positivity : 0 < Real.sqrt ((k + 2 : ℝ) * (k + 1 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ k)
    (signedCofactors_norm_bound A hfirst hbits)
  simpa only [one_div, inv_div] using h

end

end DleenMath.LatticeSkewness
