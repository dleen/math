import DleenMath.LatticeSkewness.Basic

/-!
# The binary cofactor determinant estimate

The determinant estimate inside Lemma 2.1. The squared formulation avoids
fractional powers and is equivalent to the manuscript's Hadamard estimate.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators Matrix

noncomputable section

private theorem prod_le_card_pow_of_sum_le {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i ≤ (k : ℝ) * k) :
    ∏ i, a i ≤ (k : ℝ) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin k => (1 : ℝ)) a
    (by intros; norm_num) (by simpa using hk') (by simpa using ha)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have havg : (∑ i, a i) / (k : ℝ) ≤ k := (div_le_iff₀ hk').mpr hsum
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg (by simpa using ha)) _)
    (h.trans havg) hk'.le
  rw [← Real.rpow_mul (Finset.prod_nonneg (by simpa using ha)),
    inv_mul_cancel₀ hk'.ne', Real.rpow_one, Real.rpow_natCast] at hp
  exact hp

/-- Hadamard's squared bound for a square matrix with entries of absolute value
at most one, obtained from the nonnegative Gram spectrum and AM--GM. -/
theorem det_sq_le_card_pow {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : ∀ i j, (A i j) ^ 2 ≤ 1) :
    A.det ^ 2 ≤ (k : ℝ) ^ k := by
  have hG := Matrix.posSemidef_conjTranspose_mul_self A
  have htrace : (Aᴴ * A).trace ≤ (k : ℝ) * k := by
    calc
      (Aᴴ * A).trace = ∑ i, ∑ j, (A j i) ^ 2 := by
        simp [Matrix.trace, Matrix.mul_apply, pow_two]
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, (1 : ℝ) := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hA j i
      _ = (k : ℝ) * k := by simp
  have hsum : ∑ i, hG.isHermitian.eigenvalues i ≤ (k : ℝ) * k := by
    simpa only [hG.isHermitian.trace_eq_sum_eigenvalues, RCLike.ofReal_real_eq_id,
      id_eq] using htrace
  have hprod := prod_le_card_pow_of_sum_le hk hG.isHermitian.eigenvalues
    hG.eigenvalues_nonneg hsum
  calc
    A.det ^ 2 = (Aᴴ * A).det := by simp [Matrix.det_mul, pow_two]
    _ = ∏ i, hG.isHermitian.eigenvalues i := by
      simpa using hG.isHermitian.det_eq_prod_eigenvalues
    _ ≤ _ := hprod

/-- The binary normalization of a matrix whose first row is constant one. -/
def signNormalize {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  fun i j => if i = 0 then A i j else 2 * A i j - A 0 j

/-- Each nonconstant row costs exactly a factor of two in the determinant. -/
theorem det_signNormalize {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    (signNormalize A).det = (2 : ℝ) ^ k * A.det := by
  let D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun i j => (if i = 0 then 1 else 2) * A i j
  have heq : (signNormalize A).det = D.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = 0 then 0 else -1) 0 (by simp)
    intro i j
    by_cases hi : i = 0
    all_goals simp [signNormalize, D, hi, sub_eq_add_neg]
  rw [heq]
  have hD := Matrix.det_mul_column (fun i : Fin (k + 1) => if i = 0 then (1 : ℝ) else 2) A
  have hprod : (∏ i : Fin (k + 1), if i = 0 then (1 : ℝ) else 2) = 2 ^ k := by
    rw [Fin.prod_univ_succ]
    simp
  have hmatrix : Matrix.of (fun i j : Fin (k + 1) =>
      (if i = 0 then (1 : ℝ) else 2) * A i j) = D := by ext i j; rfl
  rwa [hmatrix, hprod] at hD

/-- The determinant estimate used for every binary cofactor in Lemma 2.1. -/
theorem binary_cofactor_sq_bound {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hfirst : ∀ j, A 0 j = 1) (hbits : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ((2 : ℝ) ^ k * A.det) ^ 2 ≤ (k + 1 : ℝ) ^ (k + 1) := by
  have hs : ∀ i j, (signNormalize A i j) ^ 2 ≤ 1 := by
    intro i j
    by_cases hi : i = 0
    · simp [signNormalize, hi, hfirst]
    · rcases hbits i j with h | h <;> norm_num [signNormalize, hi, hfirst, h]
  have h := det_sq_le_card_pow (by omega) (signNormalize A) hs
  rw [det_signNormalize] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

end

end DleenMath.LatticeSkewness
