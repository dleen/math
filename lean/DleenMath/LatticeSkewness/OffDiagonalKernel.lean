import DleenMath.LatticeSkewness.PrimeModulus

/-!
# Zero interlacing as an off-diagonal matrix

The kernel decomposition is explicit, and applies to the rectangular Hankel
block once its clean tail is nonsingular.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

def offDiagonalMatrix {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin (n + 1)) R) :
    Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) R :=
  Matrix.fromBlocks 0 A.transpose A 0

theorem offDiagonal_mulVec_inl {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin (n + 1)) R) (z : Fin (n + 1) ⊕ Fin n → R) (j : Fin (n + 1)) :
    (offDiagonalMatrix A).mulVec z (Sum.inl j) = A.transpose.mulVec (fun i => z (Sum.inr i)) j := by
  change (∑ k, offDiagonalMatrix A (Sum.inl j) k * z k) = ∑ i, A i j * z (Sum.inr i)
  rw [Fintype.sum_sum_type]
  simp [offDiagonalMatrix]

theorem offDiagonal_mulVec_inr {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin (n + 1)) R) (z : Fin (n + 1) ⊕ Fin n → R) (i : Fin n) :
    (offDiagonalMatrix A).mulVec z (Sum.inr i) = A.mulVec (fun j => z (Sum.inl j)) i := by
  change (∑ k, offDiagonalMatrix A (Sum.inr i) k * z k) = ∑ j, A i j * z (Sum.inl j)
  rw [Fintype.sum_sum_type]
  simp [offDiagonalMatrix]

def offDiagonalKernelEquiv {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℚ) :
    (offDiagonalMatrix A).mulVecLin.ker ≃ₗ[ℚ] A.mulVecLin.ker × A.transpose.mulVecLin.ker where
  toFun z :=
    (⟨fun j => z.val (Sum.inl j), by
        funext i
        have h := congrFun z.property (Sum.inr i)
        change (offDiagonalMatrix A).mulVec z.val (Sum.inr i) = 0 at h
        rw [offDiagonal_mulVec_inr] at h
        exact h⟩,
     ⟨fun i => z.val (Sum.inr i), by
        funext j
        have h := congrFun z.property (Sum.inl j)
        change (offDiagonalMatrix A).mulVec z.val (Sum.inl j) = 0 at h
        rw [offDiagonal_mulVec_inl] at h
        exact h⟩)
  invFun z := ⟨Sum.elim z.1.val z.2.val, by
    funext i
    cases i with
    | inl j =>
      change (offDiagonalMatrix A).mulVec (Sum.elim z.1.val z.2.val) (Sum.inl j) = 0
      rw [offDiagonal_mulVec_inl]
      exact congrFun z.2.property j
    | inr i =>
      change (offDiagonalMatrix A).mulVec (Sum.elim z.1.val z.2.val) (Sum.inr i) = 0
      rw [offDiagonal_mulVec_inr]
      exact congrFun z.1.property i⟩
  left_inv z := by ext i; cases i <;> rfl
  right_inv z := by rcases z with ⟨a, b⟩; rfl
  map_add' z w := by ext i <;> rfl
  map_smul' r z := by ext i <;> rfl

theorem rectangular_transpose_ker_eq_bot {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (hclean : ((A.map (Int.castRingHom ℚ)).submatrix id Fin.succ).det ≠ 0) :
    (A.map (Int.castRingHom ℚ)).transpose.mulVecLin.ker = ⊥ := by
  let C := (A.map (Int.castRingHom ℚ)).submatrix id Fin.succ
  have hunit : IsUnit C.transpose := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hclean))
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro v hv
  have hCv : C.transpose.mulVec v = 0 := by
    funext j
    exact congrFun hv j.succ
  exact Matrix.mulVec_injective_of_isUnit hunit (by simpa using hCv)

theorem offDiagonal_nullity_one {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (hclean : ((A.map (Int.castRingHom ℚ)).submatrix id Fin.succ).det ≠ 0) :
    Module.finrank ℚ (offDiagonalMatrix (A.map (Int.castRingHom ℚ))).mulVecLin.ker = 1 := by
  have hdim := (offDiagonalKernelEquiv (A.map (Int.castRingHom ℚ))).finrank_eq
  rw [Module.finrank_prod, rectangular_nullity_one A hclean] at hdim
  have hAt := rectangular_transpose_ker_eq_bot A hclean
  rw [hAt, finrank_bot, add_zero] at hdim
  exact hdim

/-- The lower bound on integer kernels survives zero interlacing. -/
theorem offDiagonal_integer_kernel_lower {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (hclean : ((A.map (Int.castRingHom ℚ)).submatrix id Fin.succ).det ≠ 0)
    (M : ℤ)
    (hbound : ∀ v : Fin (n + 1) → ℤ, (∀ i, ∑ j, A i j * v j = 0) → v ≠ 0 → M ≤ integerL1 v)
    (z : Fin (n + 1) ⊕ Fin n → ℤ)
    (hz : ∀ i, ∑ j, offDiagonalMatrix A i j * z j = 0) (hz₀ : z ≠ 0) :
    M ≤ ∑ j, |z j| := by
  have hwQ : (A.map (Int.castRingHom ℚ)).transpose.mulVec
      (fun i : Fin n => (z (Sum.inr i) : ℚ)) = 0 := by
    funext j
    have h := hz (Sum.inl j)
    change (offDiagonalMatrix A).mulVec z (Sum.inl j) = 0 at h
    rw [offDiagonal_mulVec_inl] at h
    have hInt : ∑ i : Fin n, A i j * z (Sum.inr i) = 0 := by
      exact h
    change (∑ i : Fin n, (A i j : ℚ) * (z (Sum.inr i) : ℚ)) = 0
    exact_mod_cast hInt
  have hwzero : (fun i : Fin n => (z (Sum.inr i) : ℚ)) = 0 := by
    apply (LinearMap.ker_eq_bot.mp (rectangular_transpose_ker_eq_bot A hclean))
    change (A.map (Int.castRingHom ℚ)).transpose.mulVec (fun i => (z (Sum.inr i) : ℚ)) =
      (A.map (Int.castRingHom ℚ)).transpose.mulVec 0
    rw [Matrix.mulVec_zero]
    exact hwQ
  have hw (i : Fin n) : z (Sum.inr i) = 0 := by
    have h := congrFun hwzero i
    change (z (Sum.inr i) : ℚ) = 0 at h
    exact_mod_cast h
  have hv : ∀ i, ∑ j : Fin (n + 1), A i j * z (Sum.inl j) = 0 := by
    intro i
    have h := hz (Sum.inr i)
    change (offDiagonalMatrix A).mulVec z (Sum.inr i) = 0 at h
    rw [offDiagonal_mulVec_inr] at h
    exact h
  have hv₀ : (fun j : Fin (n + 1) => z (Sum.inl j)) ≠ 0 := by
    intro hzero
    apply hz₀
    funext j
    cases j with
    | inl j => exact congrFun hzero j
    | inr i => exact hw i
  have hlarge := hbound (fun j => z (Sum.inl j)) hv hv₀
  rw [Fintype.sum_sum_type]
  exact hlarge.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => abs_nonneg _)))

end

end DleenMath.LatticeSkewness
