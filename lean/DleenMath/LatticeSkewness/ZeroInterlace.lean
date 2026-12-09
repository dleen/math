import DleenMath.LatticeSkewness.OffDiagonalKernel

/-!
# The square Hankel base case of Corollary 5.1
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

def evenOddEquiv (n : ℕ) : Fin (n + 1) ⊕ Fin n ≃ Fin (2 * n + 1) where
  toFun
    | Sum.inl j => ⟨2 * j.val, by omega⟩
    | Sum.inr i => ⟨2 * i.val + 1, by omega⟩
  invFun k := if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl j =>
      simp only [show (2 * j.val) % 2 = 0 by omega, dite_true]
      congr 1
      apply Fin.ext
      change 2 * j.val / 2 = j.val
      omega
    | inr i =>
      simp only [show (2 * i.val + 1) % 2 ≠ 0 by omega, dite_false]
      congr 1
      apply Fin.ext
      change (2 * i.val + 1) / 2 = i.val
      omega
  right_inv k := by
    dsimp only
    split_ifs <;> apply Fin.ext <;> dsimp only <;> omega

def primeParityEquiv (p : ℕ) : Fin (4 * p + 1) ⊕ Fin (4 * p) ≃ Fin (8 * p + 1) :=
  (evenOddEquiv (4 * p)).trans (finCongr (by omega))

def primeZeroInterlace (p : ℕ) [Fact p.Prime] (k : ℕ) : ℤ :=
  if k % 2 = 0 then 0 else primeFlippedBit p (k / 2)

def primeBaseHankel (p : ℕ) [Fact p.Prime] : Matrix (Fin (8 * p + 1)) (Fin (8 * p + 1)) ℤ :=
  fun i j => primeZeroInterlace p (i.val + j.val)

theorem primeZeroInterlace_binary (p : ℕ) [Fact p.Prime] (k : ℕ) :
    primeZeroInterlace p k = 0 ∨ primeZeroInterlace p k = 1 := by
  unfold primeZeroInterlace
  split
  · exact Or.inl rfl
  · exact primeFlippedBit_binary p _

theorem primeBaseHankel_reindex (p : ℕ) [Fact p.Prime] :
    (primeBaseHankel p).submatrix (primeParityEquiv p) (primeParityEquiv p) =
      offDiagonalMatrix (primeRectangularBlock p) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change primeZeroInterlace p (2 * i.val + 2 * j.val) = 0
      simp [primeZeroInterlace, show (2 * i.val + 2 * j.val) % 2 = 0 by omega]
    | inr j =>
      change primeZeroInterlace p (2 * i.val + (2 * j.val + 1)) = primeFlippedBit p (j.val + i.val)
      have hmod : (2 * i.val + (2 * j.val + 1)) % 2 ≠ 0 := by omega
      simp only [primeZeroInterlace, ite_eq_right hmod]
      congr 1
      omega
  | inr i =>
    cases j with
    | inl j =>
      change primeZeroInterlace p ((2 * i.val + 1) + 2 * j.val) = primeFlippedBit p (i.val + j.val)
      have hmod : ((2 * i.val + 1) + 2 * j.val) % 2 ≠ 0 := by omega
      simp only [primeZeroInterlace, ite_eq_right hmod]
      congr 1
      omega
    | inr j =>
      change primeZeroInterlace p ((2 * i.val + 1) + (2 * j.val + 1)) = 0
      simp [primeZeroInterlace, show ((2 * i.val + 1) + (2 * j.val + 1)) % 2 = 0 by omega]

theorem offDiagonal_map {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℤ) :
    (offDiagonalMatrix A).map (Int.castRingHom ℚ) = offDiagonalMatrix (A.map (Int.castRingHom ℚ)) := by
  ext i j
  cases i <;> cases j <;> simp [offDiagonalMatrix]

theorem nullity_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (B : Matrix κ κ ℚ) (e : ι ≃ κ) :
    Module.finrank ℚ (B.submatrix e e).mulVecLin.ker = Module.finrank ℚ B.mulVecLin.ker := by
  have h₁ := (B.submatrix e e).mulVecLin.finrank_range_add_finrank_ker
  have h₂ := B.mulVecLin.finrank_range_add_finrank_ker
  have hd₁ : (B.submatrix e e).rank + Module.finrank ℚ (B.submatrix e e).mulVecLin.ker = Fintype.card ι := by
    simpa only [Matrix.rank, Module.finrank_pi, Module.finrank_self, Nat.mul_one] using h₁
  have hd₂ : B.rank + Module.finrank ℚ B.mulVecLin.ker = Fintype.card κ := by
    simpa only [Matrix.rank, Module.finrank_pi, Module.finrank_self, Nat.mul_one] using h₂
  rw [Matrix.rank_submatrix B e e, Fintype.card_congr e] at hd₁
  omega

theorem primeBaseHankel_nullity (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Module.finrank ℚ ((primeBaseHankel p).map (Int.castRingHom ℚ)).mulVecLin.ker = 1 := by
  have hclean : (((primeRectangularBlock p).map (Int.castRingHom ℚ)).submatrix id Fin.succ).det ≠ 0 := by
    rw [primeRectangularBlock_clean]
    exact primeCleanBlock_det_ne_zero p hp
  have hdim := offDiagonal_nullity_one (primeRectangularBlock p) hclean
  have heq : ((primeBaseHankel p).map (Int.castRingHom ℚ)).submatrix
      (primeParityEquiv p) (primeParityEquiv p) =
        offDiagonalMatrix ((primeRectangularBlock p).map (Int.castRingHom ℚ)) := by
    change ((primeBaseHankel p).submatrix (primeParityEquiv p) (primeParityEquiv p)).map (Int.castRingHom ℚ) = _
    rw [primeBaseHankel_reindex, offDiagonal_map]
  have h := nullity_submatrix_equiv ((primeBaseHankel p).map (Int.castRingHom ℚ)) (primeParityEquiv p)
  rw [heq] at h
  exact h.symm.trans hdim

theorem primeBaseHankel_kernel_lower (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (z : Fin (8 * p + 1) → ℤ)
    (hz : ∀ i, ∑ j, primeBaseHankel p i j * z j = 0) (hz₀ : z ≠ 0) :
    (((p ^ (2 * p) - 1) / (p ^ 2 - 1) : ℕ) : ℤ) ≤ integerL1 z := by
  let e := primeParityEquiv p
  have hclean : (((primeRectangularBlock p).map (Int.castRingHom ℚ)).submatrix id Fin.succ).det ≠ 0 := by
    rw [primeRectangularBlock_clean]
    exact primeCleanBlock_det_ne_zero p hp
  have hv : ∀ i, ∑ j, offDiagonalMatrix (primeRectangularBlock p) i j * z (e j) = 0 := by
    intro i
    rw [← primeBaseHankel_reindex]
    have hsum := Fintype.sum_equiv e
      (fun j => primeBaseHankel p (e i) (e j) * z (e j))
      (fun j => primeBaseHankel p (e i) j * z j) (fun _ => rfl)
    exact hsum.trans (hz (e i))
  have hv₀ : (fun j => z (e j)) ≠ 0 := by
    intro hzero
    apply hz₀
    funext j
    have h := congrFun hzero (e.symm j)
    simpa only [e.apply_symm_apply, Pi.zero_apply] using h
  have hbound := offDiagonal_integer_kernel_lower (primeRectangularBlock p) hclean _
    (primeRectangular_kernel_l1_lower_exact p hp) (fun j => z (e j)) hv hv₀
  have hsum := Fintype.sum_equiv e (fun j => |z (e j)|) (fun j => |z j|) (fun _ => rfl)
  exact hbound.trans_eq hsum

end

end DleenMath.LatticeSkewness
