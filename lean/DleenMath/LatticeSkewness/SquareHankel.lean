import DleenMath.LatticeSkewness.HankelDilation

/-!
# Corollary 5.1: square binary Hankel matrices with prescribed nullity

The word, clean block, Fourier nonvanishing, modular witness, zero
interlacing, and dilation are all constructed in the imported proofs.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- The explicit word used for deficit `d` at the odd prime `p`. -/
def squareHankelWord (d p : ℕ) [Fact p.Prime] : ℕ → ℤ :=
  dilateWord d (primeZeroInterlace p)

theorem squareHankelWord_binary (d p : ℕ) [Fact p.Prime] (k : ℕ) :
    squareHankelWord d p k = 0 ∨ squareHankelWord d p k = 1 := by
  unfold squareHankelWord dilateWord
  split
  · exact primeZeroInterlace_binary p _
  · exact Or.inl rfl

theorem squareHankelWord_nullity (d p : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hp : p ≠ 2) :
    Module.finrank ℚ ((hankelMatrix (d * (8 * p + 1)) (squareHankelWord d p)).map
      (Int.castRingHom ℚ)).mulVecLin.ker = d := by
  have hbase : Module.finrank ℚ
      (hankelMatrix (8 * p + 1) (fun k => (primeZeroInterlace p k : ℚ))).mulVecLin.ker = 1 := by
    have heq : hankelMatrix (8 * p + 1) (fun k => (primeZeroInterlace p k : ℚ)) =
        (primeBaseHankel p).map (Int.castRingHom ℚ) := by ext i j; rfl
    rw [heq]
    exact primeBaseHankel_nullity p hp
  have heq : (hankelMatrix (d * (8 * p + 1)) (squareHankelWord d p)).map (Int.castRingHom ℚ) =
      dilatedHankel d (8 * p + 1) (fun k => (primeZeroInterlace p k : ℚ)) := by
    ext i j
    simp only [hankelMatrix, squareHankelWord, dilatedHankel, dilateWord, Matrix.map_apply,
      Int.coe_castRingHom, Int.cast_ite, Int.cast_zero]
  rw [heq]
  have h := dilated_nullity (n := 8 * p + 1) (by omega : 0 < d) (fun k => (primeZeroInterlace p k : ℚ))
  rw [hbase, Nat.mul_one] at h
  exact h

theorem squareHankelWord_kernel_lower (d p : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hp : p ≠ 2)
    (B : Fin (d * (8 * p + 1)) → ℤ) (hB : B ≠ 0)
    (hker : ∀ i : Fin (d * (8 * p + 1)), ∑ j,
      squareHankelWord d p (i.val + j.val) * B j = 0) :
    (((p ^ (2 * p) - 1) / (p ^ 2 - 1) : ℕ) : ℤ) ≤ integerL1 B := by
  apply dilated_kernel_lower (by omega : 0 < d) (primeZeroInterlace p) _ _ B hker hB
  intro v hv hv₀
  exact primeBaseHankel_kernel_lower p hp v hv hv₀

/-- Corollary 5.1, with no matrix-existence, rank, spectral, congruence, or
kernel hypotheses supplied by the caller. -/
theorem square_hankel_sharpness (d p : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hp : p ≠ 2) :
    ∃ word : ℕ → ℤ, (∀ k, word k = 0 ∨ word k = 1) ∧
      Module.finrank ℚ ((hankelMatrix (d * (8 * p + 1)) word).map (Int.castRingHom ℚ)).mulVecLin.ker = d ∧
      ∀ B : Fin (d * (8 * p + 1)) → ℤ, B ≠ 0 →
        (∀ i : Fin (d * (8 * p + 1)), ∑ j, word (i.val + j.val) * B j = 0) →
          (((p ^ (2 * p) - 1) / (p ^ 2 - 1) : ℕ) : ℤ) ≤ integerL1 B :=
  ⟨squareHankelWord d p, squareHankelWord_binary d p, squareHankelWord_nullity d p hd hp,
    squareHankelWord_kernel_lower d p hd hp⟩

end

end DleenMath.LatticeSkewness
