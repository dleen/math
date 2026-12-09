import DleenMath.LatticeSkewness.Basic

/-!
# The integral-kernel congruence argument

The first paragraph in the proof of Corollary 5.1: a modular row syndrome,
together with injectivity after deleting one column, forces a large integer
kernel vector. Construction of the binary Hankel matrices is not assumed here.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

variable {m n : ℕ}

/-- The manuscript's integer `ℓ¹` norm. -/
def integerL1 (v : Fin n → ℤ) : ℤ := ∑ j, |v j|

/-- A modular row syndrome forces divisibility of the distinguished coordinate. -/
theorem kernel_coordinate_dvd (A : Matrix (Fin m) (Fin n) ℤ) (j₀ : Fin n)
    (M : ℕ) (g : Fin m → ℤ)
    (hsyndrome : ∀ j, ∑ i, (g i : ZMod M) * (A i j : ZMod M) =
      if j = j₀ then -1 else 0)
    (v : Fin n → ℤ) (hv : ∀ i, ∑ j, A i j * v j = 0) :
    (M : ℤ) ∣ v j₀ := by
  have hzero : (∑ i, (g i : ZMod M) * ∑ j, (A i j : ZMod M) * (v j : ZMod M)) = 0 := by
    have hcast (i : Fin m) : ∑ j, (A i j : ZMod M) * (v j : ZMod M) = 0 := by
      have h := congrArg (fun x : ℤ => (x : ZMod M)) (hv i)
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using h
    simp_rw [hcast, mul_zero, Finset.sum_const_zero]
  have hreorder : (∑ i, (g i : ZMod M) * ∑ j, (A i j : ZMod M) * (v j : ZMod M)) =
      ∑ j, (∑ i, (g i : ZMod M) * (A i j : ZMod M)) * (v j : ZMod M) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hreorder] at hzero
  simp_rw [hsyndrome] at hzero
  have hcoord : (v j₀ : ZMod M) = 0 := by
    simpa using hzero
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v j₀) M).mp hcoord

/-- The kernel lower bound extracted from the congruence in Corollary 5.1.
The injectivity hypothesis states exactly that a kernel vector vanishing in
the distinguished coordinate is zero. -/
theorem integer_kernel_l1_lower (A : Matrix (Fin m) (Fin n) ℤ) (j₀ : Fin n)
    (M : ℕ) (g : Fin m → ℤ)
    (hsyndrome : ∀ j, ∑ i, (g i : ZMod M) * (A i j : ZMod M) =
      if j = j₀ then -1 else 0)
    (hinjective : ∀ v : Fin n → ℤ, (∀ i, ∑ j, A i j * v j = 0) → v j₀ = 0 → v = 0)
    (v : Fin n → ℤ) (hv : ∀ i, ∑ j, A i j * v j = 0) (hv₀ : v ≠ 0) :
    (M : ℤ) ≤ integerL1 v := by
  have hcoord : v j₀ ≠ 0 := fun heq => hv₀ (hinjective v hv heq)
  have hdvd := kernel_coordinate_dvd A j₀ M g hsyndrome v hv
  have hlarge := Int.le_abs_of_dvd hcoord hdvd
  have hterm : |v j₀| ≤ integerL1 v :=
    Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ j₀)
  exact hlarge.trans hterm

end

end DleenMath.LatticeSkewness
