import DleenMath.AlgebraicBaseComplexityUnconditional
import DiophantineApproximation.RationalPlaces
import DiophantineApproximation.PrimeProducts
import DiophantineApproximation.LinearFormSubspaces
import DiophantineApproximation.RepetitionSubspaces

/-!
# The integer-vector `S`-adic Subspace Theorem over `ℚ`

This file derives the integer-vector formulation of the `S`-adic Subspace Theorem over `ℚ`
(Schlickewei; in the form of Bilu, Theorem 2.3) from the proved projective theorem
`DleenMath.AlgebraicBaseComplexity.rawSchmidtSubspaceTheorem`.

The hypothesis uses the raw archimedean values of the forms, the raw `ℓ`-adic values
`padicNorm ℓ` of the forms at a finite set `S` of primes, and the sup norm of the possibly
nonprimitive integer vector. The passage to Paper 01's `schmidtProduct`/`mulHeight` uses
only that the height of an integer vector is at most both its sup norm and the product of
its local sup norms at `∞` and at `S`.

We also record the passage from a nonzero rational linear form to an integer relation.
-/

namespace DleenMath.SubspaceBilu

open Filter Height NumberField Module
open DleenMath.AlgebraicBaseComplexity

/-- **Integer-vector `S`-adic Subspace Theorem over `ℚ`.** Fix independent forms at `∞`
and at each prime of a finite set `S`. All nonzero integer vectors whose raw product of
local form values is below `‖x‖_∞ ^ (-ε)` lie in finitely many proper rational subspaces. -/
theorem integer_subspace_theorem {n : ℕ} (hn : 2 ≤ n) (S : Finset Nat.Primes)
    (Linf : Fin n → Dual ℚ (Fin n → ℚ)) (hLinf : LinearIndependent ℚ Linf)
    (Lfin : Nat.Primes → Fin n → Dual ℚ (Fin n → ℚ))
    (hLfin : ∀ l ∈ S, LinearIndependent ℚ (Lfin l)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (Fin n → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        (∏ i, |((Linf i (fun k => (x k : ℚ)) : ℚ) : ℝ)|) *
            ∏ l ∈ S, ∏ i, ((padicNorm (l : ℕ) (Lfin l i (fun k => (x k : ℚ))) : ℚ) : ℝ)
          < (⨆ i, |((x i : ℤ) : ℝ)|) ^ (-ε) →
        ∃ W ∈ T, (fun k => (x k : ℚ)) ∈ W := by
  classical
  let inv : FinitePlace ℚ → Nat.Primes := Function.invFun Rat.finitePlace
  have hinv : ∀ l, inv (Rat.finitePlace l) = l :=
    Function.leftInverse_invFun Rat.finitePlace_injective
  let Sp : Finset (ArithmeticPlace ℚ) :=
    Finset.disjSum {Rat.infinitePlace} (S.image Rat.finitePlace)
  let forms : ArithmeticPlace ℚ → Fin n → Dual ℚ (Fin n → ℚ) :=
    Sum.elim (fun _ => Linf) (fun v => Lfin (inv v))
  have hSinf : ∀ v : InfinitePlace ℚ, Sum.inl v ∈ Sp := fun v => by
    rw [Subsingleton.elim v Rat.infinitePlace]
    exact Finset.inl_mem_disjSum.mpr (Finset.mem_singleton_self _)
  have hforms : ∀ v ∈ Sp, LinearIndependent ℚ (forms v) := by
    rintro (v | v) hv
    · exact hLinf
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.inr_mem_disjSum.mp hv)
      change LinearIndependent ℚ (Lfin (inv (Rat.finitePlace l)))
      rw [hinv]
      exact hLfin l hl
  obtain ⟨T, hT, hcover⟩ :=
    (rawSchmidtSubspaceTheorem ℚ).cover n hn Sp hSinf forms hforms ε hε
  refine ⟨T, hT, fun x hx hlt => ?_⟩
  have hxq0 : (fun i => ((x i : ℤ) : ℚ)) ≠ 0 := by
    intro h
    apply hx
    funext k
    have := congrFun h k
    simpa using this
  refine hcover _ hxq0 ?_
  have hHpos : 0 < mulHeight (fun k => (x k : ℚ)) := mulHeight_pos _
  have hH1 : mulHeight (fun k => (x k : ℚ)) ≤ ⨆ i, |((x i : ℤ) : ℝ)| := by
    have := Rat.mulHeight_intCast_le_iSup Rat.infinitePlace hxq0
    simpa only [Rat.infinitePlace_apply, Rat.cast_abs, Rat.cast_intCast] using this
  have hH2 : mulHeight (fun k => (x k : ℚ)) ≤ (⨆ i, |((x i : ℤ) : ℝ)|) *
      ∏ l ∈ S, ⨆ i, ((padicNorm (l : ℕ) ((x i : ℤ) : ℚ) : ℚ) : ℝ) := by
    have := Rat.mulHeight_intCast_le_iSup_mul_prod S hxq0
    simpa only [Rat.infinitePlace_apply, Rat.cast_abs, Rat.cast_intCast,
      Rat.finitePlace_apply] using this
  have heq : schmidtProduct Sp forms (fun k => (x k : ℚ)) =
      ((∏ i, |((Linf i (fun k => (x k : ℚ)) : ℚ) : ℝ)|) *
          ∏ l ∈ S, ∏ i, ((padicNorm (l : ℕ) (Lfin l i (fun k => (x k : ℚ))) : ℚ) : ℝ)) /
        ((⨆ i, |((x i : ℤ) : ℝ)|) *
          ∏ l ∈ S, ⨆ i, ((padicNorm (l : ℕ) ((x i : ℤ) : ℚ) : ℚ) : ℝ)) ^ n := by
    unfold schmidtProduct
    rw [Finset.prod_disjSum, Finset.prod_singleton,
      Finset.prod_image (fun l _ l' _ h => Rat.finitePlace_injective h)]
    simp only [forms, Sum.elim_inl, Sum.elim_inr, hinv, arithmeticPlaceValue,
      arithmeticLocalSup, arithmeticPlaceWeight,
      InfinitePlace.IsReal.mult_eq_one Rat.isReal_infinitePlace, pow_one,
      Rat.infinitePlace_apply, Rat.finitePlace_apply, Rat.cast_abs, Rat.cast_intCast]
    simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow]
    rw [mul_pow, div_mul_div_comm]
  rw [heq]
  have hAB0 : 0 ≤ (∏ i, |((Linf i (fun k => (x k : ℚ)) : ℚ) : ℝ)|) *
      ∏ l ∈ S, ∏ i, ((padicNorm (l : ℕ) (Lfin l i (fun k => (x k : ℚ))) : ℚ) : ℝ) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by
        exact_mod_cast padicNorm.nonneg _)
  calc _ ≤ ((∏ i, |((Linf i (fun k => (x k : ℚ)) : ℚ) : ℝ)|) *
          ∏ l ∈ S, ∏ i, ((padicNorm (l : ℕ) (Lfin l i (fun k => (x k : ℚ))) : ℚ) : ℝ)) /
          mulHeight (fun k => (x k : ℚ)) ^ n :=
        div_le_div_of_nonneg_left hAB0 (pow_pos hHpos n) (pow_le_pow_left₀ hHpos.le hH2 n)
    _ < mulHeight (fun k => (x k : ℚ)) ^ (-ε) / mulHeight (fun k => (x k : ℚ)) ^ n :=
        div_lt_div_of_pos_right
          (hlt.trans_le (Real.rpow_le_rpow_of_nonpos hHpos hH1 (by linarith)))
          (pow_pos hHpos n)
    _ = mulHeight (fun k => (x k : ℚ)) ^ (-(n : ℝ) - ε) := by
        rw [show -(n : ℝ) - ε = -ε - n by ring, Real.rpow_sub hHpos, Real.rpow_natCast]

/-- A nonzero rational linear form yields a nonzero integer relation on the integer
vectors it annihilates. -/
theorem exists_int_relation {n : ℕ} (ℓ : (Fin n → ℚ) →ₗ[ℚ] ℚ) (hℓ : ℓ ≠ 0) :
    ∃ g : Fin n → ℤ, g ≠ 0 ∧
      ∀ x : Fin n → ℤ, ℓ (fun k => (x k : ℚ)) = 0 → ∑ k, g k * x k = 0 := by
  classical
  let a : Fin n → ℚ := fun k => ℓ (fun j => if k = j then 1 else 0)
  have hℓx : ∀ y, ℓ y = ∑ k, y k * a k := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ ℓ y]
    simp only [smul_eq_mul, a]
  let g : Fin n → ℤ := fun k => (a k).num * ∏ k' ∈ Finset.univ.erase k, ((a k').den : ℤ)
  have hg : ∀ k, (g k : ℚ) = a k * ∏ k', ((a k').den : ℚ) := by
    intro k
    simp only [g]
    push_cast
    rw [← Finset.mul_prod_erase Finset.univ (fun k' => ((a k').den : ℚ)) (Finset.mem_univ k),
      ← mul_assoc, Rat.mul_den_eq_num]
  have hD : (∏ k', ((a k').den : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (a k).den_ne_zero
  refine ⟨g, ?_, ?_⟩
  · intro hg0
    apply hℓ
    have ha : ∀ k, a k = 0 := by
      intro k
      have h := hg k
      rw [show g k = 0 from congrFun hg0 k, Int.cast_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hD
    refine LinearMap.ext fun y => ?_
    rw [hℓx]
    simp [ha]
  · intro x hx
    have hcast : ((∑ k, g k * x k : ℤ) : ℚ) =
        (∏ k', ((a k').den : ℚ)) * ℓ (fun k => (x k : ℚ)) := by
      push_cast
      rw [hℓx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hg]
      ring
    rw [hx, mul_zero] at hcast
    exact_mod_cast hcast

end DleenMath.SubspaceBilu
