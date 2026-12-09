import DleenMath.LatticeSkewness.CyclicIndependence
import DleenMath.LatticeSkewness.CompositeSpectrum
import DleenMath.LatticeSkewness.PrimeBitSpectrum
import DleenMath.LatticeSkewness.CyclicBits

/-!
# Affine independence of the actual squarefree cyclic reference
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- Boolean version of the constructed four-class bit reference. -/
def fourClassBool {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) (j : ZMod (4 * m)) : Bool :=
  decide (fourClassBit hsq hodd ((m + 1) / 2) j = 1)

theorem fourClassBool_bit {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) (j : ZMod (4 * m)) :
    bit (fourClassBool hsq hodd j) = (fourClassBit hsq hodd ((m + 1) / 2) j : ℝ) := by
  rcases fourClassBit_binary hsq hodd ((m + 1) / 2) j with h | h <;>
    simp [fourClassBool, h, bit]

private def pairBit {m : ℕ} (hsq : Squarefree m) (q : ZMod 4 × ZMod m) : ℤ :=
  (fourClassSigns hsq ((m + 1) / 2) ((ZMod.finEquiv 4).symm q.1) q.2 + 1) / 2

private theorem pairBit_binary {m : ℕ} (hsq : Squarefree m) (q : ZMod 4 × ZMod m) :
    pairBit hsq q = 0 ∨ pairBit hsq q = 1 := by
  rcases fourClassSigns_sign hsq ((m + 1) / 2) ((ZMod.finEquiv 4).symm q.1) q.2 with h | h <;>
    simp [pairBit, h]

private theorem pairBit_two {m : ℕ} (hsq : Squarefree m) (q : ZMod 4 × ZMod m) :
    2 * pairBit hsq q = fourClassSigns hsq ((m + 1) / 2) ((ZMod.finEquiv 4).symm q.1) q.2 + 1 := by
  rcases fourClassSigns_sign hsq ((m + 1) / 2) ((ZMod.finEquiv 4).symm q.1) q.2 with h | h <;>
    simp [pairBit, h]

private theorem pairBit_zero {m : ℕ} (hm : 1 < m) (hsq : Squarefree m) : pairBit hsq 0 = 1 := by
  obtain ⟨hχ, hz⟩ := factor_zero_values hm hsq
  norm_num [pairBit, fourClassSigns, hχ, hz]

private theorem pairBit_spectrum {m : ℕ} [NeZero m]
    (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m)
    (χ : AddChar (ZMod 4) ℂ) (ψ : AddChar (ZMod m) ℂ) :
    ∑ q, pairCharacter χ ψ q * (pairBit hsq q : ℂ) ≠ 0 := by
  classical
  let θ := pairCharacter χ ψ
  intro hzero
  change (∑ q, θ q * (pairBit hsq q : ℂ)) = 0 at hzero
  by_cases hθ : θ = 1
  · have hsum : (∑ q, (pairBit hsq q : ℂ)) = 0 := by
      simpa only [hθ, one_apply, one_mul] using hzero
    have hint : (∑ q, pairBit hsq q : ℤ) = 0 := by exact_mod_cast hsum
    have hnonneg (q : ZMod 4 × ZMod m) : 0 ≤ pairBit hsq q := by
      rcases pairBit_binary hsq q with h | h <;> omega
    have hterm := Finset.single_le_sum (fun q _ => hnonneg q) (Finset.mem_univ (0 : ZMod 4 × ZMod m))
    rw [pairBit_zero hm hsq, hint] at hterm
    omega
  · have hconst : ∑ q, θ q = 0 := AddChar.sum_eq_zero_of_ne_one hθ
    have hid : 2 * (∑ q, θ q * (pairBit hsq q : ℂ)) =
        (∑ q, θ q * (fourClassSigns hsq ((m + 1) / 2)
          ((ZMod.finEquiv 4).symm q.1) q.2 : ℂ)) + ∑ q, θ q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      have hb : (2 : ℂ) * (pairBit hsq q : ℂ) =
          (fourClassSigns hsq ((m + 1) / 2) ((ZMod.finEquiv 4).symm q.1) q.2 : ℂ) + 1 := by
        exact_mod_cast pairBit_two hsq q
      linear_combination θ q * hb
    rw [hzero, mul_zero, hconst, add_zero] at hid
    have hnon := composite_fourClass_transform_ne_zero hm hodd hsq (ψ 1) (χ 1)
      (cyclicCharacter_period ψ) (cyclicCharacter_period χ)
    apply hnon
    rw [← fourClassSigns_character_fourier hsq ((m + 1) / 2) χ ψ]
    exact hid.symm

/-- No nonzero real kernel for the squarefree reference's cyclic bit matrix. -/
theorem fourClassBool_cyclic_kernel {m : ℕ} [NeZero m]
    (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m)
    (a : ZMod (4 * m) → ℝ)
    (ha : ∀ u, ∑ j, bit (fourClassBool hsq hodd (u + j)) * a j = 0) : a = 0 := by
  classical
  let E := fourClassCRT hodd
  have hbit (j : ZMod (4 * m)) :
      pairBit hsq (E j) = fourClassBit hsq hodd ((m + 1) / 2) j := rfl
  have hkernel (u : ZMod 4 × ZMod m) :
      ∑ v, (pairBit hsq (u + v) : ℂ) * (a (E.symm v) : ℂ) = 0 := by
    have heq : (∑ v, (pairBit hsq (u + v) : ℂ) * (a (E.symm v) : ℂ)) =
        ∑ j : ZMod (4 * m), (fourClassBit hsq hodd ((m + 1) / 2) (E.symm u + j) : ℂ) * (a j : ℂ) := by
      symm
      apply Fintype.sum_equiv E.toEquiv
      intro j
      simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, E.symm_apply_apply]
      rw [← hbit, map_add, E.apply_symm_apply]
    rw [heq]
    have hr := ha (E.symm u)
    simp_rw [fourClassBool_bit] at hr
    exact_mod_cast hr
  have hz := pair_hankel_kernel_eq_zero (fun q => (pairBit hsq q : ℂ))
    (fun q => (a (E.symm q) : ℂ)) (pairBit_spectrum hm hodd hsq) hkernel
  funext j
  have he := congrFun hz (E j)
  simp only [E.symm_apply_apply, Pi.zero_apply] at he
  exact_mod_cast he

/-- The squarefree four-class reference discharges the bridge's independence
hypothesis, without a supplied spectral or rank certificate. -/
theorem fourClassBool_affineIndependent {m : ℕ} [NeZero m]
    (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m) :
    CyclicAffineIndependent (4 * m) (fourClassBool hsq hodd) := by
  apply cyclicAffineIndependent_of_kernel (by omega : 2 ≤ 4 * m)
  · have hpos : (1 : ℝ) ≤ ∑ j, bit (fourClassBool hsq hodd j) := by
      have ht := Finset.single_le_sum (fun j _ => show 0 ≤ bit (fourClassBool hsq hodd j) by
        cases fourClassBool hsq hodd j <;> norm_num [bit]) (Finset.mem_univ (0 : ZMod (4 * m)))
      rw [fourClassBool_bit, fourClassBit_zero hm hsq hodd, Int.cast_one] at ht
      exact ht
    linarith
  · exact fourClassBool_cyclic_kernel hm hodd hsq

end

end DleenMath.LatticeSkewness
