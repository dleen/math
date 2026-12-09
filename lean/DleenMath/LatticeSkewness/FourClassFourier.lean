import DleenMath.LatticeSkewness.FactorSigns
import DleenMath.LatticeSkewness.LocalRoots

/-!
# The four sign classes and their Fourier transform
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

def fourClassSigns {m : ℕ} (hsq : Squarefree m) (s : ℕ) (v : Fin 4) (t : ZMod m) : ℤ :=
  match v.val with
  | 0 => factorCharacter hsq t + factorNonunitIndicator hsq t
  | 1 => factorCharacter hsq (t - s) + factorNonunitIndicator hsq (t - s)
  | 2 => factorCharacter hsq t - factorNonunitIndicator hsq t
  | _ => -factorCharacter hsq (t - s) + factorNonunitIndicator hsq (t - s)

theorem fourClassSigns_sign {m : ℕ} (hsq : Squarefree m) (s : ℕ) (v : Fin 4) (t : ZMod m) :
    fourClassSigns hsq s v t = 1 ∨ fourClassSigns hsq s v t = -1 := by
  have h₀ := factor_sign_cases hsq t
  have h₁ := factor_sign_cases hsq (t - s)
  fin_cases v <;> norm_num [fourClassSigns]
  all_goals rcases h₀ with ⟨h₀, hz₀⟩ | ⟨h₀ | h₀, hz₀⟩
  all_goals rcases h₁ with ⟨h₁, hz₁⟩ | ⟨h₁ | h₁, hz₁⟩
  all_goals omega

theorem cyclic_fourier_shift {m : ℕ} [NeZero m] {S : Type*} [CommRing S]
    (U : S) (hU : U ^ m = 1) (f : ZMod m → S) (s : ℕ) :
    ∑ t : ZMod m, f (t - s) * U ^ t.val = U ^ s * ∑ t : ZMod m, f t * U ^ t.val := by
  let χ := AddChar.zmodChar m hU
  change (∑ t : ZMod m, f (t - s) * χ t) = U ^ s * ∑ t : ZMod m, f t * χ t
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addRight (s : ZMod m))
  intro t
  change U ^ s * (f t * χ t) = f (t + (s : ZMod m) - s) * χ (t + s)
  rw [add_sub_cancel_right, χ.map_add_eq_mul]
  have hs : χ (s : ZMod m) = U ^ s := AddChar.zmodChar_apply' hU s
  rw [hs]
  ring

/-- Both Fourier formulas of Section 4, before specializing `V²` to `±1`. -/
theorem fourClassSigns_fourier {m : ℕ} [NeZero m] (hsq : Squarefree m) (s : ℕ)
    {S : Type*} [CommRing S] (U V : S) (hU : U ^ m = 1) :
    (∑ v : Fin 4, (∑ t : ZMod m, (fourClassSigns hsq s v t : S) * U ^ t.val) * V ^ v.val) =
      fourClassTransform U V (compositeGaussValue m U) (compositeNonunitValue m U) s := by
  have hG := factorCharacter_fourier hsq U hU
  have hZ := factorNonunitIndicator_fourier hsq U hU
  have hsG := cyclic_fourier_shift U hU (fun t => (factorCharacter hsq t : S)) s
  have hsZ := cyclic_fourier_shift U hU (fun t => (factorNonunitIndicator hsq t : S)) s
  rw [hG] at hsG
  rw [hZ] at hsZ
  rw [Fin.sum_univ_four]
  norm_num [fourClassSigns]
  simp only [add_mul, sub_mul, neg_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hG, hZ, hsG, hsZ]
  unfold fourClassTransform compositeGaussValue compositeNonunitValue
  ring

end

end DleenMath.LatticeSkewness
