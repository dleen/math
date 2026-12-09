import DleenMath.LatticeSkewness.PrimeSpectrum
import DleenMath.LatticeSkewness.PairFourier

/-!
# The prime binary reference has no missing Fourier frequency

The constant frequency is treated by positivity of the bit sum, rather
than by the nonconstant-frequency Gauss estimate.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

theorem cyclicCharacter_apply {N : ℕ} [NeZero N] (χ : AddChar (ZMod N) ℂ) (t : ZMod N) :
    χ t = χ 1 ^ t.val := by
  have ht : t.val • (1 : ZMod N) = t := by simp [nsmul_eq_mul]
  calc
    χ t = χ (t.val • (1 : ZMod N)) := congrArg χ ht.symm
    _ = _ := χ.map_nsmul_eq_pow _ _

theorem cyclicCharacter_period {N : ℕ} [NeZero N] (χ : AddChar (ZMod N) ℂ) : χ 1 ^ N = 1 := by
  have h := χ.map_nsmul_eq_pow N (1 : ZMod N)
  simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_self, χ.map_zero_eq_one] using h.symm

theorem fourClassSigns_character_fourier {m : ℕ} [NeZero m] (hsq : Squarefree m) (s : ℕ)
    (χ : AddChar (ZMod 4) ℂ) (ψ : AddChar (ZMod m) ℂ) :
    (∑ q : ZMod 4 × ZMod m, pairCharacter χ ψ q *
      (fourClassSigns hsq s ((ZMod.finEquiv 4).symm q.1) q.2 : ℂ)) =
      fourClassTransform (ψ 1) (χ 1) (compositeGaussValue m (ψ 1)) (compositeNonunitValue m (ψ 1)) s := by
  calc
    _ = ∑ v : Fin 4, (∑ t : ZMod m, (fourClassSigns hsq s v t : ℂ) *
        (ψ 1) ^ t.val) * (χ 1) ^ v.val := by
      rw [Fintype.sum_prod_type]
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv 4).toEquiv
      intro v
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
        pairCharacter_apply]
      rw [cyclicCharacter_apply χ ((ZMod.finEquiv 4) v), cyclicCharacter_apply ψ t]
      change (fourClassSigns hsq s v t : ℂ) * ψ 1 ^ t.val * χ 1 ^ v.val =
        χ 1 ^ v.val * ψ 1 ^ t.val * (fourClassSigns hsq s v t : ℂ)
      ring
    _ = _ := fourClassSigns_fourier hsq s (ψ 1) (χ 1) (cyclicCharacter_period ψ)

def primePairSign (p : ℕ) [Fact p.Prime] (q : ZMod 4 × ZMod p) : ℤ :=
  fourClassSigns (Fact.out : p.Prime).squarefree ((p + 1) / 2) ((ZMod.finEquiv 4).symm q.1) q.2

def primePairBit (p : ℕ) [Fact p.Prime] (q : ZMod 4 × ZMod p) : ℤ :=
  (primePairSign p q + 1) / 2

theorem primePairBit_binary (p : ℕ) [Fact p.Prime] (q : ZMod 4 × ZMod p) :
    primePairBit p q = 0 ∨ primePairBit p q = 1 := by
  have h := fourClassSigns_sign (Fact.out : p.Prime).squarefree ((p + 1) / 2)
    ((ZMod.finEquiv 4).symm q.1) q.2
  change primePairSign p q = 1 ∨ primePairSign p q = -1 at h
  rcases h with h | h <;> simp [primePairBit, h]

theorem primePairBit_two (p : ℕ) [Fact p.Prime] (q : ZMod 4 × ZMod p) :
    2 * primePairBit p q = primePairSign p q + 1 := by
  have h := fourClassSigns_sign (Fact.out : p.Prime).squarefree ((p + 1) / 2)
    ((ZMod.finEquiv 4).symm q.1) q.2
  change primePairSign p q = 1 ∨ primePairSign p q = -1 at h
  rcases h with h | h <;> simp [primePairBit, h]

theorem primePairBit_zero (p : ℕ) [Fact p.Prime] : primePairBit p 0 = 1 := by
  obtain ⟨hχ, hz⟩ := factor_zero_values (Fact.out : p.Prime).one_lt (Fact.out : p.Prime).squarefree
  norm_num [primePairBit, primePairSign, fourClassSigns, hχ, hz]

theorem primePairSign_spectrum (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (χ : AddChar (ZMod 4) ℂ) (ψ : AddChar (ZMod p) ℂ) :
    ∑ q, pairCharacter χ ψ q * (primePairSign p q : ℂ) ≠ 0 := by
  change (∑ q, pairCharacter χ ψ q *
    (fourClassSigns (Fact.out : p.Prime).squarefree ((p + 1) / 2)
      ((ZMod.finEquiv 4).symm q.1) q.2 : ℂ)) ≠ 0
  rw [fourClassSigns_character_fourier]
  exact prime_fourClass_transform_ne_zero p hp (ψ 1) (χ 1)
    (cyclicCharacter_period ψ) (cyclicCharacter_period χ)

/-- The constant and all nonconstant frequencies of the bit reference are nonzero. -/
theorem primePairBit_spectrum (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (χ : AddChar (ZMod 4) ℂ) (ψ : AddChar (ZMod p) ℂ) :
    ∑ q, pairCharacter χ ψ q * (primePairBit p q : ℂ) ≠ 0 := by
  classical
  let θ := pairCharacter χ ψ
  intro hzero
  change (∑ q, θ q * (primePairBit p q : ℂ)) = 0 at hzero
  by_cases hθ : θ = 1
  · have hsum : (∑ q, (primePairBit p q : ℂ)) = 0 := by
      simpa only [hθ, one_apply, one_mul] using hzero
    have hint : (∑ q, primePairBit p q : ℤ) = 0 := by exact_mod_cast hsum
    have hnonneg (q : ZMod 4 × ZMod p) : 0 ≤ primePairBit p q := by
      rcases primePairBit_binary p q with h | h <;> omega
    have hterm := Finset.single_le_sum (fun q _ => hnonneg q) (Finset.mem_univ (0 : ZMod 4 × ZMod p))
    rw [primePairBit_zero, hint] at hterm
    omega
  · have hconst : ∑ q, θ q = 0 := AddChar.sum_eq_zero_of_ne_one hθ
    have hidentity : 2 * (∑ q, θ q * (primePairBit p q : ℂ)) =
        (∑ q, θ q * (primePairSign p q : ℂ)) + ∑ q, θ q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      have hbit : (2 : ℂ) * (primePairBit p q : ℂ) = (primePairSign p q : ℂ) + 1 := by
        exact_mod_cast primePairBit_two p q
      linear_combination θ q * hbit
    rw [hzero, mul_zero, hconst, add_zero] at hidentity
    exact primePairSign_spectrum p hp χ ψ hidentity.symm

/-- The clean prime cyclic Hankel block is injective, with its spectrum proved
from the Gauss identity rather than supplied as a hypothesis. -/
theorem primePairBit_hankel_kernel_eq_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (c : ZMod 4 × ZMod p → ℂ)
    (hc : ∀ u, ∑ v, (primePairBit p (u + v) : ℂ) * c v = 0) : c = 0 :=
  pair_hankel_kernel_eq_zero (fun q => (primePairBit p q : ℂ)) c
    (primePairBit_spectrum p hp) hc

end

end DleenMath.LatticeSkewness
