import DleenMath.LatticeSkewness.Basic

/-!
# The algebraic-integer obstruction behind marker noncancellation

A unit residue times a root of unity cannot be cancelled by a multiple of
its modulus with algebraic-integer coefficients. This avoids choosing a
power basis or a quotient-ring presentation.
-/

namespace DleenMath.LatticeSkewness

noncomputable section

/-- A rational inverse of a nonunit integer is not an algebraic integer. -/
theorem nat_inverse_not_integral {q : ℕ} (hq : 1 < q) :
    ¬ IsIntegral ℤ ((q : ℂ)⁻¹) := by
  intro hi
  have hir : IsIntegral ℤ ((q : ℚ)⁻¹) := by
    apply (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp
    simpa only [map_inv₀, map_natCast] using hi
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hir
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hm : (q : ℚ) * k = 1 := by
    change (k : ℚ) = (q : ℚ)⁻¹ at hk
    rw [hk, mul_inv_cancel₀ hqQ]
  have hmZ : (q : ℤ) * k = 1 := by exact_mod_cast hm
  have habs := congrArg Int.natAbs hmZ
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] at habs
  have hone := (Nat.eq_one_of_dvd_one (show q ∣ 1 from ⟨k.natAbs, habs.symm⟩))
  omega

/-- A multiple of the modulus cannot cancel a coprime integral residue. -/
theorem algebraicInteger_noncancellation {q : ℕ} (hq : 1 < q)
    (c : ℤ) (hc : IsCoprime (q : ℤ) c) (T : ℂ) (hT : IsIntegral ℤ T) :
    (q : ℂ) * T + c ≠ 0 := by
  intro hz
  obtain ⟨a, b, hab⟩ := hc
  have habC : (a : ℂ) * q + (b : ℂ) * c = 1 := by exact_mod_cast hab
  have hint : IsIntegral ℤ ((a : ℂ) - (b : ℂ) * T) :=
    (isIntegral_intCast a).sub ((isIntegral_intCast b).mul hT)
  have hm : (q : ℂ) * ((a : ℂ) - (b : ℂ) * T) = 1 := by
    linear_combination habC - (b : ℂ) * hz
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have heq : (a : ℂ) - (b : ℂ) * T = (q : ℂ)⁻¹ := by
    apply (mul_left_cancel₀ hqC)
    rw [hm, mul_inv_cancel₀ hqC]
  exact nat_inverse_not_integral hq (heq ▸ hint)

/-- The modular noncancellation argument remains valid after multiplying the
coprime residue by any power of a root of unity. -/
theorem rootOfUnity_noncancellation {q n : ℕ} (hq : 1 < q) (hn : 0 < n)
    (c : ℤ) (hc : IsCoprime (q : ℤ) c) (U T : ℂ) (hU : U ^ n = 1)
    (hT : IsIntegral ℤ T) (k : ℕ) : (q : ℂ) * T + c * U ^ k ≠ 0 := by
  have hUn : U ≠ 0 := by intro hz; rw [hz, zero_pow hn.ne'] at hU; exact zero_ne_one hU
  have hp : ((U ^ k)⁻¹) ^ n = 1 := by
    rw [inv_pow, ← pow_mul, Nat.mul_comm k n, pow_mul, hU, one_pow, inv_one]
  have hI : IsIntegral ℤ ((U ^ k)⁻¹) :=
    IsIntegral.of_pow hn (hp ▸ (isIntegral_one : IsIntegral ℤ (1 : ℂ)))
  intro hz
  apply algebraicInteger_noncancellation hq c hc (T * (U ^ k)⁻¹) (hT.mul hI)
  have he := congrArg (fun z : ℂ => z * (U ^ k)⁻¹) hz
  simp only [add_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hUn), mul_one, zero_mul] at he
  exact he

end

end DleenMath.LatticeSkewness
