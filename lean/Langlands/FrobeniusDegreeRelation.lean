import Langlands.History
import Mathlib.RingTheory.Localization.Integer

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.History

/-- A polynomial with positive exponents only among the powers of two yields
an inhomogeneous relation with the degree-determined Frobenius width. -/
theorem frobenius_relation_of_power_support (w : Series) (m : Polynomial Base) (b : ℕ)
    (hm : Polynomial.aeval (w : Laurent) m = 0)
    (hdegree : m.natDegree = 2 ^ b)
    (hlead : m.leadingCoeff ≠ 0)
    (hsupport : ∀ k, k ≠ 0 → m.coeff k ≠ 0 → ∃ i, k = 2 ^ i) :
    ∃ (P : ℕ → Polynomial F₂) (Q : Polynomial F₂), P b ≠ 0 ∧
      (∑ i ∈ Finset.range (b + 1), (P i : Series) * w ^ (2 ^ i)) = (Q : Series) := by
  classical
  let t : Finset ℕ := (Finset.range (b + 1)).image (fun i => 2 ^ i)
  have h0 : 0 ∉ t := by
    simp only [t, Finset.mem_image, Finset.mem_range, not_exists]
    intro i ⟨_, hi⟩
    exact (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0)) hi
  have hsub : m.support ⊆ insert 0 t := by
    intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hkcoeff : m.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
      obtain ⟨i, rfl⟩ := hsupport k hk0 hkcoeff
      have hi : i ≤ b := by
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        simpa [hdegree] using Polynomial.le_natDegree_of_ne_zero hkcoeff
      simp only [Finset.mem_insert, t, Finset.mem_image, Finset.mem_range]
      exact Or.inr ⟨i, by omega, rfl⟩
  have hsum : (∑ i ∈ Finset.range (b + 1), algebraMap Base Laurent (m.coeff (2 ^ i)) *
        (w : Laurent) ^ (2 ^ i)) = -algebraMap Base Laurent (m.coeff 0) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hm
    have hsum' : (∑ k ∈ m.support, algebraMap Base Laurent (m.coeff k) *
        (w : Laurent) ^ k) = ∑ k ∈ insert 0 t, algebraMap Base Laurent (m.coeff k) *
          (w : Laurent) ^ k := by
      apply Finset.sum_subset hsub
      intro k _ hk
      have hz : m.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [hz]
    rw [hsum'] at hm
    rw [Finset.sum_insert h0] at hm
    simp only [pow_zero, mul_one] at hm
    have himage : (∑ k ∈ t, algebraMap Base Laurent (m.coeff k) * (w : Laurent) ^ k) =
        ∑ i ∈ Finset.range (b + 1), algebraMap Base Laurent (m.coeff (2 ^ i)) *
          (w : Laurent) ^ (2 ^ i) := by
      dsimp only [t]
      rw [Finset.sum_image]
      intro i _ j _ hij
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) hij
    rw [himage] at hm
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hm)
  let c : ℕ → Base := fun i => if i = b + 1 then -m.coeff 0 else m.coeff (2 ^ i)
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Polynomial F₂)) (Finset.range (b + 2)) c
  let D : ℕ → Polynomial F₂ := fun i =>
    if hi : i ∈ Finset.range (b + 2) then Classical.choose (ha i hi) else 0
  have hD (i : ℕ) (hi : i ∈ Finset.range (b + 2)) :
      algebraMap (Polynomial F₂) Base (D i) = (a : Polynomial F₂) • c i := by
    dsimp only [D]
    rw [dif_pos hi]
    exact Classical.choose_spec (ha i hi)
  have ha0 : (a : Polynomial F₂) ≠ 0 := nonZeroDivisors.ne_zero a.property
  have haBase : algebraMap (Polynomial F₂) Base (a : Polynomial F₂) ≠ 0 := by
    intro h
    apply ha0
    apply RatFunc.algebraMap_injective F₂
    simpa only [map_zero] using h
  have htop : c b ≠ 0 := by
    have hb : b ≠ b + 1 := by omega
    simpa only [c, if_neg hb, ← hdegree, Polynomial.coeff_natDegree] using hlead
  refine ⟨D, D (b + 1), ?_, ?_⟩
  · intro hz
    have hh := hD b (Finset.mem_range.mpr (by omega))
    rw [hz, map_zero, Algebra.smul_def] at hh
    exact (mul_ne_zero haBase htop) hh.symm
  · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F₂)
    have hm' := congrArg (fun z : Laurent => algebraMap Base Laurent
      (algebraMap (Polynomial F₂) Base (a : Polynomial F₂)) * z) hsum
    simp only [map_sum, map_mul, map_pow]
    rw [Finset.mul_sum] at hm'
    convert hm' using 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ∈ Finset.range (b + 2) := Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi
        omega)
      have hneq : i ≠ b + 1 := by
        have := Finset.mem_range.mp hi
        omega
      have hDi : algebraMap (Polynomial F₂) Base (D i) =
          algebraMap (Polynomial F₂) Base (a : Polynomial F₂) * m.coeff (2 ^ i) := by
        simpa only [Algebra.smul_def, c, if_neg hneq] using hD i hi'
      have hDL : (HahnSeries.ofPowerSeries ℤ F₂) ((D i : Polynomial F₂) : Series) =
          algebraMap Base Laurent (algebraMap (Polynomial F₂) Base (D i)) := by
        rw [RatFunc.coe_coe]
        rfl
      rw [hDL, hDi, map_mul]
      ring
    · have hDq : algebraMap (Polynomial F₂) Base (D (b + 1)) =
          algebraMap (Polynomial F₂) Base (a : Polynomial F₂) * (-m.coeff 0) := by
        simpa only [Algebra.smul_def, c, if_pos rfl] using hD (b + 1)
          (Finset.mem_range.mpr (by omega))
      have hDL : (HahnSeries.ofPowerSeries ℤ F₂) ((D (b + 1) : Polynomial F₂) : Series) =
          algebraMap Base Laurent (algebraMap (Polynomial F₂) Base (D (b + 1))) := by
        rw [RatFunc.coe_coe]
        rfl
      rw [hDL, hDq, map_mul, map_neg]

end Langlands.History
