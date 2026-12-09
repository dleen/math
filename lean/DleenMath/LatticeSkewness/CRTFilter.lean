import DleenMath.LatticeSkewness.Filters
import DleenMath.LatticeSkewness.CyclotomicModuli

/-!
# CRT gluing and normalization of cyclic filters

These lemmas carry a pair of local weighted roots through CRT and construct
the integer filter. The four-class Gauss-sum identities needed to produce
the local roots are a separate obligation.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- A weighted root with invertible difference from one produces the normalized
integer filter, without assuming an additive character or normalization unit. -/
theorem exists_integer_cyclicFilter_of_root {n M : ℕ} [NeZero n] [NeZero M]
    (hn : 2 ≤ n) (ρ : ZMod M) (hρ : ρ ^ n = 1) (hunit : IsUnit (ρ - 1))
    (h : ZMod n → ℤ) (hweighted : ∑ i, ρ ^ i.val * (h i : ZMod M) = 0) :
    ∃ a : ZMod n → ℤ, a 0 = 1 ∧ a (-1) = 0 ∧
      ∃ c : ZMod M, ∀ u : ZMod n,
        ∑ i, (a i : ZMod M) * (h (u + i) : ZMod M) = c := by
  let χ := AddChar.zmodChar n hρ
  have hχ₁ : χ 1 = ρ := by
    simp only [χ, AddChar.zmodChar_apply, ZMod.val_one'' (by omega : n ≠ 1), pow_one]
  have hnorm : IsUnit (1 - χ (-1)) := by
    have heq : (1 - χ (-1)) * χ 1 = ρ - 1 := by
      rw [sub_mul, one_mul, ← χ.map_add_eq_mul]
      simp only [neg_add_cancel, χ.map_zero_eq_one, hχ₁]
    have hu : IsUnit ((1 - χ (-1)) * χ 1) := heq.symm ▸ hunit
    exact isUnit_of_mul_isUnit_left hu
  obtain ⟨d, hd⟩ := hnorm
  exact exists_integer_cyclicFilter hn χ d hd h (by exact hweighted)

/-- CRT simultaneously glues the root equation, the weighted cancellation,
and invertibility of the difference from one. -/
theorem exists_weighted_root_CRT {n M₀ M₁ : ℕ} [NeZero n]
    (hcoprime : M₀.Coprime M₁) (ρ₀ : ZMod M₀) (ρ₁ : ZMod M₁)
    (hp₀ : ρ₀ ^ n = 1) (hp₁ : ρ₁ ^ n = 1)
    (hu₀ : IsUnit (ρ₀ - 1)) (hu₁ : IsUnit (ρ₁ - 1))
    (h : ZMod n → ℤ)
    (hw₀ : ∑ i, ρ₀ ^ i.val * (h i : ZMod M₀) = 0)
    (hw₁ : ∑ i, ρ₁ ^ i.val * (h i : ZMod M₁) = 0) :
    ∃ ρ : ZMod (M₀ * M₁), ρ ^ n = 1 ∧ IsUnit (ρ - 1) ∧
      ∑ i, ρ ^ i.val * (h i : ZMod (M₀ * M₁)) = 0 := by
  let E := ZMod.chineseRemainder hcoprime
  let ρ := E.symm (ρ₀, ρ₁)
  have hE : E ρ = (ρ₀, ρ₁) := E.apply_symm_apply _
  refine ⟨ρ, ?_, ?_, ?_⟩
  · apply E.injective
    simp only [map_pow, hE, map_one]
    exact Prod.ext hp₀ hp₁
  · have hu : IsUnit (E (ρ - 1)) := by
      rw [map_sub, hE, map_one]
      exact Prod.isUnit_iff.mpr ⟨hu₀, hu₁⟩
    have hmap := hu.map E.symm.toMonoidHom
    change IsUnit (E.symm (E (ρ - 1))) at hmap
    simpa only [E.symm_apply_apply] using hmap
  · apply E.injective
    simp only [map_sum, map_mul, map_pow, map_intCast, map_zero, hE]
    apply Prod.ext
    · change (AddMonoidHom.fst (ZMod M₀) (ZMod M₁))
        (∑ i, (ρ₀ ^ i.val, ρ₁ ^ i.val) * (h i : ZMod M₀ × ZMod M₁)) = 0
      rw [map_sum]
      exact hw₀
    · change (AddMonoidHom.snd (ZMod M₀) (ZMod M₁))
        (∑ i, (ρ₀ ^ i.val, ρ₁ ^ i.val) * (h i : ZMod M₀ × ZMod M₁)) = 0
      rw [map_sum]
      exact hw₁

/-- The complete CRT-to-integer-filter implication. -/
theorem exists_integer_cyclicFilter_CRT {n M₀ M₁ : ℕ} [NeZero n] [NeZero (M₀ * M₁)]
    (hn : 2 ≤ n) (hcoprime : M₀.Coprime M₁) (ρ₀ : ZMod M₀) (ρ₁ : ZMod M₁)
    (hp₀ : ρ₀ ^ n = 1) (hp₁ : ρ₁ ^ n = 1)
    (hu₀ : IsUnit (ρ₀ - 1)) (hu₁ : IsUnit (ρ₁ - 1))
    (h : ZMod n → ℤ)
    (hw₀ : ∑ i, ρ₀ ^ i.val * (h i : ZMod M₀) = 0)
    (hw₁ : ∑ i, ρ₁ ^ i.val * (h i : ZMod M₁) = 0) :
    ∃ a : ZMod n → ℤ, a 0 = 1 ∧ a (-1) = 0 ∧
      ∃ c : ZMod (M₀ * M₁), ∀ u : ZMod n,
        ∑ i, (a i : ZMod (M₀ * M₁)) * (h (u + i) : ZMod (M₀ * M₁)) = c := by
  obtain ⟨ρ, hp, hu, hw⟩ := exists_weighted_root_CRT hcoprime ρ₀ ρ₁ hp₀ hp₁ hu₀ hu₁ h hw₀ hw₁
  exact exists_integer_cyclicFilter_of_root hn ρ hp hu h hw

end

end DleenMath.LatticeSkewness
