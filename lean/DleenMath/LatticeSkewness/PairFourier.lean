import DleenMath.LatticeSkewness.Basic

/-!
# Fourier inversion and cyclic Hankel kernels on a product of cyclic groups
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

def pairCharacter {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : AddChar A ℂ) (ψ : AddChar B ℂ) : AddChar (A × B) ℂ where
  toFun p := χ p.1 * ψ p.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by
    simp only [Prod.fst_add, Prod.snd_add, χ.map_add_eq_mul, ψ.map_add_eq_mul]
    ring

@[simp] theorem pairCharacter_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : AddChar A ℂ) (ψ : AddChar B ℂ) (p : A × B) :
    pairCharacter χ ψ p = χ p.1 * ψ p.2 := rfl

private theorem dft_character_sum {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft f k = ∑ j, (ZMod.stdAddChar.mulShift (-k)) j * f j := by
  rw [ZMod.dft_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_eq_mul, AddChar.mulShift_apply]
  have heq : -(j * k) = (-k) * j := by ring
  rw [heq]

/-- Completeness of the product character family, from two applications of
Mathlib's discrete Fourier inversion equivalence. -/
theorem pair_fourier_injective {m n : ℕ} [NeZero m] [NeZero n]
    (f : ZMod m × ZMod n → ℂ)
    (hf : ∀ (χ : AddChar (ZMod m) ℂ) (ψ : AddChar (ZMod n) ℂ),
      ∑ p, pairCharacter χ ψ p * f p = 0) : f = 0 := by
  have houter (b : ZMod n) :
      ZMod.dft (fun a : ZMod m => ZMod.dft (fun t : ZMod n => f (a, t)) b) = 0 := by
    funext a
    have h := hf ((ZMod.stdAddChar (N := m)).mulShift (-a))
      ((ZMod.stdAddChar (N := n)).mulShift (-b))
    simp only [Fintype.sum_prod_type, pairCharacter_apply] at h
    simp only [dft_character_sum, Finset.mul_sum]
    simpa only [mul_assoc, Pi.zero_apply] using h
  have hinner (b : ZMod n) :
      (fun a : ZMod m => ZMod.dft (fun t : ZMod n => f (a, t)) b) = 0 := by
    apply (ZMod.dft (N := m) (E := ℂ)).injective
    simpa only [map_zero] using houter b
  have hrow (a : ZMod m) : ZMod.dft (fun t : ZMod n => f (a, t)) = 0 := by
    funext b
    exact congrFun (hinner b) a
  have hzero (a : ZMod m) : (fun t : ZMod n => f (a, t)) = 0 := by
    apply (ZMod.dft (N := n) (E := ℂ)).injective
    simpa only [map_zero] using hrow a
  funext p
  exact congrFun (hzero p.1) p.2

private theorem shifted_character_sum {A : Type*} [AddCommGroup A] [Fintype A]
    (χ : AddChar A ℂ) (h : A → ℂ) (v : A) :
    ∑ u, χ u * h (u + v) = χ (-v) * ∑ w, χ w * h w := by
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight v)
  intro u
  have hc : χ (-v) * χ (u + v) = χ u := by
    rw [← χ.map_add_eq_mul]
    congr 1
    abel
  change χ u * h (u + v) = χ (-v) * (χ (u + v) * h (u + v))
  rw [← mul_assoc, hc]

/-- Fourier transform of a cyclic Hankel matrix-vector product. -/
theorem hankel_fourier_factor {A : Type*} [AddCommGroup A] [Fintype A]
    (χ : AddChar A ℂ) (h c : A → ℂ) :
    (∑ u, χ u * ∑ v, h (u + v) * c v) =
      (∑ w, χ w * h w) * ∑ v, χ (-v) * c v := by
  calc
    _ = ∑ v, c v * ∑ u, χ u * h (u + v) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = ∑ v, c v * (χ (-v) * ∑ w, χ w * h w) := by
      simp_rw [shifted_character_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- Nonvanishing product-character spectrum makes the cyclic Hankel matrix
injective. -/
theorem pair_hankel_kernel_eq_zero {m n : ℕ} [NeZero m] [NeZero n]
    (h c : ZMod m × ZMod n → ℂ)
    (hspectrum : ∀ (χ : AddChar (ZMod m) ℂ) (ψ : AddChar (ZMod n) ℂ),
      ∑ p, pairCharacter χ ψ p * h p ≠ 0)
    (hc : ∀ u, ∑ v, h (u + v) * c v = 0) : c = 0 := by
  apply pair_fourier_injective
  intro χ ψ
  let θ := pairCharacter χ⁻¹ ψ⁻¹
  have hfactor := hankel_fourier_factor θ h c
  have hleft : (∑ u, θ u * ∑ v, h (u + v) * c v) = 0 := by
    simp only [hc, mul_zero, Finset.sum_const_zero]
  rw [hleft] at hfactor
  have hz := (mul_eq_zero.mp hfactor.symm).resolve_left (hspectrum χ⁻¹ ψ⁻¹)
  simpa only [θ, pairCharacter_apply, AddChar.inv_apply, Prod.fst_neg, Prod.snd_neg, neg_neg] using hz

end

end DleenMath.LatticeSkewness
