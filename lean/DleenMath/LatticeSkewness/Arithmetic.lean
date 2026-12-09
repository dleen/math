import DleenMath.LatticeSkewness.Basic

/-!
# Arithmetic ingredients for Paper 26, Section 4

The prime quadratic Gauss identity and the cyclotomic root-product estimate.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- The prime quadratic character, embedded into the complex numbers. -/
def complexQuadraticChar (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- The quadratic sum at a complex argument, with the manuscript's positive exponent. -/
def primeGaussSum (p : ℕ) [Fact p.Prime] (U : ℂ) : ℂ :=
  ∑ t : ZMod p, (quadraticChar (ZMod p) t : ℂ) * U ^ t.val

/-- The prime case of equation (4.1), using Mathlib's quadratic Gauss identity. -/
theorem primeGaussSum_sq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {U : ℂ} (hU : IsPrimitiveRoot U p) :
    primeGaussSum p U ^ 2 = (quadraticChar (ZMod p) (-1) : ℂ) * p := by
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hn : complexQuadraticChar p ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
      (quadraticChar_ne_one hc)
  have hq : (complexQuadraticChar p).IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp _
  have h := gaussSum_sq hn hq (AddChar.zmodChar_primitive_of_primitive_root p hU)
  simpa [primeGaussSum, gaussSum, complexQuadraticChar, AddChar.zmodChar_apply] using h

/-- A root-product estimate that works at positive and negative arguments. -/
theorem cyclotomic_abs_lower {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 1 < |r|) :
    (|r| - 1) ^ m.totient ≤ |(Polynomial.cyclotomic m ℝ).eval r| := by
  let U := Complex.exp (2 * Real.pi * Complex.I / m)
  have hU : IsPrimitiveRoot U m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hprod : (|r| - 1) ^ m.totient ≤
      ∏ ζ ∈ primitiveRoots m ℂ, ‖(r : ℂ) - ζ‖ := by
    have h := Finset.prod_le_prod₀
      (s := primitiveRoots m ℂ) (f := fun _ => |r| - 1)
      (g := fun ζ => ‖(r : ℂ) - ζ‖)
      (fun _ _ => sub_nonneg.mpr hr.le) (fun ζ hζ => ?_)
    · simpa only [Finset.prod_const, Complex.card_primitiveRoots] using h
    · have hζ' := (mem_primitiveRoots hm).mp hζ
      simpa only [Complex.norm_real, Real.norm_eq_abs, hζ'.norm'_eq_one hm.ne'] using
        norm_sub_norm_le (r : ℂ) ζ
  have hEval : (Polynomial.cyclotomic m ℂ).eval (r : ℂ) =
      ∏ ζ ∈ primitiveRoots m ℂ, ((r : ℂ) - ζ) := by
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hU]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hnorm := congrArg norm hEval
  simp only [Polynomial.cyclotomic.eval_apply_ofReal, Complex.norm_real,
    Real.norm_eq_abs, norm_prod] at hnorm
  rwa [← hnorm] at hprod

/-- Equation (4.2): the product of the two cyclotomic moduli has the stated size. -/
theorem cyclotomic_modulus_lower {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 1 < |r|) :
    (|r| - 1) ^ (2 * m.totient) ≤
      |(Polynomial.cyclotomic m ℝ).eval r| *
        |(Polynomial.cyclotomic m ℝ).eval (-r)| := by
  have h₀ := cyclotomic_abs_lower hm hr
  have h₁ := cyclotomic_abs_lower hm (r := -r) (by simpa using hr)
  simp only [abs_neg] at h₁
  calc
    (|r| - 1) ^ (2 * m.totient) =
        (|r| - 1) ^ m.totient * (|r| - 1) ^ m.totient := by
      rw [two_mul, pow_add]
    _ ≤ _ := mul_le_mul h₀ h₁ (by positivity) (abs_nonneg _)

/-- The geometric polynomial `J_n` evaluated at `r`. -/
def geometricSum {R : Type*} [Semiring R] (n : ℕ) (r : R) : R :=
  ∑ i ∈ Finset.range n, r ^ i

/-- The algebraic identity behind the exact prime modulus in equation (4.4). -/
theorem geometricSum_mul_neg {R : Type*} [CommRing R] (n : ℕ) (hn : Odd n) (r : R) :
    geometricSum n r * geometricSum n (-r) * (r ^ 2 - 1) = r ^ (2 * n) - 1 := by
  have h₀ := geom_sum_mul r n
  have h₁ := geom_sum_mul (-r) n
  rw [hn.neg_pow] at h₁
  change geometricSum n r * (r - 1) = r ^ n - 1 at h₀
  change geometricSum n (-r) * (-r - 1) = -r ^ n - 1 at h₁
  calc
    _ = -((geometricSum n r * (r - 1)) * (geometricSum n (-r) * (-r - 1))) := by ring
    _ = -((r ^ n - 1) * (-r ^ n - 1)) := by rw [h₀, h₁]
    _ = r ^ (2 * n) - 1 := by rw [mul_comm 2 n, pow_mul]; ring

/-- The quotient formula, without any division in the integer construction. -/
theorem geometricSum_mul_neg_eq {R : Type*} [Field R] (n : ℕ) (hn : Odd n)
    (r : R) (hr : r ^ 2 - 1 ≠ 0) :
    geometricSum n r * geometricSum n (-r) = (r ^ (2 * n) - 1) / (r ^ 2 - 1) := by
  exact (eq_div_iff hr).mpr (geometricSum_mul_neg n hn r)

end

end DleenMath.LatticeSkewness
