import DleenCollatz.TiltedSyracuseLaws.EntropyConsumer

/-! # A zero-safe Pinsker inequality for probability densities

The scalar lower bound `3(x-1)^2/(2(x+2)) ≤ x log x-x+1` follows from
convexity: the second derivative of the difference is
`(x-1)^2(x+8)/(x(x+2)^3)`. Young's inequality then gives the optimal
Pinsker constant without square-integrability assumptions.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Set MeasureTheory
namespace Collatz.TiltedSyracuseLaws.Pinsker

private def remainder (x : ℝ) : ℝ :=
  x * Real.log x - x + 1 - (3 / 2 : ℝ) * (x - 1) ^ 2 / (x + 2)

private def remainderDeriv (x : ℝ) : ℝ :=
  Real.log x - (3 / 2 : ℝ) * (x - 1) * (x + 5) / (x + 2) ^ 2

private theorem hasDerivAt_remainder {x : ℝ} (hx : 0 < x) :
    HasDerivAt remainder (remainderDeriv x) x := by
  have hd := (((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id x)).add_const 1).sub
    ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul (3 / 2) |>.div
      ((hasDerivAt_id x).add_const 2) (by linarith : x + 2 ≠ 0))
  convert hd using 1
  · rfl
  · dsimp [remainderDeriv]
    field_simp
    ring

private theorem hasDerivAt_remainderDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt remainderDeriv ((x - 1) ^ 2 * (x + 8) / (x * (x + 2) ^ 3)) x := by
  have hd := (Real.hasDerivAt_log hx.ne').sub
    (((((hasDerivAt_id x).sub_const 1).const_mul (3 / 2)).mul
      ((hasDerivAt_id x).add_const 5)).div (((hasDerivAt_id x).add_const 2).pow 2)
        (pow_ne_zero 2 (by linarith : x + 2 ≠ 0)))
  convert hd using 1
  · rfl
  · dsimp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply]
    field_simp
    ring

/-- A rational lower bound for the scalar entropy integrand. -/
theorem scalar_lower {x : ℝ} (hx : 0 ≤ x) :
    (3 / 2 : ℝ) * (x - 1) ^ 2 / (x + 2) ≤ x * Real.log x - x + 1 := by
  have hc : ConvexOn ℝ (Ici 0) remainder := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
      (f' := remainderDeriv)
      (f'' := fun x => (x - 1) ^ 2 * (x + 8) / (x * (x + 2) ^ 3))
    · have hlin : ContinuousOn (fun x : ℝ => x * Real.log x - x + 1) (Ici 0) :=
        ((Real.continuous_mul_log.sub continuous_id).add continuous_const).continuousOn
      have hrat : ContinuousOn (fun x : ℝ => (3 / 2 : ℝ) * (x - 1) ^ 2 / (x + 2)) (Ici 0) := by
        have hnum : Continuous (fun x : ℝ => (3 / 2 : ℝ) * (x - 1) ^ 2) := by fun_prop
        have hden : Continuous (fun x : ℝ => x + 2) := by fun_prop
        exact hnum.continuousOn.div hden.continuousOn (fun x hx => by
          have hx0 : 0 ≤ x := hx
          linarith)
      exact hlin.sub hrat
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      exact (hasDerivAt_remainder hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      exact (hasDerivAt_remainderDeriv hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      positivity
  have hm := hc.isMinOn_of_rightDeriv_eq_zero
    (by norm_num : (1 : ℝ) ∈ interior (Ici 0))
    (show derivWithin remainder (Ioi 1) 1 = 0 from by
      rw [(hasDerivAt_remainder (by norm_num : (0 : ℝ) < 1)).hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ioi 1)]
      norm_num [remainderDeriv])
  have h := hm hx
  norm_num [remainder] at h
  linarith

/-- Homogeneous, support-aware form of the scalar lower bound. -/
theorem entropy_term_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsupport : q = 0 → p = 0) :
    (3 / 2 : ℝ) * (p - q) ^ 2 / (p + 2 * q) ≤
      p * (Real.log p - Real.log q) - p + q := by
  by_cases hq0 : q = 0
  · simp [hq0, hsupport hq0]
  have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  by_cases hp0 : p = 0
  · rw [hp0]
    field_simp
    nlinarith
  have h := mul_le_mul_of_nonneg_left (scalar_lower (div_nonneg hp hq)) hq
  rw [Real.log_div hp0 hq0] at h
  have he : q * ((3 / 2 : ℝ) * (p / q - 1) ^ 2 / (p / q + 2)) =
      (3 / 2 : ℝ) * (p - q) ^ 2 / (p + 2 * q) := by field_simp
  rw [he] at h
  convert h using 1
  field_simp

/-- Pointwise Young inequality underlying the density version of Pinsker. -/
theorem young_entropy {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsupport : q = 0 → p = 0) :
    2 * s * |p - q| ≤
      2 * (p * (Real.log p - Real.log q) - p + q) + s ^ 2 / 3 * (p + 2 * q) := by
  have h := entropy_term_lower hp hq hsupport
  by_cases hz : p + 2 * q = 0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0, hq0]
  have hpos : 0 < p + 2 * q := by positivity
  have he : |p - q| ^ 2 = (p - q) ^ 2 := sq_abs _
  have hs := sq_nonneg (|p - q| - s * (p + 2 * q) / 3)
  apply (mul_le_mul_iff_left₀ hpos).mp
  have h' := (div_le_iff₀ hpos).mp h
  nlinarith

/-- Pinsker's inequality, with the sharp constant `2`, for arbitrary real
nonnegative probability densities. The support premise is explicit at zero
reference density, and no L² premise is imposed. -/
theorem integral_abs_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    {f q : Ω → ℝ} (hf : Integrable f m) (hq : Integrable q m)
    (hf0 : ∀ᵐ x ∂m, 0 ≤ f x) (hq0 : ∀ᵐ x ∂m, 0 ≤ q x)
    (hsupport : ∀ᵐ x ∂m, q x = 0 → f x = 0)
    (hf1 : (∫ x, f x ∂m) = 1) (hq1 : (∫ x, q x ∂m) = 1)
    (hKL : Integrable (fun x => f x * (Real.log (f x) - Real.log (q x))) m) :
    (∫ x, |f x - q x| ∂m) ^ 2 ≤
      2 * ∫ x, f x * (Real.log (f x) - Real.log (q x)) ∂m := by
  let L : ℝ := ∫ x, |f x - q x| ∂m
  have h := integral_mono_ae (((hf.sub hq).abs).const_mul (2 * L))
    (((hKL.sub hf).add hq).const_mul 2 |>.add ((hf.add (hq.const_mul 2)).const_mul (L ^ 2 / 3)))
    (by filter_upwards [hf0, hq0, hsupport] with x hx hy hz; exact young_entropy hx hy hz)
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add
      (f := fun x => 2 * (f x * (Real.log (f x) - Real.log (q x)) - f x + q x))
      (g := fun x => L ^ 2 / 3 * (f x + 2 * q x))
      (((hKL.sub hf).add hq).const_mul 2)
      ((hf.add (hq.const_mul 2)).const_mul (L ^ 2 / 3)), integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_add (f := f) (g := fun x => 2 * q x) hf (hq.const_mul 2), integral_const_mul,
    integral_add (f := fun x => f x * (Real.log (f x) - Real.log (q x)) - f x) (g := q)
      (hKL.sub hf) hq,
    integral_sub hKL hf, hf1, hq1] at h
  change 2 * L * L ≤ _ at h
  nlinarith

end Collatz.TiltedSyracuseLaws.Pinsker
