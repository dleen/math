import MathlibExt.NumberTheory.NishiokaMahlerRationality
import DleenMath.IntervalEndpoints.MorseCertificate
import DleenMath.IntervalEndpoints.MorseGaps
import DleenMath.IntervalEndpoints.MahlerTranscendence
import DleenMath.IntervalEndpoints.MahlerMorseGaps

/-!
# The Thue–Morse series and Nishioka's rationality theorem

The series here uses exactly the coefficients of `morseProduct`. Nishioka's
imported theorem proves transcendence of the all-minus *formal function* over
`ℂ[X]`. The real reciprocal-point results are proved separately, and the
real products and paired values are transcendental by the complexity criterion.
The calendar-word results include the bounded-orbit exclusion. Neither the formal
theorem nor the real-value results assert irrationality of the 2-adic values
at `(2/p)^s` in Paper 18's full finite certificate.
-/

namespace DleenMath.IntervalEndpoints
open Polynomial
open scoped PowerSeries

/-- The formal series with the coefficients of the signed Morse product. -/
noncomputable def morseFormalSeries (c : ℕ → ℤ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (morseSign c n : ℂ)

@[simp] theorem morseFormalSeries_coeff (c : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (morseFormalSeries c) = (morseSign c n : ℂ) := by
  simp [morseFormalSeries]

/-- The formal series specializes to the convergent product already used in
the paired-gap formula. Convergence is included in `morse_product_eq_series`. -/
theorem morseProduct_eq_formalSeries_sum
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (z : ℂ) (hz : ‖z‖ < 1) :
    morseProduct c z = ∑' n : ℕ, PowerSeries.coeff n (morseFormalSeries c) * z ^ n := by
  simpa only [morseFormalSeries_coeff] using morse_product_eq_series c hc z hz

/-- The all-minus Morse series, also called the Thue–Morse series. -/
noncomputable def thueMorseSeries : PowerSeries ℂ :=
  morseFormalSeries (fun _ => -1)

/-- The polynomial in the primitive certificate is exactly the first sixteen
coefficients of the infinite all-minus Morse function. -/
theorem thueMorseSeries_prefix_sixteen :
    PowerSeries.trunc 16 thueMorseSeries =
      mahlerMinusPolynomial.map (Int.castRingHom ℂ) := by
  have ht := PowerSeries.eval₂_trunc_eq_sum_range (S := ℂ[X])
    X C 16 thueMorseSeries
  simp only [Polynomial.eval₂_C_X, thueMorseSeries, morseFormalSeries_coeff,
    map_intCast] at ht
  have hp := morse_finite_product (F := ℂ[X]) (fun _ => -1) X 4
  have hprod : (∏ k ∈ Finset.range 4, (1 + ((-1 : ℤ) : ℂ[X]) * X ^ (2 ^ k))) =
      mahlerMinusPolynomial.map (Int.castRingHom ℂ) := by
    norm_num [Finset.prod_range_succ, mahlerMinusPolynomial, sub_eq_add_neg]
  change (∏ k ∈ Finset.range 4, (1 + ((-1 : ℤ) : ℂ[X]) * X ^ (2 ^ k))) =
    ∑ j ∈ Finset.range 16, (morseSign (fun _ => -1) j : ℂ[X]) * X ^ j at hp
  exact ht.trans (hp.symm.trans hprod)

/-- The primitive auxiliary expression, interpreted in any commutative ring. -/
def mahlerMinusExpression {R : Type*} [CommRing R] (x U : R) : R :=
  (-117 + 220 * x + 192 * x ^ 2 - 352 * x ^ 3) +
    (393 - 89 * x - 696 * x ^ 2 - 112 * x ^ 3) * U +
    (-307 - 426 * x + 41 * x ^ 2 + 188 * x ^ 3) * U ^ 2 +
    (31 + 167 * x + 109 * x ^ 2 + 61 * x ^ 3) * U ^ 3

/-- The finite primitive certificate also holds for the *infinite* all-minus
series, not just its four-factor polynomial prefix. -/
theorem thueMorseSeries_primitive_identity :
    (PowerSeries.X : PowerSeries ℂ) ^ 16 ∣
      mahlerMinusExpression PowerSeries.X thueMorseSeries + 944 * PowerSeries.X ^ 15 := by
  let ρ : ℤ[X] →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.mapRingHom (Int.castRingHom ℂ))
  let T := ρ mahlerMinusPolynomial
  have hx : ρ X = PowerSeries.X := by simp [ρ]
  have hprefix : (PowerSeries.X : PowerSeries ℂ) ^ 16 ∣ thueMorseSeries - T := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    change PowerSeries.coeff n (thueMorseSeries -
      (mahlerMinusPolynomial.map (Int.castRingHom ℂ) : PowerSeries ℂ)) = 0
    rw [← thueMorseSeries_prefix_sixteen]
    simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hn]
  let Q : Polynomial (PowerSeries ℂ) := mahlerMinusExpression (C PowerSeries.X) X
  have hdiff : (PowerSeries.X : PowerSeries ℂ) ^ 16 ∣
      mahlerMinusExpression PowerSeries.X thueMorseSeries -
        mahlerMinusExpression PowerSeries.X T := by
    simpa [Q, mahlerMinusExpression] using
      hprefix.trans (Polynomial.sub_dvd_eval_sub thueMorseSeries T Q)
  have haux : ρ (mahlerMinusAuxiliary mahlerMinusPolynomial) =
      mahlerMinusExpression PowerSeries.X T := by
    simp only [mahlerMinusAuxiliary, map_add, map_sub, map_mul, map_pow,
      map_neg, map_ofNat, hx]
    rfl
  have hfinite : (PowerSeries.X : PowerSeries ℂ) ^ 16 ∣
      mahlerMinusExpression PowerSeries.X T + 944 * PowerSeries.X ^ 15 := by
    simpa only [map_pow, map_add, map_mul, map_ofNat, hx, haux] using
      (_root_.map_dvd ρ mahler_minus_primitive_identity)
  convert hdiff.add hfinite using 1; ring

/-- All sixteen primitive-certificate coefficients for the infinite function.
This transports `mahler_minus_primitive_identity` beyond its finite prefix. -/
theorem thueMorseSeries_coefficient_certificate (n : Fin 16) :
    PowerSeries.coeff n (mahlerMinusExpression PowerSeries.X thueMorseSeries) =
      if n.val = 15 then -944 else 0 := by
  have h := PowerSeries.X_pow_dvd_iff.mp thueMorseSeries_primitive_identity n n.isLt
  simp only [map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X_pow] at h
  split_ifs at h ⊢ with hn <;> linear_combination h

private theorem thueMorseSign_even (n : ℕ) :
    morseSign (fun _ => -1) (2 * n) = morseSign (fun _ => -1) n := by
  simpa using morseSign_block_factorization (fun _ => -1) 1 n 0 (by norm_num)

private theorem thueMorseSign_odd (n : ℕ) :
    morseSign (fun _ => -1) (2 * n + 1) = -morseSign (fun _ => -1) n := by
  have h := morseSign_block_factorization (fun _ => -1) 1 n 1 (by norm_num)
  have h1 : morseSign (fun _ => (-1 : ℤ)) 1 = -1 := by
    simpa using morseSign_two_pow (fun _ => (-1 : ℤ)) 0
  simpa [h1] using h

/-- The first-order Mahler equation for the actual all-minus coefficients. -/
theorem thueMorseSeries_functional_equation :
    thueMorseSeries = (1 - PowerSeries.X) *
      PowerSeries.expand 2 (by decide) thueMorseSeries := by
  ext n
  rw [sub_mul, one_mul]
  rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [show n = 2 * j by omega]
    cases j with
    | zero => simp [thueMorseSeries, morseFormalSeries]
    | succ j =>
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
      simp only [map_sub, PowerSeries.coeff_succ_X_mul]
      simp [PowerSeries.coeff_expand,
        thueMorseSeries, show ¬ 2 ∣ 2 * j + 1 by omega,
        show 2 * j + 1 + 1 = 2 * (j + 1) by omega, thueMorseSign_even]
  · rw [show n = 2 * j + 1 by omega]
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand,
      thueMorseSeries, thueMorseSign_odd, show ¬ 2 ∣ 2 * j + 1 by omega]

/-- The Thue–Morse series satisfies the exact predicate required by Nishioka. -/
theorem thueMorseSeries_is_twoMahler :
    MetaMathlibExt.IsKMahlerFunction 2 thueMorseSeries := by
  refine ⟨by decide, 1, ![1, X - 1], by simp, ?_, ?_⟩
  · change (X - 1 : ℂ[X]) ≠ 0
    intro h
    have := congrArg (Polynomial.eval (0 : ℂ)) h
    norm_num at this
  have hsubst (i : ℕ) : MetaMathlibExt.mahlerSubst thueMorseSeries 2 i =
      PowerSeries.expand (2 ^ i) (by positivity) thueMorseSeries := by
    ext n
    simp [MetaMathlibExt.mahlerSubst, PowerSeries.coeff_expand]
  change (∑ i : Fin 2, _) = 0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.coe_one, one_mul, Fin.val_zero, Fin.val_one, hsubst,
    pow_zero, PowerSeries.expand_one_apply, pow_one, Polynomial.coe_sub,
    Polynomial.coe_X]
  linear_combination thueMorseSeries_functional_equation

private theorem expand_polynomial_two (p : ℂ[X]) :
    PowerSeries.expand 2 (by decide) (p : PowerSeries ℂ) =
      (Polynomial.expand ℂ 2 p : ℂ[X]) := by
  ext n
  simp [PowerSeries.coeff_expand, Polynomial.coeff_expand (by decide : 0 < 2)]

private theorem rootMultiplicity_comp_sq_one (p : ℂ[X]) (hp : p ≠ 0) :
    (p.comp (X ^ 2)).rootMultiplicity 1 = p.rootMultiplicity 1 := by
  obtain ⟨r, hr, hroot⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 1
  have hr1 : r.eval 1 ≠ 0 := by
    simpa only [dvd_iff_isRoot, IsRoot.def] using hroot
  have hfactor : p.comp (X ^ 2) =
      ((X + 1) ^ p.rootMultiplicity 1 * r.comp (X ^ 2)) *
        (X - C 1) ^ p.rootMultiplicity 1 := by
    conv_lhs => rw [hr]
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    simp only [map_one]
    rw [show (X : ℂ[X]) ^ 2 - 1 = (X + 1) * (X - C 1) by simp only [map_one]; ring, mul_pow]
    simp only [map_one]
    ring
  have hres : (((X + 1) ^ p.rootMultiplicity 1 * r.comp (X ^ 2)) : ℂ[X]).eval 1 ≠ 0 := by
    simpa using mul_ne_zero (pow_ne_zero (p.rootMultiplicity 1) (by norm_num : (1 : ℂ) + 1 ≠ 0)) hr1
  have hres0 : ((X + 1) ^ p.rootMultiplicity 1 * r.comp (X ^ 2) : ℂ[X]) ≠ 0 := by
    intro h
    exact hres (by rw [h]; simp)
  rw [hfactor, rootMultiplicity_mul_X_sub_C_pow hres0,
    rootMultiplicity_eq_zero hres, zero_add]

/-- The all-minus Morse series is not a rational function.
The Mahler equation would make the multiplicity at `1` differ from itself by one. -/
theorem thueMorseSeries_not_rational :
    ¬ ∃ p q : ℂ[X], q ≠ 0 ∧ (q : PowerSeries ℂ) * thueMorseSeries = p := by
  rintro ⟨p, q, hq, hqp⟩
  have hF : thueMorseSeries ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 0) h
    simp [thueMorseSeries] at this
  have hp : p ≠ 0 := by
    intro h
    have hq' : (q : PowerSeries ℂ) ≠ 0 := by exact_mod_cast hq
    exact mul_ne_zero hq' hF (by simpa [h] using hqp)
  have hexp := congrArg (PowerSeries.expand 2 (by decide) (R := ℂ)) hqp
  rw [map_mul, expand_polynomial_two, expand_polynomial_two] at hexp
  have heq : Polynomial.expand ℂ 2 q * p =
      (1 - X) * Polynomial.expand ℂ 2 p * q := by
    apply Polynomial.coe_injective (R := ℂ)
    push_cast
    rw [← hqp, thueMorseSeries_functional_equation]
    calc
      _ = (1 - (PowerSeries.X : PowerSeries ℂ)) *
          (((Polynomial.expand ℂ 2 q : ℂ[X]) : PowerSeries ℂ) *
            PowerSeries.expand 2 (by decide) thueMorseSeries) * (q : PowerSeries ℂ) := by ring
      _ = _ := by rw [hexp]
  have hexpQ : Polynomial.expand ℂ 2 q ≠ 0 :=
    (Polynomial.expand_injective (by decide : 0 < 2)).ne hq
  have hexpP : Polynomial.expand ℂ 2 p ≠ 0 :=
    (Polynomial.expand_injective (by decide : 0 < 2)).ne hp
  have hlin : (1 - X : ℂ[X]) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (0 : ℂ)) h
    norm_num at this
  have hm := congrArg (fun r : ℂ[X] => r.rootMultiplicity 1) heq
  rw [rootMultiplicity_mul (mul_ne_zero hexpQ hp),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hlin hexpP) hq),
    rootMultiplicity_mul (mul_ne_zero hlin hexpP)] at hm
  have hexpR (r : ℂ[X]) (hr : r ≠ 0) :
      (Polynomial.expand ℂ 2 r).rootMultiplicity 1 = r.rootMultiplicity 1 := by
    simpa [Polynomial.expand_eq_comp_X_pow] using rootMultiplicity_comp_sq_one r hr
  have hlinR : (1 - X : ℂ[X]).rootMultiplicity 1 = 1 := by
    rw [show (1 - X : ℂ[X]) = C (-1) * (X - C 1) by simp only [map_neg, map_one]; ring,
      rootMultiplicity_C_mul (by norm_num), rootMultiplicity_X_sub_C_self]
  rw [hexpR q hq, hexpR p hp, hlinR] at hm
  omega

/-- Nishioka proves transcendence of the formal Thue–Morse function over `ℂ[X]`.
This statement deliberately makes no assertion about its values at points. -/
theorem thueMorseSeries_not_algebraic :
    ¬ ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧
      Polynomial.eval₂ (algebraMap (Polynomial ℂ) (PowerSeries ℂ)) thueMorseSeries P = 0 := by
  intro h
  exact thueMorseSeries_not_rational
    (MetaMathlibExt.nishioka_algebraic_kMahler_is_rational 2 thueMorseSeries
      thueMorseSeries_is_twoMahler h)

/-- The usual `Transcendental` formulation of the formal-function conclusion. -/
theorem thueMorseSeries_transcendental :
    Transcendental (Polynomial ℂ) thueMorseSeries :=
  thueMorseSeries_not_algebraic

/-- An unconditional special-value theorem for the all-minus product.
Its real-value proof uses the complexity criterion, separately from Nishioka. -/
theorem thueMorseProduct_reciprocal_transcendental (q : ℕ) (hq : 2 ≤ q) :
    Transcendental ℚ (morseProduct (fun _ => -1) (1 / (q : ℝ))) := by
  apply morseProduct_reciprocal_transcendental _ (by simp) _ q hq
  rintro ⟨K, hK⟩
  have := hK K le_rfl
  norm_num at this

/-- In particular every real all-minus reciprocal-integer value is irrational. -/
theorem thueMorseProduct_reciprocal_irrational (q : ℕ) (hq : 2 ≤ q) :
    Irrational (morseProduct (fun _ => -1) (1 / (q : ℝ))) :=
  (thueMorseProduct_reciprocal_transcendental q hq).irrational

end DleenMath.IntervalEndpoints
