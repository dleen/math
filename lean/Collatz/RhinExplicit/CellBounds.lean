import Collatz.RhinExplicit.CellCover
import Collatz.RhinExplicit.RhoCoefficient
import Collatz.RhinExplicit.Transference

/-!
# From a rational Rhin remainder cover to moments and row errors

The cover is an explicit input, not an assertion that either frozen table
has been accepted.  The production polynomial, square density, integer
rows, and determinant remain the archived objects.  The coefficient bound
at `ρ = 14/5` is unchanged: only the remainder rate and its floor-loss cap
are parameterised here.

For a supplied cover at `(r, Γ)`, the pointwise and width-one moment bounds
are `144 * 12^14 * Γ^2 * r^(2n)`.  An LCM bound with prefactor `K` then gives
row error factor `6480 * K * Γ^2 * 12^14` and decay `(3r)^2`, while row growth
stays `(27063/500)^2`.  The final certificate and transference are conditional
on the cover, the LCM bound, and the explicit contraction side condition.
-/

namespace Collatz
namespace RhinExplicit

open Erdos1135.NumberTheory.Rhin
open Polynomial MeasureTheory
open scoped BigOperators Interval

noncomputable section

/-- The square-shift bound uses only `x ≥ 1` and `j ≤ 2`, not a large-index
hypothesis. -/
private theorem pow_ratio_le_one_at
    {x : ℝ} (hx : 1 ≤ x) (n j : ℕ) (hj : j ≤ 2) :
    x ^ (2 * n + j) / x ^ (2 * n + 3) ≤ 1 := by
  have hExp : 2 * n + j ≤ 2 * n + 3 := by omega
  have hPow := pow_le_pow_right₀ hx hExp
  exact (div_le_one₀ (pow_pos (zero_lt_one.trans_le hx) _)).2 hPow

/-- Uniform pointwise remainder bound for each of the three production
shifts, at every natural index. -/
theorem literalRhinSquareIntegrand_abs_le_cover
    {r Γ : ℚ} (cover : RhinRemainderCover r Γ)
    (n j : ℕ) (hj : j ≤ 2) (x : ℝ) (hx : x ∈ Set.Icc (2 : ℝ) 4) :
    |literalRhinSquareIntegrand n j x| ≤
      144 * (12 : ℝ) ^ 14 * (Γ : ℝ) ^ 2 * (r : ℝ) ^ (2 * n) := by
  let A : ℝ := (12 : ℝ) ^ 7 * (Γ : ℝ)
  let base : ℝ := r
  have hBaseNonneg : 0 ≤ base := by
    dsimp only [base]
    exact_mod_cast cover.base_pos.le
  have hxPos : 0 < x := by linarith [hx.1]
  have hxOne : 1 ≤ x := by linarith [hx.1]
  have hH := literalRhinPolynomial_abs_le_cover cover n x hx
  have hHSq :
      |(literalRhinPolynomial n).eval₂ (Int.castRingHom ℝ) x| ^ 2 ≤
        (A * (base * x) ^ n) ^ 2 := by
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [A, base] using hH) 2
  have hNumerator :
      144 * x ^ j *
          |(literalRhinPolynomial n).eval₂ (Int.castRingHom ℝ) x| ^ 2 ≤
        144 * x ^ j * (A * (base * x) ^ n) ^ 2 := by
    gcongr
  have hRatio := pow_ratio_le_one_at hxOne n j hj
  calc
    |literalRhinSquareIntegrand n j x| =
        (144 * x ^ j *
          |(literalRhinPolynomial n).eval₂ (Int.castRingHom ℝ) x| ^ 2) /
            x ^ (2 * n + 3) := by
      simp only [literalRhinSquareIntegrand, abs_div, abs_mul, abs_pow,
        abs_of_nonneg hxPos.le]
      norm_num
    _ ≤ (144 * x ^ j * (A * (base * x) ^ n) ^ 2) /
          x ^ (2 * n + 3) :=
      div_le_div_of_nonneg_right hNumerator (pow_nonneg hxPos.le _)
    _ = 144 * A ^ 2 * base ^ (2 * n) *
          (x ^ (2 * n + j) / x ^ (2 * n + 3)) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      field_simp [hxPos.ne']
      ring
    _ ≤ 144 * A ^ 2 * base ^ (2 * n) * 1 := by
      exact mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = 144 * (12 : ℝ) ^ 14 * (Γ : ℝ) ^ 2 * (r : ℝ) ^ (2 * n) := by
      dsimp only [A, base]
      ring

/-- The `[2,3]` integral retains the pointwise envelope because its width is
one.  No extra continuity premise or sample-based extension is assumed. -/
theorem literalRhinSquareIntegrand_integral23_abs_le_cover
    {r Γ : ℚ} (cover : RhinRemainderCover r Γ)
    (n j : ℕ) (hj : j ≤ 2) :
    |∫ x in (2 : ℝ)..3, literalRhinSquareIntegrand n j x| ≤
      144 * (12 : ℝ) ^ 14 * (Γ : ℝ) ^ 2 * (r : ℝ) ^ (2 * n) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (2 : ℝ)) (b := 3)
    (C := 144 * (12 : ℝ) ^ 14 * (Γ : ℝ) ^ 2 * (r : ℝ) ^ (2 * n))
    (f := fun x : ℝ ↦ literalRhinSquareIntegrand n j x)
    (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      simpa only [Real.norm_eq_abs] using
        literalRhinSquareIntegrand_abs_le_cover cover n j hj x
          ⟨hx.1.le, hx.2.trans (by norm_num)⟩)
  have hWidth : |(3 : ℝ) - 2| = 1 := by norm_num
  rw [hWidth, mul_one] at h
  simpa only [Real.norm_eq_abs] using h

/-- The `[3,4]` integral also has width one, with the shared endpoint
included by the cover interface. -/
theorem literalRhinSquareIntegrand_integral34_abs_le_cover
    {r Γ : ℚ} (cover : RhinRemainderCover r Γ)
    (n j : ℕ) (hj : j ≤ 2) :
    |∫ x in (3 : ℝ)..4, literalRhinSquareIntegrand n j x| ≤
      144 * (12 : ℝ) ^ 14 * (Γ : ℝ) ^ 2 * (r : ℝ) ^ (2 * n) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (3 : ℝ)) (b := 4)
    (C := 144 * (12 : ℝ) ^ 14 * (Γ : ℝ) ^ 2 * (r : ℝ) ^ (2 * n))
    (f := fun x : ℝ ↦ literalRhinSquareIntegrand n j x)
    (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      simpa only [Real.norm_eq_abs] using
        literalRhinSquareIntegrand_abs_le_cover cover n j hj x
          ⟨(by linarith [hx.1]), hx.2⟩)
  have hWidth : |(4 : ℝ) - 3| = 1 := by norm_num
  rw [hWidth, mul_one] at h
  simpa only [Real.norm_eq_abs] using h

/-- The existing production moment, not a newly defined integral. -/
theorem literalRhinSquareMoment23_abs_le_cover
    {r Γ : ℚ} (cover : RhinRemainderCover r Γ) (n : ℕ) (j : Fin 3) :
    |literalRhinSquareMoment23 n j| ≤
      144 * (12 : ℝ) ^ 14 * (Γ : ℝ) ^ 2 * (r : ℝ) ^ (2 * n) := by
  have hj : (j : ℕ) ≤ 2 := by omega
  have hBound := literalRhinSquareIntegrand_integral23_abs_le_cover
    cover n (j : ℕ) hj
  have hIntegral :
      (∫ x in (2 : ℝ)..3,
          x ^ (j : ℕ) * literalRhinSquareDensity n x) =
        ∫ x in (2 : ℝ)..3, literalRhinSquareIntegrand n (j : ℕ) x := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact (literalRhinSquareIntegrand_eq_moment n j x).symm
  simpa only [literalRhinSquareMoment23, hIntegral] using hBound

/-- The second existing production moment. -/
theorem literalRhinSquareMoment34_abs_le_cover
    {r Γ : ℚ} (cover : RhinRemainderCover r Γ) (n : ℕ) (j : Fin 3) :
    |literalRhinSquareMoment34 n j| ≤
      144 * (12 : ℝ) ^ 14 * (Γ : ℝ) ^ 2 * (r : ℝ) ^ (2 * n) := by
  have hj : (j : ℕ) ≤ 2 := by omega
  have hBound := literalRhinSquareIntegrand_integral34_abs_le_cover
    cover n (j : ℕ) hj
  have hIntegral :
      (∫ x in (3 : ℝ)..4,
          x ^ (j : ℕ) * literalRhinSquareDensity n x) =
        ∫ x in (3 : ℝ)..4, literalRhinSquareIntegrand n (j : ℕ) x := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact (literalRhinSquareIntegrand_eq_moment n j x).symm
  simpa only [literalRhinSquareMoment34, hIntegral] using hBound

/-- Exact geometric identity supplying the base-three LCM factor. -/
theorem three_pow_scale_mul_remainder (r : ℝ) (n : ℕ) :
    (3 : ℝ) ^ literalRhinSquareScale n * r ^ (2 * n) =
      9 * ((3 * r) ^ 2) ^ n := by
  calc
    (3 : ℝ) ^ literalRhinSquareScale n * r ^ (2 * n) =
        (3 : ℝ) ^ 2 * (((3 : ℝ) ^ 2) ^ n * (r ^ 2) ^ n) := by
      rw [literalRhinSquareScale, pow_add, pow_mul, pow_mul]
      ring
    _ = (3 : ℝ) ^ 2 * ((3 : ℝ) ^ 2 * r ^ 2) ^ n := by rw [mul_pow]
    _ = 9 * ((3 * r) ^ 2) ^ n := by
      rw [mul_pow (3 : ℝ) r 2]
      norm_num

/-- Parameterised row error at the unchanged integer rows.  A real LCM
prefactor allows later reuse of a smaller prefactor at a later start. -/
theorem literalRhinSquareRows_error_le_cover
    {r Γ : ℚ} (cover : RhinRemainderCover r Γ)
    (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (hLCM : (rangeLCM (literalRhinSquareScale n) : ℝ) ≤
      K * 3 ^ literalRhinSquareScale n)
    (j : Fin 3) :
    3 *
          |((literalRhinSquareRows n j).denominator : ℝ) * logTwoDivThree -
            ((literalRhinSquareRows n j).numerator23 : ℝ)| +
        2 *
          |((literalRhinSquareRows n j).denominator : ℝ) * logFourDivThree -
            ((literalRhinSquareRows n j).numerator34 : ℝ)| ≤
      (6480 * K * (Γ : ℝ) ^ 2 * (12 : ℝ) ^ 14) *
        ((3 * (r : ℝ)) ^ 2) ^ n := by
  let C : ℝ := 144 * (12 : ℝ) ^ 14 * (Γ : ℝ) ^ 2
  let d : ℝ := (3 * (r : ℝ)) ^ 2
  have hScaledMoment (M : ℝ)
      (hM : |M| ≤ C * (r : ℝ) ^ (2 * n)) :
      |(rangeLCM (literalRhinSquareScale n) : ℝ) * M| ≤
        9 * K * C * d ^ n := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      (rangeLCM (literalRhinSquareScale n) : ℝ) * |M| ≤
          (K * 3 ^ literalRhinSquareScale n) *
            (C * (r : ℝ) ^ (2 * n)) := by
        exact mul_le_mul hLCM hM (abs_nonneg _)
          (mul_nonneg hK (by positivity))
      _ = K * C *
          ((3 : ℝ) ^ literalRhinSquareScale n * (r : ℝ) ^ (2 * n)) := by ring
      _ = 9 * K * C * d ^ n := by
        rw [three_pow_scale_mul_remainder]
        dsimp only [d]
        ring
  have h23Raw := hScaledMoment (literalRhinSquareMoment23 n j) (by
    dsimp only [C]
    exact literalRhinSquareMoment23_abs_le_cover cover n j)
  have h34Raw := hScaledMoment (literalRhinSquareMoment34 n j) (by
    dsimp only [C]
    exact literalRhinSquareMoment34_abs_le_cover cover n j)
  have h23 : |literalRhinSquareScaledMoment23 n j| ≤ 9 * K * C * d ^ n := by
    simpa only [literalRhinSquareScaledMoment23] using h23Raw
  have h34 : |literalRhinSquareScaledMoment34 n j| ≤ 9 * K * C * d ^ n := by
    simpa only [literalRhinSquareScaledMoment34] using h34Raw
  have hRows := literalRhinSquareRows_residuals_as_scaledMoments n j
  have h23Abs :
      |((literalRhinSquareRows n j).denominator : ℝ) * logTwoDivThree -
          ((literalRhinSquareRows n j).numerator23 : ℝ)| =
        |literalRhinSquareScaledMoment23 n j| := by
    rw [show
      ((literalRhinSquareRows n j).denominator : ℝ) * logTwoDivThree -
          ((literalRhinSquareRows n j).numerator23 : ℝ) =
        -(((literalRhinSquareRows n j).numerator23 : ℝ) -
          ((literalRhinSquareRows n j).denominator : ℝ) *
            logTwoDivThree) by ring,
      hRows.1, abs_neg]
  have h34Abs :
      |((literalRhinSquareRows n j).denominator : ℝ) * logFourDivThree -
          ((literalRhinSquareRows n j).numerator34 : ℝ)| =
        |literalRhinSquareScaledMoment34 n j| := by
    rw [show
      ((literalRhinSquareRows n j).denominator : ℝ) * logFourDivThree -
          ((literalRhinSquareRows n j).numerator34 : ℝ) =
        -(((literalRhinSquareRows n j).numerator34 : ℝ) -
          ((literalRhinSquareRows n j).denominator : ℝ) *
            logFourDivThree) by ring,
      hRows.2, neg_neg]
  rw [h23Abs, h34Abs]
  calc
    3 * |literalRhinSquareScaledMoment23 n j| +
        2 * |literalRhinSquareScaledMoment34 n j| ≤
      3 * (9 * K * C * d ^ n) + 2 * (9 * K * C * d ^ n) := by gcongr
    _ = (6480 * K * (Γ : ℝ) ^ 2 * (12 : ℝ) ^ 14) *
        ((3 * (r : ℝ)) ^ 2) ^ n := by
      dsimp only [C, d]
      ring

/-- Unchanged `ρ = 14/5` denominator estimate with a real LCM prefactor.
This restates the real-prefactor bridge in `Sharp.lean` without importing its
LCM ratio table; the coefficient theorem itself is reused unchanged. -/
theorem literalRhinSquareRows_denominator_le_rho_for_cover
    (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (hLCM : (rangeLCM (literalRhinSquareScale n) : ℝ) ≤
      K * 3 ^ literalRhinSquareScale n)
    (j : Fin 3) :
    |((literalRhinSquareRows n j).denominator : ℝ)| ≤
      (1296 * K * (12 : ℝ) ^ 14) * ((27063 / 500 : ℝ) ^ 2) ^ n := by
  have hDen : (literalRhinSquareRows n j).denominator =
      (rangeLCM (literalRhinSquareScale n) : ℤ) *
        (literalRhinSquareShiftPolynomial n j).coeff
          (literalRhinSquareScale n) := rfl
  rw [hDen, literalRhinSquareShiftPolynomial_coeff_at_scale]
  have hj : 2 * n ≤ literalRhinSquareScale n - (j : ℕ) := by
    have := j.isLt
    simp only [literalRhinSquareScale]
    omega
  have hC := literalRhinSquare_coeff_natAbs_le_rho n _ hj
  have hAbs :
      |(((literalRhinPolynomial n ^ 2).coeff
          (literalRhinSquareScale n - (j : ℕ)) : ℤ) : ℝ)| =
        (Int.natAbs ((literalRhinPolynomial n ^ 2).coeff
          (literalRhinSquareScale n - (j : ℕ))) : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
  push_cast
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 144), hAbs]
  calc
    (rangeLCM (literalRhinSquareScale n) : ℝ) *
        (144 * (Int.natAbs ((literalRhinPolynomial n ^ 2).coeff
          (literalRhinSquareScale n - (j : ℕ))) : ℝ)) ≤
        (K * 3 ^ literalRhinSquareScale n) *
          (144 * ((12 : ℝ) ^ 14 * (9021 / 500 : ℝ) ^ (2 * n))) :=
      mul_le_mul hLCM (mul_le_mul_of_nonneg_left hC (by norm_num))
        (by positivity) (mul_nonneg hK (by positivity))
    _ = 144 * (12 : ℝ) ^ 14 * K *
        ((3 : ℝ) ^ literalRhinSquareScale n * (9021 / 500 : ℝ) ^ (2 * n)) := by
      ring
    _ = (1296 * K * (12 : ℝ) ^ 14) * ((27063 / 500 : ℝ) ^ 2) ^ n := by
      rw [three_pow_scale_mul_rho]
      ring

/-- Squaring the positive unsquared contraction is exactly the grouped
certificate's growth-decay side condition. -/
theorem rhinCover_growth_decay
    (r : ℝ) (hr : 0 ≤ r) (e : ℕ)
    (h : (27063 / 500 : ℝ) * (3 * r) ^ e ≤ 1) :
    (27063 / 500 : ℝ) ^ 2 * ((3 * r) ^ 2) ^ e ≤ 1 := by
  have hNonneg : 0 ≤ (27063 / 500 : ℝ) * (3 * r) ^ e := by positivity
  have hSquare := pow_le_pow_left₀ hNonneg h 2
  have hRewrite :
      ((27063 / 500 : ℝ) * (3 * r) ^ e) ^ 2 =
        (27063 / 500 : ℝ) ^ 2 * ((3 * r) ^ 2) ^ e := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm e 2]
  rw [hRewrite] at hSquare
  simpa using hSquare

/-- For a nonnegative rate, the squared grouped contraction is equivalent
to the unsquared scalar certificate. -/
theorem rhinCover_growth_decay_iff
    (r : ℝ) (hr : 0 ≤ r) (e : ℕ) :
    (27063 / 500 : ℝ) ^ 2 * ((3 * r) ^ 2) ^ e ≤ 1 ↔
      (27063 / 500 : ℝ) * (3 * r) ^ e ≤ 1 := by
  constructor
  · intro h
    have hNonneg : 0 ≤ (27063 / 500 : ℝ) * (3 * r) ^ e := by positivity
    have hRewrite :
        ((27063 / 500 : ℝ) * (3 * r) ^ e) ^ 2 =
          (27063 / 500 : ℝ) ^ 2 * ((3 * r) ^ 2) ^ e := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm e 2]
    have hSquare : ((27063 / 500 : ℝ) * (3 * r) ^ e) ^ 2 ≤ 1 := by
      rw [hRewrite]
      exact h
    nlinarith
  · exact rhinCover_growth_decay r hr e

/-- Generic grouped certificate.  The start is explicit and at least `8`;
`start = 8`, `K = 1` recovers the requested initial instantiation.  A later
start/smaller LCM prefactor changes no remainder or determinant object. -/
def rhinCertificateFromCover
    {r Γ : ℚ} (cover : RhinRemainderCover r Γ)
    (K : ℝ) (hK : 0 < K) (start e : ℕ) (hStart : 8 ≤ start)
    (hLCM : ∀ n : ℕ, start ≤ n →
      (rangeLCM (literalRhinSquareScale n) : ℝ) ≤
        K * 3 ^ literalRhinSquareScale n)
    (hRate : 3 * (r : ℝ) < 1)
    (hExponent : (e : ℝ) ≤ 133 / 10)
    (hContraction : (27063 / 500 : ℝ) * (3 * (r : ℝ)) ^ e ≤ 1) :
    GroupedGeometricSimultaneousLogApproximationCertificate where
  rows := literalRhinSquareRows
  growth := (27063 / 500 : ℝ) ^ 2
  decay := (3 * (r : ℝ)) ^ 2
  denominatorFactor := 1296 * K * (12 : ℝ) ^ 14
  errorFactor := 6480 * K * (Γ : ℝ) ^ 2 * (12 : ℝ) ^ 14
  start := start
  exponent := e
  one_le_growth := by norm_num
  decay_pos := by
    have hr : 0 < (r : ℝ) := by exact_mod_cast cover.base_pos
    positivity
  decay_lt_one := by
    have hr : 0 ≤ (r : ℝ) := by exact_mod_cast cover.base_pos.le
    exact pow_lt_one₀ (mul_nonneg (by norm_num) hr) hRate (by norm_num)
  denominatorFactor_pos := by positivity
  errorFactor_pos := by
    have hΓ : 0 < (Γ : ℝ) := by exact_mod_cast cover.cost_pos
    positivity
  exponent_le := hExponent
  growth_decay := rhinCover_growth_decay (r : ℝ)
    (by exact_mod_cast cover.base_pos.le) e hContraction
  denominator_le := by
    intro n hn j
    exact literalRhinSquareRows_denominator_le_rho_for_cover K hK.le n (hLCM n hn) j
  error_le := by
    intro n hn j
    exact literalRhinSquareRows_error_le_cover cover K hK.le n (hLCM n hn) j
  determinant_ne := by
    intro n hn
    exact literalRhinSquareRows_det_ne_zero n (hStart.trans hn)

/-- The supplied cover/certificate gives the same existing integer-exponent
transference, with the exact maximum of both scale-factor branches. -/
theorem rhinExplicitFromCover
    {r Γ : ℚ} (cover : RhinRemainderCover r Γ)
    (K : ℝ) (hK : 0 < K) (start e : ℕ) (hStart : 8 ≤ start)
    (hLCM : ∀ n : ℕ, start ≤ n →
      (rangeLCM (literalRhinSquareScale n) : ℝ) ≤
        K * 3 ^ literalRhinSquareScale n)
    (hRate : 3 * (r : ℝ) < 1)
    (hExponent : (e : ℝ) ≤ 133 / 10)
    (hContraction : (27063 / 500 : ℝ) * (3 * (r : ℝ)) ^ e ≤ 1)
    (u₀ u₁ u₂ : ℤ) (hHeight : 2 ≤ linearFormHeight u₁ u₂) :
    1 ≤ 2 *
      (rhinCertificateFromCover cover K hK start e hStart hLCM
        hRate hExponent hContraction).scaleFactor *
      (linearFormHeight u₁ u₂ : ℝ) ^ e * |linearForm u₀ u₁ u₂| := by
  exact grouped_one_le_explicit
    (rhinCertificateFromCover cover K hK start e hStart hLCM
      hRate hExponent hContraction) u₀ u₁ u₂ hHeight

/-- Initial `start = 8`, `K = 1` certificate, conditional on a global natural
base-three LCM bound.  The existing `rangeLCM_le_three_pow` can supply this
premise; this module need not import its separate finite LCM table. -/
def rhinCertificateFromCoverUnitLcm
    {r Γ : ℚ} (cover : RhinRemainderCover r Γ)
    (hLCM : ∀ N : ℕ, rangeLCM N ≤ 3 ^ N) (e : ℕ)
    (hRate : 3 * (r : ℝ) < 1)
    (hExponent : (e : ℝ) ≤ 133 / 10)
    (hContraction : (27063 / 500 : ℝ) * (3 * (r : ℝ)) ^ e ≤ 1) :
    GroupedGeometricSimultaneousLogApproximationCertificate :=
  rhinCertificateFromCover cover 1 (by norm_num) 8 e (by omega)
    (by
      intro n hn
      have h : (rangeLCM (literalRhinSquareScale n) : ℝ) ≤
          (3 : ℝ) ^ literalRhinSquareScale n := by
        exact_mod_cast hLCM (literalRhinSquareScale n)
      simpa only [one_mul] using h)
    hRate hExponent hContraction

/-- A small exact side condition only: this is not the 55-cell cover. -/
theorem rhinE11_contraction :
    (27063 / 500 : ℝ) * (3 * (1159 / 5000 : ℝ)) ^ 11 ≤ 1 := by norm_num

/-- A small exact side condition only: this is not the 119-cell cover. -/
theorem rhinE10_contraction :
    (27063 / 500 : ℝ) * (3 * (559 / 2500 : ℝ)) ^ 10 ≤ 1 := by norm_num

/-- Exponent eleven, still conditional on the entire supplied 55-cell
certificate and the LCM bound; the sample cell cannot fill this input. -/
def rhinCertificateE11
    (cover : RhinRemainderCover (1159 / 5000) 34)
    (hLCM : ∀ N : ℕ, rangeLCM N ≤ 3 ^ N) :
    GroupedGeometricSimultaneousLogApproximationCertificate :=
  rhinCertificateFromCoverUnitLcm cover hLCM 11
    (by norm_num) (by norm_num) (by simpa using rhinE11_contraction)

/-- Exponent ten, still conditional on the entire supplied 119-cell
certificate and the LCM bound; no cycle exclusion is asserted here. -/
def rhinCertificateE10
    (cover : RhinRemainderCover (559 / 2500) 34)
    (hLCM : ∀ N : ℕ, rangeLCM N ≤ 3 ^ N) :
    GroupedGeometricSimultaneousLogApproximationCertificate :=
  rhinCertificateFromCoverUnitLcm cover hLCM 10
    (by norm_num) (by norm_num) (by simpa using rhinE10_contraction)

end

end RhinExplicit
end Collatz
