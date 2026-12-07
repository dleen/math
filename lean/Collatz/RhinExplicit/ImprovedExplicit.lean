import Collatz.RhinExplicit.CellBounds
import Collatz.RhinExplicit.GeneratedCovers
import Collatz.RhinExplicit.LcmThree
import Collatz.RhinExplicit.LinFormBridge

/-!
# Explicit integer exponents eleven and ten from the frozen remainder covers

The complete rational cover producers, not the sample cells, instantiate the
accepted generic remainder/moment/row chain.  The production rows, determinant,
`ρ = 14/5` coefficient bound and Hanson prefactor `K = 1` are unchanged.

The closed linear-form bounds apply to every integer triple of Rhin height at
least two.  The existing `317/200` conversion gives `c = 895` and `820` at every
caller threshold `Q ≥ 2^15`.  A coarse `L ≤ 2k` conversion additionally gives
`c = 899` and `824` at every positive threshold `Q`; no finite low-height table
is required.  `Q = 0` cannot be included when the integer exponent is positive.

These suppliers alone assert no G-specific cycle exclusion.  New-source and
complete-cover acceptance, registration and axiom audit are separate gates.
-/

namespace Collatz
namespace RhinExplicit

open Erdos1135.NumberTheory.Rhin

noncomputable section

/-- Closed exponent-eleven grouped certificate at the frozen rate/cap,
Hanson prefactor one, and start eight. -/
def rhinCertificate11_unitLcm : GroupedGeometricSimultaneousLogApproximationCertificate :=
  rhinCertificateE11 rhinCoverE11 rangeLCM_le_three_pow

/-- Closed exponent-ten grouped certificate at the frozen rate/cap,
Hanson prefactor one, and start eight. -/
def rhinCertificate10_unitLcm : GroupedGeometricSimultaneousLogApproximationCertificate :=
  rhinCertificateE10 rhinCoverE10 rangeLCM_le_three_pow

/-- `D g (2E)^11`, where `D = 1296*12^14`, `g = (27063/500)^2`, and
`E = 6480*34^2*12^14`.  The constant is stated as an exact rational. -/
def rhinS11_unitLcm : ℚ :=
  1296 * 27063 ^ 2 * 14981760 ^ 11 * 12 ^ 168 / 250000

/-- The same second branch with exponent ten. -/
def rhinS10_unitLcm : ℚ :=
  1296 * 27063 ^ 2 * 14981760 ^ 10 * 12 ^ 154 / 250000

/-- Both scale-factor branches are checked explicitly; the first is not
silently discarded. -/
theorem rhinS11_unitLcm_branches :
    (1296 * (12 : ℝ) ^ 14) * ((27063 / 500 : ℝ) ^ 2) ^ 8 ≤
        (rhinS11_unitLcm : ℝ) ∧
      (1296 * (12 : ℝ) ^ 14) * (27063 / 500 : ℝ) ^ 2 *
          (2 * (6480 * (34 : ℝ) ^ 2 * (12 : ℝ) ^ 14)) ^ 11 =
        (rhinS11_unitLcm : ℝ) := by
  norm_num [rhinS11_unitLcm]

/-- Both exponent-ten scale-factor branches. -/
theorem rhinS10_unitLcm_branches :
    (1296 * (12 : ℝ) ^ 14) * ((27063 / 500 : ℝ) ^ 2) ^ 8 ≤
        (rhinS10_unitLcm : ℝ) ∧
      (1296 * (12 : ℝ) ^ 14) * (27063 / 500 : ℝ) ^ 2 *
          (2 * (6480 * (34 : ℝ) ^ 2 * (12 : ℝ) ^ 14)) ^ 10 =
        (rhinS10_unitLcm : ℝ) := by
  norm_num [rhinS10_unitLcm]

theorem rhinCertificate11_unitLcm_exponent : rhinCertificate11_unitLcm.exponent = 11 := rfl

theorem rhinCertificate10_unitLcm_exponent : rhinCertificate10_unitLcm.exponent = 10 := rfl

/-- The full maximum is bounded by the displayed rational constant. -/
theorem rhinCertificate11_unitLcm_scaleFactor_le :
    rhinCertificate11_unitLcm.scaleFactor ≤ (rhinS11_unitLcm : ℝ) := by
  unfold rhinCertificate11_unitLcm
    GroupedGeometricSimultaneousLogApproximationCertificate.scaleFactor
  norm_num [rhinCertificateE11, rhinCertificateFromCoverUnitLcm,
    rhinCertificateFromCover, rhinS11_unitLcm]

/-- The full exponent-ten maximum is bounded by the displayed constant. -/
theorem rhinCertificate10_unitLcm_scaleFactor_le :
    rhinCertificate10_unitLcm.scaleFactor ≤ (rhinS10_unitLcm : ℝ) := by
  unfold rhinCertificate10_unitLcm
    GroupedGeometricSimultaneousLogApproximationCertificate.scaleFactor
  norm_num [rhinCertificateE10, rhinCertificateFromCoverUnitLcm,
    rhinCertificateFromCover, rhinS10_unitLcm]

/-- Explicit exponent eleven for every integer triple of height at least
`2`; there is no unfilled cover or LCM hypothesis in this statement. -/
theorem rhinExplicit11_unitLcm (u₀ u₁ u₂ : ℤ)
    (hH : 2 ≤ linearFormHeight u₁ u₂) :
    1 ≤ 2 * (rhinS11_unitLcm : ℝ) * (linearFormHeight u₁ u₂ : ℝ) ^ 11 *
      |linearForm u₀ u₁ u₂| := by
  have h := grouped_one_le_explicit rhinCertificate11_unitLcm u₀ u₁ u₂ hH
  rw [rhinCertificate11_unitLcm_exponent] at h
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left rhinCertificate11_unitLcm_scaleFactor_le
        (by norm_num))
      (by positivity))
    (abs_nonneg _)

/-- Explicit exponent ten for every integer triple of height at least `2`. -/
theorem rhinExplicit10_unitLcm (u₀ u₁ u₂ : ℤ)
    (hH : 2 ≤ linearFormHeight u₁ u₂) :
    1 ≤ 2 * (rhinS10_unitLcm : ℝ) * (linearFormHeight u₁ u₂ : ℝ) ^ 10 *
      |linearForm u₀ u₁ u₂| := by
  have h := grouped_one_le_explicit rhinCertificate10_unitLcm u₀ u₁ u₂ hH
  rw [rhinCertificate10_unitLcm_exponent] at h
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left rhinCertificate10_unitLcm_scaleFactor_le
        (by norm_num))
      (by positivity))
    (abs_nonneg _)

set_option exponentiation.threshold 2048 in
/-- A closed power-of-two rendering of the exponent-eleven bound. -/
theorem rhinExplicit11_unitLcm_pow_two (u₀ u₁ u₂ : ℤ)
    (hH : 2 ≤ linearFormHeight u₁ u₂) :
    1 ≤ (2 : ℝ) ^ 888 * (linearFormHeight u₁ u₂ : ℝ) ^ 11 *
      |linearForm u₀ u₁ u₂| := by
  have hS : 2 * (rhinS11_unitLcm : ℝ) ≤ 2 ^ 888 := by norm_num [rhinS11_unitLcm]
  refine (rhinExplicit11_unitLcm u₀ u₁ u₂ hH).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hS (by positivity)) (abs_nonneg _)

set_option exponentiation.threshold 2048 in
/-- A closed power-of-two rendering of the exponent-ten bound. -/
theorem rhinExplicit10_unitLcm_pow_two (u₀ u₁ u₂ : ℤ)
    (hH : 2 ≤ linearFormHeight u₁ u₂) :
    1 ≤ (2 : ℝ) ^ 814 * (linearFormHeight u₁ u₂ : ℝ) ^ 10 *
      |linearForm u₀ u₁ u₂| := by
  have hS : 2 * (rhinS10_unitLcm : ℝ) ≤ 2 ^ 814 := by norm_num [rhinS10_unitLcm]
  refine (rhinExplicit10_unitLcm u₀ u₁ u₂ hH).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hS (by positivity)) (abs_nonneg _)

set_option exponentiation.threshold 2048 in
/-- Exact `317/200` conversion certificate, retaining `2S+1` rather than
replacing it by the older written recipe's `4S`. -/
theorem rhinS11_unitLcm_linForm_side :
    (2 * (rhinS11_unitLcm : ℝ) + 1) * (317 : ℝ) ^ 11 ≤
      (2 : ℝ) ^ 895 * 200 ^ 11 := by norm_num [rhinS11_unitLcm]

set_option exponentiation.threshold 2048 in
/-- Exact exponent-ten `317/200` conversion certificate. -/
theorem rhinS10_unitLcm_linForm_side :
    (2 * (rhinS10_unitLcm : ℝ) + 1) * (317 : ℝ) ^ 10 ≤
      (2 : ℝ) ^ 820 * 200 ^ 10 := by norm_num [rhinS10_unitLcm]

/-- Every caller threshold in the existing bridge's certified domain. -/
theorem linFormHyp_rhin11_unitLcm (Q : ℕ) (hQ : 2 ^ 15 ≤ Q) :
    Collatz.MussonGap.LinFormHyp Q 895 11 := by
  have h := linFormHyp_of_explicit (S := (rhinS11_unitLcm : ℝ))
    (by norm_num [rhinS11_unitLcm]) rhinExplicit11_unitLcm
    rhinS11_unitLcm_linForm_side (by norm_num)
  intro k L hk hL
  exact h k L (hQ.trans hk) hL

/-- Every caller threshold in the existing exponent-ten bridge domain. -/
theorem linFormHyp_rhin10_unitLcm (Q : ℕ) (hQ : 2 ^ 15 ≤ Q) :
    Collatz.MussonGap.LinFormHyp Q 820 10 := by
  have h := linFormHyp_of_explicit (S := (rhinS10_unitLcm : ℝ))
    (by norm_num [rhinS10_unitLcm]) rhinExplicit10_unitLcm
    rhinS10_unitLcm_linForm_side (by norm_num)
  intro k L hk hL
  exact h k L (hQ.trans hk) hL

/-! ### A table-free conversion valid at every positive threshold

The analytic argument below restates `linFormHyp_of_explicit` from
`LinFormBridge.lean`, replacing only its cutoff-dependent ratio by `L ≤ 2k`.
That ratio follows from `2^L < 2*3^k ≤ 2*4^k = 2^(2k+1)` and integrality of
`L`.  This costs a few bits in `c` but supplies every positive `Q` without
inventing a finite low-index certificate.  The original sharper suppliers
above remain available in their exact domain.
-/

private theorem two_pow_near_ratio {k L : ℕ} (hBig : 2 ^ L < 2 * 3 ^ k) :
    L ≤ 2 * k := by
  have h3 : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hUpper : 2 ^ L < 2 ^ (2 * k + 1) := by
    calc
      2 ^ L < 2 * 3 ^ k := hBig
      _ ≤ 2 * 4 ^ k := Nat.mul_le_mul_left 2 h3
      _ = 2 ^ (2 * k + 1) := by
        rw [pow_add, pow_mul]
        norm_num; omega
  by_contra hNot
  have hExp : 2 * k + 1 ≤ L := by omega
  have hLower : 2 ^ (2 * k + 1) ≤ 2 ^ L :=
    Nat.pow_le_pow_right (by norm_num) hExp
  omega

/-- Any explicit height-`2` bound supplies `LinFormHyp Q c e` for every
positive `Q`, with the coarse exact ratio certificate `(2S+1)*2^e ≤ 2^c`.
The exponent and the explicit constant remain parameters. -/
theorem linFormHyp_of_explicit_all_positive
    {S : ℝ} {Q e c : ℕ} (hS : 0 ≤ S) (hQ : 1 ≤ Q)
    (hBound : ∀ u₀ u₁ u₂ : ℤ, 2 ≤ linearFormHeight u₁ u₂ →
      1 ≤ 2 * S * (linearFormHeight u₁ u₂ : ℝ) ^ e * |linearForm u₀ u₁ u₂|)
    (hc : (2 * S + 1) * (2 : ℝ) ^ e ≤ (2 : ℝ) ^ c)
    (hc1 : 1 ≤ c) :
    Collatz.MussonGap.LinFormHyp Q c e := by
  intro k L hk hL
  have hk1 : 1 ≤ k := hQ.trans hk
  by_cases hBig : 2 * 3 ^ k ≤ 2 ^ L
  · have h1 : 2 ^ L ≤ 2 * (2 ^ L - 3 ^ k) := by omega
    have hc2 : 2 ≤ 2 ^ c := by
      calc
        (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc1
    have hke : 1 ≤ k ^ e := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ≤ 2 ^ c * k ^ e := by
      calc
        (2 : ℕ) = 2 * 1 := by norm_num
        _ ≤ 2 ^ c * k ^ e := Nat.mul_le_mul hc2 hke
    calc
      2 ^ L ≤ 2 * (2 ^ L - 3 ^ k) := h1
      _ ≤ 2 ^ c * k ^ e * (2 ^ L - 3 ^ k) := Nat.mul_le_mul_right _ h2
  · push Not at hBig
    have hkL : k ≤ L := by
      by_contra hlt
      push Not at hlt
      have h1 : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlt.le
      have h2 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
      omega
    have hRatio : L ≤ 2 * k := two_pow_near_ratio hBig
    have hThree : 3 ≤ (3 : ℕ) ^ k := by
      calc
        (3 : ℕ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have hL2 : 2 ≤ L := by
      by_contra hNot
      have hPow : (2 : ℕ) ^ L ≤ 2 ^ 1 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hPow
      omega
    set A : ℝ := (2 : ℝ) ^ L with hAdef
    set B : ℝ := (3 : ℝ) ^ k with hBdef
    have hBpos : 0 < B := by positivity
    have hAB : B < A := by
      have : ((3 ^ k : ℕ) : ℝ) < ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hL
      push_cast at this
      exact this
    have hlogA : Real.log A = L * Real.log 2 := Real.log_pow _ _
    have hlogB : Real.log B = k * Real.log 3 := Real.log_pow _ _
    have hlog : k * Real.log 3 < L * Real.log 2 := by
      rw [← hlogA, ← hlogB]
      exact Real.log_lt_log hBpos hAB
    set t : ℝ := L * Real.log 2 - k * Real.log 3 with htdef
    have htpos : 0 < t := by linarith
    have hexp : B * Real.exp t = A := by
      rw [htdef, Real.exp_sub, ← hlogA, ← hlogB, Real.exp_log hBpos,
        Real.exp_log (by linarith)]
      field_simp
    have h1t : B * (1 + t) ≤ A := by
      rw [← hexp]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) hBpos.le
    have hHeight : linearFormHeight (L : ℤ) (-(k : ℤ)) = L := by
      unfold linearFormHeight
      rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
      exact max_eq_left hkL
    have hForm : linearForm 0 (L : ℤ) (-(k : ℤ)) = t := by
      rw [htdef]
      unfold linearForm
      push_cast
      ring
    have hExplicit := hBound 0 (L : ℤ) (-(k : ℤ)) (by rw [hHeight]; exact hL2)
    rw [hHeight, hForm, abs_of_pos htpos] at hExplicit
    set C : ℝ := 2 * S * (L : ℝ) ^ e with hCdef
    have hC0 : 0 ≤ C := by positivity
    have hAmB : 0 ≤ A - B := by linarith
    have hBt : B * t ≤ A - B := by linarith
    have hBle : B ≤ C * (A - B) := by
      calc
        B = B * 1 := (mul_one _).symm
        _ ≤ B * (C * t) := mul_le_mul_of_nonneg_left hExplicit hBpos.le
        _ = C * (B * t) := by ring
        _ ≤ C * (A - B) := mul_le_mul_of_nonneg_left hBt hC0
    have hMain : A ≤ (C + 1) * (A - B) := by linarith
    have hLe1 : (1 : ℝ) ≤ (L : ℝ) ^ e :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))
    have hC1 : C + 1 ≤ (2 * S + 1) * (L : ℝ) ^ e := by
      rw [hCdef]
      linarith
    have step1 : A ≤ (2 * S + 1) * (L : ℝ) ^ e * (A - B) :=
      hMain.trans (mul_le_mul_of_nonneg_right hC1 hAmB)
    have hRatioR : (L : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hRatio
    have hLe : (L : ℝ) ^ e ≤ (2 : ℝ) ^ e * (k : ℝ) ^ e := by
      calc
        (L : ℝ) ^ e ≤ (2 * (k : ℝ)) ^ e :=
          pow_le_pow_left₀ (by positivity) hRatioR e
        _ = (2 : ℝ) ^ e * (k : ℝ) ^ e := by rw [mul_pow]
    have step2 : (2 * S + 1) * (L : ℝ) ^ e ≤ 2 ^ c * (k : ℝ) ^ e := by
      calc
        (2 * S + 1) * (L : ℝ) ^ e ≤
            (2 * S + 1) * ((2 : ℝ) ^ e * (k : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left hLe (by positivity)
        _ = ((2 * S + 1) * (2 : ℝ) ^ e) * (k : ℝ) ^ e := by ring
        _ ≤ (2 : ℝ) ^ c * (k : ℝ) ^ e :=
          mul_le_mul_of_nonneg_right hc (by positivity)
    have step3 : A ≤ 2 ^ c * (k : ℝ) ^ e * (A - B) :=
      step1.trans (mul_le_mul_of_nonneg_right step2 hAmB)
    have hCast :
        ((2 ^ L : ℕ) : ℝ) ≤ ((2 ^ c * k ^ e * (2 ^ L - 3 ^ k) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hL.le]
      push_cast
      rw [← hAdef, ← hBdef]
      exact step3
    exact_mod_cast hCast

set_option exponentiation.threshold 2048 in
/-- Coarse conversion certificate with no positive-index cutoff. -/
theorem rhinS11_unitLcm_all_positive_side :
    (2 * (rhinS11_unitLcm : ℝ) + 1) * (2 : ℝ) ^ 11 ≤
      (2 : ℝ) ^ 899 := by norm_num [rhinS11_unitLcm]

set_option exponentiation.threshold 2048 in
/-- Coarse exponent-ten conversion certificate with no positive-index cutoff. -/
theorem rhinS10_unitLcm_all_positive_side :
    (2 * (rhinS10_unitLcm : ℝ) + 1) * (2 : ℝ) ^ 10 ≤
      (2 : ℝ) ^ 824 := by norm_num [rhinS10_unitLcm]

/-- A supplier at every positive caller threshold, including `Q = 1`.
The looser constant avoids any finite low-index premise. -/
theorem linFormHyp_rhin11_unitLcm_all_positive (Q : ℕ) (hQ : 1 ≤ Q) :
    Collatz.MussonGap.LinFormHyp Q 899 11 :=
  linFormHyp_of_explicit_all_positive (S := (rhinS11_unitLcm : ℝ))
    (by norm_num [rhinS11_unitLcm]) hQ rhinExplicit11_unitLcm
    rhinS11_unitLcm_all_positive_side (by norm_num)

/-- The analogous exponent-ten supplier at every positive threshold. -/
theorem linFormHyp_rhin10_unitLcm_all_positive (Q : ℕ) (hQ : 1 ≤ Q) :
    Collatz.MussonGap.LinFormHyp Q 824 10 :=
  linFormHyp_of_explicit_all_positive (S := (rhinS10_unitLcm : ℝ))
    (by norm_num [rhinS10_unitLcm]) hQ rhinExplicit10_unitLcm
    rhinS10_unitLcm_all_positive_side (by norm_num)

end

end RhinExplicit
end Collatz
