import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

namespace Langlands.HypersurfaceConstant

open Finset
open scoped BigOperators

noncomputable section

/-- A window with finite support, described by the two parameters of the bump. -/
structure Window where
  length : ℝ
  shape : ℝ

def reshaped : Window := ⟨17 / 20, -1 / 25⟩
def logTwoWindow : Window := ⟨Real.log 2, -13 / 100⟩
def tensorWindow : Window := ⟨11 / 2, -13 / 100⟩

def bump (a u : ℝ) : ℝ :=
  if |u| ≤ 1 / 2 then Real.cos (Real.pi * u) + a * Real.cos (3 * (Real.pi * u))
  else 0

theorem bump_nonnegative {a u : ℝ} (ha : -(1 / 3) ≤ a) (hb : a ≤ 1 / 3) :
    0 ≤ bump a u := by
  unfold bump
  split_ifs with h
  · have hc : 0 ≤ Real.cos (Real.pi * u) := by
      obtain ⟨hl, hr⟩ := abs_le.mp h
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hl Real.pi_pos.le],
        by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hr Real.pi_pos.le]⟩
    have hc1 := Real.cos_le_one (Real.pi * u)
    have hs : Real.cos (Real.pi * u) ^ 2 ≤ 1 := by nlinarith
    rw [Real.cos_three_mul,
      show Real.cos (Real.pi * u) + a * (4 * Real.cos (Real.pi * u) ^ 3 -
          3 * Real.cos (Real.pi * u)) =
        Real.cos (Real.pi * u) * (1 - 3 * a + 4 * a * Real.cos (Real.pi * u) ^ 2) by ring]
    apply mul_nonneg hc
    by_cases hₐ : 0 ≤ a
    · nlinarith [mul_nonneg hₐ (sq_nonneg (Real.cos (Real.pi * u)))]
    · nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hₐ)) (sub_nonneg.mpr hs)]
  · exact le_rfl

def autocorrelation (a x : ℝ) : ℝ :=
  (∫ u : ℝ, bump a u * bump a (u + x)) / (∫ u : ℝ, bump a u ^ 2)

def window (w : Window) (t : ℝ) : ℝ :=
  autocorrelation w.shape (t / w.length) / Real.cosh (t / 2)

theorem autocorrelation_nonnegative {a : ℝ} (ha : -(1 / 3) ≤ a) (hb : a ≤ 1 / 3)
    (x : ℝ) : 0 ≤ autocorrelation a x := by
  apply div_nonneg
  · exact MeasureTheory.integral_nonneg fun _ =>
      mul_nonneg (bump_nonnegative ha hb) (bump_nonnegative ha hb)
  · exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _

theorem reshaped_window_nonnegative (t : ℝ) : 0 ≤ window reshaped t := by
  apply div_nonneg (autocorrelation_nonnegative (by norm_num [reshaped])
    (by norm_num [reshaped]) _) (Real.cosh_pos _).le


theorem autocorrelation_vanishes {a x : ℝ} (hx : 1 < |x|) : autocorrelation a x = 0 := by
  have hprod (u : ℝ) : bump a u * bump a (u + x) = 0 := by
    unfold bump
    split_ifs with h₁ h₂ h₂ <;> simp
    exfalso
    have h := abs_sub_le (u + x) 0 u
    rw [sub_zero, add_sub_cancel_left, abs_sub_comm 0 u, sub_zero] at h
    linarith
  unfold autocorrelation
  simp [hprod]

theorem reshaped_support {t : ℝ} (ht : (17 : ℝ) / 20 < |t|) :
    window reshaped t = 0 := by
  unfold window
  rw [autocorrelation_vanishes]
  · exact zero_div _
  · simp only [reshaped, abs_div, abs_of_nonneg (show 0 ≤ (17 : ℝ) / 20 by norm_num)]
    exact (lt_div_iff₀ (by norm_num)).2 (by linarith)

theorem reshaped_parameters : reshaped.length = 17 / 20 ∧ reshaped.shape = -1 / 25 := ⟨rfl, rfl⟩

theorem reshaped_log_support : Real.log 2 < reshaped.length ∧ reshaped.length < Real.log 3 := by
  constructor
  · exact Real.log_two_lt_d9.trans (by norm_num [reshaped])
  · apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).2
    exact (Real.exp_lt_exp.mpr (by norm_num [reshaped] : reshaped.length < 1)).trans
      Real.exp_one_lt_three

theorem tensor_exp_support : Real.exp tensorWindow.length < 245 := by
  have h₁ : Real.exp tensorWindow.length ^ 2 = Real.exp 1 ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num [tensorWindow]
  have h₂ : Real.exp 1 ^ 11 < (245 : ℝ)^2 := by
    exact (show Real.exp 1 ^ 11 ≤ (2.7182818286 : ℝ)^11 by gcongr; exact Real.exp_one_lt_d9.le).trans_lt
      (by norm_num)
  nlinarith [Real.exp_pos tensorWindow.length]

theorem window_at_zero {w : Window} (hn : (∫ u : ℝ, bump w.shape u ^ 2) ≠ 0) :
    window w 0 = 1 := by
  simp only [window, zero_div, Real.cosh_zero, div_one, autocorrelation, add_zero, ← pow_two]
  exact div_self hn

/-- Squared Fourier magnitude on the boundary of the strip, after cosh
cancellation and application of the convolution identity. -/
theorem boundary_fourier_nonnegative {L energy : ℝ} {fourierBump : ℂ}
    (hL : 0 ≤ L) (he : 0 ≤ energy) :
    0 ≤ L * ‖fourierBump‖ ^ 2 / energy :=
  div_nonneg (mul_nonneg hL (sq_nonneg _)) he

open scoped Interval in
def integratedCosine (s : ℝ) : ℝ :=
  if s = 0 then 1 else 2 * Real.sin (s / 2) / s

open scoped Interval in
theorem cosine_integral (s : ℝ) :
    (∫ u in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (s * u)) = integratedCosine s := by
  by_cases hs : s = 0
  · subst s
    norm_num [integratedCosine, intervalIntegral.integral_const]
  · rw [integratedCosine, ite_eq_right hs, eq_div_iff hs, mul_comm]
    rw [intervalIntegral.mul_integral_comp_mul_left (f := Real.cos) s, integral_cos]
    rw [show s * (-(1 / 2) : ℝ) = -(s/2) by ring,
      show s * (1 / 2 : ℝ) = s/2 by ring, Real.sin_neg]
    ring

open scoped Interval in
theorem cosine_product_integral (a b : ℝ) :
    (∫ u in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (a * u) * Real.cos (b * u)) =
      (integratedCosine (a - b) + integratedCosine (a + b)) / 2 := by
  have h u : Real.cos (a * u) * Real.cos (b * u) =
      2⁻¹ * (Real.cos ((a-b)*u) + Real.cos ((a+b)*u)) := by
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    cosine_integral, cosine_integral]
  · ring
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

open scoped Interval in
theorem bump_cosine_transform (a ξ : ℝ) :
    (∫ u in (-(1 / 2) : ℝ)..(1 / 2), bump a u * Real.cos (2 * Real.pi * ξ * u)) =
      (integratedCosine (Real.pi - 2 * Real.pi * ξ) +
        integratedCosine (Real.pi + 2 * Real.pi * ξ)) / 2 +
      a * ((integratedCosine (3 * Real.pi - 2 * Real.pi * ξ) +
        integratedCosine (3 * Real.pi + 2 * Real.pi * ξ)) / 2) := by
  have h (u : ℝ) (hu : u ∈ Set.uIcc (-(1 / 2) : ℝ) (1 / 2)) :
      bump a u * Real.cos (2 * Real.pi * ξ * u) =
        Real.cos (Real.pi * u) * Real.cos (2 * Real.pi * ξ * u) +
          a * (Real.cos ((3 * Real.pi) * u) * Real.cos (2 * Real.pi * ξ * u)) := by
    rw [Set.uIcc_of_le (by norm_num)] at hu
    rw [bump, ite_eq_left (abs_le.mpr hu), ← mul_assoc 3 Real.pi u]
    ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, cosine_product_integral, cosine_product_integral]
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The real Fourier integrand on the two boundary lines of the Weil strip. -/
theorem boundary_cosh_cancellation (g t : ℝ) :
    (g / Real.cosh (t / 2)) * Real.cosh (t / 2) = g :=
  div_mul_cancel₀ _ (Real.cosh_pos _).ne'

/-- Factoring the difference of Fourier squares costs at most two in the star norm. -/
theorem fourier_tensor_pointwise (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x ^ 2 - y ^ 2‖ ≤ 2 * ‖x - y‖ := by
  rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith [norm_add_le x y]

def gaussianError (v : ℝ) : ℝ := 1 / (15 * v) + 64 / (945 * v ^ 2) + 1 / 10 ^ 12

theorem gaussianError_antitone {v w : ℝ} (hv : 0 < v) (h : v ≤ w) :
    gaussianError w ≤ gaussianError v := by
  unfold gaussianError
  have hw := hv.trans_le h
  have hsq : v ^ 2 ≤ w ^ 2 := by gcongr
  have h₁ : 1 / (15 * w) ≤ 1 / (15 * v) := by gcongr
  have h₂ : 64 / (945 * w ^ 2) ≤ 64 / (945 * v ^ 2) := by gcongr
  linarith

theorem odd_gaussian_comparison {E θ θRight lo v : ℝ} (hlo : 0 < lo) (hlv : lo ≤ v)
    (hθ : θRight ≤ θ) (hE : θ - gaussianError v / 2 ≤ E) :
    θRight - gaussianError lo / 2 ≤ E := by
  linarith [gaussianError_antitone hlo hlv]

/-- Remove the central mass after comparison of the full archimedean expectations. -/
theorem even_gaussian_comparison {E Efull θ θRight g₀ μ₀ q₀ J₀ lo v : ℝ}
    (hlo : 0 < lo) (hlv : lo ≤ v) (hθ : θRight ≤ θ) (hθpos : 0 ≤ θRight)
    (hg : g₀ ≤ 1) (hgq : g₀ ≤ q₀)
    (hE : (1 - g₀) * θ + J₀ * g₀ - Real.pi * gaussianError v / 4 ≤ Efull)
    (hcentral : -(1 / 10^12 : ℝ) ≤ J₀ * g₀ - J₀ * μ₀) (hremove : E = Efull - J₀ * μ₀) :
    (1 - q₀) * θRight - Real.pi * gaussianError lo / 4 - 1 / 10^12 ≤ E := by
  have htail : (1 - q₀) * θRight ≤ (1 - g₀) * θ :=
    (mul_le_mul_of_nonneg_right (by linarith : 1 - q₀ ≤ 1 - g₀) hθpos).trans
      (mul_le_mul_of_nonneg_left hθ (sub_nonneg.mpr hg))
  have herror := mul_le_mul_of_nonneg_left (gaussianError_antitone hlo hlv) Real.pi_pos.le
  linarith

theorem tensor_gaussian_comparison {E θ θRight lo v : ℝ} (hlo : 0 < lo) (hlv : lo ≤ v)
    (hθ : θRight ≤ θ) (hE : θ - Real.pi * gaussianError v / 2 - 1 / 10^15 ≤ E) :
    θRight - Real.pi * gaussianError lo / 2 - 1 / 10^15 ≤ E := by
  have herror := mul_le_mul_of_nonneg_left (gaussianError_antitone hlo hlv) Real.pi_pos.le
  linarith

theorem rankinSelberg_pole_group {ι : Type*} (s : Finset ι) (m : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ m i) (slots : ℝ) (hslots : ∑ i ∈ s, m i ≤ slots) :
    ∑ i ∈ s, m i ^ 2 ≤ slots ^ 2 := by
  have hn := Finset.sum_nonneg h
  calc
    ∑ i ∈ s, m i ^ 2 ≤ ∑ i ∈ s, m i * (∑ j ∈ s, m j) := by
      apply sum_le_sum
      intro i hi
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := m) (fun j hj => h j hj) hi) (h i hi)
    _ = (∑ j ∈ s, m j) ^ 2 := by rw [← sum_mul, pow_two]
    _ ≤ slots ^ 2 := by gcongr

theorem rankinSelberg_normalized_pole {α ι : Type*} [DecidableEq α]
    (weights : Finset α) (constituents : Finset ι) (top : ι → α) (m : ι → ℝ)
    (h : α → ℝ) (β : ℝ) (_hβ : 0 < β)
    (hm : ∀ i ∈ constituents, 0 ≤ m i)
    (htop : ∀ i ∈ constituents, top i ∈ weights)
    (hslots : ∀ i ∈ weights, ∑ j ∈ constituents with top j = i, m j ≤ h i) :
    (∑ j ∈ constituents, m j ^ 2) / β ^ 2 ≤ ∑ i ∈ weights, (h i / β) ^ 2 := by
  rw [← sum_fiberwise_of_maps_to htop (fun j => m j ^ 2), sum_div]
  apply sum_le_sum
  intro i hi
  rw [div_pow]
  exact div_le_div_of_nonneg_right (rankinSelberg_pole_group _ m
    (fun j hj => hm j (mem_filter.mp hj).1) _ (hslots i hi)) (sq_nonneg β)

theorem pole_gaussian_comparison {ι : Type*} (A : Finset ι)
    (p q : ι → ℝ) (error : ℝ) (he : 0 ≤ error)
    (hp : ∀ i ∈ A, 0 ≤ p i) (hq : ∀ i ∈ A, 0 ≤ q i)
    (hmass : ∑ i ∈ A, (p i + q i) ≤ 2)
    (happrox : ∀ i ∈ A, |p i - q i| ≤ error / 2) :
    ∑ i ∈ A, p i ^ 2 ≤ (∑ i ∈ A, q i ^ 2) + error := by
  have hdiff : ∑ i ∈ A, (p i ^ 2 - q i ^ 2) ≤
      ∑ i ∈ A, (error / 2) * (p i + q i) := by
    apply sum_le_sum
    intro i hi
    rw [show p i ^ 2 - q i ^ 2 = (p i - q i) * (p i + q i) by ring]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (happrox i hi))
      (add_nonneg (hp i hi) (hq i hi))
  rw [sum_sub_distrib, ← mul_sum] at hdiff
  linarith [mul_le_mul_of_nonneg_left hmass (show 0 ≤ error / 2 by positivity)]

/-- Weighted Cauchy–Schwarz in the finite-prime part of the joint formula. -/
theorem weighted_prime_square {ι : Type*} (s : Finset ι) (c g : ι → ℝ) (z : ι → ℂ)
    (hg : ∀ i ∈ s, 0 < g i) (D : ℝ) (hD : 0 ≤ D)
    (hneg : D ≤ -(∑ i ∈ s, c i * (z i).re))
    (hden : 0 < ∑ i ∈ s, c i ^ 2 / g i) :
    D ^ 2 / (∑ i ∈ s, c i ^ 2 / g i) ≤ ∑ i ∈ s, g i * ‖z i‖ ^ 2 := by
  let a := fun i => -c i / Real.sqrt (g i)
  let b := fun i => Real.sqrt (g i) * (z i).re
  have h₁ : ∑ i ∈ s, a i * b i = -(∑ i ∈ s, c i * (z i).re) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    dsimp [a, b]
    field_simp [(Real.sqrt_pos.2 (hg i hi)).ne']
  have h₂ : ∑ i ∈ s, a i ^ 2 = ∑ i ∈ s, c i ^ 2 / g i := by
    apply sum_congr rfl
    intro i hi
    simp [a, div_pow, Real.sq_sqrt (hg i hi).le]
  have h₃ : ∑ i ∈ s, b i ^ 2 ≤ ∑ i ∈ s, g i * ‖z i‖ ^ 2 := by
    apply sum_le_sum
    intro i hi
    rw [show b i ^ 2 = g i * (z i).re ^ 2 by
      simp [b, mul_pow, Real.sq_sqrt (hg i hi).le]]
    apply mul_le_mul_of_nonneg_left _ (hg i hi).le
    rw [← sq_abs]
    gcongr
    exact Complex.abs_re_le_norm _
  apply (div_le_iff₀ hden).mpr
  have hcs := sum_mul_sq_le_sq_mul_sq s a b
  rw [h₂] at hcs
  rw [mul_comm]
  exact (show D ^ 2 ≤ (∑ i ∈ s, a i * b i) ^ 2 by rw [h₁]; gcongr).trans
    (hcs.trans (mul_le_mul_of_nonneg_left h₃ hden.le))

end

end Langlands.HypersurfaceConstant
