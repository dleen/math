import Mathlib

/-!
# Paper 20: exact arithmetic certificates

All closed computations in this file are checked by reduction in the kernel or
by rational arithmetic tactics. They are independent of trajectory enumeration.
These finite constants do not assert the universal analytic row construction.
-/

namespace Collatz.FlatCycles.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Section 4: `log₂(243/200) < 281/1000`, in integer form. -/
theorem amplitude_log_certificate :
    (243 : ℕ)^1000 < 200^1000 * 2^281 := by decide +kernel

/-- Section 4: the coarse support is narrower than one. -/
theorem coarse_support : (281/1000 : ℚ) + (243/100 - 1) * (100/69) / 3 < 1 := by norm_num

/-- Section 4: a certified rational lower slope. -/
theorem slope_lower : (2 : ℕ)^1054 < 3^665 := by decide +kernel

/-- Section 5: a certified rational upper slope. -/
theorem slope_upper : (3 : ℕ)^200 < 2^317 := by decide +kernel

/-- Section 4: the 41-grid Diophantine comparison. -/
theorem grid_powers : (2 : ℕ)^2664 < 3^1681 ∧ (3 : ℕ)^1681 < 2^2666 := by decide +kernel

theorem grid_coprime : Nat.Coprime 65 41 := by decide

theorem grid_width : (41 : ℚ) * (281/1000 + 1/32) < 13 := by norm_num

/-- Section 4: the exact bracket used to order the 32 jumps. -/
theorem arc_slope_powers : (2 : ℕ)^50508 < 3^31867 ∧ (3 : ℕ)^15601 < 2^24727 := by
  decide +kernel

/-- Section 4: enough slack to transport the support to the special arc. -/
theorem arc_transport :
    (243/100 : ℚ) < (1 - 1/2^31) * 2^52 / 3^32 := by norm_num

theorem arc_length_bracket :
    (1054/665 : ℚ) < 50508/31867 ∧
    (50508/31867 : ℚ) < 24727/15601 ∧
    (0 : ℚ) < 51 - 32*(24727/15601) ∧
    (51 - 32*(50508/31867) : ℚ) < 703/2500 := by norm_num

/-- The window majorant in the infinite amplitude tail. -/
def amplitudeWindow (z : ℚ) : ℚ := ((39/7)*z + 56) / (1054/665) + 1

theorem amplitude_window_base : amplitudeWindow 2380 = 4428097/527 := by
  norm_num [amplitudeWindow]

theorem amplitude_window_log : (2 * amplitudeWindow 2380)^10 < (2 : ℚ)^141 := by
  norm_num [amplitudeWindow]

theorem amplitude_base_margin :
    (2380 : ℚ) - (703/2500)*amplitudeWindow 2380 - 141/10 - 3 = 168559/1317500 := by
  norm_num [amplitudeWindow]

theorem amplitude_derivative_margin :
    1 - (39/7)/(1054/665)*((703/2500) + (3/2)/amplitudeWindow 2380) =
      (25445144219/2333607119000 : ℚ) := by norm_num [amplitudeWindow]

theorem amplitude_window_linear : (39/7 : ℚ)/(1054/665) < 4 ∧
    (56 : ℚ)/(1054/665) + 1 < 40 := by norm_num

/-- Section 4: the first octave and the induction ratio for `log₂ ℓ ≤ ℓ/6`. -/
theorem octave_bases : (60 : ℕ)^6 < 2^60 ∧ (61 : ℕ)^6 < 2*60^6 := by decide

theorem octave_margins :
    (5/6 : ℚ)*60 + 19/3 < 60 ∧
    (16 : ℚ) + 60/6 + (14/41)*((4*60+33)/3) < 60 ∧
    (1/6 : ℚ) + (14/41)*(4/3) < 1 := by norm_num

/-- Appendix A: the exponent certificate `λ^7 ρ^32 ≤ 1`. -/
theorem salikhov_exponent : (171108 : ℕ)^7 * 1431^32 ≤ 20000^32 := by decide +kernel

/-- Appendix A: the all-height bit constant. -/
theorem salikhov_bit_constant : 4 * (171108 : ℕ)^3 ≤ 2^55 := by decide

/-- The optional three-log transfer constant in the executable listing. -/
theorem three_log_constant :
    (2 : ℕ)^7 * 171108^21 * 25^32 ≤ 2^(63*7) * 6^32 := by decide +kernel

/-- Appendix A: the initial row determinant, expanded without a matrix tactic. -/
theorem initial_casoratian :
    (2269/70 : ℚ)*((25835759/480)*(105623208659/210) -
      (6372355/84)*(1712933923939/4800)) -
    (373/40)*((13096801/70)*(105623208659/210) -
      (6372355/84)*(86832961741/70)) +
    (92/7)*((13096801/70)*(1712933923939/4800) -
      (25835759/480)*(86832961741/70)) = 879/3136000 := by norm_num

/-- Section 5: the recurrence majorant for separated supports. -/
theorem spacing_characteristic :
    (691/500 : ℚ)^3 + 1 ≤ (691/500 : ℚ)^4 ∧
    (691/500 : ℚ)^32 ≤ 2^15 := by norm_num

theorem spacing_initial_majorant :
    ∀ t ∈ Finset.range 5, (t + 1 : ℚ) ≤ 2*(691/500 : ℚ)^t := by
  decide +kernel

/-- Section 5: the large-spacing window at its first index. -/
def spacingWindow (n : ℚ) : ℚ := (n+1)/(1054/665)+1

def spacingRanks (n : ℚ) : ℚ := (spacingWindow n - 1)*(317/200-1)+3

theorem spacing_window_base : spacingWindow 111979 = 37233877/527 ∧
    spacingWindow 111979 < (2 : ℚ)^17 := by norm_num [spacingWindow]

theorem spacing_tail_base :
    (3800 : ℚ) < 111979 - 57 - (39/7)*(18 + (15/32)*spacingRanks 111979) := by
  norm_num [spacingRanks, spacingWindow]

theorem spacing_tail_derivative :
    (3/100 : ℚ) < 1 - (39/7)*((15/32)*(317/200-1) + (3/2)/spacingWindow 111979)/(1054/665) := by
  norm_num [spacingWindow]

/-- Appendix A: the polynomial `P`, in the original coordinate. -/
def salikhovP (x : ℝ) : ℝ := (x-28)*(x-30)*(x-35)^2*(x-40)*(x-42)

def salikhovU (x : ℝ) : ℝ := x*(70-x)

def cubic (s : ℝ) : ℝ := s*(s-25)*(s-49)

theorem salikhov_coordinates (x : ℝ) :
    salikhovU x = 1225-(x-35)^2 ∧ salikhovP x = cubic ((x-35)^2) := by
  constructor <;> simp only [salikhovP, salikhovU, cubic] <;> ring

theorem salikhov_u_polynomial (x : ℝ) :
    salikhovP x = (1176-salikhovU x)*(1200-salikhovU x)*(1225-salikhovU x) := by
  unfold salikhovP salikhovU
  ring

theorem positive_lobe_expansion (v : ℝ) :
    3975*(1225-(v+53/5))^2 - 10^6*cubic (v+53/5) =
      824256-2934480*v+42203975*v^2-1000000*v^3 := by unfold cubic; ring

theorem negative_lobe_expansion (w : ℝ) :
    3975*(1225-(w+37))^2 + 10^6*cubic (w+37) =
      282092400-153444600*w+37003975*w^2+1000000*w^3 := by unfold cubic; ring

private theorem positive_quadratic (x : ℝ) :
    0 < 824256-2934480*x+27803975*x^2 := by
  nlinarith [sq_nonneg (2*27803975*x-2934480)]

private theorem negative_quadratic (x : ℝ) :
    0 < 282092400-153444600*x+25003975*x^2 := by
  nlinarith [sq_nonneg (2*25003975*x-153444600)]

/-- Appendix A: the entire positive lobe, rather than sampled values. -/
theorem positive_lobe {s : ℝ} (_hs0 : 0 ≤ s) (hs25 : s ≤ 25) :
    10^6*cubic s < 3975*(1225-s)^2 := by
  have he := positive_lobe_expansion (s-53/5)
  have hq := positive_quadratic (s-53/5)
  have hc := mul_nonneg (sq_nonneg (s-53/5)) (show 0 ≤ 25-s by linarith)
  have hs : s-53/5+53/5 = s := by ring
  rw [hs] at he
  nlinarith

/-- Appendix A: the entire negative lobe, rather than sampled values. -/
theorem negative_lobe {s : ℝ} (hs25 : 25 ≤ s) (_hs49 : s ≤ 49) :
    -(3975*(1225-s)^2) < 10^6*cubic s := by
  have he := negative_lobe_expansion (s-37)
  have hq := negative_quadratic (s-37)
  have hc := mul_nonneg (sq_nonneg (s-37)) (show 0 ≤ s-25 by linarith)
  have hs : s-37+37 = s := by ring
  rw [hs] at he
  nlinarith

/-- Appendix A: the uniform rational-function bound used for both integrals. -/
theorem salikhov_integrand_bound {x : ℝ} (hx35 : 35 ≤ x) (hx42 : x ≤ 42) :
    |salikhovP x / (salikhovU x)^2| < 3975/10^6 := by
  obtain ⟨hu, hp⟩ := salikhov_coordinates x
  have hs0 : 0 ≤ (x-35)^2 := sq_nonneg _
  have hs49 : (x-35)^2 ≤ 49 := by nlinarith
  have hupos : 0 < (salikhovU x)^2 := by nlinarith
  rw [abs_div, abs_of_pos hupos, div_lt_div_iff₀ hupos (by norm_num : (0 : ℝ) < 10^6)]
  have heq : |salikhovP x| * 10^6 = |10^6*salikhovP x| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10^6)]
    ring
  rw [heq, abs_lt]
  by_cases hs25 : (x-35)^2 ≤ 25
  · have hc : 0 ≤ cubic ((x-35)^2) := by
      unfold cubic
      have h1 : 0 ≤ ((x-35)^2-25)*((x-35)^2-49) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      nlinarith
    have hl := positive_lobe hs0 hs25
    rw [hp]
    constructor <;> nlinarith
  · have hc : cubic ((x-35)^2) ≤ 0 := by
      unfold cubic
      have h1 : 0 ≤ (x-35)^2*((x-35)^2-25) := mul_nonneg hs0 (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
    have hl := negative_lobe (le_of_not_ge hs25) hs49
    rw [hp]
    constructor <;> nlinarith

end Collatz.FlatCycles.Certificates
