import DleenCollatz.WholeDescentBenford.Fourier
import DleenCollatz.WholeDescentBenford.Analytic

/-! # Character variation and perturbed rotation sums -/

namespace Collatz.WholeDescentBenford

open Finset
open scoped Classical

theorem character_eq_fourier (h : ℤ) (x : ℝ) :
    character h x = fourier h (x : UnitAddCircle) := by
  simp only [fourier_coe_apply, character, Complex.ofReal_one, div_one]

theorem norm_character (h : ℤ) (x : ℝ) : ‖character h x‖ = 1 := by
  rw [character_eq_fourier, fourier_apply]
  exact Circle.norm_coe _

theorem character_add (h : ℤ) (x y : ℝ) :
    character h (x + y) = character h x * character h y := by
  unfold character
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem character_int (h z : ℤ) : character h z = 1 := by
  unfold character
  convert Complex.exp_int_mul_two_pi_mul_I (h * z) using 1
  push_cast
  ring

theorem character_fract (h : ℤ) (x : ℝ) : character h (Int.fract x) = character h x := by
  simp only [character_eq_fourier, AddCircle.coe_fract]

theorem character_nat_mul (h : ℤ) (k : ℕ) (x : ℝ) :
    character h ((k : ℝ) * x) = character h x ^ k := by
  unfold character
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Character variation is at most frequency times phase variation. -/
theorem character_variation (h : ℤ) (x y : ℝ) :
    ‖character h x - character h y‖ ≤ 2 * Real.pi * |(h : ℝ)| * |x - y| := by
  have heq : character h x - character h y = character h y *
      (Complex.exp (Complex.I * ((2 * Real.pi * (h : ℝ) * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one]
    unfold character
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [heq, norm_mul, norm_character, one_mul]
  have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (h : ℝ) * (x - y))
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hb

/-- The chord of a rotation is bounded below by four times the nearest-integer distance. -/
theorem character_chord_lower (x : ℝ) :
    4 * |x - (round x : ℤ)| ≤ ‖character 1 x - 1‖ := by
  let r : ℝ := x - (round x : ℤ)
  have hr : |r| ≤ 1 / 2 := abs_sub_round x
  have heq : character 1 x = Complex.exp (Complex.I * ((2 * Real.pi * r : ℝ) : ℂ)) := by
    have hc : character 1 x = character 1 r := by
      have h := character_add 1 r (round x : ℤ)
      rw [character_int, mul_one] at h
      simpa only [r, sub_add_cancel] using h
    rw [hc, character]
    congr 1
    push_cast
    ring
  rw [heq, Complex.norm_exp_I_mul_ofReal_sub_one]
  have harg : |Real.pi * r| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h := Real.mul_abs_le_abs_sin harg
  have heq' : 2 / Real.pi * |Real.pi * r| = 2 * |r| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp
  rw [heq'] at h
  have hsin : (2 * Real.pi * r) / 2 = Real.pi * r := by ring
  rw [hsin, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change 4 * |r| ≤ _
  linarith

/-- Geometric summation in the usual nearest-integer metric. -/
theorem weyl_sum_bound (ω : ℝ) (h N : ℕ) (hd : 0 < rotationDistance ω h) :
    ‖∑ k ∈ range N, character (h : ℤ) ((k : ℝ) * ω)‖ ≤
      1 / (2 * rotationDistance ω h) := by
  have hc : 4 * rotationDistance ω h ≤ ‖character (h : ℤ) ω - 1‖ := by
    have heq : character (h : ℤ) ω = character 1 ((h : ℝ) * ω) := by
      unfold character
      congr 1
      push_cast
      ring
    rw [heq]
    exact character_chord_lower _
  have hne : character (h : ℤ) ω ≠ 1 := by
    intro he
    rw [he, sub_self, norm_zero] at hc
    linarith
  simp_rw [character_nat_mul]
  apply (geometric_sum_bound _ (norm_character _ _) hne N).trans
  apply (div_le_div_iff₀ (by linarith : 0 < ‖character (h : ℤ) ω - 1‖)
    (by positivity : 0 < 2 * rotationDistance ω h)).mpr
  linarith

/-- Abel's bound for a rotation with an arbitrary finite phase perturbation.
The integer lift and the entry phase may depend on the whole trajectory. -/
theorem perturbed_rotation_sum_bound (ω θ : ℝ) (ρ : ℕ → ℝ) (z : ℕ → ℤ)
    (x : ℕ → ℝ) (N h : ℕ) (V : ℝ) (hd : 0 < rotationDistance ω h)
    (hlift : ∀ k < N, x k = θ + (k : ℝ) * ω + z k + ρ k)
    (hV : ∑ k ∈ range (N - 1), |ρ (k + 1) - ρ k| ≤ V) :
    ‖∑ k ∈ range N, character (h : ℤ) (x k)‖ ≤
      (1 + 2 * Real.pi * h * V) / (2 * rotationDistance ω h) := by
  have hsum : (∑ k ∈ range N, character (h : ℤ) (x k)) =
      character (h : ℤ) θ *
        ∑ k ∈ range N, character (h : ℤ) ((k : ℝ) * ω) * character (h : ℤ) (ρ k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [hlift k (mem_range.mp hk), character_add, character_add, character_add, character_int]
    ring
  rw [hsum, norm_mul, norm_character, one_mul]
  have hA : 0 ≤ 1 / (2 * rotationDistance ω h) := by positivity
  have hb := abel_sum_bound (fun k => character (h : ℤ) ((k : ℝ) * ω))
    (fun k => character (h : ℤ) (ρ k)) N _ hA
    (fun m _ => weyl_sum_bound ω h m hd) (by rw [norm_character])
  have hv : (∑ k ∈ range (N - 1),
      ‖character (h : ℤ) (ρ (k + 1)) - character (h : ℤ) (ρ k)‖) ≤
      2 * Real.pi * h * V := by
    calc
      _ ≤ ∑ k ∈ range (N - 1), 2 * Real.pi * h * |ρ (k + 1) - ρ k| := by
        apply sum_le_sum
        intro k hk
        simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h)] using character_variation h (ρ (k + 1)) (ρ k)
      _ = (2 * Real.pi * h) * ∑ k ∈ range (N - 1), |ρ (k + 1) - ρ k| := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)
  apply hb.trans
  have hm := mul_le_mul_of_nonneg_left (add_le_add_left hv 1) hA
  convert hm using 1 <;> ring

end Collatz.WholeDescentBenford
