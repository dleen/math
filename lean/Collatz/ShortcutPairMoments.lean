import Mathlib
import Collatz.ShortcutPairKernel
import Collatz.ShortcutPairGeometric

/-!
# One-step fractional moments of the actual six-row shortcut-pair kernel

The inequalities below concern the explicit deterministic `advance` kernel,
including signed integer offsets and its orientation-changing boundary row.
The arithmetic mean is over its two labels; no probability premise is used.
-/

namespace Collatz.ShortcutPair.Moments

noncomputable def c : ℝ := 13 / 25

noncomputable def normalizedMoment (p : State) : ℝ :=
  Real.sqrt (|(p.offset : ℝ)| / (3 : ℝ) ^ p.level)

noncomputable def weightedMoment (p : State) : ℝ :=
  c ^ p.level * Real.sqrt |(p.offset : ℝ)|

theorem c_pos : 0 < c := by norm_num [c]

theorem c_nonneg : 0 ≤ c := le_of_lt c_pos

theorem c_le_one : c ≤ 1 := by norm_num [c]

theorem normalizedMoment_nonneg (p : State) : 0 ≤ normalizedMoment p :=
  Real.sqrt_nonneg _

theorem weightedMoment_nonneg (p : State) : 0 ≤ weightedMoment p :=
  mul_nonneg (pow_nonneg c_nonneg _) (Real.sqrt_nonneg _)

@[simp]
theorem normalizedMoment_zero_level (D : ℤ) :
    normalizedMoment ⟨0, D⟩ = Real.sqrt |(D : ℝ)| := by simp [normalizedMoment]

@[simp]
theorem weightedMoment_zero_level (D : ℤ) :
    weightedMoment ⟨0, D⟩ = Real.sqrt |(D : ℝ)| := by simp [weightedMoment]

private theorem sqrt_linear {x y k t : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (h : y ≤ k ^ 2 * x + t ^ 2) : Real.sqrt y ≤ k * Real.sqrt x + t := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have hs : (k * Real.sqrt x) ^ 2 = k ^ 2 * x := by
      rw [mul_pow, Real.sq_sqrt hx]
    have hcross : 0 ≤ (k * Real.sqrt x) * t := by positivity
    nlinarith

private theorem sqrt_div_linear {A E P k : ℝ} (hA : 0 ≤ A) (hP : 0 < P)
    (hk : 0 ≤ k) (h : E ≤ k ^ 2 * A + P) :
    Real.sqrt (E / P) ≤ k * Real.sqrt (A / P) + 1 := by
  apply sqrt_linear (div_nonneg hA hP.le) hk (by norm_num)
  apply (div_le_iff₀ hP).mpr
  have hcancel : A / P * P = A := div_mul_cancel₀ _ hP.ne'
  nlinarith

private theorem abs_half {E A B : ℝ} (h : 2 * E = A + B) :
    2 * |E| ≤ |A| + |B| := by
  have ht := abs_add_le A B
  rw [← h, abs_mul] at ht
  norm_num at ht
  exact ht

/-- Absolute offset bound from the actual even-offset, even-base row. -/
theorem even_false_abs (D : ℤ) (hD : D % 2 = 0) :
    2 * |((D / 2 : ℤ) : ℝ)| ≤ |(D : ℝ)| := by
  have hi : 2 * (D / 2) = D := by omega
  have hr : (2 : ℝ) * ((D / 2 : ℤ) : ℝ) = (D : ℝ) := by exact_mod_cast hi
  have h := abs_half (E := ((D / 2 : ℤ) : ℝ)) (A := (D : ℝ)) (B := 0) (by linarith)
  simpa using h

/-- Absolute offset bound from the actual even-offset, odd-base row. -/
theorem even_true_abs (s : ℕ) (D : ℤ) (hD : D % 2 = 0) :
    2 * |(((3 * D + 1 - (3 : ℤ) ^ s) / 2 : ℤ) : ℝ)| ≤
      3 * |(D : ℝ)| + (3 : ℝ) ^ s := by
  have hr : (2 : ℝ) * (((3 * D + 1 - (3 : ℤ) ^ s) / 2 : ℤ) : ℝ) =
      3 * (D : ℝ) + 1 - (3 : ℝ) ^ s := by
    exact_mod_cast even_true_offset_exact s D hD
  have hp : (1 : ℝ) ≤ 3 ^ s := one_le_pow₀ (by norm_num)
  have h := abs_half (E := (((3 * D + 1 - (3 : ℤ) ^ s) / 2 : ℤ) : ℝ))
    (A := 3 * (D : ℝ)) (B := 1 - (3 : ℝ) ^ s) (by linarith)
  rw [abs_mul, abs_of_nonpos (by linarith : (1 : ℝ) - 3 ^ s ≤ 0)] at h
  norm_num at h
  linarith

/-- Absolute offset bound from the upward odd-offset row. -/
theorem odd_false_abs (D : ℤ) (hD : D % 2 ≠ 0) :
    2 * |(((3 * D + 1) / 2 : ℤ) : ℝ)| ≤ 3 * |(D : ℝ)| + 1 := by
  have hr : (2 : ℝ) * (((3 * D + 1) / 2 : ℤ) : ℝ) = 3 * (D : ℝ) + 1 := by
    exact_mod_cast odd_false_offset_exact D hD
  have h := abs_half (E := (((3 * D + 1) / 2 : ℤ) : ℝ))
    (A := 3 * (D : ℝ)) (B := 1) hr
  simpa [abs_mul] using h

/-- Absolute offset bound from the downward positive-level odd-offset row. -/
theorem odd_true_succ_abs (s : ℕ) (D : ℤ) (hD : D % 2 ≠ 0) :
    2 * |(((D - (3 : ℤ) ^ s) / 2 : ℤ) : ℝ)| ≤
      |(D : ℝ)| + (3 : ℝ) ^ s := by
  have hr : (2 : ℝ) * (((D - (3 : ℤ) ^ s) / 2 : ℤ) : ℝ) =
      (D : ℝ) - (3 : ℝ) ^ s := by
    exact_mod_cast odd_true_succ_offset_exact s D hD
  have h := abs_half (E := (((D - (3 : ℤ) ^ s) / 2 : ℤ) : ℝ))
    (A := (D : ℝ)) (B := -(3 : ℝ) ^ s) (by linarith)
  simpa [abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s)] using h

/-- Absolute offset bound from the orientation-changing zero-level row. -/
theorem odd_true_zero_abs (D : ℤ) (hD : D % 2 ≠ 0) :
    2 * |(((1 - 3 * D) / 2 : ℤ) : ℝ)| ≤ 3 * |(D : ℝ)| + 1 := by
  have hr : (2 : ℝ) * (((1 - 3 * D) / 2 : ℤ) : ℝ) = 1 - 3 * (D : ℝ) := by
    exact_mod_cast odd_true_zero_offset_exact D hD
  have h := abs_half (E := (((1 - 3 * D) / 2 : ℤ) : ℝ))
    (A := -(3 * (D : ℝ))) (B := 1) (by linarith)
  simpa [abs_mul] using h

private theorem norm_same_small (s : ℕ) (D E : ℤ)
    (h : 2 * |(E : ℝ)| ≤ |(D : ℝ)|) :
    normalizedMoment ⟨s, E⟩ ≤ (177 / 250 : ℝ) * normalizedMoment ⟨s, D⟩ + 1 := by
  apply sqrt_div_linear (abs_nonneg _) (pow_pos (by norm_num : (0 : ℝ) < 3) s) (by norm_num)
  have ha := abs_nonneg (D : ℝ)
  have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s
  nlinarith

private theorem norm_same_large (s : ℕ) (D E : ℤ)
    (h : 2 * |(E : ℝ)| ≤ 3 * |(D : ℝ)| + (3 : ℝ) ^ s) :
    normalizedMoment ⟨s, E⟩ ≤ (49 / 40 : ℝ) * normalizedMoment ⟨s, D⟩ + 1 := by
  apply sqrt_div_linear (abs_nonneg _) (pow_pos (by norm_num : (0 : ℝ) < 3) s) (by norm_num)
  have ha := abs_nonneg (D : ℝ)
  have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s
  nlinarith

private theorem norm_up (s : ℕ) (D E : ℤ)
    (h : 2 * |(E : ℝ)| ≤ 3 * |(D : ℝ)| + 1) :
    normalizedMoment ⟨s + 1, E⟩ ≤ (177 / 250 : ℝ) * normalizedMoment ⟨s, D⟩ + 1 := by
  have hP : (0 : ℝ) < 3 ^ s := pow_pos (by norm_num) s
  have hPone : (1 : ℝ) ≤ 3 ^ s := one_le_pow₀ (by norm_num)
  have hraw : |(E : ℝ)| / 3 ≤ (177 / 250 : ℝ) ^ 2 * |(D : ℝ)| + (3 : ℝ) ^ s := by
    nlinarith [abs_nonneg (D : ℝ)]
  have hb := sqrt_div_linear (abs_nonneg (D : ℝ)) hP (by norm_num : (0 : ℝ) ≤ 177 / 250) hraw
  simpa only [normalizedMoment, pow_succ, div_div, mul_comm] using hb

private theorem norm_down (s : ℕ) (D E : ℤ)
    (h : 2 * |(E : ℝ)| ≤ |(D : ℝ)| + (3 : ℝ) ^ s) :
    normalizedMoment ⟨s, E⟩ ≤ (49 / 40 : ℝ) * normalizedMoment ⟨s + 1, D⟩ + 1 := by
  have hP : (0 : ℝ) < 3 ^ s := pow_pos (by norm_num) s
  have hraw : |(E : ℝ)| ≤ (49 / 40 : ℝ) ^ 2 * (|(D : ℝ)| / 3) + (3 : ℝ) ^ s := by
    nlinarith [abs_nonneg (D : ℝ), hP]
  have hb := sqrt_div_linear (div_nonneg (abs_nonneg (D : ℝ)) (by norm_num)) hP
    (by norm_num : (0 : ℝ) ≤ 49 / 40) hraw
  simpa only [normalizedMoment, pow_succ, div_div, mul_comm] using hb

/-- Uniform normalized half-moment bound for the actual two-label kernel. -/
theorem normalizedMoment_mean (p : State) :
    (normalizedMoment (advance p false) + normalizedMoment (advance p true)) / 2 ≤
      (99 / 100 : ℝ) * normalizedMoment p + 1 := by
  rcases p with ⟨s, D⟩
  have hn := normalizedMoment_nonneg (⟨s, D⟩ : State)
  by_cases hD : D % 2 = 0
  · rw [advance_even_false s D hD, advance_even_true s D hD]
    have hf := norm_same_small s D (D / 2) (even_false_abs D hD)
    have ht := norm_same_large s D ((3 * D + 1 - (3 : ℤ) ^ s) / 2) (even_true_abs s D hD)
    linarith
  · rw [advance_odd_false s D hD]
    have hf := norm_up s D ((3 * D + 1) / 2) (odd_false_abs D hD)
    cases s with
    | zero =>
      rw [advance_odd_true_zero D hD]
      have ht := norm_up 0 D ((1 - 3 * D) / 2) (odd_true_zero_abs D hD)
      linarith
    | succ s =>
      rw [advance_odd_true_succ s D hD]
      have ht := norm_down s D ((D - (3 : ℤ) ^ s) / 2) (odd_true_succ_abs s D hD)
      linarith

private theorem sqrt_three_pow (s : ℕ) :
    Real.sqrt ((3 : ℝ) ^ s) = (Real.sqrt 3) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Real.sqrt_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s), ih, pow_succ]

theorem normalizedMoment_eq_div (p : State) :
    normalizedMoment p = Real.sqrt |(p.offset : ℝ)| / (Real.sqrt 3) ^ p.level := by
  rw [normalizedMoment, Real.sqrt_div (abs_nonneg _), sqrt_three_pow]

theorem c_sqrt_three_le_rho : c * Real.sqrt 3 ≤ Geometric.rho := by
  have hs : Real.sqrt 3 ≤ Geometric.rho / c := by
    apply Real.sqrt_le_iff.mpr
    norm_num [c, Geometric.rho]
  have h := mul_le_mul_of_nonneg_left hs c_nonneg
  calc
    c * Real.sqrt 3 ≤ c * (Geometric.rho / c) := h
    _ = Geometric.rho := by field_simp [ne_of_gt c_pos]

theorem weightedMoment_le_normalizedMoment (p : State) :
    weightedMoment p ≤ normalizedMoment p := by
  rw [normalizedMoment_eq_div]
  apply (le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) p.level)).mpr
  have hp : (c * Real.sqrt 3) ^ p.level ≤ 1 :=
    pow_le_one₀ (mul_nonneg c_nonneg (Real.sqrt_nonneg 3))
      (le_trans c_sqrt_three_le_rho Geometric.rho_le_one)
  calc
    weightedMoment p * (Real.sqrt 3) ^ p.level
        = (c * Real.sqrt 3) ^ p.level * Real.sqrt |(p.offset : ℝ)| := by
      simp only [weightedMoment, mul_pow]
      ring
    _ ≤ Real.sqrt |(p.offset : ℝ)| := by
      simpa using mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg |(p.offset : ℝ)|)

private theorem weighted_source_le (s : ℕ) :
    c ^ s * Real.sqrt ((3 : ℝ) ^ s) ≤ Geometric.rho ^ s := by
  rw [sqrt_three_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg c_nonneg (Real.sqrt_nonneg 3)) c_sqrt_three_le_rho s

private theorem c_pow_add_two_le_rho (s : ℕ) : c ^ (s + 2) ≤ Geometric.rho ^ s := by
  have hc : c ≤ Geometric.rho := by norm_num [c, Geometric.rho]
  have hp := pow_le_pow_left₀ c_nonneg hc s
  have htwo : c ^ 2 ≤ 1 := pow_le_one₀ c_nonneg c_le_one
  have h := mul_le_mul hp htwo (pow_nonneg c_nonneg 2) (pow_nonneg Geometric.rho_nonneg s)
  simpa [pow_add] using h

private theorem raw_small (D E : ℤ) (h : 2 * |(E : ℝ)| ≤ |(D : ℝ)|) :
    Real.sqrt |(E : ℝ)| ≤ (177 / 250 : ℝ) * Real.sqrt |(D : ℝ)| := by
  have hr := sqrt_linear (x := |(D : ℝ)|) (y := |(E : ℝ)|)
    (k := (177 / 250 : ℝ)) (t := 0) (abs_nonneg _) (by norm_num) (by norm_num)
    (by nlinarith [abs_nonneg (D : ℝ)])
  simpa using hr

private theorem raw_large (s : ℕ) (D E : ℤ)
    (h : 2 * |(E : ℝ)| ≤ 3 * |(D : ℝ)| + (3 : ℝ) ^ s) :
    Real.sqrt |(E : ℝ)| ≤ (49 / 40 : ℝ) * Real.sqrt |(D : ℝ)| + Real.sqrt ((3 : ℝ) ^ s) := by
  apply sqrt_linear (abs_nonneg _) (by norm_num) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s)]
  nlinarith [abs_nonneg (D : ℝ), pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s]

private theorem raw_up (D E : ℤ) (h : 2 * |(E : ℝ)| ≤ 3 * |(D : ℝ)| + 1) :
    Real.sqrt |(E : ℝ)| ≤ (49 / 40 : ℝ) * Real.sqrt |(D : ℝ)| + 1 := by
  apply sqrt_linear (abs_nonneg _) (by norm_num) (by norm_num)
  nlinarith [abs_nonneg (D : ℝ)]

private theorem raw_down (s : ℕ) (D E : ℤ)
    (h : 2 * |(E : ℝ)| ≤ |(D : ℝ)| + (3 : ℝ) ^ s) :
    Real.sqrt |(E : ℝ)| ≤ (177 / 250 : ℝ) * Real.sqrt |(D : ℝ)| + Real.sqrt ((3 : ℝ) ^ s) := by
  apply sqrt_linear (abs_nonneg _) (by norm_num) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s)]
  nlinarith [abs_nonneg (D : ℝ), pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s]

/-- The positive-level weighted drift bound for the actual two-label kernel. -/
theorem weightedMoment_mean_positive (p : State) (hs : 0 < p.level) :
    (weightedMoment (advance p false) + weightedMoment (advance p true)) / 2 ≤
      weightedMoment p + Geometric.rho ^ (p.level - 1) := by
  rcases p with ⟨s, D⟩
  have hs0 : 0 < s := hs
  have hR := Real.sqrt_nonneg |(D : ℝ)|
  by_cases hD : D % 2 = 0
  · rw [advance_even_false s D hD, advance_even_true s D hD]
    have hf := mul_le_mul_of_nonneg_left (raw_small D (D / 2) (even_false_abs D hD))
      (pow_nonneg c_nonneg s)
    have ht := mul_le_mul_of_nonneg_left
      (raw_large s D ((3 * D + 1 - (3 : ℤ) ^ s) / 2) (even_true_abs s D hD))
      (pow_nonneg c_nonneg s)
    have hsrc := weighted_source_le s
    have hrho : Geometric.rho ^ s ≤ Geometric.rho ^ (s - 1) := by
      rw [Geometric.rho_pow_pred hs0]
      simpa using mul_le_mul_of_nonneg_left Geometric.rho_le_one
        (pow_nonneg Geometric.rho_nonneg (s - 1))
    have hW : 0 ≤ c ^ s * Real.sqrt |(D : ℝ)| := mul_nonneg (pow_nonneg c_nonneg s) hR
    have hρ := pow_nonneg Geometric.rho_nonneg (s - 1)
    change (c ^ s * Real.sqrt |((D / 2 : ℤ) : ℝ)| +
      c ^ s * Real.sqrt |(((3 * D + 1 - (3 : ℤ) ^ s) / 2 : ℤ) : ℝ)|) / 2 ≤
        c ^ s * Real.sqrt |(D : ℝ)| + Geometric.rho ^ (s - 1)
    nlinarith
  · cases s with
    | zero => omega
    | succ s =>
      rw [advance_odd_false (s + 1) D hD, advance_odd_true_succ s D hD]
      have hf := mul_le_mul_of_nonneg_left
        (raw_up D ((3 * D + 1) / 2) (odd_false_abs D hD)) (pow_nonneg c_nonneg (s + 2))
      have ht := mul_le_mul_of_nonneg_left
        (raw_down s D ((D - (3 : ℤ) ^ s) / 2) (odd_true_succ_abs s D hD))
        (pow_nonneg c_nonneg s)
      have hsrcUp := c_pow_add_two_le_rho s
      have hsrcDown := weighted_source_le s
      have hW : 0 ≤ c ^ s * Real.sqrt |(D : ℝ)| := mul_nonneg (pow_nonneg c_nonneg s) hR
      change (c ^ (s + 1 + 1) * Real.sqrt |(((3 * D + 1) / 2 : ℤ) : ℝ)| +
        c ^ s * Real.sqrt |(((D - (3 : ℤ) ^ s) / 2 : ℤ) : ℝ)|) / 2 ≤
          c ^ (s + 1) * Real.sqrt |(D : ℝ)| + Geometric.rho ^ (s + 1 - 1)
      simp only [pow_succ, Nat.add_sub_cancel] at hf hsrcUp ⊢
      dsimp only [c] at hf ht hsrcUp hsrcDown hW ⊢
      nlinarith

/-- Boundary contraction includes the actual orientation-changing odd-base row. -/
theorem weightedMoment_mean_odd_boundary (D : ℤ) (hD : D % 2 ≠ 0) :
    (weightedMoment (advance ⟨0, D⟩ false) + weightedMoment (advance ⟨0, D⟩ true)) / 2 ≤
      (2 / 3 : ℝ) * Real.sqrt |(D : ℝ)| + 1 := by
  rw [advance_odd_false 0 D hD, advance_odd_true_zero D hD]
  have hf := mul_le_mul_of_nonneg_left
    (raw_up D ((3 * D + 1) / 2) (odd_false_abs D hD)) c_nonneg
  have ht := mul_le_mul_of_nonneg_left
    (raw_up D ((1 - 3 * D) / 2) (odd_true_zero_abs D hD)) c_nonneg
  have hR := Real.sqrt_nonneg |(D : ℝ)|
  norm_num [weightedMoment, c] at hf ht ⊢
  linarith

#print axioms c_pos
#print axioms c_nonneg
#print axioms c_le_one
#print axioms normalizedMoment_nonneg
#print axioms weightedMoment_nonneg
#print axioms normalizedMoment_zero_level
#print axioms weightedMoment_zero_level
#print axioms even_false_abs
#print axioms even_true_abs
#print axioms odd_false_abs
#print axioms odd_true_succ_abs
#print axioms odd_true_zero_abs
#print axioms normalizedMoment_mean
#print axioms normalizedMoment_eq_div
#print axioms c_sqrt_three_le_rho
#print axioms weightedMoment_le_normalizedMoment
#print axioms weightedMoment_mean_positive
#print axioms weightedMoment_mean_odd_boundary

end Collatz.ShortcutPair.Moments
