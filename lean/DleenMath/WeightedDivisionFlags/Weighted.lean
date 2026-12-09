import Mathlib

/-!
Paper 17, Part I: depth arithmetic and the quantitative savings argument.
The passage from native Tate lattices to a bound on fixed embeddings, and the
number-field different formula, are NOT asserted here. `local_bill` proves the
numerical consequence with both hypotheses visible in its statement.
-/

namespace DleenMath.WeightedDivisionFlags

open scoped BigOperators

noncomputable section

/-- Reciprocal of the two-displacement image order. -/
def displacementError (k : ℕ) : ℝ := ((3 : ℝ) ^ (4 * k - 1))⁻¹

def localBill (k : ℕ) : ℝ := (2 / 3 : ℝ) * (1 - displacementError k)

theorem displacement_index (k : ℕ) (hk : 1 ≤ k) :
    3 ^ (4 * k) / 3 = (3 : ℕ) ^ (4 * k - 1) := by
  simpa using Nat.pow_div (x := 3) (show 1 ≤ 4 * k by omega) (by norm_num)

/-- Smith type `(1,1,1,3)` has the claimed finite-depth cardinality. -/
theorem displacement_smith_card (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card ((Fin 3 → ZMod (3 ^ k)) × ZMod (3 ^ (k - 1))) =
      3 ^ (4 * k - 1) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

theorem displacementError_antitone : Antitone displacementError := by
  intro k l hkl
  dsimp [displacementError]
  apply (inv_le_inv₀ (by positivity : (0 : ℝ) < 3 ^ (4 * l - 1))
    (by positivity : (0 : ℝ) < 3 ^ (4 * k - 1))).mpr
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem localBill_mono : Monotone localBill := by
  intro k l hkl
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (displacementError_antitone hkl) _) (by norm_num)

theorem localBill_one : localBill 1 = (52 / 81 : ℝ) := by
  norm_num [localBill, displacementError]

theorem natural_depth_arithmetic {t T : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) :
    2 * T - (2 * t - 2) - 1 = 2 * (T - t) + 1 := by omega

theorem natural_depth_bill {t T : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) :
    (52 / 81 : ℝ) ≤ localBill (2 * T - (2 * t - 2) - 1) := by
  rw [natural_depth_arithmetic ht htT, ← localBill_one]
  exact localBill_mono (by omega)

theorem weight_gap {t u : ℕ} (ht : 1 ≤ t) (htu : t < u) :
    2 * t - 2 + 2 ≤ 2 * u - 2 := by omega

theorem age_exponent {J j T t : ℕ} (ht : 1 ≤ t) (hjt : J - j ≤ T - t)
    (htT : t ≤ T) :
    8 * (J - j) + 3 ≤ 4 * (2 * T - (2 * t - 2) - 1) - 1 := by
  rw [natural_depth_arithmetic ht htT]
  omega

/-- The numerical last step of the local different argument. -/
theorem local_bill {cost fixed : ℝ} (k : ℕ)
    (hfixed : fixed ≤ displacementError k)
    (hdifferent : (2 / 3 : ℝ) * (1 - fixed) ≤ cost) : localBill k ≤ cost := by
  dsimp [localBill]
  linarith

theorem borderline_bill {cost fixed : ℝ} (hf : fixed ≤ 1 / 3)
    (hd : (2 / 3 : ℝ) * (1 - fixed) ≤ cost) : (4 / 9 : ℝ) ≤ cost := by
  linarith

theorem seed31_depth : 52 - 46 - 1 = (5 : ℕ) ∧ 4 * 5 - 1 = (19 : ℕ) ∧
    52 - 50 - 1 = (1 : ℕ) := by norm_num

/-- Unnormalized geometrically decaying savings. -/
def savingsConvolution (ρ : ℝ) (d : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), ρ ^ (N - j) * d j

theorem savingsConvolution_succ (ρ : ℝ) (d : ℕ → ℝ) (N : ℕ) :
    savingsConvolution ρ d (N + 1) = ρ * savingsConvolution ρ d N + d (N + 1) := by
  unfold savingsConvolution
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have he : ∀ j ∈ Finset.range (N + 1),
      ρ ^ (N + 1 - j) * d j = ρ * (ρ ^ (N - j) * d j) := by
    intro j hj
    rw [show N + 1 - j = (N - j) + 1 by have := Finset.mem_range.mp hj; omega,
      pow_succ]
    ring
  rw [Finset.sum_congr rfl he]
  simp

/-- Finite convolution bound, proved without exchanging infinite series. -/
theorem sum_savingsConvolution_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (d : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j) (N : ℕ) :
    (1 - ρ) * (∑ j ∈ Finset.range (N + 1), savingsConvolution ρ d j) ≤
      ∑ j ∈ Finset.range (N + 1), d j := by
  have hexact : (1 - ρ) * (∑ j ∈ Finset.range (N + 1), savingsConvolution ρ d j) =
      (∑ j ∈ Finset.range (N + 1), d j) - ρ * savingsConvolution ρ d N := by
    induction N with
    | zero => simp [savingsConvolution]; ring
    | succ N ih =>
      rw [Finset.sum_range_succ (n := N + 1), mul_add, ih,
        Finset.sum_range_succ (n := N + 1), savingsConvolution_succ]
      ring
  rw [hexact]
  have hc : 0 ≤ savingsConvolution ρ d N := by
    exact Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hρ _) (hd j)
  nlinarith

/-- One increment is bounded by its logarithmic growth. -/
theorem increment_div_le_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  have hb := ha.trans_le hab
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have he : (b - a) / b = 1 - (b / a)⁻¹ := by field_simp
  rwa [he]

/-- The logarithmic increment telescope, including the initial mass. -/
theorem sum_relative_increments_le_log (S : ℕ → ℝ) (hpos : ∀ n, 0 < S n)
    (hmono : Monotone S) (N : ℕ) :
    1 + ∑ j ∈ Finset.range N, (S (j + 1) - S j) / S (j + 1) ≤
      1 + Real.log (S N / S 0) := by
  have hstep : (∑ j ∈ Finset.range N, (S (j + 1) - S j) / S (j + 1)) ≤
      Real.log (S N) - Real.log (S 0) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have := increment_div_le_log (hpos N) (hmono (Nat.le_succ N))
      linarith
  rw [Real.log_div (hpos N).ne' (hpos 0).ne']
  linarith

/-- Proposition `prop:budget`(2), the full finite logarithmic bound.
`d 0 = S 0` and `d (j+1) = S (j+1)-S j` bind the increments to the prefix.
The geometric upper bound on `e` is exactly the output required from part (1). -/
theorem logarithmic_savings_budget (S d e : ℕ → ℝ)
    (hpos : ∀ n, 0 < S n) (hmono : Monotone S)
    (hd₀ : d 0 = S 0) (hd : ∀ j, d (j + 1) = S (j + 1) - S j)
    {ρ c : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hc : 0 ≤ c)
    (he : ∀ J, e J ≤ c * savingsConvolution ρ d J / S J) (N : ℕ) :
    ∑ J ∈ Finset.range (N + 1), e J ≤
      c / (1 - ρ) * (1 + Real.log (S N / S 0)) := by
  let δ : ℕ → ℝ := fun j => d j / S j
  have hdnonneg : ∀ j, 0 ≤ d j := by
    intro j
    cases j with
    | zero => rw [hd₀]; exact (hpos 0).le
    | succ j => rw [hd]; exact sub_nonneg.mpr (hmono (Nat.le_succ j))
  have hδ : ∀ j, 0 ≤ δ j := fun j => div_nonneg (hdnonneg j) (hpos j).le
  have hnormalized (J : ℕ) : e J ≤ c * savingsConvolution ρ δ J := by
    apply (he J).trans
    rw [mul_div_assoc, savingsConvolution, Finset.sum_div, Finset.mul_sum,
      savingsConvolution, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    dsimp [δ]
    have hdiv : d j / S J ≤ d j / S j :=
      div_le_div_of_nonneg_left (hdnonneg j) (hpos j) (hmono hjJ)
    have hp : 0 ≤ c * ρ ^ (J - j) := mul_nonneg hc (pow_nonneg hρ _)
    simpa only [mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_left hdiv hp
  have hconv := sum_savingsConvolution_le hρ δ hδ N
  have hsumδ : (∑ j ∈ Finset.range (N + 1), δ j) ≤
      1 + Real.log (S N / S 0) := by
    rw [Finset.sum_range_succ']
    simp only [δ, hd] at *
    rw [hd₀, div_self (hpos 0).ne']
    simpa only [add_comm] using sum_relative_increments_le_log S hpos hmono N
  calc
    _ ≤ ∑ J ∈ Finset.range (N + 1), c * savingsConvolution ρ δ J :=
      Finset.sum_le_sum fun J _ => hnormalized J
    _ = c * ∑ J ∈ Finset.range (N + 1), savingsConvolution ρ δ J :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ c / (1 - ρ) * (1 + Real.log (S N / S 0)) := by
      have hden : 0 < 1 - ρ := sub_pos.mpr hρ1
      have hbound := hconv.trans hsumδ
      have hm := mul_le_mul_of_nonneg_left hbound hc
      apply (mul_le_mul_iff_left₀ hden).mp
      field_simp
      nlinarith

/-- Exact conversion from odd-clock age to geometric savings. -/
theorem displacementError_at_age (a : ℕ) :
    displacementError (2 * a + 1) = (1 / 27 : ℝ) * (1 / 6561 : ℝ) ^ a := by
  unfold displacementError
  rw [show 4 * (2 * a + 1) - 1 = 8 * a + 3 by omega, pow_add, pow_mul]
  simp only [mul_inv_rev]
  norm_num
  simpa only [one_div] using (inv_pow (6561 : ℝ) a).symm

theorem displacementError_le_age {a k : ℕ} (h : 2 * a + 1 ≤ k) :
    displacementError k ≤ (1 / 27 : ℝ) * (1 / 6561 : ℝ) ^ a := by
  rw [← displacementError_at_age]
  exact displacementError_antitone h

/-- Proposition `prop:budget`(1), as a finite weighted sum.  The inputs are
the individual local lower bounds; the summation and exact constants are proved. -/
theorem full_prefix_savings (d ε : ℕ → ℝ) (J : ℕ) {S C : ℝ}
    (hd : ∀ j ≤ J, 0 ≤ d j) (hS : S = ∑ j ∈ Finset.range (J + 1), d j)
    (herr : ∀ j ≤ J, ε j ≤ (1 / 27 : ℝ) * (1 / 6561 : ℝ) ^ (J - j))
    (hlower : (∑ j ∈ Finset.range (J + 1), (2 / 3 : ℝ) * (1 - ε j) * d j) ≤ C)
    (hupper : C ≤ (2 / 3 : ℝ) * S) :
    0 ≤ (2 / 3 : ℝ) * S - C ∧
      (2 / 3 : ℝ) * S - C ≤ (2 / 3 : ℝ) * (1 / 27) *
        savingsConvolution (1 / 6561) d J := by
  constructor
  · linarith
  · have heq : (2 / 3 : ℝ) * S -
        (∑ j ∈ Finset.range (J + 1), (2 / 3 : ℝ) * (1 - ε j) * d j) =
        (2 / 3 : ℝ) * ∑ j ∈ Finset.range (J + 1), ε j * d j := by
      rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsum : (∑ j ∈ Finset.range (J + 1), ε j * d j) ≤
        (1 / 27 : ℝ) * savingsConvolution (1 / 6561) d J := by
      rw [savingsConvolution, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hjJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (herr j hjJ) (hd j hjJ)
    have he := sub_le_sub_left hlower ((2 / 3 : ℝ) * S)
    rw [heq] at he
    nlinarith

/-- The exact constant `3^(-3)/(1-3^(-8))` in the logarithmic budget. -/
theorem paper_logarithmic_budget (S d e : ℕ → ℝ)
    (hpos : ∀ n, 0 < S n) (hmono : Monotone S)
    (hd₀ : d 0 = S 0) (hd : ∀ j, d (j + 1) = S (j + 1) - S j)
    (he : ∀ J, e J ≤ (1 / 27 : ℝ) * savingsConvolution (1 / 6561) d J / S J)
    (N : ℕ) :
    ∑ J ∈ Finset.range (N + 1), e J ≤
      (243 / 6560 : ℝ) * (1 + Real.log (S N / S 0)) := by
  have h := logarithmic_savings_budget S d e hpos hmono hd₀ hd
    (by norm_num : (0 : ℝ) ≤ 1 / 6561) (by norm_num : (1 / 6561 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 27) he N
  norm_num at h ⊢
  exact h

/-- A quadratic support bound makes the logarithmic budget `O(log(N+1))`. -/
theorem quadratic_support_log_bound {S₀ S C : ℝ} (h₀ : 0 < S₀) (hS : 0 < S)
    (hC : 0 < C) (N : ℕ) (hbound : S ≤ C * ((N : ℝ) + 1) ^ 2) :
    1 + Real.log (S / S₀) ≤ 1 + Real.log C - Real.log S₀ + 2 * Real.log ((N : ℝ) + 1) := by
  have hn : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlog := Real.log_le_log hS hbound
  rw [Real.log_mul hC.ne' (pow_pos hn 2).ne', Real.log_pow] at hlog
  rw [Real.log_div hS.ne' h₀.ne']
  norm_num at hlog
  linarith

end

end DleenMath.WeightedDivisionFlags
