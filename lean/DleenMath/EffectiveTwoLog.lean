import BakerLean.Laurent.General
import BakerLean.Laurent.TwoThree
import BakerLean.Laurent.TwoThreeReduce
import BakerLinearForms

/-!
# Effective and qualitative bounds for the logarithms of 2 and 3
-/

namespace DleenMath.EffectiveTwoLog

private lemma complex_log_two : Complex.log 2 = (Real.log 2 : ℂ) := by
  exact (Complex.ofNat_log (n := 2)).symm

private lemma complex_log_three : Complex.log 3 = (Real.log 3 : ℂ) := by
  exact (Complex.ofNat_log (n := 3)).symm

private lemma log_relation_nat {K R : ℕ}
    (h : (K : ℝ) * Real.log 2 = R * Real.log 3) : K = 0 ∧ R = 0 := by
  have hp : (2 : ℕ) ^ K = 3 ^ R := by
    have he : (2 : ℝ) ^ K = 3 ^ R := by
      have hl : Real.log ((2 : ℝ) ^ K) = Real.log ((3 : ℝ) ^ R) := by
        simpa only [Real.log_pow] using h
      have hp2 : (2 : ℝ) ^ K ∈ Set.Ioi 0 := pow_pos (by norm_num : (0 : ℝ) < 2) K
      have hp3 : (3 : ℝ) ^ R ∈ Set.Ioi 0 := pow_pos (by norm_num : (0 : ℝ) < 3) R
      exact Real.log_injOn_pos hp2 hp3 hl
    exact_mod_cast he
  have hc : Nat.Coprime (2 ^ K) (3 ^ R) :=
    ((by decide : Nat.Coprime 2 3).pow_left K).pow_right R
  rw [hp, Nat.coprime_self] at hc
  have hR : R = 0 := by
    by_contra hn
    have := one_lt_pow₀ (by norm_num : (1 : ℕ) < 3) hn
    omega
  have hK : K = 0 := by
    rw [hR, pow_zero] at hp
    by_contra hn
    have := one_lt_pow₀ (by norm_num : (1 : ℕ) < 2) hn
    omega
  exact ⟨hK, hR⟩

private lemma log_relation_int (m n : ℤ)
    (h : (m : ℝ) * Real.log 2 + n * Real.log 3 = 0) : m = 0 ∧ n = 0 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg m <;>
    obtain ⟨b, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · push_cast at h
    have ha : (a : ℝ) = 0 := by
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    have hb : (b : ℝ) = 0 := by
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  · push_cast at h
    obtain ⟨ha, hb⟩ := log_relation_nat (K := a) (R := b) (by linarith)
    simp [ha, hb]
  · push_cast at h
    obtain ⟨ha, hb⟩ := log_relation_nat (K := a) (R := b) (by linarith)
    simp [ha, hb]
  · push_cast at h
    have ha : (a : ℝ) = 0 := by
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    have hb : (b : ℝ) = 0 := by
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    simp only [Int.neg_eq_zero, Int.natCast_eq_zero]
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private lemma log_two_three_independent :
    LinearIndependent ℚ ![Complex.log 2, Complex.log 3] := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hr := congrArg Complex.re hg
  simp [-Complex.ofNat_log, Fin.sum_univ_two, zsmul_eq_mul, Complex.mul_re,
    complex_log_two, complex_log_three] at hr
  obtain ⟨h0, h1⟩ := log_relation_int (g 0) (g 1) hr
  fin_cases i <;> assumption

/-- Baker's qualitative linear independence of `1`, `log 2`, and `log 3`
over the algebraic numbers, stated without a choice of number field. -/
theorem algebraic_linear_form_ne_zero (b₀ b₁ b₂ : ℂ)
    (h₀ : IsAlgebraic ℚ b₀) (h₁ : IsAlgebraic ℚ b₁) (h₂ : IsAlgebraic ℚ b₂)
    (hne : b₀ ≠ 0 ∨ b₁ ≠ 0 ∨ b₂ ≠ 0) :
    b₀ + b₁ * Complex.log 2 + b₂ * Complex.log 3 ≠ 0 := by
  have ha2 : IsAlgebraic ℚ (Complex.exp (Complex.log 2)) := by
    rw [Complex.exp_log (by norm_num)]
    exact isAlgebraic_natCast 2
  have ha3 : IsAlgebraic ℚ (Complex.exp (Complex.log 3)) := by
    rw [Complex.exp_log (by norm_num)]
    exact isAlgebraic_natCast 3
  have h := BakerLinearForms.Transcendence.baker_linear_forms_in_logarithms 2
    ![Complex.log 2, Complex.log 3] log_two_three_independent
    (by intro i; fin_cases i; exact ha2; exact ha3)
    b₀ ![b₁, b₂] h₀ (by intro i; fin_cases i <;> assumption) ?_
  · simpa [Fin.sum_univ_two, add_assoc] using h
  · rcases hne with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨0, h⟩
    · exact Or.inr ⟨1, h⟩

/-- The ratio `log 3 / log 2` is transcendental over `ℚ`, by Baker's theorem. -/
theorem log_three_div_log_two_transcendental :
    Transcendental ℚ (Real.log 3 / Real.log 2) := by
  intro halg
  have hc : IsAlgebraic ℚ ((Real.log 3 / Real.log 2 : ℝ) : ℂ) :=
    halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have h := algebraic_linear_form_ne_zero 0 (-(Real.log 3 / Real.log 2 : ℝ) : ℂ) 1
    (isAlgebraic_zero) hc.neg (isAlgebraic_one) (Or.inr (Or.inr one_ne_zero))
  apply h
  rw [complex_log_two, complex_log_three]
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have he : (0 : ℝ) + -(Real.log 3 / Real.log 2) * Real.log 2 + 1 * Real.log 3 = 0 := by
    field_simp
    ring
  exact_mod_cast he

private lemma linear_form_lower_bound_raw (K R : ℕ) (hne : K ≠ 0 ∨ R ≠ 0) :
    Real.exp (-(6090 * (4 + 2 * Real.log (13530 * ((max K R : ℕ) + 1 : ℝ))) ^ 2 +
      27060 * (4 + 2 * Real.log (13530 * ((max K R : ℕ) + 1 : ℝ))) + 2)) ≤
      |(K : ℝ) * Real.log 2 - R * Real.log 3| := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace ℚ))
  have hD : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hH (n : ℕ) (hn : 1 ≤ n) :
      Real.log (Height.mulHeight₁ (n : ℚ)) ≤ (n : ℝ) - 1 := by
    have ht := Laurent.mulHeight₁_natCast_le (K := ℚ) n hn
    rw [hD, pow_one] at ht
    exact (Real.log_le_log (by positivity) ht).trans
      (Real.log_le_sub_one_of_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)))
  have hl (n : ℕ) (hn : 0 < n) :
      Complex.exp (Real.log n : ℂ) = w.embedding (n : ℚ) := by
    rw [map_natCast, ← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hn)]
    simp
  have hr (a : ℚ) (ha : 1 < a) (n : ℕ) (hn : 0 < n) : a ^ n ≠ 1 :=
    (one_lt_pow₀ ha hn.ne').ne'
  have hΛ : (R : ℂ) * (Real.log 3 : ℂ) - K * (Real.log 2 : ℂ) ≠ 0 := by
    intro hz
    have he : (K : ℝ) * Real.log 2 = R * Real.log 3 := by
      have he := congrArg Complex.re hz
      simp [-Complex.ofNat_log] at he
      linarith
    obtain ⟨hK, hR⟩ := log_relation_nat he
    rcases hne with h | h
    · exact h hK
    · exact h hR
  have hnorm (n : ℕ) (hn : 1 ≤ n) : ‖(Real.log n : ℂ)‖ + 1 ≤ n := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Real.log_nonneg (by exact_mod_cast hn))]
    have := Real.log_le_sub_one_of_pos (x := (n : ℝ))
      (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn))
    linarith
  have h := Laurent.linearForm_lower_bound_effective' K R (2 : ℚ) 3
    (by norm_num) (by norm_num) (hr 2 (by norm_num)) (hr 3 (by norm_num)) w
    (Real.log 2) (Real.log 3) (hl 2 (by norm_num)) (hl 3 (by norm_num))
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3)
    (by have := hH 2 (by norm_num); norm_num at this ⊢; linarith)
    (by have := hH 3 (by norm_num); norm_num at this ⊢; linarith)
    (hnorm 2 (by norm_num)) (hnorm 3 (by norm_num)) rfl hΛ
  rw [hD] at h
  have he : (R : ℂ) * (Real.log 3 : ℂ) - K * (Real.log 2 : ℂ) =
      (((R : ℝ) * Real.log 3 - K * Real.log 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h
  norm_num at h
  simp only [Nat.cast_max]
  convert h using 1
  congr 1
  ring

/-- An unconditional effective Laurent bound, with the concrete constant `C = 11000000`.

Specializing `Laurent.linearForm_lower_bound_effective` through its explicit-`E` corollary
at `α₁ = 2`, `α₂ = 3` in `ℚ`, `D = 1`, `a₁ = 2`, `a₂ = 3` gives
`E = 2 log (13530 (max K R + 1))` and exponent `6090 (4+E)² + 27060 (4+E) + 2`.
For `L = log (max K R + 2)`, `L ≥ 1/2`, `E ≤ 30 L`, and `4+E ≤ 38 L`;
thus the exponent is at most `10850528 L² ≤ 11000000 L²`.
This is Laurent's unconditional `exp(-C (log R)²)` shape, distinct from
Salikhov's polynomial `R^(-32/7)` shape. -/
theorem linear_form_lower_bound (K R : ℕ) (hne : K ≠ 0 ∨ R ≠ 0) :
    Real.exp (-11000000 * (Real.log ((max K R : ℕ) + 2 : ℝ)) ^ 2) ≤
      |(K : ℝ) * Real.log 2 - R * Real.log 3| := by
  let B : ℝ := (max K R : ℕ)
  let L := Real.log (B + 2)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this
    linarith
  have hL : 1 / 2 ≤ L :=
    hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hc : Real.log 13530 ≤ 14 * L := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 13530)
      (by norm_num : (13530 : ℝ) ≤ 2 ^ 14)
    rw [Real.log_pow] at h
    have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    norm_num at h
    linarith
  have hE : 2 * Real.log (13530 * (B + 1)) ≤ 30 * L := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_le_log (by positivity : 0 < B + 1) (by linarith : B + 1 ≤ B + 2)
    linarith
  have hw0 : 0 ≤ 4 + 2 * Real.log (13530 * (B + 1)) := by
    have := Real.log_nonneg (show 1 ≤ 13530 * (B + 1) by nlinarith)
    linarith
  have hw : 4 + 2 * Real.log (13530 * (B + 1)) ≤ 38 * L := by linarith
  have hw2 := pow_le_pow_left₀ hw0 hw 2
  have hL2 : L ≤ 2 * L ^ 2 := by nlinarith
  have hc2 : (2 : ℝ) ≤ 8 * L ^ 2 := by nlinarith
  refine le_trans (Real.exp_le_exp.mpr ?_) (linear_form_lower_bound_raw K R hne)
  change -11000000 * L ^ 2 ≤
    -(6090 * (4 + 2 * Real.log (13530 * (B + 1))) ^ 2 +
      27060 * (4 + 2 * Real.log (13530 * (B + 1))) + 2)
  nlinarith [sq_nonneg L]

/-- Laurent's initial Baker bound for `2^x - 3^y = c`. -/
theorem two_pow_sub_three_pow_bound (x y : ℕ) (c : ℤ) (hc0 : c ≠ 0)
    (hc : |c| ≤ 10 ^ 6) (h : (2 : ℤ) ^ x - 3 ^ y = c) : y < 10 ^ 10 :=
  Laurent.two_pow_sub_three_pow_bound x y c hc0 hc h

/-- Laurent's reduced bounds for `2^x - 3^y = c`. -/
theorem two_pow_sub_three_pow_small (x y : ℕ) (c : ℤ) (hc0 : c ≠ 0)
    (hc : |c| ≤ 10 ^ 6) (h : (2 : ℤ) ^ x - 3 ^ y = c) : y ≤ 36 ∧ x ≤ 57 :=
  Laurent.two_pow_sub_three_pow_small x y c hc0 hc h

/-- For nonzero `|c| ≤ 10^6`, three solutions include an equal pair. -/
theorem two_pow_sub_three_pow_at_most_two {c : ℤ} (hc0 : c ≠ 0) (hc : |c| ≤ 10 ^ 6)
    {x₁ y₁ x₂ y₂ x₃ y₃ : ℕ}
    (h₁ : (2 : ℤ) ^ x₁ - 3 ^ y₁ = c) (h₂ : (2 : ℤ) ^ x₂ - 3 ^ y₂ = c)
    (h₃ : (2 : ℤ) ^ x₃ - 3 ^ y₃ = c) :
    (x₁, y₁) = (x₂, y₂) ∨ (x₁, y₁) = (x₃, y₃) ∨ (x₂, y₂) = (x₃, y₃) :=
  Laurent.two_pow_sub_three_pow_at_most_two hc0 hc h₁ h₂ h₃

end DleenMath.EffectiveTwoLog
