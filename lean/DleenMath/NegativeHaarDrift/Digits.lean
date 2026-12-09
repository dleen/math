import DleenMath.NegativeHaarDrift.Linear

/-! # All three identities in the last-two-digits lemma of Paper 22 -/
namespace DleenMath.NegativeHaarDrift
open Polynomial
variable {k : Type*} [Field k]

@[simp] theorem K_C_mul (μ c : k) (e : k[X]) : K μ (C c * e) = C c * K μ e := by
  simp [K, mul_left_comm]

theorem K_iterate_C_mul (μ c : k) (e : k[X]) (n : ℕ) :
    (K μ)^[n] (C c * e) = C c * (K μ)^[n] e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, K_C_mul, Function.iterate_succ_apply']

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem K_block (μ : k) (δ : k[X]) (J : ℕ) (h : δ.natDegree < p ^ J) :
    (K μ)^[p ^ J] (multiplier μ * δ) = C (μ ^ p ^ J) * (multiplier μ * δ) := by
  rw [K_iterate_mul_multiplier, L_pow_char_pow_of_natDegree_lt p μ J δ h]
  ring

/-- The first identity in Lemma `last-digits`. -/
theorem digits_block_period (μ : k) (u : k[X]) (J : ℕ)
    (h : (multiplier μ * u).natDegree < p ^ J) (j : ℕ) :
    linearDigit μ (multiplier μ ^ 2 * u) (j + p ^ J) =
      μ ^ p ^ J * linearDigit μ (multiplier μ ^ 2 * u) j := by
  rw [show multiplier μ ^ 2 * u = multiplier μ * (multiplier μ * u) by ring]
  simp only [linearDigit, Function.iterate_add_apply, K_block p μ _ J h,
    K_iterate_C_mul, mul_coeff_zero, coeff_C_zero]

/-- An operator version of the zero last digit. -/
theorem L_penultimate_state {μ : k} (hμ : μ ≠ 0) (u : k[X]) (J : ℕ)
    (h : (multiplier μ * u).natDegree < p ^ J) :
    (L μ ^ (p ^ J - 1)) (multiplier μ * u) = X * C (μ ^ p ^ J) * u := by
  let δ := multiplier μ * u
  let w := (L μ ^ (p ^ J - 1)) δ
  have hN : 1 ≤ p ^ J := Nat.one_le_pow _ _ (Fact.out : Nat.Prime p).pos
  have hw : L μ w = C (μ ^ p ^ J) * δ := by
    change (L μ * L μ ^ (p ^ J - 1)) δ = _
    rw [← pow_succ', Nat.sub_add_cancel hN]
    exact L_pow_char_pow_of_natDegree_lt p μ J δ h
  have hz : w.coeff 0 = 0 := by
    have hz := last_digit_zero p hμ J u h
    rw [show multiplier μ ^ 2 * u = multiplier μ * δ by dsimp [δ]; ring,
      linearDigit_mul_multiplier] at hz
    exact hz
  have hx := X_mul_L μ w
  rw [hw, hz, C_0, sub_zero] at hx
  apply mul_left_cancel₀ (multiplier_ne_zero μ)
  change multiplier μ * w = _
  linear_combination -hx

/-- The penultimate coefficient formula in Lemma `last-digits`. -/
theorem penultimate_digit {μ : k} (hμ : μ ≠ 0) (u : k[X]) (J : ℕ)
    (hN : 2 ≤ p ^ J) (h : (multiplier μ * u).natDegree < p ^ J) :
    linearDigit μ (multiplier μ ^ 2 * u) (p ^ J - 2) =
      (-μ) ^ (p ^ J - 2) * eval (-μ⁻¹) u := by
  let δ := multiplier μ * u
  let w := (L μ ^ (p ^ J - 2)) δ
  have hw : L μ w = X * C (μ ^ p ^ J) * u := by
    change (L μ * L μ ^ (p ^ J - 2)) δ = _
    rw [← pow_succ', show p ^ J - 2 + 1 = p ^ J - 1 by omega]
    exact L_penultimate_state p hμ u J h
  have hx := X_mul_L μ w
  rw [hw] at hx
  have he := congrArg (eval (-μ⁻¹)) hx
  have hm : eval (-μ⁻¹) (multiplier μ) = 0 := by simp [multiplier, hμ]
  simp only [eval_mul, eval_X, eval_C, eval_sub, hm, zero_mul, zero_sub] at he
  have hp : (-μ) ^ p ^ J = -μ ^ p ^ J := by rw [neg_pow, neg_one_pow_char_pow]; ring
  have hfactor : -((-μ⁻¹) * ((-μ⁻¹) * μ ^ p ^ J)) = (-μ) ^ (p ^ J - 2) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hμ)
    calc
      -((-μ⁻¹) * ((-μ⁻¹) * μ ^ p ^ J)) * μ ^ 2 = -μ ^ p ^ J := by field_simp
      _ = (-μ) ^ p ^ J := hp.symm
      _ = (-μ) ^ (p ^ J - 2) * μ ^ 2 := by
        conv_lhs => rw [show p ^ J = (p ^ J - 2) + 2 by omega, pow_add]
        simp
  rw [show multiplier μ ^ 2 * u = multiplier μ * δ by dsimp [δ]; ring,
    linearDigit_mul_multiplier]
  change w.coeff 0 = _
  rw [← hfactor]
  linear_combination he

/-- Lemma `last-digits`, with a degree bound directly on `h = m²u`. -/
theorem last_two_digits {μ : k} (hμ : μ ≠ 0) (u : k[X]) (J : ℕ)
    (hN : 2 ≤ p ^ J) (h : (multiplier μ ^ 2 * u).natDegree ≤ p ^ J) :
    (∀ j, linearDigit μ (multiplier μ ^ 2 * u) (j + p ^ J) =
      μ ^ p ^ J * linearDigit μ (multiplier μ ^ 2 * u) j) ∧
    linearDigit μ (multiplier μ ^ 2 * u) (p ^ J - 1) = 0 ∧
    linearDigit μ (multiplier μ ^ 2 * u) (p ^ J - 2) =
      (-μ) ^ (p ^ J - 2) * eval (-μ⁻¹) u := by
  by_cases hu : u = 0
  · subst u
    simp [linearDigit, K, Function.iterate_fixed]
  · have hdeg : (multiplier μ * u).natDegree < p ^ J := by
      rw [natDegree_mul (multiplier_ne_zero μ) hu, multiplier_natDegree hμ]
      rw [natDegree_mul (pow_ne_zero _ (multiplier_ne_zero μ)) hu,
        natDegree_pow, multiplier_natDegree hμ] at h
      omega
    exact ⟨digits_block_period p μ u J hdeg, last_digit_zero p hμ J u hdeg,
      penultimate_digit p hμ u J hN hdeg⟩

end DleenMath.NegativeHaarDrift
