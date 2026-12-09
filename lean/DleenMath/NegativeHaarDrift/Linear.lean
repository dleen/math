import Mathlib

/-!
# Linear digit dynamics in positive characteristic

Paper 22, §4: the digit operator `K = (1 + μ X) divX` and its
conjugate `L = divX + μ`. All coefficient fields, including infinite
fields of positive characteristic, are allowed.
-/
namespace DleenMath.NegativeHaarDrift
open Polynomial

variable {k : Type*} [Field k]

noncomputable def multiplier (μ : k) : k[X] := 1 + C μ * X
noncomputable def K (μ : k) (e : k[X]) : k[X] := multiplier μ * divX e
noncomputable def linearDigit (μ : k) (e : k[X]) (n : ℕ) : k := ((K μ)^[n] e).coeff 0
noncomputable def sigma : Module.End k k[X] where
  toFun := divX
  map_add' _ _ := divX_add
  map_smul' c e := by simp [smul_eq_C_mul]

noncomputable def L (μ : k) : Module.End k k[X] :=
  sigma + μ • LinearMap.id

@[simp] theorem L_apply (μ : k) (e : k[X]) : L μ e = divX e + C μ * e := by
  simp [L, sigma, smul_eq_C_mul]

@[simp] theorem multiplier_coeff_zero (μ : k) : (multiplier μ).coeff 0 = 1 := by
  simp [multiplier]

@[simp] theorem multiplier_ne_zero (μ : k) : multiplier μ ≠ 0 := by
  intro h
  have := congrArg (fun e : k[X] => e.coeff 0) h
  simp at this

theorem multiplier_natDegree {μ : k} (hμ : μ ≠ 0) : (multiplier μ).natDegree = 1 := by
  have hd : (C μ * X : k[X]).natDegree = 1 := by simp [hμ]
  exact (natDegree_add_eq_right_of_natDegree_lt
    (p := (1 : k[X])) (q := C μ * X) (by simp [hd])).trans hd

theorem X_mul_L (μ : k) (e : k[X]) :
    X * L μ e = multiplier μ * e - C (e.coeff 0) := by
  have h := X_mul_divX_add e
  simp only [L_apply, multiplier]
  linear_combination h

theorem K_mul_multiplier (μ : k) (e : k[X]) :
    K μ (multiplier μ * e) = multiplier μ * L μ e := by
  unfold K
  congr 1
  apply (mul_left_cancel₀ (X_ne_zero : (X : k[X]) ≠ 0))
  have h := X_mul_divX_add (multiplier μ * e)
  simp only [mul_coeff_zero, multiplier_coeff_zero, one_mul] at h
  have h' := X_mul_L μ e
  linear_combination h - h'

theorem K_iterate_mul_multiplier (μ : k) (e : k[X]) (n : ℕ) :
    (K μ)^[n] (multiplier μ * e) = multiplier μ * (L μ ^ n) e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, K_mul_multiplier, pow_succ', mul_apply_eq_comp]

theorem linearDigit_mul_multiplier (μ : k) (e : k[X]) (n : ℕ) :
    linearDigit μ (multiplier μ * e) n = ((L μ ^ n) e).coeff 0 := by
  simp [linearDigit, K_iterate_mul_multiplier, coeff_mul]

theorem coeff_divX_iterate (e : k[X]) (n j : ℕ) :
    (divX^[n] e).coeff j = e.coeff (j + n) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, coeff_divX, Nat.add_assoc]

theorem divX_iterate_eq_zero {e : k[X]} {n : ℕ} (h : e.natDegree < n) :
    divX^[n] e = 0 := by
  ext j
  rw [coeff_divX_iterate, coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem L_pow_char_pow (μ : k) (J : ℕ) :
    L μ ^ p ^ J = sigma ^ p ^ J + (μ ^ p ^ J) • LinearMap.id := by
  have hc : Commute (sigma : Module.End k k[X]) (μ • LinearMap.id) := by
    ext e
    simp [smul_eq_C_mul]
  have : CharP (Module.End k k[X]) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap k (Module.End k k[X])) p
      (Fact.out : Nat.Prime p).ne_zero
  rw [L, add_pow_char_pow_of_commute p J hc]
  congr 1
  change (μ • (1 : Module.End k k[X])) ^ p ^ J = _
  rw [_root_.smul_pow, one_pow]
  rfl

theorem L_pow_char_pow_apply (μ : k) (J : ℕ) (e : k[X]) :
    (L μ ^ p ^ J) e = divX^[p ^ J] e + C (μ ^ p ^ J) * e := by
  rw [L_pow_char_pow, LinearMap.add_apply, pow_apply_eq_iterate]
  simp [sigma, smul_eq_C_mul]

theorem L_pow_char_pow_of_natDegree_lt (μ : k) (J : ℕ) (e : k[X])
    (h : e.natDegree < p ^ J) :
    (L μ ^ p ^ J) e = C (μ ^ p ^ J) * e := by
  rw [L_pow_char_pow_apply, divX_iterate_eq_zero h, zero_add]

/-- The zero in the last slot of a Frobenius block (Lemma `last-digits`). -/
theorem last_digit_zero {μ : k} (hμ : μ ≠ 0) (J : ℕ) (u : k[X])
    (hdeg : (multiplier μ * u).natDegree < p ^ J) :
    linearDigit μ (multiplier μ ^ 2 * u) (p ^ J - 1) = 0 := by
  let δ := multiplier μ * u
  let w := (L μ ^ (p ^ J - 1)) δ
  have hN : 1 ≤ p ^ J := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hw : L μ w = C (μ ^ p ^ J) * δ := by
    change (L μ * L μ ^ (p ^ J - 1)) δ = _
    rw [← pow_succ', Nat.sub_add_cancel hN]
    exact L_pow_char_pow_of_natDegree_lt p μ J δ hdeg
  have hx := X_mul_L μ w
  rw [hw] at hx
  have he := congrArg (Polynomial.eval (-μ⁻¹)) hx
  have hm : eval (-μ⁻¹) (multiplier μ) = 0 := by simp [multiplier, hμ]
  have hd : eval (-μ⁻¹) δ = 0 := by simp [δ, hm]
  simp only [eval_mul, eval_X, eval_C, hd, mul_zero, eval_sub, hm, zero_mul, zero_sub] at he
  have hz : w.coeff 0 = 0 := neg_eq_zero.mp he.symm
  rw [show multiplier μ ^ 2 * u = multiplier μ * δ by dsimp [δ]; ring,
    linearDigit_mul_multiplier]
  exact hz

/-- Every climb output has a future zero digit, over an arbitrary field. -/
theorem exists_zero_digit_square {μ : k} (hμ : μ ≠ 0) (u : k[X]) :
    ∃ n, linearDigit μ (multiplier μ ^ 2 * u) n = 0 := by
  let J := (multiplier μ * u).natDegree
  have hJ : (multiplier μ * u).natDegree < p ^ J :=
    Nat.lt_pow_self (Fact.out : Nat.Prime p).one_lt
  exact ⟨p ^ J - 1, last_digit_zero p hμ J u hJ⟩

end DleenMath.NegativeHaarDrift
