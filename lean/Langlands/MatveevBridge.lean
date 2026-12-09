import Matveev.Thm22
import Matveev.Cor23Numerics
import Langlands.SubLog3ClockExcess

/-!
# Unconditional Discharge of `MatveevThreeLogHyp` via Formalized Matveev Theorem 2.2

Derives `Langlands.SubLog3ClockExcess.MatveevThreeLogHyp` (Bugeaud's height-weighted rational
3-logarithm corollary of Matveev's theorem) unconditionally from `Matveev.matveev_thm22`
(`jcobosmeta/lean-matveev-theorem`, Apache-2.0, zero `sorry`, standard axioms only), and exports
unconditional versions of all sub-`log₂ 3` Syracuse clock-excess theorems for Paper 12.
-/

namespace Langlands.MatveevBridge

open Real NumberField Height Finset
open Langlands.SubLog3ClockExcess Langlands.AdelicEndpointInversion

/-- `|log y| ≤ (3/2) |y - 1|` for `|y - 1| < 1/3`. -/
private lemma abs_log_le_of_near_one {y : ℝ} (hy : |y - 1| < 1 / 3) :
    |Real.log y| ≤ 3 / 2 * |y - 1| := by
  have hy0 : 2 / 3 < y := by have := neg_abs_le (y - 1); linarith
  have hpos : 0 < y := by linarith
  have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hpos
  have h2 : Real.log y⁻¹ ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h2
  have h3 : y⁻¹ - 1 ≤ 3 / 2 * |y - 1| := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    have := neg_abs_le (y - 1)
    have : 0 ≤ |y - 1| := abs_nonneg _
    nlinarith
  rw [abs_le]
  constructor
  · linarith
  · have := le_abs_self (y - 1); linarith

/-- Height bound for a positive rational `m / u`: `logHeight₁ ((m : ℚ) / u) ≤ log A`
whenever `m ≤ A` and `u ≤ A` with `1 ≤ A`. -/
private lemma logHeight₁_div_nat_le {m u : ℕ} (hm : 0 < m) (hu : 0 < u) {A : ℝ}
    (hAm : (m : ℝ) ≤ A) (hAu : (u : ℝ) ≤ A) :
    logHeight₁ ((m : ℚ) / (u : ℚ)) ≤ Real.log A := by
  set q : ℚ := (m : ℚ) / (u : ℚ)
  rw [Rat.logHeight₁_eq_log_max q]
  have hApos : 0 < A := lt_of_lt_of_le (Nat.cast_pos.mpr hm) hAm
  -- Express `q = Rat.divInt m u`, so `q.num.natAbs ≤ m` and `q.den ≤ u`.
  have hdiv : q = Rat.divInt (m : ℤ) (u : ℤ) := by
    dsimp [q]
    rw [Rat.divInt_eq_div]
    simp
  have hnum_le : q.num.natAbs ≤ m := by
    have hq_mul : (q.num : ℚ) * (u : ℚ) = (m : ℚ) * (q.den : ℚ) := by
      have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hnd : (q.num : ℚ) / (q.den : ℚ) = (m : ℚ) / (u : ℚ) := by
        exact Rat.num_div_den q
      field_simp [hu0, hden0] at hnd
      linarith
    have hq_int : q.num * (u : ℤ) = (m : ℤ) * (q.den : ℤ) := by exact_mod_cast hq_mul
    have hq_nat : q.num.natAbs * u = m * q.den := by
      have h := congrArg Int.natAbs hq_int
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
      exact h
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hdvd : q.num.natAbs ∣ m := hcop.dvd_of_dvd_mul_right ⟨u, hq_nat.symm⟩
    exact Nat.le_of_dvd hm hdvd
  have hden_le : q.den ≤ u := by
    have hq_mul : (q.num : ℚ) * (u : ℚ) = (m : ℚ) * (q.den : ℚ) := by
      have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hnd : (q.num : ℚ) / (q.den : ℚ) = (m : ℚ) / (u : ℚ) := by
        exact Rat.num_div_den q
      field_simp [hu0, hden0] at hnd
      linarith
    have hq_int : q.num * (u : ℤ) = (m : ℤ) * (q.den : ℤ) := by exact_mod_cast hq_mul
    have hq_nat : q.num.natAbs * u = m * q.den := by
      have h := congrArg Int.natAbs hq_int
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
      exact h
    have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
    have hdvd : q.den ∣ u := hcop.dvd_of_dvd_mul_left ⟨m, by rw [hq_nat, mul_comm]⟩
    exact Nat.le_of_dvd hu hdvd
  have hmax_pos : (0 : ℝ) < (max q.num.natAbs q.den : ℕ) := by
    have : 0 < q.den := q.pos
    exact_mod_cast lt_of_lt_of_le this (le_max_right _ _)
  have hmax_le : ((max q.num.natAbs q.den : ℕ) : ℝ) ≤ A := by
    rw [Nat.cast_max]
    exact max_le (le_trans (by exact_mod_cast hnum_le) hAm)
      (le_trans (by exact_mod_cast hden_le) hAu)
  exact Real.log_le_log hmax_pos hmax_le

/-- `|log(m / u)| ≤ log A` whenever `1 ≤ m ≤ A` and `1 ≤ u ≤ A`. -/
private lemma abs_log_div_nat_le {m u : ℕ} (hm : 0 < m) (hu : 0 < u) {A : ℝ}
    (hAm : (m : ℝ) ≤ A) (hAu : (u : ℝ) ≤ A) :
    |Real.log ((m : ℝ) / (u : ℝ))| ≤ Real.log A := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hm0 : (0 : ℝ) < m := by linarith
  have hu0 : (0 : ℝ) < u := by linarith
  have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hlu : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg hu1
  have hlmA : Real.log (m : ℝ) ≤ Real.log A := Real.log_le_log hm0 hAm
  have hluA : Real.log (u : ℝ) ≤ Real.log A := Real.log_le_log hu0 hAu
  rw [Real.log_div hm0.ne' hu0.ne', abs_le]
  constructor <;> linarith

/-- Elementary constant comparison: `Matveev.C1 3 1 ≤ 2 * 30^6 * 3^(9/2)`. -/
private lemma C1_three_le :
    Matveev.C1 3 1 ≤ 2 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) := by
  unfold Matveev.C1
  have he : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith
  have h3pow : (3 : ℝ) ^ ((9 : ℝ) / 2) = 3 * (3 : ℝ) ^ ((3.5 : ℝ)) := by
    rw [show ((9 : ℝ) / 2) = 1 + 3.5 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        Real.rpow_one]
  rw [h3pow]
  have hpos : 0 ≤ (30 : ℝ) ^ 6 * (3 : ℝ) ^ (3.5 : ℝ) := by positivity
  have hfac : (1 / (1 : ℕ)) * (Real.exp 1 * 3 / 2) ^ 1 ≤ 2 * 3 := by norm_num; linarith
  calc (1 / ((1 : ℕ) : ℝ)) * (Real.exp 1 * (3 : ℕ) / 2) ^ 1 * 30 ^ (3 + 3) * (3 : ℕ) ^ (3.5 : ℝ)
      = ((1 / ((1 : ℕ) : ℝ)) * (Real.exp 1 * 3 / 2) ^ 1) * ((30 : ℝ) ^ 6 * (3 : ℝ) ^ (3.5 : ℝ)) := by
          norm_num; ring
    _ ≤ (2 * 3) * ((30 : ℝ) ^ 6 * (3 : ℝ) ^ (3.5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hfac hpos
    _ = 2 * (30 : ℝ) ^ 6 * (3 * (3 : ℝ) ^ (3.5 : ℝ)) := by ring

/-- Elementary constant comparison: `Matveev.C1 2 1 ≤ 2 * 30^6 * 3^(9/2)`. -/
private lemma C1_two_le :
    Matveev.C1 2 1 ≤ 2 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) := by
  unfold Matveev.C1
  have he : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith
  have h2le3 : (2 : ℝ) ^ (3.5 : ℝ) ≤ (3 : ℝ) ^ ((9 : ℝ) / 2) := by
    calc (2 : ℝ) ^ (3.5 : ℝ) ≤ (3 : ℝ) ^ (3.5 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (3 : ℝ) ^ ((9 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hpos : 0 ≤ (3 : ℝ) ^ ((9 : ℝ) / 2) := by positivity
  have h1 : (1 / ((1 : ℕ) : ℝ)) * (Real.exp 1 * (2 : ℕ) / 2) ^ 1 * (30 : ℝ) ^ (2 + 3) ≤
      2 * (30 : ℝ) ^ 6 := by
    norm_num; linarith
  calc (1 / ((1 : ℕ) : ℝ)) * (Real.exp 1 * (2 : ℕ) / 2) ^ 1 * 30 ^ (2 + 3) * (2 : ℕ) ^ (3.5 : ℝ)
      ≤ (2 * (30 : ℝ) ^ 6) * (3 : ℝ) ^ ((9 : ℝ) / 2) :=
          mul_le_mul h1 (by simpa using h2le3) (by positivity) (by positivity)
    _ = 2 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) := by ring

/-- **Unconditional Proof of `MatveevThreeLogHyp`** from `Matveev.matveev_thm22`!
Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only). -/
theorem matveevThreeLogHyp_proved : MatveevThreeLogHyp := by
  intro m u b1 b2 A1 A2 A3 B hm hu hA1e hA12 hA2e hA23 hA3e hA3m hA3u hB1 hb1 hb2 hne
  have hlA1 : 1 ≤ Real.log A1 := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hA1e
  have hlA2 : 1 ≤ Real.log A2 := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hA2e
  have hlA3 : 1 ≤ Real.log A3 := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hA3e
  have hlA1_pos : 0 < Real.log A1 := by linarith
  have hlA2_pos : 0 < Real.log A2 := by linarith
  have hlA3_pos : 0 < Real.log A3 := by linarith
  have heB_ge : Real.exp 1 ≤ Real.exp 1 * B := by nlinarith [Real.exp_pos 1]
  have hlB : 1 ≤ Real.log (Real.exp 1 * B) := by
    have := Real.log_le_log (Real.exp_pos 1) heB_ge
    rwa [Real.log_exp] at this
  have hprod_ge1 : 1 ≤ Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3 := by
    nlinarith [mul_le_mul hlB hlA1 (by positivity) (by positivity),
      mul_le_mul hlA2 hlA3 (by positivity) (by positivity)]
  set P : ℝ := (2 : ℝ) ^ b1 * (3 : ℝ) ^ (-(b2 : ℤ)) * ((m : ℝ) / (u : ℝ))
  have hPpos : 0 < P := by
    dsimp [P]
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr hu
    positivity
  have h3pow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ ((9 : ℝ) / 2) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  -- Case 1: `|P - 1| ≥ 1/3` is immediate since `log(1/3) > -2`.
  by_cases hbig : 1 / 3 ≤ |P - 1|
  · have hlog_ge : Real.log (1 / 3 : ℝ) ≤ Real.log |P - 1| :=
      Real.log_le_log (by norm_num) hbig
    have hl3 : Real.log (3 : ℝ) < 2 := by
      have h3e2 : (3 : ℝ) < Real.exp 2 := by
        have h := Real.exp_one_gt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have := Real.log_lt_log (by norm_num) h3e2
      rwa [Real.log_exp] at this
    have hlog13 : -2 < Real.log (1 / 3 : ℝ) := by
      rw [one_div, Real.log_inv]; linarith
    have hCbig : (2 : ℝ) < 8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
        Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3 := by
      have h8 : (2 : ℝ) < 8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) := by
        have : (30 : ℝ) ^ 6 ≥ 1 := by norm_num
        nlinarith
      calc (2 : ℝ) < 8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) := h8
        _ = (8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2)) * 1 := (mul_one _).symm
        _ ≤ (8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2)) *
              (Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) :=
            mul_le_mul_of_nonneg_left hprod_ge1 (by positivity)
        _ = _ := by ring
    linarith
  -- Case 2: `|P - 1| < 1/3`, so `|log P| ≤ (3/2) |P - 1|` and `log P ≠ 0`.
  push Not at hbig
  have hnear := abs_log_le_of_near_one hbig
  have hlogP_ne : Real.log P ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h | h | h
    · linarith
    · exact hne h
    · linarith
  have hlogP_eq : Real.log P =
      (b1 : ℝ) * Real.log 2 + (-(b2 : ℤ) : ℝ) * Real.log 3 + Real.log ((m : ℝ) / (u : ℝ)) := by
    dsimp [P]
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr hu
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_zpow]
    push_cast; ring
  have hlog_link : Real.log |Real.log P| ≤ Real.log 2 + Real.log |P - 1| := by
    have hX : 0 < |P - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [← Real.log_mul (by norm_num) hX.ne']
    exact Real.log_le_log (abs_pos.mpr hlogP_ne) (by linarith)
  have hl2_lt1 : Real.log (2 : ℝ) < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hchi : Matveev.chi (algebraMap ℚ ℂ) = 1 := Matveev.chi_eq_one fun x ↦ by simp
  have hlog15 : Real.log (1.5 : ℝ) ≤ 1 := by
    have h15e : (1.5 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have := Real.log_le_log (by norm_num) h15e
    rwa [Real.log_exp] at this
  -- Split on `m = u` (2 nonzero logs) vs `m ≠ u` (3 nonzero logs).
  by_cases hmu : m = u
  · -- Subcase `m = u`: `log(m/u) = 0`, apply `matveev_thm22` with `ι = Fin 2` and `B' = B * log A3`.
    have hdiv1 : (m : ℝ) / (u : ℝ) = 1 := by
      subst hmu; exact div_self (Nat.cast_ne_zero.mpr hm.ne')
    have hlogP2 : Real.log P = (b1 : ℝ) * Real.log 2 + (-(b2 : ℤ) : ℝ) * Real.log 3 := by
      rw [hlogP_eq, hdiv1, Real.log_one, add_zero]
    let α : Fin 2 → ℚ := ![2, 3]
    let ℓ : Fin 2 → ℂ := ![((Real.log 2 : ℝ) : ℂ), ((Real.log 3 : ℝ) : ℂ)]
    let b : Fin 2 → ℤ := ![(b1 : ℤ), -(b2 : ℤ)]
    let A : Fin 2 → ℝ := ![Real.log A1, Real.log A2]
    let B' : ℝ := B * Real.log A3
    have hB'1 : 1 ≤ B' := one_le_mul_of_one_le_of_one_le hB1 hlA3
    have hsumC : ∑ j : Fin 2, (b j : ℂ) * ℓ j = ((Real.log P : ℝ) : ℂ) := by
      rw [Fin.sum_univ_two, hlogP2]
      simp [b, ℓ]
    have h22 := Matveev.matveev_thm22 (K := ℚ) (algebraMap ℚ ℂ) α ℓ
      (fun j => by
        fin_cases j
        · dsimp [α, ℓ]; rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; simp
        · dsimp [α, ℓ]; rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; simp)
      (fun j => by
        fin_cases j
        · dsimp [ℓ]; exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
        · dsimp [ℓ]; exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne')
      (fun _ j => by fin_cases j <;> rfl)
      b A
      (fun j => by
        fin_cases j
        · refine ⟨?_, ?_, by dsimp [A]; linarith⟩
          · dsimp [α, A]
            rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Rat.logHeight₁_natCast]
            exact Real.log_le_log (by norm_num) hA12
          · dsimp [ℓ, A]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos (by norm_num))]
            exact Real.log_le_log (by norm_num) hA12
        · refine ⟨?_, ?_, by dsimp [A]; linarith⟩
          · dsimp [α, A]
            rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, Rat.logHeight₁_natCast]
            exact Real.log_le_log (by norm_num) hA23
          · dsimp [ℓ, A]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos (by norm_num))]
            exact Real.log_le_log (by norm_num) hA23)
      1 B' hB'1
      (fun j => by
        fin_cases j
        · dsimp [b, A, B']
          have h1 : (b1 : ℝ) * Real.log A1 ≤ B * Real.log A3 := (div_le_iff₀ hlA3_pos).mp hb1
          have h2 : B * Real.log A3 ≤ B * Real.log A3 * Real.log A2 :=
            le_mul_of_one_le_right (by positivity) hlA2
          simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b1)] using h1.trans h2
        · dsimp [b, A, B']
          have h1 : (b2 : ℝ) * Real.log A2 ≤ B * Real.log A3 := (div_le_iff₀ hlA3_pos).mp hb2
          have h2 : B * Real.log A3 ≤ B * Real.log A3 * Real.log A2 :=
            le_mul_of_one_le_right (by positivity) hlA2
          simpa [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b2)] using h1.trans h2)
      (by rw [hsumC]; exact_mod_cast hlogP_ne)
    rw [hsumC, Complex.norm_real, Real.norm_eq_abs, hchi, Fintype.card_fin, Module.finrank_self,
        Nat.cast_one, one_pow, mul_one, Fin.prod_univ_two] at h22
    dsimp [A] at h22
    -- Bound `W0 B' 1 ≤ 2 * log(e * B) * log A3` and `2 * Cn 2 1 * max 1 (2/6) * C0 2 1 ≤ C1 2 1`.
    have hW0_le : Matveev.W0 B' 1 ≤ 2 * (Real.log (Real.exp 1 * B) * Real.log A3) := by
      unfold Matveev.W0
      simp only [mul_one, Real.log_exp]
      have hmul : (1.5 : ℝ) * Real.exp 1 * B' = 1.5 * ((Real.exp 1 * B) * Real.log A3) := by
        dsimp [B']; ring
      rw [hmul, Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by positivity) hlA3_pos.ne']
      have hll : Real.log (Real.log A3) ≤ Real.log A3 - 1 := Real.log_le_sub_one_of_pos hlA3_pos
      nlinarith
    have h2Cn := Matveev.two_Cn_le_C1 (by norm_num : 2 ≤ 2) (Or.inl rfl)
    have hC0_nn : 0 ≤ Matveev.C0 2 1 := Matveev.C0_nonneg 2 (by norm_num) le_rfl
    have hCn_nn : 0 ≤ Matveev.Cn 2 1 := Matveev.Cn_nonneg 2 1
    have hM_nn : (0 : ℝ) ≤ max 1 ((2 : ℕ) / 6 : ℝ) := le_trans zero_le_one (le_max_left _ _)
    have hW0_nn : 0 ≤ Matveev.W0 B' 1 := Matveev.W0_nonneg hB'1 le_rfl
    have hterm_le : Matveev.Cn 2 1 * max 1 ((2 : ℕ) / 6 : ℝ) * Matveev.C0 2 1 *
        Matveev.W0 B' 1 * (Real.log A1 * Real.log A2) ≤
        Matveev.C1 2 1 * Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3 := by
      calc Matveev.Cn 2 1 * max 1 ((2 : ℕ) / 6 : ℝ) * Matveev.C0 2 1 *
            Matveev.W0 B' 1 * (Real.log A1 * Real.log A2)
          ≤ Matveev.Cn 2 1 * max 1 ((2 : ℕ) / 6 : ℝ) * Matveev.C0 2 1 *
              (2 * (Real.log (Real.exp 1 * B) * Real.log A3)) * (Real.log A1 * Real.log A2) := by
            have hpre : 0 ≤ Matveev.Cn 2 1 * max 1 ((2 : ℕ) / 6 : ℝ) * Matveev.C0 2 1 := by
              positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW0_le hpre) (by positivity)
        _ = (2 * Matveev.Cn 2 1 * max 1 ((2 : ℕ) / 6 : ℝ) * Matveev.C0 2 1) *
              (Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) := by ring
        _ ≤ Matveev.C1 2 1 *
              (Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) :=
            mul_le_mul_of_nonneg_right (by simpa using h2Cn) (by positivity)
        _ = _ := by ring
    have hC1_le := C1_two_le
    have hfinal_cmp :
        Matveev.C1 2 1 * Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3 +
          Real.log 2 ≤
        8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
          Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3 := by
      have h1 : Matveev.C1 2 1 * (Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) ≤
          2 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
            (Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) :=
        mul_le_mul_of_nonneg_right hC1_le (by positivity)
      have h2 : (1 : ℝ) ≤ 6 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
          (Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) := by
        have h6 : (1 : ℝ) ≤ 6 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) := by
          have h30 : (1 : ℝ) ≤ 6 * (30 : ℝ) ^ 6 := by norm_num
          exact one_le_mul_of_one_le_of_one_le h30 h3pow_ge1
        exact one_le_mul_of_one_le_of_one_le h6 hprod_ge1
      linarith
    linarith
  · -- Subcase `m ≠ u`: all 3 logarithms are nonzero, apply `matveev_thm22` with `ι = Fin 3`, `j₀ = 2`.
    have hdiv_ne1 : (m : ℝ) / (u : ℝ) ≠ 1 := by
      intro h1
      have hu0 : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
      have hmuR : (m : ℝ) = (u : ℝ) := (div_eq_one_iff_eq hu0).mp h1
      exact hmu (by exact_mod_cast hmuR)
    have hdiv_pos : 0 < (m : ℝ) / (u : ℝ) := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hu)
    have hlog3_ne : Real.log ((m : ℝ) / (u : ℝ)) ≠ 0 := by
      intro h0
      rcases Real.log_eq_zero.mp h0 with h | h | h
      · linarith
      · exact hdiv_ne1 h
      · linarith
    let α : Fin 3 → ℚ := ![2, 3, (m : ℚ) / (u : ℚ)]
    let ℓ : Fin 3 → ℂ := ![((Real.log 2 : ℝ) : ℂ), ((Real.log 3 : ℝ) : ℂ),
      ((Real.log ((m : ℝ) / (u : ℝ)) : ℝ) : ℂ)]
    let b : Fin 3 → ℤ := ![(b1 : ℤ), -(b2 : ℤ), 1]
    let A : Fin 3 → ℝ := ![Real.log A1, Real.log A2, Real.log A3]
    have hsumC : ∑ j : Fin 3, (b j : ℂ) * ℓ j = ((Real.log P : ℝ) : ℂ) := by
      rw [Fin.sum_univ_three, hlogP_eq]
      simp [b, ℓ]
    have h22 := Matveev.matveev_thm22 (K := ℚ) (algebraMap ℚ ℂ) α ℓ
      (fun j => by
        fin_cases j
        · dsimp [α, ℓ]; rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; simp
        · dsimp [α, ℓ]; rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; simp
        · dsimp [α, ℓ]; rw [← Complex.ofReal_exp, Real.exp_log hdiv_pos]; simp)
      (fun j => by
        fin_cases j
        · dsimp [ℓ]; exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
        · dsimp [ℓ]; exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
        · dsimp [ℓ]; exact Complex.ofReal_ne_zero.mpr hlog3_ne)
      (fun _ j => by fin_cases j <;> rfl)
      b A
      (fun j => by
        fin_cases j
        · refine ⟨?_, ?_, by dsimp [A]; linarith⟩
          · dsimp [α, A]
            rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Rat.logHeight₁_natCast]
            exact Real.log_le_log (by norm_num) hA12
          · dsimp [ℓ, A]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos (by norm_num))]
            exact Real.log_le_log (by norm_num) hA12
        · refine ⟨?_, ?_, by dsimp [A]; linarith⟩
          · dsimp [α, A]
            rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, Rat.logHeight₁_natCast]
            exact Real.log_le_log (by norm_num) hA23
          · dsimp [ℓ, A]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos (by norm_num))]
            exact Real.log_le_log (by norm_num) hA23
        · refine ⟨?_, ?_, by dsimp [A]; linarith⟩
          · dsimp [α, A]
            exact logHeight₁_div_nat_le hm hu hA3m hA3u
          · dsimp [ℓ, A]
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact abs_log_div_nat_le hm hu hA3m hA3u)
      2 B hB1
      (fun j => by
        fin_cases j
        · dsimp [b, A]
          have h1 : (b1 : ℝ) * Real.log A1 ≤ B * Real.log A3 := (div_le_iff₀ hlA3_pos).mp hb1
          simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b1)] using h1
        · dsimp [b, A]
          have h1 : (b2 : ℝ) * Real.log A2 ≤ B * Real.log A3 := (div_le_iff₀ hlA3_pos).mp hb2
          simpa [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b2)] using h1
        · dsimp [b, A]
          norm_num; nlinarith)
      (by rw [hsumC]; exact_mod_cast hlogP_ne)
    rw [hsumC, Complex.norm_real, Real.norm_eq_abs, hchi, Fintype.card_fin, Module.finrank_self,
        Nat.cast_one, one_pow, mul_one, Fin.prod_univ_three] at h22
    dsimp [A] at h22
    -- Bound `W0 B 1 ≤ 2 * log(e * B)` and `2 * Cn 3 1 * max 1 (3/6) * C0 3 1 ≤ C1 3 1`.
    have hW0_le : Matveev.W0 B 1 ≤ 2 * Real.log (Real.exp 1 * B) := by
      unfold Matveev.W0
      simp only [mul_one, Real.log_exp]
      rw [show (1.5 : ℝ) * Real.exp 1 * B = 1.5 * (Real.exp 1 * B) by ring,
          Real.log_mul (by norm_num) (by positivity)]
      linarith
    have h2Cn := Matveev.two_Cn_le_C1 (by norm_num : 2 ≤ 3) (Or.inl rfl)
    have hC0_nn : 0 ≤ Matveev.C0 3 1 := Matveev.C0_nonneg 3 (by norm_num) le_rfl
    have hCn_nn : 0 ≤ Matveev.Cn 3 1 := Matveev.Cn_nonneg 3 1
    have hM_nn : (0 : ℝ) ≤ max 1 ((3 : ℕ) / 6 : ℝ) := le_trans zero_le_one (le_max_left _ _)
    have hterm_le : Matveev.Cn 3 1 * max 1 ((3 : ℕ) / 6 : ℝ) * Matveev.C0 3 1 *
        Matveev.W0 B 1 * (Real.log A1 * Real.log A2 * Real.log A3) ≤
        Matveev.C1 3 1 * Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3 := by
      calc Matveev.Cn 3 1 * max 1 ((3 : ℕ) / 6 : ℝ) * Matveev.C0 3 1 *
            Matveev.W0 B 1 * (Real.log A1 * Real.log A2 * Real.log A3)
          ≤ Matveev.Cn 3 1 * max 1 ((3 : ℕ) / 6 : ℝ) * Matveev.C0 3 1 *
              (2 * Real.log (Real.exp 1 * B)) * (Real.log A1 * Real.log A2 * Real.log A3) := by
            have hpre : 0 ≤ Matveev.Cn 3 1 * max 1 ((3 : ℕ) / 6 : ℝ) * Matveev.C0 3 1 := by
              positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW0_le hpre) (by positivity)
        _ = (2 * Matveev.Cn 3 1 * max 1 ((3 : ℕ) / 6 : ℝ) * Matveev.C0 3 1) *
              (Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) := by ring
        _ ≤ Matveev.C1 3 1 *
              (Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) :=
            mul_le_mul_of_nonneg_right (by simpa using h2Cn) (by positivity)
        _ = _ := by ring
    have hC1_le := C1_three_le
    have hfinal_cmp :
        Matveev.C1 3 1 * Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3 +
          Real.log 2 ≤
        8 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
          Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3 := by
      have h1 : Matveev.C1 3 1 * (Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) ≤
          2 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
            (Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) :=
        mul_le_mul_of_nonneg_right hC1_le (by positivity)
      have h2 : (1 : ℝ) ≤ 6 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) *
          (Real.log (Real.exp 1 * B) * Real.log A1 * Real.log A2 * Real.log A3) := by
        have h6 : (1 : ℝ) ≤ 6 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) := by
          have h30 : (1 : ℝ) ≤ 6 * (30 : ℝ) ^ 6 := by norm_num
          exact one_le_mul_of_one_le_of_one_le h30 h3pow_ge1
        exact one_le_mul_of_one_le_of_one_le h6 hprod_ge1
      linarith
    linarith

/-! ## Unconditional Sub-`log₂ 3` Syracuse Clock-Excess & Effective Finiteness Theorems -/

/-- **Unconditional two-run strict slope drop** (zero external hypotheses). -/
theorem twoRun_strict_slope_drop_unconditional {y : ℕ} (hy : Odd y) :
    (OpenCircuitDescent.circuitRiseStep y : ℝ) +
      (OpenCircuitDescent.circuitRiseStep (OpenCircuitDescent.circuitNext y) : ℝ) ≤
      (1 + α - δ) * Real.logb 2 ((y : ℝ) + 1) :=
  twoRun_strict_slope_drop matveevThreeLogHyp_proved hy

/-- **Unconditional two-circuit height contraction** with `γ < log₂ 3`. -/
theorem twoCircuit_height_contraction_unconditional {y : ℕ} (hy : Odd y) :
    Real.logb 2 ((OpenCircuitDescent.circuitNext^[2] y : ℝ) + 1) ≤
      γ ^ 2 * Real.logb 2 ((y : ℝ) + 1) :=
  twoCircuit_height_contraction matveevThreeLogHyp_proved hy

/-- **Unconditional sub-`log₂ 3` all-start, all-`r` Syracuse clock-excess bound.** -/
theorem syracuse_clock_excess_subLog3_unconditional {y k : ℕ} (hy : Odd y) :
    ((k + 1 : ℕ) : ℝ) ≤
      Real.logb 2 ((y : ℝ) + 1) *
        ((γ ^ (SyracuseClockExcess.syracuseGeTwoCount y k + 1) - 1) / (γ - 1)) :=
  syracuse_clock_excess_subLog3 matveevThreeLogHyp_proved hy

/-- **Unconditional geometric sub-`log₂ 3` Syracuse clock-excess bound.** -/
theorem syracuse_clock_excess_geom_subLog3_unconditional {y k : ℕ} (hy : Odd y) :
    (2 : ℝ) ^ (k + 1) ≤
      ((y : ℝ) + 1) ^ ((γ ^ (SyracuseClockExcess.syracuseGeTwoCount y k + 1) - 1) / (γ - 1)) :=
  syracuse_clock_excess_geom_subLog3 matveevThreeLogHyp_proved hy

/-- **Unconditional sub-`log₂ 3` general `r`-circuit effective finiteness.** -/
theorem open_circuit_effective_K_bound_subLog3_unconditional {n r : ℕ}
    (hn : Odd n) (hr : 1 ≤ r)
    (hnd : ∀ j ∈ Finset.Icc 1 r, n ≤ OpenCircuitDescent.circuitNext^[j] n)
    (hc : 3 ^ OpenCircuitDescent.circuitRise n r < 2 ^ OpenCircuitDescent.circuitClock n r) :
    (2 : ℝ) ^ OpenCircuitDescent.circuitRise n r <
      ((r : ℝ) * (2 : ℝ) ^ (824 : ℕ) * (OpenCircuitDescent.circuitRise n r : ℝ) ^ (10 : ℕ)) ^
        ((γ ^ r - 1) / (γ - 1)) :=
  open_circuit_effective_K_bound_subLog3 matveevThreeLogHyp_proved hn hr hnd hc

/-- **Unconditional positive-window emptiness theorem** with strictly sub-`log₂ 3` base `γ`. -/
theorem positive_window_emptiness_subLog3_unconditional
    {w : List ℕ} (hw : ∀ e ∈ w, 1 ≤ e) {v : ℕ} (hv : Odd v)
    (hcongr : 2 ^ wordSum w * v ≡ wordCarry w [MOD 3 ^ w.length])
    {M : ℝ} (hM : 0 < M)
    (hwin : (v : ℝ) ≤ M * ((3 : ℝ) / 2) ^ w.length) :
    let k := w.length
    let r := wordGeTwoCount w
    let t := wordExcess w
    let G_r := (γ ^ (r + 1) - 1) / (γ - 1)
    let G_t := (γ ^ (t + 1) - 1) / (γ - 1)
    ((k : ℝ) + 1) ≤ G_r * Real.logb 2 (M * (2 : ℝ) ^ t + 1) ∧
    ((k : ℝ) + 1) ≤ G_t * Real.logb 2 (M * (2 : ℝ) ^ t + 1) :=
  positive_window_emptiness_subLog3 matveevThreeLogHyp_proved hw hv hcongr hM hwin

end Langlands.MatveevBridge
