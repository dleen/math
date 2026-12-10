import DleenCollatz.FlatCycles.SalikhovBounds
import DleenCollatz.FlatCycles.SalikhovTransfer

/-!
# Paper 20, Appendix A: the unconditional effective Salikhov input

This module proves `EffectiveSalikhovInput` with exactly the displayed constant
`1/(2·171108³·R^(32/7))` for every `0 < R ≤ K ≤ 2R`.

* rows `(Q_n, P_{1n}, P_{2n}) = (lcm(1..2n)·Aa n, B1 n, B2 n)` are integers;
* `|Q_n| ≤ 171108^n` and `|Q_n θ_i + P_{in}| ≤ (5/12)(1431/20000)^n`;
* the rows satisfy Salikhov's four-term recurrence, so the window
  determinant obeys `c₃(n) W_{n+1} = -c₀(n) W_n` with `W_1 = 6153 ≠ 0`;
* the transfer to `K log 2 - R log 3` follows Appendix A verbatim.
-/

namespace Collatz.FlatCycles.SalikhovEffective

open Polynomial Finset

noncomputable section

def Iw (t0 : ℝ) (n : ℕ) : ℝ := Gfull n (1/24) - Gfull n t0

theorem omr_28 : omr (1/28) = 1/49 := by unfold omr; norm_num
theorem omr_30 : omr (1/30) = 1/50 := by unfold omr; norm_num

theorem Hf_end (n : ℕ) : Hf n (1/24) = 0 := by unfold Hf; norm_num

theorem Hf_root (n : ℕ) (hn : 1 ≤ n) {t0 : ℝ} (h : qr (omr t0) = 0) : Hf n t0 = 0 := by
  unfold Hf
  rw [map_mul, map_pow, aeval_q, h, zero_pow (by omega : n ≠ 0)]
  simp

/-! ### Integrated recurrence and geometric bound -/

theorem Iw_rec (n : ℕ) (hn : 1 ≤ n) {t0 : ℝ} (h1 : 1/30 ≤ t0) (h2 : t0 < 1/24)
    (hroot : qr (omr t0) = 0) :
    (cpZ0 n : ℝ) * Iw t0 n + (cpZ1 n : ℝ) * Iw t0 (n+1) + (cpZ2 n : ℝ) * Iw t0 (n+2) +
      (cpZ3 n : ℝ) * Iw t0 (n+3) = 0 := by
  have hd : ∀ x ∈ Set.Icc t0 (1/24), HasDerivAt (fun t => (cpZ0 n : ℝ) * Gfull n t +
      (cpZ1 n : ℝ) * Gfull (n+1) t + (cpZ2 n : ℝ) * Gfull (n+2) t +
      (cpZ3 n : ℝ) * Gfull (n+3) t - Hf n t) 0 x := by
    intro x hx
    have a0 : 0 < 12*x := by linarith [hx.1]
    have a1 : 0 < 1-12*x := by linarith [hx.2]
    have hω : omr x ≠ 0 := by
      have := (omr_bounds (by linarith [hx.1]) hx.2).1
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) this)
    have h := (((((hasDerivAt_Gfull n a0 a1).const_mul (cpZ0 n : ℝ)).add
      ((hasDerivAt_Gfull (n+1) a0 a1).const_mul (cpZ1 n : ℝ))).add
      ((hasDerivAt_Gfull (n+2) a0 a1).const_mul (cpZ2 n : ℝ))).add
      ((hasDerivAt_Gfull (n+3) a0 a1).const_mul (cpZ3 n : ℝ))).sub (hasDerivAt_Hf n hn hω)
    exact h.congr_deriv (by ring)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope _ (fun _ => (0:ℝ)) h2
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  have hne : (1/24 : ℝ) - t0 ≠ 0 := by linarith
  rw [eq_div_iff hne, zero_mul] at hc
  rw [Hf_end, Hf_root n hn hroot] at hc
  unfold Iw
  linarith

theorem Iw_bound (n : ℕ) {t0 : ℝ} (h1 : 1/30 ≤ t0) (h2 : t0 < 1/24) :
    |(Lc n : ℝ) * Iw t0 n| ≤ 5/12 * (1431/20000)^n := by
  have hb := Gfull_diff_le n h1 h2
  have hL := Lc_le n
  have hL0 := Lc_pos n
  rw [abs_mul, abs_of_pos hL0]
  unfold Iw
  calc (Lc n : ℝ) * |Gfull n (1/24) - Gfull n t0|
      ≤ 9^n * ((1/24 - t0) * (50 * (159/20000)^n)) :=
        mul_le_mul hL hb (abs_nonneg _) (by positivity)
    _ ≤ 9^n * ((1/120) * (50 * (159/20000)^n)) := by
        gcongr
        linarith
    _ = 5/12 * (1431/20000)^n := by
        rw [show (1431/20000:ℝ) = 9 * (159/20000) by norm_num, mul_pow]
        ring

theorem I1_eq (n : ℕ) : Iw (1/28) n = Aa n * Real.log (4/3) + (B1 n : ℝ) / Lc n :=
  row_identity1 n

theorem I2_eq (n : ℕ) : Iw (1/30) n = Aa n * Real.log (3/2) + (B2 n : ℝ) / Lc n :=
  row_identity2 n

theorem Aa_rec_real (n : ℕ) (hn : 1 ≤ n) :
    (cpZ0 n : ℝ) * Aa n + (cpZ1 n : ℝ) * Aa (n+1) + (cpZ2 n : ℝ) * Aa (n+2) +
      (cpZ3 n : ℝ) * Aa (n+3) = 0 := by
  exact_mod_cast Aa_rec n hn

/-! ### The window determinant -/

def xr (n : ℕ) : ℝ := Aa n
def yr (n : ℕ) : ℝ := (B1 n : ℝ) / Lc n
def zr (n : ℕ) : ℝ := (B2 n : ℝ) / Lc n

theorem yr_rec (n : ℕ) (hn : 1 ≤ n) :
    (cpZ0 n : ℝ) * yr n + (cpZ1 n : ℝ) * yr (n+1) + (cpZ2 n : ℝ) * yr (n+2) +
      (cpZ3 n : ℝ) * yr (n+3) = 0 := by
  have h := Iw_rec n hn (t0 := 1/28) (by norm_num) (by norm_num)
    (by rw [omr_28]; unfold qr; norm_num)
  rw [I1_eq, I1_eq, I1_eq, I1_eq] at h
  have ha := Aa_rec_real n hn
  unfold yr
  linear_combination h - Real.log (4/3) * ha

theorem zr_rec (n : ℕ) (hn : 1 ≤ n) :
    (cpZ0 n : ℝ) * zr n + (cpZ1 n : ℝ) * zr (n+1) + (cpZ2 n : ℝ) * zr (n+2) +
      (cpZ3 n : ℝ) * zr (n+3) = 0 := by
  have h := Iw_rec n hn (t0 := 1/30) (by norm_num) (by norm_num)
    (by rw [omr_30]; unfold qr; norm_num)
  rw [I2_eq, I2_eq, I2_eq, I2_eq] at h
  have ha := Aa_rec_real n hn
  unfold zr
  linear_combination h - Real.log (3/2) * ha

def Wd (n : ℕ) : ℝ :=
  xr n * (yr (n+1) * zr (n+2) - zr (n+1) * yr (n+2)) -
    yr n * (xr (n+1) * zr (n+2) - zr (n+1) * xr (n+2)) +
    zr n * (xr (n+1) * yr (n+2) - yr (n+1) * xr (n+2))

theorem Wd_rec (n : ℕ) (hn : 1 ≤ n) :
    (cpZ3 n : ℝ) * Wd (n+1) = -(cpZ0 n : ℝ) * Wd n := by
  have hx := Aa_rec_real n hn
  have hy := yr_rec n hn
  have hz := zr_rec n hn
  unfold Wd
  simp only [show n+1+1 = n+2 by ring, show n+1+2 = n+3 by ring]
  unfold xr at *
  linear_combination
    (yr (n+1) * zr (n+2) - zr (n+1) * yr (n+2)) * hx +
    (zr (n+1) * (Aa (n+2) : ℝ) - (Aa (n+1) : ℝ) * zr (n+2)) * hy +
    ((Aa (n+1) : ℝ) * yr (n+2) - yr (n+1) * (Aa (n+2) : ℝ)) * hz

theorem row_values : Aa 1 = 4538 ∧ Aa 2 = 52387204 ∧ Aa 3 = 694663693928 ∧
    Lc 1 = 2 ∧ Lc 2 = 12 ∧ Lc 3 = 60 ∧
    B1 1 = -2611 ∧ B2 1 = -3680 ∧ B1 2 = -180850313 ∧ B2 2 = -254894200 ∧
    B1 3 = -11990537467573 ∧ B2 3 = -16899713385440 := by
  decide +kernel

theorem Wd_one : Wd 1 = 6153 := by
  obtain ⟨a1, a2, a3, l1, l2, l3, b11, b21, b12, b22, b13, b23⟩ := row_values
  unfold Wd xr yr zr
  simp only [show 1+1 = 2 by rfl, show 1+2 = 3 by rfl, a1, a2, a3, l1, l2, l3, b11, b21, b12,
    b22, b13, b23]
  norm_num

theorem cpZ0_pos (n : ℕ) : (0:ℝ) < cpZ0 n := by
  have : (0:ℤ) < cpZ0 n := by unfold cpZ0; positivity
  exact_mod_cast this

theorem cpZ3_pos (n : ℕ) : (0:ℝ) < cpZ3 n := by
  have : (0:ℤ) < cpZ3 n := by unfold cpZ3; positivity
  exact_mod_cast this

theorem Wd_ne (n : ℕ) (hn : 1 ≤ n) : Wd n ≠ 0 := by
  induction n, hn using Nat.le_induction with
  | base => rw [Wd_one]; norm_num
  | succ n hn ih =>
    intro h0
    have h := Wd_rec n hn
    rw [h0, mul_zero] at h
    have := cpZ0_pos n
    have : Wd n = 0 := by
      have h' : (cpZ0 n : ℝ) * Wd n = 0 := by linarith
      rcases mul_eq_zero.mp h' with h'' | h''
      · linarith
      · exact h''
    exact ih this

/-- Independence: no nonzero `(0,a,b)` annihilates three successive rows. -/
theorem exists_nonzero (n : ℕ) (hn : 1 ≤ n) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ j < 3, a * B1 (n+j) + b * B2 (n+j) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have he : ∀ j < 3, (a:ℝ) * yr (n+j) + (b:ℝ) * zr (n+j) = 0 := by
    intro j hj
    have h := hcon j hj
    have hL := Lc_pos (n+j)
    unfold yr zr
    have h' : ((a * B1 (n+j) + b * B2 (n+j) : ℤ) : ℝ) = 0 := by exact_mod_cast h
    push_cast at h'
    field_simp
    linarith
  have e0 := he 0 (by norm_num)
  have e1 := he 1 (by norm_num)
  have e2 := he 2 (by norm_num)
  simp only [add_zero] at e0
  have hW := Wd_ne n hn
  have ha : (a:ℝ) * Wd n = 0 := by
    unfold Wd
    linear_combination
      (xr (n+1) * zr (n+2) - zr (n+1) * xr (n+2)) * (-e0) +
      (xr n * zr (n+2) - zr n * xr (n+2)) * e1 -
      (xr n * zr (n+1) - zr n * xr (n+1)) * e2
  have hb : (b:ℝ) * Wd n = 0 := by
    unfold Wd
    linear_combination
      (xr (n+1) * yr (n+2) - yr (n+1) * xr (n+2)) * e0 -
      (xr n * yr (n+2) - yr n * xr (n+2)) * e1 +
      (xr n * yr (n+1) - yr n * xr (n+1)) * e2
  rcases hab with h | h
  · exact h (by exact_mod_cast (mul_eq_zero.mp ha).resolve_right hW)
  · exact h (by exact_mod_cast (mul_eq_zero.mp hb).resolve_right hW)

/-! ### Transfer to the cycle linear form -/

theorem Q_bound (m : ℕ) : |(Lc m : ℝ) * Aa m| ≤ 171108^m := by
  rw [abs_mul, abs_of_pos (Lc_pos m)]
  calc (Lc m : ℝ) * |(Aa m : ℝ)| ≤ 9^m * 19012^m :=
        mul_le_mul (Lc_le m) (Aa_abs_le m) (abs_nonneg _) (by positivity)
    _ = 171108^m := by rw [← mul_pow]; norm_num

theorem log_split (K R : ℝ) :
    K * Real.log 2 - R * Real.log 3 =
      (K - R) * Real.log (4/3) + (K - 2*R) * Real.log (3/2) := by
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem rate_certificate : (171108:ℝ)^7 * (1431/20000)^32 ≤ 1 := by norm_num

theorem linear_form_lower (K R : ℕ) (hR : 0 < R) (hRK : R ≤ K) (hK : K ≤ 2*R) :
    1/(2*(171108:ℝ)^3*(R:ℝ)^((32:ℝ)/7)) ≤ |(K:ℝ)*Real.log 2 - (R:ℝ)*Real.log 3| := by
  classical
  set ρ : ℝ := 1431/20000 with hρ
  set lam : ℝ := 171108 with hlam
  have hRr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hρ0 : 0 < ρ := by rw [hρ]; norm_num
  have hρ1 : ρ < 1 := by rw [hρ]; norm_num
  have hex : ∃ k : ℕ, 5/12 * (R:ℝ) * ρ^(k+1) ≤ 1/2 := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/(2*(5/12*R)) by positivity) hρ1
    refine ⟨k, ?_⟩
    have h1 : ρ^(k+1) ≤ ρ^k := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    have h2 : 5/12 * (R:ℝ) * ρ^k < 1/2 := by
      rw [lt_div_iff₀ (by positivity)] at hk
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 5/12 * R by positivity)]
  set n0 := Nat.find hex with hn0
  have hspec : 5/12 * (R:ℝ) * ρ^(n0+1) ≤ 1/2 := Nat.find_spec hex
  set n := n0 + 1 with hn
  -- the coefficient vector
  set a : ℤ := (K:ℤ) - R with ha
  set b : ℤ := (K:ℤ) - 2*R with hb
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    omega
  obtain ⟨j, hj, hN⟩ := exists_nonzero n (by omega) a b hab
  set m := n + j with hm
  set N : ℤ := a * B1 m + b * B2 m with hNdef
  have hN1 : (1:ℝ) ≤ |(N:ℝ)| := by
    have : (1:ℤ) ≤ |N| := Int.one_le_abs hN
    exact_mod_cast this
  set Λ : ℝ := (K:ℝ)*Real.log 2 - (R:ℝ)*Real.log 3 with hΛ
  set Q : ℝ := (Lc m : ℝ) * Aa m with hQ
  have hLm := Lc_pos m
  have hid : Q * Λ = (a:ℝ) * ((Lc m : ℝ) * Iw (1/28) m) + (b:ℝ) * ((Lc m : ℝ) * Iw (1/30) m) -
      (N:ℝ) := by
    rw [hΛ, log_split, I1_eq, I2_eq, hQ, hNdef, ha, hb]
    push_cast
    field_simp
    ring
  have hρm : ρ^m ≤ ρ^n := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
  have habs : |(a:ℝ)| + |(b:ℝ)| = R := by
    have h1 : (0:ℝ) ≤ a := by
      have : (0:ℤ) ≤ a := by rw [ha]; omega
      exact_mod_cast this
    have h2 : (b:ℝ) ≤ 0 := by
      have : b ≤ (0:ℤ) := by rw [hb]; omega
      exact_mod_cast this
    rw [abs_of_nonneg h1, abs_of_nonpos h2, ha, hb]
    push_cast
    ring
  have herr : |(a:ℝ) * ((Lc m : ℝ) * Iw (1/28) m) + (b:ℝ) * ((Lc m : ℝ) * Iw (1/30) m)|
      ≤ 1/2 := by
    have e1 := Iw_bound m (t0 := 1/28) (by norm_num) (by norm_num)
    have e2 := Iw_bound m (t0 := 1/30) (by norm_num) (by norm_num)
    rw [← hρ] at e1 e2
    calc _ ≤ |(a:ℝ)| * |(Lc m : ℝ) * Iw (1/28) m| + |(b:ℝ)| * |(Lc m : ℝ) * Iw (1/30) m| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |(a:ℝ)| * (5/12 * ρ^m) + |(b:ℝ)| * (5/12 * ρ^m) := by
          gcongr
      _ = 5/12 * (R:ℝ) * ρ^m := by rw [← habs]; ring
      _ ≤ 5/12 * (R:ℝ) * ρ^n := by gcongr
      _ ≤ 1/2 := hspec
  have hQΛ : 1/2 ≤ |Q| * |Λ| := by
    rw [← abs_mul, hid]
    have := abs_sub_abs_le_abs_sub (N:ℝ) ((a:ℝ) * ((Lc m : ℝ) * Iw (1/28) m) +
      (b:ℝ) * ((Lc m : ℝ) * Iw (1/30) m))
    rw [abs_sub_comm] at this
    linarith
  have hQb : |Q| ≤ lam^m := Q_bound m
  have hlm : lam^m ≤ lam^(n0+3) := pow_le_pow_right₀ (by rw [hlam]; norm_num) (by omega)
  have hΛlow : 1/(2*lam^(n0+3)) ≤ |Λ| := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg Λ, abs_nonneg Q]
  -- the exponent comparison
  have hpow : lam^n0 ≤ (R:ℝ)^((32:ℝ)/7) := by
    have hr0 : (0:ℝ) ≤ (R:ℝ)^((32:ℝ)/7) := by positivity
    have h7 : ((R:ℝ)^((32:ℝ)/7))^7 = (R:ℝ)^32 := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    rcases Nat.eq_zero_or_pos n0 with h0 | h0
    · rw [h0, pow_zero]
      exact Real.one_le_rpow hRr (by norm_num)
    · have hmin : ¬ (5/12 * (R:ℝ) * ρ^(n0-1+1) ≤ 1/2) := Nat.find_min hex (by omega)
      rw [show n0-1+1 = n0 by omega] at hmin
      push Not at hmin
      have hRρ : 1 ≤ (R:ℝ) * ρ^n0 := by nlinarith
      have hc := rate_certificate
      rw [← hρ, ← hlam] at hc
      have key : (lam^n0)^7 ≤ (R:ℝ)^32 := by
        have h1 : (lam^n0)^7 * ((R:ℝ) * ρ^n0)^32 = (lam^7 * ρ^32)^n0 * (R:ℝ)^32 := by ring
        have h2 : (lam^7 * ρ^32)^n0 ≤ 1 := pow_le_one₀ (by positivity) hc
        have h3 : 1 ≤ ((R:ℝ) * ρ^n0)^32 := one_le_pow₀ hRρ
        have h4 : 0 ≤ (lam^n0)^7 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ (R:ℝ)^32 by positivity)]
      rw [← h7] at key
      exact le_of_pow_le_pow_left₀ (by norm_num) hr0 key
  calc 1/(2*(171108:ℝ)^3*(R:ℝ)^((32:ℝ)/7)) ≤ 1/(2*lam^(n0+3)) := by
        rw [← hlam]
        apply one_div_le_one_div_of_le (by positivity)
        rw [pow_add]
        nlinarith [show (0:ℝ) < lam^3 by positivity]
    _ ≤ |Λ| := hΛlow

end

end Collatz.FlatCycles.SalikhovEffective

namespace Collatz.FlatCycles

/-- **The effective Salikhov input, proved.** -/
theorem effectiveSalikhovInput_unconditional : EffectiveSalikhovInput :=
  ⟨fun K R hR hRK hK => SalikhovEffective.linear_form_lower K R hR hRK hK⟩

end Collatz.FlatCycles

