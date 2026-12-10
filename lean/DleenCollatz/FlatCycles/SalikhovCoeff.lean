import DleenCollatz.FlatCycles.SalikhovTelescope

/-!
# Paper 20, Appendix A: coefficient algebra for the Salikhov rows

* the universal telescoping identity in operator form;
* the residue functional `Res` and its annihilation of exact derivatives;
* the recurrence and the explicit size bound for the residue row `Aa n`;
* the rescaling between the `ω`-coefficients and Salikhov's `P(u)`-coefficients.
-/

namespace Collatz.FlatCycles.SalikhovEffective

open Polynomial Finset

/-! ### Computable coefficients of `q^n` -/

def qcoef : ℕ → ℤ
  | 0 => 1
  | 1 => -147
  | 2 => 7202
  | 3 => -117600
  | _ => 0

/-- `hc n i` is the coefficient of `ω^i` in `q(ω)^n` (computable mirror). -/
def hc : ℕ → ℕ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | n+1, i => ∑ j ∈ range 4, if j ≤ i then qcoef j * hc n (i - j) else 0

/-- Central binomial weights `12^k C(2k,k)`. -/
def rr (k : ℕ) : ℤ := 12^k * ((2*k).choose k : ℤ)

/-- The residue row. -/
def Aa (n : ℕ) : ℤ := ∑ i ∈ range (2*n+1), hc n i * rr (2*n-i)

noncomputable section

theorem q_expand : q = C 1 + C (-147) * X + C 7202 * X^2 + C (-117600) * X^3 := by
  simp only [q, map_one, map_neg, map_ofNat]
  ring

theorem coeff_mul_CX (p : ℤ[X]) (a : ℤ) (j i : ℕ) :
    (p * (C a * X^j)).coeff i = if j ≤ i then a * p.coeff (i - j) else 0 := by
  rw [show p * (C a * X^j) = C a * (p * X^j) by ring, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

theorem hc_eq (n i : ℕ) : hc n i = (q^n).coeff i := by
  induction n generalizing i with
  | zero => simp [hc, coeff_one]
  | succ n ih =>
    have h1 : q^(n+1) =
        q^n * (C 1 * X^0) + q^n * (C (-147) * X^1) + q^n * (C 7202 * X^2) +
          q^n * (C (-117600) * X^3) := by
      rw [pow_succ]
      nth_rewrite 2 [q_expand]
      ring
    rw [h1, coeff_add, coeff_add, coeff_add, coeff_mul_CX, coeff_mul_CX, coeff_mul_CX,
      coeff_mul_CX]
    simp only [hc, sum_range_succ, sum_range_zero, qcoef, ih]
    simp

/-! ### The telescoping identity in operator form -/

theorem derivative_V (n : ℕ) : derivative (V n) = Vwd (n : ℤ[X]) :=
  derivative_Vw _ (derivative_natCast)

theorem telescope_identity (n : ℕ) (hn : 1 ≤ n) :
    D (2*n+6) (V n * q^n) =
      C (cpZ0 n) * q^n * X^6 + C (cpZ1 n) * q^(n+1) * X^4 +
      C (cpZ2 n) * q^(n+2) * X^2 + C (cpZ3 n) * q^(n+3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr := reduced_identity (((m+1 : ℕ) : ℤ[X]))
  have hd : derivative (V (m+1) * q^(m+1)) =
      Vwd (((m+1 : ℕ) : ℤ[X])) * q^(m+1) +
        V (m+1) * (((m+1 : ℕ) : ℤ[X]) * q^m * (-147 + 14404*X - 352800*X^2)) := by
    rw [derivative_mul, derivative_V, derivative_pow, derivative_q]
    simp
  rw [D, hd]
  simp only [V, cpZ0, cpZ1, cpZ2, cpZ3, map_add, map_mul, map_pow, map_sub, map_neg,
    map_ofNat, map_natCast]
  push_cast at hr ⊢
  linear_combination q^m * hr

/-! ### The residue functional -/

def Res (M : ℕ) (g : ℤ[X]) : ℤ := ∑ i ∈ range M, g.coeff i * rr (M-1-i)

theorem Res_add (M : ℕ) (f g : ℤ[X]) : Res M (f + g) = Res M f + Res M g := by
  simp [Res, add_mul, sum_add_distrib]

theorem Res_sub (M : ℕ) (f g : ℤ[X]) : Res M (f - g) = Res M f - Res M g := by
  simp [Res, sub_mul, sum_sub_distrib]

theorem Res_C_mul (M : ℕ) (c : ℤ) (g : ℤ[X]) : Res M (C c * g) = c * Res M g := by
  simp [Res, mul_sum, mul_assoc]

theorem Res_mul_X_sq (M : ℕ) (g : ℤ[X]) : Res (M+2) (g * X^2) = Res M g := by
  unfold Res
  rw [sum_range_succ', sum_range_succ']
  have h0 : (g * X^2).coeff 0 = 0 := by simp [coeff_mul_X_pow']
  have h1 : (g * X^2).coeff (0+1) = 0 := by simp [coeff_mul_X_pow']
  rw [h0, h1, zero_mul, zero_mul, add_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  have h2 : (g * X^2).coeff (i+1+1) = g.coeff i := by
    rw [show i+1+1 = i+2 by ring, coeff_mul_X_pow]
  rw [h2, show M+2-1-(i+1+1) = M-1-i by omega]

theorem Res_mul_X_pow_two (M : ℕ) (g : ℤ[X]) (j : ℕ) :
    Res (M + 2*j) (g * X^(2*j)) = Res M g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show M + 2*(j+1) = (M + 2*j) + 2 by ring, show g * X^(2*(j+1)) = (g * X^(2*j)) * X^2 by ring,
      Res_mul_X_sq, ih]

theorem Res_monomial (M j : ℕ) (c : ℤ) :
    Res M (C c * X^j) = if j < M then c * rr (M-1-j) else 0 := by
  unfold Res
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_ite_eq']
  simp [mem_range]

theorem D_add (M : ℕ) (f g : ℤ[X]) : D M (f + g) = D M f + D M g := by
  simp only [D, derivative_add]; ring

theorem D_monomial (M i : ℕ) (a : ℤ) :
    D M (C a * X^i) = C (a*((i:ℤ)-M)) * X^i - C (a*(48*((i:ℤ)-M)+24)) * X^(i+1) := by
  rcases i with _ | k
  · simp only [D, pow_zero, mul_one, derivative_C, mul_zero, map_mul, map_sub, map_add,
      map_natCast, map_ofNat, Nat.cast_zero, map_zero]
    ring
  · simp only [D, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, map_mul,
      map_sub, map_add, map_natCast, map_ofNat]
    push_cast
    ring

theorem rr_succ (k : ℕ) : ((k:ℤ)+1) * rr (k+1) = (48*k+24) * rr k := by
  have h := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((k:ℤ)+1) * ((2*(k+1)).choose (k+1) : ℤ) = 2*(2*k+1) * ((2*k).choose k : ℤ) := by
    exact_mod_cast h
  unfold rr
  rw [pow_succ]
  linear_combination 12^k*12 * h'

theorem Res_D (M : ℕ) (g : ℤ[X]) : Res (M+1) (D M g) = 0 := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => rw [D_add, Res_add, hf, hg, add_zero]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, D_monomial, Res_sub, Res_monomial, Res_monomial]
    rcases lt_trichotomy i M with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, M = i + k + 1 := ⟨M - i - 1, by omega⟩
      rw [if_pos (by omega), if_pos (by omega), show i+k+1+1-1-i = k+1 by omega,
        show i+k+1+1-1-(i+1) = k by omega]
      have := rr_succ k
      push_cast
      linear_combination (-a) * this
    · subst h
      rw [if_pos (by omega), if_neg (by omega)]
      simp
    · rw [if_neg (by omega), if_neg (by omega)]
      simp

/-! ### The residue row and its recurrence -/

theorem Aa_eq_Res (n : ℕ) : Aa n = Res (2*n+1) (q^n) := by
  unfold Aa Res
  refine sum_congr rfl fun i _ => ?_
  rw [hc_eq, show 2*n+1-1-i = 2*n-i by omega]

theorem Aa_rec (n : ℕ) (hn : 1 ≤ n) :
    cpZ0 n * Aa n + cpZ1 n * Aa (n+1) + cpZ2 n * Aa (n+2) + cpZ3 n * Aa (n+3) = 0 := by
  have h := congrArg (Res (2*n+6+1)) (telescope_identity n hn)
  rw [Res_D] at h
  simp only [mul_assoc, Res_add, Res_C_mul] at h
  have e0 : Res (2*n+6+1) (q^n * X^6) = Aa n := by
    rw [Aa_eq_Res, ← Res_mul_X_pow_two (2*n+1) (q^n) 3]
  have e1 : Res (2*n+6+1) (q^(n+1) * X^4) = Aa (n+1) := by
    rw [Aa_eq_Res, ← Res_mul_X_pow_two (2*(n+1)+1) (q^(n+1)) 2]
    congr 1
  have e2 : Res (2*n+6+1) (q^(n+2) * X^2) = Aa (n+2) := by
    rw [Aa_eq_Res, ← Res_mul_X_pow_two (2*(n+2)+1) (q^(n+2)) 1]
    congr 1
  have e3 : Res (2*n+6+1) (q^(n+3)) = Aa (n+3) := by
    rw [Aa_eq_Res, show 2*(n+3)+1 = 2*n+6+1 by ring]
  rw [e0, e1, e2, e3] at h
  linarith

/-! ### Rescaling to Salikhov's polynomial `P(u)` -/

def PZ : ℤ[X] := (C 1176 - X)*(C 1200 - X)*(C 1225 - X)

/-- Coefficients of `P(u)^n`. -/
def gc (n i : ℕ) : ℤ := (PZ^n).coeff i

theorem q_scale : C ((58800:ℤ)^2) * q = C 2 * PZ.comp (C 58800 * X) := by
  rw [PZ, mul_comp, mul_comp, sub_comp, sub_comp, sub_comp, C_comp, C_comp, C_comp, X_comp]
  simp only [q, map_pow, map_ofNat]
  ring

theorem hc_gc (n i : ℕ) : (58800:ℤ)^(2*n) * hc n i = 2^n * 58800^i * gc n i := by
  have h := congrArg (fun p => p^n) q_scale
  simp only [mul_pow, ← map_pow, ← pow_mul, ← pow_comp] at h
  have hc' := congrArg (fun p => p.coeff i) h
  simp only [coeff_C_mul, comp_C_mul_X_coeff] at hc'
  rw [hc_eq, gc]
  linear_combination hc'

theorem hc_high (n e : ℕ) : hc n (2*n+1+e) = 2^n * 58800^(e+1) * gc n (2*n+1+e) := by
  have h := hc_gc n (2*n+1+e)
  have hpos : (58800:ℤ)^(2*n) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  rw [h, show 2*n+1+e = 2*n + (e+1) by ring, pow_add]
  ring

/-! ### Size of the residue row -/

def qN : ℕ[X] := (1 + 48*X)*(1+49*X)*(1+50*X)

theorem qN_map : qN.map (Nat.castRingHom ℤ) = q.comp (C (-1) * X) := by
  simp only [qN, q, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_ofNat, Polynomial.map_X, mul_comp, sub_comp, one_comp, X_comp]
  simp only [map_neg, map_one]
  have h48 : (48 : ℤ[X]).comp (-1 * X) = 48 := by
    rw [show (48 : ℤ[X]) = C 48 by simp, C_comp]
  have h49 : (49 : ℤ[X]).comp (-1 * X) = 49 := by
    rw [show (49 : ℤ[X]) = C 49 by simp, C_comp]
  have h50 : (50 : ℤ[X]).comp (-1 * X) = 50 := by
    rw [show (50 : ℤ[X]) = C 50 by simp, C_comp]
  rw [h48, h49, h50]
  ring

theorem hc_abs (n i : ℕ) : |hc n i| = ((qN^n).coeff i : ℤ) := by
  have h : ((qN^n).map (Nat.castRingHom ℤ)).coeff i = ((q^n).comp (C (-1) * X)).coeff i := by
    rw [Polynomial.map_pow, qN_map, pow_comp]
  rw [coeff_map, comp_C_mul_X_coeff] at h
  simp only [eq_natCast] at h
  rw [hc_eq]
  have hs : |(q^n).coeff i| = |(-1)^i * (q^n).coeff i| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [hs, mul_comm, ← h]
  exact abs_of_nonneg (by positivity)

theorem natDegree_qN : qN.natDegree ≤ 3 := by
  unfold qN
  compute_degree!

theorem rr_le (k : ℕ) : (rr k : ℝ) ≤ 48^k := by
  have h := Nat.centralBinom_le_four_pow k
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((2*k).choose k : ℝ) ≤ 4^k := by exact_mod_cast h
  unfold rr
  push_cast
  calc (12:ℝ)^k * ((2*k).choose k : ℝ) ≤ 12^k * 4^k := by gcongr
    _ = 48^k := by rw [← mul_pow]; norm_num

theorem rr_nonneg (k : ℕ) : 0 ≤ rr k := by unfold rr; positivity

theorem Aa_abs_le (n : ℕ) : |(Aa n : ℝ)| ≤ 19012^n := by
  set c : ℕ → ℝ := fun i => ((qN^n).coeff i : ℝ) with hcdef
  have hcabs : ∀ i, |(hc n i : ℝ)| = c i := by
    intro i
    have := hc_abs n i
    rw [hcdef]
    simp only
    rw [← Int.cast_abs, this]
    simp
  have hc0 : ∀ i, 0 ≤ c i := fun i => by rw [hcdef]; positivity
  have heval : ∑ i ∈ range (3*n+1), c i * (1/48:ℝ)^i = (19012/48^2 : ℝ)^n := by
    have hdeg : (qN^n).natDegree < 3*n+1 := by
      have := natDegree_pow_le_of_le n natDegree_qN
      omega
    have h1 := eval₂_eq_sum_range' (Nat.castRingHom ℝ) hdeg (1/48 : ℝ)
    rw [eval₂_pow] at h1
    have h2 : qN.eval₂ (Nat.castRingHom ℝ) (1/48 : ℝ) = 19012/48^2 := by
      simp [qN]; norm_num
    rw [h2] at h1
    rw [h1]
    rfl
  unfold Aa
  push_cast
  calc |∑ i ∈ range (2*n+1), (hc n i : ℝ) * (rr (2*n-i) : ℝ)|
      ≤ ∑ i ∈ range (2*n+1), |(hc n i : ℝ) * (rr (2*n-i) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (2*n+1), c i * (48^(2*n) * (1/48:ℝ)^i) := by
        refine sum_le_sum fun i hi => ?_
        have hi' : i ≤ 2*n := by simp [mem_range] at hi; omega
        rw [abs_mul, hcabs, abs_of_nonneg (by exact_mod_cast rr_nonneg _)]
        have : (48:ℝ)^(2*n) * (1/48)^i = 48^(2*n-i) := by
          rw [one_div_pow, pow_sub₀ _ (by norm_num) hi']
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (rr_le _) (hc0 i)
    _ = 48^(2*n) * ∑ i ∈ range (2*n+1), c i * (1/48:ℝ)^i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    _ ≤ 48^(2*n) * ∑ i ∈ range (3*n+1), c i * (1/48:ℝ)^i := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
        intro i _ _
        exact mul_nonneg (hc0 i) (pow_nonneg (by norm_num) i)
    _ = 19012^n := by
        rw [heval, pow_mul, ← mul_pow]; norm_num

end
end Collatz.FlatCycles.SalikhovEffective

