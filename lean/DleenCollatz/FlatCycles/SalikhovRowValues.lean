import DleenCollatz.FlatCycles.SalikhovAntideriv
import Collatz.RhinExplicit.LcmThree

/-!
# Paper 20, Appendix A: endpoint evaluation and integral rows

`Gfull n (1/24) - Gfull n t₀ = Aa n * θ + Bint / lcm(1,…,2n)` at the two
endpoints `t₀ = 1/28` (`θ = log (4/3)`) and `t₀ = 1/30` (`θ = log (3/2)`),
with explicit integers `Bint`.
-/

namespace Collatz.FlatCycles.SalikhovEffective

open Polynomial Finset Erdos1135.NumberTheory.Rhin

noncomputable section

/-- `lcm(1,…,2n)`. -/
def Lc (n : ℕ) : ℕ := rangeLCM (2*n)

def jdiv (n j : ℕ) : ℤ := ((Lc n / j : ℕ) : ℤ)

def betaZ (d e : ℤ) (n k : ℕ) : ℤ :=
  ∑ m ∈ range k, ((k+m).choose m : ℤ) * 12^m * (d^(k-m) - e^(k-m)) * jdiv n (k-m)

def gammaZ (α β : ℤ) (n e : ℕ) : ℤ :=
  ∑ l ∈ range (e+1), (e.choose l : ℤ) * (-1)^l * 1225^(e-l) * α^l * β * jdiv n (2*l+1)

def gq (n e : ℕ) : ℤ := hc n (2*n+1+e) / (2^n * 58800^(e+1))

def Bint (d e α β : ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range (2*n+1), hc n i * betaZ d e n (2*n-i) +
    ∑ e' ∈ range n, 2^n * gq n e' * gammaZ α β n e'

def B1 (n : ℕ) : ℤ := Bint 28 21 25 350 n
def B2 (n : ℕ) : ℤ := Bint 30 20 49 490 n

theorem hc_high_gq (n e : ℕ) : hc n (2*n+1+e) = 2^n * 58800^(e+1) * gq n e := by
  rw [gq, hc_high n e, Int.mul_ediv_cancel_left]
  positivity

theorem jdiv_cast {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ 2*n) :
    (jdiv n j : ℝ) = (Lc n : ℝ) / j := by
  unfold jdiv Lc
  rw [Int.cast_natCast, Nat.cast_div (denominator_dvd_rangeLCM hj hjn)]
  exact_mod_cast (by omega : j ≠ 0)

theorem Lc_pos (n : ℕ) : (0 : ℝ) < Lc n := by
  unfold Lc; exact_mod_cast rangeLCM_pos _

theorem Lc_le (n : ℕ) : (Lc n : ℝ) ≤ 9^n := by
  unfold Lc
  have h := Collatz.RhinExplicit.rangeLCM_le_three_pow (2*n)
  have h' : ((rangeLCM (2*n) : ℕ) : ℝ) ≤ ((3^(2*n) : ℕ) : ℝ) := by exact_mod_cast h
  rw [pow_mul] at h'
  push_cast at h'
  norm_num at h'
  exact h'

/-! ### Evaluation of the pieces -/

theorem Gk_eval (k : ℕ) {t s d e : ℝ} (hs : 12*t = s) (hs0 : 0 < s) (hs1 : 0 < 1-s)
    (hd : 12/s = d) (he : 12/(1-s) = e) :
    Gk k t = (rr k : ℝ) * (Real.log s - Real.log (1-s)) -
      ∑ m ∈ range k, ((k+m).choose m : ℝ) * 12^m * (d^(k-m) - e^(k-m)) / ((k-m : ℕ) : ℝ) := by
  unfold Gk rr
  rw [hs, mul_add, sub_eq_add_neg (_ * _), ← sum_neg_distrib, mul_sum]
  push_cast
  congr 1
  · ring
  · refine sum_congr rfl fun m hm => ?_
    have hm' : m < k := mem_range.mp hm
    have hk : (12:ℝ)^k = 12^m * 12^(k-m) := by rw [← pow_add]; congr 1; omega
    have h1 : (12:ℝ)^(k-m) * ((1-s)^(k-m))⁻¹ = e^(k-m) := by
      rw [← he, div_pow, div_eq_mul_inv]
    have h2 : (12:ℝ)^(k-m) * (s^(k-m))⁻¹ = d^(k-m) := by
      rw [← hd, div_pow, div_eq_mul_inv]
    rw [hk]
    linear_combination (12^m * ((k+m).choose m : ℝ) / ((k-m : ℕ) : ℝ)) * (h1 - h2)

theorem Gk_end (k : ℕ) : Gk k (1/24) = 0 := by
  unfold Gk
  norm_num

theorem Pe_end (e : ℕ) : Pe e (1/24) = 0 := by
  unfold Pe
  refine sum_eq_zero fun l _ => ?_
  simp

theorem pe_scale (δ : ℝ) (j l : ℕ) :
    (58800:ℝ)^(j+l+1) * (1/48)^j * (-12)^l * (-δ)^(2*l+1) =
      -((-1)^l * 1225^j * (58800*12*δ^2)^l * (58800*δ)) := by
  rw [show j+l+1 = j + l + 1 from rfl, pow_add, pow_add, show 2*l+1 = 2*l + 1 from rfl,
    pow_add, pow_mul, mul_pow, mul_pow]
  have h1 : (58800:ℝ)^j * (1/48)^j = 1225^j := by rw [← mul_pow]; norm_num
  have h2 : ((-δ)^2) = δ^2 := by ring
  rw [h2]
  have h3 : (58800:ℝ)^l * (-12)^l * (δ^2)^l = (-1)^l * (58800^l * 12^l * (δ^2)^l) := by
    rw [show (-12:ℝ) = -1 * 12 by norm_num, mul_pow]; ring
  linear_combination (-(58800:ℝ) * δ) * ((1225:ℝ)^j) * h3 + 0 * h1 +
    (58800:ℝ)^l * (-12)^l * (δ^2)^l * (-δ) * 58800 * h1

theorem Pe_eval (e : ℕ) {t δ α β : ℝ} (ht : t - 1/24 = -δ) (hα : 58800*12*δ^2 = α)
    (hβ : 58800*δ = β) :
    (58800:ℝ)^(e+1) * Pe e t =
      -∑ l ∈ range (e+1), (e.choose l : ℝ) * (-1)^l * 1225^(e-l) * α^l * β / ((2*l+1 : ℕ) : ℝ) := by
  unfold Pe
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ≤ e := by have := mem_range.mp hl; omega
  have hs := pe_scale δ (e-l) l
  rw [show e-l+l+1 = e+1 by omega, hα, hβ] at hs
  rw [ht]
  push_cast
  have h2 : (2*(l:ℝ)+1) ≠ 0 := by positivity
  field_simp
  linear_combination ((e.choose l : ℝ)) * hs

/-! ### The row identity -/

theorem row_identity (n : ℕ) {t θ s : ℝ} {d e α β : ℤ} {δ : ℝ}
    (hs : 12*t = s) (hs0 : 0 < s) (hs1 : 0 < 1-s)
    (hd : 12/s = d) (he : 12/(1-s) = e) (hθ : Real.log s - Real.log (1-s) = -θ)
    (ht : t - 1/24 = -δ) (hα : 58800*12*δ^2 = α) (hβ : 58800*δ = β) :
    Gfull n (1/24) - Gfull n t = Aa n * θ + (Bint d e α β n : ℝ) / Lc n := by
  have hL := Lc_pos n
  have hend : Gfull n (1/24) = 0 := by
    unfold Gfull
    simp only [Gk_end, Pe_end, mul_zero, sum_const_zero, add_zero]
  rw [hend, zero_sub]
  have hbeta : ∀ i ∈ range (2*n+1), (hc n i : ℝ) * Gk (2*n-i) t =
      -((hc n i : ℝ) * (rr (2*n-i) : ℝ) * θ + (hc n i : ℝ) * (betaZ d e n (2*n-i) : ℝ) / Lc n) := by
    intro i hi
    have hi' : i ≤ 2*n := by have := mem_range.mp hi; omega
    rw [Gk_eval (2*n-i) hs hs0 hs1 hd he, hθ]
    have hb : (betaZ d e n (2*n-i) : ℝ) / Lc n =
        ∑ m ∈ range (2*n-i), (((2*n-i)+m).choose m : ℝ) * 12^m *
          ((d:ℝ)^((2*n-i)-m) - (e:ℝ)^((2*n-i)-m)) / (((2*n-i)-m : ℕ) : ℝ) := by
      unfold betaZ
      push_cast
      rw [sum_div]
      refine sum_congr rfl fun m hm => ?_
      have hm' : m < 2*n-i := mem_range.mp hm
      rw [jdiv_cast (by omega) (by omega)]
      field_simp
    rw [mul_div_assoc, hb]
    ring
  have hgam : ∀ e' ∈ range n, (hc n (2*n+1+e') : ℝ) * Pe e' t =
      -((2:ℝ)^n * (gq n e' : ℝ) * (gammaZ α β n e' : ℝ) / Lc n) := by
    intro e' he'
    have he'' : e' < n := mem_range.mp he'
    rw [hc_high_gq]
    push_cast
    have hp := Pe_eval e' ht hα hβ
    have hg : (gammaZ α β n e' : ℝ) / Lc n =
        ∑ l ∈ range (e'+1), (e'.choose l : ℝ) * (-1)^l * 1225^(e'-l) * (α:ℝ)^l * (β:ℝ) /
          ((2*l+1 : ℕ) : ℝ) := by
      unfold gammaZ
      push_cast
      rw [sum_div]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l ≤ e' := by have := mem_range.mp hl; omega
      rw [jdiv_cast (by omega) (by omega)]
      push_cast
      field_simp
    rw [mul_div_assoc, hg]
    linear_combination (2:ℝ)^n * (gq n e' : ℝ) * hp
  unfold Gfull Bint Aa
  rw [sum_congr rfl hbeta, sum_congr rfl hgam]
  push_cast
  rw [sum_neg_distrib, sum_neg_distrib, add_div, sum_div, sum_div, sum_mul]
  simp only [sum_add_distrib]
  ring

theorem row_identity1 (n : ℕ) :
    Gfull n (1/24) - Gfull n (1/28) = Aa n * Real.log (4/3) + (B1 n : ℝ) / Lc n := by
  apply row_identity n (s := 3/7) (δ := 1/168) <;> norm_num
  rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]
  norm_num

theorem row_identity2 (n : ℕ) :
    Gfull n (1/24) - Gfull n (1/30) = Aa n * Real.log (3/2) + (B2 n : ℝ) / Lc n := by
  apply row_identity n (s := 2/5) (δ := 1/120) <;> norm_num
  rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]
  norm_num

end
end Collatz.FlatCycles.SalikhovEffective

