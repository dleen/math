import Collatz.PositiveDensityArchive.Erdos1135.NumberTheory.Rhin.Statement
import Collatz.MussonGap.SignSplitR

/-!
# From an explicit Rhin-type bound to `LinFormHyp`

`linFormHyp_of_explicit` converts any bound of the shape

  `1 ≤ 2 S H^e |u₀ + u₁ log 2 + u₂ log 3|`  for every height `H ≥ 2`

into the cycle-side interface `Collatz.MussonGap.LinFormHyp (2^15) c e`,
`2^L ≤ 2^c k^e (2^L − 3^k)` for `k ≥ 2^15`, `3^k < 2^L`, provided
`(2S + 1) 317^e ≤ 2^c 200^e` and `c ≥ 1`.

Proof: if `2·3^k ≤ 2^L` the claim is `2^L ≤ 2 (2^L − 3^k)`.  Otherwise
`Λ = L log 2 − k log 3 ∈ (0, log 2)`, the height of `(0, L, −k)` is `L`, and
`1 ≤ C Λ` with `C = 2 S L^e`.  From `e^Λ ≥ 1 + Λ`, `2^L − 3^k ≥ 3^k Λ`, so
`C (2^L − 3^k) ≥ 3^k` and `2^L ≤ (C + 1)(2^L − 3^k) ≤ (2S + 1) L^e (2^L − 3^k)`.
Finally `2^L < 2·3^k` and `3^306 ≤ 2^485` give `306 L ≤ 306 + 485 k`, hence
`200 L ≤ 317 k` for `k ≥ 30600`.
-/

namespace Collatz
namespace RhinExplicit

open Erdos1135.NumberTheory.Rhin

theorem le_of_two_pow_le_two_pow {a b : ℕ} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have h1 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlt
  have h2 : 0 < 2 ^ b := by positivity
  rw [pow_succ] at h1
  omega

set_option exponentiation.threshold 2048 in
/-- `2^L ≤ 2·3^k` and `k ≥ 30600` give `200 L ≤ 317 k`
(from `3^306 ≤ 2^485`, i.e. `log₂ 3 < 485/306`). -/
theorem two_hundred_mul_le {k L : ℕ} (hk : 30600 ≤ k) (hBig : 2 ^ L ≤ 2 * 3 ^ k) :
    200 * L ≤ 317 * k := by
  have h306 : (3 : ℕ) ^ 306 ≤ 2 ^ 485 := by norm_num
  have hChain : 2 ^ (306 * L) ≤ 2 ^ (306 + 485 * k) := by
    calc
      2 ^ (306 * L) = (2 ^ L) ^ 306 := by
        rw [← pow_mul, Nat.mul_comm 306 L]
      _ ≤ (2 * 3 ^ k) ^ 306 := Nat.pow_le_pow_left hBig 306
      _ = 2 ^ 306 * (3 ^ 306) ^ k := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k 306]
      _ ≤ 2 ^ 306 * (2 ^ 485) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h306 k)
      _ = 2 ^ (306 + 485 * k) := by
        rw [pow_add, pow_mul]
  have hLk := le_of_two_pow_le_two_pow hChain
  omega

/-- **Explicit bound to `LinFormHyp`.** -/
theorem linFormHyp_of_explicit {S : ℝ} {e c : ℕ} (hS : 0 ≤ S)
    (hBound : ∀ u₀ u₁ u₂ : ℤ, 2 ≤ linearFormHeight u₁ u₂ →
      1 ≤ 2 * S * (linearFormHeight u₁ u₂ : ℝ) ^ e * |linearForm u₀ u₁ u₂|)
    (hc : (2 * S + 1) * (317 : ℝ) ^ e ≤ (2 : ℝ) ^ c * 200 ^ e)
    (hc1 : 1 ≤ c) :
    Collatz.MussonGap.LinFormHyp (2 ^ 15) c e := by
  intro k L hk hL
  have hk' : 32768 ≤ k := le_trans (by norm_num) hk
  by_cases hBig : 2 * 3 ^ k ≤ 2 ^ L
  · have h1 : 2 ^ L ≤ 2 * (2 ^ L - 3 ^ k) := by omega
    have hc2 : 2 ≤ 2 ^ c := by
      calc
        (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc1
    have hke : 1 ≤ k ^ e := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ≤ 2 ^ c * k ^ e := by
      calc
        (2 : ℕ) = 2 * 1 := by norm_num
        _ ≤ 2 ^ c * k ^ e := Nat.mul_le_mul hc2 hke
    calc
      2 ^ L ≤ 2 * (2 ^ L - 3 ^ k) := h1
      _ ≤ 2 ^ c * k ^ e * (2 ^ L - 3 ^ k) := Nat.mul_le_mul_right _ h2
  · push Not at hBig
    -- `k ≤ L`
    have hkL : k ≤ L := by
      by_contra hlt
      push Not at hlt
      have h1 : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlt.le
      have h2 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
      omega
    have hRatio : 200 * L ≤ 317 * k := two_hundred_mul_le (by omega) hBig.le
    have hL2 : 2 ≤ L := by omega
    -- the real-analytic part
    set A : ℝ := (2 : ℝ) ^ L with hAdef
    set B : ℝ := (3 : ℝ) ^ k with hBdef
    have hBpos : 0 < B := by positivity
    have hAB : B < A := by
      have : ((3 ^ k : ℕ) : ℝ) < ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hL
      push_cast at this
      exact this
    have hlogA : Real.log A = L * Real.log 2 := Real.log_pow _ _
    have hlogB : Real.log B = k * Real.log 3 := Real.log_pow _ _
    have hlog : k * Real.log 3 < L * Real.log 2 := by
      rw [← hlogA, ← hlogB]
      exact Real.log_lt_log hBpos hAB
    set t : ℝ := L * Real.log 2 - k * Real.log 3 with htdef
    have htpos : 0 < t := by linarith
    have hexp : B * Real.exp t = A := by
      rw [htdef, Real.exp_sub, ← hlogA, ← hlogB, Real.exp_log hBpos,
        Real.exp_log (by linarith)]
      field_simp
    have h1t : B * (1 + t) ≤ A := by
      rw [← hexp]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t])
        hBpos.le
    -- the height of `(0, L, -k)` is `L`
    have hHeight : linearFormHeight (L : ℤ) (-(k : ℤ)) = L := by
      unfold linearFormHeight
      rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
      exact max_eq_left hkL
    have hForm : linearForm 0 (L : ℤ) (-(k : ℤ)) = t := by
      rw [htdef]
      unfold linearForm
      push_cast
      ring
    have hExplicit := hBound 0 (L : ℤ) (-(k : ℤ)) (by rw [hHeight]; exact hL2)
    rw [hHeight, hForm, abs_of_pos htpos] at hExplicit
    set C : ℝ := 2 * S * (L : ℝ) ^ e with hCdef
    have hC0 : 0 ≤ C := by positivity
    have hAmB : 0 ≤ A - B := by linarith
    have hBt : B * t ≤ A - B := by linarith
    have hBle : B ≤ C * (A - B) := by
      calc
        B = B * 1 := (mul_one _).symm
        _ ≤ B * (C * t) := mul_le_mul_of_nonneg_left hExplicit hBpos.le
        _ = C * (B * t) := by ring
        _ ≤ C * (A - B) := mul_le_mul_of_nonneg_left hBt hC0
    have hMain : A ≤ (C + 1) * (A - B) := by linarith
    have hLe1 : (1 : ℝ) ≤ (L : ℝ) ^ e :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))
    have hC1 : C + 1 ≤ (2 * S + 1) * (L : ℝ) ^ e := by
      rw [hCdef]
      linarith
    have step1 : A ≤ (2 * S + 1) * (L : ℝ) ^ e * (A - B) :=
      hMain.trans (mul_le_mul_of_nonneg_right hC1 hAmB)
    have hRatioR : (L : ℝ) * 200 ≤ 317 * (k : ℝ) := by
      have : ((200 * L : ℕ) : ℝ) ≤ ((317 * k : ℕ) : ℝ) := by
        exact_mod_cast hRatio
      push_cast at this
      linarith
    have hLe : (L : ℝ) ^ e * 200 ^ e ≤ 317 ^ e * (k : ℝ) ^ e := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hRatioR e
    have step2 :
        (2 * S + 1) * (L : ℝ) ^ e * 200 ^ e ≤ 2 ^ c * (k : ℝ) ^ e * 200 ^ e := by
      calc
        (2 * S + 1) * (L : ℝ) ^ e * 200 ^ e =
            (2 * S + 1) * ((L : ℝ) ^ e * 200 ^ e) := by ring
        _ ≤ (2 * S + 1) * (317 ^ e * (k : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left hLe (by positivity)
        _ = ((2 * S + 1) * 317 ^ e) * (k : ℝ) ^ e := by ring
        _ ≤ ((2 : ℝ) ^ c * 200 ^ e) * (k : ℝ) ^ e :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 2 ^ c * (k : ℝ) ^ e * 200 ^ e := by ring
    have step3 : (2 * S + 1) * (L : ℝ) ^ e ≤ 2 ^ c * (k : ℝ) ^ e :=
      le_of_mul_le_mul_right step2 (by positivity)
    have step4 : A ≤ 2 ^ c * (k : ℝ) ^ e * (A - B) :=
      step1.trans (mul_le_mul_of_nonneg_right step3 hAmB)
    have hCast :
        ((2 ^ L : ℕ) : ℝ) ≤ ((2 ^ c * k ^ e * (2 ^ L - 3 ^ k) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hL.le]
      push_cast
      rw [← hAdef, ← hBdef]
      exact step4
    exact_mod_cast hCast

end RhinExplicit
end Collatz
