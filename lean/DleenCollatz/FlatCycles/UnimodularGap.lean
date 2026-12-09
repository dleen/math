import Mathlib

/-! # Paper 20: the finite continued-fraction lower-gap reduction -/

namespace Collatz.FlatCycles.UnimodularGap

/-- Best approximation of the second kind, expressed using only a unimodular
opposite-side bracket. This is the reduction needed by each finite CF piece. -/
theorem lower_gap {p q p' q' K R : ℤ} {β : ℝ}
    (hdet : p*q'-p'*q = 1) (hq : 0 < q) (hR : 0 < R) (hRq : R < q')
    (he : 0 < (p : ℝ)-(q : ℝ)*β) (he' : 0 < (q' : ℝ)*β-p') :
    (p : ℝ)-(q : ℝ)*β ≤ |(K : ℝ)-(R : ℝ)*β| := by
  let a : ℤ := K*q'-p'*R
  let b : ℤ := p*R-K*q
  have hRD : R = a*q+b*q' := by
    calc
      _ = (p*q'-p'*q)*R := by rw [hdet]; ring
      _ = _ := by dsimp [a, b]; ring
  have hKD : K = a*p+b*p' := by
    calc
      _ = (p*q'-p'*q)*K := by rw [hdet]; ring
      _ = _ := by dsimp [a, b]; ring
  have hq' : 0 < q' := lt_trans hR hRq
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, zero_mul, zero_add] at hRD
    by_cases hb : b ≤ 0
    · have hh := mul_nonpos_of_nonpos_of_nonneg hb hq'.le
      omega
    · have hb1 : 1 ≤ b := by omega
      have hh := mul_le_mul_of_nonneg_right hb1 hq'.le
      nlinarith only [hh, hRD, hRq]
  have ha_sign : (0 < a ∧ b ≤ 0) ∨ (a < 0 ∧ 0 ≤ b) := by
    by_cases ha : 0 < a
    · left
      refine ⟨ha, ?_⟩
      by_contra hb
      have hbp : 1 ≤ b := by omega
      have h1 := mul_nonneg ha.le hq.le
      have h2 := mul_le_mul_of_nonneg_right hbp hq'.le
      nlinarith only [h1, h2, hRD, hRq]
    · right
      have han : a < 0 := by omega
      refine ⟨han, ?_⟩
      by_contra hb
      have h1 := mul_nonpos_of_nonpos_of_nonneg han.le hq.le
      have h2 := mul_nonpos_of_nonpos_of_nonneg (show b ≤ 0 by omega) hq'.le
      nlinarith only [h1, h2, hRD, hR]
  have hRD' : (R : ℝ) = (a : ℝ)*q+(b : ℝ)*q' := by exact_mod_cast hRD
  have hKD' : (K : ℝ) = (a : ℝ)*p+(b : ℝ)*p' := by exact_mod_cast hKD
  have herr : (K : ℝ)-(R : ℝ)*β =
      (a : ℝ)*((p : ℝ)-(q : ℝ)*β)-(b : ℝ)*((q' : ℝ)*β-p') := by
    rw [hRD', hKD']
    ring
  rcases ha_sign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    have h1 := mul_le_mul_of_nonneg_right haR he.le
    have h2 := mul_nonpos_of_nonpos_of_nonneg hbR he'.le
    have hh := le_abs_self ((K : ℝ)-(R : ℝ)*β)
    nlinarith only [h1, h2, herr, hh]
  · have haR : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have h1 := mul_le_mul_of_nonneg_right haR he.le
    have h2 := mul_nonneg hbR he'.le
    have hh := neg_le_abs ((K : ℝ)-(R : ℝ)*β)
    nlinarith only [h1, h2, herr, hh]

/-- The corresponding lower-endpoint orientation, obtained without a second CF proof. -/
theorem lower_gap_other {p q p' q' K R : ℤ} {β : ℝ}
    (hdet : p'*q-p*q' = 1) (hq : 0 < q) (hR : 0 < R) (hRq : R < q')
    (he : 0 < (q : ℝ)*β-p) (he' : 0 < (p' : ℝ)-(q' : ℝ)*β) :
    (q : ℝ)*β-p ≤ |(K : ℝ)-(R : ℝ)*β| := by
  have hh := lower_gap (p := -p) (p' := -p') (K := -K) (β := -β)
    (show (-p)*q'-(-p')*q = 1 by nlinarith only [hdet]) hq hR hRq
    (by push_cast; nlinarith only [he]) (by push_cast; nlinarith only [he'])
  have hl : (((-p : ℤ) : ℝ)-(q : ℝ)*(-β)) = (q : ℝ)*β-p := by push_cast; ring
  have hr : (((-K : ℤ) : ℝ)-(R : ℝ)*(-β)) = -((K : ℝ)-(R : ℝ)*β) := by push_cast; ring
  rw [hl, hr, abs_neg] at hh
  exact hh

end Collatz.FlatCycles.UnimodularGap
