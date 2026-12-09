import DleenCollatz.FlatCycles.ContinuedFractionData
import DleenCollatz.FlatCycles.UnimodularGap

/-! # Soundness of the 1386-term unimodular continued-fraction cover -/

namespace Collatz.FlatCycles.ContinuedFractionCover
open ContinuedFractionData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer determinant, opposite sides, strict lower error, and bounded denominator growth.
Both orientations are checked, so no parity convention for convergents is implicit. -/
def ValidLink (lo hi : ℚ) (p q p' q' : ℕ) : Prop :=
  0 < q ∧ q < q' ∧ q+q' ≤ 3310*q ∧
    ((p*q' = p'*q+1 ∧ (q : ℚ)*hi < p ∧ (p' : ℚ) < q'*lo ∧
        1 < (q+q' : ℚ)*(p-q*hi)) ∨
     (p'*q = p*q'+1 ∧ (p : ℚ) < q*lo ∧ (q' : ℚ)*hi < p' ∧
        1 < (q+q' : ℚ)*(q*lo-p)))

instance (lo hi : ℚ) (p q p' q' : ℕ) : Decidable (ValidLink lo hi p q p' q') := by
  unfold ValidLink
  infer_instance

/-- Every accepted link proves the lower-gap inequality on its entire denominator interval. -/
theorem link_gap_exact {lo hi : ℚ} {p q p' q' R : ℕ} {β : ℝ}
    (hβ : (lo : ℝ) ≤ β ∧ β ≤ (hi : ℝ)) (hv : ValidLink lo hi p q p' q')
    (hR : q ≤ R) (hR' : R < q') (K : ℤ) :
    1/((q : ℝ)+q') < |(K : ℝ)-R*β| := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hv.1
  have hRN : 0 < R := lt_of_lt_of_le hv.1 hR
  have hRR : (0 : ℝ) < R := by exact_mod_cast hRN
  have hsum : (0 : ℝ) < (q : ℝ)+q' := by positivity
  rcases hv.2.2.2 with h | h
  · have hdet : (p : ℤ)*q'-(p' : ℤ)*q = 1 := by
      have hh : (p : ℤ)*q' = (p' : ℤ)*q+1 := by exact_mod_cast h.1
      omega
    have hu : (q : ℝ)*(hi : ℝ) < p := by exact_mod_cast h.2.1
    have hl : (p' : ℝ) < (q' : ℝ)*(lo : ℝ) := by exact_mod_cast h.2.2.1
    have he : 0 < (p : ℝ)-(q : ℝ)*β := by nlinarith [hβ.2]
    have he' : 0 < (q' : ℝ)*β-p' := by nlinarith [hβ.1]
    have herr : 1 < ((q : ℝ)+q')*((p : ℝ)-(q : ℝ)*(hi : ℝ)) := by exact_mod_cast h.2.2.2
    have hmin : 1/((q : ℝ)+q') < (p : ℝ)-(q : ℝ)*β := by
      apply (div_lt_iff₀ hsum).mpr
      nlinarith [mul_nonneg hsum.le (mul_nonneg hq.le (sub_nonneg.mpr hβ.2))]
    exact hmin.trans_le
      (UnimodularGap.lower_gap hdet (by exact_mod_cast hv.1) (by exact_mod_cast hRN)
        (by exact_mod_cast hR') he he')
  · have hdet : (p' : ℤ)*q-(p : ℤ)*q' = 1 := by
      have hh : (p' : ℤ)*q = (p : ℤ)*q'+1 := by exact_mod_cast h.1
      omega
    have hl : (p : ℝ) < (q : ℝ)*(lo : ℝ) := by exact_mod_cast h.2.1
    have hu : (q' : ℝ)*(hi : ℝ) < p' := by exact_mod_cast h.2.2.1
    have he : 0 < (q : ℝ)*β-p := by nlinarith [hβ.1]
    have he' : 0 < (p' : ℝ)-(q' : ℝ)*β := by nlinarith [hβ.2]
    have herr : 1 < ((q : ℝ)+q')*((q : ℝ)*(lo : ℝ)-p) := by exact_mod_cast h.2.2.2
    have hmin : 1/((q : ℝ)+q') < (q : ℝ)*β-p := by
      apply (div_lt_iff₀ hsum).mpr
      nlinarith [mul_nonneg hsum.le (mul_nonneg hq.le (sub_nonneg.mpr hβ.1))]
    exact hmin.trans_le
      (UnimodularGap.lower_gap_other hdet (by exact_mod_cast hv.1) (by exact_mod_cast hRN)
        (by exact_mod_cast hR') he he')

/-- The coarser bound used uniformly across all octaves. -/
theorem link_gap {lo hi : ℚ} {p q p' q' R : ℕ} {β : ℝ}
    (hβ : (lo : ℝ) ≤ β ∧ β ≤ (hi : ℝ)) (hv : ValidLink lo hi p q p' q')
    (hR : q ≤ R) (hR' : R < q') (K : ℤ) :
    1/(3310*(R : ℝ)) < |(K : ℝ)-R*β| := by
  have hsum : (0 : ℝ) < (q : ℝ)+q' := by
    have hq : (0 : ℝ) < q := by exact_mod_cast hv.1
    positivity
  have hden : (q : ℝ)+q' ≤ 3310*(R : ℝ) := by
    have hh : q+q' ≤ 3310*R := hv.2.2.1.trans (Nat.mul_le_mul_left 3310 hR)
    exact_mod_cast hh
  exact (one_div_le_one_div_of_le hsum hden).trans_lt (link_gap_exact hβ hv hR hR' K)

/-- The usual numerator/denominator recurrence; the base case checks the final link too. -/
def scan (lo hi : ℚ) (p q p' q' : ℕ) : List ℕ → Bool
  | [] => decide (ValidLink lo hi p q p' q' ∧ 2^2380 < q')
  | a :: rest => decide (ValidLink lo hi p q p' q') &&
      scan lo hi p' q' (a*p'+p) (a*q'+q) rest

theorem scan_sound {lo hi : ℚ} {β : ℝ} (hβ : (lo : ℝ) ≤ β ∧ β ≤ (hi : ℝ))
    (coefficients : List ℕ) : ∀ p q p' q', scan lo hi p q p' q' coefficients = true →
      ∀ R : ℕ, q ≤ R → R < 2^2380 → ∀ K : ℤ,
        1/(3310*(R : ℝ)) < |(K : ℝ)-R*β| := by
  induction coefficients with
  | nil =>
    intro p q p' q' hs R hR htop K
    have hh : ValidLink lo hi p q p' q' ∧ 2^2380 < q' := of_decide_eq_true hs
    exact link_gap hβ hh.1 hR (by omega) K
  | cons a rest ih =>
    intro p q p' q' hs R hR htop K
    have hh : decide (ValidLink lo hi p q p' q') = true ∧
        scan lo hi p' q' (a*p'+p) (a*q'+q) rest = true := by
      simpa only [scan, Bool.and_eq_true] using hs
    have hv : ValidLink lo hi p q p' q' := of_decide_eq_true hh.1
    by_cases hr : R < q'
    · exact link_gap hβ hv hR hr K
    · exact ih _ _ _ _ hh.2 R (by omega) htop K

end Collatz.FlatCycles.ContinuedFractionCover
