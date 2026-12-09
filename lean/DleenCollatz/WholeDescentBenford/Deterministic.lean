import DleenCollatz.WholeDescentBenford.CharacterBounds
import DleenCollatz.WholeDescentBenford.Diophantine
import DleenCollatz.WholeDescentBenford.Optimization

/-! # The finite matched-rotation discrepancy pipeline -/

namespace Collatz.WholeDescentBenford

set_option maxHeartbeats 1200000

open Finset
open scoped Classical

noncomputable def finiteIntervalError (x : ℕ → ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  |(∑ k ∈ range N, if a ≤ Int.fract (x k) ∧ Int.fract (x k) < b then (1 : ℝ) else 0) /
    N - (b - a)|

/-- The ET/Abel/small-divisor chain for any finite perturbed rotation. -/
theorem perturbed_discrepancy_cutoff (ω θ : ℝ) (ρ : ℕ → ℝ) (z : ℕ → ℤ)
    (x : ℕ → ℝ) (N H : ℕ) (hN : 0 < N) (hH : 0 < H) (V K : ℝ)
    (hV0 : 0 ≤ V) (_hK : 0 ≤ K)
    (hlift : ∀ k < N, x k = θ + (k : ℝ) * ω + z k + ρ k)
    (hV : ∑ k ∈ range (N - 1), |ρ (k + 1) - ρ k| ≤ V)
    (hd : ∀ h ∈ Icc 1 H, 0 < rotationDistance ω h)
    (hsmall : ∑ h ∈ Icc 1 H, 1 / rotationDistance ω h ≤ K)
    (a b : ℝ) (hab : UnitInterval a b) :
    finiteIntervalError x N a b ≤
      12 * (1 / ((H : ℝ) + 1) + (1 + 2 * Real.pi * V) * K / (2 * N)) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have het := weighted_erdos_turan (range N) (fun k => Int.fract (x k))
    (fun _ _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    N 1 hNr H hH a b hab
  simp only [card_range, div_self hNr.ne', sub_self, abs_zero, zero_add, one_mul] at het
  have hterm (h : ℕ) (hh : h ∈ Icc 1 H) :
      ‖(∑ k ∈ range N, character (h : ℤ) (x k)) / (N : ℂ)‖ / h ≤
        ((1 + 2 * Real.pi * V) / (2 * N)) * (1 / rotationDistance ω h) := by
    have hhr : (1 : ℝ) ≤ h := by exact_mod_cast (mem_Icc.mp hh).1
    have hhp : (0 : ℝ) < h := by linarith
    have hdp := hd h hh
    have hnum : 1 + 2 * Real.pi * h * V ≤ (h : ℝ) * (1 + 2 * Real.pi * V) := by nlinarith
    have hb := perturbed_rotation_sum_bound ω θ ρ z x N h V hdp hlift hV
    rw [norm_div, Complex.norm_natCast]
    calc
      _ ≤ (((h : ℝ) * (1 + 2 * Real.pi * V)) / (2 * rotationDistance ω h)) / N / h := by
        apply div_le_div_of_nonneg_right _ hhp.le
        apply div_le_div_of_nonneg_right _ hNr.le
        exact hb.trans (div_le_div_of_nonneg_right hnum (by positivity))
      _ = _ := by field_simp
  have hsum : (∑ h ∈ range H,
      ‖(∑ k ∈ range N, Complex.exp
        (2 * Real.pi * Complex.I * ((h + 1 : ℕ) : ℂ) * Int.fract (x k))) /
        ((N : ℝ) : ℂ)‖ / (h + 1)) ≤
      ((1 + 2 * Real.pi * V) / (2 * N)) * K := by
    have hbound : (∑ h ∈ Icc 1 H,
        ‖(∑ k ∈ range N, character (h : ℤ) (x k)) / (N : ℂ)‖ / h) ≤
        ((1 + 2 * Real.pi * V) / (2 * N)) * K := by
      calc
        _ ≤ ∑ h ∈ Icc 1 H, ((1 + 2 * Real.pi * V) / (2 * N)) * (1 / rotationDistance ω h) := sum_le_sum hterm
        _ = ((1 + 2 * Real.pi * V) / (2 * N)) * ∑ h ∈ Icc 1 H, 1 / rotationDistance ω h := (mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
    have hreindex : (∑ h ∈ Icc 1 H,
        ‖(∑ k ∈ range N, character (h : ℤ) (x k)) / (N : ℂ)‖ / h) =
        ∑ h ∈ range H, ‖(∑ k ∈ range N, character ((h + 1 : ℕ) : ℤ) (x k)) / (N : ℂ)‖ / (h + 1) := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
      simp [add_comm]
    rw [hreindex] at hbound
    have hc (h k : ℕ) : Complex.exp
        (2 * Real.pi * Complex.I * ((h + 1 : ℕ) : ℂ) * Int.fract (x k)) =
        character ((h + 1 : ℕ) : ℤ) (x k) := by
      calc
        _ = character ((h + 1 : ℕ) : ℤ) (Int.fract (x k)) := by
          simp only [character, Int.cast_natCast]
        _ = _ := character_fract _ _
    calc
      _ = ∑ h ∈ range H,
          ‖(∑ k ∈ range N, character ((h + 1 : ℕ) : ℤ) (x k)) / (N : ℂ)‖ / (h + 1) := by
        apply sum_congr rfl
        intro h hh
        rw [Complex.ofReal_natCast]
        exact congrArg (fun c : ℂ => ‖c / (N : ℂ)‖ / ((h : ℝ) + 1))
          (sum_congr rfl (fun k _ => hc h k))
      _ ≤ _ := hbound
  apply het.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 12)
  convert add_le_add_left hsum (1 / ((H : ℝ) + 1)) using 1 <;> ring

/-- The cumulative shortcut correction appearing in its exact rotation lift. -/
noncomputable def shortcutCorrection (B : ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ range k, if Odd (orbit n i) then logCorrection B (orbit n i) else 0

/-- Distinct-state packing supplies the actual variation bound for shortcut segments. -/
theorem shortcut_correction_variation {n : ℕ} (hn : 0 < n) (N : ℕ)
    (hinj : Set.InjOn (orbit n) (range N)) {B : ℝ} (hB : 1 < B) :
    ∑ k ∈ range (N - 1), |shortcutCorrection B n (k + 1) - shortcutCorrection B n k| ≤
      (1 + Real.log N) / (3 * Real.log B) := by
  have hincr (k : ℕ) : |shortcutCorrection B n (k + 1) - shortcutCorrection B n k| ≤
      logCorrection B (orbit n k) := by
    simp only [shortcutCorrection, sum_range_succ, add_sub_cancel_left]
    split_ifs
    · exact le_of_eq (abs_of_nonneg (logCorrection_bounds hB (orbit_pos hn k)).1)
    · simpa using (logCorrection_bounds hB (orbit_pos hn k)).1
  calc
    _ ≤ ∑ k ∈ range (N - 1), logCorrection B (orbit n k) := sum_le_sum (fun k _ => hincr k)
    _ ≤ ∑ k ∈ range N, logCorrection B (orbit n k) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun k _ _ => (logCorrection_bounds hB (orbit_pos hn k)).1)
    _ ≤ _ := by
      simpa only [card_range] using distinct_logCorrection_sum (range N) (orbit n) hB
        (fun k _ => orbit_pos hn k) hinj

/-- Negating a rotation leaves all small divisors unchanged. -/
theorem rotationDistance_neg (ω : ℝ) (h : ℕ) : rotationDistance (-ω) h = rotationDistance ω h := by
  simp only [rotationDistance, ← UnitAddCircle.norm_eq, mul_neg, AddCircle.coe_neg, norm_neg]

/-- Unconditional finite-cutoff discrepancy on every positive distinct shortcut
segment, using the in-tree exponent ten rather than the sharp external 7.616. -/
theorem shortcut_discrepancy_cutoff {n : ℕ} (hn : 0 < n) (N H : ℕ)
    (hN : 0 < N) (hH : 0 < H) (hinj : Set.InjOn (orbit n) (range N))
    (a b : ℝ) (hab : UnitInterval a b) :
    finiteIntervalError (fun k => Real.logb 3 (orbit n k)) N a b ≤
      12 * (1 / ((H : ℝ) + 1) +
        (1 + 2 * Real.pi * ((1 + Real.log N) / (3 * Real.log 3))) *
        (rotationTenConstant * (3 * (H : ℝ)) ^ 10 * (1 + Real.log H)) / (2 * N)) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNr
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hHr
  apply perturbed_discrepancy_cutoff (-Real.logb 3 2) (Real.logb 3 n)
    (shortcutCorrection 3 n) (fun k => (oddCount n k : ℤ))
    (fun k => Real.logb 3 (orbit n k)) N H hN hH _ _ (by positivity)
    (mul_nonneg (mul_nonneg rotationTenConstant_pos.le (by positivity)) (by linarith))
  · intro k hk
    have h := shortcut_matched_rotation hn k
    convert h using 1
    simp only [Int.cast_natCast, shortcutCorrection]
    ring
  · exact shortcut_correction_variation hn N hinj (by norm_num)
  · intro h hh
    rw [rotationDistance_neg]
    have hp : 0 < 1 / (rotationTenConstant * (3 * (H : ℝ)) ^ 10) :=
      one_div_pos.mpr (mul_pos rotationTenConstant_pos (pow_pos (by linarith) _))
    apply hp.trans_le
    exact rotation_ten_lower H hH h
      (by have := (mem_Icc.mp hh).1; omega)
      (by have := (mem_Icc.mp hh).2; simpa using (show h ≤ 2 * H by omega)) _
  · simpa only [rotationDistance_neg] using rotation_ten_small_divisors H hH
  · exact hab

theorem finiteIntervalError_le_one (x : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    (a b : ℝ) (hab : UnitInterval a b) : finiteIntervalError x N a b ≤ 1 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let S : ℝ := ∑ k ∈ range N,
    if a ≤ Int.fract (x k) ∧ Int.fract (x k) < b then (1 : ℝ) else 0
  have hS0 : 0 ≤ S := sum_nonneg (by intros; positivity)
  have hSN : S ≤ N := by
    calc
      _ ≤ ∑ _k ∈ range N, (1 : ℝ) := by
        apply sum_le_sum
        intro k hk
        split_ifs <;> norm_num
      _ = _ := by simp
  have hm0 : 0 ≤ S / N := div_nonneg hS0 hNr.le
  have hm1 : S / N ≤ 1 := (div_le_one hNr).mpr hSN
  change |S / N - (b - a)| ≤ 1
  apply abs_le.mpr
  constructor <;> linarith [hab.1, hab.2.1, hab.2.2]

/-- A uniform unconditional discrepancy rate on all distinct shortcut segments.
The exponent is `1/11`, obtained from the checked exponent-ten certificate.
All half-open intervals are controlled simultaneously. -/
theorem shortcut_discrepancy_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ N : ℕ, 2 ≤ N →
      Set.InjOn (orbit n) (range N) → ∀ a b : ℝ, UnitInterval a b →
      finiteIntervalError (fun k => Real.logb 3 (orbit n k)) N a b ≤
        C * (N : ℝ) ^ (-(1 / 11 : ℝ)) * (Real.log N) ^ 2 := by
  let A : ℝ := 1 + 2 * Real.pi / (3 * Real.log 3)
  let K : ℝ := rotationTenConstant * 3 ^ 10
  let C₀ : ℝ := 12 * (1 + A * K)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ K := mul_nonneg rotationTenConstant_pos.le (by positivity)
  have hC : 12 ≤ C₀ := by dsimp [C₀]; nlinarith [mul_nonneg hA hK]
  refine ⟨2 * C₀ * (1 + 1 / Real.log 2) ^ 2, by positivity, ?_⟩
  intro n hn N hN hinj a b hab
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let L : ℝ := 1 + Real.log N
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN1]
  have hcut : ∀ H : ℕ, 0 < H →
      finiteIntervalError (fun k => Real.logb 3 (orbit n k)) N a b ≤
        C₀ * (1 / ((H : ℝ) + 1) + (H : ℝ) ^ (10 : ℝ) * L ^ 2 / N) := by
    intro H hH
    norm_num only [Real.rpow_ofNat]
    have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hQ : 0 ≤ (H : ℝ) ^ 10 * L ^ 2 / N := by positivity
    have hI : 0 ≤ 1 / ((H : ℝ) + 1) := by positivity
    by_cases hHN : H ≤ N
    · have hlogH : 1 + Real.log H ≤ L := by
        dsimp [L]
        have hlog : Real.log (H : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by linarith : (0 : ℝ) < H) (Nat.cast_le.mpr hHN)
        exact add_le_add le_rfl hlog
      have hcoeff : 1 + 2 * Real.pi * ((1 + Real.log N) / (3 * Real.log 3)) ≤ A * L := by
        calc
          _ = 1 + (2 * Real.pi / (3 * Real.log 3)) * L := by dsimp [L]; ring
          _ ≤ L + (2 * Real.pi / (3 * Real.log 3)) * L := add_le_add hL le_rfl
          _ = A * L := by dsimp [A]; ring
      have hsmall : rotationTenConstant * (3 * (H : ℝ)) ^ 10 * (1 + Real.log H) ≤ K * (H : ℝ) ^ 10 * L := by
        have h := mul_le_mul_of_nonneg_left hlogH
          (mul_nonneg rotationTenConstant_pos.le (pow_nonneg (by positivity : (0 : ℝ) ≤ 3 * H) 10))
        dsimp [K]
        convert h using 1; ring
      have hprod := mul_le_mul hcoeff hsmall
        (mul_nonneg (mul_nonneg rotationTenConstant_pos.le (by positivity))
          (by linarith [Real.log_nonneg hHr])) (mul_nonneg hA (by linarith : 0 ≤ L))
      have hspec : (1 + 2 * Real.pi * ((1 + Real.log N) / (3 * Real.log 3))) *
          (rotationTenConstant * (3 * (H : ℝ)) ^ 10 * (1 + Real.log H)) / (2 * N) ≤
          A * K * ((H : ℝ) ^ 10 * L ^ 2 / N) := by
        calc
          _ ≤ (A * L * (K * (H : ℝ) ^ 10 * L)) / (2 * N) :=
            div_le_div_of_nonneg_right hprod (by positivity)
          _ ≤ (A * L * (K * (H : ℝ) ^ 10 * L)) / N :=
            div_le_div_of_nonneg_left (by positivity) hNr (by linarith)
          _ = _ := by ring
      apply (shortcut_discrepancy_cutoff hn N H (by omega) hH hinj a b hab).trans
      have hs := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 / ((H : ℝ) + 1))) hspec)
        (by norm_num : (0 : ℝ) ≤ 12)
      apply hs.trans
      dsimp only [C₀]
      nlinarith [mul_nonneg (mul_nonneg hA hK) hI]
    · have hHN' : (N : ℝ) ≤ H := by exact_mod_cast (show N ≤ H by omega)
      have hpowH : (N : ℝ) ≤ (H : ℝ) ^ 10 := by
        apply hHN'.trans
        have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hHr : (1 : ℝ) ≤ (H : ℝ) ^ 9) (by linarith : (0 : ℝ) ≤ H)
        simpa only [mul_one, ← pow_succ'] using h
      have hQ1 : 1 ≤ (H : ℝ) ^ 10 * L ^ 2 / N := by
        apply (one_le_div hNr).mpr
        exact hpowH.trans (le_mul_of_one_le_right (by positivity) (by nlinarith : (1 : ℝ) ≤ L ^ 2))
      apply (finiteIntervalError_le_one _ (by omega) a b hab).trans
      have hsum : 1 ≤ 1 / ((H : ℝ) + 1) + (H : ℝ) ^ 10 * L ^ 2 / N := by linarith
      have h := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ C₀)
      linarith
  have hreal := real_cutoff_of_integer
    (finiteIntervalError (fun k => Real.logb 3 (orbit n k)) N a b)
    C₀ N (L ^ 2) 10 (by linarith) hNr (sq_nonneg L) (by norm_num) hcut
  have h := discrepancy_rate_of_exponent 10
    (finiteIntervalError (fun k => Real.logb 3 (orbit n k)) N a b)
    C₀ N (by norm_num) (by linarith) (by exact_mod_cast hN) hreal
  norm_num only [show (1 : ℝ) / (10 + 1) = 1 / 11 by norm_num] at h
  exact h

/-- Extreme interval discrepancy, with the paper's zero convention on empty samples. -/
noncomputable def finiteDiscrepancy (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0 else sSup {d | ∃ a b : ℝ, UnitInterval a b ∧ d = finiteIntervalError x N a b}

/-- A uniform interval bound controls the literal supremum. -/
theorem finiteDiscrepancy_le (x : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (R : ℝ)
    (hR : ∀ a b, UnitInterval a b → finiteIntervalError x N a b ≤ R) :
    finiteDiscrepancy x N ≤ R := by
  rw [finiteDiscrepancy, ite_eq_right (by omega : N ≠ 0)]
  apply csSup_le
  · exact ⟨finiteIntervalError x N 0 0, 0, 0, by norm_num [UnitInterval], rfl⟩
  · rintro d ⟨a, b, hab, rfl⟩
    exact hR a b hab

/-- The unconditional exponent-ten rate for the literal extreme discrepancy. -/
theorem shortcut_discrepancy_sup_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ N : ℕ, 2 ≤ N →
      Set.InjOn (orbit n) (range N) →
      finiteDiscrepancy (fun k => Real.logb 3 (orbit n k)) N ≤
        C * (N : ℝ) ^ (-(1 / 11 : ℝ)) * (Real.log N) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := shortcut_discrepancy_rate
  refine ⟨C, hC, ?_⟩
  intro n hn N hN hinj
  exact finiteDiscrepancy_le _ (by omega) _ (hbound n hn N hN hinj)

/-- The first-minimum convention automatically supplies the distinctness needed
for the unconditional base-three whole-descent discrepancy rate. -/
theorem shortcut_descent_discrepancy_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → 2 ≤ stop n →
      finiteDiscrepancy (fun k => Real.logb 3 (orbit n k)) (stop n) ≤
        C * (stop n : ℝ) ^ (-(1 / 11 : ℝ)) * (Real.log (stop n)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := shortcut_discrepancy_sup_rate
  refine ⟨C, hC, ?_⟩
  intro n hn hstop
  apply hbound n hn (stop n) hstop
  intro i hi j hj heq
  exact orbit_injOn_before_minimum n (by have := mem_range.mp hi; simp only [Set.mem_Iic]; omega)
    (by have := mem_range.mp hj; simp only [Set.mem_Iic]; omega) heq

end Collatz.WholeDescentBenford
