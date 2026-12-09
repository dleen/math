import Collatz.ShortcutPairStopping

namespace Collatz.ShortcutPair.Binary

variable {S : Type*}

noncomputable section

/-- A deterministic-horizon tail is controlled by the discounted stopped cost. -/
theorem discountCost_ge_survival (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (n : ℕ) (s : S) :
    (1-β) * n * β^n * survival step stop n s ≤
      discountCost step stop β (fun _ => 1-β) n s := by
  have hd : 0 ≤ 1-β := sub_nonneg.mpr hβ1
  induction n generalizing s with
  | zero => simp [discountCost]
  | succ n ih =>
    by_cases hs : stop s
    · simp [discountCost, survival, hs]
    · have hm := avg_mono step ih s
      rw [avg_mul] at hm
      have hv0 : 0 ≤ avg step (survival step stop n) s :=
        avg_nonneg step (fun t => (survival_nonneg_le_one step stop n t).1) s
      have hv1 : avg step (survival step stop n) s ≤ 1 := by
        simpa using avg_mono step (fun t => (survival_nonneg_le_one step stop n t).2) s
      have hp0 : 0 ≤ β^(n+1) := pow_nonneg hβ0 _
      have hp1 : β^(n+1) ≤ 1 := pow_le_one₀ hβ0 hβ1
      have hprod : β^(n+1) * avg step (survival step stop n) s ≤ 1 :=
        (mul_le_mul_of_nonneg_left hv1 hp0).trans (by simpa using hp1)
      have hcost := mul_le_mul_of_nonneg_left hm hβ0
      have hsmall := mul_le_mul_of_nonneg_left hprod hd
      simp only [discountCost, survival, hs, ite_false, Nat.cast_add, Nat.cast_one]
      rw [pow_succ] at hsmall ⊢
      nlinarith

def tailDiscount (n : ℕ) : ℝ := 1 - 1 / (2*n)

theorem tailDiscount_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ tailDiscount n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold tailDiscount
  have h : 1 / (2*(n:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith

theorem tailDiscount_lt_one {n : ℕ} (hn : 0 < n) : tailDiscount n < 1 := by
  unfold tailDiscount
  have h : 0 < 1 / (2*(n:ℝ)) := by positivity
  linarith

theorem tailDiscount_pow_lower {n : ℕ} (hn : 0 < n) :
    (1/2 : ℝ) ≤ (tailDiscount n)^n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfrac : 1 / (2*(n:ℝ)) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb := one_add_mul_le_pow (a := -(1 / (2*(n:ℝ)))) (by linarith) n
  have heq : 1 + (n:ℝ) * -(1 / (2*(n:ℝ))) = (1/2 : ℝ) := by field_simp; ring
  rw [heq] at hb
  simpa only [tailDiscount, sub_eq_add_neg] using hb

theorem survival_le_four_discountCost (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] {n : ℕ} (hn : 0 < n) (s : S) :
    survival step stop n s ≤
      4 * discountCost step stop (tailDiscount n) (fun _ => 1-tailDiscount n) n s := by
  have h := discountCost_ge_survival step stop (tailDiscount_nonneg hn)
    (tailDiscount_lt_one hn).le n s
  have hp := tailDiscount_pow_lower hn
  have hv := (survival_nonneg_le_one step stop n s).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have heq : (1-tailDiscount n)*(n:ℝ) = (1/2 : ℝ) := by
    unfold tailDiscount
    field_simp
    ring
  rw [heq] at h
  nlinarith [mul_le_mul_of_nonneg_right hp hv]

end
end Collatz.ShortcutPair.Binary
