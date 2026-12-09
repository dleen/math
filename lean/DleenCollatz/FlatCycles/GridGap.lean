import DleenCollatz.FlatCycles.RationalGrid
import DleenCollatz.FlatCycles.PeriodThresholds

/-! # Uniform small-ceiling-gap counts in arbitrary translated denominator blocks -/
namespace Collatz.FlatCycles.PeriodPacking
open RotationArc RotationCount
noncomputable section

theorem ceilingGap_eq_fract_neg (r : ℕ) :
    ceilingGap r = Int.fract (-(r : ℝ)*(Real.log 3/Real.log 2)) := by
  rw [neg_mul, Int.fract, Int.floor_neg]
  simp only [Int.cast_neg]
  unfold ceilingGap
  ring

/-- The grid estimate used in Proposition 6.1, including its closed small-gap endpoint.
It is uniform in the block origin, and holds for every subset of that block. -/
theorem small_gap_count (p : ℤ) {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime (q : ℤ) p)
    (herr : |Real.log 3/Real.log 2-(p : ℝ)/q| < 1/(q : ℝ)^2)
    {a : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Ico a (a+q)) {t : ℝ} (ht : 0 < t) :
    (((A.filter fun r => ceilingGap r ≤ t).card : ℕ) : ℝ) ≤ (q : ℝ)*t+4 := by
  have hqR : (0 : ℝ) < q := by positivity
  have hnegative : |-(Real.log 3/Real.log 2)-((-p : ℤ) : ℝ)/q| < 1/(q : ℝ)^2 := by
    have he : -(Real.log 3/Real.log 2)-((-p : ℤ) : ℝ)/q =
        -(Real.log 3/Real.log 2-(p : ℝ)/q) := by push_cast; ring
    rw [he, abs_neg]
    exact herr
  have hbound := near_rational_block (-p) hq hcop.neg_right
    (show 0 < t+1/(q : ℝ) by positivity) hnegative (-(a : ℝ)*(Real.log 3/Real.log 2))
  have hcount : (A.filter fun r => ceilingGap r ≤ t).card ≤
      leftArcVisitCount (-(Real.log 3/Real.log 2)) (t+1/(q : ℝ))
        (-(a : ℝ)*(Real.log 3/Real.log 2)) q := by
    apply Finset.card_le_card_of_injOn (fun r => r-a)
    · intro r hr
      obtain ⟨hrA, hrt⟩ := Finset.mem_filter.mp hr
      obtain ⟨har, hrq⟩ := Finset.mem_Ico.mp (hA hrA)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by change r-a < q; omega), ?_⟩
      rw [Nat.cast_sub har]
      have he : -(a : ℝ)*(Real.log 3/Real.log 2)+((r : ℝ)-a)*(-(Real.log 3/Real.log 2)) =
          -(r : ℝ)*(Real.log 3/Real.log 2) := by ring
      rw [he, ← ceilingGap_eq_fract_neg]
      linarith [one_div_pos.mpr hqR]
    · intro r hr s hs he
      have hr' := (Finset.mem_Ico.mp (hA (Finset.mem_filter.mp hr).1)).1
      have hs' := (Finset.mem_Ico.mp (hA (Finset.mem_filter.mp hs).1)).1
      change r-a = s-a at he
      omega
  have hh : ((A.filter fun r => ceilingGap r ≤ t).card : ℝ) ≤
      (⌈(t+1/(q : ℝ))*q⌉₊ : ℝ)+1 := by exact_mod_cast hcount.trans hbound
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (t+1/(q : ℝ))*q by positivity)
  have he : (t+1/(q : ℝ))*q = t*q+1 := by field_simp
  rw [he] at hh hc
  nlinarith only [hh, hc]

end
end Collatz.FlatCycles.PeriodPacking
