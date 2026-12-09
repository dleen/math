import DleenCollatz.FlatCycles.PeriodPacking
import DleenCollatz.FlatCycles.LogSlope

/-! # Paper 20: the critical exponent, distinct periods, and threshold optimization -/

namespace Collatz.FlatCycles.PeriodPacking

open scoped BigOperators

noncomputable section

/-- The precise entropy exponent `H₂(1/β)` in Proposition 6.1. -/
def criticalExponent : ℝ := Real.binEntropy (Real.log 2/Real.log 3)/Real.log 2

theorem criticalExponent_bounds : 0 < criticalExponent ∧ criticalExponent < 1 := by
  have hL2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hL3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have h23 := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  have h32 := (div_lt_iff₀ hL2).mp log_two_three_bounds.2
  have hp0 : 0 < Real.log (2 : ℝ)/Real.log 3 := div_pos hL2 hL3
  have hp1 : Real.log (2 : ℝ)/Real.log 3 < 1 := (div_lt_one hL3).mpr h23
  have hphalf : (1/2 : ℝ) < Real.log 2/Real.log 3 := (lt_div_iff₀ hL3).mpr (by linarith)
  unfold criticalExponent
  exact ⟨div_pos (Real.binEntropy_pos hp0 hp1) hL2,
    (div_lt_one hL2).mpr (Real.binEntropy_lt_log_two.mpr (by norm_num at hphalf ⊢; linarith))⟩

/-- Ceiling gap attached to a primitive odd period, counting that period only once. -/
def ceilingGap (r : ℕ) : ℝ := (⌈(r : ℝ)*(Real.log 3/Real.log 2)⌉ : ℝ)-(r : ℝ)*(Real.log 3/Real.log 2)

theorem ceilingGap_nonneg (r : ℕ) : 0 ≤ ceilingGap r := sub_nonneg.mpr (Int.le_ceil _)

/-- Every positive odd period has a strictly positive ceiling gap below one. -/
theorem ceilingGap_bounds {r : ℕ} (hr : 0 < r) : 0 < ceilingGap r ∧ ceilingGap r < 1 := by
  have hirr := irrational_log_two_three.natCast_mul hr.ne'
  have hne := hirr.ne_int ⌈(r : ℝ)*(Real.log 3/Real.log 2)⌉
  have hlo := Int.le_ceil ((r : ℝ)*(Real.log 3/Real.log 2))
  have hhi := Int.ceil_lt_add_one ((r : ℝ)*(Real.log 3/Real.log 2))
  have hs : (r : ℝ)*(Real.log 3/Real.log 2) <
      (⌈(r : ℝ)*(Real.log 3/Real.log 2)⌉ : ℝ) := lt_of_le_of_ne hlo hne
  unfold ceilingGap
  constructor <;> linarith

/-- The coefficient used here is exactly the constant printed in the proposition. -/
theorem coefficient_rpow (ρ : ℝ) : coefficient^ρ = (3*Real.log 2)^(-ρ) := by
  unfold coefficient
  rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

namespace CycleFamily

variable {ι : Type*} (F : CycleFamily ι)

local instance family_nonzero (i : ι) : NeZero (F.oddCount i) := F.nonzero i

/-- The ceiling-gap series over cycle labels converges under pooled summability. -/
theorem ceiling_gap_summable {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (H : PooledSummability ρ) :
    Summable (fun i => ceilingGap (F.oddCount i)^ρ) := by
  have hs := F.defect_summable hρ hρ1 H
  apply Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (ceilingGap_nonneg _) ρ) ?_ hs
  intro i
  exact Real.rpow_le_rpow (ceilingGap_nonneg _) (F.cycle i).ceiling_gap_le.2 hρ.le

/-- Proposition 6.1 (1), with repeated odd periods removed, regardless of cycle multiplicity. -/
theorem distinct_periods_summable {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (H : PooledSummability ρ) :
    Summable (fun r : Set.range F.oddCount => ceilingGap r.val^ρ) := by
  classical
  let pick : Set.range F.oddCount → ι := fun r => Classical.choose r.property
  have hpick (r : Set.range F.oddCount) : F.oddCount (pick r) = r.val := Classical.choose_spec r.property
  have hinj : Function.Injective pick := by
    intro r s hrs
    apply Subtype.ext
    exact (hpick r).symm.trans ((congrArg F.oddCount hrs).trans (hpick s))
  have hs := (F.ceiling_gap_summable hρ hρ1 H).comp_injective (i := pick) hinj
  simpa only [Function.comp_def, hpick] using hs

/-- The manuscript's exact critical exponent in the pooled cycle bill. -/
theorem critical_period_sum (H : PooledSummability criticalExponent) :
    Summable (fun i => F.defect i^criticalExponent) ∧
    Summable (fun r : Set.range F.oddCount => ceilingGap r.val^criticalExponent) ∧
    (∑' i, F.defect i^criticalExponent) ≤
      (3*Real.log 2)^(-criticalExponent)*∑' x : PeriodicOdd, (x.val : ℝ)^(-criticalExponent) := by
  refine ⟨F.defect_summable criticalExponent_bounds.1 criticalExponent_bounds.2.le H,
    F.distinct_periods_summable criticalExponent_bounds.1 criticalExponent_bounds.2.le H, ?_⟩
  simpa only [coefficient_rpow] using F.sum_defect_le criticalExponent_bounds.1 criticalExponent_bounds.2.le H

end CycleFamily

/-- The small-gap/large-gap threshold estimate used in the uniform block optimization.
The finite set may already have had a summable-series head deleted. -/
theorem threshold_count {A : Finset ℕ} {b : ℕ → ℝ} {ρ t Q ε : ℝ}
    (hρ : 0 ≤ ρ) (ht : 0 < t) (hb : ∀ n ∈ A, 0 ≤ b n)
    (hsmall : (((A.filter fun n => b n ≤ t).card : ℕ) : ℝ) ≤ Q*t+4)
    (hmass : (∑ n ∈ A, (b n)^ρ) ≤ ε) :
    (A.card : ℝ) ≤ Q*t+4+ε/t^ρ := by
  let L := A.filter fun n => b n ≤ t
  let U := A.filter fun n => t < b n
  have hcover : A = L ∪ U := by
    ext n
    simp only [L, U, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn
      by_cases hh : b n ≤ t
      · exact Or.inl ⟨hn, hh⟩
      · exact Or.inr ⟨hn, lt_of_not_ge hh⟩
    · rintro (h | h) <;> exact h.1
  have hcards : (A.card : ℝ) ≤ (L.card : ℝ)+U.card := by
    have hh := Finset.card_union_le L U
    rw [← hcover] at hh
    exact_mod_cast hh
  have hpow : 0 < t^ρ := Real.rpow_pos_of_pos ht ρ
  have hlow : (U.card : ℝ)*t^ρ ≤ ∑ n ∈ U, (b n)^ρ := by
    have hh := Finset.sum_le_sum (s := U) (f := fun _ => t^ρ) (g := fun n => (b n)^ρ)
      (fun n hn => Real.rpow_le_rpow ht.le (Finset.mem_filter.mp hn).2.le hρ)
    simpa only [Finset.sum_const, nsmul_eq_mul] using hh
  have hsub : (∑ n ∈ U, (b n)^ρ) ≤ ∑ n ∈ A, (b n)^ρ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro n hn _
    exact Real.rpow_nonneg (hb n hn) ρ
  have hlarge : (U.card : ℝ) ≤ ε/t^ρ :=
    (le_div_iff₀ hpow).mpr (hlow.trans (hsub.trans hmass))
  change (L.card : ℝ) ≤ Q*t+4 at hsmall
  linarith

/-- Exact power arithmetic for the optimal threshold `t=c/q^(1/(1+ρ))`. -/
theorem threshold_optimization {ρ c q : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hq : 0 < q) :
    q*(c/q^(1/(1+ρ))) + c^(1+ρ)/(c/q^(1/(1+ρ)))^ρ =
      2*c*q^(ρ/(1+ρ)) := by
  have hden : 1+ρ ≠ 0 := by linarith
  have hqpow : q^(1/(1+ρ)) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  have hcpow : c^ρ ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hcprod : c^(1+ρ) = c*c^ρ := by rw [Real.rpow_add hc, Real.rpow_one]
  have hqprod : q/q^(1/(1+ρ)) = q^(ρ/(1+ρ)) := by
    calc
      q/q^(1/(1+ρ)) = q^1/q^(1/(1+ρ)) := by rw [Real.rpow_one]
      _ = q^(1-1/(1+ρ)) := (Real.rpow_sub hq _ _).symm
      _ = _ := by congr 1; field_simp; ring
  have hqexp : (q^(1/(1+ρ)))^ρ = q^(ρ/(1+ρ)) := by
    rw [← Real.rpow_mul hq.le]
    congr 1
    ring
  rw [Real.div_rpow hc.le (Real.rpow_nonneg hq.le _) ρ, hcprod, hqexp]
  have hfirst : q*(c/q^(1/(1+ρ))) = c*q^(ρ/(1+ρ)) := by
    rw [← hqprod]
    ring
  rw [hfirst]
  field_simp
  ring

end
end Collatz.FlatCycles.PeriodPacking
