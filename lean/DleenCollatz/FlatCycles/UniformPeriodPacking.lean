import DleenCollatz.FlatCycles.GridGap

/-! # The uniform block little-o implication of the summable ceiling-gap series

The epsilon statement is uniform over every block origin and every reduced
approximant of error less than `q⁻²`, hence in particular along convergent denominators.
The pooled-summability supplier remains a separate, explicit hypothesis.
-/
namespace Collatz.FlatCycles.PeriodPacking
open scoped BigOperators Topology
open Filter
noncomputable section

/-- Periods in a half-open block, counted once each. -/
def blockPeriods (P : Set ℕ) (a q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico a (a+q)).filter fun r => r ∈ P

/-- Proposition 6.1(2), in the exact epsilon formulation of uniform little-o. -/
theorem uniform_block_little_o {P : Set ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (H : Summable (fun r : P => ceilingGap r.val^ρ)) :
    ∀ ε > (0 : ℝ), ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      IsCoprime (q : ℤ) p →
      |Real.log 3/Real.log 2-(p : ℝ)/q| < 1/(q : ℝ)^2 →
      ∀ a : ℕ, ((blockPeriods P a q).card : ℝ) ≤ ε*(q : ℝ)^(ρ/(1+ρ)) := by
  classical
  intro ε hε
  let c := ε/4
  have hc : 0 < c := by dsimp [c]; positivity
  have hmass : 0 < c^(1+ρ) := Real.rpow_pos_of_pos hc _
  have H' : Summable (P.indicator (fun r => ceilingGap r^ρ)) := summable_subtype_iff_indicator.mp H
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp H' (c^(1+ρ)) hmass
  have hexp : 0 < ρ/(1+ρ) := div_pos hρ (by linarith)
  have htend : Tendsto (fun q : ℕ => (ε/2)*(q : ℝ)^(ρ/(1+ρ))) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by positivity : 0 < ε/2)).mpr
      ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop)
  obtain ⟨Q, hQ⟩ := (eventually_atTop.1 (htend.eventually (eventually_ge_atTop ((F.card : ℝ)+4))))
  refine ⟨max Q 1, fun q hq p hcop herr a => ?_⟩
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by positivity
  let A := blockPeriods P a q
  let T := A \ F
  let t := c/(q : ℝ)^(1/(1+ρ))
  have ht : 0 < t := div_pos hc (Real.rpow_pos_of_pos hqR _)
  have hTA : T ⊆ Finset.Ico a (a+q) := by
    intro r hr
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1
  have hmassT : (∑ r ∈ T, ceilingGap r^ρ) ≤ c^(1+ρ) := by
    have hh := hF T Finset.sdiff_disjoint
    have he : (∑ r ∈ T, P.indicator (fun r => ceilingGap r^ρ) r) =
        ∑ r ∈ T, ceilingGap r^ρ := by
      apply Finset.sum_congr rfl
      intro r hr
      exact Set.indicator_of_mem (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2 _
    rw [he, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun r _ => Real.rpow_nonneg (ceilingGap_nonneg r) ρ)] at hh
    exact hh.le
  have hcount := threshold_count hρ.le ht (fun r _ => ceilingGap_nonneg r)
    (small_gap_count p hq0 hcop herr hTA ht) hmassT
  have hopt := threshold_optimization hρ hc hqR
  change (T.card : ℝ) ≤ (q : ℝ)*t+4+c^(1+ρ)/t^ρ at hcount
  change (q : ℝ)*t+c^(1+ρ)/t^ρ = 2*c*(q : ℝ)^(ρ/(1+ρ)) at hopt
  have hcards : (A.card : ℝ) ≤ (T.card : ℝ)+F.card := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := A) (t := F))
  have hhead := hQ q (le_trans (le_max_left Q 1) hq)
  change (A.card : ℝ) ≤ _
  dsimp [c] at hopt
  nlinarith only [hcount, hopt, hcards, hhead]

/-- Proposition 6.1(3), with the additive `O(1)` made explicit as four.
The error coefficient tends to zero uniformly for `a ≥ q`. -/
theorem weighted_uniform_block_little_o {P : Set ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (H : Summable (fun r : P => (r.val : ℝ)^(1-ρ)*ceilingGap r.val^ρ)) :
    ∀ ε > (0 : ℝ), ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      IsCoprime (q : ℤ) p →
      |Real.log 3/Real.log 2-(p : ℝ)/q| < 1/(q : ℝ)^2 →
      ∀ a : ℕ, q ≤ a → ((blockPeriods P a q).card : ℝ) ≤
        4+ε*(q : ℝ)^(ρ/(1+ρ))*(a : ℝ)^((ρ-1)/(1+ρ)) := by
  classical
  intro ε hε
  let d := ε/2
  have hd : 0 < d := by dsimp [d]; positivity
  have H' : Summable (P.indicator (fun r : ℕ => (r : ℝ)^(1-ρ)*ceilingGap r^ρ)) :=
    summable_subtype_iff_indicator.mp H
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp H' (d^(1+ρ)) (Real.rpow_pos_of_pos hd _)
  refine ⟨F.sup id+1, fun q hq p hcop herr a hqa => ?_⟩
  have hq0 : 0 < q := by omega
  have ha0 : 0 < a := lt_of_lt_of_le hq0 hqa
  have hqR : (0 : ℝ) < q := by positivity
  have haR : (0 : ℝ) < a := by positivity
  let A := blockPeriods P a q
  let c := d*(a : ℝ)^((ρ-1)/(1+ρ))
  have hc : 0 < c := mul_pos hd (Real.rpow_pos_of_pos haR _)
  let t := c/(q : ℝ)^(1/(1+ρ))
  have ht : 0 < t := div_pos hc (Real.rpow_pos_of_pos hqR _)
  have hAI : A ⊆ Finset.Ico a (a+q) := Finset.filter_subset _ _
  have hdisj : Disjoint A F := by
    apply Finset.disjoint_left.mpr
    intro r hr hrF
    have har := (Finset.mem_Ico.mp (hAI hr)).1
    have hsup : r ≤ F.sup id := Finset.le_sup (f := id) hrF
    omega
  have hweighted : (∑ r ∈ A, (r : ℝ)^(1-ρ)*ceilingGap r^ρ) ≤ d^(1+ρ) := by
    have hh := hF A hdisj
    have he : (∑ r ∈ A, P.indicator (fun r : ℕ => (r : ℝ)^(1-ρ)*ceilingGap r^ρ) r) =
        ∑ r ∈ A, (r : ℝ)^(1-ρ)*ceilingGap r^ρ := by
      apply Finset.sum_congr rfl
      intro r hr
      exact Set.indicator_of_mem (Finset.mem_filter.mp hr).2 _
    rw [he, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun r _ =>
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (ceilingGap_nonneg r) ρ))] at hh
    exact hh.le
  have hlow : (a : ℝ)^(1-ρ)*(∑ r ∈ A, ceilingGap r^ρ) ≤
      ∑ r ∈ A, (r : ℝ)^(1-ρ)*ceilingGap r^ρ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (ceilingGap_nonneg r) ρ)
    apply Real.rpow_le_rpow haR.le ?_ (by linarith)
    exact_mod_cast (Finset.mem_Ico.mp (hAI hr)).1
  have hcpow : c^(1+ρ) = d^(1+ρ)*(a : ℝ)^(ρ-1) := by
    dsimp [c]
    rw [Real.mul_rpow hd.le (Real.rpow_nonneg haR.le _), ← Real.rpow_mul haR.le]
    congr 2
    field_simp
  have hcancel : (a : ℝ)^(1-ρ)*c^(1+ρ) = d^(1+ρ) := by
    rw [hcpow]
    calc
      _ = d^(1+ρ)*((a : ℝ)^(1-ρ)*(a : ℝ)^(ρ-1)) := by ring
      _ = _ := by rw [← Real.rpow_add haR]; simp
  have hmass : (∑ r ∈ A, ceilingGap r^ρ) ≤ c^(1+ρ) := by
    apply (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos haR (1-ρ))).mp
    rw [hcancel]
    exact hlow.trans hweighted
  have hcount := threshold_count hρ.le ht (fun r _ => ceilingGap_nonneg r)
    (small_gap_count p hq0 hcop herr hAI ht) hmass
  have hopt := threshold_optimization hρ hc hqR
  change (A.card : ℝ) ≤ (q : ℝ)*t+4+c^(1+ρ)/t^ρ at hcount
  change (q : ℝ)*t+c^(1+ρ)/t^ρ = 2*c*(q : ℝ)^(ρ/(1+ρ)) at hopt
  change (A.card : ℝ) ≤ _
  dsimp [c, d] at hopt
  nlinarith only [hcount, hopt]

namespace CycleFamily
variable {ι : Type*} (F : CycleFamily ι)
local instance uniform_family_nonzero (i : ι) : NeZero (F.oddCount i) := F.nonzero i

/-- The exact critical exponent, conditional only on the separately named pooled supplier. -/
theorem critical_uniform_block_little_o (H : PooledSummability criticalExponent) :
    ∀ ε > (0 : ℝ), ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      IsCoprime (q : ℤ) p →
      |Real.log 3/Real.log 2-(p : ℝ)/q| < 1/(q : ℝ)^2 →
      ∀ a : ℕ, ((blockPeriods (Set.range F.oddCount) a q).card : ℝ) ≤
        ε*(q : ℝ)^(criticalExponent/(1+criticalExponent)) :=
  uniform_block_little_o criticalExponent_bounds.1
    (F.distinct_periods_summable criticalExponent_bounds.1 criticalExponent_bounds.2.le H)

/-- Removing duplicate periods preserves the bounded-amplitude weighted series. -/
theorem distinct_weighted_periods_summable {ρ W : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (H : PooledSummability ρ) (hW : 1 ≤ W) (lo : ι → ℕ) (hlo : ∀ i, 0 < lo i)
    (hmem : ∀ i j, lo i ≤ (F.cycle i).state j ∧ ((F.cycle i).state j : ℝ) ≤ W*lo i) :
    Summable (fun r : Set.range F.oddCount => (r.val : ℝ)^(1-ρ)*ceilingGap r.val^ρ) := by
  classical
  have hs := F.weighted_defect_summable hρ hρ1 H hW lo hlo hmem
  have hb : Summable (fun i => (F.oddCount i : ℝ)^(1-ρ)*ceilingGap (F.oddCount i)^ρ) := by
    apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (ceilingGap_nonneg _) _)) ?_ hs
    intro i
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ceilingGap_nonneg _) (F.cycle i).ceiling_gap_le.2 hρ.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let pick : Set.range F.oddCount → ι := fun r => Classical.choose r.property
  have hpick (r : Set.range F.oddCount) : F.oddCount (pick r) = r.val := Classical.choose_spec r.property
  have hinj : Function.Injective pick := by
    intro r s hrs
    apply Subtype.ext
    exact (hpick r).symm.trans ((congrArg F.oddCount hrs).trans (hpick s))
  simpa only [Function.comp_def, hpick] using hb.comp_injective hinj

/-- The bounded-amplitude uniform conclusion, with the pooled supplier displayed. -/
theorem weighted_critical_uniform_block_little_o {W : ℝ}
    (H : PooledSummability criticalExponent) (hW : 1 ≤ W) (lo : ι → ℕ) (hlo : ∀ i, 0 < lo i)
    (hmem : ∀ i j, lo i ≤ (F.cycle i).state j ∧ ((F.cycle i).state j : ℝ) ≤ W*lo i) :
    ∀ ε > (0 : ℝ), ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      IsCoprime (q : ℤ) p →
      |Real.log 3/Real.log 2-(p : ℝ)/q| < 1/(q : ℝ)^2 →
      ∀ a : ℕ, q ≤ a → ((blockPeriods (Set.range F.oddCount) a q).card : ℝ) ≤
        4+ε*(q : ℝ)^(criticalExponent/(1+criticalExponent))*
          (a : ℝ)^((criticalExponent-1)/(1+criticalExponent)) :=
  weighted_uniform_block_little_o criticalExponent_bounds.1 criticalExponent_bounds.2.le
    (F.distinct_weighted_periods_summable criticalExponent_bounds.1 criticalExponent_bounds.2.le H hW lo hlo hmem)

end CycleFamily
end
end Collatz.FlatCycles.PeriodPacking
