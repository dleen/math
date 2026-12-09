import DleenCollatz.TerminalResidueCantor.Gaps

/-!
# Exact boundary, tail and located-gap scalar checks

All bounds here are rational/analytic kernel proofs. The automaton survival
enclosures, the orbit block charging, the bounded avoiding-5 census, and
the record-delay premise are not certified by these scalar calculations.
-/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

open scoped BigOperators

namespace Collatz.TerminalResidueCantor

def reciprocalCapHeight : ℕ := 28019077177231758494

def capBoundary : ℝ := 9 / reciprocalCapHeight +
  (15 / 4 : ℝ) * (1 / reciprocalCapHeight + 65 / 2 ^ 63)

def capTail : ℝ := (15 / 4 : ℝ) *
  ((3 ^ 600 - 1) / 2 ^ 1001 + (2 / 3) * (19 / 20) ^ 601 / (1 - 19 / 20) +
    (3 / 5) * (981 / 1000) ^ 1001 / (1 - 981 / 1000))

theorem cap_boundary_upper : capBoundary < 27 / 10 ^ 18 := by
  norm_num [capBoundary, reciprocalCapHeight]

theorem cap_tail_upper : capTail < 542134375719 / 10 ^ 18 := by
  norm_num [capTail]

def tablePricedCap : ℝ := capBoundary + capTail +
  unitLiftWeight * ∑ i, priceWidth i * (((capTable i : ℝ) + 1) / 10 ^ 18)

/-- A strict enclosure retaining enough precision for the located interval. -/
theorem table_priced_cap_upper : tablePricedCap < 12592571756285 / 10 ^ 14 := by
  have hb := cap_boundary_upper
  have ht := cap_tail_upper
  norm_num [tablePricedCap, Fin.sum_univ_succ, priceWidth, capTable, unitLiftWeight]
  linarith

/-- Only the survival and path-charging parts of the old certificate remain
to be produced: the boundary and large-shell tail are now certified. -/
def reciprocalCapCertificate_of_survival_and_charge {s : ℝ}
    (survival : Fin 8 → ℝ)
    (hs : ∀ i, survival i ≤ ((capTable i : ℝ) + 1) / 10 ^ 18)
    (hfirst : s < capBoundary + capTail + (15 / 8) * survival 0)
    (hpriced : s < capBoundary + capTail +
      unitLiftWeight * ∑ i, priceWidth i * survival i) : ReciprocalCapCertificate s where
  boundary := capBoundary
  tail := capTail
  survival := survival
  boundary_upper := cap_boundary_upper.trans (by norm_num)
  tail_upper := cap_tail_upper.trans (by norm_num)
  survival_upper := hs
  first_charge := hfirst
  priced_charge := hpriced

def avoidingFiveRatio : ℝ := 2 ^ 100 / (3 ^ 49 * 5244161)

theorem log_two_lower_precise : 69314718055994 / 10 ^ 14 < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem avoiding_five_log_upper : Real.log avoidingFiveRatio < 10090086108332 / 10 ^ 15 := by
  let z := (avoidingFiveRatio - 1) / (avoidingFiveRatio + 1)
  have h := Real.sum_range_sub_log_div_le (x := z) (by norm_num [z, avoidingFiveRatio]) 4
  have heq : (1 + z) / (1 - z) = avoidingFiveRatio := by norm_num [z, avoidingFiveRatio]
  rw [heq, abs_le] at h
  norm_num [Finset.sum_range_succ, z, avoidingFiveRatio] at h ⊢
  linarith [h.2]

/-- The paper's located-interval decimal, checked with the full rational
tail and all eight rounded survival enclosures. -/
theorem located_interval_scalar_bound :
    Real.log avoidingFiveRatio / Real.log 2 + 949 / (3 * 2 ^ 23 * Real.log 2) +
      tablePricedCap / (3 * Real.log 2) < 75168790452 / 10 ^ 12 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrearr : Real.log avoidingFiveRatio / Real.log 2 +
      949 / (3 * 2 ^ 23 * Real.log 2) + tablePricedCap / (3 * Real.log 2) =
      (Real.log avoidingFiveRatio + 949 / (3 * 2 ^ 23) + tablePricedCap / 3) /
        Real.log 2 := by field_simp
  rw [hrearr]
  apply (div_lt_iff₀ hlog).mpr
  have hnum : (10090086108332 / 10 ^ 15 : ℝ) + 949 / (3 * 2 ^ 23) +
      (12592571756285 / 10 ^ 14) / 3 <
      (75168790452 / 10 ^ 12) * (69314718055994 / 10 ^ 14) := by norm_num
  nlinarith [avoiding_five_log_upper, table_priced_cap_upper, log_two_lower_precise]

/-- Passing to the closed support preserves the located open interval.
The input is exactly the residue bound still requiring the orbit charge,
bounded avoiding-5 census and record-delay hypothesis. -/
theorem located_interval_of_residue_bound (D : Set ℝ)
    (hbound : ∀ x ∈ D,
      x ≤ Real.log avoidingFiveRatio / Real.log 2 + 949 / (3 * 2 ^ 23 * Real.log 2) +
        tablePricedCap / (3 * Real.log 2) ∨ Real.log (16 / 15 : ℝ) / Real.log 2 ≤ x) :
    Disjoint (Set.Ioo (75168790452 / 10 ^ 12) (Real.log (16 / 15 : ℝ) / Real.log 2))
      (closure D) := by
  have hsub : closure D ⊆ Set.Iic (75168790452 / 10 ^ 12) ∪
      Set.Ici (Real.log (16 / 15 : ℝ) / Real.log 2) := by
    apply closure_minimal _ (isClosed_Iic.union isClosed_Ici)
    intro x hx
    rcases hbound x hx with h | h
    · exact Or.inl (h.trans located_interval_scalar_bound.le)
    · exact Or.inr h
  apply Set.disjoint_left.mpr
  intro x hx hD
  rcases hsub hD with h | h
  · exact (not_le_of_gt hx.1) h
  · exact (not_le_of_gt hx.2) h

end Collatz.TerminalResidueCantor
