import DleenCollatz.FlatCycles.RealizedPhase

/-! # An efficient exact evaluation of the phase budget at its breakpoints -/
namespace Collatz.FlatCycles.PhaseEncoding
open Finset

/-- Distinct joint keys evaluated only where a key can change. -/
def breakKeys (K R M S : ℕ) : Finset (ℕ × Finset ℕ) :=
  (breaks K R M S).image (key K R M S)

def breakBudget (K R M S : ℕ) : ℕ := ∑ k ∈ breakKeys K R M S, 2^k.2.card

theorem keys_subset_breakKeys {K R M S : ℕ} (hR : 0 < R) (hM : 0 < M) (hS : S ≤ R) :
    keys K R M S ⊆ breakKeys K R M S := by
  have hmem (r : ℕ) (hr : r < R) : key K R M S r ∈ breakKeys K R M S := by
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      by_cases hb : r ∈ breaks K R M S
      · exact mem_image.mpr ⟨r, hb, rfl⟩
      · have hp : 0 < r := by
          by_contra hh
          have he : r = 0 := by omega
          exact hb (he ▸ zero_mem_breaks hM)
        rw [key_step hR hS hp hr hb]
        exact ih (r-1) (by omega) (by omega)
  rintro k hk
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
  exact hmem r (mem_range.mp hr)

/-- This is a sound computable majorant, including coincident endpoints and noncoprime clocks. -/
theorem budget_le_breakBudget {K R M S : ℕ} (hR : 0 < R) (hM : 0 < M) (hS : S ≤ R) :
    budget K R M S ≤ breakBudget K R M S :=
  sum_le_sum_of_subset (keys_subset_breakKeys hR hM hS)

end Collatz.FlatCycles.PhaseEncoding
