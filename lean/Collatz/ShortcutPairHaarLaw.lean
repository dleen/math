import Collatz.ShortcutPairPadicRealization
import Collatz.ShortcutPairCylinders
import Collatz.ShortcutPairStopping

open Set MeasureTheory
open scoped ENNReal

namespace Collatz.ShortcutPair

noncomputable section
local instance : MeasurableSpace (PadicInt 2) := borel (PadicInt 2)
local instance : BorelSpace (PadicInt 2) := ⟨rfl⟩
local instance : TopologicalSpace (List Bool) := ⊥
local instance : DiscreteTopology (List Bool) := ⟨rfl⟩

/-- Actual 2-adic pair labels depend on precisely the corresponding finite residue. -/
theorem actualLabelsP_eq_residue (n : ℕ) (p : State) (x : PadicInt 2) :
    actualLabelsP n p x =
      actualLabels n p ((PadicInt.toZModPow n x).val : ℤ) := by
  have hc : Continuous (fun y : PadicInt 2 =>
      actualLabels n p ((PadicInt.toZModPow n y).val : ℤ)) :=
    (continuous_of_discreteTopology : Continuous (fun a : ZMod (2^n) =>
      actualLabels n p (a.val : ℤ))).comp (continuous_toZModPow n)
  have heq := Continuous.ext_on PadicInt.denseRange_intCast
    (continuous_actualLabelsP n p) hc (by
      rintro _ ⟨z, rfl⟩
      rw [actualLabelsP_intCast]
      apply (actualLabels_eq_iff_cast_eq n p _ _).mpr
      simp)
  exact congrFun heq x

/-- The actual symbolic state is the state of its canonical integer residue. -/
theorem stateAt_eq_residue (s : ℕ) (D : ℤ) (x : PadicInt 2) (n : ℕ) :
    stateAt s D x n =
      integerStateAt s D ((PadicInt.toZModPow n x).val : ℤ) n := by
  rw [stateAt_eq_run, actualLabelsP_eq_residue, integerStateAt_eq_run]

def nonabsorbedResidues (n : ℕ) (p : State) : Finset (ZMod (2^n)) :=
  Finset.univ.filter (fun a => integerStateAt p.level p.offset (a.val : ℤ) n ≠ absorbed)

theorem nonabsorbed_eq_cylinder_union (s : ℕ) (D : ℤ) (n : ℕ) :
    {x : PadicInt 2 | stateAt s D x n ≠ absorbed} =
      ⋃ a ∈ nonabsorbedResidues n ⟨s,D⟩, cylinder n a := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cylinder, Set.mem_preimage,
    Set.mem_singleton_iff, nonabsorbedResidues, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rw [stateAt_eq_residue]
  constructor
  · intro h
    exact ⟨_, h, rfl⟩
  · rintro ⟨a, ha, hx⟩
    simpa only [hx] using ha

theorem measurable_nonabsorbed (s : ℕ) (D : ℤ) (n : ℕ) :
    MeasurableSet {x : PadicInt 2 | stateAt s D x n ≠ absorbed} := by
  rw [nonabsorbed_eq_cylinder_union]
  exact Finset.measurableSet_biUnion _ (fun a _ => measurable_cylinder n a)

/-- Absorption is stable, so survival through a horizon equals nonabsorption at that horizon. -/
theorem survival_eq_expect_nonabsorbed (n : ℕ) (p : State) :
    Binary.survival advance (fun q => q = absorbed) n p =
      Binary.expect advance n (fun q => if q = absorbed then 0 else 1) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    by_cases hp : p = absorbed
    · subst p
      have hz : Binary.survival advance (fun q => q = absorbed) n absorbed = 0 := by
        cases n <;> simp [Binary.survival]
      simp only [Binary.survival, Binary.expect_succ, Binary.avg,
        advance_absorbed, ← ih, hz, add_zero, zero_div, ite_true]
    · simp only [Binary.survival, hp, ite_false, Binary.expect_succ, Binary.avg, ih]

theorem survival_eq_residue_ratio (n : ℕ) (p : State) :
    Binary.survival advance (fun q => q = absorbed) n p =
      (nonabsorbedResidues n p).card / (2 : ℝ)^n := by
  rw [survival_eq_expect_nonabsorbed, expect_eq_residue_average]
  congr 1
  simp [nonabsorbedResidues, Finset.card_filter, ite_not]

/-- Exact Haar probability law of the canonical pair process at every finite horizon. -/
theorem haar_nonabsorbed (s : ℕ) (D : ℤ) (n : ℕ) :
    (haar {x : PadicInt 2 | stateAt s D x n ≠ absorbed}).toReal =
      Binary.survival advance (fun q => q = absorbed) n ⟨s,D⟩ := by
  rw [nonabsorbed_eq_cylinder_union, haar_cylinder_union, survival_eq_residue_ratio]
  simp

theorem nonabsorbed_at_iff_through (s : ℕ) (D : ℤ) (x : PadicInt 2) (n : ℕ) :
    stateAt s D x n ≠ absorbed ↔ ∀ k ≤ n, stateAt s D x k ≠ absorbed := by
  constructor
  · intro hn k hk hab
    have h := stateAt_absorbed_add s D x k (n-k) hab
    exact hn (by simpa only [Nat.add_sub_of_le hk] using h)
  · intro h
    exact h n le_rfl

end
end Collatz.ShortcutPair
