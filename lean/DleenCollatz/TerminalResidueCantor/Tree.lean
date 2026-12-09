import DleenCollatz.TerminalResidueCantor.HarmonicCharge
import DleenCollatz.TerminalResidueCantor.Dynamics
import DleenCollatz.TerminalResidueCantor.Gaps

/-!
# Paper 19: unused siblings and finite tree budgets

The unused-sibling density lower bound and disjointness are exposed explicitly.
The reciprocal floor in `HarmonicCharge` supplies that density bound once the
finite marked construction and the density limits are instantiated.
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology

namespace Collatz.TerminalResidueCantor

/-- Lemma `lem:sibling`: a sibling's mass pays for the parent's residue
increment with exactly the paper's constant. -/
theorem unused_sibling_charge {v c siblingMass parentMass childMass : ℝ}
    (hv : 0 < v) (hc : 0 < c)
    (hfloor : 3 * c / (64 * v) < siblingMass)
    (hdisj : siblingMass ≤ parentMass - childMass) :
    residueIncrement v < (64 / (9 * c * Real.log 2)) * (parentMass - childMass) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < 64 / (9 * c * Real.log 2) := by positivity
  have h := mul_lt_mul_of_pos_left (hfloor.trans_le hdisj) hA
  have heq : (64 / (9 * c * Real.log 2)) * (3 * c / (64 * v)) =
      1 / (3 * v * Real.log 2) := by field_simp; ring
  rw [heq] at h
  exact (residue_increment_lt_linear hv).trans h

/-- Charging an extra edge includes the last residue term; all intermediate
mass differences telescope. -/
theorem finite_path_charge (mass increment : ℕ → ℝ) (A : ℝ)
    (hcharge : ∀ i, increment i ≤ A * (mass i - mass (i + 1))) (n : ℕ) :
    (∑ i ∈ range n, increment i) ≤ A * (mass 0 - mass n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := hcharge n
    nlinarith

theorem finite_path_diameter_budget (mass increment : ℕ → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (hmass : ∀ i, 0 ≤ mass i)
    (hcharge : ∀ i, increment i ≤ A * (mass i - mass (i + 1))) (n : ℕ) :
    (∑ i ∈ range n, increment i) ≤ A * mass 0 := by
  refine (finite_path_charge mass increment A hcharge n).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (hmass n)) hA

/-- The same budget passes to every convergent infinite residue path. -/
theorem infinite_path_diameter_budget (mass increment : ℕ → ℝ) (A limit : ℝ)
    (hA : 0 ≤ A) (hmass : ∀ i, 0 ≤ mass i)
    (hcharge : ∀ i, increment i ≤ A * (mass i - mass (i + 1)))
    (hlimit : Tendsto (fun n => ∑ i ∈ range n, increment i) atTop (𝓝 limit)) :
    limit ≤ A * mass 0 :=
  le_of_tendsto' hlimit (finite_path_diameter_budget mass increment A hA hmass hcharge)

/-- Corollary `cor:cycle` with the finite disjoint-density budget proved,
rather than assumed as a numerical inequality. The structural containment
and disjointness must be supplied by the cycle's entrance construction. -/
theorem safe_sibling_cycle_budget_from_density {ι : Type*}
    (vertices : Finset ι) (value : ι → ℕ) (density : ℕ → ℝ)
    (cell : Set ℕ) (p c : ℝ) (hne : vertices.Nonempty)
    (hdisj : (vertices : Set ι).PairwiseDisjoint
      (fun i => safePredecessors (6 * value i + 2)))
    (hsub : ∀ i ∈ vertices, safePredecessors (6 * value i + 2) ⊆ cell)
    (hdensity : ∀ i ∈ vertices, HasNaturalDensity
      (safePredecessors (6 * value i + 2)) (density (6 * value i + 2)))
    (hcell : HasNaturalDensity cell p)
    (hfloor : ∀ i ∈ vertices,
      c / (6 * (value i : ℝ) + 2) < density (6 * value i + 2)) :
    c * (∑ i ∈ vertices, 1 / (6 * (value i : ℝ) + 2)) < p :=
  safe_sibling_cycle_budget vertices value density p c hne hfloor
    (finite_density_budget vertices _ cell _ p hdisj hsub hdensity hcell)

end Collatz.TerminalResidueCantor
