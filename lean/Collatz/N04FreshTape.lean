/-
Adapted from OpenAI's public math library, commit
fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb,
lean/OAI/Probability/DirectionalWalk/RegenerativeTapes.lean.
Released under the upstream Apache License 2.0.
The namespace and verification commands are local adaptations.
-/
import Mathlib

/-!
# Independent prefix and future of an IID driver tape

This verifies a fixed deterministic cut. Application to the N04 driver at
an actual stopping time still needs the stopped-cylinder adapter.
-/

namespace Collatz.N04FreshTape

noncomputable section

open MeasureTheory ProbabilityTheory Filter Preorder
open scoped ENNReal BigOperators Topology

abbrev tapeSigma {α : Type*} [MeasurableSpace α] (s : Set ℕ) : MeasurableSpace (ℕ → α) :=
  ⨆ i ∈ s, MeasurableSpace.comap (fun Z : ℕ → α => Z i) inferInstance

lemma measurable_tapeEval {α : Type*} [MeasurableSpace α] {s : Set ℕ} {i : ℕ} (hi : i ∈ s) :
    @Measurable (ℕ → α) α (tapeSigma s) _ (fun Z => Z i) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le i hi le_rfl)

lemma iid_prefix_suffix_independent {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ) :
    IndepFun (fun Z (i : Fin n) => Z i) (fun (Z : ℕ → α) j => Z (n + j))
      (Measure.infinitePi (fun _ : ℕ => ν)) := by
  have hS : @Measurable (ℕ → α) (Fin n → α) (tapeSigma {i | i < n}) _
      (fun Z i => Z i) := by
    let : MeasurableSpace (ℕ → α) := tapeSigma {i | i < n}
    exact measurable_pi_iff.mpr (fun i => measurable_tapeEval i.isLt)
  have hT : @Measurable (ℕ → α) (ℕ → α) (tapeSigma {i | n ≤ i}) _
      (fun Z j => Z (n + j)) := by
    let : MeasurableSpace (ℕ → α) := tapeSigma {i | n ≤ i}
    exact measurable_pi_iff.mpr (fun j => measurable_tapeEval (Nat.le_add_right n j))
  have hd : Disjoint {i : ℕ | i < n} {i | n ≤ i} := by
    apply Set.disjoint_left.mpr
    intro i hi hj
    exact (not_lt_of_ge (show n ≤ i from hj)) (show i < n from hi)
  have hind := indep_iSup_of_disjoint
    (fun i : ℕ => (measurable_pi_apply (X := fun _ => α) i).comap_le)
    (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x)
      (fun _ => measurable_id)) hd
  exact (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le hind hS.comap_le hT.comap_le)

end
end Collatz.N04FreshTape
