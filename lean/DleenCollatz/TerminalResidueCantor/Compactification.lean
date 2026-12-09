import DleenCollatz.TerminalResidueCantor.Tree

/-!
# Compactification from shrinking child subtrees

These topological producers are independent of the arithmetic estimates:
child subtrees accumulating only at their parent's residue form a closed
union, and recursive decomposition with shrinking diameters gives the
finite-residue/infinite-path dichotomy. The actual Collatz subtree tail
estimates and boundary measure construction are not assumed proved here.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Collatz.TerminalResidueCantor

/-- A countable-branching node acquires exactly its parent's residue as
the possible limit from infinitely many different child subtrees. -/
theorem isClosed_insert_iUnion_of_cofinite_shrinking
    {ι X : Type*} [TopologicalSpace X] [T2Space X]
    (root : X) (K : ι → Set X) (hclosed : ∀ i, IsClosed (K i))
    (hshrink : ∀ U ∈ 𝓝 root, ∀ᶠ i in cofinite, K i ⊆ U) :
    IsClosed (insert root (⋃ i, K i)) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxroot : x ≠ root := fun h => hx (by simp [h])
  obtain ⟨U, V, hU, hV, hrU, hxV, hdisj⟩ := t2_separation hxroot.symm
  let bad : Set ι := {i | ¬K i ⊆ U}
  have hbad : bad.Finite := mem_cofinite.mp (hshrink U (hU.mem_nhds hrU))
  have hclosedBad : IsClosed (⋃ i ∈ bad, K i) :=
    hbad.isClosed_biUnion (fun i _ => hclosed i)
  have hxBad : x ∉ ⋃ i ∈ bad, K i := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h
    exact hx (Or.inr (mem_iUnion.mpr ⟨i, hi⟩))
  apply mem_of_superset (inter_mem (hV.mem_nhds hxV) (hclosedBad.isOpen_compl.mem_nhds hxBad))
  rintro y ⟨hyV, hyBad⟩ (rfl | hy)
  · exact disjoint_left.mp hdisj hrU hyV
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    by_cases hbadmem : i ∈ bad
    · exact hyBad (mem_iUnion₂.mpr ⟨i, hbadmem, hi⟩)
    · exact disjoint_left.mp hdisj (not_not.mp hbadmem hi) hyV

/-- Closure commutes with the child union after adjoining the parent
residue, provided the closed child subtrees shrink toward that residue. -/
theorem closure_insert_iUnion_of_cofinite_shrinking
    {ι X : Type*} [TopologicalSpace X] [T2Space X]
    (root : X) (D : ι → Set X)
    (hshrink : ∀ U ∈ 𝓝 root, ∀ᶠ i in cofinite, closure (D i) ⊆ U) :
    closure (insert root (⋃ i, D i)) = insert root (⋃ i, closure (D i)) := by
  apply subset_antisymm
  · apply closure_minimal
    · exact insert_subset_insert (iUnion_mono fun i => subset_closure)
    · exact isClosed_insert_iUnion_of_cofinite_shrinking root _ (fun _ => isClosed_closure) hshrink
  · apply insert_subset
    · exact subset_closure (mem_insert _ _)
    · apply iUnion_subset
      intro i
      exact closure_mono (fun y hy => Or.inr (mem_iUnion.mpr ⟨i, hy⟩))

/-- A recursive subtree decomposition produces an infinite path for each
point that is not a finite node residue. -/
theorem path_of_not_finite_residue {Node : Type*}
    (child : Node → Node → Prop) (K : Node → Set ℝ) (R : Node → ℝ)
    (hsplit : ∀ v, K v = insert (R v) (⋃ w : {w // child v w}, K w.val))
    {root : Node} {x : ℝ} (hx : x ∈ K root) (hfinite : x ∉ range R) :
    ∃ path : ℕ → Node, path 0 = root ∧
      (∀ n, child (path n) (path (n + 1))) ∧ (∀ n, x ∈ K (path n)) := by
  classical
  have hnext (v : {v // x ∈ K v}) : ∃ w, child v.val w ∧ x ∈ K w := by
    have hv := v.property
    rw [hsplit] at hv
    rcases hv with hv | hv
    · exact (hfinite ⟨v.val, hv.symm⟩).elim
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hv
      exact ⟨w.val, w.property, hw⟩
  choose next hc hm using hnext
  let step (v : {v // x ∈ K v}) : {v // x ∈ K v} := ⟨next v, hm v⟩
  let path (n : ℕ) : {v // x ∈ K v} := step^[n] ⟨root, hx⟩
  refine ⟨fun n => (path n).val, rfl, fun n => ?_, fun n => (path n).property⟩
  have heq : path (n + 1) = step (path n) := Function.iterate_succ_apply' _ _ _
  change child (path n).val (path (n + 1)).val
  rw [heq]
  exact hc (path n)

/-- Shrinking subtree diameters identify the path limit with the point
selected by compactification. -/
theorem path_residues_tendsto {Node : Type*} (K : Node → Set ℝ) (R : Node → ℝ)
    (path : ℕ → Node) (δ : ℕ → ℝ) {x : ℝ}
    (hmem : ∀ n, x ∈ K (path n)) (hR : ∀ n, R (path n) ∈ K (path n))
    (hbounded : ∀ n, Bornology.IsBounded (K (path n)))
    (hdiam : ∀ n, diam (K (path n)) ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => R (path n)) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_le_diam_of_mem (hbounded n) (hR n) (hmem n)).trans (hdiam n)) hδ

/-- The full topological finite-residue/infinite-path dichotomy. Arithmetic
applications must establish the child decomposition and diameter decay. -/
theorem tree_compactification {Node : Type*}
    (child : Node → Node → Prop) (K : Node → Set ℝ) (R : Node → ℝ) (root : Node)
    (hclosed : IsClosed (K root)) (hR : ∀ v, R v ∈ K v)
    (hchild : ∀ v w, child v w → K w ⊆ K v)
    (hsplit : ∀ v, K v = insert (R v) (⋃ w : {w // child v w}, K w.val))
    (hbounded : ∀ v, Bornology.IsBounded (K v))
    (hshrink : ∀ path : ℕ → Node, path 0 = root →
      (∀ n, child (path n) (path (n + 1))) →
      Tendsto (fun n => diam (K (path n))) atTop (𝓝 0)) :
    K root = (range R ∩ K root) ∪ {x | ∃ path : ℕ → Node,
      path 0 = root ∧ (∀ n, child (path n) (path (n + 1))) ∧
        Tendsto (fun n => R (path n)) atTop (𝓝 x)} := by
  ext x
  constructor
  · intro hx
    by_cases hf : x ∈ range R
    · exact Or.inl ⟨hf, hx⟩
    · obtain ⟨path, hp, hc, hm⟩ := path_of_not_finite_residue child K R hsplit hx hf
      exact Or.inr ⟨path, hp, hc, path_residues_tendsto K R path _ hm
        (fun n => hR _) (fun n => hbounded _) (fun _ => le_rfl) (hshrink path hp hc)⟩
  · rintro (⟨_, hx⟩ | ⟨path, hp, hc, ht⟩)
    · exact hx
    · have hsub (n : ℕ) : K (path n) ⊆ K root := by
        induction n with
        | zero => simp [hp]
        | succ n ih => exact (hchild _ _ (hc n)).trans ih
      exact hclosed.mem_of_tendsto ht (Eventually.of_forall fun n => hsub n (hR _))

end Collatz.TerminalResidueCantor
