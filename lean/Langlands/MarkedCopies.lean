import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Finite steps in the many-match argument

An oriented path to a smaller position supplies a copy. We bound how many
nonminimum positions can fail to supply a short path in an arbitrary
ordered graph. The remaining lemmas verify the carry and price calculations.
The Diophantine argument and limiting interval construction are in
research/integer-geometry/many-secants.md.
-/

namespace MarkedCopies

open Finset SimpleGraph

variable {V : Type*} [Fintype V]

/-- Isolated components have distance zero by convention in Mathlib.
The reachability condition excludes those extraneous pairs. -/
noncomputable def near (G : SimpleGraph V) (r : ℕ) (v : V) : Finset V := by
  classical
  exact univ.filter fun w => G.Reachable v w ∧ G.dist v w ≤ r

theorem mem_near {G : SimpleGraph V} {r : ℕ} {v w : V} :
    w ∈ near G r v ↔ G.Reachable v w ∧ G.dist v w ≤ r := by
  classical
  simp [near]

theorem ball_size (G : SimpleGraph V) (r : ℕ) {v w : V}
    (link : G.Reachable v w) (far : r ≤ G.dist v w) :
    r+1 ≤ (near G r v).card := by
  classical
  obtain ⟨p,hp,hℓ⟩ := link.exists_path_of_dist
  have sub : (range (r+1)).image p.getVert ⊆ near G r v := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hir := mem_range.mp hi
    apply mem_near.mpr
    refine ⟨(p.take i).reachable, (SimpleGraph.dist_le (p.take i)).trans ?_⟩
    rw [p.take_length]
    exact le_trans inf_le_left (Nat.le_of_lt_succ hir)
  have hinj : Set.InjOn p.getVert ↑(range (r+1)) := by
    apply hp.getVert_injOn.mono
    intro i hi
    change i ≤ p.length
    have := mem_range.mp hi
    omega
  have := card_le_card sub
  rwa [card_image_of_injOn hinj, card_range] at this

/-- Section 2, including when M is restricted to any initial time interval.
b is the allowed path length and r can be chosen as floor(b/2). -/
theorem missed_bound [LinearOrder V] (G : SimpleGraph V)
    (M : Finset V) (b r : ℕ) (hr : r+r ≤ b)
    (later : ∀ v ∈ M, ∃ w, w < v ∧ G.Reachable v w)
    (miss : ∀ v ∈ M, ∀ w, w < v → G.Reachable v w → b < G.dist v w) :
    M.card * (r+1) ≤ Fintype.card V := by
  classical
  have big (v : V) (hv : v ∈ M) : r+1 ≤ (near G r v).card := by
    obtain ⟨w,hw,link⟩ := later v hv
    have far := miss v hv w hw link
    exact ball_size G r link (by omega)
  have disj : (↑M : Set V).PairwiseDisjoint (near G r) := by
    intro v hv w hw ne
    apply Finset.disjoint_left.mpr
    intro u vu wu
    obtain ⟨a,da⟩ := mem_near.mp vu
    obtain ⟨c,dc⟩ := mem_near.mp wu
    have link := a.trans c.symm
    have upper := a.dist_triangle_left w
    rw [SimpleGraph.dist_comm (u := u) (v := w)] at upper
    rcases lt_or_gt_of_ne ne with lt | gt
    · have lower := miss w hw v lt link.symm
      rw [SimpleGraph.dist_comm (u := w) (v := v)] at lower
      omega
    · have := miss v hv w gt link
      omega
  calc
    M.card * (r+1) = ∑ _v ∈ M, (r+1) := by simp
    _ ≤ ∑ v ∈ M, (near G r v).card := sum_le_sum big
    _ = (M.biUnion (near G r)).card := (card_biUnion disj).symm
    _ ≤ _ := card_le_univ _

/-- Prefix of u copies followed by a partial copy, in the inverse affine chart. -/
theorem copy_carry {K : Type*} [Field K] (B C P : K) (h : B ≠ 1) (u : ℕ) :
    (∑ i ∈ range u, B^i * C) + B^u * P =
      (1-B^u)/(1-B) * C + B^u * P := by
  rw [← sum_mul, geom_sum_eq h]
  have h' : 1 - B ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have h'' : B - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

/-- The numerical passage from a saving in the translated product to rank. -/
theorem rank_budget (ρ h r l w s v loss err : ℝ) (hρ : 0 ≤ 1+ρ)
    (cover : r ≤ l + loss) (weight : w ≤ s + (1+ρ)*(h-l))
    (gain : h + v ≤ w + err) :
    (1+ρ)*r + v ≤ s + ρ*h + (1+ρ)*loss + err := by
  linarith [mul_le_mul_of_nonneg_left cover hρ]

/-- The two density inequalities in Section 8 imply both a strict gap
at the lower repetition rate and the stated optimal numerical consequence. -/
theorem first_repeat (ρ a C β : ℝ) (hρ : 0 < ρ) (lt : ρ < 1)
    (ha : 0 < a) (hb : 0 ≤ β) (lower : β*a+1 ≤ β*C)
    (upper : β*a+1 ≤ ρ*(a+1)) :
    1-ρ < ρ*a ∧ (1+Real.sqrt (1-ρ))^2 ≤ ρ*C := by
  have pos : 0 < β := by
    by_contra! z
    have : β = 0 := le_antisymm z hb
    rw [this, zero_mul, zero_mul] at lower
    linarith
  have gap : 0 ≤ C-a := by
    by_contra! z
    linarith [mul_neg_of_pos_of_neg pos z]
  let v := ρ*a - (1-ρ)
  have hv : β*a ≤ v := by unfold v; linarith
  have vp : 0 < v := lt_of_lt_of_le (mul_pos pos ha) hv
  refine ⟨by unfold v at vp; linarith, ?_⟩
  have aux : a ≤ v*(C-a) := by
    linarith [mul_le_mul_of_nonneg_right hv gap, mul_le_mul_of_nonneg_right lower ha.le]
  have sq : (Real.sqrt (1-ρ))^2 = 1-ρ := Real.sq_sqrt (by linarith)
  apply le_of_mul_le_mul_right _ vp
  have id : ρ*a = v + (Real.sqrt (1-ρ))^2 := by rw [sq]; unfold v; ring
  linarith only [mul_le_mul_of_nonneg_left aux hρ.le, id,
    congrArg (fun x : ℝ => x * v) id, sq_nonneg (v - Real.sqrt (1-ρ))]

end MarkedCopies
