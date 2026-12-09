import Langlands.FixedFlagTwistedGerms.Partitions

/-!
# Kernel-checked partition calculations (Paper 33, ``3–6)

These are the partition checks of `verify/verify.py` (`check_partitions`), proved by
kernel evaluation (`decide +kernel`, no `native_decide`).  Together with the soundness
theorem `isCollapse_of_collapseGreatest_eq` they give genuine `IsCollapse` statements.

* The type-`B` and type-`C` rank-two chains and their orbit dimensions `8, 6, 4, 0`.
* `[3,2]_B = [3,1,1]`, `[2,2]_D = [2,2]`, `[4,2]_D = [3,3]`.
* For every partition `ξ` of size `≤ 7` (so standard degree `≤ 15`): the paired
  transposes, symplectic self-collapse of `2λ`, and existence of the type-`B`
  collapse of `2λ + [1]`.
-/

namespace FixedFlagTwistedGerms

/-! ## Rank-two chains -/

/-- The classical type-`C` partitions of `4` form the chain
`[4] > [2,2] > [2,1,1] > [1^4]`. -/
theorem typeC_four_chain :
    (partitions 4).filter (fun l => classical l .C) = [[4], [2, 2], [2, 1, 1], [1, 1, 1, 1]] := by
  decide +kernel

/-- The classical type-`B` partitions of `5` form the chain
`[5] > [3,1,1] > [2,2,1] > [1^5]`. -/
theorem typeB_five_chain :
    (partitions 5).filter (fun l => classical l .B) =
      [[5], [3, 1, 1], [2, 2, 1], [1, 1, 1, 1, 1]] := by
  decide +kernel

theorem typeC_four_chain_dominance :
    dominates [4] [2, 2] = true ∧ dominates [2, 2] [2, 1, 1] = true ∧
      dominates [2, 1, 1] [1, 1, 1, 1] = true := by decide +kernel

theorem typeB_five_chain_dominance :
    dominates [5] [3, 1, 1] = true ∧ dominates [3, 1, 1] [2, 2, 1] = true ∧
      dominates [2, 2, 1] [1, 1, 1, 1, 1] = true := by decide +kernel

/-- Orbit dimensions on `𝔰𝔭_4`: `8, 6, 4, 0`. -/
theorem typeC_four_dimensions :
    ([[4], [2, 2], [2, 1, 1], [1, 1, 1, 1]].map fun l => orbitDimension l .C) = [8, 6, 4, 0] := by
  decide +kernel

/-- Orbit dimensions on `𝔰𝔬_5`: `8, 6, 4, 0`. -/
theorem typeB_five_dimensions :
    ([[5], [3, 1, 1], [2, 2, 1], [1, 1, 1, 1, 1]].map fun l => orbitDimension l .B) =
      [8, 6, 4, 0] := by
  decide +kernel

/-! ## Individual collapses -/

theorem collapse_three_two_B : IsCollapse .B [3, 2] [3, 1, 1] :=
  isCollapse_of_collapseGreatest_eq (by decide +kernel)

theorem collapse_two_two_D : IsCollapse .D [2, 2] [2, 2] :=
  isCollapse_of_collapseGreatest_eq (by decide +kernel)

theorem collapse_four_two_D : IsCollapse .D [4, 2] [3, 3] :=
  isCollapse_of_collapseGreatest_eq (by decide +kernel)

/-- `2[1,1] + [1] = [3,2]`: the zero orbit of the Siegel-type Levi of `SO_5`. -/
theorem double_one_one_add_one : addRows (double [1, 1]) [1] = [3, 2] := by decide

/-- The Arthur partition `[2,2,1]` has transpose `[3,2]` and `B`-collapse `[3,1,1]`. -/
theorem arthur_two_two_one :
    partTranspose [2, 2, 1] = [3, 2] ∧ IsCollapse .B (partTranspose [2, 2, 1]) [3, 1, 1] := by
  refine ⟨by decide, ?_⟩
  rw [show partTranspose [2, 2, 1] = [3, 2] by decide]
  exact collapse_three_two_B

/-! ## Paired transposes and collapses through `GL_15` -/

/-- For all partitions `ξ` of size `≤ 7`, the type-`B` collapse of `2ξ^t + [1]` is
computed by a unique greatest element (`verify.py`, "through `GL_15`"). -/
theorem odd_pair_collapse_unique_through_GL15 :
    ((List.range 8).flatMap partitions).all (fun ξ =>
      (collapseGreatest (addRows (double (partTranspose ξ)) [1]) .B).length == 1) = true := by
  decide +kernel

/-- For all partitions `ξ` of size `≤ 7` and `λ = ξ^t`, the type-`C` collapse of `2λ`
computed by enumeration is `2λ` itself (the general statement is
`isCollapse_double_C`). -/
theorem even_pair_collapse_through_GL14 :
    ((List.range 8).flatMap partitions).all (fun ξ =>
      collapseGreatest (double (partTranspose ξ)) .C == [double (partTranspose ξ)]) = true := by
  decide +kernel

theorem length_eq_one_iff {α : Type*} {l : List α} : l.length = 1 ↔ ∃ a, l = [a] := by
  constructor
  · intro h
    match l, h with
    | [a], _ => exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; rfl

/-- **Odd pure pairs through `GL_15`.** For every partition `ξ` of size at most `7`,
with `λ = ξ^t`, the transpose of the odd pure-pair Arthur partition `ξ ∪ ξ ∪ [1]` is
`2λ + [1]` and it has a type-`B` collapse. -/
theorem odd_pair_collapse_exists {ξ : List ℕ} (hξ : isPartition ξ = true) (hsize : ξ.sum ≤ 7) :
    partTranspose (ξ ++ ξ ++ [1]) = addRows (double (partTranspose ξ)) [1] ∧
      ∃ ν, IsCollapse .B (addRows (double (partTranspose ξ)) [1]) ν := by
  refine ⟨partTranspose_pair_odd ξ, ?_⟩
  have hmem : ξ ∈ (List.range 8).flatMap partitions :=
    List.mem_flatMap.mpr ⟨ξ.sum, List.mem_range.mpr (by omega), mem_partitions_iff.mpr ⟨hξ, rfl⟩⟩
  have h := List.all_eq_true.mp odd_pair_collapse_unique_through_GL15 ξ hmem
  simp only [beq_iff_eq] at h
  obtain ⟨ν, hν⟩ := length_eq_one_iff.mp h
  exact ⟨ν, isCollapse_of_collapseGreatest_eq hν⟩

end FixedFlagTwistedGerms

