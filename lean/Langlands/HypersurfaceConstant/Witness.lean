import Langlands.HypersurfaceConstant.Hodge
import Langlands.HypersurfaceConstant.WitnessCertificate
import Langlands.HypersurfaceConstant.Bounds

namespace Langlands.HypersurfaceConstant

open Finset
open scoped BigOperators

def witnessWeight (b : ℕ) : ℕ := 923 - 2 * b

def usedSlots (w : ℕ) : ℕ :=
  (nonsingletons.filter fun f => f.weights.contains w) |> sumCopies
where
  sumCopies (rows : List SupplierRow) : ℕ := (rows.map (·.copies)).sum

def residualCounts : List (ℕ × ℕ) :=
  witnessCoefficients.zipIdx |>.map fun (h, b) => (witnessWeight b, h - usedSlots (witnessWeight b))

def residualSingletons : List SupplierRow :=
  (residualCounts.filter fun row => row.2 != 0).map fun (w, m) =>
    ⟨[w], m, "singleton", 0, 1⟩

def witnessProfile : List SupplierRow := nonsingletons ++ residualSingletons

def exceptionalWeights : List ℕ := [1, 3, 5, 7, 9, 13]

def supportWellFormed (w : List ℕ) : Bool :=
  decide w.Nodup && w.all (fun i => decide (0 < i ∧ i ≤ 923 ∧ i % 2 = 1))

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem witness_nonsingletons :
    nonsingletons.length = 57 ∧ (nonsingletons.map (·.weights)).Nodup ∧
    nonsingletons.all (fun f => supportWellFormed f.weights &&
      decide (2 ≤ f.weights.length ∧ f.weights.length ≤ 6 ∧ 0 < f.copies ∧ 0 < f.count)) =
        true := by decide +kernel

theorem witness_bins_positive :
    witnessCoefficients.length = 462 ∧ witnessCoefficients.all (fun h => decide (0 < h)) = true :=
  by decide +kernel

theorem witness_exact_rank : 2 * witnessCoefficients.sum = primitiveRank 925 1874 :=
  by decide +kernel

theorem witness_ratio : ratio 925 1874 = 865800 / 937 := by norm_num [ratio]

theorem witness_residuals :
    residualSingletons.length = 456 ∧
    residualSingletons.all (fun f => !exceptionalWeights.contains (f.weights.headD 0)) = true :=
  by decide +kernel

theorem witness_no_overdraft :
    witnessCoefficients.zipIdx.all (fun (h, b) => decide (usedSlots (witnessWeight b) ≤ h)) =
      true := by decide +kernel

theorem witness_support_count : witnessProfile.length = 513 := by
  rw [witnessProfile, List.length_append, witness_nonsingletons.1, witness_residuals.1]

private def distinctSupports : List (List ℕ) → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinctSupports xs

private theorem distinctSupports_iff (xs : List (List ℕ)) :
    distinctSupports xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [distinctSupports]
  | cons x xs ih => simp [distinctSupports, ih, List.nodup_cons]

theorem witness_profile_distinct : (witnessProfile.map (·.weights)).Nodup := by
  apply (distinctSupports_iff _).mp
  decide +kernel

theorem witness_profile_maximum :
    (witnessProfile.map (fun f => f.weights.length)).foldl max 0 = 6 := by
  decide +kernel

theorem witness_profile_rank :
    2 * (witnessProfile.map (fun f => f.copies * f.weights.length)).sum =
      primitiveRank 925 1874 := by
  decide +kernel

theorem witness_slot_supply {h b : ℕ} (hb : (h, b) ∈ witnessCoefficients.zipIdx) :
    usedSlots (witnessWeight b) + (h - usedSlots (witnessWeight b)) = h := by
  have hle := (List.all_eq_true.mp witness_no_overdraft) _ hb
  exact Nat.add_sub_of_le (of_decide_eq_true hle)

private theorem coefficient_from_slice {start b : ℕ} (hstart : start ≤ b)
    (hb : b < start + 154) (hend : start + 154 ≤ 462)
    (verified : batchInclusion start 154 =
      ((witnessCoefficients.drop start).take 154).map (↑· : ℕ → ℤ)) :
    inclusionCoefficient 925 1873 (949 + 1874 * b) =
      (witnessCoefficients[b]'(by rw [witness_bins_positive.1]; omega) : ℤ) := by
  have hi : b - start < 154 := by omega
  have h := batchInclusion_get start 154 (b-start) hi hend
  simp only [Nat.add_sub_of_le hstart] at h
  have hb' : b < witnessCoefficients.length := by rw [witness_bins_positive.1]; omega
  have hv := congrArg (fun l : List ℤ => l[b - start]?) verified
  simp only [List.getElem?_map, List.getElem?_take_of_lt hi, List.getElem?_drop,
    Nat.add_sub_of_le hstart, List.getElem?_eq_getElem hb', Option.map_some] at hv
  have hl : b - start < (batchInclusion start 154).length := by rwa [batchInclusion_length]
  rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hv
  exact h.symm.trans hv

theorem witness_inclusion (b : ℕ) (hb : b < 462) :
    inclusionCoefficient 925 1873 (949 + 1874 * b) =
      (witnessCoefficients[b]'(by rwa [witness_bins_positive.1]) : ℤ) := by
  by_cases h₁ : b < 154
  · exact coefficient_from_slice (Nat.zero_le _) h₁ (by decide) witness_slice_first
  by_cases h₂ : b < 308
  · exact coefficient_from_slice (by omega) h₂ (by decide) witness_slice_second
  · exact coefficient_from_slice (by omega) hb (by decide) witness_slice_third

theorem witness_jacobian (b : ℕ) (hb : b < 462) :
    hodgeMultiplicity 925 1874 (witnessWeight b : ℤ) =
      (witnessCoefficients[b]'(by rwa [witness_bins_positive.1]) : ℤ) := by
  have hw : (witnessWeight b : ℤ) = 923 - 2 * (b : ℤ) := by
    unfold witnessWeight
    omega
  rw [hodgeMultiplicity, ite_eq_left]
  · have hidx : hodgeIndex 925 1874 (witnessWeight b : ℤ) = ↑(949 + 1874 * b : ℕ) := by
      rw [hodgeIndex, hw]
      omega
    rw [hidx, extendedCoeff, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast]
    rw [show (1874 : ℕ) - 1 = 1873 by decide,
      jacobian_as_inclusion 925 1873 (949 + 1874 * b) (by decide) (by decide)]
    exact witness_inclusion b hb
  · rw [hw, abs_le]
    omega

theorem witness_recurrence (a : ℤ → ℤ) (hnegative : ∀ k < 0, a k = 0) (hzero : a 0 = 1)
    (hstep : ∀ k > 0, k * a k = recurrenceRhs a 925 1873 k) (b : ℕ) (hb : b < 462) :
    a (949 + 1874 * (b : ℤ)) = (witnessCoefficients[b]'(by rwa [witness_bins_positive.1]) : ℤ) := by
  have h : a = extendedCoeff (jacobian 925 1873) :=
    recurrence_unique 925 1873 (by decide) hnegative (fun k hk => by
      rw [extendedCoeff, ite_eq_right (not_le.mpr hk)])
      (hzero.trans (jacobian_initial 925 1873 (by decide)).symm) hstep
      (fun k _ => jacobian_recurrence 925 1873 (by decide) (by decide) k)
  have hidx : (949 + 1874 * (b : ℤ)) = ↑(949 + 1874 * b : ℕ) := by push_cast; ring
  rw [h, hidx, extendedCoeff, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast,
    jacobian_as_inclusion 925 1873 _ (by decide) (by decide)]
  exact witness_inclusion b hb

theorem witness_all_multiplicities_positive (b : ℕ) (hb : b < 462) :
    0 < hodgeMultiplicity 925 1874 (witnessWeight b : ℤ) := by
  rw [witness_jacobian b hb]
  have hb' : b < witnessCoefficients.length := by rwa [witness_bins_positive.1]
  exact_mod_cast of_decide_eq_true
    (List.all_eq_true.mp witness_bins_positive.2 _ (List.getElem_mem hb'))

/-- If the sources supply actual cuspidals, choose one per row and use its indicated
multiplicity. The predicate can include all level, regularity and symplectic conditions. -/
theorem witness_choose_constituents {Cuspidal : Type*} (support : Cuspidal → List ℕ)
    (available : ∀ f ∈ witnessProfile, ∃ c : Cuspidal, support c = f.weights) :
    ∃ assign : (f : {f // f ∈ witnessProfile}) → Cuspidal,
      ∀ f, support (assign f) = f.val.weights := by
  classical
  exact ⟨fun f => Classical.choose (available f.val f.property),
    fun f => Classical.choose_spec (available f.val f.property)⟩

/-- The finite witness in Theorem D, with actual supplier availability as an input. -/
theorem theorem_D_witness {Cuspidal : Type*} (support : Cuspidal → List ℕ)
    (available : ∀ f ∈ witnessProfile, ∃ c : Cuspidal, support c = f.weights) :
    ∃ assign : (f : {f // f ∈ witnessProfile}) → Cuspidal,
      (∀ f, support (assign f) = f.val.weights) ∧
      (witnessProfile.map (·.weights)).Nodup ∧ witnessProfile.length = 513 ∧
      2 * (witnessProfile.map (fun f => f.copies * f.weights.length)).sum =
        primitiveRank 925 1874 ∧
      (∀ b < 462, 0 < hodgeMultiplicity 925 1874 (witnessWeight b : ℤ)) ∧
      ratio 925 1874 = 865800 / 937 := by
  obtain ⟨assign, h⟩ := witness_choose_constituents support available
  exact ⟨assign, h, witness_profile_distinct, witness_support_count, witness_profile_rank,
    witness_all_multiplicities_positive, witness_ratio⟩

end Langlands.HypersurfaceConstant
