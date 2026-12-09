import DleenMath.LatticeSkewness.HankelDilation

/-!
# Dilation preserves the exact least integral kernel norm
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- Extended infimum of the nonzero integral kernel norms; an empty kernel
has minimum infinity. -/
def hankelKernelMinimum (n : ℕ) (x : ℕ → ℤ) : ENNReal :=
  ⨅ v : {v : Fin n → ℤ // v ≠ 0 ∧ ∀ i : Fin n, ∑ j, x (i.val + j.val) * v j = 0},
    ENNReal.ofReal (integerL1 v.val : ℝ)

/-- A base kernel vector embeds in a single residue class, with exactly its
original integral norm. -/
theorem dilated_kernel_embed {d n : ℕ} (hd : 0 < d) (x : ℕ → ℤ)
    (v : Fin n → ℤ) (hv : ∀ i : Fin n, ∑ j, x (i.val + j.val) * v j = 0) (hv₀ : v ≠ 0) :
    ∃ z : Fin (d * n) → ℤ, z ≠ 0 ∧
      (∀ i, ∑ j, dilatedHankel d n x i j * z j = 0) ∧ integerL1 z = integerL1 v := by
  classical
  let r : Fin d := ⟨0, hd⟩
  let E := columnResidueEquiv d n
  let z : Fin (d * n) → ℤ := fun j => if (E.symm j).1 = r then v (E.symm j).2 else 0
  have hz (s : Fin d) (j : Fin n) : z (E (s, j)) = if s = r then v j else 0 := by
    simp only [z, Equiv.symm_apply_apply]
  refine ⟨z, ?_, ?_, ?_⟩
  · intro hzero
    apply hv₀
    funext j
    have he := congrFun hzero (E (r, j))
    simpa only [hz, ite_true, Pi.zero_apply] using he
  · apply (dilated_kernel_iff hd x z).mpr
    intro s i
    change (∑ j, x (i.val + j.val) * z (E (s, j))) = 0
    simp_rw [hz]
    by_cases hs : s = r
    · simpa only [hs, ite_true] using hv i
    · simp only [hs, ite_false, mul_zero, Finset.sum_const_zero]
  · unfold integerL1
    have heq : (∑ j, |z j|) = ∑ p : Fin d × Fin n, |z (E p)| :=
      (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
    rw [heq, Fintype.sum_prod_type]
    simp_rw [hz]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      simp [hs]
    · simp

/-- Every nonzero dilated vector has a nonzero base component of no greater norm. -/
theorem dilated_kernel_component {d n : ℕ} (hd : 0 < d) (x : ℕ → ℤ)
    (z : Fin (d * n) → ℤ) (hz : ∀ i, ∑ j, dilatedHankel d n x i j * z j = 0)
    (hz₀ : z ≠ 0) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ i : Fin n, ∑ j, x (i.val + j.val) * v j = 0) ∧
      integerL1 v ≤ integerL1 z := by
  classical
  let E := columnResidueEquiv d n
  have hex : ∃ r : Fin d, (fun j => z (E (r, j))) ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hz₀
    funext i
    have he := congrFun (hh (E.symm i).1) (E.symm i).2
    simpa only [E.apply_symm_apply, Pi.zero_apply] using he
  obtain ⟨r, hr⟩ := hex
  refine ⟨fun j => z (E (r, j)), hr, (dilated_kernel_iff hd x z).mp hz r, ?_⟩
  exact integerL1_subsample_le ⟨fun j => E (r, j), fun i j hij =>
    congrArg Prod.snd (E.injective hij)⟩ z

/-- The exact minimum is invariant under every positive residue-class dilation,
including the empty-kernel convention. -/
theorem dilated_kernel_minimum {d n : ℕ} (hd : 0 < d) (x : ℕ → ℤ) :
    hankelKernelMinimum (d * n) (dilateWord d x) = hankelKernelMinimum n x := by
  unfold hankelKernelMinimum
  apply le_antisymm
  · apply le_iInf
    intro v
    obtain ⟨z, hz₀, hz, hnorm⟩ := dilated_kernel_embed hd x v.val v.property.2 v.property.1
    exact (iInf_le _ ⟨z, hz₀, hz⟩).trans (by rw [hnorm])
  · apply le_iInf
    intro z
    obtain ⟨v, hv₀, hv, hnorm⟩ := dilated_kernel_component hd x z.val z.property.2 z.property.1
    exact (iInf_le _ ⟨v, hv₀, hv⟩).trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hnorm))

/-- The infimum is attained whenever there is a nonzero integral kernel vector. -/
theorem hankelKernelMinimum_attained {n : ℕ} (x : ℕ → ℤ)
    (hex : ∃ v : Fin n → ℤ, v ≠ 0 ∧ ∀ i : Fin n, ∑ j, x (i.val + j.val) * v j = 0) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ i : Fin n, ∑ j, x (i.val + j.val) * v j = 0) ∧
      hankelKernelMinimum n x = ENNReal.ofReal (integerL1 v : ℝ) := by
  classical
  have hnorm (v : Fin n → ℤ) : 0 ≤ integerL1 v := by
    unfold integerL1
    exact Finset.sum_nonneg (fun i _ => abs_nonneg (v i))
  let P : ℕ → Prop := fun m => ∃ v : Fin n → ℤ, v ≠ 0 ∧
    (∀ i : Fin n, ∑ j, x (i.val + j.val) * v j = 0) ∧ integerL1 v = m
  have hP : ∃ m, P m := by
    obtain ⟨v, hv₀, hv⟩ := hex
    exact ⟨(integerL1 v).toNat, v, hv₀, hv, (Int.toNat_of_nonneg (hnorm v)).symm⟩
  have hspec := Nat.find_spec hP
  generalize hm : Nat.find hP = m at hspec
  obtain ⟨v, hv₀, hv, hvm⟩ := hspec
  refine ⟨v, hv₀, hv, ?_⟩
  unfold hankelKernelMinimum
  apply le_antisymm
  · exact iInf_le (fun z : {z : Fin n → ℤ // z ≠ 0 ∧
        ∀ i : Fin n, ∑ j, x (i.val + j.val) * z j = 0} =>
        ENNReal.ofReal (integerL1 z.val : ℝ)) ⟨v, hv₀, hv⟩
  · apply le_iInf
    intro z
    have hzm : P (integerL1 z.val).toNat :=
      ⟨z.val, z.property.1, z.property.2, (Int.toNat_of_nonneg (hnorm z.val)).symm⟩
    have hle : m ≤ (integerL1 z.val).toNat := by
      rw [← hm]
      exact Nat.find_min' hP hzm
    apply ENNReal.ofReal_le_ofReal
    have hleZ : integerL1 v ≤ integerL1 z.val := by
      rw [hvm, ← Int.toNat_of_nonneg (hnorm z.val)]
      exact_mod_cast hle
    exact_mod_cast hleZ
end

end DleenMath.LatticeSkewness
