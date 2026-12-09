import DleenMath.LatticeSkewness.ZeroInterlace

/-!
# Residue-class dilation of a Hankel word

Reversing the column residue classes gives disjoint copies of the base
Hankel matrix. The kernel equivalence makes both nullity and norm explicit.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

def hankelMatrix {R : Type*} (n : ℕ) (x : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => x (i.val + j.val)

def dilateWord {R : Type*} [Zero R] (d : ℕ) (x : ℕ → R) (k : ℕ) : R :=
  if k % d = d - 1 then x (k / d) else 0

def dilatedHankel {R : Type*} [Zero R] (d n : ℕ) (x : ℕ → R) : Matrix (Fin (d * n)) (Fin (d * n)) R :=
  hankelMatrix (d * n) (dilateWord d x)

def residueEquiv (d n : ℕ) : Fin d × Fin n ≃ Fin (d * n) :=
  (Equiv.prodComm (Fin d) (Fin n)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm n d)))

def columnResidueEquiv (d n : ℕ) : Fin d × Fin n ≃ Fin (d * n) :=
  (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))).trans (residueEquiv d n)

theorem residueEquiv_val (d n : ℕ) (r : Fin d) (j : Fin n) :
    (residueEquiv d n (r, j)).val = d * j.val + r.val := by
  change r.val + d * j.val = d * j.val + r.val
  omega

theorem columnResidueEquiv_val (d n : ℕ) (r : Fin d) (j : Fin n) :
    (columnResidueEquiv d n (r, j)).val = d * j.val + (d - 1 - r.val) := by
  change (Fin.rev r).val + d * j.val = d * j.val + (d - 1 - r.val)
  rw [Fin.val_rev]
  omega

private theorem residue_sum_last {d : ℕ} (hd : 0 < d) (r s : Fin d) :
    (r.val + (d - 1 - s.val)) % d = d - 1 ↔ r = s := by
  by_cases hrs : r.val ≤ s.val
  · rw [Nat.mod_eq_of_lt (by omega : r.val + (d - 1 - s.val) < d)]
    constructor
    · intro h; apply Fin.ext; omega
    · intro h; have := congrArg Fin.val h; omega
  · rw [Nat.mod_eq_sub_mod (by omega : d ≤ r.val + (d - 1 - s.val)),
      Nat.mod_eq_of_lt (by omega : r.val + (d - 1 - s.val) - d < d)]
    constructor
    · intro h; omega
    · intro h; have := congrArg Fin.val h; omega

theorem dilatedHankel_block_entry {R : Type*} [Zero R] {d n : ℕ} (hd : 0 < d)
    (x : ℕ → R) (r s : Fin d) (i j : Fin n) :
    dilatedHankel d n x (residueEquiv d n (r, i)) (columnResidueEquiv d n (s, j)) =
      if r = s then x (i.val + j.val) else 0 := by
  unfold dilatedHankel hankelMatrix dilateWord
  rw [residueEquiv_val, columnResidueEquiv_val]
  have hsum : d * i.val + r.val + (d * j.val + (d - 1 - s.val)) =
      d * (i.val + j.val) + (r.val + (d - 1 - s.val)) := by ring
  rw [hsum, Nat.mul_add_mod_self_left]
  by_cases hrs : r = s
  · subst s
    have hmod := (residue_sum_last hd r r).mpr rfl
    simp only [ite_eq_left hmod, ite_true]
    have hres : r.val + (d - 1 - r.val) = d - 1 := by omega
    rw [hres, Nat.add_comm (d * (i.val + j.val)), Nat.add_mul_div_left _ _ hd,
      Nat.div_eq_of_lt (by omega : d - 1 < d), zero_add]
  · have hmod : (r.val + (d - 1 - s.val)) % d ≠ d - 1 :=
      fun h => hrs ((residue_sum_last hd r s).mp h)
    simp only [ite_eq_right hmod, ite_eq_right hrs]

theorem dilated_mul_row {R : Type*} [CommRing R] {d n : ℕ} (hd : 0 < d)
    (x : ℕ → R) (z : Fin (d * n) → R) (r : Fin d) (i : Fin n) :
    (∑ j, dilatedHankel d n x (residueEquiv d n (r, i)) j * z j) =
      ∑ k : Fin n, x (i.val + k.val) * z (columnResidueEquiv d n (r, k)) := by
  classical
  calc
    _ = ∑ q : Fin d × Fin n, dilatedHankel d n x (residueEquiv d n (r, i))
        (columnResidueEquiv d n q) * z (columnResidueEquiv d n q) :=
      (Fintype.sum_equiv (columnResidueEquiv d n) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp only [dilatedHankel_block_entry hd, ite_true]
      · intro s _ hsr
        simp only [dilatedHankel_block_entry hd, ite_eq_right hsr.symm, zero_mul, Finset.sum_const_zero]
      · simp

theorem dilated_kernel_iff {R : Type*} [CommRing R] {d n : ℕ} (hd : 0 < d)
    (x : ℕ → R) (z : Fin (d * n) → R) :
    (∀ i, ∑ j, dilatedHankel d n x i j * z j = 0) ↔
      ∀ r : Fin d, ∀ i : Fin n, ∑ k : Fin n,
        x (i.val + k.val) * z (columnResidueEquiv d n (r, k)) = 0 := by
  constructor
  · intro hz r i
    rw [← dilated_mul_row hd]
    exact hz _
  · intro hz j
    let q := (residueEquiv d n).symm j
    have h := hz q.1 q.2
    rw [← dilated_mul_row hd] at h
    have heq : residueEquiv d n (q.1, q.2) = j := (residueEquiv d n).apply_symm_apply j
    rwa [heq] at h

def dilatedKernelEquiv {d n : ℕ} (hd : 0 < d) (x : ℕ → ℚ) :
    (dilatedHankel d n x).mulVecLin.ker ≃ₗ[ℚ] (Fin d → (hankelMatrix n x).mulVecLin.ker) where
  toFun z r := ⟨fun j => z.val (columnResidueEquiv d n (r, j)), by
    funext i
    exact (dilated_kernel_iff hd x z.val).mp (fun j => congrFun z.property j) r i⟩
  invFun z := ⟨fun j => (z ((columnResidueEquiv d n).symm j).1).val
    ((columnResidueEquiv d n).symm j).2, by
      funext i
      apply (dilated_kernel_iff hd x _).mpr ?_ i
      intro r j
      have h := congrFun (z r).property j
      change (∑ k : Fin n, x (j.val + k.val) * (z r).val k) = 0 at h
      simpa only [Equiv.symm_apply_apply] using h⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    exact congrArg z.val ((columnResidueEquiv d n).apply_symm_apply i)
  right_inv z := by
    funext r
    apply Subtype.ext
    funext j
    simp only [Equiv.symm_apply_apply]
  map_add' z w := by funext r; apply Subtype.ext; funext j; rfl
  map_smul' a z := by funext r; apply Subtype.ext; funext j; rfl

theorem dilated_nullity {d n : ℕ} (hd : 0 < d) (x : ℕ → ℚ) :
    Module.finrank ℚ (dilatedHankel d n x).mulVecLin.ker =
      d * Module.finrank ℚ (hankelMatrix n x).mulVecLin.ker := by
  simpa [Module.finrank_pi_fintype, nsmul_eq_mul] using (dilatedKernelEquiv (n := n) hd x).finrank_eq

theorem integerL1_subsample_le {n N : ℕ} (e : Fin n ↪ Fin N) (z : Fin N → ℤ) :
    integerL1 (fun j => z (e j)) ≤ integerL1 z := by
  unfold integerL1
  calc
    _ = ∑ j ∈ Finset.univ.map e, |z j| := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => abs_nonneg _)

theorem dilated_kernel_lower {d n : ℕ} (hd : 0 < d) (x : ℕ → ℤ) (M : ℤ)
    (hbase : ∀ v : Fin n → ℤ, (∀ i : Fin n, ∑ j, x (i.val + j.val) * v j = 0) → v ≠ 0 → M ≤ integerL1 v)
    (z : Fin (d * n) → ℤ)
    (hz : ∀ i, ∑ j, dilatedHankel d n x i j * z j = 0) (hz₀ : z ≠ 0) : M ≤ integerL1 z := by
  classical
  have hcomponent := (dilated_kernel_iff hd x z).mp hz
  have hex : ∃ r : Fin d, (fun j : Fin n => z (columnResidueEquiv d n (r, j))) ≠ 0 := by
    by_contra h
    push Not at h
    apply hz₀
    funext i
    let q := (columnResidueEquiv d n).symm i
    have hv := congrFun (h q.1) q.2
    have heq : columnResidueEquiv d n (q.1, q.2) = i := (columnResidueEquiv d n).apply_symm_apply i
    simpa only [heq, Pi.zero_apply] using hv
  obtain ⟨r, hr⟩ := hex
  let e : Fin n ↪ Fin (d * n) := ⟨fun j => columnResidueEquiv d n (r, j), by
    intro i j hij
    exact congrArg Prod.snd ((columnResidueEquiv d n).injective hij)⟩
  exact (hbase _ (hcomponent r) hr).trans (integerL1_subsample_le e z)

end

end DleenMath.LatticeSkewness
