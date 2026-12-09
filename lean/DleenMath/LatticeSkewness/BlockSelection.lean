import DleenMath.LatticeSkewness.Cofactors

/-!
# Selecting nonsingular blocks without a full-rank assumption

Linear-algebraic selection steps for Lemma 2.1.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators InnerProductSpace

noncomputable section

/-- Independent rows have a square nonsingular block on distinct columns. -/
theorem exists_nonsingular_column_block {r N : ℕ}
    (B : Matrix (Fin r) (Fin N) ℝ) (hB : LinearIndependent ℝ B.row) :
    ∃ e : Fin r ↪ Fin N, (B.submatrix id e).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ B.col
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hfull : Submodule.span ℝ (Set.range B.col) = ⊤ := by
    rw [← B.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr hB.mulVec_surjective
  let b : Module.Basis κ ℝ (Fin r → ℝ) := Module.Basis.mk hli (by rw [hspan, hfull])
  have hcard : Fintype.card κ = r := by
    have h := Module.finrank_eq_card_basis b
    simpa using h.symm
  let e : Fin r ≃ κ := Fintype.equivOfCardEq (by simp [hcard])
  let f : Fin r ↪ Fin N := ⟨a ∘ e, ha.comp e.injective⟩
  refine ⟨f, ?_⟩
  have hcol : LinearIndependent ℝ (B.submatrix id f).col := by
    have heq : (B.submatrix id f).col = (B.col ∘ a) ∘ e := by ext i j; rfl
    rw [heq]
    exact hli.comp e e.injective
  exact Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_col hcol)

/-- A row basis can retain a specified nonzero first row, even when the
original row family is dependent. Its size never exceeds the original size. -/
theorem exists_row_basis_with_first {ℓ N : ℕ}
    (A : Matrix (Fin (ℓ + 1)) (Fin N) ℤ) (hzero : intVector (A 0) ≠ 0) :
    ∃ k ≤ ℓ, ∃ r : Fin (k + 1) ↪ Fin (ℓ + 1), r 0 = 0 ∧
      LinearIndependent ℝ (fun i => intVector (A (r i))) ∧
      integerRowSpace (A.submatrix r id) = integerRowSpace A := by
  classical
  let row := fun i : Fin (ℓ + 1) => intVector (A i)
  have hsingle : LinearIndepOn ℝ row {0} := by
    simpa only [linearIndepOn_singleton_iff] using hzero
  obtain ⟨s, _, hs0, hsp, hli⟩ :=
    exists_linearIndepOn_extension hsingle (Set.subset_univ {0})
  have h0 : (0 : Fin (ℓ + 1)) ∈ s := hs0 (by simp)
  let : Nonempty s := ⟨⟨0, h0⟩⟩
  let k := Fintype.card s - 1
  have hk : k + 1 = Fintype.card s := Nat.sub_one_add_one_eq_of_pos Fintype.card_pos
  let e : Fin (k + 1) ≃ s := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hk)
  let E : Fin (k + 1) ≃ s := e.trans (Equiv.swap (e 0) ⟨0, h0⟩)
  let r : Fin (k + 1) ↪ Fin (ℓ + 1) :=
    ⟨fun i => (E i).val, Subtype.val_injective.comp E.injective⟩
  have hr0 : r 0 = 0 := by simp [r, E]
  have hcard := Fintype.card_le_of_injective r r.injective
  simp only [Fintype.card_fin] at hcard
  have hkle : k ≤ ℓ := by omega
  refine ⟨k, hkle, r, hr0, ?_, ?_⟩
  · exact hli.linearIndependent.comp E E.injective
  · have hrange : Set.range (fun i => row (r i)) = row '' s := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨r i, (E i).property, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨E.symm ⟨j, hj⟩, ?_⟩
        simp [r]
    change Submodule.span ℝ (Set.range (fun i => row (r i))) =
      Submodule.span ℝ (Set.range row)
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨r i, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [hrange]
      exact hsp ⟨i, Set.mem_univ i, rfl⟩

/-- Adjoining any integer vector outside the row span admits a nonsingular
square block on distinct starts. -/
theorem exists_augmented_nonsingular_block {k N : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin N) ℤ)
    (hB : LinearIndependent ℝ (fun i => intVector (B i)))
    (z : Fin N → ℤ) (hz : intVector z ∉ integerRowSpace B) :
    ∃ e : Fin (k + 2) ↪ Fin N,
      (Matrix.of (Fin.cons (z ∘ e) (B.submatrix id e))).det ≠ 0 := by
  let C : Matrix (Fin (k + 2)) (Fin N) ℝ :=
    (Matrix.of (Fin.cons z B)).map (Int.castRingHom ℝ)
  have hE : LinearIndependent ℝ
      (Fin.cons (intVector z) (fun i => intVector (B i))) :=
    linearIndependent_finCons.mpr ⟨hB, hz⟩
  let E := WithLp.linearEquiv 2 ℝ (Fin N → ℝ)
  have hC : LinearIndependent ℝ C.row := by
    have h := hE.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
    have heq : E.toLinearMap ∘ Fin.cons (intVector z) (fun i => intVector (B i)) = C.row := by
      ext i u
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    rwa [heq] at h
  obtain ⟨e, he⟩ := exists_nonsingular_column_block C hC
  refine ⟨e, fun hzero => he ?_⟩
  have hmap : (Matrix.of (Fin.cons (z ∘ e) (B.submatrix id e))).map (Int.castRingHom ℝ) =
      C.submatrix id e := by
    ext i u
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  have h := (Int.castRingHom ℝ).map_det (Matrix.of (Fin.cons (z ∘ e) (B.submatrix id e)))
  change ((Matrix.of (Fin.cons (z ∘ e) (B.submatrix id e))).det : ℝ) =
    ((Matrix.of (Fin.cons (z ∘ e) (B.submatrix id e))).map (Int.castRingHom ℝ)).det at h
  rw [hmap, hzero, Int.cast_zero] at h
  exact h.symm

/-- Restricting to selected coordinates is a linear map. -/
def restrictCoordinates {r N : ℕ} (e : Fin r ↪ Fin N) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun x := WithLp.toLp 2 (fun i => x (e i))
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

/-- Discarding coordinates cannot increase the Euclidean norm. -/
theorem norm_restrictCoordinates_le {r N : ℕ} (e : Fin r ↪ Fin N)
    (x : EuclideanSpace ℝ (Fin N)) : ‖restrictCoordinates e x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change (∑ i : Fin r, (x (e i)) ^ 2) ≤ ∑ j : Fin N, (x j) ^ 2
  calc
    _ = ∑ j ∈ Finset.univ.map e, (x j) ^ 2 := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => sq_nonneg _)

/-- The same contraction for distances. -/
theorem dist_restrictCoordinates_le {r N : ℕ} (e : Fin r ↪ Fin N)
    (x y : EuclideanSpace ℝ (Fin N)) :
    dist (restrictCoordinates e x) (restrictCoordinates e y) ≤ dist x y := by
  simpa only [dist_eq_norm, ← map_sub] using norm_restrictCoordinates_le e (x - y)

/-- Row-span membership survives restriction to selected starts. -/
theorem restrictCoordinates_mem_rowSpace {k N r : ℕ}
    (A : Matrix (Fin k) (Fin N) ℤ) (e : Fin r ↪ Fin N)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ integerRowSpace A) :
    restrictCoordinates e v ∈ integerRowSpace (A.submatrix id e) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero =>
    rw [map_zero]
    exact (integerRowSpace (A.submatrix id e)).zero_mem
  | add v w _ _ hv hw =>
    simpa only [map_add] using (integerRowSpace (A.submatrix id e)).add_mem hv hw
  | smul a v _ hv =>
    simpa only [map_smul] using (integerRowSpace (A.submatrix id e)).smul_mem a hv

end

end DleenMath.LatticeSkewness
