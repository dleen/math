import DleenMath.LatticeSkewness.Basic

/-!
# The face argument for the full cube

The discrete second-difference characterization used in Proposition 1.3.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators InnerProductSpace

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Alternating sum on a two-dimensional cube face. -/
def face (f : Finset ι → ℝ) (S : Finset ι) (i j : ι) : ℝ :=
  f (insert i (insert j S)) - f (insert i S) - f (insert j S) + f S

/-- Zero second differences make a coordinate increment independent of the base. -/
theorem increment_eq_of_face_zero (f : Finset ι → ℝ)
    (hf : ∀ S i j, i ≠ j → i ∉ S → j ∉ S → face f S i j = 0)
    (S : Finset ι) (i : ι) (hi : i ∉ S) :
    f (insert i S) - f S = f {i} - f ∅ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have hparts : i ≠ j ∧ i ∉ S := by simpa only [Finset.mem_insert, not_or] using hi
    have hij := hparts.1
    have hiS := hparts.2
    have h := hf S i j hij hiS hj
    dsimp [face] at h
    have := ih hiS
    linarith

/-- The affine characterization asserted in the proof of Proposition 1.3. -/
theorem affine_of_face_zero (f : Finset ι → ℝ)
    (hf : ∀ S i j, i ≠ j → i ∉ S → j ∉ S → face f S i j = 0) :
    ∀ S, f S = f ∅ + ∑ i ∈ S, (f {i} - f ∅) := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    have := increment_eq_of_face_zero f hf S i hi
    linarith

section Euclidean

variable [Fintype ι]

private theorem four_coordinate_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : EuclideanSpace ℝ κ) (a b c d : κ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    |v a - v b - v c + v d| ≤ 2 * ‖v‖ := by
  let q : EuclideanSpace ℝ κ := EuclideanSpace.single a 1 -
    EuclideanSpace.single b 1 - EuclideanSpace.single c 1 + EuclideanSpace.single d 1
  have hq : ⟪q, q⟫_ℝ = 4 := by
    simp only [q, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      EuclideanSpace.inner_single_left, PiLp.single_apply]
    norm_num [
      hab, hac, had, hbc, hbd, hcd, Ne.symm hab, Ne.symm hac, Ne.symm had,
      Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  have hnorm : ‖q‖ = 2 := by
    rw [real_inner_self_eq_norm_sq] at hq
    nlinarith [norm_nonneg q]
  have h := abs_real_inner_le_norm q v
  rw [hnorm] at h
  simpa [q, inner_add_left, inner_sub_left, EuclideanSpace.inner_single_left] using h

/-- A face functional has Euclidean operator norm at most two. -/
theorem face_abs_le (v : EuclideanSpace ℝ (Finset ι)) (S : Finset ι) (i j : ι)
    (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    |face v S i j| ≤ 2 * ‖v‖ := by
  apply four_coordinate_bound
  all_goals
    intro h
    have h₁ := congrArg (fun s : Finset ι => i ∈ s) h
    have h₂ := congrArg (fun s : Finset ι => j ∈ s) h
    simp [hi, hj, hij, Ne.symm hij] at h₁ h₂

/-- Affine arrays annihilate every face relation. -/
theorem face_eq_zero_of_mem_affineSpace
    {v : EuclideanSpace ℝ (Finset ι)} (hv : v ∈ affineSpace id)
    (S : Finset ι) (i j : ι) (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    face v S i j = 0 := by
  obtain ⟨c, a, hv⟩ := hv
  simp [face, hv, Finset.sum_insert, hi, hj, hij]
  ring

/-- Every nonaffine integer array has a nonzero integral face relation. -/
theorem exists_nonzero_face (z : Finset ι → ℤ)
    (hz : intVector z ∉ affineSpace id) :
    ∃ S i j, i ≠ j ∧ i ∉ S ∧ j ∉ S ∧ face (intVector z) S i j ≠ 0 := by
  by_contra h
  push Not at h
  apply hz
  exact ⟨_, _, affine_of_face_zero (intVector z) h⟩

/-- The quantitative face estimate in Proposition 1.3, for any real affine array. -/
theorem cube_dist_ge_half (z : Finset ι → ℤ)
    (hz : intVector z ∉ affineSpace id)
    {v : EuclideanSpace ℝ (Finset ι)} (hv : v ∈ affineSpace id) :
    (1 : ℝ) / 2 ≤ dist (intVector z) v := by
  obtain ⟨S, i, j, hij, hi, hj, hface⟩ := exists_nonzero_face z hz
  let k : ℤ := z (insert i (insert j S)) - z (insert i S) - z (insert j S) + z S
  have hkcast : (k : ℝ) = face (intVector z) S i j := by
    simp [k, face, intVector]
  have hk : k ≠ 0 := by
    intro h
    apply hface
    rw [← hkcast, h, Int.cast_zero]
  have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast Int.le_abs_of_dvd hk (one_dvd k)
  have hf := face_eq_zero_of_mem_affineSpace hv S i j hij hi hj
  have heq : face (intVector z - v) S i j = (k : ℝ) := by
    simp only [face, PiLp.sub_apply] at *
    linarith
  have hb := face_abs_le (intVector z - v) S i j hij hi hj
  rw [heq] at hb
  rw [dist_eq_norm]
  linarith

/-- Distance to the entire affine subspace is at least one half. -/
theorem cube_infEDist_ge_half (z : Finset ι → ℤ)
    (hz : intVector z ∉ affineSpace id) :
    ENNReal.ofReal ((1 : ℝ) / 2) ≤
      Metric.infEDist (intVector z)
        (affineSpace (id : Finset ι → Finset ι) : Set _) := by
  rw [Metric.le_infEDist]
  intro v hv
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (cube_dist_ge_half z hz hv)

end Euclidean

section Reindex

variable [Fintype ι] {κ : Type*} [Fintype κ]

/-- The cube bound is invariant under any enumeration of its vertices. -/
theorem affineSpace_dist_ge_half (x : κ → Finset ι) (hx : Function.Bijective x)
    (z : κ → ℤ) (hz : intVector z ∉ affineSpace x)
    {v : EuclideanSpace ℝ κ} (hv : v ∈ affineSpace x) :
    (1 : ℝ) / 2 ≤ dist (intVector z) v := by
  let e := Equiv.ofBijective x hx
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let z' : Finset ι → ℤ := fun S => z (e.symm S)
  have hzE : intVector z' = E (intVector z) := rfl
  have hz' : intVector z' ∉ affineSpace id := by
    rintro ⟨c, a, ha⟩
    apply hz
    refine ⟨c, a, fun u => ?_⟩
    have h := ha (e u)
    change (z (e.symm (e u)) : ℝ) = c + ∑ i ∈ e u, a i at h
    change (z u : ℝ) = c + ∑ i ∈ e u, a i
    simpa only [e.symm_apply_apply] using h
  have hv' : E v ∈ affineSpace id := by
    obtain ⟨c, a, ha⟩ := hv
    refine ⟨c, a, fun S => ?_⟩
    change v (e.symm S) = c + ∑ i ∈ S, a i
    rw [ha]
    change c + ∑ i ∈ e (e.symm S), a i = _
    rw [e.apply_symm_apply]
  have h := cube_dist_ge_half z' hz' hv'
  rwa [hzE, E.dist_map] at h

end Reindex

/-- The distance assertion of Proposition 1.3 for every distinct-window word. -/
theorem fullCube_delta_ge_half {w : ℕ → Bool} {ℓ : ℕ}
    (hw : DistinctWindows w ℓ (2 ^ ℓ)) :
    ENNReal.ofReal ((1 : ℝ) / 2) ≤ delta w ℓ (2 ^ ℓ) := by
  let x : Fin (2 ^ ℓ) → Finset (Fin ℓ) := fun u => window w ℓ u.val
  have hx : Function.Bijective x :=
    (Fintype.bijective_iff_injective_and_card x).mpr ⟨hw, by simp⟩
  rw [delta]
  refine le_iInf fun z => ?_
  rw [Metric.le_infEDist]
  intro v hv
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (affineSpace_dist_ge_half x hx z.val z.property hv)

/-- The full-cube lower bound for `D_dist` in Proposition 1.3. -/
theorem fullCube_distinctExtremalDistance_ge_half (ℓ : ℕ) :
    ENNReal.ofReal ((1 : ℝ) / 2) ≤ distinctExtremalDistance ℓ (2 ^ ℓ) := by
  exact le_iInf fun w => fullCube_delta_ge_half w.property

end

end DleenMath.LatticeSkewness
