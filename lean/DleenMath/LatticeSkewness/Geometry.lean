import DleenMath.LatticeSkewness.Basic

/-!
# Integral separating relations and the projection estimate

The Cauchy--Schwarz step of Lemma 2.1 and the affine short-vector step of
Lemma 3.1, with the separating relation and filtered impulse supplied explicitly.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators InnerProductSpace

noncomputable section

variable {κ : Type*} [Fintype κ]

/-- Inner products of integral coordinate arrays are the integral dot products. -/
theorem inner_intVector (c z : κ → ℤ) :
    ⟪intVector c, intVector z⟫_ℝ = (∑ u, c u * z u : ℤ) := by
  simp [PiLp.inner_apply, intVector, mul_comm]

private theorem one_le_abs_intCast {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
  exact_mod_cast Int.le_abs_of_dvd hk (one_dvd k)

/-- The separating relation estimate, before the Hadamard bound on its cofactors. -/
theorem integer_separator_dist_lower (V : Submodule ℝ (EuclideanSpace ℝ κ))
    (c z : κ → ℤ) (hc : intVector c ∈ V.orthogonal)
    (hcz : (∑ u, c u * z u : ℤ) ≠ 0) {v : EuclideanSpace ℝ κ} (hv : v ∈ V) :
    1 ≤ ‖intVector c‖ * dist (intVector z) v := by
  have hint := one_le_abs_intCast hcz
  have hinner : ⟪intVector c, intVector z - v⟫_ℝ = (∑ u, c u * z u : ℤ) := by
    rw [inner_sub_right, inner_intVector]
    have ho : ⟪intVector c, v⟫_ℝ = 0 := by
      exact Submodule.inner_left_of_mem_orthogonal hv hc
    rw [ho, sub_zero]
  have h := abs_real_inner_le_norm (intVector c) (intVector z - v)
  rw [hinner, ← dist_eq_norm] at h
  exact hint.trans h

/-- Any explicit upper bound on a separating relation gives a distance lower bound. -/
theorem integer_separator_infEDist_lower (V : Submodule ℝ (EuclideanSpace ℝ κ))
    (c z : κ → ℤ) (hc : intVector c ∈ V.orthogonal)
    (hcz : (∑ u, c u * z u : ℤ) ≠ 0) {B : ℝ} (hB : 0 < B)
    (hbound : ‖intVector c‖ ≤ B) :
    ENNReal.ofReal (1 / B) ≤ Metric.infEDist (intVector z) (V : Set _) := by
  rw [Metric.le_infEDist]
  intro v hv
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hB).mpr
  have h := integer_separator_dist_lower V c z hc hcz hv
  have h' := mul_le_mul_of_nonneg_right hbound (dist_nonneg (x := intVector z) (y := v))
  nlinarith

/-- An impulse of size `1/M` in an affine row combination produces an integer
point outside the row space at distance at most `1/M`. -/
theorem short_integer_point_of_impulse (V : Submodule ℝ (EuclideanSpace ℝ κ))
    (e : EuclideanSpace ℝ κ) (he : e ∉ V) (hnorm : ‖e‖ = 1)
    (M : ℝ) (hM : 0 < M) (z : κ → ℤ)
    {v : EuclideanSpace ℝ κ} (hv : v ∈ V)
    (himpulse : intVector z - v = M⁻¹ • e) :
    intVector z ∉ V ∧
      Metric.infEDist (intVector z) (V : Set _) ≤ ENNReal.ofReal (1 / M) := by
  constructor
  · intro hz
    have hmem : M⁻¹ • e ∈ V := himpulse ▸ V.sub_mem hz hv
    exact he ((Submodule.smul_mem_iff V (inv_ne_zero hM.ne')).mp hmem)
  · apply (Metric.infEDist_le_edist_of_mem hv).trans
    rw [edist_dist, dist_eq_norm, himpulse, norm_smul, hnorm, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr hM.le), one_div]

/-- The corresponding upper bound in the manuscript's extremal-distance definition. -/
theorem delta_le_of_impulse {w : ℕ → Bool} {ℓ N : ℕ}
    (e : EuclideanSpace ℝ (Fin N)) (he : e ∉ windowSpace w ℓ N) (hnorm : ‖e‖ = 1)
    (M : ℝ) (hM : 0 < M) (z : Fin N → ℤ)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ windowSpace w ℓ N)
    (himpulse : intVector z - v = M⁻¹ • e) :
    delta w ℓ N ≤ ENNReal.ofReal (1 / M) := by
  obtain ⟨hz, hdist⟩ := short_integer_point_of_impulse (windowSpace w ℓ N)
    e he hnorm M hM z hv himpulse
  have hmin : delta w ℓ N ≤
      Metric.infEDist (intVector z) (windowSpace w ℓ N : Set _) := by
    unfold delta
    exact iInf_le (fun a : {z : Fin N → ℤ // intVector z ∉ windowSpace w ℓ N} =>
      Metric.infEDist (intVector a.val)
        ((windowSpace w ℓ N).carrier : Set (EuclideanSpace ℝ (Fin N)))) ⟨z, hz⟩
  exact hmin.trans hdist

end

end DleenMath.LatticeSkewness
