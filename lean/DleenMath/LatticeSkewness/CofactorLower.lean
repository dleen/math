import DleenMath.LatticeSkewness.BlockSelection

/-!
# The unconditional cofactor lower bound
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- The lower bound, with the denominator expressed using an integer power. -/
def cofactorLower (ℓ : ℕ) : ℝ :=
  (2 : ℝ) ^ ℓ / Real.sqrt ((ℓ + 2 : ℝ) * (ℓ + 1 : ℝ) ^ (ℓ + 1))

theorem cofactorLower_pos (ℓ : ℕ) : 0 < cofactorLower ℓ := by
  unfold cofactorLower
  positivity

/-- Equality with the real-power normalization printed in Lemma 2.1. -/
theorem cofactorLower_eq (ℓ : ℕ) : cofactorLower ℓ =
    (2 : ℝ) ^ ℓ / (Real.sqrt (ℓ + 2) * (ℓ + 1 : ℝ) ^ ((ℓ + 1 : ℝ) / 2)) := by
  have hpow : Real.sqrt ((ℓ + 1 : ℝ) ^ (ℓ + 1)) =
      (ℓ + 1 : ℝ) ^ ((ℓ + 1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [cofactorLower, Real.sqrt_mul (by positivity), hpow]

private theorem two_mul_pow_le_succ_pow {n : ℕ} (hn : 0 < n) :
    2 * (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := one_add_mul_le_pow (a := (n : ℝ)⁻¹)
    (by have := inv_nonneg.mpr hn'.le; linarith) n
  rw [mul_inv_cancel₀ hn'.ne'] at h
  have heq : 1 + (n : ℝ)⁻¹ = ((n : ℝ) + 1) / n := by field_simp
  rw [heq, div_pow] at h
  norm_num only [one_add_one_eq_two] at h
  exact (le_div_iff₀ (pow_pos hn' n)).mp h

private def cofactorNormSq (k : ℕ) : ℝ :=
  ((k + 2 : ℝ) * (k + 1 : ℝ) ^ (k + 1)) / (4 : ℝ) ^ k

private theorem cofactorNormSq_monotone : Monotone cofactorNormSq := by
  apply monotone_nat_of_le_succ
  intro k
  have hp := two_mul_pow_le_succ_pow (Nat.succ_pos k)
  simp only [Nat.cast_succ] at hp
  rw [show (k + 1 + 1 : ℝ) = k + 2 by ring] at hp
  change 2 * (k + 1 : ℝ) ^ (k + 1) ≤ (k + 2 : ℝ) ^ (k + 1) at hp
  have hbase : 4 * (k + 2 : ℝ) * (k + 1 : ℝ) ^ (k + 1) ≤
      (k + 3 : ℝ) * (k + 2 : ℝ) ^ (k + 2) := by
    have hpos : (0 : ℝ) ≤ (k + 2) * (k + 1) ^ (k + 1) := by positivity
    have hpow : (k + 2 : ℝ) ^ (k + 2) = (k + 2 : ℝ) ^ (k + 1) * (k + 2) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    rw [hpow]
    calc
      _ = 4 * ((k + 2 : ℝ) * (k + 1) ^ (k + 1)) := by ring
      _ ≤ ((k + 3 : ℝ) * 2) * ((k + 2) * (k + 1) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right (by nlinarith : (4 : ℝ) ≤ (k + 3) * 2) hpos
      _ = ((k + 3 : ℝ) * (k + 2)) * (2 * (k + 1) ^ (k + 1)) := by ring
      _ ≤ ((k + 3 : ℝ) * (k + 2)) * (k + 2) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  simp only [cofactorNormSq, Nat.cast_add, Nat.cast_one]
  have heq₁ : (k + 1 + 2 : ℝ) = k + 3 := by ring
  have heq₂ : (k + 1 + 1 : ℝ) = k + 2 := by ring
  rw [heq₁, heq₂, show k + 1 + 1 = k + 2 by omega, pow_succ (4 : ℝ)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hbase (by positivity : (0 : ℝ) ≤ 4 ^ k)
  nlinarith

/-- The cofactor bound decreases with the number of binary rows. -/
theorem cofactorLower_antitone : Antitone cofactorLower := by
  intro i j hij
  have h := Real.sqrt_le_sqrt (cofactorNormSq_monotone hij)
  have hs (k : ℕ) : Real.sqrt (cofactorNormSq k) =
      Real.sqrt ((k + 2 : ℝ) * (k + 1 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ k := by
    rw [cofactorNormSq, Real.sqrt_div (by positivity)]
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
      norm_num
    rw [h4, Real.sqrt_sq (by positivity)]
  rw [hs i, hs j] at h
  have hpos : (0 : ℝ) <
      Real.sqrt ((i + 2 : ℝ) * (i + 1 : ℝ) ^ (i + 1)) / (2 : ℝ) ^ i := by positivity
  simpa only [cofactorLower, one_div_div] using one_div_le_one_div_of_le hpos h

/-- The bound for an independent binary row family, on any number of starts. -/
theorem independent_rows_dist_lower {k N : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin N) ℤ)
    (hB : LinearIndependent ℝ (fun i => intVector (B i)))
    (hfirst : ∀ u, B 0 u = 1) (hbits : ∀ i u, B i u = 0 ∨ B i u = 1)
    (z : Fin N → ℤ) (hz : intVector z ∉ integerRowSpace B)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ integerRowSpace B) :
    cofactorLower k ≤ dist (intVector z) v := by
  obtain ⟨e, he⟩ := exists_augmented_nonsingular_block B hB z hz
  have hbound := cofactor_infEDist_lower (B.submatrix id e)
    (fun u => hfirst (e u)) (fun i u => hbits i (e u)) (z ∘ e) he
  have hrestrict := restrictCoordinates_mem_rowSpace B e hv
  have hd := hbound.trans (Metric.infEDist_le_edist_of_mem hrestrict)
  rw [edist_dist] at hd
  have hd' : cofactorLower k ≤
      dist (restrictCoordinates e (intVector z)) (restrictCoordinates e v) := by
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hd
  exact hd'.trans (dist_restrictCoordinates_le e _ _)

/-- The unconditional cofactor estimate for any binary matrix with a constant
row. Neither full rank nor a nonsingular block is an input hypothesis. -/
theorem binary_rowSpace_infEDist_lower {ℓ N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin (ℓ + 1)) (Fin N) ℤ)
    (hfirst : ∀ u, A 0 u = 1) (hbits : ∀ i u, A i u = 0 ∨ A i u = 1)
    (z : Fin N → ℤ) (hz : intVector z ∉ integerRowSpace A) :
    ENNReal.ofReal (cofactorLower ℓ) ≤ Metric.infEDist (intVector z) (integerRowSpace A : Set _) := by
  have hzero : intVector (A 0) ≠ 0 := by
    intro h
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v ⟨0, hN⟩) h
    simp [intVector, hfirst] at hval
  obtain ⟨k, hk, r, hr0, hli, hspan⟩ := exists_row_basis_with_first A hzero
  rw [Metric.le_infEDist]
  intro v hv
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h := independent_rows_dist_lower (A.submatrix r id) hli
    (fun u => by simpa [Matrix.submatrix_apply, hr0] using hfirst u)
    (fun i u => hbits (r i) u) z (by rwa [hspan]) (by rwa [hspan])
  exact (cofactorLower_antitone hk).trans h

/-- The integer augmented window matrix used in the manuscript. -/
def augmentedWindowMatrix (w : ℕ → Bool) (ℓ N : ℕ) :
    Matrix (Fin (ℓ + 1)) (Fin N) ℤ :=
  Matrix.of (Fin.cons (fun _ => (1 : ℤ))
    (fun i : Fin ℓ => fun u : Fin N => if w (u.val + i.val) then 1 else 0))

/-- The explicit affine-evaluation definition agrees with the augmented row span. -/
theorem windowSpace_eq_integerRowSpace (w : ℕ → Bool) (ℓ N : ℕ) :
    windowSpace w ℓ N = integerRowSpace (augmentedWindowMatrix w ℓ N) := by
  classical
  let A := augmentedWindowMatrix w ℓ N
  have hsum (a : Fin ℓ → ℝ) (u : Fin N) :
      (∑ i ∈ window w ℓ u.val, a i) =
        ∑ i : Fin ℓ, a i * (if w (u.val + i.val) then (1 : ℝ) else 0) := by
    simp [window, Finset.sum_filter]
  apply le_antisymm
  · rintro v ⟨c, a, hv⟩
    have hrow (i : Fin (ℓ + 1)) : intVector (A i) ∈ integerRowSpace A :=
      Submodule.subset_span ⟨i, rfl⟩
    have heq : v = c • intVector (A 0) + ∑ i : Fin ℓ, a i • intVector (A i.succ) := by
      ext u
      rw [hv, hsum]
      simp [A, augmentedWindowMatrix, intVector, Fin.cons, Fin.cases]
    rw [heq]
    exact (integerRowSpace A).add_mem ((integerRowSpace A).smul_mem c (hrow 0))
      (Submodule.sum_mem _ fun i _ => (integerRowSpace A).smul_mem (a i) (hrow i.succ))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨1, 0, by intro u; simp [augmentedWindowMatrix, intVector, Fin.cons]⟩
    · refine ⟨0, Pi.single j 1, fun u => ?_⟩
      simp [augmentedWindowMatrix, intVector, Fin.cons, window]

/-- Lemma 2.1, with no rank or nonsingular-block assumption. -/
theorem cofactor_lower_bound (w : ℕ → Bool) {ℓ N : ℕ} (hN : ℓ + 2 ≤ N) :
    ENNReal.ofReal (cofactorLower ℓ) ≤ delta w ℓ N := by
  unfold delta
  refine le_iInf fun z => ?_
  rcases z with ⟨z, hz⟩
  change ENNReal.ofReal (cofactorLower ℓ) ≤
    Metric.infEDist (intVector z) (windowSpace w ℓ N : Set _)
  rw [windowSpace_eq_integerRowSpace]
  apply binary_rowSpace_infEDist_lower (by omega) (augmentedWindowMatrix w ℓ N)
  · intro u
    rfl
  · intro i u
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inr rfl
    · change (if w (u.val + j.val) then (1 : ℤ) else 0) = 0 ∨
        (if w (u.val + j.val) then (1 : ℤ) else 0) = 1
      split <;> simp_all
  · simpa only [windowSpace_eq_integerRowSpace] using hz

/-- The lower bound is uniform over all input words. -/
theorem extremalDistance_lower_bound {ℓ N : ℕ} (hN : ℓ + 2 ≤ N) :
    ENNReal.ofReal (cofactorLower ℓ) ≤ extremalDistance ℓ N :=
  le_iInf fun w => cofactor_lower_bound w hN

theorem distinctExtremalDistance_lower_bound {ℓ N : ℕ} (hN : ℓ + 2 ≤ N) :
    ENNReal.ofReal (cofactorLower ℓ) ≤ distinctExtremalDistance ℓ N :=
  le_iInf fun w => cofactor_lower_bound w.val hN

/-- The integer distance infimum is strictly positive, with positive infinity allowed. -/
theorem delta_pos (w : ℕ → Bool) {ℓ N : ℕ} (hN : ℓ + 2 ≤ N) : 0 < delta w ℓ N :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (cofactorLower_pos ℓ)) (cofactor_lower_bound w hN)

end

end DleenMath.LatticeSkewness
