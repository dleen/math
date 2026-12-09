import DleenMath.LatticeSkewness.CompositeGauss

/-!
# The selector marker polynomial

The exact degree, constant term, monicity, and root classes of the polynomial
`K` in Section 6. These facts do not assert Fourier noncancellation.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

theorem geometricPolynomial_monic {n : ℕ} (hn : 0 < n) : (geometricPolynomial n).Monic :=
  Polynomial.monic_geom_sum_X hn.ne'

theorem geometricPolynomial_coeff_zero {n : ℕ} (hn : 0 < n) :
    (geometricPolynomial n).coeff 0 = 1 := by
  simp [geometricPolynomial, Polynomial.coeff_X_pow, hn.ne']

theorem geometricPolynomial_natDegree {n : ℕ} (hn : 0 < n) :
    (geometricPolynomial n).natDegree = n - 1 := by
  apply le_antisymm
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    simp only [Polynomial.natDegree_X_pow]
    have hi' := Finset.mem_range.mp hi
    omega
  · apply Polynomial.le_natDegree_of_ne_zero
    have hcoeff : (geometricPolynomial n).coeff (n - 1) = 1 := by
      simp [geometricPolynomial, Polynomial.coeff_X_pow,
        show n - 1 < n by omega]
    rw [hcoeff]
    norm_num

/-- The marker annihilator from Section 6. -/
def markerPolynomial (a H : ℕ) (q : Fin H → ℕ) : Polynomial ℤ :=
  (geometricPolynomial H).comp (Polynomial.X ^ (4 * a)) *
    ∏ i, (geometricPolynomial (q i)).comp (Polynomial.X ^ (4 * a * H))

/-- Exact row cost of the selector marker. -/
def markerDegree (a H : ℕ) (q : Fin H → ℕ) : ℕ :=
  4 * a * (H - 1) + 4 * a * H * ∑ i, (q i - 1)

theorem markerPolynomial_monic {a H : ℕ} (ha : 0 < a) (hH : 0 < H)
    (q : Fin H → ℕ) (hq : ∀ i, 0 < q i) : (markerPolynomial a H q).Monic := by
  apply Polynomial.Monic.mul
  · exact (geometricPolynomial_monic hH).comp (Polynomial.monic_X_pow _) (by simp; omega)
  · exact Polynomial.monic_prod_of_monic _ _ (fun i _ =>
      (geometricPolynomial_monic (hq i)).comp (Polynomial.monic_X_pow _) (by simp only [Polynomial.natDegree_X_pow]; exact Nat.ne_of_gt (by positivity)))

theorem markerPolynomial_natDegree {a H : ℕ} (ha : 0 < a) (hH : 0 < H)
    (q : Fin H → ℕ) (hq : ∀ i, 0 < q i) :
    (markerPolynomial a H q).natDegree = markerDegree a H q := by
  have hmono (i : Fin H) : ((geometricPolynomial (q i)).comp
      (Polynomial.X ^ (4 * a * H))).Monic :=
    (geometricPolynomial_monic (hq i)).comp (Polynomial.monic_X_pow _) (by simp only [Polynomial.natDegree_X_pow]; exact Nat.ne_of_gt (by positivity))
  rw [markerPolynomial, Polynomial.natDegree_mul
    ((geometricPolynomial_monic hH).comp (Polynomial.monic_X_pow _) (by simp; omega)).ne_zero
    (Polynomial.monic_prod_of_monic _ _ (fun i _ => hmono i)).ne_zero,
    Polynomial.natDegree_comp, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hmono i)]
  simp only [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, geometricPolynomial_natDegree hH]
  simp_rw [geometricPolynomial_natDegree (hq _)]
  simp only [markerDegree, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

private theorem geometricPolynomial_eval_zero {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ((geometricPolynomial n).comp (Polynomial.X ^ d)).eval 0 = 1 := by
  rw [Polynomial.eval_comp]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, zero_pow hd.ne']
  rw [← Polynomial.coeff_zero_eq_eval_zero, geometricPolynomial_coeff_zero hn]

theorem markerPolynomial_coeff_zero {a H : ℕ} (ha : 0 < a) (hH : 0 < H)
    (q : Fin H → ℕ) (hq : ∀ i, 0 < q i) : (markerPolynomial a H q).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, markerPolynomial, Polynomial.eval_mul,
    geometricPolynomial_eval_zero hH (by positivity), Polynomial.eval_prod]
  simp only [geometricPolynomial_eval_zero (hq _) (by positivity : 0 < 4 * a * H),
    Finset.prod_const_one, one_mul]

/-- A geometric sum vanishes exactly at the nontrivial roots of the given order. -/
theorem complex_geometricSum_zero_iff {n : ℕ} (hn : 0 < n) (U : ℂ) :
    geometricSum n U = 0 ↔ U ^ n = 1 ∧ U ≠ 1 := by
  have hgeom : geometricSum n U * (U - 1) = U ^ n - 1 := geom_sum_mul U n
  constructor
  · intro hz
    constructor
    · rw [hz, zero_mul] at hgeom
      linear_combination -hgeom
    · intro hU
      subst U
      simp only [geometricSum, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hz
      exact (Nat.cast_ne_zero.mpr hn.ne' : (n : ℂ) ≠ 0) hz
  · rintro ⟨hpow, hne⟩
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

/-- The two disjoint root classes introduced by the marker annihilator. -/
theorem markerPolynomial_roots {a H : ℕ} (hH : 0 < H)
    (q : Fin H → ℕ) (hq : ∀ i, 0 < q i) (U : ℂ) :
    Polynomial.aeval U (markerPolynomial a H q) = 0 ↔
      (U ^ (4 * a * H) = 1 ∧ U ^ (4 * a) ≠ 1) ∨
      ∃ i, U ^ (4 * a * H * q i) = 1 ∧ U ^ (4 * a * H) ≠ 1 := by
  have heval (n d : ℕ) : Polynomial.aeval U ((geometricPolynomial n).comp (Polynomial.X ^ d)) =
      geometricSum n (U ^ d) := by
    simp [geometricPolynomial, geometricSum]
  rw [markerPolynomial, map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff]
  simp only [heval, complex_geometricSum_zero_iff hH,
    complex_geometricSum_zero_iff (hq _), ← pow_mul, Finset.mem_univ, true_and]

/-- The roots are exactly the union of marker-period roots outside the
`4a`-th roots, as described in the manuscript. -/
theorem markerPolynomial_roots_union {a H : ℕ} (hH : 0 < H)
    (q : Fin H → ℕ) (hq : ∀ i, 0 < q i) (U : ℂ) :
    Polynomial.aeval U (markerPolynomial a H q) = 0 ↔
      ∃ i, U ^ (4 * a * H * q i) = 1 ∧ U ^ (4 * a) ≠ 1 := by
  rw [markerPolynomial_roots hH q hq]
  constructor
  · rintro (⟨hp, hn⟩ | ⟨i, hp, hn⟩)
    · exact ⟨⟨0, hH⟩, by rw [pow_mul, hp, one_pow], hn⟩
    · refine ⟨i, hp, ?_⟩
      intro he
      apply hn
      rw [pow_mul, he, one_pow]
  · rintro ⟨i, hp, hn⟩
    by_cases he : U ^ (4 * a * H) = 1
    · exact Or.inl ⟨he, hn⟩
    · exact Or.inr ⟨i, hp, he⟩

/-- Multiplying by `K` has exactly the claimed annihilator row cost. -/
theorem marked_annihilator {a H n : ℕ} (ha : 0 < a) (hH : 0 < H) (hn : 0 < n)
    (q : Fin H → ℕ) (hq : ∀ i, 0 < q i) :
    ((geometricPolynomial n) * markerPolynomial a H q).Monic ∧
      ((geometricPolynomial n) * markerPolynomial a H q).coeff 0 = 1 ∧
      ((geometricPolynomial n) * markerPolynomial a H q).natDegree =
        n + markerDegree a H q - 1 := by
  have hJ := geometricPolynomial_monic hn
  have hK := markerPolynomial_monic ha hH q hq
  refine ⟨hJ.mul hK, ?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero, geometricPolynomial_coeff_zero hn,
      markerPolynomial_coeff_zero ha hH q hq, one_mul]
  · rw [Polynomial.natDegree_mul hJ.ne_zero hK.ne_zero,
      geometricPolynomial_natDegree hn, markerPolynomial_natDegree ha hH q hq]
    omega

/-- The marked filter retains constant coefficient one and the necessary
one-row degree gap below its annihilator. -/
theorem marked_filter_degree {a H n : ℕ} (ha : 0 < a) (hH : 0 < H) (hn : 2 ≤ n)
    (q : Fin H → ℕ) (hq : ∀ i, 0 < q i) (F : Polynomial ℤ)
    (hF₀ : F.coeff 0 = 1) (hF : F.natDegree ≤ n - 2) :
    (F * markerPolynomial a H q).coeff 0 = 1 ∧
      (F * markerPolynomial a H q).natDegree ≤ n + markerDegree a H q - 2 := by
  constructor
  · rw [Polynomial.mul_coeff_zero, hF₀, markerPolynomial_coeff_zero ha hH q hq, one_mul]
  · have hd : (F * markerPolynomial a H q).natDegree ≤ F.natDegree +
        (markerPolynomial a H q).natDegree := Polynomial.natDegree_mul_le
    rw [markerPolynomial_natDegree ha hH q hq] at hd
    omega

end

end DleenMath.LatticeSkewness
