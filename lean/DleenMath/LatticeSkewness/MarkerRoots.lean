import DleenMath.LatticeSkewness.MarkerPolynomial

/-!
# Simplicity of the marker roots

Distinct coprime selector moduli give disjoint new root classes. In particular
the marker polynomial has no repeated complex roots.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

private def markerGeom (n d : ℕ) : Polynomial ℂ :=
  ((geometricPolynomial n).comp (Polynomial.X ^ d)).map (Int.castRingHom ℂ)

private theorem markerGeom_eq (n d : ℕ) :
    markerGeom n d = ∑ i ∈ Finset.range n, (Polynomial.X ^ d : Polynomial ℂ) ^ i := by
  simp [markerGeom, geometricPolynomial, Polynomial.sum_comp, Polynomial.map_sum]

private theorem markerGeom_eval {n d : ℕ} (hn : 0 < n) (U : ℂ) :
    (markerGeom n d).eval U = 0 ↔ U ^ (d * n) = 1 ∧ U ^ d ≠ 1 := by
  rw [markerGeom_eq]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  exact (complex_geometricSum_zero_iff hn (U ^ d)).trans (by rw [← pow_mul])

private theorem markerGeom_separable {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (markerGeom n d).Separable := by
  have hmul : markerGeom n d * (Polynomial.X ^ d - 1) = (Polynomial.X : Polynomial ℂ) ^ (d * n) - 1 := by
    rw [markerGeom_eq, geom_sum_mul, ← pow_mul]
  have hs := Polynomial.separable_X_pow_sub_C (1 : ℂ)
    (Nat.cast_ne_zero.mpr (Nat.mul_pos hd hn).ne' : ((d * n : ℕ) : ℂ) ≠ 0) one_ne_zero
  apply hs.of_dvd
  exact ⟨Polynomial.X ^ d - 1, hmul.symm⟩

private theorem markerGeom_coprime_base {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) :
    IsCoprime (markerGeom n d) (markerGeom q (d * n)) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro U
  by_contra hz
  push Not at hz
  have h₀ := (markerGeom_eval hn U).mp (by simpa using hz.1)
  have h₁ := (markerGeom_eval hq U).mp (by simpa using hz.2)
  exact h₁.2 h₀.1

private theorem markerGeom_coprime {p q d : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p.Coprime q) : IsCoprime (markerGeom p d) (markerGeom q d) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro U
  by_contra hz
  push Not at hz
  have h₀ := (markerGeom_eval hp U).mp (by simpa using hz.1)
  have h₁ := (markerGeom_eval hq U).mp (by simpa using hz.2)
  have hpow₀ : (U ^ d) ^ p = 1 := by rw [← pow_mul]; exact h₀.1
  have hpow₁ : (U ^ d) ^ q = 1 := by rw [← pow_mul]; exact h₁.1
  have ho : orderOf (U ^ d) ∣ 1 := by
    simpa only [hpq.gcd_eq_one] using Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one hpow₀) (orderOf_dvd_of_pow_eq_one hpow₁)
  exact h₀.2 (orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho))

/-- Every root of the actual integer marker polynomial has multiplicity one
in the complex numbers. Pairwise coprimality covers the distinct-prime case. -/
theorem markerPolynomial_separable {a H : ℕ} (ha : 0 < a) (hH : 0 < H)
    (q : Fin H → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) :
    ((markerPolynomial a H q).map (Int.castRingHom ℂ)).Separable := by
  have heq : (markerPolynomial a H q).map (Int.castRingHom ℂ) =
      markerGeom H (4 * a) * ∏ i, markerGeom (q i) (4 * a * H) := by
    simp only [markerPolynomial, Polynomial.map_mul, Polynomial.map_prod, markerGeom]
  rw [heq]
  apply (markerGeom_separable hH (by positivity : 0 < 4 * a)).mul
  · apply Polynomial.separable_prod
    · intro i j hij
      exact markerGeom_coprime (hq i) (hq j) (hcop hij)
    · intro i
      exact markerGeom_separable (hq i) (by positivity)
  · exact IsCoprime.prod_right fun i _ => markerGeom_coprime_base hH (hq i)

/-- The marker contributes exactly `e` distinct complex roots. -/
theorem markerPolynomial_roots_card {a H : ℕ} (ha : 0 < a) (hH : 0 < H)
    (q : Fin H → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) :
    (((markerPolynomial a H q).map (Int.castRingHom ℂ)).roots.toFinset).card =
      markerDegree a H q := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (markerPolynomial_separable ha hH q hq hcop)),
    IsAlgClosed.card_roots_map_eq_natDegree_of_isUnit_leadingCoeff _
      (by rw [(markerPolynomial_monic ha hH q hq).leadingCoeff]; exact isUnit_one),
    markerPolynomial_natDegree ha hH q hq]

end

end DleenMath.LatticeSkewness
