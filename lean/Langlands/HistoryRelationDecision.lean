import Langlands.HistoryFirstCollision
import Langlands.HistoryRelationHeight
import Langlands.HistoryOrbitHorizon

/-!
# Finite decision of a proposed history relation

Here `P` is a polynomial in the history variable whose coefficients are
polynomials in the series variable. The bound pays for the degree of the
coefficients only. A nonzero polynomial of coefficient degree at most `h`
cannot vanish unless a positive orbit has its *first* collision within
`floor(log₂(4h))` departures. At that collision ordinary polynomial
divisibility is necessary and sufficient.
-/

open scoped Polynomial LaurentSeries RatFunc
namespace Langlands.History

/-- The monic bivariate polynomial determined by a finite head and return. -/
noncomputable def collisionPolynomial (n t p : ℕ) : Polynomial (Polynomial F₂) :=
  Polynomial.X ^ (2^p) + Polynomial.X + Polynomial.C (eventualRhs shortcut n t p)

/-- Lift the polynomial coefficients in z to the actual rational base field. -/
noncomputable def overBase (P : Polynomial (Polynomial F₂)) : Polynomial Base :=
  P.map (algebraMap (Polynomial F₂) Base)

private theorem collisionPolynomial_monic {n t p : ℕ} (hp : 0 < p) :
    (collisionPolynomial n t p).Monic := by
  dsimp only [collisionPolynomial]
  rw [add_assoc]
  apply Polynomial.monic_X_pow_add
  have hlt : (Polynomial.X + Polynomial.C (eventualRhs shortcut n t p)).degree <
      (Polynomial.X ^ (2^p) : Polynomial (Polynomial F₂)).degree := by
    apply Polynomial.degree_lt_degree
    simpa using (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne')
  simpa using hlt

/-- This tests any nonzero proposed polynomial, independently of its history
degree and without advance knowledge of whether the orbit ever repeats. -/
theorem relation_iff_bounded_first_collision (n : ℕ) (hn : 0 < n)
    (P : Polynomial (Polynomial F₂)) (h : ℕ) (hP : P ≠ 0)
    (hheight : ∀ i, (P.coeff i).natDegree ≤ h) :
    Polynomial.aeval (laurentHistory shortcut n) (overBase P) = 0 ↔
      ∃ t p : ℕ, t+p ≤ (4*h).log2 ∧ FirstCollision shortcut n t p ∧
        collisionPolynomial n t p ∣ P := by
  have hmap (t p : ℕ) : overBase (collisionPolynomial n t p) =
      Polynomial.X ^ (2^p) + Polynomial.X + Polynomial.C (eventualRhs shortcut n t p : Base) := by
    simp [overBase, collisionPolynomial, RatFunc.coePolynomial_eq_algebraMap]
  constructor
  · intro he
    have hnon : overBase P ≠ 0 :=
      (Polynomial.map_ne_zero_iff (RatFunc.algebraMap_injective F₂)).mpr hP
    obtain ⟨t,p,hc⟩ := exists_firstCollision
      ((actual_history_algebraic_iff n hn).mp ⟨overBase P,hnon,he⟩)
    have hmin := minpoly_eq_eventual n t p hn hc.pos hc.returns hc.leastLag
    have hdvd := minpoly.dvd Base (laurentHistory shortcut n) he
    rw [hmin] at hdvd
    have hb := relation_coefficient_height_bound P (eventualRhs shortcut n t p) (2^p) h
      (one_lt_pow₀ (by decide) hc.pos.ne') hP hheight hdvd
    have hor := first_repeat_horizon_le_four_natDegree n t p hn hc.pos hc.returns hc.distinct
    have hpow : 2^(t+p) ≤ 4*h := hor.trans (Nat.mul_le_mul_left 4 hb)
    have hfour : 4*h ≠ 0 := Nat.ne_of_gt ((Nat.pow_pos (by decide : 0 < 2)).trans_le hpow)
    refine ⟨t,p,(Nat.le_log2 hfour).mpr hpow,hc,?_⟩
    apply (Polynomial.map_dvd_map _ (RatFunc.algebraMap_injective F₂)
      (collisionPolynomial_monic hc.pos)).mp
    change overBase (collisionPolynomial n t p) ∣ overBase P
    rwa [hmap]
  · rintro ⟨t,p,_,hc,g,hg⟩
    have hmin := minpoly_eq_eventual n t p hn hc.pos hc.returns hc.leastLag
    have hm : overBase (collisionPolynomial n t p) = minpoly Base (laurentHistory shortcut n) :=
      (hmap t p).trans hmin.symm
    rw [hg, show overBase (collisionPolynomial n t p * g) =
      overBase (collisionPolynomial n t p) * overBase g by simp [overBase], map_mul, hm,
      minpoly.aeval, zero_mul]

/-- Number of shortcut departures needed for the finite test; it does not
bound the cost of arithmetic on the input polynomial. -/
def relationHorizon (n h : ℕ) : ℕ :=
  if h = 0 then 0 else if n = 1 then 2 else (2*h).log2

/-- The sharper, source-sensitive finite test used by the executable companion. -/
theorem relation_iff_sharp_first_collision (n : ℕ) (hn : 0 < n)
    (P : Polynomial (Polynomial F₂)) (h : ℕ) (hP : P ≠ 0)
    (hheight : ∀ i, (P.coeff i).natDegree ≤ h) :
    Polynomial.aeval (laurentHistory shortcut n) (overBase P) = 0 ↔
      ∃ t p : ℕ, t+p ≤ relationHorizon n h ∧ FirstCollision shortcut n t p ∧
        collisionPolynomial n t p ∣ P := by
  rw [relation_iff_bounded_first_collision n hn P h hP hheight]
  constructor
  · rintro ⟨t,p,ht,hc,hdvd⟩
    refine ⟨t,p,?_,hc,hdvd⟩
    have hh : h ≠ 0 := by
      rintro rfl
      simp at ht
      have := hc.pos
      omega
    rw [relationHorizon, if_neg hh]
    split_ifs with hunit
    · subst n
      by_contra! hl
      have heq : (shortcut^[0]) 1 = (shortcut^[2]) 1 := shortcut_unit_cycle.symm
      have hbad := hc.distinct (show 0 ∈ Set.Iio (t+p) from by change 0<t+p; omega)
        (show 2 ∈ Set.Iio (t+p) from by change 2<t+p; omega) heq
      omega
    · have hm := map_dvd (Polynomial.mapRingHom (algebraMap (Polynomial F₂) Base)) hdvd
      have hb := relation_coefficient_height_bound P (eventualRhs shortcut n t p) (2^p) h
        (one_lt_pow₀ (by decide) hc.pos.ne') hP hheight (by simpa [collisionPolynomial] using hm)
      exact (Nat.le_log2 (by omega : 2*h ≠ 0)).mpr
        ((first_repeat_horizon_le_two_natDegree n t p (by omega) hc.pos hc.returns hc.distinct).trans
          (Nat.mul_le_mul_left 2 hb))
  · rintro ⟨t,p,ht,hc,hdvd⟩
    refine ⟨t,p,ht.trans ?_,hc,hdvd⟩
    unfold relationHorizon
    split_ifs with hh hu
    · omega
    · apply (Nat.le_log2 (by omega : 4*h ≠ 0)).mpr
      change 4 ≤ 4*h; omega
    · exact (Nat.le_log2 (by omega : 4*h ≠ 0)).mpr
        ((Nat.log2_self_le (by omega : 2*h ≠ 0)).trans (by omega))

end Langlands.History
