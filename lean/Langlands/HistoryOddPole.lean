import Langlands.HistoryLattice
import Langlands.HistoryDetector

/-!
# Odd poles of finite histories avoiding the unit state

Removing the dyadic clocks changes a head polynomial by an Artin--Schreier
coboundary. If the observed segment avoids `1`, adding `X` to its reduced
odd-vertex polynomial leaves coefficient `1` equal to one and every even
coefficient zero. Its degree is therefore positive and odd, which excludes a
rational Artin--Schreier root. No primitivity or periodicity is needed.
-/

open scoped Polynomial RatFunc

namespace Langlands.History

open Langlands.HistoryLattice

/-- The odd-vertex polynomial before the Frobenius clocks are attached. -/
noncomputable def oddVertexPolynomial (f : ℕ → ℕ) (n p : ℕ) : F₂[X] :=
  ∑ j ∈ Finset.range p,
    if Odd ((f^[j]) n) then Polynomial.X ^ ((f^[j]) n) else 0

theorem coe_oddVertexPolynomial (f : ℕ → ℕ) (n p : ℕ) :
    (oddVertexPolynomial f n p : Series) = oddVertexSeries f n p := by
  classical
  apply PowerSeries.ext
  intro k
  simp only [oddVertexPolynomial, Polynomial.coeff_coe, Polynomial.finsetSum_coeff,
    oddVertexSeries, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- The finite correction removes all original dyadic clocks already over the
polynomial ring. -/
theorem oddVertexCorrectionPolynomial_equation (f : ℕ → ℕ) (n p : ℕ) :
    oddVertexCorrectionPolynomial f n p ^ 2 + oddVertexCorrectionPolynomial f n p =
      headPolynomial f n p + oddVertexPolynomial f n p := by
  apply Polynomial.coe_injective F₂
  simp only [Polynomial.coe_add, Polynomial.coe_pow,
    coe_oddVertexCorrectionPolynomial, coe_headPolynomial, coe_oddVertexPolynomial]
  exact wp_oddVertexCorrection f n p

/-- Every even coefficient of the reduced odd-vertex polynomial vanishes. -/
theorem coeff_oddVertexPolynomial_even (f : ℕ → ℕ) (n p k : ℕ) (hk : Even k) :
    (oddVertexPolynomial f n p).coeff k = 0 := by
  classical
  simp only [oddVertexPolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with hj
  · have hne : ((f^[j]) n) ≠ k := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hj) hk
    simp [Polynomial.coeff_X_pow, Ne.symm hne]
  · simp

/-- Avoiding the state `1` preserves the additional coefficient of `X`. -/
theorem coeff_oddVertexPolynomial_one_of_avoids_one (f : ℕ → ℕ) (n p : ℕ)
    (havoid : ∀ j < p, (f^[j]) n ≠ 1) :
    (oddVertexPolynomial f n p + Polynomial.X).coeff 1 = 1 := by
  classical
  have hz : (oddVertexPolynomial f n p).coeff 1 = 0 := by
    simp only [oddVertexPolynomial, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    split_ifs
    · simp [Polynomial.coeff_X_pow, Ne.symm (havoid j (Finset.mem_range.mp hj))]
    · simp
  simp [hz]

/-- The added `X` guarantees a nonzero reduced polynomial of odd degree,
even when some repeated vertices cancel. -/
theorem odd_natDegree_oddVertexPolynomial_add_X (f : ℕ → ℕ) (n p : ℕ)
    (havoid : ∀ j < p, (f^[j]) n ≠ 1) :
    Odd (oddVertexPolynomial f n p + Polynomial.X).natDegree := by
  let Q := oddVertexPolynomial f n p + Polynomial.X
  have hQ : Q ≠ 0 := by
    intro hz
    have hc := coeff_oddVertexPolynomial_one_of_avoids_one f n p havoid
    change Q.coeff 1 = 1 at hc
    simp [hz] at hc
  apply Nat.not_even_iff_odd.mp
  intro he
  have hne : Q.natDegree ≠ 1 := by
    intro h
    rw [h] at he
    norm_num at he
  have hz : Q.coeff Q.natDegree = 0 := by
    dsimp only [Q]
    rw [Polynomial.coeff_add, coeff_oddVertexPolynomial_even f n p _ he,
      Polynomial.coeff_X_of_ne_one hne, zero_add]
  exact Polynomial.leadingCoeff_ne_zero.mpr hQ hz

/-- A polynomial with odd degree cannot be a rational Artin--Schreier
coboundary. The degree-at-infinity argument works over every field. -/
theorem no_rational_odd_degree_root {K : Type*} [Field K] (Q : K[X])
    (hodd : Odd Q.natDegree) (b : RatFunc K) :
    b ^ 2 + b ≠ (Q : RatFunc K) := by
  intro h
  have hQ : Q ≠ 0 := by
    intro hz
    simp [hz] at hodd
  have hq : (Q : RatFunc K) ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  have hb : b ≠ 0 := by
    intro hz
    apply hq
    simpa [hz] using h.symm
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hsum : b ^ 2 + b ≠ 0 := h ▸ hq
  have hdeg : (b ^ 2).intDegree = b.intDegree + b.intDegree := by
    rw [pow_two, RatFunc.intDegree_mul hb hb]
  have hfirst := RatFunc.intDegree_add_le hsum
  rw [h, RatFunc.coePolynomial_eq_algebraMap, RatFunc.intDegree_polynomial, hdeg] at hfirst
  obtain ⟨t, ht⟩ := hodd
  have ht' : (Q.natDegree : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
  have hpos : 0 < b.intDegree := by
    by_contra hnonpos
    have hmax : max (b.intDegree + b.intDegree) b.intDegree ≤ 0 := by
      apply max_le <;> omega
    omega
  have heq : (Q : RatFunc K) + (-b) = b ^ 2 := by rw [← h]; ring
  have hdiff : (Q : RatFunc K) + (-b) ≠ 0 := heq ▸ hb2
  have hsecond := RatFunc.intDegree_add_le hdiff
  rw [heq, hdeg, RatFunc.coePolynomial_eq_algebraMap, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_neg] at hsecond
  omega

/-- A finite history segment avoiding `1` differs from `X` by a nontrivial
Artin--Schreier class in the rational base. -/
theorem headPolynomial_add_X_not_wp (f : ℕ → ℕ) (n p : ℕ)
    (havoid : ∀ j < p, (f^[j]) n ≠ 1) :
    ¬ ∃ b : Base, (headPolynomial f n p : Base) + RatFunc.X = b ^ 2 + b := by
  rintro ⟨b, hb⟩
  let c : Base := (oddVertexCorrectionPolynomial f n p : Base)
  have hc : c ^ 2 + c =
      (headPolynomial f n p : Base) + (oddVertexPolynomial f n p : Base) := by
    simpa only [map_add, map_pow, ← RatFunc.coePolynomial_eq_algebraMap] using
      congrArg (algebraMap F₂[X] Base) (oddVertexCorrectionPolynomial_equation f n p)
  apply no_rational_odd_degree_root (oddVertexPolynomial f n p + Polynomial.X)
    (odd_natDegree_oddVertexPolynomial_add_X f n p havoid) (b + c)
  rw [CharTwo.add_sq]
  calc
    b ^ 2 + c ^ 2 + (b + c) = (b ^ 2 + b) + (c ^ 2 + c) := by abel
    _ = ((headPolynomial f n p : Base) + RatFunc.X) +
        ((headPolynomial f n p : Base) + (oddVertexPolynomial f n p : Base)) := by
          rw [← hb, hc]
    _ = ((headPolynomial f n p : Base) + (headPolynomial f n p : Base)) +
        ((oddVertexPolynomial f n p : Base) + RatFunc.X) := by abel
    _ = ((oddVertexPolynomial f n p + Polynomial.X : F₂[X]) : Base) := by
      rw [CharTwo.add_self_eq_zero, zero_add]
      simp

/-- In particular, every finite head of a nonunit shortcut orbit has the
required rational obstruction; cycle and minimal-period hypotheses are unnecessary. -/
theorem nonunit_headPolynomial_add_X_not_wp (n p : ℕ) (hunit : ¬ ReachesOne n) :
    ¬ ∃ b : Base, (headPolynomial shortcut n p : Base) + RatFunc.X = b ^ 2 + b := by
  apply headPolynomial_add_X_not_wp
  intro j _ hj
  exact hunit ⟨j, hj⟩

/-- A cycle based outside the two unit-cycle vertices satisfies the obstruction.
The period need not be minimal. -/
theorem cycle_headPolynomial_add_X_not_wp (n p : ℕ)
    (hcycle : (shortcut^[p]) n = n) (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    ¬ ∃ b : Base, (headPolynomial shortcut n p : Base) + RatFunc.X = b ^ 2 + b := by
  apply headPolynomial_add_X_not_wp
  intro j hj hj1
  have he : (shortcut^[p - j]) 1 = n := by
    rw [← hj1, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hj), hcycle]
  rcases Langlands.HistoryDetector.unit_orbit_states (p - j) with hu | hu
  · exact hn1 (he.symm.trans hu)
  · exact hn2 (he.symm.trans hu)

end Langlands.History
