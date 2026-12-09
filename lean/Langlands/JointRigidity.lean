import Langlands.JointTranslationRigidity
import Langlands.JointAdditiveHasse
import Langlands.JointFamilyIsolation
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # All relations on a finite rectangle of actual histories

A least relation cannot involve genuinely mixed monomials. Recenter at
finite heads, separate the residue classes of the coefficient variable, and
use the actual odd-event obstruction on the resulting Frobenius chains.
The bounds can differ in every variable; no period or orbit partition is
assumed known by a prospective decision procedure.
-/

open scoped Polynomial LaurentSeries RatFunc
namespace Langlands.History

open MvPolynomial

/-- Exponent vectors within the indicated row-specific Frobenius bounds. -/
def historyRectangle {r : ℕ} (D : Fin r → ℕ) : Set (Fin r →₀ ℕ) :=
  {e | ∀ i, e i < 2 ^ D i}

private theorem joint_head (n s : ℕ) :
    laurentHistory shortcut n = algebraMap Base Laurent (headPolynomial shortcut n s : Base) +
      (laurentHistory shortcut ((shortcut^[s]) n))^(2^s) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ F₂) (history_head shortcut n s)
  have hhead : algebraMap Base Laurent (headPolynomial shortcut n s : Base) =
      (head shortcut n s : Laurent) := by rw [← RatFunc.coe_coe, coe_headPolynomial]
  rw [hhead]
  simpa only [laurentHistory, map_add, map_pow] using h

/-- The actual evaluation is injective on the whole reduced monomial rectangle:
a relation forces a cross-orbit meeting or an eventual return in an individual
row below the corresponding width. This applies to any finite number of starts. -/
theorem joint_rectangle_eq_zero {r : ℕ} (n D : Fin r → ℕ)
    (hn : ∀ i, 0 < n i)
    (hdisj : ∀ i l, i ≠ l → ∀ u v : ℕ, (shortcut^[u]) (n i) ≠ (shortcut^[v]) (n l))
    (hno : ∀ i, ¬ ShortReturn shortcut (n i) (D i))
    (P : MvPolynomial (Fin r) Base)
    (hsupp : ∀ e ∈ P.support, ∀ i, e i < 2^(D i))
    (hvan : aeval (fun i => laurentHistory shortcut (n i)) P = 0) : P = 0 := by
  classical
  by_contra hP
  let x : Fin r → Laurent := fun i => laurentHistory shortcut (n i)
  let S := historyRectangle D
  have hzero : 0 ∈ S := fun i => by simp
  have hdown : IsLowerSet S := by
    intro a b hab ha i
    exact (hab i).trans_lt (ha i)
  obtain ⟨Q,hQ,hH⟩ := JointTranslation.exists_normalized_relation_hasse_constant
    x S MonomialOrder.lex hzero hdown ⟨P,hsupp,hP,hvan⟩
    (fun s i => (headPolynomial shortcut (n i) s : Base))
    (fun s i => laurentHistory shortcut ((shortcut^[s]) (n i)))
    (fun s i => joint_head (n i) s)
  obtain ⟨c,_,hform⟩ := JointAdditiveSupport.exists_prime_frobenius_sums_of_hasse_eq_C
    Q hH D hQ.supported
  let C' (i : Fin r) (j : ℕ) : Base := algebraMap F₂ Base (c i j)
  have hz : aeval x Q = 0 := hQ.relation
  have hev := congrArg (aeval x : MvPolynomial (Fin r) Base →ₐ[Base] Laurent) hform
  simp only [map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X, hz] at hev
  have hlin : (∑ i, ∑ j ∈ Finset.range (D i), algebraMap Base Laurent (C' i j) *
       (W (n i) : Laurent) ^ (2^j)) = algebraMap Base Laurent (-Q.coeff 0) := by
    rw [map_neg]
    apply eq_neg_of_add_eq_zero_right
    simpa only [C', x, W, laurentHistory] using hev.symm
  have hc := shortcut_family_rational_frobenius_coefficients_eq_zero n D hn hdisj hno
    C' (-Q.coeff 0) hlin
  have hsum : (∑ i, ∑ j ∈ Finset.range (D i),
      C (C' i j) * X i ^ (2^j) : MvPolynomial (Fin r) Base) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j hj
    rw [hc i j (Finset.mem_range.mp hj), map_zero, zero_mul]
  change Q = C (Q.coeff 0) + ∑ i, ∑ j ∈ Finset.range (D i), C (C' i j) * X i ^ (2^j) at hform
  rw [hsum, add_zero] at hform
  have hscalar : algebraMap Base Laurent (Q.coeff 0) = 0 := by
    calc
      _ = aeval x (C (Q.coeff 0)) := (aeval_C _ _).symm
      _ = aeval x Q := congrArg _ hform.symm
      _ = 0 := hz
  have hcoeff : Q.coeff 0 = 0 := (algebraMap Base Laurent).injective (by simpa using hscalar)
  exact hQ.nonzero (by simpa only [hcoeff, map_zero] using hform)

/-- Histories from pairwise disjoint aperiodic components are algebraically
independent over the actual rational base, for any finite family. -/
theorem disjoint_aperiodic_histories_independent {r : ℕ} (n : Fin r → ℕ)
    (hn : ∀ i, 0 < n i)
    (hdisj : ∀ i l, i ≠ l → ∀ u v : ℕ, (shortcut^[u]) (n i) ≠ (shortcut^[v]) (n l))
    (haper : ∀ i, ¬ EventuallyPeriodic shortcut (n i)) :
    AlgebraicIndependent Base (fun i => laurentHistory shortcut (n i)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  let D : Fin r → ℕ := fun i => P.degreeOf i + 1
  apply joint_rectangle_eq_zero n D hn hdisj _ P _ hP
  · intro i h
    obtain ⟨t,p,hp,_,hr⟩ := h
    exact haper i ⟨t,p,hp,hr⟩
  · intro e he i
    have hle := MvPolynomial.le_degreeOf_of_mem_support i he
    exact hle.trans_lt ((Nat.lt_succ_self _).trans (Nat.lt_two_pow_self))

theorem disjoint_aperiodic_pair_independent (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hdisjoint : ∀ i j : ℕ, (shortcut^[i]) n ≠ (shortcut^[j]) m)
    (hnaper : ¬ EventuallyPeriodic shortcut n) (hmaper : ¬ EventuallyPeriodic shortcut m) :
    AlgebraicIndependent Base ![laurentHistory shortcut n, laurentHistory shortcut m] := by
  have hh := disjoint_aperiodic_histories_independent ![n,m]
    (by intro i; fin_cases i <;> assumption)
    (by intro i l hil u v; fin_cases i <;> fin_cases l
        · exact (hil rfl).elim
        · exact hdisjoint u v
        · exact (hdisjoint v u).symm
        · exact (hil rfl).elim)
    (by intro i; fin_cases i <;> assumption)
  convert hh using 1
  funext i
  fin_cases i <;> rfl

end Langlands.History
