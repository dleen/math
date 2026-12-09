import Langlands.HistoryRecurrence
import Mathlib.RingTheory.Localization.Integer

/-!
# Isolation of two polynomial-coefficient Frobenius rows

Remove equally long heads from the two actual histories and read one residue
class modulo a sufficiently large power of two. A late odd event in an active
row can cancel only against a repeated state in that row or against the same
state in the other orbit. The former gives a positive return shorter than the
row width; the latter gives an actual orbit meeting.
-/

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.History

private theorem joint_shortReturn_of_pair (f : ℕ → ℕ) (n : ℕ) {u v d : ℕ}
    (huv : u < v) (hd : v - u < d) (he : (f^[u]) n = (f^[v]) n) :
    ShortReturn f n d := by
  refine ⟨u, v - u, by omega, hd, ?_⟩
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel huv.le, eq_comm]

private theorem frobenius_row_split_head (f : ℕ → ℕ) (n d s : ℕ)
    (P : ℕ → Polynomial F₂) :
    (∑ i ∈ Finset.range d, (P i : Series) * history f n ^ (2 ^ i)) =
      ((∑ i ∈ Finset.range d, P i * (headPolynomial f n s) ^ (2 ^ i) : Polynomial F₂) : Series) +
      ∑ i ∈ Finset.range d, (P i : Series) *
        (history f ((f^[s]) n) ^ (2 ^ i)) ^ (2 ^ s) := by
  have hcoe :
      ((∑ i ∈ Finset.range d, P i * (headPolynomial f n s) ^ (2 ^ i) : Polynomial F₂) : Series) =
        ∑ i ∈ Finset.range d, (P i : Series) * (head f n s) ^ (2 ^ i) := by
    calc
      _ = ∑ i ∈ Finset.range d,
          Polynomial.coeToPowerSeries.ringHom (P i * (headPolynomial f n s) ^ (2 ^ i)) :=
        map_sum Polynomial.coeToPowerSeries.ringHom _ _
      _ = _ := by simp [coe_headPolynomial]
  rw [hcoe, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [history_head f n s, add_pow_char_pow, mul_add]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (2 ^ s) (2 ^ i)]

private theorem joint_relation_after_heads (f : ℕ → ℕ) (n m dn dm s : ℕ)
    (P Q : ℕ → Polynomial F₂) (R : Polynomial F₂)
    (h : (∑ i ∈ Finset.range dn, (P i : Series) * history f n ^ (2 ^ i)) +
      (∑ i ∈ Finset.range dm, (Q i : Series) * history f m ^ (2 ^ i)) = (R : Series)) :
    ∃ B : Polynomial F₂,
      (∑ i ∈ Finset.range dn, (P i : Series) * (history f ((f^[s]) n) ^ (2 ^ i)) ^ (2 ^ s)) +
      (∑ i ∈ Finset.range dm, (Q i : Series) * (history f ((f^[s]) m) ^ (2 ^ i)) ^ (2 ^ s)) =
        (B : Series) := by
  let Hn := ∑ i ∈ Finset.range dn, P i * (headPolynomial f n s) ^ (2 ^ i)
  let Hm := ∑ i ∈ Finset.range dm, Q i * (headPolynomial f m s) ^ (2 ^ i)
  refine ⟨R - Hn - Hm, ?_⟩
  rw [frobenius_row_split_head f n dn s P, frobenius_row_split_head f m dm s Q] at h
  simp only [Polynomial.coe_sub]
  dsimp only [Hn, Hm]
  linear_combination h

/-- With disjoint orbits, an active first row of a joint polynomial-coefficient
Frobenius relation forces a short return on that first orbit. No hypothesis
on the returns or odd events of the second orbit is needed. -/
theorem shortReturn_of_joint_frobenius_relation_of_disjoint
    (f : ℕ → ℕ) (n m dn dm : ℕ)
    (hodd : ∀ K : ℕ, ∃ t ≥ K, Odd ((f^[t]) n))
    (hdisjoint : ∀ u v : ℕ, (f^[u]) n ≠ (f^[v]) m)
    (P Q : ℕ → Polynomial F₂) (R : Polynomial F₂)
    (hP : ∃ i < dn, P i ≠ 0)
    (h : (∑ i ∈ Finset.range dn, (P i : Series) * history f n ^ (2 ^ i)) +
      (∑ i ∈ Finset.range dm, (Q i : Series) * history f m ^ (2 ^ i)) = (R : Series)) :
    ShortReturn f n dn := by
  classical
  obtain ⟨b, hb, hPb⟩ := hP
  obtain ⟨a, ha⟩ : ∃ a, (P b).coeff a ≠ 0 := by
    by_contra! hall
    exact hPb (Polynomial.ext (by simpa using hall))
  let sn := ∑ i ∈ Finset.range dn, (P i).natDegree
  let sm := ∑ i ∈ Finset.range dm, (Q i).natDegree
  let s := sn + sm
  have hdegP (i : ℕ) (hi : i < dn) : (P i).natDegree < 2 ^ s := by
    have hle : (P i).natDegree ≤ sn :=
      Finset.single_le_sum (f := fun j => (P j).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    exact (hle.trans (Nat.le_add_right sn sm)).trans_lt Nat.lt_two_pow_self
  have hdegQ (i : ℕ) (hi : i < dm) : (Q i).natDegree < 2 ^ s := by
    have hle : (Q i).natDegree ≤ sm :=
      Finset.single_le_sum (f := fun j => (Q j).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    exact (hle.trans (Nat.le_add_left sm sn)).trans_lt Nat.lt_two_pow_self
  have haM : a < 2 ^ s := (Polynomial.le_natDegree_of_ne_zero ha).trans_lt (hdegP b hb)
  obtain ⟨B, hB⟩ := joint_relation_after_heads f n m dn dm s P Q R h
  obtain ⟨t, ht, htOdd⟩ := hodd (s + B.natDegree + 1)
  let j := t - s
  have hjs : j + s = t := Nat.sub_add_cancel (by omega)
  let y := (f^[s]) n
  let z := (f^[s]) m
  have hO : Odd ((f^[j]) y) := by
    dsimp only [y]
    rwa [← Function.iterate_add_apply, hjs]
  let k := 2 ^ (j + b) * (f^[j]) y
  have hBk : B.natDegree < k := by
    have hpos : 0 < (f^[j]) y := by obtain ⟨u, hu⟩ := hO; omega
    have hle : 2 ^ (j + b) ≤ k := Nat.le_mul_of_pos_right _ hpos
    have hjp : j + b < 2 ^ (j + b) := Nat.lt_two_pow_self
    omega
  have hzero : B.coeff (2 ^ s * k + a) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hle : k ≤ 2 ^ s * k := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hc := congrArg (PowerSeries.coeff (2 ^ s * k + a)) hB
  simp only [map_add, map_sum, Polynomial.coeff_coe] at hc
  rw [hzero] at hc
  have hsliced :
      (∑ i ∈ Finset.range dn, (P i).coeff a * PowerSeries.coeff k (history f y ^ (2 ^ i))) +
      (∑ i ∈ Finset.range dm, (Q i).coeff a * PowerSeries.coeff k (history f z ^ (2 ^ i))) = 0 := by
    rw [← hc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      exact (coeff_poly_mul_frobSlice (P i) (history f y ^ (2 ^ i)) s a k
        (hdegP i (Finset.mem_range.mp hi)) haM).symm
    · apply Finset.sum_congr rfl
      intro i hi
      exact (coeff_poly_mul_frobSlice (Q i) (history f z ^ (2 ^ i)) s a k
        (hdegQ i (Finset.mem_range.mp hi)) haM).symm
  have hother : (∑ i ∈ Finset.range dm,
      (Q i).coeff a * PowerSeries.coeff k (history f z ^ (2 ^ i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_history_pow_event, if_neg, mul_zero]
    rintro ⟨l, hl, he⟩
    have hstate := (odd_dyadic_unique hl hO he).2
    exact hdisjoint (j + s) (l + s)
      (by simpa only [Function.iterate_add_apply] using hstate.symm)
  rw [hother, add_zero] at hsliced
  by_contra hno
  have hsingle (i : ℕ) (hi : i ∈ Finset.range dn) (hne : i ≠ b) :
      (P i).coeff a * PowerSeries.coeff k (history f y ^ (2 ^ i)) = 0 := by
    rw [coeff_history_pow_event, if_neg, mul_zero]
    rintro ⟨l, hl, he⟩
    obtain ⟨hclock, hstate⟩ := odd_dyadic_unique hl hO he
    have hd := Finset.mem_range.mp hi
    have heq : (f^[l + s]) n = (f^[j + s]) n := by
      simpa only [Function.iterate_add_apply] using hstate
    rcases lt_or_gt_of_ne (show l ≠ j by omega) with hlt | hgt
    · exact hno (joint_shortReturn_of_pair f n (by omega : l + s < j + s) (by omega) heq)
    · exact hno (joint_shortReturn_of_pair f n (by omega : j + s < l + s) (by omega) heq.symm)
  rw [Finset.sum_eq_single b hsingle (by simp [hb]), coeff_history_pow_event, if_pos
    (show ∃ l, Odd ((f^[l]) y) ∧ 2 ^ (l + b) * (f^[l]) y = k from ⟨j, hO, rfl⟩),
    mul_one] at hsliced
  exact ha hsliced

/-- An active row in a two-history relation forces either an actual orbit
meeting or a positive return with lag smaller than that row's width. -/
theorem meets_or_shortReturn_of_joint_frobenius_relation
    (f : ℕ → ℕ) (n m dn dm : ℕ)
    (hodd : ∀ K : ℕ, ∃ t ≥ K, Odd ((f^[t]) n))
    (P Q : ℕ → Polynomial F₂) (R : Polynomial F₂)
    (hP : ∃ i < dn, P i ≠ 0)
    (h : (∑ i ∈ Finset.range dn, (P i : Series) * history f n ^ (2 ^ i)) +
      (∑ i ∈ Finset.range dm, (Q i : Series) * history f m ^ (2 ^ i)) = (R : Series)) :
    (∃ u v : ℕ, (f^[u]) n = (f^[v]) m) ∨ ShortReturn f n dn := by
  classical
  by_cases hmeet : ∃ u v : ℕ, (f^[u]) n = (f^[v]) m
  · exact Or.inl hmeet
  · right
    exact shortReturn_of_joint_frobenius_relation_of_disjoint f n m dn dm hodd
      (fun u v he => hmeet ⟨u, v, he⟩) P Q R hP h

/-- Disjoint orbits with no returns shorter than the respective row widths
admit no nonzero joint polynomial-coefficient Frobenius relation modulo a
polynomial. -/
theorem joint_frobenius_coefficients_eq_zero
    (f : ℕ → ℕ) (n m dn dm : ℕ)
    (hoddn : ∀ K : ℕ, ∃ t ≥ K, Odd ((f^[t]) n))
    (hoddm : ∀ K : ℕ, ∃ t ≥ K, Odd ((f^[t]) m))
    (hdisjoint : ∀ u v : ℕ, (f^[u]) n ≠ (f^[v]) m)
    (hnoreturnn : ¬ ShortReturn f n dn) (hnoreturnm : ¬ ShortReturn f m dm)
    (P Q : ℕ → Polynomial F₂) (R : Polynomial F₂)
    (h : (∑ i ∈ Finset.range dn, (P i : Series) * history f n ^ (2 ^ i)) +
      (∑ i ∈ Finset.range dm, (Q i : Series) * history f m ^ (2 ^ i)) = (R : Series)) :
    (∀ i < dn, P i = 0) ∧ (∀ i < dm, Q i = 0) := by
  constructor
  · intro i hi
    by_contra hPi
    exact hnoreturnn (shortReturn_of_joint_frobenius_relation_of_disjoint f n m dn dm
      hoddn hdisjoint P Q R ⟨i, hi, hPi⟩ h)
  · intro i hi
    by_contra hQi
    exact hnoreturnm (shortReturn_of_joint_frobenius_relation_of_disjoint f m n dm dn
      hoddm (fun u v he => hdisjoint v u he.symm) Q P R ⟨i, hi, hQi⟩
      (by simpa only [add_comm] using h))

/-- The joint isolation theorem for the actual positive shortcut histories. -/
theorem shortcut_joint_frobenius_coefficients_eq_zero
    (n m dn dm : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hdisjoint : ∀ u v : ℕ, (shortcut^[u]) n ≠ (shortcut^[v]) m)
    (hnoreturnn : ¬ ShortReturn shortcut n dn) (hnoreturnm : ¬ ShortReturn shortcut m dm)
    (P Q : ℕ → Polynomial F₂) (R : Polynomial F₂)
    (h : (∑ i ∈ Finset.range dn, (P i : Series) * W n ^ (2 ^ i)) +
      (∑ i ∈ Finset.range dm, (Q i : Series) * W m ^ (2 ^ i)) = (R : Series)) :
    (∀ i < dn, P i = 0) ∧ (∀ i < dm, Q i = 0) :=
  joint_frobenius_coefficients_eq_zero shortcut n m dn dm (exists_odd_clock_ge n hn)
    (exists_odd_clock_ge m hm) hdisjoint hnoreturnn hnoreturnm P Q R h

/-- Clearing one common denominator upgrades joint isolation to rational
coefficients and a rational right-hand side in the Laurent-series field. -/
theorem joint_rational_frobenius_coefficients_eq_zero
    (f : ℕ → ℕ) (n m dn dm : ℕ)
    (hoddn : ∀ K : ℕ, ∃ t ≥ K, Odd ((f^[t]) n))
    (hoddm : ∀ K : ℕ, ∃ t ≥ K, Odd ((f^[t]) m))
    (hdisjoint : ∀ u v : ℕ, (f^[u]) n ≠ (f^[v]) m)
    (hnoreturnn : ¬ ShortReturn f n dn) (hnoreturnm : ¬ ShortReturn f m dm)
    (P Q : ℕ → Base) (R : Base)
    (h : (∑ i ∈ Finset.range dn, algebraMap Base Laurent (P i) *
        laurentHistory f n ^ (2 ^ i)) +
      (∑ i ∈ Finset.range dm, algebraMap Base Laurent (Q i) *
        laurentHistory f m ^ (2 ^ i)) = algebraMap Base Laurent R) :
    (∀ i < dn, P i = 0) ∧ (∀ i < dm, Q i = 0) := by
  classical
  let c : ℕ → Base := fun i => if i < dn then P i else if i < dn + dm then Q (i - dn) else R
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Polynomial F₂)) (Finset.range (dn + dm + 1)) c
  let D : ℕ → Polynomial F₂ := fun i =>
    if hi : i ∈ Finset.range (dn + dm + 1) then Classical.choose (hb i hi) else 0
  have hD (i : ℕ) (hi : i < dn + dm + 1) :
      algebraMap (Polynomial F₂) Base (D i) =
        algebraMap (Polynomial F₂) Base (b : Polynomial F₂) * c i := by
    dsimp only [D]
    rw [dif_pos (Finset.mem_range.mpr hi)]
    simpa only [Algebra.smul_def] using Classical.choose_spec (hb i (Finset.mem_range.mpr hi))
  have hP (i : ℕ) (hi : i < dn) :
      algebraMap (Polynomial F₂) Base (D i) =
        algebraMap (Polynomial F₂) Base (b : Polynomial F₂) * P i := by
    simpa only [c, if_pos hi] using hD i (by omega)
  have hQ (i : ℕ) (hi : i < dm) :
      algebraMap (Polynomial F₂) Base (D (dn + i)) =
        algebraMap (Polynomial F₂) Base (b : Polynomial F₂) * Q i := by
    simpa only [c, if_neg (show ¬ dn + i < dn by omega),
      if_pos (show dn + i < dn + dm by omega), Nat.add_sub_cancel_left] using hD (dn + i) (by omega)
  have hR : algebraMap (Polynomial F₂) Base (D (dn + dm)) =
      algebraMap (Polynomial F₂) Base (b : Polynomial F₂) * R := by
    simpa only [c, if_neg (show ¬ dn + dm < dn by omega), if_neg (lt_irrefl _)] using
      hD (dn + dm) (by omega)
  have hbBase : algebraMap (Polynomial F₂) Base (b : Polynomial F₂) ≠ 0 := by
    intro hb0
    apply nonZeroDivisors.ne_zero b.property
    apply RatFunc.algebraMap_injective F₂
    simpa only [map_zero] using hb0
  have hcoe (A : Polynomial F₂) : (HahnSeries.ofPowerSeries ℤ F₂) (A : Series) =
      algebraMap Base Laurent (algebraMap (Polynomial F₂) Base A) := by
    rw [RatFunc.coe_coe]
    rfl
  have hclear :
      (∑ i ∈ Finset.range dn, (D i : Series) * history f n ^ (2 ^ i)) +
      (∑ i ∈ Finset.range dm, (D (dn + i) : Series) * history f m ^ (2 ^ i)) =
        (D (dn + dm) : Series) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F₂)
    have hm := congrArg (fun z : Laurent => algebraMap Base Laurent
      (algebraMap (Polynomial F₂) Base (b : Polynomial F₂)) * z) h
    rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hm
    simp only [map_add, map_sum, map_mul, map_pow]
    convert hm using 1
    · congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [hcoe, hP i (Finset.mem_range.mp hi), map_mul]
        simp only [laurentHistory, mul_assoc]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [hcoe, hQ i (Finset.mem_range.mp hi), map_mul]
        simp only [laurentHistory, mul_assoc]
    · rw [hcoe, hR, map_mul]
  obtain ⟨hPn, hQm⟩ := joint_frobenius_coefficients_eq_zero f n m dn dm hoddn hoddm
    hdisjoint hnoreturnn hnoreturnm D (fun i => D (dn + i)) (D (dn + dm)) hclear
  constructor
  · intro i hi
    apply (mul_eq_zero.mp ?_).resolve_left hbBase
    rw [← hP i hi, hPn i hi, map_zero]
  · intro i hi
    apply (mul_eq_zero.mp ?_).resolve_left hbBase
    rw [← hQ i hi, hQm i hi, map_zero]

/-- Rational joint isolation for the actual positive shortcut histories. -/
theorem shortcut_joint_rational_frobenius_coefficients_eq_zero
    (n m dn dm : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hdisjoint : ∀ u v : ℕ, (shortcut^[u]) n ≠ (shortcut^[v]) m)
    (hnoreturnn : ¬ ShortReturn shortcut n dn) (hnoreturnm : ¬ ShortReturn shortcut m dm)
    (P Q : ℕ → Base) (R : Base)
    (h : (∑ i ∈ Finset.range dn, algebraMap Base Laurent (P i) *
        (W n : Laurent) ^ (2 ^ i)) +
      (∑ i ∈ Finset.range dm, algebraMap Base Laurent (Q i) *
        (W m : Laurent) ^ (2 ^ i)) = algebraMap Base Laurent R) :
    (∀ i < dn, P i = 0) ∧ (∀ i < dm, Q i = 0) :=
  joint_rational_frobenius_coefficients_eq_zero shortcut n m dn dm (exists_odd_clock_ge n hn)
    (exists_odd_clock_ge m hm) hdisjoint hnoreturnn hnoreturnm P Q R h

end Langlands.History
