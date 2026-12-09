import Langlands.HistoryRecurrence
import Mathlib.RingTheory.Localization.Integer

/-!
# Rational Frobenius isolation for a finite family of disjoint histories

At one common residue slice, a late odd event of a selected row identifies
its state by the odd part of its exponent. Every other row is excluded by
orbit disjointness; every other Frobenius index in the selected row is
excluded by the corresponding short-return bound. A common denominator
then gives the same conclusion over the rational base field.
-/

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.History

private theorem family_shortReturn_of_pair (f : ℕ → ℕ) (n : ℕ) {u v d : ℕ}
    (huv : u < v) (hd : v - u < d) (he : (f^[u]) n = (f^[v]) n) :
    ShortReturn f n d := by
  refine ⟨u, v - u, by omega, hd, ?_⟩
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel huv.le, eq_comm]

private theorem family_row_split_head (f : ℕ → ℕ) (n d s : ℕ)
    (P : ℕ → Polynomial F₂) :
    (∑ j ∈ Finset.range d, (P j : Series) * history f n ^ (2 ^ j)) =
      ((∑ j ∈ Finset.range d, P j * (headPolynomial f n s) ^ (2 ^ j) : Polynomial F₂) : Series) +
      ∑ j ∈ Finset.range d, (P j : Series) *
        (history f ((f^[s]) n) ^ (2 ^ j)) ^ (2 ^ s) := by
  have hcoe :
      ((∑ j ∈ Finset.range d, P j * (headPolynomial f n s) ^ (2 ^ j) : Polynomial F₂) : Series) =
        ∑ j ∈ Finset.range d, (P j : Series) * (head f n s) ^ (2 ^ j) := by
    calc
      _ = ∑ j ∈ Finset.range d,
          Polynomial.coeToPowerSeries.ringHom (P j * (headPolynomial f n s) ^ (2 ^ j)) :=
        map_sum Polynomial.coeToPowerSeries.ringHom _ _
      _ = _ := by simp [coe_headPolynomial]
  rw [hcoe, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [history_head f n s, add_pow_char_pow, mul_add]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (2 ^ s) (2 ^ j)]

private theorem family_relation_after_heads {ι : Type*} [Fintype ι]
    (f : ℕ → ℕ) (n D : ι → ℕ) (s : ℕ)
    (P : ι → ℕ → Polynomial F₂) (R : Polynomial F₂)
    (h : (∑ i, ∑ j ∈ Finset.range (D i), (P i j : Series) *
      history f (n i) ^ (2 ^ j)) = (R : Series)) :
    ∃ B : Polynomial F₂, (∑ i, ∑ j ∈ Finset.range (D i), (P i j : Series) *
      (history f ((f^[s]) (n i)) ^ (2 ^ j)) ^ (2 ^ s)) = (B : Series) := by
  let H := ∑ i, ∑ j ∈ Finset.range (D i), P i j * (headPolynomial f (n i) s) ^ (2 ^ j)
  refine ⟨R - H, ?_⟩
  simp_rw [family_row_split_head f _ _ s] at h
  rw [Finset.sum_add_distrib] at h
  have hcoe : (H : Series) = ∑ i,
      ((∑ j ∈ Finset.range (D i), P i j * (headPolynomial f (n i) s) ^ (2 ^ j) : Polynomial F₂) : Series) :=
    map_sum Polynomial.coeToPowerSeries.ringHom _ _
  rw [Polynomial.coe_sub, hcoe]
  exact eq_sub_of_add_eq' h

/-- Polynomial-coefficient isolation for any finite family. Every orbit has
cofinal odd events, distinct rows have disjoint orbits, and each row excludes
positive returns below its own width. The empty family is included. -/
theorem family_frobenius_coefficients_eq_zero {ι : Type*} [Fintype ι]
    (f : ℕ → ℕ) (n D : ι → ℕ)
    (hodd : ∀ i, ∀ K : ℕ, ∃ t ≥ K, Odd ((f^[t]) (n i)))
    (hdisjoint : ∀ i l, i ≠ l → ∀ u v : ℕ, (f^[u]) (n i) ≠ (f^[v]) (n l))
    (hnoreturn : ∀ i, ¬ ShortReturn f (n i) (D i))
    (P : ι → ℕ → Polynomial F₂) (R : Polynomial F₂)
    (h : (∑ i, ∑ j ∈ Finset.range (D i), (P i j : Series) *
      history f (n i) ^ (2 ^ j)) = (R : Series)) :
    ∀ i j, j < D i → P i j = 0 := by
  classical
  intro r b hb
  by_contra hPb
  obtain ⟨a, ha⟩ : ∃ a, (P r b).coeff a ≠ 0 := by
    by_contra! hall
    exact hPb (Polynomial.ext (by simpa using hall))
  let rowHeight : ι → ℕ := fun i => ∑ j ∈ Finset.range (D i), (P i j).natDegree
  let s := ∑ i, rowHeight i
  have hdeg (i : ι) (j : ℕ) (hj : j < D i) : (P i j).natDegree < 2 ^ s := by
    have hinner : (P i j).natDegree ≤ rowHeight i :=
      Finset.single_le_sum (f := fun k => (P i k).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    have houter : rowHeight i ≤ s :=
      Finset.single_le_sum (f := rowHeight) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (hinner.trans houter).trans_lt Nat.lt_two_pow_self
  have haM : a < 2 ^ s := (Polynomial.le_natDegree_of_ne_zero ha).trans_lt (hdeg r b hb)
  obtain ⟨B, hB⟩ := family_relation_after_heads f n D s P R h
  obtain ⟨t, ht, htOdd⟩ := hodd r (s + B.natDegree + 1)
  let j := t - s
  have hjs : j + s = t := Nat.sub_add_cancel (by omega)
  let y : ι → ℕ := fun i => (f^[s]) (n i)
  have hO : Odd ((f^[j]) (y r)) := by
    dsimp only [y]
    rwa [← Function.iterate_add_apply, hjs]
  let k := 2 ^ (j + b) * (f^[j]) (y r)
  have hBk : B.natDegree < k := by
    have hpos : 0 < (f^[j]) (y r) := by obtain ⟨u, hu⟩ := hO; omega
    have hle : 2 ^ (j + b) ≤ k := Nat.le_mul_of_pos_right _ hpos
    have hjp : j + b < 2 ^ (j + b) := Nat.lt_two_pow_self
    omega
  have hzero : B.coeff (2 ^ s * k + a) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hle : k ≤ 2 ^ s * k := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hc := congrArg (PowerSeries.coeff (2 ^ s * k + a)) hB
  simp only [map_sum, Polynomial.coeff_coe] at hc
  rw [hzero] at hc
  have hsliced : (∑ i, ∑ e ∈ Finset.range (D i),
      (P i e).coeff a * PowerSeries.coeff k (history f (y i) ^ (2 ^ e))) = 0 := by
    rw [← hc]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro e he
    exact (coeff_poly_mul_frobSlice (P i e) (history f (y i) ^ (2 ^ e)) s a k
      (hdeg i e (Finset.mem_range.mp he)) haM).symm
  have hother (i : ι) (_hi : i ∈ Finset.univ) (hne : i ≠ r) :
      (∑ e ∈ Finset.range (D i),
        (P i e).coeff a * PowerSeries.coeff k (history f (y i) ^ (2 ^ e))) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [coeff_history_pow_event, if_neg, mul_zero]
    rintro ⟨l, hl, he⟩
    have hstate := (odd_dyadic_unique hl hO he).2
    exact hdisjoint i r hne (l + s) (j + s)
      (by simpa only [Function.iterate_add_apply] using hstate)
  rw [Finset.sum_eq_single r hother (by simp)] at hsliced
  have hsingle (e : ℕ) (he : e ∈ Finset.range (D r)) (hne : e ≠ b) :
      (P r e).coeff a * PowerSeries.coeff k (history f (y r) ^ (2 ^ e)) = 0 := by
    rw [coeff_history_pow_event, if_neg, mul_zero]
    rintro ⟨l, hl, heq⟩
    obtain ⟨hclock, hstate⟩ := odd_dyadic_unique hl hO heq
    have hd := Finset.mem_range.mp he
    have horbit : (f^[l + s]) (n r) = (f^[j + s]) (n r) := by
      simpa only [Function.iterate_add_apply] using hstate
    rcases lt_or_gt_of_ne (show l ≠ j by omega) with hlt | hgt
    · exact hnoreturn r (family_shortReturn_of_pair f (n r)
        (by omega : l + s < j + s) (by omega) horbit)
    · exact hnoreturn r (family_shortReturn_of_pair f (n r)
        (by omega : j + s < l + s) (by omega) horbit.symm)
  rw [Finset.sum_eq_single b hsingle (by simp [hb]), coeff_history_pow_event, if_pos
    (show ∃ l, Odd ((f^[l]) (y r)) ∧ 2 ^ (l + b) * (f^[l]) (y r) = k from ⟨j, hO, rfl⟩),
    mul_one] at hsliced
  exact ha hsliced

/-- Rational isolation for a finite family, with a rational right-hand side.
One common denominator clears all rows at once, including rows of width zero. -/
theorem family_rational_frobenius_coefficients_eq_zero {ι : Type*} [Fintype ι]
    (f : ℕ → ℕ) (n D : ι → ℕ)
    (hodd : ∀ i, ∀ K : ℕ, ∃ t ≥ K, Odd ((f^[t]) (n i)))
    (hdisjoint : ∀ i l, i ≠ l → ∀ u v : ℕ, (f^[u]) (n i) ≠ (f^[v]) (n l))
    (hnoreturn : ∀ i, ¬ ShortReturn f (n i) (D i))
    (P : ι → ℕ → Base) (R : Base)
    (h : (∑ i, ∑ j ∈ Finset.range (D i), algebraMap Base Laurent (P i j) *
      laurentHistory f (n i) ^ (2 ^ j)) = algebraMap Base Laurent R) :
    ∀ i j, j < D i → P i j = 0 := by
  classical
  let J := Option (Σ i, Fin (D i))
  let c : J → Base := fun x => match x with
    | none => R
    | some ⟨i, j⟩ => P i j
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial F₂)) c
  let C : J → Polynomial F₂ := fun x => Classical.choose (hb x)
  have hC (x : J) : algebraMap (Polynomial F₂) Base (C x) =
      algebraMap (Polynomial F₂) Base (b : Polynomial F₂) * c x := by
    simpa only [C, Algebra.smul_def] using Classical.choose_spec (hb x)
  let A : ι → ℕ → Polynomial F₂ := fun i j =>
    if hj : j < D i then C (some ⟨i, ⟨j, hj⟩⟩) else 0
  have hA (i : ι) (j : ℕ) (hj : j < D i) :
      algebraMap (Polynomial F₂) Base (A i j) =
        algebraMap (Polynomial F₂) Base (b : Polynomial F₂) * P i j := by
    simpa only [A, dif_pos hj, c] using hC (some ⟨i, ⟨j, hj⟩⟩)
  have hR : algebraMap (Polynomial F₂) Base (C none) =
      algebraMap (Polynomial F₂) Base (b : Polynomial F₂) * R := hC none
  have hbBase : algebraMap (Polynomial F₂) Base (b : Polynomial F₂) ≠ 0 := by
    intro hb0
    apply nonZeroDivisors.ne_zero b.property
    apply RatFunc.algebraMap_injective F₂
    simpa only [map_zero] using hb0
  have hcoe (A : Polynomial F₂) : (HahnSeries.ofPowerSeries ℤ F₂) (A : Series) =
      algebraMap Base Laurent (algebraMap (Polynomial F₂) Base A) := by
    rw [RatFunc.coe_coe]
    rfl
  have hclear : (∑ i, ∑ j ∈ Finset.range (D i), (A i j : Series) *
      history f (n i) ^ (2 ^ j)) = (C none : Series) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F₂)
    have hm := congrArg (fun z : Laurent => algebraMap Base Laurent
      (algebraMap (Polynomial F₂) Base (b : Polynomial F₂)) * z) h
    simp only [Finset.mul_sum] at hm
    simp only [map_sum, map_mul, map_pow]
    convert hm using 1
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcoe, hA i j (Finset.mem_range.mp hj), map_mul]
      simp only [laurentHistory, mul_assoc]
    · rw [hcoe, hR, map_mul]
  have hzero := family_frobenius_coefficients_eq_zero f n D hodd hdisjoint hnoreturn A (C none) hclear
  intro i j hj
  apply (mul_eq_zero.mp ?_).resolve_left hbBase
  rw [← hA i j hj, hzero i j hj, map_zero]

/-- Every finite family of positive actual shortcut histories with pairwise
disjoint orbits and the stated row-specific short-return exclusions has no
nonzero rational additive relation modulo the rational base. -/
theorem shortcut_family_rational_frobenius_coefficients_eq_zero {ι : Type*} [Fintype ι]
    (n D : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hdisjoint : ∀ i l, i ≠ l → ∀ u v : ℕ, (shortcut^[u]) (n i) ≠ (shortcut^[v]) (n l))
    (hnoreturn : ∀ i, ¬ ShortReturn shortcut (n i) (D i))
    (P : ι → ℕ → Base) (R : Base)
    (h : (∑ i, ∑ j ∈ Finset.range (D i), algebraMap Base Laurent (P i j) *
      (W (n i) : Laurent) ^ (2 ^ j)) = algebraMap Base Laurent R) :
    ∀ i j, j < D i → P i j = 0 :=
  family_rational_frobenius_coefficients_eq_zero shortcut n D
    (fun i => exists_odd_clock_ge (n i) (hn i)) hdisjoint hnoreturn P R h

end Langlands.History
