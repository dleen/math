import Langlands.FrobeniusSlice
import Langlands.HistoryEvents

/-!
# A Frobenius recurrence forces a short return on the actual orbit

Polynomial coefficients can shift event exponents. Removing a sufficiently long
head and then reading just one residue class separates those shifts. At a late
odd event, a second term must cancel the selected coefficient. The odd part of
the exponent identifies the *same state*, and its valuation gives a bound on
the distance between the two visits.
-/

open scoped Polynomial
namespace Langlands.History

/-- A return within the first `d - 1` positive lags, after any finite head. -/
def ShortReturn (f : ℕ → ℕ) (n d : ℕ) : Prop :=
  ∃ t p : ℕ, 0 < p ∧ p < d ∧ (f^[p]) ((f^[t]) n) = (f^[t]) n

private theorem shortReturn_of_pair (f : ℕ → ℕ) (n : ℕ) {u v d : ℕ}
    (huv : u < v) (hd : v - u < d) (he : (f^[u]) n = (f^[v]) n) :
    ShortReturn f n d := by
  refine ⟨u, v-u, by omega, hd, ?_⟩
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel huv.le, eq_comm]

/-- Move a relation to the tail in blocks of size `2^s`; its polynomial
right side absorbs every term from the finite head. -/
private theorem relation_after_head (f : ℕ → ℕ) (n d s : ℕ)
    (P : ℕ → Polynomial F₂) (Q : Polynomial F₂)
    (h : (∑ i ∈ Finset.range d, (P i : Series) * history f n ^ (2^i)) = (Q : Series)) :
    ∃ B : Polynomial F₂, (∑ i ∈ Finset.range d, (P i : Series) *
      (history f ((f^[s]) n) ^ (2^i)) ^ (2^s)) = (B : Series) := by
  let H := headPolynomial f n s
  let B := ∑ i ∈ Finset.range d, P i * H ^ (2^i)
  refine ⟨Q - B, ?_⟩
  have hcoe : (B : Series) =
      ∑ i ∈ Finset.range d, (P i : Series) * (head f n s) ^ (2^i) := by
    calc
      (B : Series) = ∑ i ∈ Finset.range d, Polynomial.coeToPowerSeries.ringHom (P i * H ^ (2^i)) :=
        map_sum Polynomial.coeToPowerSeries.ringHom (fun i : ℕ => P i * H ^ (2^i)) (Finset.range d)
      _ = _ := by simp [H, coe_headPolynomial]
  have hsplit : (∑ i ∈ Finset.range d, (P i : Series) * history f n ^ (2^i)) =
      (B : Series) + ∑ i ∈ Finset.range d, (P i : Series) *
      (history f ((f^[s]) n) ^ (2^i)) ^ (2^s) := by
    rw [hcoe, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [history_head f n s, add_pow_char_pow, mul_add]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (2^s) (2^i)]
  rw [hsplit] at h
  rw [Polynomial.coe_sub]
  exact eq_sub_of_add_eq' h

/-- Any nontrivial polynomial-coefficient Frobenius relation of length `d`
modulo a polynomial head forces an actual positive eventual return of lag
strictly below `d`. No algebraicity or field-classification assumption is used. -/
theorem short_return_of_frobenius_relation (f : ℕ → ℕ) (n d : ℕ)
    (hodd : ∀ K : ℕ, ∃ t ≥ K, Odd ((f^[t]) n))
    (P : ℕ → Polynomial F₂) (Q : Polynomial F₂)
    (hP : ∃ i < d, P i ≠ 0)
    (h : (∑ i ∈ Finset.range d, (P i : Series) * history f n ^ (2^i)) = (Q : Series)) :
    ShortReturn f n d := by
  classical
  obtain ⟨b, hb, hPb⟩ := hP
  obtain ⟨a, ha⟩ : ∃ a, (P b).coeff a ≠ 0 := by
    by_contra! hall
    exact hPb (Polynomial.ext (by simpa using hall))
  let s := ∑ i ∈ Finset.range d, (P i).natDegree
  have hdeg (i : ℕ) (hi : i < d) : (P i).natDegree < 2^s := by
    have hle : (P i).natDegree ≤ s :=
      Finset.single_le_sum (f := fun j => (P j).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    exact hle.trans_lt Nat.lt_two_pow_self
  have haM : a < 2^s := (Polynomial.le_natDegree_of_ne_zero ha).trans_lt (hdeg b hb)
  obtain ⟨B, hB⟩ := relation_after_head f n d s P Q h
  obtain ⟨t, ht, htOdd⟩ := hodd (s + B.natDegree + 1)
  let j := t - s
  have hjs : j + s = t := Nat.sub_add_cancel (by omega)
  let y := (f^[s]) n
  have hO : Odd ((f^[j]) y) := by
    dsimp [y]; rwa [← Function.iterate_add_apply, hjs]
  let k := 2^(j+b) * (f^[j]) y
  have hBk : B.natDegree < k := by
    have hpos : 0 < (f^[j]) y := by obtain ⟨u, hu⟩ := hO; omega
    have hle : 2^(j+b) ≤ k := Nat.le_mul_of_pos_right _ hpos
    have hjp : j+b < 2^(j+b) := Nat.lt_two_pow_self
    omega
  have hzero : B.coeff (2^s*k+a) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hle : k ≤ 2^s*k := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hc := congrArg (PowerSeries.coeff (2^s*k+a)) hB
  simp only [map_sum, Polynomial.coeff_coe] at hc
  rw [hzero] at hc
  have hsliced : (∑ i ∈ Finset.range d, (P i).coeff a *
      PowerSeries.coeff k (history f y ^ (2^i))) = 0 := by
    rw [← hc]
    apply Finset.sum_congr rfl
    intro i hi
    exact (coeff_poly_mul_frobSlice (P i) (history f y ^ (2^i)) s a k
      (hdeg i (Finset.mem_range.mp hi)) haM).symm
  by_contra hno
  have hsingle (i : ℕ) (hi : i ∈ Finset.range d) (hne : i ≠ b) :
      (P i).coeff a * PowerSeries.coeff k (history f y ^ (2^i)) = 0 := by
    rw [coeff_history_pow_event, if_neg, mul_zero]
    rintro ⟨l, hl, he⟩
    obtain ⟨hclock, hstate⟩ := odd_dyadic_unique hl hO he
    have hd := Finset.mem_range.mp hi
    have heq : (f^[l+s]) n = (f^[j+s]) n := by
      simpa only [Function.iterate_add_apply] using hstate
    rcases lt_or_gt_of_ne (show l ≠ j by omega) with hlt | hgt
    · exact hno (shortReturn_of_pair f n (by omega : l+s < j+s) (by omega) heq)
    · exact hno (shortReturn_of_pair f n (by omega : j+s < l+s) (by omega) heq.symm)
  rw [Finset.sum_eq_single b hsingle (by simp [hb]), coeff_history_pow_event, if_pos
    (show ∃ l, Odd ((f^[l]) y) ∧ 2^(l+b)*(f^[l]) y = k from ⟨j,hO,rfl⟩), mul_one] at hsliced
  exact ha hsliced

end Langlands.History
