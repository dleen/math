import Langlands.FrobeniusSlice

/-!
# Finite Frobenius coefficient separation

Frobenius powers of Laurent series are supported on integer exponents divisible
by the Frobenius exponent. This detects the constants in the intersection of all
iterated Frobenius images without an infinite Taylor substitution.
-/

open scoped LaurentSeries

namespace Langlands.History

/-- Embedded Frobenius powers of ordinary series have no coefficients outside
the corresponding integer exponent lattice. -/
theorem coeff_series_frobenius_of_not_dvd (v : Series) (s : ℕ) (e : ℤ)
    (he : ¬ (2 ^ s : ℤ) ∣ e) :
    (((v : Laurent) ^ (2 ^ s)).coeff e) = 0 := by
  rw [← map_pow, frobenius_pow_eq_expand, PowerSeries.coeff_coe]
  split_ifs with hneg
  · rfl
  · apply PowerSeries.coeff_expand_of_not_dvd
    intro hd
    apply he
    rw [Int.eq_natAbs_of_nonneg (by omega : 0 ≤ e)]
    exact_mod_cast hd

/-- Every Laurent Frobenius power is supported on the corresponding integer
exponent lattice, including at negative exponents. -/
theorem coeff_laurent_frobenius_of_not_dvd (v : Laurent) (s : ℕ) (e : ℤ)
    (he : ¬ (2 ^ s : ℤ) ∣ e) : (v ^ (2 ^ s)).coeff e = 0 := by
  have hv := LaurentSeries.single_order_mul_powerSeriesPart v
  rw [← hv, mul_pow, HahnSeries.single_pow]
  simp only [one_pow, nsmul_eq_mul, HahnSeries.coeff_single_mul, one_mul]
  apply coeff_series_frobenius_of_not_dvd
  intro hd
  apply he
  have hbase : (2 ^ s : ℤ) ∣ (2 ^ s : ℕ) * v.order := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact dvd_mul_right (2 ^ s : ℤ) v.order
  have htotal := dvd_add hd hbase
  rw [sub_add_cancel] at htotal
  exact htotal

/-- An element admitting all iterated Frobenius roots is a constant Laurent
series. -/
theorem frobenius_inf_constants (x : Laurent)
    (h : ∀ s : ℕ, ∃ y : Laurent, x = y ^ (2 ^ s)) :
    ∃ c : F₂, x = HahnSeries.C c := by
  refine ⟨x.coeff 0, ?_⟩
  apply HahnSeries.ext
  funext e
  by_cases he : e = 0
  · subst e
    simp
  · have hbound : e.natAbs < 2 ^ e.natAbs := Nat.lt_two_pow_self
    have hnot : ¬ (2 ^ e.natAbs : ℤ) ∣ e := by
      intro hd
      apply he
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      simpa using hbound
    obtain ⟨y, hy⟩ := h e.natAbs
    rw [hy, coeff_laurent_frobenius_of_not_dvd y e.natAbs e hnot]
    simp [HahnSeries.C_apply, he]

/-- Distinct residues of integer exponents separate Laurent Frobenius powers. -/
theorem frobenius_residue_independent (s : ℕ) (c : Fin (2 ^ s) → Laurent)
    (h : ∑ i, HahnSeries.single (i.val : ℤ) 1 * c i ^ (2 ^ s) = 0) :
    ∀ i, c i = 0 := by
  classical
  intro i
  suffices hz : c i ^ (2 ^ s) = 0 by
    by_contra hci
    exact (pow_ne_zero _ hci) hz
  apply HahnSeries.ext
  funext e
  by_cases he : (2 ^ s : ℤ) ∣ e
  · have hh := congrArg (fun v : Laurent => v.coeff (e + i.val)) h
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hh
    rw [Finset.sum_eq_single i] at hh
    · simpa only [HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_right,
        HahnSeries.coeff_zero] using hh
    · intro j _ hji
      rw [HahnSeries.coeff_single_mul, one_mul]
      apply coeff_laurent_frobenius_of_not_dvd
      intro hd
      have hsub : (2 ^ s : ℤ) ∣ (i.val : ℤ) - j.val := by
        have htemp := dvd_sub hd he
        have hlin : e + (i.val : ℤ) - j.val - e = (i.val : ℤ) - j.val := by ring
        rw [hlin] at htemp
        exact htemp
      have hm := Int.modEq_of_dvd hsub
      have hiM : (i.val : ℤ) < (2 ^ s : ℤ) := by exact_mod_cast i.isLt
      have hjM : (j.val : ℤ) < (2 ^ s : ℤ) := by exact_mod_cast j.isLt
      have heq : (j.val : ℤ) = i.val := by
        simpa only [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg _) hjM,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) hiM] using hm
      apply hji
      apply Fin.ext
      exact_mod_cast heq
    · simp
  · rw [coeff_laurent_frobenius_of_not_dvd _ _ _ he, HahnSeries.coeff_zero]

end Langlands.History
