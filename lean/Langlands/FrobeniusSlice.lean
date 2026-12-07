import Langlands.History
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic

/-!
# Coefficient slices of Frobenius powers

A polynomial of degree below `M` occupies one complete block of residues modulo
`M`. Multiplication by a series expanded by `M` therefore extracts one coefficient
without overlap. Over `F₂`, expansion by `2 ^ s` is the `s`-fold Frobenius.
-/

namespace Langlands.History

/-- A polynomial shorter than an expansion block cannot mix its residue slices. -/
theorem coeff_poly_mul_expand (P : Polynomial F₂) (v : Series) (M a k : ℕ)
    (hM : 0 < M) (hP : P.natDegree < M) (ha : a < M) :
    PowerSeries.coeff (M * k + a)
      ((P : Series) * PowerSeries.expand M (Nat.ne_of_gt hM) v) =
        P.coeff a * PowerSeries.coeff k v := by
  classical
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (a, M * k)]
  · simp only [Polynomial.coeff_coe, PowerSeries.coeff_expand_mul]
  · intro b hb hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
    by_cases hdegree : P.natDegree < b.1
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hdegree]
    · have hbM : b.1 < M := lt_of_le_of_lt (Nat.le_of_not_gt hdegree) hP
      have hnot : ¬ M ∣ b.2 := by
        rintro ⟨q, hq⟩
        have hmod := congrArg (fun n => n % M) hsum
        have hba : b.1 = a := by
          simpa [hq, Nat.add_mod, Nat.mod_eq_of_lt hbM, Nat.mod_eq_of_lt ha] using hmod
        have hbk : b.2 = M * k := by omega
        exact hne (Prod.ext hba hbk)
      rw [PowerSeries.coeff_expand_of_not_dvd M (Nat.ne_of_gt hM) v hnot, mul_zero]
  · intro h
    exact False.elim (h (by simp [Nat.add_comm]))

/-- Over the two-element field, iterated Frobenius expands the exponents. -/
theorem frobenius_pow_eq_expand (v : Series) (s : ℕ) :
    v ^ (2 ^ s) = PowerSeries.expand (2 ^ s) (pow_ne_zero s (by decide)) v := by
  have hf : iterateFrobenius F₂ 2 s = RingHom.id F₂ := by
    ext c
    exact ZMod.pow_card_pow c
  have h := MvPowerSeries.map_iterateFrobenius_expand (σ := Unit) (R := F₂)
    2 (by decide) v s
  simpa only [hf, MvPowerSeries.map_id, RingHom.id_apply, PowerSeries.expand] using h.symm

/-- A coefficient in a short polynomial times a Frobenius power reads precisely
one polynomial coefficient and one coefficient of the original series. -/
theorem coeff_poly_mul_frobSlice (P : Polynomial F₂) (v : Series) (s a k : ℕ)
    (hP : P.natDegree < 2 ^ s) (ha : a < 2 ^ s) :
    PowerSeries.coeff (2 ^ s * k + a) ((P : Series) * v ^ (2 ^ s)) =
      P.coeff a * PowerSeries.coeff k v := by
  rw [frobenius_pow_eq_expand]
  exact coeff_poly_mul_expand P v (2 ^ s) a k (by positivity) hP ha

end Langlands.History
