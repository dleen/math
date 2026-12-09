import DleenMath.NegativeHaarDrift.RawWord
import Mathlib.RingTheory.LaurentSeries

/-! # Algebraicity and nonrationality of the actual sparse raw series -/
namespace DleenMath.NegativeHaarDrift.ExactRaw
open Polynomial Finset
open scoped Classical LaurentSeries RatFunc
variable {k : Type*} [Field k]

/-- A polynomial-sized neighborhood of a sufficiently late one contains
no other one. This gives nonrationality over any coefficient field. -/
theorem isolated_one {p K d r s j : ℕ} (hp : 2 ≤ p) (hK : 0 < K)
    (hd : d < p ^ K) (hr : r ≤ d) (hj : j ≤ d)
    (h : r + s = position p K + j) (hs : (digit p s : k) = 1) :
    r = j ∧ s = position p K := by
  obtain ⟨i, rfl⟩ := (digit_eq_one_iff p s).mp hs
  have hm := position_strictMono hp
  have hi : i = K := by
    by_contra hi
    rcases lt_or_gt_of_ne hi with hi | hi
    · have hpred : K - 1 + 1 = K := by omega
      have hle := hm.monotone (show i ≤ K - 1 by omega)
      have hgap := position_gap p (K - 1)
      rw [hpred] at hgap
      omega
    · have hle := hm.monotone (show K + 1 ≤ i by omega)
      have hgap := position_gap p K
      have hpow : p ^ K ≤ p ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  subst i
  exact ⟨by omega, rfl⟩

/-- No nonzero polynomial denominator can turn the sparse series into a
polynomial. This is stronger than finite-field nonperiodicity. -/
theorem no_polynomial_denominator {p : ℕ} (hp : 2 ≤ p) (P Q : k[X]) (hQ : Q ≠ 0) :
    (Q : PowerSeries k) * series p ≠ (P : PowerSeries k) := by
  intro h
  let d := Q.natDegree
  let K := P.natDegree + d + 2
  have hK : 0 < K := by dsimp [K]; omega
  have hpow : d < p ^ K := by
    have hh : K < p ^ K := Nat.lt_pow_self (by omega)
    dsimp [K] at *
    omega
  let n := position p K + d
  have hn : P.natDegree < n := by
    have hh := position_ge_index hp K
    dsimp [K, n] at *
    omega
  have hcoeff : PowerSeries.coeff n ((Q : PowerSeries k) * series p) = Q.coeff d := by
    rw [PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (d, position p K)]
    · simp [digit_position]
    · intro x hx hne
      obtain ⟨r, s⟩ := x
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      simp only [Polynomial.coeff_coe, coeff_series]
      by_cases hr : r ≤ d
      · rcases digit_zero_or_one (k := k) p s with hs | hs
        · rw [hs, mul_zero]
        · obtain ⟨hr', hs'⟩ := isolated_one hp hK hpow hr (le_refl d) he hs
          exact (hne (Prod.ext hr' hs')).elim
      · rw [coeff_eq_zero_of_natDegree_lt (by dsimp [d] at hr; omega), zero_mul]
    · intro hnot
      apply (hnot ?_).elim
      apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      dsimp [n]
      omega
  have hz := congrArg (PowerSeries.coeff n) h
  rw [hcoeff, Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt hn] at hz
  exact (leadingCoeff_ne_zero.mpr hQ) hz

/-- Nonrationality in the literal Laurent-series embedding of `k(t)`. -/
theorem series_not_rational {p : ℕ} (hp : 2 ≤ p) :
    ¬ ∃ r : RatFunc k, (r : LaurentSeries k) = ((series p : PowerSeries k) : LaurentSeries k) := by
  rintro ⟨r, hr⟩
  apply no_polynomial_denominator hp r.num r.denom r.denom_ne_zero
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)
  simp only [map_mul, RatFunc.coe_coe]
  rw [← hr]
  have hd : algebraMap k[X] (RatFunc k) r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  have he : algebraMap k[X] (RatFunc k) r.denom * r = algebraMap k[X] (RatFunc k) r.num := by
    have hf : r = algebraMap k[X] (RatFunc k) r.num / algebraMap k[X] (RatFunc k) r.denom :=
      r.num_div_denom.symm
    calc
      _ = algebraMap k[X] (RatFunc k) r.denom *
          (algebraMap k[X] (RatFunc k) r.num / algebraMap k[X] (RatFunc k) r.denom) :=
        congrArg (fun z : RatFunc k => algebraMap k[X] (RatFunc k) r.denom * z) hf
      _ = _ := by field_simp
  simpa only [map_mul, RatFunc.coePolynomial] using
    congrArg (algebraMap (RatFunc k) (LaurentSeries k)) he

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

/-- The raw series is algebraic over the rational function field, in the
standard Laurent-series realization. -/
theorem series_algebraic : IsAlgebraic (RatFunc k)
    ((series p : PowerSeries k) : LaurentSeries k) := by
  let F : (RatFunc k)[X] := C (RatFunc.X ^ p) * X ^ p - X + 1
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hF : F ≠ 0 := by
    intro hz
    have hh := congrArg (fun f : (RatFunc k)[X] => f.coeff 1) hz
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_one, Nat.one_ne_zero,
      ite_false, show (1 : ℕ) ≠ p by omega, mul_zero, zero_sub, sub_zero, add_zero,
      Polynomial.coeff_zero] at hh
    exact neg_ne_zero.mpr one_ne_zero hh
  refine ⟨F, hF, ?_⟩
  have he := congrArg (HahnSeries.ofPowerSeries ℤ k) (series_equation (k := k) p)
  simp only [map_add, map_one, map_mul, map_pow] at he
  have hx : algebraMap (RatFunc k) (LaurentSeries k) RatFunc.X =
      (HahnSeries.ofPowerSeries ℤ k) PowerSeries.X := by
    simp [RatFunc.coe_X, PowerSeries.coe_X]
  simp only [F, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, map_one, hx]
  linear_combination -he

end DleenMath.NegativeHaarDrift.ExactRaw
