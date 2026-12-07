import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

/-!
# Support of polynomials with constant positive Hasse derivatives

The coefficient of degree `k-r` in the `r`th Hasse derivative is
`choose k r * coeff k`. If every positive Hasse derivative is constant,
every interior binomial coefficient at a nonzero supported degree vanishes
in the coefficient field. Lucas's theorem then makes that degree a power
of the characteristic.
-/

open Polynomial

namespace Langlands.AdditiveSupport

variable {R : Type*} [Field R]

/-- Constant positive Hasse derivatives force each positive supported degree
to be a pure power of the prime characteristic. -/
theorem coeff_eq_prime_pow_of_hasseDeriv_eq_C (p : ℕ) [Fact p.Prime] [CharP R p]
    (m : R[X]) (h : ∀ r : ℕ, 0 < r → ∃ c : R, hasseDeriv r m = C c)
    (k : ℕ) (hk : k ≠ 0) (hcoeff : m.coeff k ≠ 0) :
    k = p ^ multiplicity p k := by
  apply Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (Nat.pos_of_ne_zero hk)
  intro r hr
  have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
  have hrk : r < k := by
    have := (Finset.mem_Icc.mp hr).2
    omega
  obtain ⟨c, hc⟩ := h r hrpos
  have he := congrArg (fun q : R[X] => q.coeff (k - r)) hc
  rw [hasseDeriv_coeff, Nat.sub_add_cancel hrk.le,
    coeff_C_of_ne_zero (Nat.sub_ne_zero_of_lt hrk)] at he
  have hchoose : (k.choose r : R) = 0 := (mul_eq_zero.mp he).resolve_right hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp hchoose)

/-- The characteristic-two support statement, valid in particular over
the rational function field `RatFunc (ZMod 2)`. -/
theorem coeff_eq_two_pow_of_hasseDeriv_eq_C [CharP R 2]
    (m : R[X]) (h : ∀ r : ℕ, 0 < r → ∃ c : R, hasseDeriv r m = C c)
    (k : ℕ) (hk : k ≠ 0) (hcoeff : m.coeff k ≠ 0) :
    ∃ i : ℕ, k = 2 ^ i :=
  ⟨multiplicity 2 k, coeff_eq_prime_pow_of_hasseDeriv_eq_C 2 m h k hk hcoeff⟩

/-- A nonconstant polynomial with constant positive Hasse derivatives has
degree a power of two in characteristic two. -/
theorem natDegree_eq_two_pow_of_hasseDeriv_eq_C [CharP R 2]
    (m : R[X]) (h : ∀ r : ℕ, 0 < r → ∃ c : R, hasseDeriv r m = C c)
    (hdeg : 0 < m.natDegree) : ∃ i : ℕ, m.natDegree = 2 ^ i := by
  apply coeff_eq_two_pow_of_hasseDeriv_eq_C m h m.natDegree hdeg.ne'
  rw [coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  intro hz
  simp [hz] at hdeg

end Langlands.AdditiveSupport
