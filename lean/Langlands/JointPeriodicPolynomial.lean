import Langlands.History
import Langlands.AdditiveSupport

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.JointPeriodicPolynomial

/-- Evaluating a polynomial supported at zero and the first `d` Frobenius
exponents separates its scalar part from its additive part. -/
theorem aeval_eq_constant_add_frobenius_sum
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (m : K[X]) (x : L) (d : ℕ)
    (hsupport : ∀ k, k ≠ 0 → m.coeff k ≠ 0 → ∃ i < d, k = 2 ^ i) :
    Polynomial.aeval x m = algebraMap K L (m.coeff 0) +
      ∑ i ∈ Finset.range d, algebraMap K L (m.coeff (2 ^ i)) * x ^ (2 ^ i) := by
  classical
  let t : Finset ℕ := (Finset.range d).image (fun i => 2 ^ i)
  have h0 : 0 ∉ t := by
    simp only [t, Finset.mem_image, Finset.mem_range, not_exists]
    intro i ⟨_, hi⟩
    exact (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0)) hi
  have hsub : m.support ⊆ insert 0 t := by
    intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    obtain ⟨i, hi, rfl⟩ := hsupport k hk0 (Polynomial.mem_support_iff.mp hk)
    simp only [Finset.mem_insert, t, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨i, hi, rfl⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have he : (∑ k ∈ m.support, algebraMap K L (m.coeff k) * x ^ k) =
      ∑ k ∈ insert 0 t, algebraMap K L (m.coeff k) * x ^ k := by
    apply Finset.sum_subset hsub
    intro k _ hk
    simp [Polynomial.notMem_support_iff.mp hk]
  rw [he, Finset.sum_insert h0]
  simp only [pow_zero, mul_one]
  congr 1
  dsimp only [t]
  rw [Finset.sum_image]
  intro i _ j _ hij
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hij

/-- A degree bound turns additive support into a bounded Frobenius index. -/
theorem bounded_support_of_hasse
    {K : Type*} [Field K] [CharP K 2]
    (g : K[X]) (d : ℕ) (hdeg : g.natDegree < 2 ^ d)
    (hhasse : ∀ k, 0 < k → ∃ c : K, Polynomial.hasseDeriv k g = Polynomial.C c) :
    ∀ k, k ≠ 0 → g.coeff k ≠ 0 → ∃ i < d, k = 2 ^ i := by
  intro k hk hc
  obtain ⟨i, hi⟩ := AdditiveSupport.coeff_eq_two_pow_of_hasseDeriv_eq_C g hhasse k hk hc
  refine ⟨i, ?_, hi⟩
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [← hi]
  exact (Polynomial.le_natDegree_of_ne_zero hc).trans_lt hdeg

open Langlands.History

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (algebraMap F₂ Laurent).injective 2

/-- An additive polynomial with prime-field coefficients commutes with every
Frobenius difference. This keeps its rational right side explicit. -/
theorem frobenius_difference_sum (c : ℕ → F₂) (x : Laurent) (d r : ℕ) :
    (∑ i ∈ Finset.range d, algebraMap F₂ Laurent (c i) * x ^ (2 ^ i)) ^ (2 ^ r) +
      (∑ i ∈ Finset.range d, algebraMap F₂ Laurent (c i) * x ^ (2 ^ i)) =
      ∑ i ∈ Finset.range d, algebraMap F₂ Laurent (c i) *
        (x ^ (2 ^ r) + x) ^ (2 ^ i) := by
  have hsum := map_sum (iterateFrobenius Laurent 2 r)
    (fun i => algebraMap F₂ Laurent (c i) * x ^ (2 ^ i)) (Finset.range d)
  simp only [iterateFrobenius_def] at hsum
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (algebraMap F₂ Laurent (c i)) ^ (2 ^ r) = algebraMap F₂ Laurent (c i) := by
    rw [← map_pow, ZMod.pow_card_pow]
  have hp : (x ^ (2 ^ i)) ^ (2 ^ r) = (x ^ (2 ^ r)) ^ (2 ^ i) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [mul_pow, hc, hp, add_pow_char_pow, mul_add]

end Langlands.JointPeriodicPolynomial
