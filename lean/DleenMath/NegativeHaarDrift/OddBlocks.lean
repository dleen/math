import DleenMath.NegativeHaarDrift.BlockReturn

/-! # Degree accounting in odd-characteristic Frobenius blocks -/
namespace DleenMath.NegativeHaarDrift
open Polynomial Finset
open scoped Classical
variable {k : Type*} [Field k]

theorem W_iterate_natDegree {μ : k} (hμ : μ ≠ 0) (e : k[X]) (he : 0 < e.natDegree) (n : ℕ) :
    ((W μ)^[n] e).natDegree = e.natDegree + climbCount μ n e := by
  induction n generalizing e with
  | zero => simp [climbCount]
  | succ n ih =>
    rw [Function.iterate_succ_apply,
      ih (W μ e) (by rw [W_natDegree hμ he]; omega), W_natDegree hμ he, climbCount]
    omega

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

/-- Reduction of the exponent by absorbing a Frobenius factor into `A`. -/
theorem normalize_block_exponent (hp : Odd p) (b : ℕ) (hb : b ≤ p - 2) (A : k[X]) :
    ∃ b' : ℕ, ∃ A' : k[X], b' ≤ p - 2 ∧ b' + 1 = (2 * (b + 1)) % p ∧
      X * (1 + X) ^ (2 * b + 1) * expand k p A = X * (1 + X) ^ b' * expand k p A' := by
  have hp2 := (Fact.out : Nat.Prime p).two_le
  have hne : 2 * b + 1 ≠ p - 1 := by
    obtain ⟨q, hq⟩ := hp
    omega
  by_cases hsmall : 2 * b + 1 < p
  · refine ⟨2 * b + 1, A, by omega, ?_, rfl⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · refine ⟨2 * b + 1 - p, (1 + X) * A, by omega, ?_, ?_⟩
    · have h2 : 2 * (b + 1) = (2 * b + 1 - p + 1) + p := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [map_mul, map_add, map_one, expand_X]
      have hf : (1 + X : k[X]) ^ p = 1 + X ^ p := by
        simpa using add_pow_char (1 : k[X]) X p
      rw [← hf]
      have he : 2 * b + 1 = (2 * b + 1 - p) + p := by omega
      conv_lhs => rw [he, pow_add]
      ring

/-- Equation `block-degree` before taking the periodic average: `h` counts
nonzero blocks, `l` counts zero blocks, and the exact climb gain is their
stated sum. -/
theorem odd_block_degree_accounting (hp : Odd p) (j : ℕ) :
    ∃ h l b : ℕ, ∃ A : k[X], h + l = j ∧ b ≤ p - 2 ∧ b + 1 = 2 ^ h % p ∧
      (W (1 : k))^[p * j] X = X * (1 + X) ^ b * expand k p A ∧
      ((W (1 : k))^[p * j] X).natDegree =
        1 + (∑ i ∈ range h, 2 ^ i % p) + p * l := by
  have hp2 := (Fact.out : Nat.Prime p).two_le
  induction j with
  | zero =>
    refine ⟨0, 0, 0, 1, rfl, by omega, ?_, ?_, ?_⟩ <;> simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
  | succ j ih =>
    obtain ⟨h, l, b, A, hj, hb, hr, he, hd⟩ := ih
    have hpos : 0 < ((W (1 : k))^[p * j] X).natDegree :=
      W_iterate_positive (by simp) (by simp) _
    have hdeg := W_iterate_natDegree (μ := (1 : k)) (by simp) _ hpos p
    have hit : (W (1 : k))^[p * (j + 1)] X =
        (W 1)^[p] ((W 1)^[p * j] X) := by
      rw [show p * (j + 1) = p + p * j by ring, Function.iterate_add_apply]
    by_cases hc : A.coeff 0 = 0
    · obtain ⟨hout, hcount⟩ := p_step_return_zero p b A hc
      refine ⟨h, l + 1, b, (1 + X) ^ 2 * divX A, by omega, hb, hr, ?_, ?_⟩
      · rw [hit, he, hout]
      · rw [hit, hdeg, he, hcount, ← he, hd]
        ring
    · obtain ⟨hout, hcount⟩ := p_step_return_nonzero p b hb A hc
      obtain ⟨b', A', hb', hr', he'⟩ :=
        normalize_block_exponent p hp b hb (C (A.coeff 0) + (1 + X) * divX A)
      refine ⟨h + 1, l, b', A', by omega, hb', ?_, ?_, ?_⟩
      · rw [hr', hr, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ', Nat.mul_comm]
      · rw [hit, he, hout, he']
      · rw [hit, hdeg, he, hcount, ← he, hd, sum_range_succ, ← hr]
        omega

end DleenMath.NegativeHaarDrift
