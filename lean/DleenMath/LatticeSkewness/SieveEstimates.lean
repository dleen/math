import DleenMath.LatticeSkewness.Basic

/-!
# Elementary estimates used by the squarefree parameter sieve

These establish the small primorial and totient-loss steps. They do not yet
assert the existence of a surviving squarefree candidate in the short interval.
-/

namespace DleenMath.LatticeSkewness

open Filter
open scoped BigOperators Topology

noncomputable section

/-- The prime product in Lemma 7.1 is smaller than `x^(1/20)`.
This leaves more slack than the candidate-count argument needs. -/
theorem sieve_primorial_le {x : ℝ} (hx : 1 ≤ x) :
    (primorial ⌊Real.log x / 100⌋₊ : ℝ) ≤ x ^ (1 / 20 : ℝ) := by
  let z := ⌊Real.log x / 100⌋₊
  have hxpos : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hz : (z : ℝ) ≤ Real.log x / 100 := Nat.floor_le (by positivity)
  have hp : (0 : ℝ) < primorial z := by exact_mod_cast primorial_pos z
  have htheta : Real.log (primorial z : ℝ) ≤ Real.log 4 * z := by
    have he := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ z by positivity)
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at he
    exact he
  have hlog4 : Real.log 4 ≤ 5 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  apply (Real.log_le_log_iff hp (Real.rpow_pos_of_pos hxpos _)).mp
  rw [Real.log_rpow hxpos]
  calc
    Real.log (primorial z : ℝ) ≤ Real.log 4 * z := htheta
    _ ≤ 5 * (Real.log x / 100) := mul_le_mul hlog4 hz (by positivity) (by norm_num)
    _ = (1 / 20 : ℝ) * Real.log x := by ring

/-- The elementary lower estimate for the number of available primes. -/
theorem primeCounting_lower (n : ℕ) :
    ((n : ℝ) * Real.log 2 - Real.log (n + 1)) / Real.log n ≤ Nat.primeCounting n :=
  Chebyshev.pi_ge n

/-- A uniform eventual prime-counting upper estimate. -/
theorem primeCounting_upper : ∀ᶠ x : ℝ in atTop,
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x :=
  Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)

private theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h₀ : ∀ i ∈ s, 0 ≤ f i) (h₁ : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, (1 - f i) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hi := ih (fun i hi => h₀ i (Finset.mem_insert_of_mem hi))
      (fun i hi => h₁ i (Finset.mem_insert_of_mem hi))
    have hP : (∏ i ∈ s, (1 - f i)) ≤ 1 := Finset.prod_le_one₀
      (fun i hi => sub_nonneg.mpr (h₁ i (Finset.mem_insert_of_mem hi)))
      (fun i hi => by have := h₀ i (Finset.mem_insert_of_mem hi); linarith)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa := h₀ a (Finset.mem_insert_self a s)
    nlinarith

/-- The final totient-loss inequality in the proof of Lemma 7.1. -/
theorem totient_deficit_le_prime_reciprocals {n : ℕ} (hn : 0 < n) :
    1 - (n.totient : ℝ) / n ≤ ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ := by
  have ht : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hh := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv] using hh
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ht, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn']
  apply one_sub_prod_le_sum
  · intro p _
    positivity
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp'.one_le)

end

end DleenMath.LatticeSkewness
