import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Relative first-passage transfer

The analytic first-passage estimate is an explicit hypothesis. This module
checks common-mass elimination and summable-error propagation; it does not
assert that a Collatz passage law satisfies those hypotheses.
-/

noncomputable section
open scoped BigOperators

namespace Collatz.RelativePassageTransfer

/-- Eliminate a common reference mass without replacing a relative error by
an absolute error. No sign assumption on the reference mass is needed. -/
theorem common_mass_comparison {p q H ε b : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hp : |p - H| ≤ ε * H + b) (hq : |q - H| ≤ ε * H + b) :
    (1 - ε) * q ≤ (1 + ε) * p + 2 * b := by
  have hp' := (abs_le.mp hp).1
  have hq' := (abs_le.mp hq).2
  have h₁ := mul_le_mul_of_nonneg_left hp' (show 0 ≤ 1 + ε by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hq' (show 0 ≤ 1 - ε by linarith)
  nlinarith

/-- A convenient uniform coefficient when the relative error is at most a half. -/
theorem common_mass_step {p q H ε b : ℝ}
    (hp0 : 0 ≤ p) (hb : 0 ≤ b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hp : |p - H| ≤ ε * H + b) (hq : |q - H| ≤ ε * H + b) :
    q ≤ (1 + 4 * ε) * p + 4 * b := by
  have hc := common_mass_comparison hε0 (by linarith : ε ≤ 1) hp hq
  by_cases hqp : q ≤ p
  · nlinarith [mul_nonneg hε0 hp0]
  · have hpos : 0 ≤ (1 / 2 - ε) * (q - p) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- The finite propagation bound is precisely discrete Grönwall. -/
theorem recurrence_bound {u a b : ℕ → ℝ} (hu0 : 0 ≤ u 0)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hstep : ∀ j, u (j + 1) ≤ (1 + a j) * u j + b j) (N : ℕ) :
    u N ≤ (u 0 + ∑ j ∈ Finset.range N, b j) *
      Real.exp (∑ j ∈ Finset.range N, a j) := by
  simpa using discrete_gronwall hu0 (fun j _ => hstep j)
    (fun j _ => ha j) (fun j _ => hb j) (Nat.zero_le N)

/-- Summability replaces any particular rate or geometric scale schedule. -/
theorem recurrence_summable {u a b : ℕ → ℝ} (hu0 : 0 ≤ u 0)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hsa : Summable a) (hsb : Summable b)
    (hstep : ∀ j, u (j + 1) ≤ (1 + a j) * u j + b j) (N : ℕ) :
    u N ≤ (u 0 + ∑' j, b j) * Real.exp (∑' j, a j) := by
  have haN := hsa.sum_le_tsum (Finset.range N) (fun j _ => ha j)
  have hbN := hsb.sum_le_tsum (Finset.range N) (fun j _ => hb j)
  have htotal : 0 ≤ u 0 + ∑' j, b j := add_nonneg hu0 (tsum_nonneg hb)
  calc
    u N ≤ (u 0 + ∑ j ∈ Finset.range N, b j) *
        Real.exp (∑ j ∈ Finset.range N, a j) := recurrence_bound hu0 ha hb hstep N
    _ ≤ (u 0 + ∑' j, b j) * Real.exp (∑' j, a j) := by gcongr

/-- Common reference masses may vary at every step; only the error budgets
are accumulated. -/
theorem common_mass_chain {f H ε b : ℕ → ℝ}
    (hf : ∀ j, 0 ≤ f j) (hb : ∀ j, 0 ≤ b j)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1 / 2)
    (hp : ∀ j, |f j - H j| ≤ ε j * H j + b j)
    (hq : ∀ j, |f (j + 1) - H j| ≤ ε j * H j + b j) (N : ℕ) :
    f N ≤ (f 0 + 4 * ∑ j ∈ Finset.range N, b j) *
      Real.exp (4 * ∑ j ∈ Finset.range N, ε j) := by
  have hstep j := common_mass_step (hf j) (hb j) (hε0 j) (hε1 j) (hp j) (hq j)
  simpa [Finset.mul_sum] using recurrence_bound (hf 0)
    (fun j => mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hε0 j))
    (fun j => mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hb j)) hstep N

/-- The uniform common-mass bound, with no fixed decay exponent assumed. -/
theorem common_mass_chain_summable {f H ε b : ℕ → ℝ}
    (hf : ∀ j, 0 ≤ f j) (hb : ∀ j, 0 ≤ b j)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1 / 2)
    (hsε : Summable ε) (hsb : Summable b)
    (hp : ∀ j, |f j - H j| ≤ ε j * H j + b j)
    (hq : ∀ j, |f (j + 1) - H j| ≤ ε j * H j + b j) (N : ℕ) :
    f N ≤ (f 0 + 4 * ∑' j, b j) * Real.exp (4 * ∑' j, ε j) := by
  have heN := hsε.sum_le_tsum (Finset.range N) (fun j _ => hε0 j)
  have hbN := hsb.sum_le_tsum (Finset.range N) (fun j _ => hb j)
  have htotal : 0 ≤ f 0 + 4 * ∑' j, b j :=
    add_nonneg (hf 0) (mul_nonneg (by norm_num) (tsum_nonneg hb))
  calc
    f N ≤ (f 0 + 4 * ∑ j ∈ Finset.range N, b j) *
        Real.exp (4 * ∑ j ∈ Finset.range N, ε j) :=
      common_mass_chain hf hb hε0 hε1 hp hq N
    _ ≤ (f 0 + 4 * ∑' j, b j) * Real.exp (4 * ∑' j, ε j) := by gcongr

end Collatz.RelativePassageTransfer
