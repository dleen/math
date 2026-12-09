import CollatzPosDens.Main.Main
import CollatzPosDens.Main.MainJoint
import CollatzPosDens.Main.EndpointJoint
import CollatzPosDens.Main.EndpointNotThreeDvd
import DleenCollatz.TaoBridge

/-!
# Explicit Positive Lower Density for Collatz Convergence (Mazur / AxiomMath Bridge)

Thin bridge importing the Lean `v4.36.0` fork of `AxiomMath/CollatzPositiveDensity`
(`dleen/CollatzPositiveDensity`, branch `codex/lean-4.36.0`) as a `[[require]]`
package with zero vendored source files in `dleen/math`.

Provides Lech Mazur's unconditional explicit positive lower density for Collatz
convergence in logarithmic time — both for target `1` and for arbitrary targets
coprime to `6` or not divisible by `3` — aligned with `Collatz.TaoBridge` /
ordinary Collatz dynamics.
-/

namespace Collatz.MazurPositiveDensityBridge

open Finset

/-- `CollatzPosDens`'s `collatz` map agrees pointwise with `TaoCollatz.col`. -/
theorem collatz_eq_tao_col (n : ℕ) : collatz n = TaoCollatz.col n := by
  unfold collatz TaoCollatz.col
  split_ifs <;> omega

/-- Iterates of `CollatzPosDens.collatz` agree pointwise with `TaoCollatz.col`. -/
theorem collatz_iterate_eq_tao (k n : ℕ) :
    collatz^[k] n = TaoCollatz.col^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, collatz_eq_tao_col]
    exact ih _

/-- Unconditional explicit positive lower density for reaching `1` in `⌊10.46 log n⌋`
ordinary Collatz steps (`c = 1 / 2^(2^(2^163))`). -/
theorem explicit_positive_density_reaches_one (N : ℕ) :
    ⌊collatzDensity * N⌋₊ ≤
      #{n ∈ range N |
        ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} :=
  positive_density_collatz_reaches_one N

/-- Joint ordinary (`⌊10.46 log n⌋`) and accelerated Syracuse (`⌊3.4881 log n⌋`)
positive lower density for odd starts reaching `1`. -/
theorem explicit_positive_density_joint_reaches_one (N : ℕ) :
    ⌊collatzDensity * N⌋₊ ≤
      #{n ∈ range N | Odd n ∧
        ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
        ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  positive_density_collatz_and_collatzAccel_reaches_one N

/-- Generalized explicit positive lower density for reaching any target `t` coprime to `6`. -/
theorem explicit_positive_density_reaches_coprime_six
    {t : ℕ} (ht : t.Coprime 6) (N : ℕ) :
    ⌊collatzDensityDep t * N⌋₊ ≤
      #{n ∈ range N | Odd n ∧
        ReachWithin collatz t n ⌊(10.46 : ℝ) * Real.log (n / t)⌋₊ ∧
        ReachWithin collatzAccel t n ⌊(3.4881 : ℝ) * Real.log (n / t)⌋₊} :=
  positive_density_collatz_and_collatzAccel_reaches_of_coprime_six ht N

/-- Generalized explicit positive lower density for reaching any target `t` not divisible by `3`. -/
theorem explicit_positive_density_reaches_not_three_dvd
    {t : ℕ} (ht : ¬3 ∣ t) (N : ℕ) :
    ⌊collatzDensityDep t * N⌋₊ ≤
      #{n ∈ range N | Odd n ∧
        ReachWithin collatz t n ⌊(10.46 : ℝ) * Real.log (n / t)⌋₊ ∧
        ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
          ⌊(3.4881 : ℝ) * Real.log (n / t)⌋₊} :=
  positive_density_collatz_and_collatzAccel_reaches_of_not_three_dvd ht N

end Collatz.MazurPositiveDensityBridge
