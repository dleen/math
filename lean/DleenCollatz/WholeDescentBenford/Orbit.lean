import Mathlib
import Collatz.Terras.Core.Defs
import Collatz.Terras.Parity.Residue
import Collatz.Terras.Density.NaturalDensity

/-!
# Paper 23: actual shortcut orbits and the first attained minimum

No convergence of Collatz orbits is assumed. All samples count starting indices,
so a forward block may read beyond the stopping time.
-/

namespace Collatz.WholeDescentBenford

open Function Finset

abbrev shortcut : ℕ → ℕ := Terras.accelerated
abbrev ordinary := Terras.standard
abbrev syracuse := Terras.oddOnly

def orbit (n k : ℕ) : ℕ := shortcut^[k] n

@[simp] theorem orbit_zero (n : ℕ) : orbit n 0 = n := rfl

@[simp] theorem orbit_succ (n k : ℕ) : orbit n (k + 1) = shortcut (orbit n k) :=
  iterate_succ_apply' _ _ _

theorem orbit_add (n k l : ℕ) : orbit n (k + l) = orbit (orbit n k) l := by
  simp only [orbit]
  rw [Nat.add_comm, iterate_add_apply]

theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < shortcut n := by
  change 0 < Terras.accelerated n
  by_cases he : Even n
  · rw [Terras.accelerated_eq_div_two_of_even he]
    have : n % 2 = 0 := Nat.even_iff.mp he
    omega
  · rw [Terras.accelerated_eq_three_mul_add_one_div_two_of_not_even he]
    omega

theorem orbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < orbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [orbit_succ]; exact shortcut_pos ih

private theorem exists_orbit_value (n : ℕ) : ∃ m, ∃ k, orbit n k = m :=
  ⟨n, 0, rfl⟩

/-- Minimum of the whole orbit, obtained by well-ordering, without a stopping conjecture. -/
noncomputable def minimum (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_orbit_value n)

theorem minimum_attained (n : ℕ) : ∃ k, orbit n k = minimum n :=
  by classical exact Nat.find_spec (exists_orbit_value n)

theorem minimum_le (n k : ℕ) : minimum n ≤ orbit n k :=
  by classical exact Nat.find_min' (exists_orbit_value n) ⟨k, rfl⟩

/-- First time at which the whole-orbit minimum is attained. -/
noncomputable def stop (n : ℕ) : ℕ := Nat.find (minimum_attained n)

@[simp] theorem orbit_stop (n : ℕ) : orbit n (stop n) = minimum n :=
  Nat.find_spec (minimum_attained n)

theorem ne_minimum_before_stop {n k : ℕ} (hk : k < stop n) :
    orbit n k ≠ minimum n := Nat.find_min (minimum_attained n) hk

theorem minimum_pos {n : ℕ} (hn : 0 < n) : 0 < minimum n := by
  rw [← orbit_stop]
  exact orbit_pos hn _

theorem minimum_odd {n : ℕ} (hn : 0 < n) : Odd (minimum n) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hl := minimum_le n (stop n + 1)
  rw [orbit_succ, orbit_stop] at hl
  change minimum n ≤ Terras.accelerated (minimum n) at hl
  rw [Terras.accelerated_eq_div_two_of_even he] at hl
  have hp := minimum_pos hn
  omega

/-- A repeat before the first minimum would move that minimum to an earlier time. -/
theorem orbit_injOn_before_minimum (n : ℕ) :
    Set.InjOn (orbit n) (Set.Iic (stop n)) := by
  have hstrict : ∀ i j, i < j → j ≤ stop n → orbit n i ≠ orbit n j := by
    intro i j hij hj heq
    have hbefore : i + (stop n - j) < stop n := by omega
    apply ne_minimum_before_stop hbefore
    rw [orbit_add, heq, ← orbit_add, Nat.add_sub_of_le hj, orbit_stop]
  intro i hi j hj heq
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hstrict i j hij hj heq).elim
  · exact hij
  · exact (hstrict j i hij hi heq.symm).elim

def parityWord (j n k : ℕ) : Fin j → Bool := Terras.parityPrefix j (orbit n k)

/-- Natural logarithmic mantissa, in any fixed real base. -/
noncomputable def mantissa (B : ℝ) (n : ℕ) : ℝ := Int.fract (Real.logb B n)

/-- Average over starts strictly before the first minimum; empty samples have value zero. -/
noncomputable def descentAverage (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ range (stop n), f (orbit n k)) / stop n

end Collatz.WholeDescentBenford
