import Mathlib

/-!
# Explicit geometric source potential

These deterministic formulas provide a bounded nonnegative half-line potential
for the source `(s + 4) * (19 / 20) ^ (s - 1)` at positive natural levels.
They make no stochastic assertion and have no dependency on the pair kernel.
-/

namespace Collatz.ShortcutPair.Geometric

noncomputable def rho : ℝ := 19 / 20

noncomputable def source (s : ℕ) : ℝ := ((s : ℝ) + 4) * rho ^ (s - 1)

noncomputable def potential (s : ℕ) : ℝ :=
  34400 - (800 * (s : ℝ) + 34400) * rho ^ s

theorem rho_pos : 0 < rho := by norm_num [rho]

theorem rho_lt_one : rho < 1 := by norm_num [rho]

theorem rho_nonneg : 0 ≤ rho := le_of_lt rho_pos

theorem rho_le_one : rho ≤ 1 := le_of_lt rho_lt_one

theorem rho_pow_le_one (s : ℕ) : rho ^ s ≤ 1 :=
  pow_le_one₀ rho_nonneg rho_le_one

@[simp]
theorem potential_zero : potential 0 = 0 := by norm_num [potential]

@[simp]
theorem potential_one : potential 1 = 960 := by norm_num [potential, rho]

/-- Every potential increment is an explicit positive geometric term. -/
theorem potential_increment (s : ℕ) :
    potential (s + 1) - potential s = rho ^ s * (40 * (s : ℝ) + 960) := by
  simp only [potential, pow_succ, Nat.cast_add, Nat.cast_one]
  unfold rho
  ring

theorem potential_monotone : Monotone potential := by
  apply monotone_nat_of_le_succ
  intro s
  apply sub_nonneg.mp
  rw [potential_increment]
  exact mul_nonneg (pow_nonneg rho_nonneg s) (by positivity)

theorem potential_nonneg (s : ℕ) : 0 ≤ potential s := by
  have h := potential_monotone (Nat.zero_le s)
  simpa using h

theorem potential_le_bound (s : ℕ) : potential s ≤ 34400 := by
  unfold potential
  have h : 0 ≤ (800 * (s : ℝ) + 34400) * rho ^ s :=
    mul_nonneg (by positivity) (pow_nonneg rho_nonneg s)
  linarith

theorem potential_ge_960 {s : ℕ} (hs : 0 < s) : 960 ≤ potential s := by
  have h := potential_monotone (show 1 ≤ s by omega)
  simpa using h

theorem source_nonneg (s : ℕ) : 0 ≤ source s := by
  exact mul_nonneg (by positivity) (pow_nonneg rho_nonneg (s - 1))

theorem rho_pow_pred {s : ℕ} (hs : 0 < s) :
    rho ^ s = rho ^ (s - 1) * rho := by
  conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ s by omega)]
  rw [pow_succ]

/-- The source recurrence is restricted to positive levels. -/
theorem source_recurrence {s : ℕ} (hs : 0 < s) :
    source (s + 1) = rho * source s + rho ^ s := by
  unfold source
  rw [Nat.add_sub_cancel, rho_pow_pred hs]
  push_cast
  ring

theorem source_succ_le_twenty (s : ℕ) : source (s + 1) ≤ 20 := by
  induction s with
  | zero => norm_num [source]
  | succ s ih =>
    rw [source_recurrence (show 0 < s + 1 by omega)]
    have hmul := mul_le_mul_of_nonneg_left ih rho_nonneg
    calc
      rho * source (s + 1) + rho ^ (s + 1) ≤ rho * 20 + 1 :=
        add_le_add hmul (rho_pow_le_one (s + 1))
      _ = 20 := by norm_num [rho]

theorem source_le_twenty {s : ℕ} (hs : 0 < s) : source s ≤ 20 := by
  have h := source_succ_le_twenty (s - 1)
  simpa [Nat.sub_add_cancel (show 1 ≤ s by omega)] using h

/-- Exact Poisson equation for the explicit potential on positive levels. -/
theorem potential_laplacian {s : ℕ} (hs : 0 < s) :
    potential s - (potential (s - 1) + potential (s + 1)) / 2 =
      ((s : ℝ) + 4) * rho ^ (s - 1) := by
  have hprev := potential_increment (s - 1)
  have hnext := potential_increment s
  rw [Nat.sub_add_cancel (show 1 ≤ s by omega)] at hprev
  have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one]
  rw [hcast] at hprev
  rw [rho_pow_pred hs] at hnext
  norm_num [rho] at hprev hnext ⊢
  nlinarith

/-- The explicit potential dominates the source used in the holding correction. -/
theorem source_le_potential {s : ℕ} (hs : 0 < s) : source s ≤ potential s := by
  have hsource := source_le_twenty hs
  have hpotential := potential_ge_960 hs
  linarith

theorem holding_correction_nonneg {s : ℕ} (hs : 0 < s) :
    0 ≤ potential s - ((s : ℝ) + 4) * rho ^ (s - 1) := by
  exact sub_nonneg.mpr (source_le_potential hs)

#print axioms rho_pos
#print axioms rho_lt_one
#print axioms rho_nonneg
#print axioms rho_le_one
#print axioms rho_pow_le_one
#print axioms potential_zero
#print axioms potential_one
#print axioms potential_increment
#print axioms potential_monotone
#print axioms potential_nonneg
#print axioms potential_le_bound
#print axioms potential_ge_960
#print axioms source_nonneg
#print axioms rho_pow_pred
#print axioms source_recurrence
#print axioms source_succ_le_twenty
#print axioms source_le_twenty
#print axioms potential_laplacian
#print axioms source_le_potential
#print axioms holding_correction_nonneg

end Collatz.ShortcutPair.Geometric
