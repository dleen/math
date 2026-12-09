import Collatz.ShortcutPairStopping
import Collatz.ShortcutPairMoments
import Collatz.ShortcutPairHolding

/-!
# A deterministic logarithmic burn-in interval

All expectations are the explicit finite averages over binary words. The
actual kernel's affine moment drift gives a uniform moment bound after an
explicit logarithmic number of steps. Its quadratic level drift gives the
corresponding square-root bound on the mean level, starting at level zero.
-/

namespace Collatz.ShortcutPair.Burnin

/-- Iterating the verified normalized-moment drift of the actual kernel. -/
theorem normalizedMoment_expect (n : ℕ) (p : State) :
    Binary.expect advance n Moments.normalizedMoment p ≤
      (99 / 100 : ℝ) ^ n * Moments.normalizedMoment p + 100 := by
  apply Binary.expect_drift_affine advance (a := (99 / 100 : ℝ)) (c := 100)
    (by norm_num) (by norm_num)
  intro q
  have hsource : (1 - (99 / 100 : ℝ)) * 100 = 1 := by norm_num
  simpa only [Binary.avg, hsource] using Moments.normalizedMoment_mean q

/-- The level's second moment grows at most linearly from level zero. -/
theorem level_square_expect_zero (n : ℕ) (D : ℤ) :
    Binary.expect advance n (fun p => (p.level : ℝ) ^ 2) ⟨0, D⟩ ≤ (n : ℝ) := by
  have h := Binary.expect_drift_constant advance (f := fun p => (p.level : ℝ) ^ 2) (a := 1)
    (fun p => by simpa only [Binary.avg] using Holding.advance_level_sq_mean_le p) n ⟨0, D⟩
  simpa using h

/-- Finite-average Jensen converts the quadratic level estimate into a mean estimate. -/
theorem level_expect_zero_le_sqrt (n : ℕ) (D : ℤ) :
    Binary.expect advance n (fun p => (p.level : ℝ)) ⟨0, D⟩ ≤ Real.sqrt (n : ℝ) := by
  have h := Binary.expect_le_sqrt_square advance (fun p => (p.level : ℝ)) n ⟨0, D⟩
  exact h.trans (Real.sqrt_le_sqrt (level_square_expect_zero n D))

theorem sqrt_le_one_add {A : ℝ} (hA : 0 ≤ A) : Real.sqrt A ≤ 1 + A := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg A]

/-- A uniform logarithmic comparison, also valid at zero. -/
theorem log_one_add_sqrt_le {A : ℝ} (hA : 0 ≤ A) :
    Real.log (1 + Real.sqrt A) ≤ 1 + Real.log (1 + A) := by
  have hApos : 0 < 1 + A := by linarith
  have hsqrt := sqrt_le_one_add hA
  have harg : 1 + Real.sqrt A ≤ 2 * (1 + A) := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < 1 + Real.sqrt A) harg
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hApos)] at hlog
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- A convenient logarithmic time, with an extra step ensuring positivity. -/
noncomputable def burninLength (D : ℤ) : ℕ :=
  ⌈(100 : ℝ) * Real.log (1 + |(D : ℝ)|)⌉₊ + 1

theorem burninLength_pos (D : ℤ) : 1 ≤ burninLength D := by
  unfold burninLength
  omega

@[simp]
theorem burninLength_zero : burninLength 0 = 1 := by norm_num [burninLength]

theorem log_scale_le_burninLength (D : ℤ) :
    (100 : ℝ) * Real.log (1 + |(D : ℝ)|) ≤ (burninLength D : ℝ) := by
  have h := Nat.le_ceil ((100 : ℝ) * Real.log (1 + |(D : ℝ)|))
  unfold burninLength
  push_cast
  linarith

theorem burninLength_le_logarithmic (D : ℤ) :
    (burninLength D : ℝ) ≤ 102 * (1 + Real.log (1 + |(D : ℝ)|)) := by
  have hlog : 0 ≤ Real.log (1 + |(D : ℝ)|) :=
    Real.log_nonneg (by linarith [abs_nonneg (D : ℝ)])
  have hceil := Nat.ceil_lt_add_one
    (show (0 : ℝ) ≤ 100 * Real.log (1 + |(D : ℝ)|) by positivity)
  unfold burninLength
  push_cast
  nlinarith

/-- The explicit burn-in time makes the decaying initial moment at most one. -/
theorem burnin_decay (D : ℤ) :
    (99 / 100 : ℝ) ^ burninLength D * Real.sqrt |(D : ℝ)| ≤ 1 := by
  have hApos : 0 < 1 + |(D : ℝ)| := by positivity
  have hk : Real.log (99 / 100 : ℝ) ≤ -(1 / 100 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 99 / 100)
    linarith
  have hprod := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (burninLength D) :
    (0 : ℝ) ≤ burninLength D)
  have htime := log_scale_le_burninLength D
  have hexponent : (burninLength D : ℝ) * Real.log (99 / 100 : ℝ) +
      Real.log (1 + |(D : ℝ)|) ≤ 0 := by linarith
  have hexp := Real.exp_le_exp.mpr hexponent
  rw [Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 99 / 100), Real.exp_log hApos, Real.exp_zero] at hexp
  have hroot := mul_le_mul_of_nonneg_left (sqrt_le_one_add (abs_nonneg (D : ℝ)))
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 100) (burninLength D))
  exact hroot.trans hexp

/-- A fixed absolute moment bound at the explicit logarithmic time. -/
theorem normalizedMoment_at_burnin (D : ℤ) :
    Binary.expect advance (burninLength D) Moments.normalizedMoment ⟨0, D⟩ ≤ 101 := by
  have h := normalizedMoment_expect (burninLength D) (⟨0, D⟩ : State)
  rw [Moments.normalizedMoment_zero_level] at h
  have hdecay := burnin_decay D
  linarith

/-- The deterministic initial interval has a universal logarithmic time constant. -/
theorem exists_logarithmic_burnin :
    ∃ B : ℝ, 0 < B ∧ ∀ D : ℤ, ∃ n : ℕ,
      1 ≤ n ∧ (n : ℝ) ≤ B * (1 + Real.log (1 + |(D : ℝ)|)) ∧
        Binary.expect advance n Moments.normalizedMoment ⟨0, D⟩ ≤ 101 := by
  refine ⟨102, by norm_num, ?_⟩
  intro D
  exact ⟨burninLength D, burninLength_pos D, burninLength_le_logarithmic D,
    normalizedMoment_at_burnin D⟩

#print axioms normalizedMoment_expect
#print axioms level_square_expect_zero
#print axioms level_expect_zero_le_sqrt
#print axioms sqrt_le_one_add
#print axioms log_one_add_sqrt_le
#print axioms burninLength_pos
#print axioms burninLength_zero
#print axioms log_scale_le_burninLength
#print axioms burninLength_le_logarithmic
#print axioms burnin_decay
#print axioms normalizedMoment_at_burnin
#print axioms exists_logarithmic_burnin

end Collatz.ShortcutPair.Burnin
