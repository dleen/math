import Collatz.N04EpochTransition

/-!
# Divergent occupation for the exact killed epoch level row

The row is the boundary half-death/quarter-stay/quarter-up row and the
interior quarter/half/quarter row derived in `N04EpochTransition`.
The positive harmonic function `2*j+1`, together with finite propagation,
gives a harmonic-series lower bound for expected occupation. The adapter
identifying this recursion with consecutive chronological epochs is separate.
-/

namespace Collatz.N04LazyEpochNormalizer

noncomputable section

open Filter
open scoped BigOperators Topology

def levelRow (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0 / 4 + f 1 / 4
  | j + 1 => f j / 4 + f (j + 1) / 2 + f (j + 2) / 4

def levelExpect : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | n + 1, f => levelRow (levelExpect n f)

def harmonicLevel (j : ℕ) : ℝ := 2 * (j : ℝ) + 1

def levelSurvival (n : ℕ) : ℝ := levelExpect n (fun _ => 1) 0

def levelNormalizer (m : ℕ) : ℝ := ∑ n ∈ Finset.range m, levelSurvival n

theorem levelExpect_nonneg {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (n j : ℕ) :
    0 ≤ levelExpect n f j := by
  induction n generalizing j with
  | zero => exact hf j
  | succ n ih =>
      cases j with
      | zero =>
          exact add_nonneg (div_nonneg (ih 0) (by norm_num))
            (div_nonneg (ih 1) (by norm_num))
      | succ j =>
          exact add_nonneg
            (add_nonneg (div_nonneg (ih j) (by norm_num))
              (div_nonneg (ih (j + 1)) (by norm_num)))
            (div_nonneg (ih (j + 2)) (by norm_num))

theorem levelExpect_mul (c : ℝ) (f : ℕ → ℝ) (n j : ℕ) :
    levelExpect n (fun i => c * f i) j = c * levelExpect n f j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      cases j with
      | zero => simp only [levelExpect, levelRow, ih]; ring
      | succ j => simp only [levelExpect, levelRow, ih]; ring

theorem levelExpect_sub (f g : ℕ → ℝ) (n j : ℕ) :
    levelExpect n (fun i => f i - g i) j = levelExpect n f j - levelExpect n g j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      cases j with
      | zero => simp only [levelExpect, levelRow, ih]; ring
      | succ j => simp only [levelExpect, levelRow, ih]; ring

theorem levelExpect_row (f : ℕ → ℝ) (n j : ℕ) :
    levelExpect n (levelRow f) j = levelExpect (n + 1) f j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      cases j with
      | zero => simp only [levelExpect, levelRow, ih]
      | succ j => simp only [levelExpect, levelRow, ih]

/-- Exact finite-horizon telescope, including the killed boundary row. -/
theorem level_drift_telescope (f : ℕ → ℝ) (m j : ℕ) :
    (∑ n ∈ Finset.range m, levelExpect n (fun i => levelRow f i - f i) j) =
      levelExpect m f j - f j := by
  induction m with
  | zero => simp [levelExpect]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, levelExpect_sub, levelExpect_row]
      ring

def boundaryIndicator (j : ℕ) : ℝ := if j = 0 then 1 else 0

theorem constant_two_drift (j : ℕ) :
    levelRow (fun _ => (2 : ℝ)) j - 2 = -boundaryIndicator j := by
  cases j <;> norm_num [levelRow, boundaryIndicator]

/-- The finite boundary Green payment is exact, with survivor mass retained. -/
theorem boundary_occupation_identity (m : ℕ) :
    (∑ n ∈ Finset.range m, levelExpect n boundaryIndicator 0) =
      2 - 2 * levelSurvival m := by
  have h := level_drift_telescope (fun _ => (2 : ℝ)) m 0
  simp_rw [constant_two_drift] at h
  have hnegative (n : ℕ) :
      levelExpect n (fun i => -boundaryIndicator i) 0 =
        -levelExpect n boundaryIndicator 0 := by
    simpa only [neg_one_mul] using levelExpect_mul (-1) boundaryIndicator n 0
  simp_rw [hnegative, Finset.sum_neg_distrib] at h
  have hc := levelExpect_mul 2 (fun _ => (1 : ℝ)) m 0
  simp only [mul_one] at hc
  rw [hc] at h
  dsimp [levelSurvival]
  linarith

theorem boundary_occupation_le_two (m : ℕ) :
    (∑ n ∈ Finset.range m, levelExpect n boundaryIndicator 0) ≤ 2 := by
  rw [boundary_occupation_identity]
  have hs : 0 ≤ levelSurvival m := levelExpect_nonneg (fun _ => by norm_num) m 0
  linarith

theorem levelRow_harmonic (j : ℕ) : levelRow harmonicLevel j = harmonicLevel j := by
  cases j with
  | zero => norm_num [levelRow, harmonicLevel]
  | succ j => simp only [levelRow, harmonicLevel, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]; ring

theorem levelExpect_harmonic (n j : ℕ) :
    levelExpect n harmonicLevel j = harmonicLevel j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      change levelRow (levelExpect n harmonicLevel) j = _
      rw [show levelExpect n harmonicLevel = harmonicLevel from funext ih]
      exact levelRow_harmonic j

/-- Only states at most `j+n` can affect a length-`n` level expectation. -/
theorem levelExpect_mono_on {f g : ℕ → ℝ} (n j : ℕ)
    (hfg : ∀ i, i ≤ j + n → f i ≤ g i) :
    levelExpect n f j ≤ levelExpect n g j := by
  induction n generalizing j with
  | zero => exact hfg j (by omega)
  | succ n ih =>
      cases j with
      | zero =>
          have h0 := ih 0 (fun i hi => hfg i (by omega))
          have h1 := ih 1 (fun i hi => hfg i (by omega))
          simp only [levelExpect, levelRow]
          linarith
      | succ j =>
          have h0 := ih j (fun i hi => hfg i (by omega))
          have h1 := ih (j + 1) (fun i hi => hfg i (by omega))
          have h2 := ih (j + 2) (fun i hi => hfg i (by omega))
          simp only [levelExpect, levelRow]
          linarith

theorem harmonic_le_survival (n : ℕ) :
    1 ≤ (2 * (n : ℝ) + 1) * levelSurvival n := by
  have h := levelExpect_mono_on
    (f := harmonicLevel) (g := fun _ => 2 * (n : ℝ) + 1) n 0 (by
      intro i hi
      have hic : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i ≤ n by omega)
      dsimp [harmonicLevel]
      linarith)
  rw [levelExpect_harmonic] at h
  have hc := levelExpect_mul (2 * (n : ℝ) + 1) (fun _ => 1) n 0
  simp only [mul_one] at hc
  rw [hc] at h
  simpa only [harmonicLevel, Nat.cast_zero, mul_zero, zero_add, levelSurvival] using h

theorem survival_lower_bound (n : ℕ) :
    1 / (2 * (n : ℝ) + 1) ≤ levelSurvival n := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ) + 1)).mpr
  simpa only [mul_comm] using harmonic_le_survival n

theorem half_harmonic_le_normalizer (m : ℕ) :
    (1 / 2 : ℝ) * (∑ n ∈ Finset.range m, (1 / ((n : ℝ) + 1))) ≤
      levelNormalizer m := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hden' : 0 < (n : ℝ) + 1 := by positivity
  have h : (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 / (2 * (n : ℝ) + 1) := by
    calc
      _ = 1 / (2 * ((n : ℝ) + 1)) := by field_simp [ne_of_gt hden']
      _ ≤ _ := one_div_le_one_div_of_le hden (by linarith)
  exact h.trans (survival_lower_bound n)

theorem levelNormalizer_tendsto_atTop : Tendsto levelNormalizer atTop atTop := by
  apply tendsto_atTop_mono half_harmonic_le_normalizer
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact h.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)

end
end Collatz.N04LazyEpochNormalizer
