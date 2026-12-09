import Collatz.N04HighBitCharacter

/-!
# Geometric Haar energy of the actual raw characters

This instantiates the abstract geometric-energy lemma with the actual character
and raw Koopman average. The onset depends only on the two cylinder precisions.
No stationarity or conditional-collision premise is used here.
-/

namespace Collatz.N04RawCompact

noncomputable section

/-- Every raw Haar-L2 iterate is a contraction. -/
theorem fairL2_iterate_norm_le (f : RawL2) (n : ℕ) :
    ‖(fairL2^[n]) f‖ ≤ ‖f‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (fairL2_norm_le _).trans ih

/-- An explicit onset at which the high level bit preserves the level cylinder. -/
def characterEnergyOnset (L k : ℕ) : ℕ := max 2 (L + 1 - k)

theorem characterEnergyOnset_conditions (L k n : ℕ)
    (hn : characterEnergyOnset L k ≤ n) : 2 ≤ n ∧ L + 1 ≤ n + k := by
  unfold characterEnergyOnset at hn
  omega

/-- Exact geometric energy beyond the explicit onset. -/
theorem raw_character_energy_geometric (L k frequency m : ℕ)
    (c : ZMod (2 ^ L) → ℂ) (hfrequency : Odd frequency) :
    ‖(fairL2^[characterEnergyOnset L k + m]) (cylinderCharacterL2 L k frequency c)‖ ^ 2 =
      (1 / 2 : ℝ) ^ m *
        ‖(fairL2^[characterEnergyOnset L k]) (cylinderCharacterL2 L k frequency c)‖ ^ 2 := by
  apply Collatz.N04.HaarEnergy.energy_geometric_of_halving
    (fun n => ‖(fairL2^[n]) (cylinderCharacterL2 L k frequency c)‖ ^ 2)
  intro n hn
  obtain ⟨hn2, hnL⟩ := characterEnergyOnset_conditions L k n hn
  rw [Function.iterate_succ_apply']
  exact raw_character_energy_halving L k frequency n c hn2 hnL hfrequency

/-- The rescaled energy is constant after the onset. -/
theorem raw_character_rescaled_energy (L k frequency m : ℕ)
    (c : ZMod (2 ^ L) → ℂ) (hfrequency : Odd frequency) :
    (2 : ℝ) ^ (characterEnergyOnset L k + m) *
        ‖(fairL2^[characterEnergyOnset L k + m]) (cylinderCharacterL2 L k frequency c)‖ ^ 2 =
      (2 : ℝ) ^ characterEnergyOnset L k *
        ‖(fairL2^[characterEnergyOnset L k]) (cylinderCharacterL2 L k frequency c)‖ ^ 2 := by
  rw [raw_character_energy_geometric L k frequency m c hfrequency, pow_add]
  have hcancel : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (2 : ℝ) ^ characterEnergyOnset L k * 2 ^ m *
        ((1 / 2 : ℝ) ^ m *
          ‖(fairL2^[characterEnergyOnset L k]) (cylinderCharacterL2 L k frequency c)‖ ^ 2) =
      (2 : ℝ) ^ characterEnergyOnset L k * (2 ^ m * (1 / 2 : ℝ) ^ m) *
        ‖(fairL2^[characterEnergyOnset L k]) (cylinderCharacterL2 L k frequency c)‖ ^ 2 := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- Concrete H2 for every time, with a fully specified finite constant. -/
theorem raw_character_energy_bound (L k frequency n : ℕ)
    (c : ZMod (2 ^ L) → ℂ) (hfrequency : Odd frequency) :
    ‖(fairL2^[n]) (cylinderCharacterL2 L k frequency c)‖ ^ 2 ≤
      ((2 : ℝ) ^ characterEnergyOnset L k *
        ‖cylinderCharacterL2 L k frequency c‖ ^ 2) / (2 : ℝ) ^ n := by
  let f := cylinderCharacterL2 L k frequency c
  have hsq (j : ℕ) : ‖(fairL2^[j]) f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (fairL2_iterate_norm_le f j) 2
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mpr
  change ‖(fairL2^[n]) f‖ ^ 2 * 2 ^ n ≤
    (2 : ℝ) ^ characterEnergyOnset L k * ‖f‖ ^ 2
  rw [mul_comm]
  by_cases hn : characterEnergyOnset L k ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show f = cylinderCharacterL2 L k frequency c from rfl,
      raw_character_rescaled_energy L k frequency m c hfrequency]
    exact mul_le_mul_of_nonneg_left (hsq _) (by positivity)
  · have hn' : n ≤ characterEnergyOnset L k := by omega
    calc
      (2 : ℝ) ^ n * ‖(fairL2^[n]) f‖ ^ 2 ≤ (2 : ℝ) ^ n * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq n) (by positivity)
      _ ≤ (2 : ℝ) ^ characterEnergyOnset L k * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn') (sq_nonneg _)

end
end Collatz.N04RawCompact
