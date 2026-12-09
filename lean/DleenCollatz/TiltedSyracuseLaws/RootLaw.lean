import DleenCollatz.TiltedSyracuseLaws.Geometric
import DleenCollatz.TiltedSyracuseLaws.EntropyConsumer

/-! # The first ternary digit and the quarter-law root entropy (P12) -/
noncomputable section
open Classical
open scoped BigOperators ENNReal
namespace Collatz.TiltedSyracuseLaws.RootLaw
open Arithmetic Information Geometric EntropyConsumer

/-- The first digit sees exactly the parity of the positive gap. -/
theorem step_root (a : ℕ+) : step 0 0 a =
    if Even (a : ℕ) then (1 : Residue 1) else 2 := by
  have htwo : (2 : Residue 1) ^ 2 = 1 := by decide
  rcases Nat.even_or_odd (a : ℕ) with he | ho
  · rw [ite_eq_left he]
    obtain ⟨k, hk⟩ := he
    have hpow : (2 : Residue 1) ^ (a : ℕ) = 1 := by
      rw [hk, ← two_mul, pow_mul, htwo, one_pow]
    simp only [step, hpow, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add, mul_one]
    exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by simp)
  · have hn : ¬ Even (a : ℕ) := Nat.not_even_iff_odd.mpr ho
    rw [ite_eq_right hn]
    obtain ⟨k, hk⟩ := ho
    have hpow : (2 : Residue 1) ^ (a : ℕ) = 2 := by
      rw [hk, pow_add, pow_mul, htwo, one_pow]
      simp
    simp only [step, hpow, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add, mul_one]
    exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)

/-- Lemma `lem:transfer`(a): no mass in the nonunit root class. -/
theorem root_mass_zero (p : PMF ℕ+) : mass p 1 (0 : Residue 1) = 0 := by
  unfold mass
  rw [CylinderLaw.law_one, PMF.map_apply]
  have hn (a : ℕ+) : (0 : Residue 1) ≠ step 0 0 a := by
    rw [step_root]
    split_ifs <;> decide
  simp [hn]

/-- Lemma `lem:transfer`(a): the even-gap root class, with all original weights. -/
theorem root_mass_even (p : PMF ℕ+) : mass p 1 (1 : Residue 1) =
    ∑' a : ℕ+, if Even (a : ℕ) then (p a).toReal else 0 := by
  unfold mass
  rw [CylinderLaw.law_one, PMF.map_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro a
    rw [step_root]
    have h12 : (1 : Residue 1) ≠ 2 := by decide
    by_cases he : Even (a : ℕ) <;> simp [he, h12]
  · intro a
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

/-- Lemma `lem:transfer`(a): the odd-gap root class. -/
theorem root_mass_odd (p : PMF ℕ+) : mass p 1 (2 : Residue 1) =
    ∑' a : ℕ+, if Odd (a : ℕ) then (p a).toReal else 0 := by
  unfold mass
  rw [CylinderLaw.law_one, PMF.map_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro a
    rw [step_root]
    by_cases he : Even (a : ℕ)
    · have ho : ¬ Odd (a : ℕ) := Nat.not_odd_iff_even.mpr he
      simp [he, ho, show (2 : Residue 1) ≠ 1 by decide]
    · have ho : Odd (a : ℕ) := Nat.not_even_iff_odd.mp he
      simp [he, ho]
  · intro a
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

/-- Root probabilities for a geometric gap, obtained by splitting even and odd
predecessor indices and summing the two geometric series exactly. -/
theorem geometric_root_mass (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    mass (gap θ h0 h1) 1 (1 : Residue 1) = (1 - θ) / (2 - θ) ∧
    mass (gap θ h0 h1) 1 (2 : Residue 1) = 1 / (2 - θ) := by
  have hs (y : Residue 1) : mass (gap θ h0 h1) 1 y =
      ∑' k : ℕ, if y = step 0 0 (Nat.succPNat k) then θ * (1 - θ) ^ k else 0 := by
    unfold mass
    rw [CylinderLaw.law_one, gap, PMF.map_comp, PMF.map_apply, ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro k
      simp only [Function.comp_apply]
      split_ifs <;> simp [gapNat_toReal]
    · intro k
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top
  have hr0 : 0 ≤ (1 - θ) ^ 2 := sq_nonneg _
  have hr1 : (1 - θ) ^ 2 < 1 := by nlinarith
  have hseries := hasSum_geometric_of_lt_one hr0 hr1
  have hd : 1 - (1 - θ) ^ 2 ≠ 0 := by nlinarith
  have heven : HasSum (fun k : ℕ => θ * (1 - θ) ^ (2 * k)) (1 / (2 - θ)) := by
    have h := hseries.mul_left θ
    have he : θ * (1 - (1 - θ) ^ 2)⁻¹ = 1 / (2 - θ) := by
      field_simp [hd, show 2 - θ ≠ 0 by linarith]
      nlinarith
    rw [he] at h
    simpa only [pow_mul] using h
  have hodd : HasSum (fun k : ℕ => θ * (1 - θ) ^ (2 * k + 1))
      ((1 - θ) / (2 - θ)) := by
    have h := heven.mul_right (1 - θ)
    simpa only [pow_succ, mul_assoc, one_div, div_eq_mul_inv, mul_comm, mul_left_comm, one_mul] using h
  have hstepEven (k : ℕ) : step 0 0 (Nat.succPNat (2 * k)) = (2 : Residue 1) := by
    rw [step_root, ite_eq_right]
    simpa only [Nat.succPNat_coe] using Nat.not_even_iff_odd.mpr (show Odd (2 * k + 1) from ⟨k, rfl⟩)
  have hstepOdd (k : ℕ) : step 0 0 (Nat.succPNat (2 * k + 1)) = (1 : Residue 1) := by
    rw [step_root, ite_eq_left]
    exact ⟨k + 1, by simp only [Nat.succPNat_coe]; omega⟩
  constructor
  · rw [hs]
    have h := HasSum.even_add_odd
      (f := fun k : ℕ => if (1 : Residue 1) = step 0 0 (Nat.succPNat k)
        then θ * (1 - θ) ^ k else 0)
      (show HasSum (fun k : ℕ => if (1 : Residue 1) = step 0 0 (Nat.succPNat (2 * k))
        then θ * (1 - θ) ^ (2 * k) else 0) 0 by simp [hstepEven]; exact hasSum_zero)
      (by simpa only [hstepOdd, ite_true] using hodd)
    simpa using h.tsum_eq
  · rw [hs]
    have h := HasSum.even_add_odd
      (f := fun k : ℕ => if (2 : Residue 1) = step 0 0 (Nat.succPNat k)
        then θ * (1 - θ) ^ k else 0)
      (by simpa only [hstepEven, ite_true] using heven)
      (show HasSum (fun k : ℕ => if (2 : Residue 1) = step 0 0 (Nat.succPNat (2 * k + 1))
        then θ * (1 - θ) ^ (2 * k + 1) else 0) 0 by simp [hstepOdd]; exact hasSum_zero)
    simpa using h.tsum_eq
/-- The quarter-law source used by the paper. -/
def quarter : PMF ℕ+ := gap (1 / 4) (by norm_num) (by norm_num)

/-- The actual quarter root law is `(0,3/7,4/7)`. -/
theorem quarter_root_mass : mass quarter 1 (0 : Residue 1) = 0 ∧
    mass quarter 1 (1 : Residue 1) = 3 / 7 ∧ mass quarter 1 (2 : Residue 1) = 4 / 7 := by
  refine ⟨root_mass_zero quarter, ?_⟩
  have h := geometric_root_mass (1 / 4) (by norm_num) (by norm_num)
  norm_num only at h
  exact h

private theorem sum_residue_one (f : Residue 1 → ℝ) :
    (∑ u, f u) = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (Residue 1)) = {0, 1, 2} := by decide
  rw [hu]
  simp [show (0 : Residue 1) ≠ 1 by decide,
    show (0 : Residue 1) ≠ 2 by decide, show (1 : Residue 1) ≠ 2 by decide]
  ring

/-- Exact initial information from the actual PMF. -/
theorem quarter_information_zero : information quarter 0 = 26 / 49 := by
  have href (u : Residue 1) : reference quarter 0 u = (1 / 3 : ℝ) := by
    let : Subsingleton (Residue 0) := ZMod.subsingleton_iff.mpr (by norm_num)
    have hu : reduceResidue 0 u = 0 := Subsingleton.elim _ _
    simp only [reference, mass, hu, CylinderLaw.law_zero, ENNReal.toReal_one]
  change (∑ u : Residue 1, (mass quarter 1 u - reference quarter 0 u) ^ 2 /
    reference quarter 0 u) = 26 / 49
  rw [sum_residue_one]
  simp only [href, quarter_root_mass.1, quarter_root_mass.2.1, quarter_root_mass.2.2]
  norm_num

/-- The root entropy `K₁` in Lemma `lem:root`, computed from the actual law. -/
theorem quarter_cylinderEntropy_one : cylinderEntropy quarter 1 =
    (3 / 7 : ℝ) * Real.log (9 / 7 : ℝ) + (4 / 7 : ℝ) * Real.log (12 / 7 : ℝ) := by
  unfold cylinderEntropy
  rw [sum_residue_one, quarter_root_mass.1, quarter_root_mass.2.1, quarter_root_mass.2.2]
  have h9 : Real.log (9 / 7 : ℝ) = Real.log 3 + Real.log (3 / 7 : ℝ) := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (3 / 7 : ℝ) ≠ 0)]
    norm_num
  have h12 : Real.log (12 / 7 : ℝ) = Real.log 3 + Real.log (4 / 7 : ℝ) := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 / 7 : ℝ) ≠ 0)]
    norm_num
  rw [h9, h12]
  norm_num
  ring

/-- The critical fair positive-gap source. -/
def fair : PMF ℕ+ := gap (1 / 2) (by norm_num) (by norm_num)

/-- The actual fair root distribution used in Proposition `prop:fair`. -/
theorem fair_root_mass : mass fair 1 (0 : Residue 1) = 0 ∧
    mass fair 1 (1 : Residue 1) = 1 / 3 ∧ mass fair 1 (2 : Residue 1) = 2 / 3 := by
  refine ⟨root_mass_zero fair, ?_⟩
  have h := geometric_root_mass (1 / 2) (by norm_num) (by norm_num)
  norm_num only at h
  exact h

/-- Exact initial energy at the critical parameter; this is the `n=1`
normalization check in Proposition `prop:fair`, not its linear-growth claim. -/
theorem fair_cylinderEnergy_one : Collision.cylinderEnergy fair 1 = 5 / 3 := by
  unfold Collision.cylinderEnergy Collision.cylinderCollision
  rw [sum_residue_one, fair_root_mass.1, fair_root_mass.2.1, fair_root_mass.2.2]
  norm_num

theorem fair_information_zero : information fair 0 = 2 / 3 := by
  have href (u : Residue 1) : reference fair 0 u = (1 / 3 : ℝ) := by
    let : Subsingleton (Residue 0) := ZMod.subsingleton_iff.mpr (by norm_num)
    have hu : reduceResidue 0 u = 0 := Subsingleton.elim _ _
    simp only [reference, mass, hu, CylinderLaw.law_zero, ENNReal.toReal_one]
  change (∑ u : Residue 1, (mass fair 1 u - reference fair 0 u) ^ 2 /
    reference fair 0 u) = 2 / 3
  rw [sum_residue_one]
  simp only [href, fair_root_mass.1, fair_root_mass.2.1, fair_root_mass.2.2]
  norm_num

theorem fair_cylinderEntropy_one : cylinderEntropy fair 1 = (2 / 3 : ℝ) * Real.log 2 := by
  unfold cylinderEntropy
  rw [sum_residue_one, fair_root_mass.1, fair_root_mass.2.1, fair_root_mass.2.2]
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num
  ring

end Collatz.TiltedSyracuseLaws.RootLaw
