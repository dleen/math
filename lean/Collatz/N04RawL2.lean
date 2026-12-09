import Collatz.N04RawHaar
import Collatz.N04HaarEnergy
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Actual N04 Koopman operators on product-Haar L2

Both raw branches are instantiated as linear isometries using their proved
Haar preservation. Their fair average is represented by the literal
complex test-function operator almost everywhere. The high-bit identities
needed by exact energy halving remain explicit hypotheses of that consumer.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Set MeasureTheory
open scoped ENNReal InnerProductSpace

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

abbrev RawL2 := Lp ℂ 2 rawHaar

def koopman0 : RawL2 →ₗᵢ[ℂ] RawL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ raw0 measurePreserving_raw0

def koopman1 : RawL2 →ₗᵢ[ℂ] RawL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ raw1 measurePreserving_raw1

def fairL2 : RawL2 →L[ℂ] RawL2 :=
  (1 / 2 : ℂ) • (koopman0.toContinuousLinearMap + koopman1.toContinuousLinearMap)

@[simp] theorem fairL2_apply (f : RawL2) :
    fairL2 f = (1 / 2 : ℂ) • (koopman0 f + koopman1 f) := rfl

def rawComplexOperator (f : RawState → ℂ) (z : RawState) : ℂ :=
  (f (raw0 z) + f (raw1 z)) / 2

theorem koopman0_coeFn (f : RawL2) :
    (koopman0 f : RawState → ℂ) =ᵐ[rawHaar] f ∘ raw0 :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_raw0

theorem koopman1_coeFn (f : RawL2) :
    (koopman1 f : RawState → ℂ) =ᵐ[rawHaar] f ∘ raw1 :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_raw1

/-- The L2 average is the literal fair-bit function operator, not an unrelated isometry. -/
theorem fairL2_coeFn (f : RawL2) :
    (fairL2 f : RawState → ℂ) =ᵐ[rawHaar] rawComplexOperator f := by
  filter_upwards [koopman0_coeFn f, koopman1_coeFn f,
    Lp.coeFn_add (koopman0 f) (koopman1 f),
    Lp.coeFn_smul (1 / 2 : ℂ) (koopman0 f + koopman1 f)] with z h0 h1 ha hs
  change (((1 / 2 : ℂ) • (koopman0 f + koopman1 f) : RawL2) z) =
    (f (raw0 z) + f (raw1 z)) / 2
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ha]
  simp only [Pi.add_apply]
  rw [h0, h1]
  simp only [Function.comp_apply]
  ring

theorem fairL2_norm_le (f : RawL2) : ‖fairL2 f‖ ≤ ‖f‖ := by
  have hn : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [fairL2_apply, norm_smul, hn]
  calc
    (1 / 2 : ℝ) * ‖koopman0 f + koopman1 f‖ ≤
        (1 / 2 : ℝ) * (‖koopman0 f‖ + ‖koopman1 f‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖f‖ := by rw [koopman0.norm_map, koopman1.norm_map]; ring

def levelTranslation (delta : Z2) (z : RawState) : RawState :=
  (z.1 + delta, z.2)

theorem measurePreserving_levelTranslation (delta : Z2) :
    MeasurePreserving (levelTranslation delta) rawHaar rawHaar := by
  have h := measurePreserving_skew_affine 1 delta (fun _ => 0) continuous_const
  have heq : (fun z : RawState => (z.1 + delta, (↑(1 : Z2ˣ) : Z2) * z.2 + 0)) =
      levelTranslation delta := by
    funext z
    simp [levelTranslation]
  rw [heq] at h
  exact h

def levelKoopman (delta : Z2) : RawL2 →ₗᵢ[ℂ] RawL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (levelTranslation delta)
    (measurePreserving_levelTranslation delta)

/-- Exact energy halving on the actual raw L2 space under the literal high-bit identities. -/
theorem raw_energy_half_of_translation (f : RawL2) (delta : Z2)
    (h0 : levelKoopman delta (koopman0 f) = koopman0 f)
    (h1 : levelKoopman delta (koopman1 f) = -(koopman1 f)) :
    ‖fairL2 f‖ ^ 2 = ‖f‖ ^ 2 / 2 :=
  Collatz.N04.HaarEnergy.average_energy_eq_half koopman0 koopman1
    (levelKoopman delta) f h0 h1

end
end Collatz.N04RawCompact
