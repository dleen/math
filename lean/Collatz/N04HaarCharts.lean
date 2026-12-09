import Collatz.N04RawCompact
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Prod

/-!
# The normalized parity charts used by the literal N04 raw kernel

This file proves Haar preservation of the continuous unit-affine skew maps
appearing in the four parity charts. The separate parity-splitting identity
for input Haar remains an explicit next step before branchwise Haar
preservation of raw0 and raw1 is concluded.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open Collatz.ShortcutPair

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

/-- Product Haar on the actual compact raw state space. -/
def rawHaar : Measure RawState := haar.prod haar

instance rawHaar_isProbabilityMeasure : IsProbabilityMeasure rawHaar := by
  unfold rawHaar
  infer_instance

/-- Multiplication by a unit is an additive automorphism of the offset ring. -/
def unitMulHom (u : Z2ˣ) : Z2 →+ Z2 where
  toFun := fun x => (u : Z2) * x
  map_zero' := mul_zero _
  map_add' := mul_add _

theorem measurePreserving_unit_mul (u : Z2ˣ) :
    MeasurePreserving (fun x : Z2 => (u : Z2) * x) haar haar := by
  have hcont : Continuous (unitMulHom u) := continuous_const.mul continuous_id
  have hsurj : Surjective (unitMulHom u) := by
    intro y
    refine ⟨(↑u⁻¹ : Z2) * y, ?_⟩
    change (u : Z2) * ((↑u⁻¹ : Z2) * y) = y
    simp [← mul_assoc]
  exact (unitMulHom u).measurePreserving hcont hsurj rfl

theorem measurePreserving_unit_affine (u : Z2ˣ) (a : Z2) :
    MeasurePreserving (fun x : Z2 => (u : Z2) * x + a) haar haar := by
  exact (measurePreserving_add_right haar a).comp (measurePreserving_unit_mul u)

/-- A continuous level-dependent shear does not alter the conditional Haar offset. -/
theorem measurePreserving_skew_affine (u : Z2ˣ) (k : Z2)
    (v : Z2 → Z2) (hv : Continuous v) :
    MeasurePreserving (fun z : RawState => (z.1 + k, (u : Z2) * z.2 + v z.1))
      rawHaar rawHaar := by
  have hf : MeasurePreserving (fun s : Z2 => s + k) haar haar :=
    measurePreserving_add_right haar k
  have hm : Measurable (uncurry (fun s d : Z2 => (u : Z2) * d + v s)) :=
    ((continuous_const.mul continuous_snd).add (hv.comp continuous_fst)).measurable
  exact hf.skew_product hm (ae_of_all _ fun s => (measurePreserving_unit_affine u (v s)).map_eq)

theorem measurePreserving_chart_identity :
    MeasurePreserving (fun z : RawState => (z.1, z.2)) rawHaar rawHaar := by
  change MeasurePreserving (id : RawState → RawState) rawHaar rawHaar
  exact MeasurePreserving.id rawHaar

/-- The unit three comes from the literal continuous exponent, rather than a field inverse. -/
def threeUnit : Z2ˣ := (threePow_isUnit 1).unit

@[simp] theorem coe_threeUnit : (threeUnit : Z2) = 3 := by
  rw [threeUnit, IsUnit.unit_spec, threePow_one]

theorem measurePreserving_chart_zero_odd :
    MeasurePreserving (fun z : RawState => (z.1 + 1, 3 * z.2 + 2))
      rawHaar rawHaar := by
  simpa using measurePreserving_skew_affine threeUnit 1 (fun _ => 2) continuous_const

theorem measurePreserving_chart_one_even :
    MeasurePreserving (fun z : RawState => (z.1, 3 * z.2 + shear z.1))
      rawHaar rawHaar := by
  simpa using measurePreserving_skew_affine threeUnit 0 shear continuous_shear

theorem measurePreserving_chart_one_odd :
    MeasurePreserving (fun z : RawState => (z.1 - 1, z.2 + shear (z.1 - 1)))
      rawHaar rawHaar := by
  have hc : Continuous (fun s : Z2 => shear (s - 1)) :=
    continuous_shear.comp (continuous_id.sub continuous_const)
  simpa [sub_eq_add_neg] using
    measurePreserving_skew_affine 1 (-1) (fun s => shear (s - 1)) hc

end
end Collatz.N04RawCompact
