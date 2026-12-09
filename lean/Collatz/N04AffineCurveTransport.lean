import Collatz.N04RawCompact
import Collatz.N04WordSignature

/-!
# Literal affine-curve transport in the N04 raw kernel

The slope evolves by the signed affine word branches independently of the
offset parity selector. The intercept keeps the actual selector. This file
proves the four arithmetic cases on the concrete raw maps; it does not yet
assert zero stationary curve mass or replace prescribed integer parity by
fresh bits.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Collatz.ShortcutPair
open Collatz.N04WordSignature

def OnAffineCurve (A B : Padic 2) (z : RawState) : Prop :=
  (z.2 : Padic 2) = A + B * (threePow z.1 : Padic 2)

def curveIntercept (p b : Bool) (A : Padic 2) : Padic 2 :=
  if p.xor b then (3 * A + 1) / 2 else A / 2

theorem coe_threePow_add_one (s : Z2) :
    (threePow (s + 1) : Padic 2) = 3 * (threePow s : Padic 2) := by
  have h := congrArg (fun x : Z2 => (x : Padic 2)) (threePow_add_one s)
  push_cast at h
  have h3 : ((3 : Z2) : Padic 2) = 3 := map_ofNat PadicInt.Coe.ringHom 3
  simpa only [h3] using h

theorem coe_threePow_sub_one (s : Z2) :
    3 * (threePow (s - 1) : Padic 2) = (threePow s : Padic 2) := by
  have h := congrArg (fun x : Z2 => (x : Padic 2)) (threePow_sub_one s)
  push_cast at h
  have h3 : ((3 : Z2) : Padic 2) = 3 := map_ofNat PadicInt.Coe.ringHom 3
  simpa only [h3] using h

theorem raw0_affine_curve (A B : Padic 2) (z : RawState)
    (hz : OnAffineCurve A B z) :
    OnAffineCurve (curveIntercept (parityP z.2) false A)
      (affineMinusStep false B) (raw0 z) := by
  rcases z with ⟨s, D⟩
  change (D : Padic 2) = A + B * (threePow s : Padic 2) at hz
  cases hD : parityP D
  · rw [raw0_even s D hD]
    change ((halfP D : Z2) : Padic 2) =
      curveIntercept false false A + affineMinusStep false B * (threePow s : Padic 2)
    rw [coe_halfP_of_dvd (even_numerator_zero hD), hz]
    simp only [curveIntercept, Bool.xor_false, Bool.false_eq_true, ite_false, affineMinusStep]
    ring
  · rw [raw0_odd s D hD]
    change ((halfP (3 * D + 1) : Z2) : Padic 2) =
      curveIntercept true false A + affineMinusStep false B * (threePow (s + 1) : Padic 2)
    rw [coe_halfP_of_dvd (odd_numerator_zero hD)]
    have h3 : ((3 : Z2) : Padic 2) = 3 := map_ofNat PadicInt.Coe.ringHom 3
    push_cast
    rw [h3, hz, coe_threePow_add_one]
    simp only [curveIntercept, Bool.xor_false, ite_true, Bool.false_eq_true,
      ite_false, affineMinusStep]
    ring

theorem raw1_affine_curve (A B : Padic 2) (z : RawState)
    (hz : OnAffineCurve A B z) :
    OnAffineCurve (curveIntercept (parityP z.2) true A)
      (affineMinusStep true B) (raw1 z) := by
  rcases z with ⟨s, D⟩
  change (D : Padic 2) = A + B * (threePow s : Padic 2) at hz
  cases hD : parityP D
  · rw [raw1_even s D hD]
    change ((halfP (3 * D + 1 - threePow s) : Z2) : Padic 2) =
      curveIntercept false true A + affineMinusStep true B * (threePow s : Padic 2)
    rw [coe_halfP_of_dvd (even_numerator_one s hD)]
    have h3 : ((3 : Z2) : Padic 2) = 3 := map_ofNat PadicInt.Coe.ringHom 3
    push_cast
    rw [h3, hz]
    simp only [curveIntercept, Bool.false_xor, ite_true, affineMinusStep]
    ring
  · rw [raw1_odd s D hD]
    change ((halfP (D - threePow (s - 1)) : Z2) : Padic 2) =
      curveIntercept true true A + affineMinusStep true B * (threePow (s - 1) : Padic 2)
    rw [coe_halfP_of_dvd (odd_numerator_one s hD)]
    push_cast
    rw [hz, ← coe_threePow_sub_one]
    simp only [curveIntercept, Bool.xor_self, Bool.false_eq_true, ite_false,
      affineMinusStep, ite_true]
    ring

end
end Collatz.N04RawCompact
