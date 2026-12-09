import Collatz.N04HighBitTranslation
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Primitive dyadic characters and actual raw-word cancellation

The character is the standard complex additive character of the actual
dyadic residue ring, pulled back along `PadicInt.toZModPow`. Odd natural
frequency representatives cover the primitive dyadic frequencies.
The literal raw-word congruence supplies its first-bit sign pointwise.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Set MeasureTheory
open Collatz.ShortcutPair

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

abbrev dyadicResidue (N : ℕ) : Z2 →+* ZMod (2 ^ N) := PadicInt.toZModPow N

theorem dyadicResidue_eq_of_dvd (N : ℕ) {x y : Z2}
    (h : (2 : Z2) ^ N ∣ x - y) : dyadicResidue N x = dyadicResidue N y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  change x - y ∈ RingHom.ker (PadicInt.toZModPow (p := 2) N)
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact h

/-- Standard primitive character at the half-conductor element. -/
theorem stdAddChar_dyadic_half (k : ℕ) :
    ZMod.stdAddChar ((2 : ZMod (2 ^ (k + 1))) ^ k) = -1 := by
  let a : ZMod (2 ^ (k + 1)) := (2 : ZMod (2 ^ (k + 1))) ^ k
  have hzero : (2 : ZMod (2 ^ (k + 1))) ^ (k + 1) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ (k + 1))
  have htwo : a + a = 0 := by
    calc
      a + a = (2 : ZMod (2 ^ (k + 1))) ^ (k + 1) := by dsimp [a]; rw [pow_succ]; ring
      _ = 0 := hzero
  have hne : a ≠ 0 := by
    intro ha
    have hcast : ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
      simpa only [a, Nat.cast_pow, Nat.cast_ofNat] using ha
    have hd := (ZMod.natCast_eq_zero_iff (2 ^ k) (2 ^ (k + 1))).mp hcast
    have hpos : 0 < (2 : ℕ) ^ k := by positivity
    have hlt : (2 : ℕ) ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
    exact Nat.not_dvd_of_pos_of_lt hpos hlt hd
  have hsquare : (ZMod.stdAddChar a) ^ 2 = 1 := by
    rw [pow_two, ← AddChar.map_add_eq_mul, htwo, AddChar.map_zero_eq_one]
  have hchar : ZMod.stdAddChar a ≠ 1 := by
    intro ha
    apply hne
    apply ZMod.injective_stdAddChar
    simpa only [AddChar.map_zero_eq_one] using ha
  exact (sq_eq_one_iff.mp hsquare).resolve_left hchar

/-- A genuine complex character on the two-adic offset, with conductor `2^(k+1)`. -/
def offsetChar (k frequency : ℕ) : AddChar Z2 ℂ :=
  ((ZMod.stdAddChar (N := 2 ^ (k + 1))).mulShift
    (frequency : ZMod (2 ^ (k + 1)))).compAddMonoidHom
      (dyadicResidue (k + 1)).toAddMonoidHom

theorem offsetChar_half (k frequency : ℕ) (hfrequency : Odd frequency) :
    offsetChar k frequency ((2 : Z2) ^ k) = -1 := by
  change (ZMod.stdAddChar.mulShift (frequency : ZMod (2 ^ (k + 1))))
    (dyadicResidue (k + 1) ((2 : Z2) ^ k)) = -1
  rw [AddChar.mulShift_spec', map_pow, map_ofNat, stdAddChar_dyadic_half]
  exact hfrequency.neg_one_pow

theorem offsetChar_eq_of_dvd (k frequency : ℕ) {x y : Z2}
    (h : (2 : Z2) ^ (k + 1) ∣ x - y) :
    offsetChar k frequency x = offsetChar k frequency y := by
  exact congrArg
    (fun a : ZMod (2 ^ (k + 1)) =>
      ZMod.stdAddChar ((frequency : ZMod (2 ^ (k + 1))) * a))
    (dyadicResidue_eq_of_dvd (k + 1) h)

def firstBitSign (b : Bool) : ℂ := if b then -1 else 1

/-- H1 for the actual primitive offset character and every literal word. -/
theorem highBit_offset_character (h k frequency : ℕ) (b : Bool) (w : List Bool)
    (hscale : h + 3 = w.length + k + 1) (hfrequency : Odd frequency) (s D : Z2) :
    offsetChar k frequency (rawWord (b :: w) (s + (2 : Z2) ^ (h + 1), D)).2 =
      firstBitSign b * offsetChar k frequency (rawWord (b :: w) (s, D)).2 := by
  let x := (rawWord (b :: w) (s + (2 : Z2) ^ (h + 1), D)).2
  let y := (rawWord (b :: w) (s, D)).2
  have hcong := (highBit_rawWord_congruence h k b w hscale s D).2
  have hd : (2 : Z2) ^ (k + 1) ∣ x - (y + if b then (2 : Z2) ^ k else 0) := by
    have he : x - (y + if b then (2 : Z2) ^ k else 0) =
        (x - y) - if b then (2 : Z2) ^ k else 0 := by ring
    rw [he]
    exact hcong
  have he := offsetChar_eq_of_dvd k frequency hd
  rw [AddChar.map_add_eq_mul] at he
  change offsetChar k frequency x = firstBitSign b * offsetChar k frequency y
  rw [he]
  cases b <;> simp [firstBitSign, offsetChar_half k frequency hfrequency]

/-- A fixed joint cylinder Fourier term, with an arbitrary finite level coefficient. -/
def cylinderCharacter (L k frequency : ℕ) (c : ZMod (2 ^ L) → ℂ)
    (z : RawState) : ℂ :=
  c (dyadicResidue L z.1) * offsetChar k frequency z.2

/-- Complete H1: the finite level coefficient is unchanged by the high translation. -/
theorem highBit_cylinder_character (L h k frequency : ℕ) (c : ZMod (2 ^ L) → ℂ)
    (b : Bool) (w : List Bool) (hscale : h + 3 = w.length + k + 1)
    (hL : L ≤ h + 1) (hfrequency : Odd frequency) (s D : Z2) :
    cylinderCharacter L k frequency c (rawWord (b :: w) (s + (2 : Z2) ^ (h + 1), D)) =
      firstBitSign b * cylinderCharacter L k frequency c (rawWord (b :: w) (s, D)) := by
  have hlevel := (highBit_rawWord_congruence h k b w hscale s D).1
  have hd : (2 : Z2) ^ L ∣
      (rawWord (b :: w) (s + (2 : Z2) ^ (h + 1), D)).1 -
        (rawWord (b :: w) (s, D)).1 := by
    rw [hlevel, add_sub_cancel_left]
    exact pow_dvd_pow (2 : Z2) hL
  have hc := dyadicResidue_eq_of_dvd L hd
  unfold cylinderCharacter
  rw [hc, highBit_offset_character h k frequency b w hscale hfrequency s D]
  ring

/-- Exact average over the full Boolean suffix tree of a fixed length. -/
def suffixAverage : ℕ → (List Bool → ℂ) → ℂ
  | 0, F => F []
  | n + 1, F =>
      (suffixAverage n (fun w => F (false :: w)) +
        suffixAverage n (fun w => F (true :: w))) / 2

theorem suffixAverage_mul (n : ℕ) (F G : List Bool → ℂ) (a : ℂ)
    (h : ∀ w, w.length = n → F w = a * G w) :
    suffixAverage n F = a * suffixAverage n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    have h0 : ∀ w, w.length = n → F (false :: w) = a * G (false :: w) := by
      intro w hw
      exact h (false :: w) (by simp [hw])
    have h1 : ∀ w, w.length = n → F (true :: w) = a * G (true :: w) := by
      intro w hw
      exact h (true :: w) (by simp [hw])
    rw [suffixAverage, suffixAverage, ih _ _ h0, ih _ _ h1]
    ring

/-- Suffix averaging is exactly iteration of the actual raw complex operator. -/
theorem suffixAverage_rawWord (n : ℕ) (f : RawState → ℂ) (z : RawState) :
    suffixAverage n (fun w => f (rawWord w z)) = (rawComplexOperator^[n]) f z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [suffixAverage, Function.iterate_succ_apply']
    change (suffixAverage n (fun w => f (rawWord w (raw0 z))) +
        suffixAverage n (fun w => f (rawWord w (raw1 z)))) / 2 =
      rawComplexOperator ((rawComplexOperator^[n]) f) z
    rw [ih, ih]
    unfold rawComplexOperator
    ring

/-- Averaging H1 over every suffix gives the literal two branch signs. -/
theorem highBit_suffix_average (L h k frequency n : ℕ) (c : ZMod (2 ^ L) → ℂ)
    (hscale : h + 3 = n + k + 1) (hL : L ≤ h + 1) (hfrequency : Odd frequency)
    (b : Bool) (z : RawState) :
    (rawComplexOperator^[n]) (cylinderCharacter L k frequency c)
        (rawStep b (levelTranslation ((2 : Z2) ^ (h + 1)) z)) =
      firstBitSign b * (rawComplexOperator^[n]) (cylinderCharacter L k frequency c)
        (rawStep b z) := by
  rw [← suffixAverage_rawWord, ← suffixAverage_rawWord]
  apply suffixAverage_mul
  intro w hw
  rcases z with ⟨s, D⟩
  exact highBit_cylinder_character L h k frequency c b w
    (by simpa only [hw] using hscale) hL hfrequency s D

theorem continuous_offsetChar (k frequency : ℕ) : Continuous (offsetChar k frequency) := by
  change Continuous (fun x : Z2 =>
    ZMod.stdAddChar ((frequency : ZMod (2 ^ (k + 1))) * dyadicResidue (k + 1) x))
  exact (continuous_of_discreteTopology : Continuous
    (fun a : ZMod (2 ^ (k + 1)) => ZMod.stdAddChar ((frequency : ZMod (2 ^ (k + 1))) * a))).comp
      (continuous_toZModPow (k + 1))

theorem continuous_cylinderCharacter (L k frequency : ℕ) (c : ZMod (2 ^ L) → ℂ) :
    Continuous (cylinderCharacter L k frequency c) :=
  (((continuous_of_discreteTopology : Continuous c).comp
    (continuous_toZModPow L)).comp continuous_fst).mul
      ((continuous_offsetChar k frequency).comp continuous_snd)

def cylinderCharacterMap (L k frequency : ℕ) (c : ZMod (2 ^ L) → ℂ) : C(RawState, ℂ) :=
  ⟨cylinderCharacter L k frequency c, continuous_cylinderCharacter L k frequency c⟩

/-- The actual continuous cylinder character as an element of product-Haar L2. -/
def cylinderCharacterL2 (L k frequency : ℕ) (c : ZMod (2 ^ L) → ℂ) : RawL2 :=
  ContinuousMap.toLp 2 rawHaar ℂ (cylinderCharacterMap L k frequency c)

theorem cylinderCharacterL2_coeFn (L k frequency : ℕ) (c : ZMod (2 ^ L) → ℂ) :
    (cylinderCharacterL2 L k frequency c : RawState → ℂ) =ᵐ[rawHaar]
      cylinderCharacter L k frequency c :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := rawHaar) (𝕜 := ℂ)
    (cylinderCharacterMap L k frequency c)

theorem levelKoopman_coeFn (delta : Z2) (f : RawL2) :
    (levelKoopman delta f : RawState → ℂ) =ᵐ[rawHaar] f ∘ levelTranslation delta :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_levelTranslation delta)

/-- Passage from a pointwise branch identity to its L2 equivalence class. -/
theorem koopman0_translation_of_representative (delta : Z2) (f : RawL2)
    (g : RawState → ℂ) (hfg : (f : RawState → ℂ) =ᵐ[rawHaar] g)
    (hg : ∀ z, g (raw0 (levelTranslation delta z)) = g (raw0 z)) :
    levelKoopman delta (koopman0 f) = koopman0 f := by
  apply Lp.ext
  have hT := measurePreserving_levelTranslation delta
  have hK := hT.quasiMeasurePreserving.ae_eq_comp (koopman0_coeFn f)
  have hgT := (measurePreserving_raw0.comp hT).quasiMeasurePreserving.ae_eq_comp hfg
  have hg0 := measurePreserving_raw0.quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [levelKoopman_coeFn delta (koopman0 f), hK, hgT, hg0,
    koopman0_coeFn f] with z ht hk hgt hgz hz
  simp only [Function.comp_apply] at ht hk hgt hgz hz
  exact ht.trans (hk.trans (hgt.trans ((hg z).trans (hgz.symm.trans hz.symm))))

theorem koopman1_translation_of_representative (delta : Z2) (f : RawL2)
    (g : RawState → ℂ) (hfg : (f : RawState → ℂ) =ᵐ[rawHaar] g)
    (hg : ∀ z, g (raw1 (levelTranslation delta z)) = -g (raw1 z)) :
    levelKoopman delta (koopman1 f) = -(koopman1 f) := by
  apply Lp.ext
  have hT := measurePreserving_levelTranslation delta
  have hK := hT.quasiMeasurePreserving.ae_eq_comp (koopman1_coeFn f)
  have hgT := (measurePreserving_raw1.comp hT).quasiMeasurePreserving.ae_eq_comp hfg
  have hg1 := measurePreserving_raw1.quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [levelKoopman_coeFn delta (koopman1 f), hK, hgT, hg1,
    koopman1_coeFn f, Lp.coeFn_neg (koopman1 f)] with z ht hk hgt hgz hz hn
  simp only [Function.comp_apply, Pi.neg_apply] at ht hk hgt hgz hz hn
  calc
    (levelKoopman delta (koopman1 f) : RawL2) z = g (raw1 (levelTranslation delta z)) :=
      ht.trans (hk.trans hgt)
    _ = -g (raw1 z) := hg z
    _ = -((koopman1 f : RawL2) z) := congrArg Neg.neg (hgz.symm.trans hz.symm)
    _ = (-(koopman1 f) : RawL2) z := hn.symm

/-- Every L2 iterate has the literal pointwise operator iterate as its representative. -/
theorem fairL2_iterate_coeFn (f : RawL2) (g : RawState → ℂ)
    (hfg : (f : RawState → ℂ) =ᵐ[rawHaar] g) (n : ℕ) :
    ((fairL2^[n]) f : RawState → ℂ) =ᵐ[rawHaar] (rawComplexOperator^[n]) g := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h0 := measurePreserving_raw0.quasiMeasurePreserving.ae_eq_comp ih
    have h1 := measurePreserving_raw1.quasiMeasurePreserving.ae_eq_comp ih
    filter_upwards [fairL2_coeFn ((fairL2^[n]) f), h0, h1] with z hz h0z h1z
    simp only [Function.comp_apply] at h0z h1z
    simpa only [rawComplexOperator, h0z, h1z] using hz

/-- The concrete H1 cancellation inputs of `N04RawL2.raw_energy_half_of_translation`. -/
theorem highBit_L2_translation (L h k frequency n : ℕ) (c : ZMod (2 ^ L) → ℂ)
    (hscale : h + 3 = n + k + 1) (hL : L ≤ h + 1) (hfrequency : Odd frequency) :
    let f := (fairL2^[n]) (cylinderCharacterL2 L k frequency c)
    levelKoopman ((2 : Z2) ^ (h + 1)) (koopman0 f) = koopman0 f ∧
      levelKoopman ((2 : Z2) ^ (h + 1)) (koopman1 f) = -(koopman1 f) := by
  let g := (rawComplexOperator^[n]) (cylinderCharacter L k frequency c)
  have hf := fairL2_iterate_coeFn (cylinderCharacterL2 L k frequency c)
    (cylinderCharacter L k frequency c) (cylinderCharacterL2_coeFn L k frequency c) n
  constructor
  · apply koopman0_translation_of_representative _ _ g hf
    intro z
    simpa only [g, rawStep, firstBitSign, Bool.false_eq_true, ite_false, one_mul] using
      highBit_suffix_average L h k frequency n c hscale hL hfrequency false z
  · apply koopman1_translation_of_representative _ _ g hf
    intro z
    simpa only [g, rawStep, firstBitSign, ite_true, neg_one_mul] using
      highBit_suffix_average L h k frequency n c hscale hL hfrequency true z

/-- Exact high-bit energy halving for the actual cylinder-character L2 iterate. -/
theorem highBit_raw_energy_halving (L h k frequency n : ℕ) (c : ZMod (2 ^ L) → ℂ)
    (hscale : h + 3 = n + k + 1) (hL : L ≤ h + 1) (hfrequency : Odd frequency) :
    ‖fairL2 ((fairL2^[n]) (cylinderCharacterL2 L k frequency c))‖ ^ 2 =
      ‖(fairL2^[n]) (cylinderCharacterL2 L k frequency c)‖ ^ 2 / 2 := by
  have ht := highBit_L2_translation L h k frequency n c hscale hL hfrequency
  exact raw_energy_half_of_translation _ ((2 : Z2) ^ (h + 1)) ht.1 ht.2

/-- Source H2 with the high-bit scale chosen explicitly. `n` is the suffix
length, so this is the energy recurrence from step `n` to step `n+1`. -/
theorem raw_character_energy_halving (L k frequency n : ℕ) (c : ZMod (2 ^ L) → ℂ)
    (hn : 2 ≤ n) (hL : L + 1 ≤ n + k) (hfrequency : Odd frequency) :
    ‖fairL2 ((fairL2^[n]) (cylinderCharacterL2 L k frequency c))‖ ^ 2 =
      ‖(fairL2^[n]) (cylinderCharacterL2 L k frequency c)‖ ^ 2 / 2 := by
  exact highBit_raw_energy_halving L (n + k - 2) k frequency n c
    (by omega) (by omega) hfrequency

end
end Collatz.N04RawCompact
