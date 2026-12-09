import Collatz.N04CharacterDecay
import Collatz.N04CriticalCollision
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Actual dyadic precision of the N04 raw character iterates

Joint precision means equality on the actual pair of dyadic residues, not
an assumed finite-state proxy. Exponent congruence and literal branch transport
show that each raw step consumes at most one joint digit.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Set Filter Topology MeasureTheory
open Collatz.ShortcutPair
open scoped BigOperators ENNReal InnerProductSpace

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

theorem dyadicResidue_eq_iff_dvd (q : ℕ) (x y : Z2) :
    dyadicResidue q x = dyadicResidue q y ↔ (2 : Z2) ^ q ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub]
  change x - y ∈ RingHom.ker (PadicInt.toZModPow (p := 2) q) ↔ _
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  norm_num

theorem dyadicResidue_pow_self (q : ℕ) : dyadicResidue q ((2 : Z2) ^ q) = 0 := by
  rw [map_pow, map_ofNat]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ q)

/-- The exponent's value at a dyadic generator is one modulo that generator. -/
theorem threePow_dyadic_generator (q : ℕ) :
    (2 : Z2) ^ q ∣ threePow ((2 : Z2) ^ q) - 1 := by
  cases q with
  | zero => simp
  | succ h =>
    exact (pow_dvd_pow (2 : Z2) (by omega)).trans (threePow_highBit_divisible h)

/-- Extend the generator congruence to its whole two-adic ideal by continuity. -/
theorem threePow_dyadic_multiple (q : ℕ) (a : Z2) :
    (2 : Z2) ^ q ∣ threePow ((2 : Z2) ^ q * a) - 1 := by
  have hc : Continuous (fun x : Z2 => dyadicResidue q (threePow ((2 : Z2) ^ q * x))) :=
    (continuous_toZModPow q).comp
      (continuous_threePow.comp (continuous_const.mul continuous_id))
  have hg : dyadicResidue q (threePow ((2 : Z2) ^ q)) = 1 := by
    have h := dyadicResidue_eq_of_dvd q (threePow_dyadic_generator q)
    simpa only [map_one] using h
  have heq := PadicInt.denseRange_natCast.equalizer hc continuous_const
    (funext fun n => by
      change dyadicResidue q (threePow ((2 : Z2) ^ q * (n : Z2))) = (1 : ZMod (2 ^ q))
      have hn := threeChar.map_nsmul_eq_pow n ((2 : Z2) ^ q)
      change threePow (n • ((2 : Z2) ^ q)) = threePow ((2 : Z2) ^ q) ^ n at hn
      rw [nsmul_eq_mul, mul_comm] at hn
      rw [hn, map_pow, hg, one_pow])
  have ha := congrFun heq a
  exact (dyadicResidue_eq_iff_dvd q _ _).mp (by simpa only [map_one] using ha)

theorem threePow_dyadic_period {q : ℕ} {delta : Z2} (hd : (2 : Z2) ^ q ∣ delta) :
    (2 : Z2) ^ q ∣ threePow delta - 1 := by
  rcases hd with ⟨a, rfl⟩
  exact threePow_dyadic_multiple q a

/-- Equality of level residues forces equality of exponent residues at the same precision. -/
theorem threePow_dyadic_congruence (q : ℕ) {s t : Z2}
    (hst : dyadicResidue q s = dyadicResidue q t) :
    dyadicResidue q (threePow s) = dyadicResidue q (threePow t) := by
  have hd : (2 : Z2) ^ q ∣ s - t := (dyadicResidue_eq_iff_dvd q s t).mp hst
  have hp := threePow_dyadic_period hd
  have he : threePow s - threePow t = threePow t * (threePow (s - t) - 1) := by
    calc
      threePow s - threePow t = threePow (t + (s - t)) - threePow t := by
        congr 2
        ring
      _ = _ := by rw [threePow_add]; ring
  apply dyadicResidue_eq_of_dvd
  rw [he]
  exact dvd_mul_of_dvd_right hp _

abbrev ResiduePair (q : ℕ) := ZMod (2 ^ q) × ZMod (2 ^ q)

def jointResidue (q : ℕ) (z : RawState) : ResiduePair q :=
  (dyadicResidue q z.1, dyadicResidue q z.2)

def JointPrecision (q : ℕ) (f : RawState → ℂ) : Prop :=
  ∀ z z', jointResidue q z = jointResidue q z' → f z = f z'

theorem jointResidue_refine {q r : ℕ} (hqr : q ≤ r) {z z' : RawState}
    (h : jointResidue r z = jointResidue r z') : jointResidue q z = jointResidue q z' := by
  apply Prod.ext
  · exact dyadicResidue_eq_of_dvd q ((pow_dvd_pow (2 : Z2) hqr).trans
      ((dyadicResidue_eq_iff_dvd r z.1 z'.1).mp (congrArg Prod.fst h)))
  · exact dyadicResidue_eq_of_dvd q ((pow_dvd_pow (2 : Z2) hqr).trans
      ((dyadicResidue_eq_iff_dvd r z.2 z'.2).mp (congrArg Prod.snd h)))

/-- Literal raw steps consume one digit, including their parity selector and exponent. -/
theorem jointResidue_rawStep (q : ℕ) (b : Bool) {z z' : RawState}
    (h : jointResidue (q + 1) z = jointResidue (q + 1) z') :
    jointResidue q (rawStep b z) = jointResidue q (rawStep b z') := by
  have hs : (2 : Z2) ^ (q + 1) ∣ z'.1 - z.1 :=
    (dyadicResidue_eq_iff_dvd _ _ _).mp (congrArg Prod.fst h.symm)
  have hd : (2 : Z2) ^ (q + 1) ∣ z'.2 - z.2 :=
    (dyadicResidue_eq_iff_dvd _ _ _).mp (congrArg Prod.snd h.symm)
  have ht := rawStep_dyadic_transport b q z.1 (z'.1 - z.1) z.2 z'.2 hd
    (threePow_dyadic_period hs)
  have hz : z = (z.1, z.2) := (Prod.eta z).symm
  have hz' : z' = (z.1 + (z'.1 - z.1), z'.2) := by
    apply Prod.ext
    · ring
    · rfl
  rw [← hz, ← hz'] at ht
  apply Prod.ext
  · apply (dyadicResidue_eq_of_dvd q ?_).symm
    rw [ht.1, add_sub_cancel_left]
    exact (pow_dvd_pow (2 : Z2) (by omega)).trans hs
  · exact (dyadicResidue_eq_of_dvd q ht.2).symm

theorem rawComplexOperator_jointPrecision {q : ℕ} {f : RawState → ℂ}
    (hf : JointPrecision q f) : JointPrecision (q + 1) (rawComplexOperator f) := by
  intro z z' h
  have h0 := hf _ _ (jointResidue_rawStep q false h)
  have h1 := hf _ _ (jointResidue_rawStep q true h)
  simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at h0 h1
  unfold rawComplexOperator
  rw [h0, h1]

theorem rawComplexOperator_iterate_jointPrecision {q : ℕ} {f : RawState → ℂ}
    (hf : JointPrecision q f) (n : ℕ) :
    JointPrecision (n + q) ((rawComplexOperator^[n]) f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := rawComplexOperator_jointPrecision ih
    simpa only [Nat.add_right_comm] using h

def characterJointPrecision (L k : ℕ) : ℕ := max (max L (k + 1)) 1

theorem cylinderCharacter_jointPrecision (L k frequency : ℕ) (c : ZMod (2 ^ L) → ℂ) :
    JointPrecision (characterJointPrecision L k) (cylinderCharacter L k frequency c) := by
  intro z z' h
  have hL : L ≤ characterJointPrecision L k := by unfold characterJointPrecision; omega
  have hN : k + 1 ≤ characterJointPrecision L k := by unfold characterJointPrecision; omega
  have hs := congrArg Prod.fst (jointResidue_refine hL h)
  change dyadicResidue L z.1 = dyadicResidue L z'.1 at hs
  have hD := congrArg Prod.snd (jointResidue_refine hN h)
  have hc := offsetChar_eq_of_dvd k frequency
    ((dyadicResidue_eq_iff_dvd (k + 1) z.2 z'.2).mp hD)
  unfold cylinderCharacter
  rw [hs, hc]

/-- The exact precision asserted in the stationary critical-energy consumer. -/
theorem raw_character_iterate_jointPrecision (L k frequency n : ℕ)
    (c : ZMod (2 ^ L) → ℂ) :
    JointPrecision (n + characterJointPrecision L k)
      ((rawComplexOperator^[n]) (cylinderCharacter L k frequency c)) :=
  rawComplexOperator_iterate_jointPrecision (cylinderCharacter_jointPrecision L k frequency c) n

def jointLift (q : ℕ) (a : ResiduePair q) : RawState :=
  ((a.1.val : Z2), (a.2.val : Z2))

@[simp] theorem jointResidue_jointLift (q : ℕ) (a : ResiduePair q) :
    jointResidue q (jointLift q a) = a := by
  apply Prod.ext <;> simp [jointResidue, jointLift]

/-- Concrete values on the finite residue grid, obtained by ordinary residue lifts. -/
def gridValues (q : ℕ) (f : RawState → ℂ) (a : ResiduePair q) : ℂ :=
  f (jointLift q a)

theorem gridValues_jointResidue {q : ℕ} {f : RawState → ℂ} (hf : JointPrecision q f)
    (z : RawState) : gridValues q f (jointResidue q z) = f z := by
  exact hf _ _ (jointResidue_jointLift q (jointResidue q z))

theorem continuous_jointResidue (q : ℕ) : Continuous (jointResidue q) :=
  ((continuous_toZModPow q).comp continuous_fst).prodMk
    ((continuous_toZModPow q).comp continuous_snd)

theorem JointPrecision.continuous {q : ℕ} {f : RawState → ℂ} (hf : JointPrecision q f) :
    Continuous f := by
  have hc := (continuous_of_discreteTopology : Continuous (gridValues q f)).comp
    (continuous_jointResidue q)
  have heq : gridValues q f ∘ jointResidue q = f := funext (gridValues_jointResidue hf)
  rw [heq] at hc
  exact hc

/-- Each actual joint residue cell has the product of its two normalized Haar masses. -/
theorem map_jointResidue_singleton (q : ℕ) (a : ResiduePair q) :
    Measure.map (jointResidue q) rawHaar {a} = ((2 : ℝ≥0∞) ^ q)⁻¹ ^ 2 := by
  rw [Measure.map_apply (continuous_jointResidue q).measurable (measurableSet_singleton a)]
  have heq : jointResidue q ⁻¹' {a} =
      ShortcutPair.cylinder q a.1 ×ˢ ShortcutPair.cylinder q a.2 := by
    rcases a with ⟨a, b⟩
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, ShortcutPair.cylinder,
      jointResidue, dyadicResidue, Prod.mk.injEq]
  rw [heq, rawHaar, Measure.prod_prod, haar_cylinder, haar_cylinder, pow_two]

theorem integral_jointGrid (q : ℕ) (F : ResiduePair q → ℂ) :
    ∫ z, F (jointResidue q z) ∂rawHaar =
      (∑ a, F a) / ((2 : ℝ) ^ q) ^ 2 := by
  let mu := Measure.map (jointResidue q) rawHaar
  have hmu : IsProbabilityMeasure mu :=
    inferInstance
  let := hmu
  have hF : Continuous F := continuous_of_discreteTopology
  have hi : Integrable F mu :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  rw [← integral_map_of_stronglyMeasurable (continuous_jointResidue q).measurable
    hF.stronglyMeasurable, integral_fintype hi]
  have hm (a : ResiduePair q) : mu.real {a} = ((2 : ℝ) ^ q)⁻¹ ^ 2 := by
    rw [measureReal_def, map_jointResidue_singleton]
    simp
  simp only [hm, Complex.real_smul]
  rw [← Finset.mul_sum]
  push_cast
  simp only [inv_pow, div_eq_mul_inv, mul_comm]

/-- The actual squared Haar energy of values on the joint residue grid. -/
def jointGridEnergy (q : ℕ) (F : ResiduePair q → ℂ) : ℝ :=
  (∑ a, ‖F a‖ ^ 2) / ((2 : ℝ) ^ q) ^ 2

/-- Any finite-precision raw function represented in L2 has its exact grid energy. -/
theorem norm_sq_eq_jointGridEnergy (q : ℕ) (f : RawL2) (g : RawState → ℂ)
    (hfg : (f : RawState → ℂ) =ᵐ[rawHaar] g) (hg : JointPrecision q g) :
    ‖f‖ ^ 2 = jointGridEnergy q (gridValues q g) := by
  let G : C(RawState, ℂ) := ⟨g, hg.continuous⟩
  have hG : f = ContinuousMap.toLp 2 rawHaar ℂ G := by
    apply Lp.ext
    exact hfg.trans (ContinuousMap.coeFn_toLp (p := 2) (μ := rawHaar) (𝕜 := ℂ) G).symm
  have hinner := ContinuousMap.inner_toLp (μ := rawHaar) (𝕜 := ℂ) G G
  rw [← hG, inner_self_eq_norm_sq_to_K] at hinner
  have heq : (fun z => g z * star (g z)) =
      (fun z => gridValues q g (jointResidue q z) * star (gridValues q g (jointResidue q z))) := by
    funext z
    rw [gridValues_jointResidue hg]
  change (‖f‖ : ℂ) ^ 2 = ∫ z, g z * star (g z) ∂rawHaar at hinner
  rw [← Complex.ofReal_pow] at hinner
  have hgrid := integral_jointGrid q (fun a => gridValues q g a * star (gridValues q g a))
  rw [heq] at hinner
  rw [hgrid] at hinner
  apply Complex.ofReal_injective
  rw [hinner]
  unfold jointGridEnergy
  have hmul (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact Complex.mul_conj' z
  simp_rw [hmul]
  push_cast
  rfl

/-- Identifying the concrete residue pair grid with the existing critical-collision cell type. -/
def residuePairEquivJointCell (q : ℕ) : ResiduePair q ≃ Collatz.N04CriticalCollision.JointCell q :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, ZMod.card, show 2 * q = q + q by omega, pow_add])

def finiteCellValues (q : ℕ) (f : RawState → ℂ) : Collatz.N04CriticalCollision.JointCell q → ℂ :=
  gridValues q f ∘ (residuePairEquivJointCell q).symm

/-- The critical-cell energy is exactly the grid energy, with matching normalization. -/
theorem haarEnergy_finiteCellValues (q : ℕ) (f : RawState → ℂ) :
    Collatz.N04CriticalCollision.haarEnergy q (finiteCellValues q f) =
      jointGridEnergy q (gridValues q f) := by
  unfold Collatz.N04CriticalCollision.haarEnergy jointGridEnergy finiteCellValues
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp (residuePairEquivJointCell q).symm (fun a => ‖gridValues q f a‖ ^ 2)]

/-- The finite-grid energy in the critical-cell consumer is the actual raw L2 energy. -/
theorem raw_character_grid_energy (L k frequency n : ℕ) (c : ZMod (2 ^ L) → ℂ) :
    jointGridEnergy (n + characterJointPrecision L k)
      (gridValues (n + characterJointPrecision L k)
        ((rawComplexOperator^[n]) (cylinderCharacter L k frequency c))) =
      ‖(fairL2^[n]) (cylinderCharacterL2 L k frequency c)‖ ^ 2 := by
  exact (norm_sq_eq_jointGridEnergy _ _ _
    (fairL2_iterate_coeFn _ _ (cylinderCharacterL2_coeFn L k frequency c) n)
    (raw_character_iterate_jointPrecision L k frequency n c)).symm

theorem raw_character_grid_energy_bound (L k frequency n : ℕ)
    (c : ZMod (2 ^ L) → ℂ) (hfrequency : Odd frequency) :
    jointGridEnergy (n + characterJointPrecision L k)
      (gridValues (n + characterJointPrecision L k)
        ((rawComplexOperator^[n]) (cylinderCharacter L k frequency c))) ≤
      ((2 : ℝ) ^ characterEnergyOnset L k * ‖cylinderCharacterL2 L k frequency c‖ ^ 2) /
        (2 : ℝ) ^ n := by
  rw [raw_character_grid_energy]
  exact raw_character_energy_bound L k frequency n c hfrequency

/-- The actual raw character supplies the energy hypothesis of the critical-cell bound. -/
theorem raw_character_finiteCell_energy_bound (L k frequency n : ℕ)
    (c : ZMod (2 ^ L) → ℂ) (hfrequency : Odd frequency) :
    Collatz.N04CriticalCollision.haarEnergy (n + characterJointPrecision L k)
      (finiteCellValues (n + characterJointPrecision L k)
        ((rawComplexOperator^[n]) (cylinderCharacter L k frequency c))) ≤
      ((2 : ℝ) ^ characterEnergyOnset L k * ‖cylinderCharacterL2 L k frequency c‖ ^ 2) /
        (2 : ℝ) ^ n := by
  rw [haarEnergy_finiteCellValues]
  exact raw_character_grid_energy_bound L k frequency n c hfrequency

end
end Collatz.N04RawCompact
