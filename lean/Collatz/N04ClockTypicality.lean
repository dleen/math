import Collatz.N04HoldingContinuityTransfer
import Collatz.N04EpochOccupation

/-!
# Literal finite-clock N04 bias observers

The cap replaces `v₂(3^s-1)` by its truncation at `k`, as in
`artifacts/n04-h2-1004/working.md`, section 5. The observer scans the literal
raw rows until the requested later odd-level, odd-offset epoch, with zero
reward when the physical horizon expires. It does not refresh the offset or
condition on future survival. Integer agreement away from the boundary is
proved in `N04ClockControl`.
-/

namespace Collatz.N04ClockTypicality

noncomputable section

open Set Filter Topology MeasureTheory
open Collatz.ShortcutPair Collatz.N04RawCompact
open Collatz.N04OddHolding Collatz.N04HoldingContinuityTransfer
open Collatz.N04EpochOccupation
open scoped BigOperators

local instance clockTypicalityMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance clockTypicalityBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

def RealJointPrecision (q : ℕ) (f : RawState → ℝ) : Prop :=
  ∀ z z', jointResidue q z = jointResidue q z' → f z = f z'

theorem RealJointPrecision.refine {q r : ℕ} {f : RawState → ℝ}
    (hf : RealJointPrecision q f) (hqr : q ≤ r) : RealJointPrecision r f :=
  fun _ _ h => hf _ _ (jointResidue_refine hqr h)

def realGridValues (q : ℕ) (f : RawState → ℝ) (a : ResiduePair q) : ℝ :=
  f (jointLift q a)

theorem realGridValues_jointResidue {q : ℕ} {f : RawState → ℝ}
    (hf : RealJointPrecision q f) (z : RawState) :
    realGridValues q f (jointResidue q z) = f z :=
  hf _ _ (jointResidue_jointLift q (jointResidue q z))

theorem RealJointPrecision.continuous {q : ℕ} {f : RawState → ℝ}
    (hf : RealJointPrecision q f) : Continuous f := by
  have hc := (continuous_of_discreteTopology : Continuous (realGridValues q f)).comp
    (continuous_jointResidue q)
  have heq : realGridValues q f ∘ jointResidue q = f :=
    funext (realGridValues_jointResidue hf)
  rwa [heq] at hc

/-- `min(v₂(x),k)`, also assigning the cap to zero. -/
def cappedValuation (k : ℕ) (x : Z2) : ℕ :=
  ∑ i ∈ Finset.range k, if dyadicResidue (i + 1) x = 0 then 1 else 0

theorem cappedValuation_le (k : ℕ) (x : Z2) : cappedValuation k x ≤ k := by
  calc
    cappedValuation k x ≤ ∑ _i ∈ Finset.range k, 1 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> omega
    _ = k := by simp

theorem dyadicResidue_intCast_eq_zero (q : ℕ) (x : ℤ) :
    dyadicResidue q (x : Z2) = 0 ↔ (2 : ℤ) ^ q ∣ x := by
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- The finite digit definition has exactly the source's integer valuation
meaning. The nonzero premise prevents the library's `v₂(0)=0` convention. -/
theorem cappedValuation_intCast (k : ℕ) (x : ℤ) (hx : x ≠ 0) :
    cappedValuation k (x : Z2) = min (Valuation.v x) k := by
  induction k with
  | zero => simp [cappedValuation]
  | succ k ih =>
    unfold cappedValuation at ih ⊢
    rw [Finset.sum_range_succ, ih]
    by_cases hv : k + 1 ≤ Valuation.v x
    · have hr : dyadicResidue (k + 1) (x : Z2) = 0 :=
        (dyadicResidue_intCast_eq_zero _ _).mpr
          ((Valuation.pow_dvd_iff _ _).mpr (Or.inr hv))
      simp only [hr, ite_true]
      omega
    · have hr : dyadicResidue (k + 1) (x : Z2) ≠ 0 := by
        intro h
        have hd := (Valuation.pow_dvd_iff _ _).mp
          ((dyadicResidue_intCast_eq_zero _ _).mp h)
        exact hv (hd.resolve_left hx)
      simp only [hr, ite_false, add_zero]
      omega

@[simp] theorem cappedValuation_zero (k : ℕ) : cappedValuation k (0 : Z2) = k := by
  simp [cappedValuation]

/-- The level cap is `min(v₂(3^s-1),k)` at every positive ordinary level. -/
theorem cappedLevelExponent_intCast (k s : ℕ) (hs : 0 < s) :
    cappedValuation k (threePow (s : Z2) - 1) = min (Valuation.levelExponent s) k := by
  have he : threePow (s : Z2) - 1 = -(((1 : ℤ) - 3 ^ s : ℤ) : Z2) := by
    rw [threePow_natCast]
    push_cast
    ring
  rw [he, ← Int.cast_neg, cappedValuation_intCast _ _
    (neg_ne_zero.mpr (Valuation.levelCoefficient_ne_zero hs))]
  have hv : Valuation.v (-((1 : ℤ) - 3 ^ s)) = Valuation.v ((1 : ℤ) - 3 ^ s) := by
    simp only [Valuation.v, padicValInt, Int.natAbs_neg]
  rw [hv, Valuation.v_levelCoefficient hs]

theorem cappedValuation_congr {k q : ℕ} (hkq : k ≤ q) {x y : Z2}
    (hxy : dyadicResidue q x = dyadicResidue q y) :
    cappedValuation k x = cappedValuation k y := by
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i + 1 ≤ q := by have := Finset.mem_range.mp hi; omega
  have h := dyadicResidue_eq_of_dvd (i + 1)
    ((pow_dvd_pow (2 : Z2) hle).trans ((dyadicResidue_eq_iff_dvd q x y).mp hxy))
  rw [h]

/-- The exact capped conditional mean from Lemma C:
`min(v₂(D),e) + 1_{2^e divides D}`, where `e=min(v₂(3^s-1),k)`. -/
def cappedHoldingMean (k : ℕ) (z : RawState) : ℝ :=
  let e := cappedValuation k (threePow z.1 - 1)
  (cappedValuation e z.2 : ℝ) + if dyadicResidue e z.2 = 0 then 1 else 0

theorem cappedHoldingMean_nonneg (k : ℕ) (z : RawState) :
    0 ≤ cappedHoldingMean k z := by
  dsimp only [cappedHoldingMean]
  split_ifs <;> positivity

theorem cappedHoldingMean_le (k : ℕ) (z : RawState) :
    cappedHoldingMean k z ≤ (k : ℝ) + 1 := by
  have he := cappedValuation_le k (threePow z.1 - 1)
  have hd := cappedValuation_le (cappedValuation k (threePow z.1 - 1)) z.2
  have hc : (cappedValuation (cappedValuation k (threePow z.1 - 1)) z.2 : ℝ) ≤ k := by
    exact_mod_cast hd.trans he
  dsimp only [cappedHoldingMean]
  split_ifs <;> linarith

theorem cappedHoldingMean_precision (k : ℕ) :
    RealJointPrecision k (cappedHoldingMean k) := by
  intro z z' h
  have hs : dyadicResidue k (threePow z.1 - 1) =
      dyadicResidue k (threePow z'.1 - 1) := by
    rw [map_sub, map_sub, threePow_dyadic_congruence k (congrArg Prod.fst h)]
  have he := cappedValuation_congr le_rfl hs
  have hd := congrArg Prod.snd h
  have he_le := cappedValuation_le k (threePow z'.1 - 1)
  have ht := cappedValuation_congr he_le hd
  have hr := dyadicResidue_eq_of_dvd (cappedValuation k (threePow z'.1 - 1))
    ((pow_dvd_pow (2 : Z2) he_le).trans
      ((dyadicResidue_eq_iff_dvd k z.2 z'.2).mp hd))
  dsimp only [cappedHoldingMean]
  rw [he, ht, hr]

/-- The actual capped predictable even-landing holding excess.
At an odd-offset, odd-level state these children are the two actual landings. -/
def cappedBias (k : ℕ) (z : RawState) : ℝ :=
  (cappedHoldingMean k (raw0 z) + cappedHoldingMean k (raw1 z)) / 2 - 1

theorem cappedBias_abs_le (k : ℕ) (z : RawState) :
    |cappedBias k z| ≤ (k : ℝ) + 1 := by
  rw [abs_le]
  have h0 := cappedHoldingMean_nonneg k (raw0 z)
  have h1 := cappedHoldingMean_nonneg k (raw1 z)
  have h2 := cappedHoldingMean_le k (raw0 z)
  have h3 := cappedHoldingMean_le k (raw1 z)
  unfold cappedBias
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]

theorem cappedBias_precision (k : ℕ) :
    RealJointPrecision (k + 1) (cappedBias k) := by
  intro z z' h
  have h0 := cappedHoldingMean_precision k _ _ (jointResidue_rawStep k false h)
  have h1 := cappedHoldingMean_precision k _ _ (jointResidue_rawStep k true h)
  simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at h0 h1
  simp only [cappedBias, h0, h1]

def isEpoch (z : RawState) : Prop :=
  parityP z.1 = true ∧ parityP z.2 = true

instance isEpochDecidable (z : RawState) : Decidable (isEpoch z) :=
  inferInstanceAs (Decidable (parityP z.1 = true ∧ parityP z.2 = true))

theorem isEpoch_congr {q : ℕ} (hq : 1 ≤ q) {z z' : RawState}
    (h : jointResidue q z = jointResidue q z') : isEpoch z ↔ isEpoch z' := by
  have h1 := jointResidue_refine hq h
  have hd := parityP_eq_of_jointResidue_eq h1
  have hs : parityP z.1 = parityP z'.1 := by
    have he := congrArg Prod.fst h1
    change dyadicResidue 1 z.1 = dyadicResidue 1 z'.1 at he
    rw [residue_one_eq_parity] at he
    simp only [parityP, he]
  simp only [isEpoch, hs, hd]

/-- Reward at later epoch `ell`, with zero if the physical raw clock exceeds
`H`. For `ell=0` the initial state is used, so a section start is counted once. -/
def finiteEpochReward (f : RawState → ℝ) : ℕ → ℕ → RawState → ℝ
  | 0, ell, z => if ell = 0 then f z else 0
  | H + 1, ell, z => if ell = 0 then f z else
      ((if isEpoch (raw0 z) then finiteEpochReward f H (ell - 1) (raw0 z)
        else finiteEpochReward f H ell (raw0 z)) +
       (if isEpoch (raw1 z) then finiteEpochReward f H (ell - 1) (raw1 z)
        else finiteEpochReward f H ell (raw1 z))) / 2

@[simp] theorem finiteEpochReward_zero_lag (f : RawState → ℝ) (H : ℕ) (z : RawState) :
    finiteEpochReward f H 0 z = f z := by
  cases H <;> simp [finiteEpochReward]

theorem finiteEpochReward_abs_le {f : RawState → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ z, |f z| ≤ B) (H ell : ℕ) (z : RawState) :
    |finiteEpochReward f H ell z| ≤ B := by
  induction H generalizing ell z with
  | zero => by_cases h : ell = 0 <;> simp [finiteEpochReward, h, hf z, hB]
  | succ H ih =>
    by_cases h : ell = 0
    · simp [finiteEpochReward, h, hf z]
    · have h0 : |(if isEpoch (raw0 z) then finiteEpochReward f H (ell - 1) (raw0 z)
          else finiteEpochReward f H ell (raw0 z))| ≤ B := by
        split_ifs <;> exact ih _ _
      have h1 : |(if isEpoch (raw1 z) then finiteEpochReward f H (ell - 1) (raw1 z)
          else finiteEpochReward f H ell (raw1 z))| ≤ B := by
        split_ifs <;> exact ih _ _
      rw [finiteEpochReward]
      simp only [h, ite_false, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_div_of_nonneg_right (abs_add_le _ _ |>.trans
        (add_le_add h0 h1)) (by norm_num)).trans_eq (by ring)

theorem finiteEpochReward_precision {q : ℕ} {f : RawState → ℝ}
    (hq : 1 ≤ q) (hf : RealJointPrecision q f) (H ell : ℕ) :
    RealJointPrecision (H + q) (finiteEpochReward f H ell) := by
  induction H generalizing ell with
  | zero =>
    intro z z' h
    by_cases he : ell = 0
    · simp only [finiteEpochReward, he, ite_true]
      have h' : jointResidue q z = jointResidue q z' := by
        exact jointResidue_refine (show q ≤ 0 + q by omega) h
      exact hf _ _ h'
    · simp [finiteEpochReward, he]
  | succ H ih =>
    intro z z' h
    by_cases he : ell = 0
    · simp only [finiteEpochReward, he, ite_true]
      exact hf _ _ (jointResidue_refine (by omega) h)
    · have ht : jointResidue (H + q + 1) z = jointResidue (H + q + 1) z' := by
        rw [show H + 1 + q = H + q + 1 by omega] at h
        exact h
      have h0 := jointResidue_rawStep (H + q) false ht
      have h1 := jointResidue_rawStep (H + q) true ht
      simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at h0 h1
      have hp0 := isEpoch_congr (by omega : 1 ≤ H + q) h0
      have hp1 := isEpoch_congr (by omega : 1 ≤ H + q) h1
      simp only [finiteEpochReward, he, ite_false, hp0, hp1,
        ih ell _ _ h0, ih (ell - 1) _ _ h0, ih ell _ _ h1, ih (ell - 1) _ _ h1]

/-- `F^H_(k,L)`: average of the requested lags `L,...,2L`, all sharing the
same physical horizon. -/
def truncatedCesaroBias (k L H : ℕ) (z : RawState) : ℝ :=
  (∑ i ∈ Finset.range (L + 1), finiteEpochReward (cappedBias k) H (L + i) z) /
    (L + 1 : ℕ)

theorem truncatedCesaroBias_abs_le (k L H : ℕ) (z : RawState) :
    |truncatedCesaroBias k L H z| ≤ (k : ℝ) + 1 := by
  have hb (i : ℕ) := finiteEpochReward_abs_le
    (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (cappedBias_abs_le k) H (L + i) z
  have hsum : |∑ i ∈ Finset.range (L + 1),
      finiteEpochReward (cappedBias k) H (L + i) z| ≤
      (L + 1 : ℕ) * ((k : ℝ) + 1) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (L + 1),
          |finiteEpochReward (cappedBias k) H (L + i) z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (L + 1), ((k : ℝ) + 1) :=
        Finset.sum_le_sum (fun i _ => hb i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold truncatedCesaroBias
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (L + 1 : ℕ))]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (L + 1 : ℕ))).mpr
  simpa only [mul_comm] using hsum

/-- A slightly sharper precision than the source's `H+k+3`. -/
theorem truncatedCesaroBias_precision (k L H : ℕ) :
    RealJointPrecision (H + k + 1) (truncatedCesaroBias k L H) := by
  intro z z' h
  unfold truncatedCesaroBias
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact finiteEpochReward_precision (by omega : 1 ≤ k + 1)
    (cappedBias_precision k) H (L + i) _ _
      (by rw [show H + k + 1 = H + (k + 1) by omega] at h; exact h)

theorem truncatedCesaroBias_source_precision (k L H : ℕ) :
    RealJointPrecision (H + k + 3) (truncatedCesaroBias k L H) :=
  (truncatedCesaroBias_precision k L H).refine (by omega)

theorem continuous_truncatedCesaroBias (k L H : ℕ) :
    Continuous (truncatedCesaroBias k L H) :=
  (truncatedCesaroBias_precision k L H).continuous

theorem measurable_truncatedCesaroBias (k L H : ℕ) :
    Measurable (truncatedCesaroBias k L H) :=
  (continuous_truncatedCesaroBias k L H).measurable

/-- Source epoch coordinates use `s=2J+1`. -/
def sourceTruncatedBias (k L H : ℕ) (z : RawState) : ℝ :=
  truncatedCesaroBias k L H (epochEmbed z)

theorem jointResidue_epochEmbed {q : ℕ} {z z' : RawState}
    (h : jointResidue q z = jointResidue q z') :
    jointResidue q (epochEmbed z) = jointResidue q (epochEmbed z') := by
  apply Prod.ext
  · have hs := congrArg Prod.fst h
    change dyadicResidue q z.1 = dyadicResidue q z'.1 at hs
    change dyadicResidue q (2 * z.1 + 1) = dyadicResidue q (2 * z'.1 + 1)
    simp only [map_add, map_mul, map_ofNat, map_one, hs]
  · change dyadicResidue q z.2 = dyadicResidue q z'.2
    exact congrArg Prod.snd h

theorem sourceTruncatedBias_precision (k L H : ℕ) :
    RealJointPrecision (H + k + 3) (sourceTruncatedBias k L H) :=
  fun _ _ h => truncatedCesaroBias_source_precision k L H _ _
    (jointResidue_epochEmbed h)

/-- Pull the actual odd offset back to its Haar chart `D=2x+1`. -/
def oddChart (z : RawState) : RawState := (z.1, 2 * z.2 + 1)

theorem jointResidue_oddChart {q : ℕ} {z z' : RawState}
    (h : jointResidue q z = jointResidue q z') :
    jointResidue q (oddChart z) = jointResidue q (oddChart z') := by
  apply Prod.ext
  · change dyadicResidue q z.1 = dyadicResidue q z'.1
    exact congrArg Prod.fst h
  · have hd := congrArg Prod.snd h
    change dyadicResidue q z.2 = dyadicResidue q z'.2 at hd
    change dyadicResidue q (2 * z.2 + 1) = dyadicResidue q (2 * z'.2 + 1)
    simp only [map_add, map_mul, map_ofNat, map_one, hd]

def chartTruncatedBias (k L H : ℕ) (z : RawState) : ℝ :=
  sourceTruncatedBias k L H (oddChart z)

theorem chartTruncatedBias_precision (k L H : ℕ) :
    RealJointPrecision (H + k + 3) (chartTruncatedBias k L H) :=
  fun _ _ h => sourceTruncatedBias_precision k L H _ _ (jointResidue_oddChart h)

theorem chartTruncatedBias_abs_le (k L H : ℕ) (z : RawState) :
    |chartTruncatedBias k L H z| ≤ (k : ℝ) + 1 :=
  truncatedCesaroBias_abs_le k L H _

end
end Collatz.N04ClockTypicality
