import Collatz.N04HoldingContinuityTransfer
import Collatz.N04EpochBudget

/-!
# Finite truncations of the literal positive raw return

The truncation uses the first positive visit to `epochSection`. In particular
there is no identity extension at either exceptional epoch level. Both the
endpoint kernel and the real reward recursion are constructed from the two
literal raw rows. The kernel is exactly the finite sum of first-return rows.
-/

namespace Collatz.N04FiniteReturnContinuity

noncomputable section

open Set MeasureTheory ProbabilityTheory
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04EpochOccupation
open scoped ENNReal ProbabilityTheory BigOperators
open scoped Classical

local instance finiteReturnMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance finiteReturnBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

/-- Destinations in the section terminate immediately; all others continue. -/
def returnGate {Y : Type*} (f g : RawState → Y) (z : RawState) : Y :=
  if z ∈ epochSection then f z else g z

theorem continuous_returnGate {Y : Type*} [TopologicalSpace Y]
    {f g : RawState → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (returnGate f g) := by
  apply Continuous.if _ hf hg
  intro z hz
  change z ∈ frontier epochSection at hz
  rw [clopen_epochSection.frontier_eq] at hz
  exact False.elim hz

/-- Endpoint mass returned within `H` positive raw transitions. -/
def finiteReturnKernel : ℕ → Kernel RawState RawState
  | 0 => 0
  | H + 1 => terminalKernel + finiteReturnKernel H ∘ₖ killedKernel

set_option maxHeartbeats 800000 in
/-- The finite truncation is the actual first-return series, not a proxy. -/
theorem finiteReturnKernel_eq_sum (H : ℕ) :
    finiteReturnKernel H =
      ∑ n ∈ Finset.range H, terminalKernel ∘ₖ (killedKernel ^ n) := by
  induction H with
  | zero => simp [finiteReturnKernel]
  | succ H ih =>
      rw [finiteReturnKernel, ih]
      have hcomp :
          (∑ n ∈ Finset.range H, terminalKernel ∘ₖ (killedKernel ^ n)) ∘ₖ killedKernel =
            ∑ n ∈ Finset.range H, terminalKernel ∘ₖ (killedKernel ^ (n + 1)) := by
        clear ih
        induction H with
        | zero => simp
        | succ H h =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Kernel.comp_add_left, h]
            congr 1
            rw [Kernel.comp_assoc, _root_.pow_succ]
            rfl
      rw [hcomp, Finset.sum_range_succ']
      have hunit : terminalKernel ∘ₖ (1 : Kernel RawState RawState) = terminalKernel :=
        mul_one terminalKernel
      rw [pow_zero, hunit]
      exact add_comm _ _

/-- Real reward paid only on a first positive return before the cutoff. -/
def finiteReturnReward (f : RawState → ℝ) : ℕ → RawState → ℝ
  | 0 => fun _ => 0
  | H + 1 => rawOperator (returnGate f (finiteReturnReward f H))

theorem continuous_finiteReturnReward {f : RawState → ℝ} (hf : Continuous f) (H : ℕ) :
    Continuous (finiteReturnReward f H) := by
  induction H with
  | zero => exact continuous_const
  | succ H ih => exact continuous_rawOperator (continuous_returnGate hf ih)

/-- Nonnegative version, used to identify the reward with the actual kernel. -/
def finiteReturnRewardENN (f : RawState → ℝ≥0∞) : ℕ → RawState → ℝ≥0∞
  | 0 => fun _ => 0
  | H + 1 => fun z =>
      (2 : ℝ≥0∞)⁻¹ * returnGate f (finiteReturnRewardENN f H) (raw0 z) +
        (2 : ℝ≥0∞)⁻¹ * returnGate f (finiteReturnRewardENN f H) (raw1 z)

theorem continuous_finiteReturnRewardENN {f : RawState → ℝ≥0∞}
    (hf : Continuous f) (H : ℕ) : Continuous (finiteReturnRewardENN f H) := by
  induction H with
  | zero => exact continuous_const
  | succ H ih =>
      have hg := continuous_returnGate hf ih
      have hc : Continuous (fun x : ℝ≥0∞ => (2 : ℝ≥0∞)⁻¹ * x) :=
        ENNReal.continuous_const_mul (by norm_num)
      exact (hc.comp (hg.comp continuous_raw0)).add
        (hc.comp (hg.comp continuous_raw1))

/-- Literal kernel representation, valid at every compact raw state. -/
theorem lintegral_finiteReturnKernel {f : RawState → ℝ≥0∞} (hf : Continuous f)
    (H : ℕ) (z : RawState) :
    (∫⁻ y, f y ∂finiteReturnKernel H z) = finiteReturnRewardENN f H z := by
  induction H generalizing z with
  | zero => simp [finiteReturnKernel, finiteReturnRewardENN]
  | succ H ih =>
      change (∫⁻ y, f y ∂(terminalKernel z +
        (finiteReturnKernel H ∘ₖ killedKernel) z)) = _
      rw [lintegral_add_measure, Kernel.lintegral_comp _ _ _ hf.measurable]
      simp_rw [ih]
      rw [terminalKernel, killedKernel, Kernel.restrict_apply, Kernel.restrict_apply,
        ← lintegral_indicator measurableSet_epochSection,
        ← lintegral_indicator measurableSet_epochSection.compl,
        lintegral_rawKernel, lintegral_rawKernel]
      by_cases h0 : raw0 z ∈ epochSection <;>
        by_cases h1 : raw1 z ∈ epochSection <;>
        simp [finiteReturnRewardENN, returnGate, h0, h1, add_comm]

theorem finiteReturnReward_nonneg {f : RawState → ℝ} (hf : ∀ z, 0 ≤ f z)
    (H : ℕ) (z : RawState) : 0 ≤ finiteReturnReward f H z := by
  induction H generalizing z with
  | zero => exact le_rfl
  | succ H ih =>
      apply rawOperator_nonneg
      intro y
      by_cases hy : y ∈ epochSection
      · simpa [returnGate, hy] using hf y
      · simpa [returnGate, hy] using ih y

/-- Exact real-to-nonnegative representation; no negative reward is clipped. -/
theorem ofReal_finiteReturnReward {f : RawState → ℝ} (hf : ∀ z, 0 ≤ f z)
    (H : ℕ) (z : RawState) :
    ENNReal.ofReal (finiteReturnReward f H z) =
      finiteReturnRewardENN (fun y => ENNReal.ofReal (f y)) H z := by
  induction H generalizing z with
  | zero => simp [finiteReturnReward, finiteReturnRewardENN]
  | succ H ih =>
      have hg (y : RawState) : 0 ≤ returnGate f (finiteReturnReward f H) y := by
        by_cases hy : y ∈ epochSection
        · simpa [returnGate, hy] using hf y
        · simpa [returnGate, hy] using finiteReturnReward_nonneg hf H y
      have heq (y : RawState) :
          ENNReal.ofReal (returnGate f (finiteReturnReward f H) y) =
            returnGate (fun t => ENNReal.ofReal (f t))
              (finiteReturnRewardENN (fun t => ENNReal.ofReal (f t)) H) y := by
        by_cases hy : y ∈ epochSection <;> simp [returnGate, hy, ih]
      rw [finiteReturnReward, rawOperator,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_add (hg _) (hg _)]
      simp only [ENNReal.ofReal_ofNat, div_eq_mul_inv, add_mul, heq,
        finiteReturnRewardENN]
      ac_rfl

theorem finiteReturnReward_abs_le {f : RawState → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ z, |f z| ≤ M) (H : ℕ) (z : RawState) :
    |finiteReturnReward f H z| ≤ M := by
  induction H generalizing z with
  | zero => simpa [finiteReturnReward] using hM
  | succ H ih =>
      have hg (y : RawState) : |returnGate f (finiteReturnReward f H) y| ≤ M := by
        by_cases hy : y ∈ epochSection
        · simpa [returnGate, hy] using hf y
        · simpa [returnGate, hy] using ih y
      change |(returnGate f (finiteReturnReward f H) (raw0 z) +
        returnGate f (finiteReturnReward f H) (raw1 z)) / 2| ≤ M
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      exact (abs_add_le _ _).trans (by linarith [hg (raw0 z), hg (raw1 z)])

theorem epochSection_iff_of_jointResidue_eq {z z' : RawState}
    (h : jointResidue 1 z = jointResidue 1 z') :
    z ∈ epochSection ↔ z' ∈ epochSection := by
  have hs := congrArg Prod.fst h
  have hD := congrArg Prod.snd h
  change dyadicResidue 1 z.1 = dyadicResidue 1 z'.1 at hs
  change dyadicResidue 1 z.2 = dyadicResidue 1 z'.2 at hD
  rw [Collatz.N04OddHolding.residue_one_eq_parity] at hs hD
  simp only [epochSection, Set.mem_ofPred_eq, parityP, hs, hD]

/-- A fixed finite raw cap needs only a fixed finite joint observer. -/
theorem finiteReturnReward_jointPrecision {q : ℕ} {f : RawState → ℝ}
    (hf : ∀ z z', jointResidue q z = jointResidue q z' → f z = f z')
    (H : ℕ) :
    ∀ z z', jointResidue (H + max q 1) z = jointResidue (H + max q 1) z' →
      finiteReturnReward f H z = finiteReturnReward f H z' := by
  induction H with
  | zero => intro z z' _; rfl
  | succ H ih =>
      intro z z' h
      have h' : jointResidue ((H + max q 1) + 1) z =
          jointResidue ((H + max q 1) + 1) z' := by
        rw [show H + 1 + max q 1 = (H + max q 1) + 1 by omega] at h
        exact h
      have hstep (b : Bool) :
          jointResidue (H + max q 1) (rawStep b z) =
            jointResidue (H + max q 1) (rawStep b z') :=
        jointResidue_rawStep (H + max q 1) b h'
      have hg (b : Bool) :
          returnGate f (finiteReturnReward f H) (rawStep b z) =
            returnGate f (finiteReturnReward f H) (rawStep b z') := by
        have hp := epochSection_iff_of_jointResidue_eq
          (jointResidue_refine (by omega : 1 ≤ H + max q 1) (hstep b))
        have hv := hf _ _ (jointResidue_refine (by omega : q ≤ H + max q 1) (hstep b))
        have hi := ih _ _ (hstep b)
        unfold returnGate
        rw [hp, hv, hi]
      have h0 := hg false
      have h1 := hg true
      simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at h0 h1
      simp only [finiteReturnReward, rawOperator, h0, h1]

end
end Collatz.N04FiniteReturnContinuity
