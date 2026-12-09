import Collatz.N04HaarReplicaBound
import Collatz.N04FullTypicalityTransport

/-!+# Total physical censoring and the full literal epoch observer

Per-return caps and a total physical cap have different finite observers.
Nonnegative rewards sandwich the total-cap observer between per-return
caps H/ell and H. Signed rewards are transported by linearity. Defective
nonarrival mass is preserved in both limits.
-/

namespace Collatz.N04FullHaarCesaroBound

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockTypicality
open Collatz.N04EpochOccupation Collatz.N04FiniteReturnContinuity
open Collatz.N04ActualTypicality Collatz.N04FullTypicalityTransport Collatz.N04HaarReplicaBound
open Collatz.N04OccupationConvergence
open scoped ENNReal BigOperators Classical Topology

local instance fullHaarMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance fullHaarBorelZ2 : BorelSpace Z2 := ⟨rfl⟩
local instance fullHaarReturn_finite : IsFiniteKernel literalReturnKernel :=
  ⟨1, by finiteness, literalReturnKernel_mass_le_one⟩
local instance fullHaarCapReturn_finite (H : ℕ) : IsFiniteKernel (finiteReturnKernel H) :=
  ⟨1, by finiteness, fun z => finiteReturnKernel_mass_le_one z H⟩

local instance fullHaarReturnPower_finite (ell : ℕ) (z : RawState) :
    IsFiniteMeasure ((literalReturnKernel ^ ell) z) :=
  ⟨lt_of_le_of_lt (return_power_mass_le_one literalReturnKernel literalReturnKernel_mass_le_one ell z)
    (by simp)⟩

local instance fullHaarCapReturnPower_finite (H ell : ℕ) (z : RawState) :
    IsFiniteMeasure (((finiteReturnKernel H) ^ ell) z) :=
  ⟨lt_of_le_of_lt (return_power_mass_le_one (finiteReturnKernel H)
    (fun y => finiteReturnKernel_mass_le_one y H) ell z) (by simp)⟩

private theorem finiteEpochReward_succ_of_ne (f : RawState → ℝ) (H ell : ℕ) (z : RawState)
    (he : ell ≠ 0) : finiteEpochReward f (H + 1) ell z =
      ((if isEpoch (raw0 z) then finiteEpochReward f H (ell - 1) (raw0 z)
        else finiteEpochReward f H ell (raw0 z)) +
       (if isEpoch (raw1 z) then finiteEpochReward f H (ell - 1) (raw1 z)
        else finiteEpochReward f H ell (raw1 z))) / 2 := by
  rw [finiteEpochReward, ite_eq_right he]

theorem finiteEpochReward_nonneg {f : RawState → ℝ} (hf : ∀ z, 0 ≤ f z)
    (H ell : ℕ) (z : RawState) : 0 ≤ finiteEpochReward f H ell z := by
  induction H generalizing ell z with
  | zero =>
    rw [finiteEpochReward]
    split_ifs
    · exact hf z
    · exact le_rfl
  | succ H ih =>
    by_cases he : ell = 0
    · simpa only [he, finiteEpochReward_zero_lag] using hf z
    · simp only [finiteEpochReward, he, ite_false]
      split_ifs <;> exact div_nonneg (add_nonneg (ih _ _) (ih _ _)) (by norm_num)

theorem finiteEpochReward_mono {f g : RawState → ℝ} (hfg : ∀ z, f z ≤ g z)
    (H ell : ℕ) (z : RawState) : finiteEpochReward f H ell z ≤ finiteEpochReward g H ell z := by
  induction H generalizing ell z with
  | zero =>
    rw [finiteEpochReward, finiteEpochReward]
    split_ifs
    · exact hfg z
    · exact le_rfl
  | succ H ih =>
    by_cases he : ell = 0
    · simpa only [he, finiteEpochReward_zero_lag] using hfg z
    · simp only [finiteEpochReward, he, ite_false]
      split_ifs <;> exact div_le_div_of_nonneg_right (add_le_add (ih _ _) (ih _ _)) (by norm_num)

theorem finiteEpochReward_horizon_mono {f : RawState → ℝ} (hf : ∀ z, 0 ≤ f z)
    (ell : ℕ) (z : RawState) : Monotone (fun H => finiteEpochReward f H ell z) := by
  have hs (H ell : ℕ) (z : RawState) : finiteEpochReward f H ell z ≤ finiteEpochReward f (H + 1) ell z := by
    induction H generalizing ell z with
    | zero =>
      by_cases he : ell = 0
      · simp only [he, finiteEpochReward_zero_lag]
        exact le_rfl
      · rw [finiteEpochReward, ite_eq_right he]
        exact finiteEpochReward_nonneg hf 1 ell z
    | succ H ih =>
      by_cases he : ell = 0
      · simp only [he, finiteEpochReward_zero_lag]
        exact le_rfl
      · rw [finiteEpochReward_succ_of_ne f H ell z he,
          finiteEpochReward_succ_of_ne f (H + 1) ell z he]
        split_ifs <;> exact div_le_div_of_nonneg_right (add_le_add (ih _ _) (ih _ _)) (by norm_num)
  exact monotone_nat_of_le_succ (fun H => hs H ell z)

theorem finiteReturnReward_mono {f g : RawState → ℝ} (hfg : ∀ z, f z ≤ g z)
    (H : ℕ) (z : RawState) : finiteReturnReward f H z ≤ finiteReturnReward g H z := by
  induction H generalizing z with
  | zero => rfl
  | succ H ih =>
    by_cases h0 : isEpoch (raw0 z) <;> by_cases h1 : isEpoch (raw1 z) <;>
      simp only [finiteReturnReward, rawOperator, returnGate,
        show (raw0 z ∈ epochSection) ↔ isEpoch (raw0 z) from Iff.rfl,
        show (raw1 z ∈ epochSection) ↔ isEpoch (raw1 z) from Iff.rfl,
        h0, h1, ite_true, ite_false] <;>
      exact div_le_div_of_nonneg_right (add_le_add (by first | exact hfg _ | exact ih _)
        (by first | exact hfg _ | exact ih _)) (by norm_num)

/-- Every capped first interval followed by a capped suffix fits inside
their sum of physical horizons. -/
theorem first_interval_le_total {f : RawState → ℝ} (hf : ∀ z, 0 ≤ f z)
    (M H ell : ℕ) (z : RawState) :
    finiteReturnReward (finiteEpochReward f M ell) H z ≤
      finiteEpochReward f (M + H) (ell + 1) z := by
  induction H generalizing z with
  | zero => simpa only [finiteReturnReward, Nat.add_zero] using finiteEpochReward_nonneg hf M (ell+1) z
  | succ H ih =>
    have ht (y : RawState) : finiteEpochReward f M ell y ≤ finiteEpochReward f (M + H) ell y :=
      finiteEpochReward_horizon_mono hf ell y (by omega)
    have he : ell + 1 ≠ 0 := by omega
    have hh : M + (H + 1) = M + H + 1 := by omega
    rw [hh]
    by_cases h0 : isEpoch (raw0 z) <;> by_cases h1 : isEpoch (raw1 z) <;>
      simp only [finiteReturnReward, rawOperator, returnGate, finiteEpochReward, he, ite_false,
        Nat.add_sub_cancel, show (raw0 z ∈ epochSection) ↔ isEpoch (raw0 z) from Iff.rfl,
        show (raw1 z ∈ epochSection) ↔ isEpoch (raw1 z) from Iff.rfl,
        h0, h1, ite_true, ite_false] <;>
      exact div_le_div_of_nonneg_right (add_le_add (by first | exact ht _ | exact ih _)
        (by first | exact ht _ | exact ih _)) (by norm_num)

/-- A total-cap path has a first return within that same cap and a suffix
within that cap. Nonarrival contributes zero on both sides. -/
theorem total_le_first_interval {f : RawState → ℝ} (hf : ∀ z, 0 ≤ f z)
    (H ell : ℕ) (z : RawState) :
    finiteEpochReward f H (ell + 1) z ≤ finiteReturnReward (finiteEpochReward f H ell) H z := by
  induction H generalizing z with
  | zero =>
    have he : ell + 1 ≠ 0 := by omega
    rw [finiteEpochReward, ite_eq_right he, finiteReturnReward]
  | succ H ih =>
    have ht (y : RawState) : finiteEpochReward f H ell y ≤ finiteEpochReward f (H + 1) ell y :=
      finiteEpochReward_horizon_mono hf ell y (by omega)
    have hc (y : RawState) : finiteEpochReward f H (ell + 1) y ≤
        finiteReturnReward (finiteEpochReward f (H + 1) ell) H y :=
      (ih y).trans (finiteReturnReward_mono ht H y)
    have he : ell + 1 ≠ 0 := by omega
    by_cases h0 : isEpoch (raw0 z) <;> by_cases h1 : isEpoch (raw1 z) <;>
      simp only [finiteReturnReward, rawOperator, returnGate, finiteEpochReward, he, ite_false,
        Nat.add_sub_cancel, show (raw0 z ∈ epochSection) ↔ isEpoch (raw0 z) from Iff.rfl,
        show (raw1 z ∈ epochSection) ↔ isEpoch (raw1 z) from Iff.rfl,
        h0, h1, ite_true, ite_false] <;>
      exact div_le_div_of_nonneg_right (add_le_add (by first | exact ht _ | exact hc _)
        (by first | exact ht _ | exact hc _)) (by norm_num)

theorem intervalCappedReward_le_total {f : RawState → ℝ} (hf : ∀ z, 0 ≤ f z)
    (H ell : ℕ) (z : RawState) :
    intervalCappedReward f H ell z ≤ finiteEpochReward f (ell * H) ell z := by
  induction ell generalizing z with
  | zero => simp only [intervalCappedReward, finiteEpochReward_zero_lag]; exact le_rfl
  | succ ell ih =>
    unfold intervalCappedReward
    have h := (finiteReturnReward_mono (fun y => ih y) H z).trans
      (first_interval_le_total hf (ell * H) H ell z)
    simpa only [Nat.add_mul, Nat.one_mul] using h

theorem total_le_intervalCappedReward {f : RawState → ℝ} (hf : ∀ z, 0 ≤ f z)
    (H ell : ℕ) (z : RawState) : finiteEpochReward f H ell z ≤ intervalCappedReward f H ell z := by
  induction ell generalizing z with
  | zero => simp only [intervalCappedReward, finiteEpochReward_zero_lag]; exact le_rfl
  | succ ell ih =>
    exact (total_le_first_interval hf H ell z).trans (finiteReturnReward_mono (fun y => ih y) H z)

/-- Per-return truncation converges to the exact literal power even on
exceptional fibres with defective total endpoint mass. -/
theorem intervalCappedReward_full_limit (f : RawState → ℝ) (hf : Continuous f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) (ell : ℕ) (z : RawState) :
    Tendsto (fun H => intervalCappedReward f H ell z) atTop (𝓝 (fullEpochReward f ell z)) := by
  have hmass := (ENNReal.tendsto_toReal (measure_ne_top ((literalReturnKernel ^ ell) z) univ)).comp
    (finite_return_power_mass_limit ell z)
  have hzero : Tendsto (fun H => B * (((literalReturnKernel ^ ell) z).real univ -
      (((finiteReturnKernel H) ^ ell) z).real univ)) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => (((literalReturnKernel ^ ell) z) univ).toReal)
      atTop (𝓝 ((((literalReturnKernel ^ ell) z) univ).toReal)) := tendsto_const_nhds
    simpa only [Measure.real, Function.comp_def, sub_self, mul_zero] using (hc.sub hmass).const_mul B
  have hbound (H : ℕ) : |intervalCappedReward f H ell z - fullEpochReward f ell z| ≤
      B * (((literalReturnKernel ^ ell) z).real univ - (((finiteReturnKernel H) ^ ell) z).real univ) := by
    rw [intervalCappedReward_integral f hf B hB hb]
    unfold fullEpochReward
    rw [abs_sub_comm]
    exact submeasure_reward_error _ _ (finite_power_le_full H ell z) f hf.measurable B hB hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun H =>
    fullEpochReward f ell z - B * (((literalReturnKernel ^ ell) z).real univ -
      (((finiteReturnKernel H) ^ ell) z).real univ)) (h := fun H =>
    fullEpochReward f ell z + B * (((literalReturnKernel ^ ell) z).real univ -
      (((finiteReturnKernel H) ^ ell) z).real univ))
  · simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  · simpa only [add_zero] using tendsto_const_nhds.add hzero
  · exact Eventually.of_forall (fun H => by have := (abs_le.mp (hbound H)).1; linarith)
  · exact Eventually.of_forall (fun H => by have := (abs_le.mp (hbound H)).2; linarith)

theorem finiteEpochReward_full_limit_nonneg (f : RawState → ℝ) (hf : Continuous f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) (hf0 : ∀ z, 0 ≤ f z)
    (ell : ℕ) (z : RawState) :
    Tendsto (fun H => finiteEpochReward f H ell z) atTop (𝓝 (fullEpochReward f ell z)) := by
  by_cases he : ell = 0
  · subst ell
    have hfull : fullEpochReward f 0 z = f z := by
      unfold fullEpochReward
      rw [pow_zero]
      change (∫ y, f y ∂Measure.dirac z) = f z
      exact integral_dirac _ _
    simpa only [finiteEpochReward_zero_lag, hfull] using (tendsto_const_nhds (x := f z))
  · have hupper := intervalCappedReward_full_limit f hf B hB hb ell z
    have hlower := hupper.comp (Nat.tendsto_div_const_atTop he)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · exact Eventually.of_forall (fun H => (intervalCappedReward_le_total hf0 (H / ell) ell z).trans
        (finiteEpochReward_horizon_mono hf0 ell z (by
          simpa only [Nat.mul_comm] using Nat.div_mul_le_self H ell)))
    · exact Eventually.of_forall (fun H => total_le_intervalCappedReward hf0 H ell z)

theorem finiteEpochReward_add (f g : RawState → ℝ) (H ell : ℕ) (z : RawState) :
    finiteEpochReward (fun y => f y + g y) H ell z =
      finiteEpochReward f H ell z + finiteEpochReward g H ell z := by
  induction H generalizing ell z with
  | zero => simp only [finiteEpochReward]; split_ifs <;> ring
  | succ H ih =>
    by_cases he : ell = 0
    · simp only [he, finiteEpochReward_zero_lag]
    · simp only [finiteEpochReward, he, ite_false]
      split_ifs <;> rw [ih, ih] <;> ring

/-- The total physical-cap scanner converges to the complete literal epoch
observer. This is proved for signed rewards; nonarrival is never normalized. -/
theorem finiteEpochReward_full_limit (f : RawState → ℝ) (hf : Continuous f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) (ell : ℕ) (z : RawState) :
    Tendsto (fun H => finiteEpochReward f H ell z) atTop (𝓝 (fullEpochReward f ell z)) := by
  let g : RawState → ℝ := fun y => f y + B
  have hg : Continuous g := hf.add continuous_const
  have hg0 (y : RawState) : 0 ≤ g y := by dsimp [g]; linarith [(abs_le.mp (hb y)).1]
  have hgb (y : RawState) : |g y| ≤ 2 * B := by
    have h := abs_add_le (f y) B
    rw [abs_of_nonneg hB] at h
    dsimp [g]
    linarith [hb y]
  have ht := finiteEpochReward_full_limit_nonneg g hg (2 * B) (by positivity) hgb hg0 ell z
  have hc := finiteEpochReward_full_limit_nonneg (fun _ => B) continuous_const B hB
    (fun _ => by rw [abs_of_nonneg hB]) (fun _ => hB) ell z
  have hfull : fullEpochReward g ell z - fullEpochReward (fun _ => B) ell z = fullEpochReward f ell z := by
    unfold fullEpochReward g
    have hs := integral_add (bounded_integrable ((literalReturnKernel ^ ell) z)
      f hf.measurable B hb) (integrable_const B)
    change (∫ y, f y + B ∂(literalReturnKernel ^ ell) z) = _ at hs
    rw [hs]
    ring
  have heq (H : ℕ) : finiteEpochReward g H ell z - finiteEpochReward (fun _ => B) H ell z =
      finiteEpochReward f H ell z := by
    rw [show g = (fun y => f y + (fun _ => B) y) from rfl, finiteEpochReward_add]
    ring
  simpa only [heq, hfull] using ht.sub hc

theorem truncatedCesaroBias_full_limit (k L : ℕ) (z : RawState) :
    Tendsto (fun H => truncatedCesaroBias k L H z) atTop (𝓝 (fullCesaroBias k L z)) := by
  have ht := (tendsto_finsetSum (Finset.range (L+1)) (fun i _ =>
    finiteEpochReward_full_limit (cappedBias k) (cappedBias_precision k).continuous
      ((k : ℝ)+1) (by positivity) (cappedBias_abs_le k) (L+i) z)).div_const ((L+1 : ℕ) : ℝ)
  exact ht

/-- H-uniform censored replica decay passes to the full source observer. -/
theorem fullCesaroBias_Haar_abs_le (k q L : ℕ) (s : Z2) (hL : 0 < L) (hp : k + 1 ≤ q) :
    (∫ x, |fullCesaroBias k L (s, 2*x+1)| ∂haar) ≤
      ((k : ℝ)+1) * Real.sqrt (2 * (q : ℝ) / (L+1 : ℕ)) := by
  have hm (H : ℕ) : AEStronglyMeasurable
      (fun x : Z2 => |truncatedCesaroBias k L H (s,2*x+1)|) haar :=
    (((continuous_truncatedCesaroBias_offset k L H s).comp (by fun_prop)).abs).aestronglyMeasurable
  have ht := tendsto_integral_of_dominated_convergence (fun _ => (k : ℝ)+1) hm
    (integrable_const _) (fun H => Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs, abs_abs] using truncatedCesaroBias_abs_le k L H (s,2*x+1)))
    (Eventually.of_forall (fun x => (truncatedCesaroBias_full_limit k L (s,2*x+1)).abs))
  exact le_of_tendsto ht (Eventually.of_forall (fun H => truncatedCesaroBias_Haar_abs_le k q L H s hL hp))

end
end Collatz.N04FullHaarCesaroBound
