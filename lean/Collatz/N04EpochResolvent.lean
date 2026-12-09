import Collatz.N04FullStateReturnExtraction
import Collatz.N04ClockTypicality

/-!
# A bounded Poisson adapter for the literal killed integer epochs

`Q` is the actual defective first-positive-epoch integral, restricted to the
integer section. `W` is the actual first-arrival integral (arrival index zero).
Thus the raw two-row identity below has no supplied transition or restart law.
The triangular finite resolvent turns an epoch reward into a raw Poisson
defect. The physical boundary uses the frozen excursion row.
-/

namespace Collatz.N04EpochResolvent

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04ExcursionProcess
open Collatz.N04ClockControl
open Collatz.N04EpochExtraction Collatz.N04EpochRestartLaw Collatz.N04EpochTransition
open Collatz.N04ConsecutiveEpochLaw Collatz.N04EpochLevelLaw
open Collatz.N04ActualEpochDefect Collatz.N04FullStateReturnExtraction
open Collatz.N04ClockTypicality
open MeasureTheory
open scoped ENNReal BigOperators Topology Classical

local instance resolventMeasurableState : MeasurableSpace State := ⊤
local instance resolventFiniteState (p : State) (v : ℕ) :
    IsFiniteMeasure (epochStateLaw p v) :=
  ⟨by rw [epochStateLaw_mass]; exact measure_lt_top clockTapeLaw _⟩

/-- The killed integer epoch operator. Non-epochs carry no epoch reward. -/
def Q (f : State → ℝ) (p : State) : ℝ :=
  if integerEpoch p then restartIntegral f p else 0

/-- Literal first-arrival expectation, retaining zero mass for nonarrival. -/
def W (f : State → ℝ) (p : State) : ℝ := epochIntegral p 0 f

/-- The finite chronological first-arrival approximation. -/
def arrivalApprox (f : State → ℝ) (H : ℕ) (p : State) : ℝ :=
  Binary.terminal advance EpochStop H (fullEndpointValue f) p

theorem Q_abs_le {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (p : State) : |Q f p| ≤ B := by
  unfold Q
  split_ifs
  · exact epochIntegral_abs_le p 1 f B hB hf
  · simpa only [abs_zero] using hB

theorem W_abs_le {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (p : State) : |W f p| ≤ B :=
  epochIntegral_abs_le p 0 f B hB hf

theorem integrable_firstCut {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (p : State) (k : ℕ) :
    Integrable (fullFirstCutValue f p k) clockTapeLaw := by
  have hm : Measurable (fun Z => f (excursionState k p Z)) :=
    (measurable_from_top (f := f)).comp (measurable_excursionState k p)
  apply Integrable.of_bound
    (hm.indicator (measurableSet_epochCut p 0 k)).aestronglyMeasurable B
  exact Eventually.of_forall (fun Z => by
    rw [Real.norm_eq_abs]
    by_cases hz : Z ∈ epochCut p 0 k
    · simpa only [fullFirstCutValue, Set.indicator_of_mem hz] using hf _
    · simpa only [fullFirstCutValue, Set.indicator_of_notMem hz, abs_zero] using hB)

theorem arrivalApprox_eq_cut_sum {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (H : ℕ) (p : State) :
    arrivalApprox f H p = ∑ k ∈ Finset.range (H + 1),
      ∫ Z in epochCut p 0 k, f (excursionState k p Z) ∂clockTapeLaw := by
  rw [arrivalApprox, ← integral_fullStoppedEndpoint hB hf]
  have heq : fullStoppedEndpoint f H p =
      fun Z => ∑ k ∈ Finset.range (H + 1), fullFirstCutValue f p k Z :=
    funext (fullStoppedEndpoint_eq_first_cut_sum f H p)
  rw [heq, integral_finsetSum _ (fun k _ => integrable_firstCut hB hf p k)]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_indicator (measurableSet_epochCut p 0 k)

theorem arrivalApprox_nonneg {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (hf0 : ∀ p, 0 ≤ f p) (H : ℕ) (p : State) :
    0 ≤ arrivalApprox f H p := by
  rw [arrivalApprox, ← integral_fullStoppedEndpoint hB hf]
  exact integral_nonneg (fullStoppedEndpoint_nonneg hf0 H p)

theorem ofReal_arrivalApprox {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (hf0 : ∀ p, 0 ≤ f p) (H : ℕ) (p : State) :
    ENNReal.ofReal (arrivalApprox f H p) =
      ∑ k ∈ Finset.range (H + 1), cutReward p 0 k (fun q => ENNReal.ofReal (f q)) := by
  rw [arrivalApprox_eq_cut_sum hB hf,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => integral_nonneg (fun Z => hf0 _))]
  apply Finset.sum_congr rfl
  intro k _
  have hi : Integrable (fun Z => f (excursionState k p Z))
      (clockTapeLaw.restrict (epochCut p 0 k)) := by
    apply Integrable.of_bound
      (((measurable_from_top (f := f)).comp
        (measurable_excursionState k p)).aestronglyMeasurable) B
    exact Eventually.of_forall (fun Z => by
      change ‖f (excursionState k p Z)‖ ≤ B
      simpa only [Real.norm_eq_abs] using hf (excursionState k p Z))
  exact ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun Z => hf0 _))

/-- Nonnegative first-arrival extraction at every integer start. -/
theorem arrivalApprox_tendsto_nonneg {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (hf0 : ∀ p, 0 ≤ f p) (p : State) :
    Tendsto (fun H => arrivalApprox f H p) atTop (𝓝 (W f p)) := by
  let a (k : ℕ) := cutReward p 0 k (fun q => ENNReal.ofReal (f q))
  have hs := (CompleteLattice.summable (f := a)).tendsto_sum_tsum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hr : ENNReal.ofReal (W f p) = ∑' k, a k := by
    rw [W, epochIntegral]
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_epoch_test p 0 f B hf)
      (Eventually.of_forall hf0), epochStateLaw_lintegral]
  have hfinite : (∑' k, a k) ≠ ∞ := by rw [← hr]; exact ENNReal.ofReal_ne_top
  have ht := (ENNReal.tendsto_toReal hfinite).comp hs
  have hn : 0 ≤ W f p := integral_nonneg hf0
  rw [← hr, ENNReal.toReal_ofReal hn] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun H => by
    change (∑ k ∈ Finset.range (H + 1), a k).toReal = arrivalApprox f H p
    dsimp only [a]
    rw [← ofReal_arrivalApprox hB hf hf0,
      ENNReal.toReal_ofReal (arrivalApprox_nonneg hB hf hf0 H p)])

theorem arrivalApprox_add (f g : State → ℝ) (H : ℕ) (p : State) :
    arrivalApprox (fun q => f q + g q) H p =
      arrivalApprox f H p + arrivalApprox g H p := by
  have heq : fullEndpointValue (fun q => f q + g q) =
      fun q => fullEndpointValue f q + fullEndpointValue g q := by
    funext q
    unfold fullEndpointValue
    split_ifs <;> simp
  unfold arrivalApprox
  rw [heq, terminal_add]

/-- Signed first-arrival extraction, with no positivity or arrival premise. -/
theorem arrivalApprox_tendsto {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (p : State) :
    Tendsto (fun H => arrivalApprox f H p) atTop (𝓝 (W f p)) := by
  have hg0 (q : State) : 0 ≤ f q + B := by linarith [(abs_le.mp (hf q)).1]
  have hg (q : State) : |f q + B| ≤ 2 * B := by
    have h := abs_add_le (f q) B
    rw [abs_of_nonneg hB] at h
    linarith [hf q]
  have hc (q : State) : |B| ≤ B := by rw [abs_of_nonneg hB]
  have hs := arrivalApprox_tendsto_nonneg (by positivity : 0 ≤ 2 * B) hg hg0 p
  have ht := arrivalApprox_tendsto_nonneg hB hc (fun _ => hB) p
  have hw : W (fun q => f q + B) p = W f p + W (fun _ => B) p :=
    integral_add (integrable_epoch_test p 0 f B hf)
      (integrable_epoch_test p 0 (fun _ => B) B hc)
  have hlimit := hs.sub ht
  rw [hw, add_sub_cancel_right] at hlimit
  apply hlimit.congr'
  exact Eventually.of_forall (fun H => by
    change arrivalApprox (fun q => f q + B) H p - arrivalApprox (fun _ => B) H p =
      arrivalApprox f H p
    rw [arrivalApprox_add]
    ring)

theorem W_epoch {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (p : State) (hp : integerEpoch p) : W f p = f p := by
  have heq (H : ℕ) : arrivalApprox f H p = f p := by
    cases H <;> simp [arrivalApprox, Binary.terminal, EpochStop, fullEndpointValue, hp]
  exact tendsto_nhds_unique (arrivalApprox_tendsto hB hf p)
    (by simpa only [heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => f p) atTop (𝓝 (f p))))

theorem W_zero {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (p : State) (hp : p.level = 0) : W f p = 0 := by
  have he : ¬integerEpoch p := epoch_false_at_zero p hp
  have heq (H : ℕ) : arrivalApprox f H p = 0 := by
    cases H <;> simp [arrivalApprox, Binary.terminal, EpochStop, fullEndpointValue, hp, he]
  exact tendsto_nhds_unique (arrivalApprox_tendsto hB hf p)
    (by simpa only [heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

theorem W_epoch_row {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (p : State) (hp : integerEpoch p) :
    Binary.avg advance (W f) p = Q f p := by
  have h := ((arrivalApprox_tendsto hB hf (advance p false)).add
    (arrivalApprox_tendsto hB hf (advance p true))).div_const 2
  have hrow : Tendsto (fun H => finiteFullNextEpoch f H p) atTop
      (𝓝 (Binary.avg advance (W f) p)) := h
  have heq := tendsto_nhds_unique hrow
    (finiteFullNextEpoch_tendsto_restartIntegral hB hf p hp)
  simpa only [Q, hp, ite_true] using heq

theorem W_continue_row {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (p : State) (hp : 0 < p.level)
    (he : ¬integerEpoch p) : Binary.avg advance (W f) p = W f p := by
  have h := ((arrivalApprox_tendsto hB hf (advance p false)).add
    (arrivalApprox_tendsto hB hf (advance p true))).div_const 2
  have hstop : ¬EpochStop p := not_or.mpr ⟨Nat.ne_of_gt hp, he⟩
  have hrow : Tendsto (fun H => arrivalApprox f (H + 1) p) atTop
      (𝓝 (Binary.avg advance (W f) p)) := by
    simpa only [arrivalApprox, Binary.terminal, hstop, ite_false, Binary.avg] using h
  exact tendsto_nhds_unique hrow
    ((arrivalApprox_tendsto hB hf p).comp (tendsto_add_atTop_nat 1))

/-- Complete literal killed raw row. Its defect occurs exactly at epochs. -/
theorem W_raw_poisson_row {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (p : State) :
    Binary.avg excursionStep (W f) p - W f p =
      if integerEpoch p then Q f p - f p else 0 := by
  by_cases hp : p.level = 0
  · have he := epoch_false_at_zero p hp
    simp only [Binary.avg, excursionStep, hp, ite_true, he, ite_false]
    ring
  · have hr : Binary.avg excursionStep (W f) p = Binary.avg advance (W f) p := by
      simp only [Binary.avg, excursionStep, hp, ite_false]
    rw [hr]
    by_cases he : integerEpoch p
    · rw [ite_eq_left he, W_epoch_row hB hf p he, W_epoch hB hf p he]
    · rw [ite_eq_right he, W_continue_row hB hf p (Nat.pos_of_ne_zero hp) he, sub_self]

def Qpow (f : State → ℝ) : ℕ → State → ℝ
  | 0 => f
  | n + 1 => Q (Qpow f n)

theorem Qpow_abs_le {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (n : ℕ) (p : State) : |Qpow f n p| ≤ B := by
  induction n generalizing p with
  | zero => exact hf p
  | succ n ih => exact Q_abs_le hB (fun q => ih q) p

theorem Qpow_succ_comm (f : State → ℝ) (n : ℕ) :
    Qpow f (n + 1) = Qpow (Q f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Q (Qpow f (n + 1)) = Q (Qpow (Q f) n)
      exact congrArg Q ih

theorem Qpow_eq_epochIntegral {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (n : ℕ) (p : State) (hp : integerEpoch p) :
    Qpow f n p = epochIntegral p n f := by
  induction n generalizing f p with
  | zero => exact (W_epoch hB hf p hp).symm
  | succ n ih =>
    rw [Qpow_succ_comm, ih (fun q => Q_abs_le hB hf q) p hp,
      actual_successor_integral p n f B hB hf]
    unfold epochIntegral
    apply integral_congr_ae
    filter_upwards [epochStateLaw_ae_epoch p n] with q hq
    simp only [Q, hq, ite_true]

/-- Every arriving next epoch falls by at most one epoch index. The row at
index zero keeps its original killing mass. -/
theorem next_epoch_index_drop_le_one (p : State) (hp : integerEpoch p) :
    ∀ᵐ q ∂epochStateLaw p 1, epochIndex p ≤ epochIndex q + 1 := by
  have hs (j : ℕ) : ∀ᵐ k ∂levelRowMeasure j, j ≤ k + 1 := by
    cases j with
    | zero => exact Eventually.of_forall (fun k => by omega)
    | succ j =>
        have hd (k : ℕ) (hk : j + 1 ≤ k + 1) :
            ∀ᵐ y ∂Measure.dirac k, j + 1 ≤ y + 1 :=
          (ae_dirac_iff (show MeasurableSet {y : ℕ | j + 1 ≤ y + 1} from
            (Set.to_countable _).measurableSet)).mpr hk
        rw [levelRowMeasure, ae_add_measure_iff, ae_add_measure_iff]
        exact ⟨⟨Measure.ae_smul_measure (hd j (by omega)) _,
          Measure.ae_smul_measure (hd (j + 1) (by omega)) _⟩,
          Measure.ae_smul_measure (hd (j + 2) (by omega)) _⟩
  apply (ae_map_iff (measurable_from_top (f := epochIndex)).aemeasurable
    (show MeasurableSet {k : ℕ | epochIndex p ≤ k + 1} from
      (Set.to_countable _).measurableSet)).mp
  rw [actual_point_level_measure p hp]
  exact hs (epochIndex p)

/-- Full signed state law, with the physical lower speed bound needed by the
multi-lag compact observer comparison. -/
theorem next_epoch_level_drop_le_two (p : State) (hp : integerEpoch p) :
    ∀ᵐ q ∂epochStateLaw p 1, p.level ≤ q.level + 2 := by
  have hform (q : State) (hq : integerEpoch q) : q.level = 2 * epochIndex q + 1 := by
    have hodd := ((integerEpoch_iff q).mp hq).1
    unfold epochIndex
    omega
  filter_upwards [epochStateLaw_ae_epoch p 1, next_epoch_index_drop_le_one p hp] with q hq hi
  rw [hform p hp, hform q hq]
  omega

/-- Prefixes of the literal epoch iterates. -/
def epochPrefix (f : State → ℝ) (n : ℕ) (p : State) : ℝ :=
  ∑ i ∈ Finset.range n, Qpow f i p

theorem epochPrefix_abs_le {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (n : ℕ) (p : State) : |epochPrefix f n p| ≤ (n : ℝ) * B := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, |Qpow f i p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, B :=
      Finset.sum_le_sum (fun i _ => Qpow_abs_le hB hf i p)
    _ = (n : ℝ) * B := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem Q_epochPrefix {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (n : ℕ) (p : State) :
    Q (epochPrefix f n) p = ∑ i ∈ Finset.range n, Qpow f (i + 1) p := by
  by_cases hp : integerEpoch p
  · simp only [Q, hp, ite_true, restartIntegral, epochIntegral, epochPrefix]
    rw [integral_finsetSum _ (fun i _ =>
      integrable_epoch_test p 1 (Qpow f i) B (fun q => Qpow_abs_le hB hf i q))]
    simp only [Qpow, Q, hp, ite_true, restartIntegral, epochIntegral]
  · simp only [Q, hp, ite_false, Qpow, Finset.sum_const_zero]

theorem epochPrefix_poisson {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (n : ℕ) (p : State) :
    epochPrefix f n p - Q (epochPrefix f n) p = f p - Qpow f n p := by
  rw [Q_epochPrefix hB hf]
  unfold epochPrefix
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Qpow, sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith only [ih]

/-- Average of lags `L,...,2L` of the actual killed integer operator. -/
def epochCesaro (f : State → ℝ) (L : ℕ) (p : State) : ℝ :=
  (∑ i ∈ Finset.range (L + 1), Qpow f (L + i) p) / (L + 1 : ℕ)

/-- The triangular resolvent is the average of prefix resolvents. -/
def epochResolvent (f : State → ℝ) (L : ℕ) (p : State) : ℝ :=
  (∑ i ∈ Finset.range (L + 1), epochPrefix f (L + i) p) / (L + 1 : ℕ)

theorem epochResolvent_abs_le {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (L : ℕ) (p : State) :
    |epochResolvent f L p| ≤ 2 * (L : ℝ) * B := by
  have hb (i : ℕ) (hi : i ∈ Finset.range (L + 1)) :
      |epochPrefix f (L + i) p| ≤ 2 * (L : ℝ) * B := by
    have hi' : L + i ≤ 2 * L := by have := Finset.mem_range.mp hi; omega
    calc
      _ ≤ ((L + i : ℕ) : ℝ) * B := epochPrefix_abs_le hB hf _ p
      _ ≤ 2 * (L : ℝ) * B := by
        have hc : ((L + i : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hi'
        nlinarith
  have hsum : |∑ i ∈ Finset.range (L + 1), epochPrefix f (L + i) p| ≤
      (L + 1 : ℕ) * (2 * (L : ℝ) * B) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (L + 1), |epochPrefix f (L + i) p| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (L + 1), 2 * (L : ℝ) * B := Finset.sum_le_sum hb
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold epochResolvent
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (L + 1 : ℕ))]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (L + 1 : ℕ))).mpr (by
    simpa only [mul_comm] using hsum)

theorem Q_epochResolvent {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (L : ℕ) (p : State) :
    Q (epochResolvent f L) p =
      (∑ i ∈ Finset.range (L + 1), Q (epochPrefix f (L + i)) p) / (L + 1 : ℕ) := by
  by_cases hp : integerEpoch p
  · simp only [Q, hp, ite_true, restartIntegral, epochIntegral, epochResolvent]
    rw [integral_div, integral_finsetSum _ (fun i _ =>
      integrable_epoch_test p 1 (epochPrefix f (L + i))
        (((L + i : ℕ) : ℝ) * B) (fun q => epochPrefix_abs_le hB hf _ q))]
  · simp only [Q, hp, ite_false, Finset.sum_const_zero, zero_div]

/-- Exact finite triangular resolvent equation, including `L=0`. -/
theorem epochResolvent_poisson {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (L : ℕ) (p : State) :
    epochResolvent f L p - Q (epochResolvent f L) p = f p - epochCesaro f L p := by
  rw [Q_epochResolvent hB hf]
  unfold epochResolvent epochCesaro
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [epochPrefix_poisson hB hf]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hd : (L + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hd]

/-- The actual bounded raw potential consumed by the raw martingale. -/
def rawPotential (f : State → ℝ) (L : ℕ) : State → ℝ := W (epochResolvent f L)

theorem rawPotential_abs_le {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (L : ℕ) (p : State) :
    |rawPotential f L p| ≤ 2 * (L : ℝ) * B :=
  W_abs_le (by positivity) (fun q => epochResolvent_abs_le hB hf L q) p

theorem rawPotential_zero {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (L : ℕ) (p : State) (hp : p.level = 0) :
    rawPotential f L p = 0 :=
  W_zero (by positivity) (fun q => epochResolvent_abs_le hB hf L q) p hp

/-- The raw drift equals exactly the epoch reward minus its actual Cesaro
restart average; outside the integer epoch section its drift is zero. -/
theorem rawPotential_poisson {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, |f p| ≤ B) (L : ℕ) (p : State) :
    rawPotential f L p - Binary.avg excursionStep (rawPotential f L) p =
      if integerEpoch p then f p - epochCesaro f L p else 0 := by
  have h := W_raw_poisson_row (by positivity : 0 ≤ 2 * (L : ℝ) * B)
    (fun q => epochResolvent_abs_le hB hf L q) p
  change Binary.avg excursionStep (rawPotential f L) p - rawPotential f L p = _ at h
  by_cases hp : integerEpoch p
  · rw [ite_eq_left hp] at h ⊢
    have hr := epochResolvent_poisson hB hf L p
    linarith only [h, hr]
  · rw [ite_eq_right hp] at h ⊢
    linarith only [h]

/-- The literal capped pre-direction bias with the source's ordinary level
one cut. That cut is paid by boundary occupation separately. -/
def cappedEpochBias (k : ℕ) (p : State) : ℝ :=
  if integerEpoch p then if p.level = 1 then 0 else cappedBias k (rawEmbed p) else 0

theorem cappedEpochBias_abs_le (k : ℕ) (p : State) :
    |cappedEpochBias k p| ≤ (k : ℝ) + 1 := by
  unfold cappedEpochBias
  split_ifs
  · simp only [abs_zero]; positivity
  · exact cappedBias_abs_le k (rawEmbed p)
  · simp only [abs_zero]; positivity

theorem cappedEpochBias_interior (k : ℕ) (p : State) (hp : integerEpoch p)
    (hlevel : 1 < p.level) : cappedEpochBias k p = cappedBias k (rawEmbed p) := by
  simp only [cappedEpochBias, hp, ite_true, show p.level ≠ 1 by omega, ite_false]

theorem cappedEpochBias_boundary (k : ℕ) (p : State) (hp : p.level = 1) :
    cappedEpochBias k p = 0 := by simp [cappedEpochBias, hp]

/-- Fully concrete consumer: no arbitrary transition or restart supplier. -/
theorem actual_capped_bias_raw_poisson (k L : ℕ) (p : State) :
    rawPotential (cappedEpochBias k) L p -
      Binary.avg excursionStep (rawPotential (cappedEpochBias k) L) p =
    if integerEpoch p then cappedEpochBias k p - epochCesaro (cappedEpochBias k) L p else 0 :=
  rawPotential_poisson (by positivity) (cappedEpochBias_abs_le k) L p

theorem actual_capped_bias_potential_bound (k L : ℕ) (p : State) :
    |rawPotential (cappedEpochBias k) L p| ≤ 2 * (L : ℝ) * ((k : ℝ) + 1) :=
  rawPotential_abs_le (by positivity) (cappedEpochBias_abs_le k) L p

end
end Collatz.N04EpochResolvent
