import Collatz.FlagshipCanonicalDictionary
import Collatz.N04HaarDepartureCount

/-!
# The actual balanced Haar survival tail

The event below is the literal event `A > t` in Theorem A.III(c) of
`papers/collatz-structure.tex`: no simultaneous shortcut endpoint and odd-count
merger has occurred at any integer height at most `t`. Empty hitting sets are
retained as infinity. The canonical dictionary is proved pointwise before
applying the accepted canonical Haar tail and literal all-departure mean.

The ordinary-map section proves the completed-grid conversion and an actual
ordinary-survival domination. It does not assert the first-clock identity
`U = A + o_A - 1` or the exact ordinary coefficient; those require additional
first-merger and stopped-parity arguments. No integer sampling law is used.
-/

namespace Collatz.FlagshipActualHaarTail

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04HaarDepartureCount
open scoped Topology Classical ENNReal

local instance actualTailMeasurableZ2 : MeasurableSpace (PadicInt 2) :=
  borel (PadicInt 2)
local instance actualTailBorelZ2 : BorelSpace (PadicInt 2) := ⟨rfl⟩

/-- Actual simultaneous endpoint and odd-count equality at shortcut height `n`. -/
def balancedAt (x : PadicInt 2) (n : ℕ) : Prop :=
  padicShortcut^[n] x = padicShortcut^[n] (x + 1) ∧
    oddCountP n x = oddCountP n (x + 1)

/-- Actual balanced absorption time, with infinity for an empty hitting set. -/
def actualA (x : PadicInt 2) : WithTop ℕ :=
  if h : ∃ n : ℕ, balancedAt x n then (Nat.find h : WithTop ℕ) else ⊤

/-- Literal real-deadline survival event, including every nonabsorbing seed. -/
def actualSurvival (t : ℝ) : Set (PadicInt 2) :=
  {x | ¬ ∃ n : ℕ, (n : ℝ) ≤ t ∧ balancedAt x n}

/-- Literal all-raw-departure count; its exceptional infinite sum is retained
in `haarAllDepartureCount` and its real version is justified almost surely. -/
def actualM (x : PadicInt 2) : ℝ := haarDepartureCount x

def actualMean : ℝ := ∫ x : PadicInt 2, actualM x ∂haar

def kappa : ℝ := 2 * actualMean / Real.sqrt Real.pi

/-- This is the pointwise dictionary, without a probability-law hypothesis. -/
theorem balancedAt_iff_absorbed (x : PadicInt 2) (n : ℕ) :
    balancedAt x n ↔ stateAt 0 1 x n = absorbed :=
  (stateAt_zero_one_absorbed_iff_equal_parity x n).symm

theorem balancedAt_stable (x : PadicInt 2) {n m : ℕ}
    (hn : balancedAt x n) (hm : n ≤ m) : balancedAt x m := by
  rw [balancedAt_iff_absorbed] at hn ⊢
  have h := stateAt_absorbed_add 0 1 x n (m - n) hn
  simpa only [Nat.add_sub_of_le hm] using h

theorem balancedBy_iff_balancedAt (x : PadicInt 2) (n : ℕ) :
    (∃ m : ℕ, m ≤ n ∧ balancedAt x m) ↔ balancedAt x n := by
  constructor
  · rintro ⟨m, hm, hx⟩
    exact balancedAt_stable x hx hm
  · intro hx
    exact ⟨n, le_rfl, hx⟩

/-- The least-hit definition agrees with the finite-horizon event. -/
theorem actualA_le_iff (x : PadicInt 2) (n : ℕ) :
    actualA x ≤ (n : WithTop ℕ) ↔ balancedAt x n := by
  by_cases h : ∃ m : ℕ, balancedAt x m
  · simp only [actualA, dite_eq_left h]
    constructor
    · intro hn
      exact balancedAt_stable x (Nat.find_spec h) (WithTop.coe_le_coe.mp hn)
    · intro hn
      exact WithTop.coe_le_coe.mpr (Nat.find_min' h hn)
  · simp only [actualA, dite_eq_right h]
    constructor
    · intro hn
      exact (WithTop.natCast_ne_top n (WithTop.top_le_iff.mp hn)).elim
    · intro hn
      exact (h ⟨n, hn⟩).elim

theorem actualA_eq_top_iff (x : PadicInt 2) :
    actualA x = ⊤ ↔ ¬ ∃ n : ℕ, balancedAt x n := by
  by_cases h : ∃ n : ℕ, balancedAt x n <;> simp [actualA, h]

/-- Real survival is equality/count failure at the exact floor deadline. -/
theorem actualSurvival_eq_nonabsorbed {t : ℝ} (ht : 0 ≤ t) :
    actualSurvival t =
      {x : PadicInt 2 | stateAt 0 1 x (Nat.floor t) ≠ absorbed} := by
  ext x
  change (¬ ∃ n : ℕ, (n : ℝ) ≤ t ∧ balancedAt x n) ↔
    stateAt 0 1 x (Nat.floor t) ≠ absorbed
  constructor
  · intro hx hab
    exact hx ⟨Nat.floor t, Nat.floor_le ht,
      (balancedAt_iff_absorbed x _).mpr hab⟩
  · intro hx
    rintro ⟨n, hn, hb⟩
    exact hx ((balancedAt_iff_absorbed x _).mp
      (balancedAt_stable x hb ((Nat.le_floor_iff ht).mpr hn)))

/-- This event is exactly the survival of the least-hit clock, with infinity. -/
theorem mem_actualSurvival_iff_actualA {t : ℝ} (ht : 0 ≤ t) (x : PadicInt 2) :
    x ∈ actualSurvival t ↔ (Nat.floor t : WithTop ℕ) < actualA x := by
  rw [actualSurvival_eq_nonabsorbed ht]
  change (¬ stateAt 0 1 x (Nat.floor t) = absorbed) ↔ _
  rw [← balancedAt_iff_absorbed, ← actualA_le_iff, not_le]

/-- An alternate literal endpoint-and-count form of the same event. -/
theorem actualSurvival_eq_parity_failure {t : ℝ} (ht : 0 ≤ t) :
    actualSurvival t = {x : PadicInt 2 |
      ¬ (padicShortcut^[Nat.floor t] x = padicShortcut^[Nat.floor t] (x + 1) ∧
        oddCountP (Nat.floor t) x = oddCountP (Nat.floor t) (x + 1))} := by
  rw [actualSurvival_eq_nonabsorbed ht]
  ext x
  exact not_congr (stateAt_zero_one_absorbed_iff_equal_parity x (Nat.floor t))

theorem measurableSet_actualSurvival {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet (actualSurvival t) := by
  rw [actualSurvival_eq_nonabsorbed ht]
  exact measurable_nonabsorbed 0 1 (Nat.floor t)

theorem actualA_finite_ae : ∀ᵐ x : PadicInt 2 ∂haar, actualA x ≠ ⊤ := by
  filter_upwards [haar_absorption 0 1] with x hx
  change ¬ actualA x = ⊤
  rw [actualA_eq_top_iff]
  intro hn
  obtain ⟨n, hab⟩ := hx
  exact hn ⟨n, (balancedAt_iff_absorbed x n).mpr hab⟩

/-- The coefficient's count is a finite actual prefix count almost everywhere. -/
theorem actualM_integer_ae :
    ∀ᵐ x : PadicInt 2 ∂haar, ∃ n : ℕ, balancedAt x n ∧
      haarAllDepartureCount x = (haarPrefixDepartureCount n x : ℝ≥0∞) ∧
      actualM x = (haarPrefixDepartureCount n x : ℝ) := by
  filter_upwards [haarCount_integer_ae] with x hx
  obtain ⟨n, hn, he, hr⟩ := hx
  exact ⟨n, (balancedAt_iff_absorbed x n).mpr hn, he, hr⟩

theorem actualM_at_balanced_absorption (x : PadicInt 2) (n : ℕ)
    (hn : balancedAt x n) : actualM x = (haarPrefixDepartureCount n x : ℝ) :=
  haarDepartureCount_at_absorption x n ((balancedAt_iff_absorbed x n).mp hn)

/-- On a finite hitting set the literal count ends exactly at the first hit. -/
theorem actualM_at_first_balanced_absorption (x : PadicInt 2)
    (h : ∃ n : ℕ, balancedAt x n) :
    actualA x = (Nat.find h : WithTop ℕ) ∧
      actualM x = (haarPrefixDepartureCount (Nat.find h) x : ℝ) := by
  refine ⟨by simp only [actualA, dite_eq_left h], ?_⟩
  exact actualM_at_balanced_absorption x (Nat.find h) (Nat.find_spec h)

theorem integrable_actualM : Integrable actualM haar :=
  integrable_haarDepartureCount

/-- The literal Haar mean equals the canonical tape mean, without assuming
integrability or a moment for the Haar count as a supplier. -/
theorem actualMean_eq_tape :
    actualMean = ∫ Z,
      (Collatz.N04AEDepartureLawTransfer.canonicalFiniteDepartureCount Z : ℝ)
        ∂Collatz.N04ClockMartingale.clockTapeLaw :=
  integral_haarDepartureCount_eq_tape

theorem actualMean_at_least_one : 1 ≤ actualMean :=
  haar_departure_mean_at_least_one

/-- Finiteness refers to the extended count before real-valued totalization. -/
theorem actual_all_departure_mean_lt_top :
    (∫⁻ x : PadicInt 2, haarAllDepartureCount x ∂haar) < ∞ := by
  rw [lintegral_haarAllDepartureCount_eq_tape_mean]
  finiteness

theorem kappa_pos : 0 < kappa := by
  have hm : 0 < actualMean := lt_of_lt_of_le zero_lt_one actualMean_at_least_one
  exact div_pos (mul_pos (by norm_num) hm) (Real.sqrt_pos.2 Real.pi_pos)

/-- Theorem A.III(c), first limit, for the paper's literal real-deadline A event
and literal Haar coefficient. There are no unproved probabilistic suppliers. -/
theorem actual_balanced_haar_survival_tail :
    Tendsto (fun t : ℝ => Real.sqrt t * haar.real (actualSurvival t)) atTop
      (𝓝 (2 * (∫ x : PadicInt 2, actualM x ∂haar) / Real.sqrt Real.pi)) := by
  apply canonical_haar_tail_with_haar_departure_mean.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [actualSurvival_eq_nonabsorbed ht]

/-- The same exact tail written directly with actual endpoint/count failure. -/
theorem actual_parity_failure_tail :
    Tendsto (fun t : ℝ => Real.sqrt t * haar.real {x : PadicInt 2 |
      ¬ (padicShortcut^[Nat.floor t] x = padicShortcut^[Nat.floor t] (x + 1) ∧
        oddCountP (Nat.floor t) x = oddCountP (Nat.floor t) (x + 1))}) atTop
      (𝓝 (2 * (∫ x : PadicInt 2, actualM x ∂haar) / Real.sqrt Real.pi)) := by
  apply actual_balanced_haar_survival_tail.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [actualSurvival_eq_parity_failure ht]

/-- The combined actual tail and positive finite-expectation coefficient. -/
theorem actual_tail_and_mean :
    Integrable actualM haar ∧ 1 ≤ actualMean ∧ 0 < kappa ∧
      Tendsto (fun t : ℝ => Real.sqrt t * haar.real (actualSurvival t))
        atTop (𝓝 kappa) :=
  ⟨integrable_actualM, actualMean_at_least_one, kappa_pos,
    actual_balanced_haar_survival_tail⟩

/-! ## Actual ordinary completed-grid conversion -/

/-- Ordinary 2-adic Collatz map, using exact division of an even numerator. -/
def ordinaryP (x : PadicInt 2) : PadicInt 2 :=
  if parityP x then 3 * x + 1 else halfP x

theorem parityP_odd_image_even {x : PadicInt 2} (hx : parityP x = true) :
    parityP (3 * x + 1) = false := by
  rw [parityP_false_iff, map_add, map_mul, (parityP_true_iff x).mp hx]
  rw [map_ofNat, map_one]
  decide

theorem padicShortcut_eq_ordinaryP (x : PadicInt 2) :
    padicShortcut x = ordinaryP^[1 + oddBitP x] x := by
  cases hx : parityP x
  · simp [padicShortcut, ordinaryP, oddBitP, hx]
  · have hy := parityP_odd_image_even hx
    simp [padicShortcut, ordinaryP, oddBitP, hx, hy, Function.iterate_succ_apply]

theorem padicShortcut_iterate_eq_ordinaryP (n : ℕ) (x : PadicInt 2) :
    padicShortcut^[n] x = ordinaryP^[n + oddCountP n x] x := by
  induction n generalizing x with
  | zero => simp [oddCountP]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    calc
      ordinaryP^[n + oddCountP n (padicShortcut x)] (padicShortcut x) =
          ordinaryP^[n + oddCountP n (padicShortcut x)]
            (ordinaryP^[1 + oddBitP x] x) :=
        congrArg (ordinaryP^[n + oddCountP n (padicShortcut x)])
          (padicShortcut_eq_ordinaryP x)
      _ = ordinaryP^[(n + oddCountP n (padicShortcut x)) + (1 + oddBitP x)] x :=
        (Function.iterate_add_apply ordinaryP _ _ x).symm
      _ = ordinaryP^[n + 1 + oddCountP (n + 1) x] x := by
        congr 1
        simp only [oddCountP]
        omega

theorem oddCountP_le (n : ℕ) (x : PadicInt 2) : oddCountP n x ≤ n := by
  induction n generalizing x with
  | zero => exact le_refl 0
  | succ n ih =>
    have hb : oddBitP x ≤ 1 := by unfold oddBitP; split <;> omega
    simp only [oddCountP]
    have := ih (padicShortcut x)
    omega

/-- Balanced shortcut absorption gives actual ordinary equality at the
completed-grid time. This is not an assertion about the first meeting time. -/
theorem balancedAt_ordinary_completed_grid (x : PadicInt 2) (n : ℕ)
    (hn : balancedAt x n) :
    n + oddCountP n x ≤ 2 * n ∧
      ordinaryP^[n + oddCountP n x] x =
        ordinaryP^[n + oddCountP n x] (x + 1) := by
  obtain ⟨he, hc⟩ := hn
  refine ⟨by have := oddCountP_le n x; omega, ?_⟩
  rw [padicShortcut_iterate_eq_ordinaryP, padicShortcut_iterate_eq_ordinaryP,
    ← hc] at he
  exact he

/-- The literal unrestricted ordinary survival event U > t. -/
def actualOrdinarySurvival (t : ℝ) : Set (PadicInt 2) :=
  {x | ¬ ∃ m : ℕ, (m : ℝ) ≤ t ∧ ordinaryP^[m] x = ordinaryP^[m] (x + 1)}

/-- The proved clock conversion supports this actual U-event domination. -/
theorem ordinarySurvival_subset_balanced (t : ℝ) :
    actualOrdinarySurvival (2 * t) ⊆ actualSurvival t := by
  intro x hx
  rintro ⟨n, hn, hb⟩
  obtain ⟨hm, he⟩ := balancedAt_ordinary_completed_grid x n hb
  have hmr : ((n + oddCountP n x : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm
  exact hx ⟨n + oddCountP n x, by
    exact hmr.trans (mul_le_mul_of_nonneg_left hn (by norm_num)), he⟩

theorem ordinarySurvival_probability_le (t : ℝ) :
    haar.real (actualOrdinarySurvival (2 * t)) ≤ haar.real (actualSurvival t) := by
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (ordinarySurvival_subset_balanced t))

/-- Quantitative asymptotic upper comparison for the actual U event, in the
completed-grid normalization. This supplies an upper bound, not an exact tail. -/
theorem ordinarySurvival_scaled_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop,
      Real.sqrt t * haar.real (actualOrdinarySurvival (2 * t)) < kappa + ε := by
  have htail : Tendsto (fun t : ℝ =>
      Real.sqrt t * haar.real (actualSurvival t)) atTop (𝓝 kappa) :=
    actual_balanced_haar_survival_tail
  filter_upwards [htail.eventually_lt_const (by linarith : kappa < kappa + ε)]
    with t ht
  exact (mul_le_mul_of_nonneg_left (ordinarySurvival_probability_le t)
    (Real.sqrt_nonneg t)).trans_lt ht

/-- Almost-sure actual ordinary meeting follows from the pointwise dictionary. -/
theorem actual_ordinary_meeting_ae :
    ∀ᵐ x : PadicInt 2 ∂haar, ∃ m : ℕ,
      ordinaryP^[m] x = ordinaryP^[m] (x + 1) := by
  filter_upwards [haar_absorption 0 1] with x hx
  obtain ⟨n, hn⟩ := hx
  have h := balancedAt_ordinary_completed_grid x n
    ((balancedAt_iff_absorbed x n).mpr hn)
  exact ⟨n + oddCountP n x, h.2⟩

end
end Collatz.FlagshipActualHaarTail
