import Collatz.N04FullStateReturnExtraction
import Collatz.N04FiniteReturnContinuity

/-!
# Fixed raw-cap agreement of integer and compact positive returns

Agreement excludes a finite ordinary-level strip whose occupation is paid
separately. It preserves the signed full-state reward and the positive-return
convention. No stationary measure or refreshed offset law is assumed.
-/

namespace Collatz.N04FiniteReturnComparison

noncomputable section

open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockControl
open Collatz.N04ClockTypicality Collatz.N04ExcursionProcess
open Collatz.N04EpochTransition Collatz.N04FullStateReturnExtraction
open Collatz.N04EpochOccupation Collatz.N04FiniteReturnContinuity
open scoped Classical

theorem integerEpoch_iff_section (p : State) :
    integerEpoch p ↔ rawEmbed p ∈ epochSection := Iff.rfl

/-- A zero-level arrival can only depart from an epoch. Stopping before
epochs therefore preserves positivity at every continuation step. -/
theorem advance_positive_of_not_epoch (p : State) (b : Bool)
    (hp : 0 < p.level) (he : ¬ integerEpoch p) : 0 < (advance p b).level := by
  by_cases hD : p.offset % 2 = 0
  · rw [Holding.advance_level_even hD b]
    exact hp
  · have hlevel : p.level % 2 ≠ 1 := by
      intro hodd
      exact he ((Collatz.N04EpochExtraction.integerEpoch_iff p).mpr ⟨hodd, hD⟩)
    cases b
    · rw [Holding.advance_level_odd_false hD]
      omega
    · rw [Holding.advance_level_odd_true hp hD]
      omega

theorem advance_positive_of_interior_epoch (p : State) (b : Bool)
    (hp : 1 < p.level) : 0 < (advance p b).level := by
  have hd := advance_level_drop_le_one p b
  omega

/-- Once the positive initial raw step is taken, all finite stopped
observers agree with the literal compact return gate. No horizon-dependent
ordinary-level exclusion is needed. -/
theorem terminal_compact_return_gate (f : RawState → ℝ) (H : ℕ) (p : State)
    (hp : 0 < p.level) :
    Binary.terminal advance EpochStop H (fullEndpointValue (f ∘ rawEmbed)) p =
      returnGate f (finiteReturnReward f H) (rawEmbed p) := by
  induction H generalizing p with
  | zero =>
      by_cases he : integerEpoch p
      · simp [Binary.terminal, fullEndpointValue, returnGate,
          (integerEpoch_iff_section p).mp he, he, Function.comp_apply]
      · simp [Binary.terminal, fullEndpointValue, returnGate,
          (integerEpoch_iff_section p).not.mp he, he, finiteReturnReward]
  | succ H ih =>
      by_cases he : integerEpoch p
      · simp [Binary.terminal, EpochStop, fullEndpointValue, returnGate,
          (integerEpoch_iff_section p).mp he, he, Function.comp_apply]
      · have hp0 : p.level ≠ 0 := Nat.ne_of_gt hp
        have hstop : ¬ EpochStop p := not_or.mpr ⟨hp0, he⟩
        have hs := (integerEpoch_iff_section p).not.mp he
        have hstep (b : Bool) := rawStep_rawEmbed p b hp
        have h0 := ih (advance p false) (advance_positive_of_not_epoch p false hp he)
        have h1 := ih (advance p true) (advance_positive_of_not_epoch p true hp he)
        have hr0 := hstep false
        have hr1 := hstep true
        simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at hr0 hr1
        simp only [Binary.terminal, hstop, ite_false, Binary.avg, h0, h1,
          returnGate, hs, finiteReturnReward, rawOperator, hr0, hr1]

/-- All-horizon literal return agreement above the only killed boundary
epoch, physical level one. -/
theorem finiteFullNextEpoch_compact_interior (f : RawState → ℝ) (H : ℕ)
    (p : State) (hp : 1 < p.level) :
    finiteFullNextEpoch (f ∘ rawEmbed) H p = finiteReturnReward f (H + 1) (rawEmbed p) := by
  have hstep (b : Bool) := rawStep_rawEmbed p b (by omega)
  have h0 := terminal_compact_return_gate f H (advance p false)
    (advance_positive_of_interior_epoch p false hp)
  have h1 := terminal_compact_return_gate f H (advance p true)
    (advance_positive_of_interior_epoch p true hp)
  have hr0 := hstep false
  have hr1 := hstep true
  simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at hr0 hr1
  simp only [finiteFullNextEpoch]
  change Binary.avg advance (Binary.terminal advance EpochStop H
    (fullEndpointValue (f ∘ rawEmbed))) p = _
  simp only [Binary.avg, h0, h1, finiteReturnReward, rawOperator, hr0, hr1]

/-- Integer recurrence pays zero for nonarrival and physical zero killing. -/
def integerReturnReward (f : State → ℝ) : ℕ → State → ℝ
  | 0, _ => 0
  | H + 1, p => Binary.avg advance (fun q =>
      if integerEpoch q then f q else if q.level = 0 then 0 else integerReturnReward f H q) p

theorem terminal_fullEndpoint_continue (f : State → ℝ) (H : ℕ) (p : State) :
    Binary.terminal advance EpochStop H (fullEndpointValue f) p =
      if integerEpoch p then f p else if p.level = 0 then 0 else integerReturnReward f H p := by
  induction H generalizing p with
  | zero =>
    by_cases he : integerEpoch p <;> by_cases hz : p.level = 0 <;>
      simp [Binary.terminal, fullEndpointValue, integerReturnReward, he, hz]
  | succ H ih =>
    by_cases he : integerEpoch p
    · simp [Binary.terminal, EpochStop, fullEndpointValue, he]
    · by_cases hz : p.level = 0
      · simp [Binary.terminal, EpochStop, fullEndpointValue, he, hz]
      · simp only [Binary.terminal, EpochStop, hz, he, false_or, ite_false,
          integerReturnReward, Binary.avg, ih]

theorem integerReturnReward_eq_finiteFullNextEpoch (f : State → ℝ) (H : ℕ) (p : State) :
    integerReturnReward f (H + 1) p = finiteFullNextEpoch f H p := by
  unfold integerReturnReward finiteFullNextEpoch
  change Binary.avg advance _ p =
    Binary.avg advance (Binary.terminal advance EpochStop H (fullEndpointValue f)) p
  simp only [Binary.avg, terminal_fullEndpoint_continue]

/-- Literal finite-return equality for every compact test, provided the
entire observed cap lies strictly above physical level zero. -/
theorem finiteReturnReward_integer_agreement (f : RawState → ℝ) (H : ℕ)
    (p : State) (hp : H < p.level) :
    finiteReturnReward f H (rawEmbed p) = integerReturnReward (f ∘ rawEmbed) H p := by
  induction H generalizing p with
  | zero => rfl
  | succ H ih =>
    have hp0 : 0 < p.level := by omega
    have hlevel (b : Bool) : H < (advance p b).level := by
      have hh := advance_level_drop_le_one p b
      omega
    have hr (b : Bool) := rawStep_rawEmbed p b hp0
    have hgate (b : Bool) :
        returnGate f (finiteReturnReward f H) (rawStep b (rawEmbed p)) =
          (if integerEpoch (advance p b) then (f ∘ rawEmbed) (advance p b)
           else if (advance p b).level = 0 then 0
           else integerReturnReward (f ∘ rawEmbed) H (advance p b)) := by
      rw [hr]
      have hzero : (advance p b).level ≠ 0 := by have := hlevel b; omega
      by_cases he : integerEpoch (advance p b)
      · have hs := (integerEpoch_iff_section _).mp he
        simp only [returnGate, hs, ite_true, he, Function.comp_apply]
      · have hs := (integerEpoch_iff_section _).not.mp he
        simp only [returnGate, hs, ite_false, he, hzero, ih _ (hlevel b)]
    have h0 := hgate false
    have h1 := hgate true
    simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at h0 h1
    simp only [finiteReturnReward, rawOperator, integerReturnReward, Binary.avg, h0, h1]

theorem finiteFullNextEpoch_compact_agreement (f : RawState → ℝ) (H : ℕ)
    (p : State) (hp : H + 1 < p.level) :
    finiteFullNextEpoch (f ∘ rawEmbed) H p = finiteReturnReward f (H + 1) (rawEmbed p) := by
  rw [← integerReturnReward_eq_finiteFullNextEpoch]
  exact (finiteReturnReward_integer_agreement f (H + 1) p hp).symm

end
end Collatz.N04FiniteReturnComparison
