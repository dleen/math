import DleenCollatz.FlatCycles.SpacingAssembly
import DleenCollatz.FlatCycles.PeriodThresholds
import DleenCollatz.FlatCycles.UnimodularGap
import DleenCollatz.FlatCycles.RotationCount
import DleenCollatz.FlatCycles.SalikhovRows
import DleenCollatz.FlatCycles.Wobble
import DleenCollatz.FlatCycles.HeightSize
import DleenCollatz.FlatCycles.RealizedPhase
import DleenCollatz.FlatCycles.AmplitudeAssembly
import DleenCollatz.FlatCycles.UniformPeriodPacking
import DleenCollatz.FlatCycles.SalikhovEffective

/-!
# Paper 20: exact entropy, oscillation, amplitude covers, and period packing

`Entropy.exact_strip_entropy` and `Strip.exact_count` prove the exact strip
entropy and finite formula. `OddCycle.packing_bounds` proves both packing
inequalities. The phase encoding, joint-key bound, double-step rank compression,
and actual-cycle parity dictionary are proved in the imported modules.

`OddCycle.amplitude_oscillation`, `FloorProfile.maximum_height`, and
`FloorProfile.arbitrary_height_size` complete Lemma `lem:wobble`.
`RotationCount.reduced_rational_grid` completes Lemma `lem:grid`.
`OddCycle.realized_phase_prefix_bound` exports the realized-key-only budget.

Unconditional all-period results:
* `effectiveSalikhovInput_unconditional`: the exact Appendix A estimate
  `1/(2·171108³·R^(32/7)) ≤ |K log 2 - R log 3|` for every `0<R≤K≤2R`, proved in
  `SalikhovEffective.lean` from one universal telescoping identity, an explicit
  antiderivative, the mean value theorem, `lcm(1..N) ≤ 3^N`, and the window
  determinant recurrence with `W₁ = 6153`.
* `OddCycle.amplitude_unconditional`: Theorem `thm:amp` at every period.
* `OddCycle.spacing_seven_unconditional`: Theorem `thm:spacing` at every period.

Verified cycle exclusions and conditional assemblies:
* `OddCycle.amplitude_below_tail`: amplitude exceeds `243/100` for every
  nontrivial cycle with `R < 2^2380`, unconditionally. This includes the
  65230 individual periods, all 2654 groups, the 1386-term CF cover, and all
  2320 octaves. The 32-jump oscillation certificate also is proved.
* `OddCycle.amplitude_of_effectiveSalikhov`: the amplitude theorem at every
  period, conditional only on the explicit `EffectiveSalikhovInput`.
* `OddCycle.spacing_seven_small`: the spacing-seven conclusion through odd
  period 65536, using 65230 kernel-checked individual near-level counts.
* `OddCycle.spacing_seven_far`: every far level, without an arithmetic input.
* `OddCycle.spacing_seven_large`: near levels at `R ≥ 2^20088`, taking the exact
  all-height `EffectiveSalikhovInput` as a displayed hypothesis.

* `middleSpacingCover`: the kernel-checked arithmetic cover for the middle
  near levels. It uses grouped counts below `2^128` and a uniform octave
  estimate above that cutoff, with a checked continued-fraction gap throughout.
* `OddCycle.spacing_seven_lt_two_pow_20088`: the spacing-seven conclusion at
  every odd period below `2^20088`, unconditionally.
* `OddCycle.spacing_seven_of_effectiveSalikhov`: the spacing-seven conclusion
  at every period, conditional only on `EffectiveSalikhovInput`.

`PeriodPacking` proves both uniform block little-o implications,
including the bounded-amplitude sharpening, conditional on the independent
pooled-summability supplier. That supplier remains open. See `FlatCycles/REPORT.md`.
-/

namespace Collatz.FlatCycles.OddCycle

variable {R : ℕ} [NeZero R]

/-- Paper 20, Theorem `thm:amp`, unconditionally at every period. -/
theorem amplitude_unconditional (C : OddCycle R) (hR : R ≠ 1) :
    (243/100 : ℝ) < C.amplitude :=
  C.amplitude_of_effectiveSalikhov effectiveSalikhovInput_unconditional hR

/-- Paper 20, Theorem `thm:spacing`, unconditionally at every period. -/
theorem spacing_seven_unconditional (C : OddCycle R)
    {i : ZMod R} {d : ZMod R → ℕ} (h0 : d 0 = 0) (hd : ∀ j, d j ≤ 1)
    (hp : ∀ j < R, C.clock i j+d j = j*C.period/R)
    (hsep : Spacing.CyclicSeparated 7 d) : R = 1 :=
  C.spacing_seven_of_effectiveSalikhov effectiveSalikhovInput_unconditional h0 hd hp hsep

end Collatz.FlatCycles.OddCycle
