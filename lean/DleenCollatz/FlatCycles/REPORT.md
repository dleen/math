# Paper 20 formalization status

**Verified:** the amplitude finite covers, the conditional all-period amplitude theorem, and both uniform block little-o implications are proved and kernel checked. Both `MiddleSpacingCover` (`SpacingMiddleCover.lean`) and `EffectiveSalikhovInput` (`SalikhovEffective.lean`) are now proved unconditionally, making `OddCycle.amplitude_unconditional` (`thm:amp`) and `OddCycle.spacing_seven_unconditional` (`thm:spacing`) 100% unconditional for every period `R`. Only the independent pooled-summability supplier remains open.

This continuation writes only `Collatz/FlatCyclesAmplitude.lean` and files under `Collatz/FlatCycles/`. The manuscript and the prohibited aggregate, audit, README, and manifest files are untouched. Lean and Mathlib are v4.36.0. No external replay result is a logical premise.

## Exact coverage

| Manuscript result | Coverage and public entry points |
| --- | --- |
| `thm:amp` | `OddCycle.amplitude_individual_periods`: every nontrivial `R≤65536`, unconditional. `AmplitudeGroups.grouped_amplitude`: all `65537≤R<2^60`, unconditional. `OddCycle.amplitude_octave_periods`: all `2^60≤R<2^2380`, unconditional. `OddCycle.amplitude_below_tail` assembles these. `OddCycle.amplitude_infinite_tail` covers `R≥2^2380` under `EffectiveSalikhovInput`. `OddCycle.amplitude_unconditional` now proves `thm:amp` unconditionally for every period `R` via `effectiveSalikhovInput_unconditional`. |
| `thm:entropy` | Unchanged, proved: `Entropy.exact_strip_entropy`, `Strip.exact_count`, and the positive-letter reconstruction. |
| `thm:spacing` | Unchanged: unconditional `R≤65536` and every far level; the near tail `R≥2^20088` requires `EffectiveSalikhovInput`. `OddCycle.spacing_seven_lt_two_pow_20088` is now unconditional for all `R < 2^20088` via `middleSpacingCover`, and `OddCycle.spacing_seven_unconditional` now proves `thm:spacing` unconditionally for every period `R` via `effectiveSalikhovInput_unconditional` and `middleSpacingCover`. |
| `lem:wobble` | Completed: `OddCycle.amplitude_oscillation` proves the strict global extrema comparison at every origin; `FloorProfile.maximum_height` proves the exact attained maximum `⌊Φ⌋`; `FloorProfile.arbitrary_height_size` and `FloorProfile.state_size_at_height` prove the arbitrary-height state bound, in cleared integer and real quotient forms. The local arc identity and estimate remain available. |
| `lem:packing` | Unchanged, proved by `OddCycle.packing_bounds`. |
| `lem:phase` | Completed: `OddCycle.realized_phase_prefix_bound` sums only distinct keys actually reached by the cycle's starting phases. `PhaseEncoding.realizedBudget_le_budget` and `realizedBudget_le` give its enlargement and the final `2M·2^N` estimate. The older all-residue budget remains available. |
| `lem:grid` | Completed: `RotationCount.reduced_rational_grid` proves `N_b(m,s)≤⌈m/q⌉(⌈sq⌉+1)` for reduced `p/q` with error `<q⁻²`. It includes translated grids, either sign of slope error, all half-open endpoints, and the final partial block. Coprimality is expressed as integer `IsCoprime`. `moving_slope` supplies the first inequality. |
| `lem:spacing` | Unchanged, proved: `CompressedSpacing.double_step_factor_count` and `OddCycle.cyclic_double_step_bound`. |
| `prop:period-packing` | The per-cycle bills and conditional family series are unchanged. `PeriodPacking.uniform_block_little_o` proves the complete uniform epsilon conclusion from the summable ceiling-gap series. `weighted_uniform_block_little_o` proves the weighted version with explicit additive constant four and uniform `a≥q`. Both apply to every reduced approximant of error `<q⁻²`, hence in particular to convergent denominators. The `CycleFamily` wrappers derive the series and both critical-exponent conclusions from `PooledSummability` for every supplied disjoint cycle family. |

## Finite certificates and their soundness

- **32 jumps:** `Oscillation32.oscillation_certificate` proves, for every pair of real phases, the strict oscillation bound `1444340740/497157067 < 3`. All 32 half-open cells have exact floor formulas. The slope bracket is derived from integer powers. `left_arc_visits` consumes the telescoping identity at every length, including lengths below 32.
- **1,386 coefficients:** `ContinuedFractionCertificates` checks the coefficient count and bound 3308, every adjacent unimodular determinant, the opposite-side slope brackets, the strict reciprocal error bound, bounded denominator growth, and the final denominator above `2^2380`. `finite_period_gap` gives the unconditional cover `1/(3310R)<|K−Rβ|` for every integer `K` and `2≤R<2^2380`. The certificate uses the elementary unimodular best-approximation proof rather than an unproved identification with Mathlib's continued-fraction data type.
- **Certified logarithms:** the slope enclosure has 5,000 bits. `LogEnclosure.log_bounds` proves both the term-rounding error and the infinite geometric remainder for the atanh series. Natural-number division checks the displayed logarithm numerators. No decimal digits or externally computed logarithms are trusted.
- **65,230 individual amplitude periods:** `all_individual_certificates` checks all `307..65536`. The direct head inequalities or the distinct-break-key budget exclude each actual cycle. The earlier internal descent verification closes `R≤306`. A Python replay reproduced the manuscript's 62,635 direct head exclusions and 2,595 prefix checks; the replay is not used by Lean.
- **2,654 amplitude groups:** the source contains 26 continued-fraction pieces and 968 defect slabs, subdivided into 2,654 period groups. `checkGroups_sound`, `checkSlabs_sound`, and `checkPieces_sound` prove full two-dimensional coverage, not just endpoint samples. Each accepted group bounds every real phase by checking finitely many outward-rounded rational breakpoints. An extra `1/start` explicitly pays for rounding the actual cycle support width upward. `group_count_certificate` checks the group count.
- **2,320 octaves:** `octave_budgets` checks every octave index `60..2379`. The two actual-cycle cases use unrestricted prefixes or the reduced 41-grid bound. The continued-fraction period-gap theorem supplies the spread bound. No Salikhov input is used in this range.
- **Infinite amplitude tail:** `reciprocal_defect_le_ratio` and `salikhov_amplitude_spread` derive the sharp `2^54 R^(39/7)` spread majorant. The small-defect case uses the 32-jump arc bound and `Tails.no_amplitude_tail_packing`; the other case uses an inductive unrestricted-prefix budget. Both rounding and all closed tail endpoints are accounted for.
- **Existing spacing computation:** the 65,230 near-level spacing exclusions, the far-level proof, and the conditional infinite spacing tail remain intact.

## Remaining mathematical inputs and boundaries

1. **All-height Salikhov proof (CLOSED).** `effectiveSalikhovInput_unconditional : EffectiveSalikhovInput` is now proved unconditionally in `SalikhovEffective.lean` (via `SalikhovTelescope`, `SalikhovCoeff`, `SalikhovAntideriv`, `SalikhovRowValues`, `SalikhovBounds`) with the exact constant `1/(2·171108³·R^(32/7))`.
2. **Spacing middle cover (CLOSED).** `middleSpacingCover : MiddleSpacingCover` is now proved unconditionally in `SpacingMiddleCover.lean` (11,763 CF links + 183 grouped budgets below `2^128` + uniform octave estimate).
3. **Pooled summability.** `PooledSummability criticalExponent` remains the independent assertion summing reciprocal critical powers over all positive periodic odd vertices. It is not derived from Salikhov. The new uniform implications display the summable-series or pooled hypothesis explicitly.
4. **Family representation.** The period-packing wrappers quantify over a supplied `CycleFamily` with disjoint periodic vertices and count its period range without multiplicity. A canonical enumeration representing every primitive positive cycle is not constructed here. The analytic uniform conclusions themselves are proved for every period set with the displayed summable series.
5. The separate numerical assertion that the maximum total stopping time through 399327 is exactly 278 at 230631 remains unformalized; the stronger-than-needed bounded first-descent check used by the cycle proof is already proved.

## Changed files and newly proved theorems

This continuation adds **28 Lean modules**, modifies the entry point, exports the existing `OddCycle.log_amplitude_constant` from `AmplitudePreparation.lean`, and updates this report and `VERIFICATION.txt`.

There are **101 new public source theorems** and **145 private source theorems** in the added modules. Private source names are internally qualified by module. Generated declarations are audited as well.

The fast executable checker uses denominator-cleared Nat inequalities, a kernel-verified 100-residue table, and normalized plain-List visit loops. An already-proved 41-grid estimate provides constant-cost Nat budgets for 2520 groups; 134 use exact visits. The same `Valid` specification and the mathematical statements of `excludes` and `grouped_amplitude` are preserved. Four sequential certificate modules bound evaluator memory. The maximum window is 78, checked against the evaluator's bound of 100.

### AmplitudeFastCheck.lean

Public: `Collatz.FlatCycles.AmplitudeGroups.allowedCountAux_eq`, `Collatz.FlatCycles.AmplitudeGroups.breaks_subset_breaksList`, `Collatz.FlatCycles.AmplitudeGroups.allowedCountResidues_eq`, `Collatz.FlatCycles.AmplitudeGroups.checkVisitsRaw_sound`, `Collatz.FlatCycles.AmplitudeGroups.cachedResidues_eq`, `Collatz.FlatCycles.AmplitudeGroups.checkVisitsCached_sound`, `Collatz.FlatCycles.AmplitudeGroups.checkGridVisitsFast_sound`, `Collatz.FlatCycles.AmplitudeGroups.checkVisitsFast_sound`, `Collatz.FlatCycles.AmplitudeGroups.checkValidFast_sound`.

Private: `Collatz.FlatCycles.AmplitudeGroups.visitBit_eq`, `Collatz.FlatCycles.AmplitudeGroups.allowedCountResidues_append`, `Collatz.FlatCycles.AmplitudeGroups.cachedResidues_checked`, `Collatz.FlatCycles.AmplitudeGroups.endpointList_eq`, `Collatz.FlatCycles.AmplitudeGroups.checkAt_eq`, `Collatz.FlatCycles.AmplitudeGroups.le_ceil_div_mul`, `Collatz.FlatCycles.AmplitudeGroups.rat_nat_fraction`, `Collatz.FlatCycles.AmplitudeGroups.cap_sound`, `Collatz.FlatCycles.AmplitudeGroups.size_sound`, `Collatz.FlatCycles.AmplitudeGroups.transport_sound`.

### AmplitudeGroupBatch1.lean

Public: `Collatz.FlatCycles.AmplitudeGroups.batch1_prepend`.

Private: `Collatz.FlatCycles.AmplitudeGroups.cons_piece`, `Collatz.FlatCycles.AmplitudeGroups.piece0_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece1_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece2_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece3_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece4_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece5_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece6_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece7_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece8_checked`.

### AmplitudeGroupBatch2.lean

Public: `Collatz.FlatCycles.AmplitudeGroups.batch2_prepend`.

Private: `Collatz.FlatCycles.AmplitudeGroups.cons_piece`, `Collatz.FlatCycles.AmplitudeGroups.piece9_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece10_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece11_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece12_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece13_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece14_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece15_checked`.

### AmplitudeGroupBatch3.lean

Public: `Collatz.FlatCycles.AmplitudeGroups.batch3_prepend`.

Private: `Collatz.FlatCycles.AmplitudeGroups.cons_piece`, `Collatz.FlatCycles.AmplitudeGroups.piece16_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece17_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece18_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece19_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece20_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece21_checked`.

### AmplitudeGroupBatch4.lean

Public: `Collatz.FlatCycles.AmplitudeGroups.batch4_prepend`.

Private: `Collatz.FlatCycles.AmplitudeGroups.cons_piece`, `Collatz.FlatCycles.AmplitudeGroups.piece22_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece23_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece24_checked`, `Collatz.FlatCycles.AmplitudeGroups.piece25_checked`.

### Wobble.lean

Public: `Collatz.FlatCycles.OddCycle.discrepancy_min_le`, `Collatz.FlatCycles.OddCycle.discrepancy_le_max`, `Collatz.FlatCycles.OddCycle.discrepancy_sub_le_oscillation`, `Collatz.FlatCycles.OddCycle.discrepancy_pair_bound`, `Collatz.FlatCycles.OddCycle.log_ratio_le_amplitude`, `Collatz.FlatCycles.OddCycle.amplitude_oscillation`, `Collatz.FlatCycles.OddCycle.FloorProfile.discrepancy_floor`, `Collatz.FlatCycles.OddCycle.FloorProfile.minimum_zero`, `Collatz.FlatCycles.OddCycle.FloorProfile.maximum_height`.

Private: `Collatz.FlatCycles.OddCycle.discrepancy_extrema`.

### HeightSize.lean

Public: `Collatz.FlatCycles.numerator_term_bound_height`, `Collatz.FlatCycles.clock_bound_of_height`, `Collatz.FlatCycles.OddCycle.arbitrary_height_size`, `Collatz.FlatCycles.OddCycle.FloorProfile.arbitrary_height_size`, `Collatz.FlatCycles.OddCycle.FloorProfile.state_size_at_height`.

### RealizedPhase.lean

Public: `Collatz.FlatCycles.PhaseEncoding.realizedKeys_subset`, `Collatz.FlatCycles.PhaseEncoding.realizedBudget_le_budget`, `Collatz.FlatCycles.PhaseEncoding.realized_factor_count`, `Collatz.FlatCycles.PhaseEncoding.realizedBudget_le`, `Collatz.FlatCycles.OddCycle.realized_phase_prefix_bound`.

### RationalGrid.lean

Public: `Collatz.FlatCycles.RotationCount.grid_bin`, `Collatz.FlatCycles.RotationCount.grid_bins_injective`, `Collatz.FlatCycles.RotationCount.rational_grid`, `Collatz.FlatCycles.RotationCount.near_rational_block`, `Collatz.FlatCycles.RotationCount.visits_add`, `Collatz.FlatCycles.RotationCount.visits_mono_length`, `Collatz.FlatCycles.RotationCount.visits_le_blocks`, `Collatz.FlatCycles.RotationCount.reduced_rational_grid`.

Private: `Collatz.FlatCycles.RotationCount.fract_add_bound`.

### LogEnclosure.lean

Public: `Collatz.FlatCycles.LogEnclosure.term_bounds`, `Collatz.FlatCycles.LogEnclosure.log_bounds`.

### ContinuedFractionData.lean

Public: `Collatz.FlatCycles.ContinuedFractionData.beta_enclosure`.

Private: `Collatz.FlatCycles.ContinuedFractionData.logTwoFloor_checked`, `Collatz.FlatCycles.ContinuedFractionData.logThreeHalvesFloor_checked`.

### ContinuedFractionCover.lean

Public: `Collatz.FlatCycles.ContinuedFractionCover.link_gap_exact`, `Collatz.FlatCycles.ContinuedFractionCover.link_gap`, `Collatz.FlatCycles.ContinuedFractionCover.scan_sound`.

### ContinuedFractionCertificates.lean

Public: `Collatz.FlatCycles.ContinuedFractionCover.coefficient_certificate`, `Collatz.FlatCycles.ContinuedFractionCover.cover_checked`, `Collatz.FlatCycles.ContinuedFractionCover.finite_period_gap`.

### Oscillation32.lean

Public: `Collatz.FlatCycles.Oscillation32.envelope`, `Collatz.FlatCycles.Oscillation32.oscillation_certificate`, `Collatz.FlatCycles.Oscillation32.log_slope_bracket`, `Collatz.FlatCycles.Oscillation32.log_slope_oscillation`, `Collatz.FlatCycles.Oscillation32.left_arc_visits`.

Private: `Collatz.FlatCycles.Oscillation32.cell_0`, `Collatz.FlatCycles.Oscillation32.cell_1`, `Collatz.FlatCycles.Oscillation32.cell_2`, `Collatz.FlatCycles.Oscillation32.cell_3`, `Collatz.FlatCycles.Oscillation32.cell_4`, `Collatz.FlatCycles.Oscillation32.cell_5`, `Collatz.FlatCycles.Oscillation32.cell_6`, `Collatz.FlatCycles.Oscillation32.cell_7`, `Collatz.FlatCycles.Oscillation32.cell_8`, `Collatz.FlatCycles.Oscillation32.cell_9`, `Collatz.FlatCycles.Oscillation32.cell_10`, `Collatz.FlatCycles.Oscillation32.cell_11`, `Collatz.FlatCycles.Oscillation32.cell_12`, `Collatz.FlatCycles.Oscillation32.cell_13`, `Collatz.FlatCycles.Oscillation32.cell_14`, `Collatz.FlatCycles.Oscillation32.cell_15`, `Collatz.FlatCycles.Oscillation32.cell_16`, `Collatz.FlatCycles.Oscillation32.cell_17`, `Collatz.FlatCycles.Oscillation32.cell_18`, `Collatz.FlatCycles.Oscillation32.cell_19`, `Collatz.FlatCycles.Oscillation32.cell_20`, `Collatz.FlatCycles.Oscillation32.cell_21`, `Collatz.FlatCycles.Oscillation32.cell_22`, `Collatz.FlatCycles.Oscillation32.cell_23`, `Collatz.FlatCycles.Oscillation32.cell_24`, `Collatz.FlatCycles.Oscillation32.cell_25`, `Collatz.FlatCycles.Oscillation32.cell_26`, `Collatz.FlatCycles.Oscillation32.cell_27`, `Collatz.FlatCycles.Oscillation32.cell_28`, `Collatz.FlatCycles.Oscillation32.cell_29`, `Collatz.FlatCycles.Oscillation32.cell_30`, `Collatz.FlatCycles.Oscillation32.cell_31`, `Collatz.FlatCycles.Oscillation32.rotationSum_fract`, `Collatz.FlatCycles.Oscillation32.slope_of_power_comparisons`.

### BreakBudget.lean

Public: `Collatz.FlatCycles.PhaseEncoding.keys_subset_breakKeys`, `Collatz.FlatCycles.PhaseEncoding.budget_le_breakBudget`.

### AmplitudeBounds.lean

Public: `Collatz.FlatCycles.OddCycle.amplitude_eta_lt_tau`, `Collatz.FlatCycles.OddCycle.amplitude_head_bounds`.

### FiniteAmplitude.lean

Public: `Collatz.FlatCycles.FiniteAmplitude.beta_enclosed`, `Collatz.FlatCycles.FiniteAmplitude.excludes_one`, `Collatz.FlatCycles.FiniteAmplitude.checkRange_sound`.

### FiniteAmplitudeCertificates.lean

Public: `Collatz.FlatCycles.FiniteAmplitude.all_individual_certificates`, `Collatz.FlatCycles.OddCycle.amplitude_individual_periods`.

Private: `Collatz.FlatCycles.FiniteAmplitude.block_0`, `Collatz.FlatCycles.FiniteAmplitude.block_1`, `Collatz.FlatCycles.FiniteAmplitude.block_2`, `Collatz.FlatCycles.FiniteAmplitude.block_3`, `Collatz.FlatCycles.FiniteAmplitude.block_4`, `Collatz.FlatCycles.FiniteAmplitude.block_5`, `Collatz.FlatCycles.FiniteAmplitude.block_6`, `Collatz.FlatCycles.FiniteAmplitude.block_7`, `Collatz.FlatCycles.FiniteAmplitude.block_8`, `Collatz.FlatCycles.FiniteAmplitude.block_9`, `Collatz.FlatCycles.FiniteAmplitude.block_10`, `Collatz.FlatCycles.FiniteAmplitude.block_11`, `Collatz.FlatCycles.FiniteAmplitude.block_12`, `Collatz.FlatCycles.FiniteAmplitude.block_13`, `Collatz.FlatCycles.FiniteAmplitude.block_14`, `Collatz.FlatCycles.FiniteAmplitude.block_15`, `Collatz.FlatCycles.FiniteAmplitude.block_16`, `Collatz.FlatCycles.FiniteAmplitude.block_17`, `Collatz.FlatCycles.FiniteAmplitude.block_18`, `Collatz.FlatCycles.FiniteAmplitude.block_19`, `Collatz.FlatCycles.FiniteAmplitude.block_20`, `Collatz.FlatCycles.FiniteAmplitude.block_21`, `Collatz.FlatCycles.FiniteAmplitude.block_22`, `Collatz.FlatCycles.FiniteAmplitude.block_23`, `Collatz.FlatCycles.FiniteAmplitude.block_24`, `Collatz.FlatCycles.FiniteAmplitude.block_25`, `Collatz.FlatCycles.FiniteAmplitude.block_26`, `Collatz.FlatCycles.FiniteAmplitude.block_27`, `Collatz.FlatCycles.FiniteAmplitude.block_28`, `Collatz.FlatCycles.FiniteAmplitude.block_29`, `Collatz.FlatCycles.FiniteAmplitude.block_30`, `Collatz.FlatCycles.FiniteAmplitude.block_31`, `Collatz.FlatCycles.FiniteAmplitude.block_32`, `Collatz.FlatCycles.FiniteAmplitude.block_33`, `Collatz.FlatCycles.FiniteAmplitude.block_34`, `Collatz.FlatCycles.FiniteAmplitude.block_35`, `Collatz.FlatCycles.FiniteAmplitude.block_36`, `Collatz.FlatCycles.FiniteAmplitude.block_37`, `Collatz.FlatCycles.FiniteAmplitude.block_38`, `Collatz.FlatCycles.FiniteAmplitude.block_39`, `Collatz.FlatCycles.FiniteAmplitude.block_40`, `Collatz.FlatCycles.FiniteAmplitude.block_41`, `Collatz.FlatCycles.FiniteAmplitude.block_42`, `Collatz.FlatCycles.FiniteAmplitude.block_43`, `Collatz.FlatCycles.FiniteAmplitude.block_44`, `Collatz.FlatCycles.FiniteAmplitude.block_45`, `Collatz.FlatCycles.FiniteAmplitude.block_46`, `Collatz.FlatCycles.FiniteAmplitude.block_47`, `Collatz.FlatCycles.FiniteAmplitude.block_48`, `Collatz.FlatCycles.FiniteAmplitude.block_49`, `Collatz.FlatCycles.FiniteAmplitude.block_50`, `Collatz.FlatCycles.FiniteAmplitude.block_51`, `Collatz.FlatCycles.FiniteAmplitude.block_52`, `Collatz.FlatCycles.FiniteAmplitude.block_53`, `Collatz.FlatCycles.FiniteAmplitude.block_54`, `Collatz.FlatCycles.FiniteAmplitude.block_55`, `Collatz.FlatCycles.FiniteAmplitude.block_56`, `Collatz.FlatCycles.FiniteAmplitude.block_57`, `Collatz.FlatCycles.FiniteAmplitude.block_58`, `Collatz.FlatCycles.FiniteAmplitude.block_59`, `Collatz.FlatCycles.FiniteAmplitude.block_60`, `Collatz.FlatCycles.FiniteAmplitude.block_61`, `Collatz.FlatCycles.FiniteAmplitude.block_62`, `Collatz.FlatCycles.FiniteAmplitude.block_63`.

### GridGap.lean

Public: `Collatz.FlatCycles.PeriodPacking.ceilingGap_eq_fract_neg`, `Collatz.FlatCycles.PeriodPacking.small_gap_count`.

### UniformPeriodPacking.lean

Public: `Collatz.FlatCycles.PeriodPacking.uniform_block_little_o`, `Collatz.FlatCycles.PeriodPacking.weighted_uniform_block_little_o`, `Collatz.FlatCycles.PeriodPacking.CycleFamily.critical_uniform_block_little_o`, `Collatz.FlatCycles.PeriodPacking.CycleFamily.distinct_weighted_periods_summable`, `Collatz.FlatCycles.PeriodPacking.CycleFamily.weighted_critical_uniform_block_little_o`.

### ResidueVisits.lean

Public: `Collatz.FlatCycles.RotationCount.phaseBin_lt`, `Collatz.FlatCycles.RotationCount.rational_phaseBin`, `Collatz.FlatCycles.RotationCount.visits_le_allowed`, `Collatz.FlatCycles.RotationCount.allowed_bound_of_breaks`, `Collatz.FlatCycles.RotationCount.maxVisits_of_enclosure`, `Collatz.FlatCycles.RotationCount.allowed_eq_visits`.

### AmplitudeGroups.lean

Public: `Collatz.FlatCycles.AmplitudeGroups.excludes`.

### AmplitudeGroupCover.lean

Public: `Collatz.FlatCycles.AmplitudeGroups.checkGroups_sound`, `Collatz.FlatCycles.AmplitudeGroups.checkSlabs_sound`, `Collatz.FlatCycles.AmplitudeGroups.defect_le_headUpper`, `Collatz.FlatCycles.AmplitudeGroups.piece_excludes`, `Collatz.FlatCycles.AmplitudeGroups.checkPieces_sound`.

### AmplitudeGroupCertificates.lean

Public: `Collatz.FlatCycles.AmplitudeGroups.all_groups_checked`, `Collatz.FlatCycles.AmplitudeGroups.grouped_amplitude`.

### AmplitudeCounting.lean

Public: `Collatz.FlatCycles.OddCycle.amplitude_eta_pos`, `Collatz.FlatCycles.OddCycle.amplitude_prefix_of_visits`, `Collatz.FlatCycles.OddCycle.amplitude_unrestricted_prefix`.

### AmplitudeOctaves.lean

Public: `Collatz.FlatCycles.AmplitudeOctaves.octave_budgets`, `Collatz.FlatCycles.AmplitudeOctaves.grid_approximation`, `Collatz.FlatCycles.AmplitudeOctaves.grid_visits`, `Collatz.FlatCycles.AmplitudeOctaves.window_clock`, `Collatz.FlatCycles.AmplitudeOctaves.span_of_real`, `Collatz.FlatCycles.AmplitudeOctaves.excludes_octave`, `Collatz.FlatCycles.OddCycle.amplitude_octave_periods`.

### AmplitudeTail.lean

Public: `Collatz.FlatCycles.OddCycle.reciprocal_defect_le_ratio`, `Collatz.FlatCycles.OddCycle.salikhov_amplitude_spread`, `Collatz.FlatCycles.OddCycle.amplitude_tail_small_defect`, `Collatz.FlatCycles.OddCycle.amplitude_infinite_tail`.

Private: `Collatz.FlatCycles.OddCycle.window_lt_period`, `Collatz.FlatCycles.OddCycle.tail_window_budget`, `Collatz.FlatCycles.OddCycle.log_period_ge`.

### AmplitudeAssembly.lean

Public: `Collatz.FlatCycles.AmplitudeGroups.group_count_certificate`, `Collatz.FlatCycles.OddCycle.amplitude_below_tail`, `Collatz.FlatCycles.OddCycle.amplitude_of_effectiveSalikhov`.

### Other changed files

- `Collatz/FlatCyclesAmplitude.lean`: imports and explicit unconditional/conditional coverage boundary.
- `Collatz/FlatCycles/AmplitudePreparation.lean`: the existing logarithmic amplitude constant is now public; its proof is unchanged.
- `Collatz/FlatCycles/REPORT.md`: this report.
- `Collatz/FlatCycles/VERIFICATION.txt`: final build, axiom, toolchain, and source-scan receipts.

## Verification

### Build

`lake build Collatz.FlatCyclesAmplitude` passed with zero errors and zero warnings in the owned modules. Lean is v4.36.0 and Mathlib is pinned to v4.36.0 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). The final build imports all 66 owned Lean modules.

### Axiom audit

The temporary audit checked **1635 owned theorem declarations**, including private and generated declarations. It executed `#print axioms` for **all 1160 public theorem declarations**, including generated public helpers. Every transitive dependency lies in `{propext, Classical.choice, Quot.sound}`. The key theorem types and explicit mathematical hypotheses are printed in the receipt.

### Source and cleanup

The 66 owned Lean files contain 657 explicit source theorem declarations. The source scan found zero `sorry`, `admit`, `native_decide`, custom `axiom`, or leftover `#print axioms` commands. The temporary audit and all temporary checking files were deleted. Full command output, the reproducible audit program, the 32 changed-file paths, and source hashes are in [VERIFICATION.txt](VERIFICATION.txt).

The direct Finset/Rat certificate evaluation was stopped after excessive memory use. The executable checker now uses pure List/Nat arithmetic, a kernel-verified residue cache, and the proved 41-grid shortcut, linked to the same Valid specification by checkValidFast_sound. Four sequential batches use opaque Boolean-cons assembly receipts. Lean checking times were 25s, 15s, 15s, and 20s; peak Lean RSS was 6175.5 MiB, compared with 5494.4 MiB for a Mathlib-only import. The independent Python replays are not logical premises.
