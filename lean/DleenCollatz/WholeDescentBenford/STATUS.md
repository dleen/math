# Paper 23 Lean formalization status

This is a partial formalization. The unconditional whole-descent valuation and joint equidistribution theorems, and the sharp matched-base theorem for all three maps, are not yet fully proved. The base-three shortcut discrepancy rate `O(N^(-1/11) (log N)^2)` is now unconditional on positive distinct segments, uniformly in the starting value.

Entry point: `Collatz.WholeDescentBenford`. All declarations below are in namespace `Collatz.WholeDescentBenford`.

## Coverage and remaining hypotheses

| Paper result | Formalized result | Remaining work |
| --- | --- | --- |
| First attained minimum, oddness, distinctness | `minimum_attained`, `minimum_odd`, `orbit_injOn_before_minimum` | None for these statements. No Collatz convergence assumption. |
| Common shortcut/Syracuse minimum; sample convention | `minimum_oddPart`, `syracuse_stop_hits_minimum`, `syracuseStop_eq_oddCount`, `valuationAverage_dyadic`, `segmentSum_add` | The full explicit valuation-sum clock identity is not proved. Forward blocks are evaluated at their starting states and may cross the cut. |
| Unified stopped-window proposition | `first_passage_split`, `geometric_anchor_budget`, `stopped_window_bound`, `stopped_window_transfer`, `StoppedWindowEstimates.vanishes` | Transfer is proved from explicit global exceptional-event and finite-budget controls. Constructing the anchor grid, deriving those controls from fresh landing/source estimates, the inverse-power anchor budget, and odd-octave/halving-to-natural-density passage remain open. Thus this is a reduction, not the paper proposition verbatim from its original four hypotheses. |
| Whole-descent valuation-block ergodicity | Positive `Geom(1/2)` product probability space, exact singleton masses, real square-integrable block tests, `valuation_centering_identity`, `valuation_ergodicity_of_window_estimates`, `valuation_bottom_bound` | Construct the actual probabilistic coupling and per-residue Doob bounds, then the stopped-window estimates; prove negligible empty samples/sample-size divergence. `valuation_ergodicity_of_centered_controls` is also available as a weaker conditional consumer. No unconditional ergodic theorem is asserted. |
| Joint mantissa/parity equidistribution, every real base greater than one | Actual marked Fourier coefficients and empirical masses; `joint_law_of_marked_fourier`, `jointLaw_iff_discrepancy`; literal interval-supremum discrepancy | `MarkedFourierInput` now has only word-mass and marked-mode convergence fields. Weighted ET is proved with absolute constant 12 by `marked_weighted_erdos_turan`, including empty samples and empty word restrictions. Deriving the two convergence fields from coupling, nonresonance, martingales, and stopped-window transfer remains open. |
| Benford/parity/residue marginals | `JointLaw.benford`, `JointLaw.parity`, `JointLaw.residue` | Depend on the underlying `JointLaw`. Benford discrepancy is read as zero on empty samples. |
| Fixed progressions/cylinders/nonempty intersections | `relative_density_transfer`, `progression_transfer`, `parity_cylinder_transfer`, `progression_cylinder_transfer`, `JointLaw.progression`, `JointLaw.cylinder`, `JointLaw.progression_cylinder` | Only the underlying natural-density convergence remains a hypothesis. Cylinder/residue equivalence and the lcm intersection argument are proved. |
| Deterministic matched-base discrepancy | Exact matched logarithmic increments for shortcut/base 3, ordinary/base 6, Syracuse/base 2; shortcut lift, Syracuse product identity, reciprocal correction bound; `shortcut_discrepancy_cutoff`, `shortcut_discrepancy_rate`, `shortcut_discrepancy_sup_rate`, `shortcut_descent_discrepancy_rate`; generic `perturbed_discrepancy_cutoff`, `discrepancy_rate_of_exponent`; retained sharp conditional reductions | The full reciprocal-packing, variation, Weyl/geometric, Abel, signed-small-divisor spacing/summation, weighted-ET, integer-cutoff, and optimization chain is assembled for shortcut/base 3. `shortcut_discrepancy_sup_rate` controls the literal interval supremum at `N^(-1/11) (log N)^2`, using the checked in-tree exponent ten. `shortcut_descent_discrepancy_rate` supplies distinctness automatically at the first minimum. The quantitative ordinary/base-6 and Syracuse/base-2 rotation adapters remain unassembled. `Rhin7616Input` is unchanged, with no assumed global inhabitant; the sharp 7.616 result still needs that stronger linear-form input and its adapter. |
| Ternary log-floor identity and cycle corollary | `logFloor_eq_natLog`, `log_step_balance`, `log_floor_identity`, `cycle_oddCount_eq_leadingOneCount` | Fully proved for positive starts, including length zero and arbitrary cycles. |
| Primes/semiprimes/squarefree semiprimes | Actual integer-octave finite uniform sources; `ThinDistributionInput`, `translated_vanishes`, `thin_source_transfer`, `JointLaw.thin`, `valuation_thin`, common-tail comparison bounds | Sieve/translation domination is an explicit all-event structured hypothesis; coupled-observable stability is separately required. Constructing the couplings, balanced absorption, unbounded discarded-block bounds, and restoring exceptional source subclasses remain open. The natural-density laws are also conditional as described above. |
| Window coupling with lookahead and interlaced maximal inequality | Exact orbit/product and segment identities; coupled-block lookahead; residue partition/counts; interlaced maximal second-moment assembly | `coupled_valuation_blocks` and `coupled_valuation_sum` prove exact lookahead agreement. `interlaced_sum_partition`, `interlaced_counts`, and `interlaced_prefix_sq_bound` prove the pathwise assembly. `interlaced_maximal_second_moment` gives the literal finite-maximum bound `4 j H σ²` from explicit per-class maximal/Doob bounds and integrability. Constructing the probabilistic coupling and proving those per-class martingale/Doob hypotheses remain open. |

## New coverage in this pass

- Ported the four self-contained companion files `EmpiricalCDF`, `Fejer`, `EmpiricalFourier`, and `ErdosTuran` into namespace `Collatz.WholeDescentBenford.ET`. They import only Mathlib and other files in this directory; there is no companion-repository dependency at build time.
- Proved finite-restriction weighted ET with constant 12 and removed the ET field, arbitrary constant field, and constant-positivity field from `MarkedFourierInput`. The constant is now a derived definition; only the two genuinely unresolved convergence inputs remain.
- Proved reciprocal packing by cardinality and logarithmic correction variation. The packing bound uses all distinct positive states, giving `1 + log N`; it does not assert the paper's sharper odd-only numerical constant.
- Proved character variation, the nearest-integer Weyl bound, Abel summation, perturbed-rotation sums, signed small-divisor spacing, harmonic small-divisor summation, and lossless integer-to-real cutoff passage.
- Adapted `rhinExplicit10_unitLcm_pow_two` to all nonzero first coefficients by doubling the pair. This proves a base-three rotation lower bound and small-divisor sum with exponent ten; it does not prove exponent 7.616.
- Assembled the actual shortcut logarithmic lift and distinct-state variation into an unconditional finite-cutoff estimate, a uniform interval rate, the literal supremum rate, and the first-minimum corollary. Constants are uniform in the starting value. The rate is valid for `N ≥ 2`; the empty-sample discrepancy convention is defined separately as zero.
- Proved the coupled-prefix block/sum dictionary and the residue-class/interlaced second-moment assembly, including the actual finite maximum. Per-class martingale/Doob estimates and their integrability inputs remain explicit.

## Verification

- Lean `v4.36.0`; Mathlib `v4.36.0` (the existing workspace pins were not edited).
- `lake build Collatz.WholeDescentBenford`: **passed**, `Build completed successfully (18351 jobs).` This is the dependency count for the named target, not a global build.
- Owned-source build warnings: **0**; errors: **0**. Lake replayed **2 pre-existing dependency warnings** in `Collatz/RhinExplicit/LcmThree.lean` (`if_true` / `if_false` deprecations), outside the owned scope; that file was not edited.
- A temporary `#print axioms` audit checked **all 222 public source theorems**. Source-to-environment name coverage was checked explicitly; their supporting declarations are audited transitively.
- Axiom union: **{propext, Classical.choice, Quot.sound}**, with no other axioms. Final audit warnings/errors: **0**.
- Comment-stripped token audit across **24 owned Lean source files**: **0** `sorry`, **0** `admit`, **0** custom `axiom`, **0** `native_decide`.
- The temporary name-enumeration, probe, and `#print axioms` sources and logs were deleted after verification. No temporary audit imports remain.
- An initial name-enumeration attempt encountered a transient missing `.olean` while the entry point was rebuilding; it was rerun after the completed build. An expanded audit of 480 declarations also found the same axiom union, but direct references to generated auxiliary names triggered Lean's auxiliary-reference linter. The final warning-free audit names the 222 public source theorems directly. The final build and axiom audit were serialized.
- A bounded code-simplify pass removed the optimization module's unnecessary dependency on the orbit/analytic chain; its generic proof imports Mathlib directly. No validation or theorem hypothesis was hidden or weakened.
- Only the owned entry point and its subdirectory were edited; no preprint, aggregate/audit module, repository metadata, or other worker's source file was changed.

## Exact public theorem inventory

There are **222 public source theorems** in **24 Lean source files** including the root, of which **102 are new in this pass** (56 ported ET-chain theorems and 46 new adapter/analytic/prefix theorems).

The inventory includes elementary supporting lemmas, ported theorems, and conditional reductions. It does not count paper claims or assert that all main theorems are proved.

### `Analytic.lean` (new this pass)

- `separated_reciprocal_sum`
- `distinct_reciprocal_packing`
- `distinct_reciprocal_log_bound`
- `distinct_logCorrection_sum`
- `geometric_sum_bound`
- `abel_sum_bound`
- `integer_cutoff`
- `small_divisor_spacing`
- `small_divisor_sum`
- `real_cutoff_of_integer`

### `CharacterBounds.lean` (new this pass)

- `character_eq_fourier`
- `norm_character`
- `character_add`
- `character_int`
- `character_fract`
- `character_nat_mul`
- `character_variation`
- `character_chord_lower`
- `weyl_sum_bound`
- `perturbed_rotation_sum_bound`

### `Corollaries.lean`

- `JointLaw.progression`
- `JointLaw.cylinder`
- `JointLaw.progression_cylinder`
- `valuation_relative`
- `valuation_thin`

### `Deterministic.lean` (new this pass)

- `perturbed_discrepancy_cutoff`
- `shortcut_correction_variation`
- `rotationDistance_neg`
- `shortcut_discrepancy_cutoff`
- `finiteIntervalError_le_one`
- `shortcut_discrepancy_rate`
- `finiteDiscrepancy_le`
- `shortcut_discrepancy_sup_rate`
- `shortcut_descent_discrepancy_rate`

### `Diophantine.lean` (new this pass)

- `linear_form_ten`
- `rotationTenConstant_pos`
- `rotationTenConstant_ge_one`
- `rotation_ten_lower`
- `rotation_ten_small_divisors`

### `Discrepancy.lean`

- `jointMass_bounds`
- `fairMass_bounds`
- `jointErrors_nonempty`
- `jointErrors_le_one`
- `jointErrors_bounded`
- `jointDiscrepancy_nonneg`
- `jointDiscrepancy_le_one`
- `jointDiscrepancy_bad_iff`
- `jointLaw_iff_discrepancy`
- `JointLaw.relative`
- `JointLaw.thin`

### `EmpiricalCDF.lean` (new this pass)

- `ET.ndUnitRep_mem_Ico`
- `ET.ndUnitRep_coe`
- `ET.ndWeakEmpiricalCDF_eq_strict_add_atomMass`
- `ET.ndCenteredWeakEmpiricalError_eq_strict_add_atomMass`
- `ET.ndCenteredStrictEmpiricalError_le_weak`
- `ET.ndCenteredStrictEmpiricalError_ae_eq_weak`
- `ET.intervalIntegrable_ndCenteredStrictEmpiricalError`
- `ET.intervalIntegral_ndStrictEmpiricalCDF`
- `ET.intervalIntegral_ndWeakEmpiricalCDF`
- `ET.intervalIntegral_ndStrictEmpiricalError`
- `ET.intervalIntegral_ndWeakEmpiricalError`
- `ET.intervalIntegral_ndCenteredStrictEmpiricalError`
- `ET.intervalIntegral_ndCenteredWeakEmpiricalError`
- `ET.ndStrictEmpiricalCDF_zero`
- `ET.ndStrictEmpiricalCDF_one`
- `ET.ndWeakEmpiricalCDF_one`
- `ET.ndCenteredStrictEmpiricalError_zero_eq_one`
- `ET.ndCenteredWeakEmpiricalError_one_eq_strict_zero`
- `ET.ndStrictEmpiricalError_eq_centered_sub_zero`
- `ET.ndCenteredStrictEmpiricalError_eq_sawtoothAverage`
- `ET.ndCenteredWeakEmpiricalError_eq_sawtoothAverage`
- `ET.abs_ndCenteredStrictEmpiricalError_le_half`
- `ET.abs_ndCenteredWeakEmpiricalError_le_half`
- `ET.ndEmpiricalNodes_subset_Icc`
- `ET.ndEmpiricalAmplitude_nonneg`
- `ET.ndEmpiricalAmplitude_le_half`
- `ET.abs_ndCenteredStrictEmpiricalError_le_amplitude`
- `ET.abs_ndCenteredWeakEmpiricalError_le_amplitude`
- `ET.exists_ndEmpirical_extremal`

### `EmpiricalFourier.lean` (new this pass)

- `ET.ndPeriodicStrictEmpiricalError_periodic`
- `ET.ndPeriodicStrictEmpiricalError_eq_centeredStrict`
- `ET.intervalIntegrable_ndPeriodicStrictEmpiricalError`
- `ET.intervalIntegral_ndPeriodicStrictEmpiricalError`
- `ET.abs_ndPeriodicStrictEmpiricalError_le_amplitude`
- `ET.ndCenteredWeakEmpiricalError_sub_le_periodic_add`
- `ET.neg_centeredStrict_sub_le_neg_periodic_sub`
- `ET.ndCircleChar_ndUnitRep`
- `ET.fourierCoeffOn_ndCenteredStrictEmpiricalError_zero`
- `ET.fourierCoeffOn_ndCenteredStrictEmpiricalError_of_ne_zero`
- `ET.fourierCoeffOn_ndPeriodicStrictEmpiricalError_eq`
- `ET.fourierCoeffOn_ndPeriodicStrictEmpiricalError_of_ne_zero`
- `ET.fourierCoeffOn_ndPeriodicStrictEmpiricalError_zero`
- `ET.norm_fourierCoeffOn_ndCenteredStrictEmpiricalError_neg_nat`
- `ET.norm_fourierCoeffOn_ndPeriodicStrictEmpiricalError_neg_nat`

### `ErdosTuran.lean` (new this pass)

- `ET.ndEmpiricalAmplitude_le_erdosTuran`
- `ET.abs_ndStrictEmpiricalError_le_erdosTuran_sharp`
- `ET.abs_ndStrictEmpiricalError_le_erdosTuran`

### `Fejer.lean` (new this pass)

- `ET.ndFejerKernel_nonneg`
- `ET.ndFejerKernel_periodic`
- `ET.ndFejerKernel_even`
- `ET.ndFejerKernel_eq_triangularCos`
- `ET.intervalIntegral_ndFejerKernel`
- `ET.intervalIntegral_zero_half_ndFejerKernel`
- `ET.ndFejerKernel_eq_sin_sq_div`
- `ET.ndFejerKernel_le_inv_four_mul_sq`
- `ET.intervalIntegral_ndFejerKernel_tail_le`

### `Floor.lean`

- `logFloor_eq_natLog`
- `log_step_balance`
- `log_floor_identity`
- `cycle_oddCount_eq_leadingOneCount`

### `Fourier.lean`

- `wordMass_bounds`
- `marked_weighted_erdos_turan` (new this pass)
- `MarkedFourierInput.C_nonneg` (new this pass)
- `fourierEnvelope_nonneg`
- `fourierEnvelope_vanishes`
- `joint_error_le_fourierEnvelope`
- `joint_law_of_marked_fourier`

### `Matched.lean`

- `logb_three_mul_add_one`
- `shortcut_log_increment`
- `shortcut_matched_rotation`
- `ordinary_matched_increment`
- `syracuse_log_increment`
- `syracuse_matched_increment`
- `syracuse_log_product`
- `logCorrection_bounds`
- `rotation_lift_sum`
- `discrepancy_exponent_identity`
- `discrepancy_from_fourier_bounds`
- `discrepancy_rate_of_real_cutoff`
- `discrepancy_isBigO_of_real_cutoff`

### `Optimization.lean` (new this pass)

- `discrepancy_rate_of_exponent`

### `Orbit.lean`

- `orbit_zero`
- `orbit_succ`
- `orbit_add`
- `shortcut_pos`
- `orbit_pos`
- `minimum_attained`
- `minimum_le`
- `orbit_stop`
- `ne_minimum_before_stop`
- `minimum_pos`
- `minimum_odd`
- `orbit_injOn_before_minimum`

### `Prefix.lean` (new this pass)

- `coupled_valuation_blocks`
- `coupled_valuation_sum`
- `interlaced_sum_partition`
- `interlaced_counts`
- `interlaced_prefix_sq_bound`
- `interlaced_second_moment`
- `interlaced_maximal_second_moment`

### `Relative.lean`

- `restrictedNaturalSource_mass`
- `relative_density_transfer`
- `progression_transfer`
- `parity_cylinder_eq_progression`
- `parity_cylinder_transfer`
- `progression_intersection`
- `progression_cylinder_transfer`

### `Statistics.lean`

- `jointMass_empty`
- `sum_jointMass`
- `jointMass_full_interval`
- `fairMass_sum`
- `JointLaw.parity`
- `interval_error_le_sum`
- `JointLaw.benford`
- `residue_frequency_eq_word`
- `JointLaw.residue`

### `Syracuse.lean`

- `oddPart_factorization`
- `oddPart_pos`
- `oddPart_odd`
- `oddPart_of_odd`
- `oddPart_dyadic`
- `oddPart_two_mul`
- `syracuse_eq_oddPart`
- `oddPart_shortcut_even`
- `oddPart_shortcut_odd`
- `syracuse_at_oddCount`
- `orbit_dyadic`
- `orbit_oddPart`
- `syracuse_exponent_pos`
- `orbit_syracuse`
- `syracuse_iterate_pos_odd`
- `syracuse_iterate_reachable`
- `minimum_mono_orbit`
- `minimum_oddPart`
- `syracuse_stop_hits_minimum`
- `syracuse_before_stop`
- `exists_odd_start_of_lt_count`
- `syracuseStop_eq_oddCount`
- `minimum_dyadic`
- `syracuseStop_dyadic`
- `valuationAt_pos`
- `valuationAverage_dyadic`

### `Thin.lean`

- `translated_vanishes`
- `thin_source_transfer`
- `stability_of_good_event`
- `common_tail_sum_bound`
- `common_tail_average_bound`

### `Transfer.lean`

- `uniformSource_mass`
- `naturalSource_mass`
- `convergesInDensity_iff`
- `Source.mass_finite_union_le`
- `Vanishes.mono`
- `Vanishes.add`
- `Vanishes.const_mul`
- `Vanishes.finset_sum`
- `stopped_window_bound`
- `stopped_window_transfer_of_controls`
- `stopped_window_transfer`
- `StoppedWindowEstimates.vanishes`
- `segmentSum_add`
- `first_passage_split`
- `anchor_constants`
- `geometric_anchor_budget`

### `Valuation.lean`

- `positiveGeometric_singleton_succ`
- `positiveGeometric_singleton_zero`
- `valuation_centering_identity`
- `valuation_ergodicity_of_centered_controls`
- `valuation_ergodicity_of_window_estimates`
- `finite_bottom_bound`
- `valuation_bottom_bound`

### `WeightedET.lean` (new this pass)

- `finite_erdos_turan`
- `weighted_erdos_turan`

## Files changed in this pass

- `Collatz/WholeDescentBenford.lean`
- `Collatz/WholeDescentBenford/STATUS.md`
- `Collatz/WholeDescentBenford/Fourier.lean`
- `Collatz/WholeDescentBenford/Matched.lean` (coverage docstring only)
- `Collatz/WholeDescentBenford/Analytic.lean` (new)
- `Collatz/WholeDescentBenford/CharacterBounds.lean` (new)
- `Collatz/WholeDescentBenford/Deterministic.lean` (new)
- `Collatz/WholeDescentBenford/Diophantine.lean` (new)
- `Collatz/WholeDescentBenford/EmpiricalCDF.lean` (new)
- `Collatz/WholeDescentBenford/EmpiricalFourier.lean` (new)
- `Collatz/WholeDescentBenford/ErdosTuran.lean` (new)
- `Collatz/WholeDescentBenford/Fejer.lean` (new)
- `Collatz/WholeDescentBenford/Optimization.lean` (new)
- `Collatz/WholeDescentBenford/Prefix.lean` (new)
- `Collatz/WholeDescentBenford/WeightedET.lean` (new)
