import DleenCollatz.TerminalResidueCantor.Compactification
import DleenCollatz.TerminalResidueCantor.Cell
import DleenCollatz.TerminalResidueCantor.Carrier
import DleenCollatz.TerminalResidueCantor.Shell
import DleenCollatz.TerminalResidueCantor.MarkedReserve
import DleenCollatz.TerminalResidueCantor.Convolution
import DleenCollatz.TerminalResidueCantor.Coding
import DleenCollatz.TerminalResidueCantor.CapNumerics

/-!
# Formal deductions for Paper 19: terminal residue Cantor support

Source: `preprints/19-terminal-residue-cantor-support/paper.tex` (7 December 2026).

## Kernel-checked components

* `harmonic_source_charge`: finite frozen-owner, actual-height charge.
* `safePredecessors_step_iff`, `safePredecessors_multiple_three`:
  actual ordinary Collatz safe-path bookkeeping.
* `cycle_entrance_predecessors_disjoint`, `finite_density_budget`:
  the finite disjoint-cycle-entrance argument and its density limit.
* `closed_support_nullity`: Borel comparison plus singularity implies
  nullity of the whole closed support, not merely of a carrier.
* `perfect_support`, `totallyDisconnected_of_volume_zero`:
  the corresponding topology on the line.
* `subcritical_gauge_ratio_zero`, `supercritical_gauge_ratio_infinite`:
  the logarithmic threshold `s = 1/2` in the coordinate `t = exp (-L)`.
* `subcritical_logarithmic_carrier_null`, `singular_of_critical_carrier`,
  `supercritical_no_sigmafinite_carrier`: the actual logarithmic-gauge
  consequences on either side of `1/2`.
* `positive_mass_dimH_one`, `uniform_power_modulus`:
  dimension one and the transported exponent optimization.
* `folded_transcendental_ae`, `simultaneous_genericity_transfer`:
  folded point atomlessness and common full-measure genericity sets.
* `log_gap_ratio_upper`, `gap_witness_trajectory`:
  the directed-gap decimal calculation and its 100-step integer witness.
* `finite_marked_fan_coarsening`, `safe_harmonic_reserve_from_marked_family`:
  the finite `44 r ε` coarsening and actual-height safe-shell charge.
* `harmonic_shell_Ico_limit_of_prefix_mean`:
  discrete partial summation produces the exact `[X,32X)` shell limit.
* `critical_carrier_of_ae_ball_charges`:
  Besicovitch selection constructs a measurable sigma-finite critical carrier.
* `tree_compactification`, `node_residue_injective`:
  the topological compactification from shrinking subtrees, and the unique
  finite-node code from the orbit product identity.
* `convolution_gap_identity`, `convolution_modulation_ae_derivative`,
  `convolution_modulation_nonconstant`: the wrapped kernel's actual integral
  has the gap formula, a.e. ODE and nonconstancy for a nonzero finite law with
  compact null support and positive normalization.
* `cap_boundary_upper`, `cap_tail_upper`, `table_priced_cap_upper`,
  `located_interval_scalar_bound`: exact rational/analytic scalar checks,
  including the full large-shell tail, all eight displayed enclosures and
  the located decimal `0.075168790452`.

## Explicit boundaries

`MarkedShellInput` yields the improved coefficient `3/(4 r log 32)`.
`markedShellInput_of_prefix_means` now produces its harmonic shell limits
from bounded fixed-test prefix means, with both endpoint conventions checked.
The finite marked-fan coarsening and safe harmonic enlargement are proved.
The buffered inverse construction must still produce the incidences, source
safety, fine marked reserve, conductor error census and error decay; the
arithmetic prefix means and infinite coarse-fan mean are not proved here.
`ClosedSupportInput` contains the actual law's
comparison, singularity, point atomlessness, bounded support and nonzero mass.
These hypotheses yield the full null Cantor geometry, but their arithmetic
instantiation is not asserted. `dimH_eq_one_of_subcritical_ac` proves dimension
one of every positive-mass set under subcritical Hausdorff domination.

`CellGaugeInput` replaces assumed singularity by critical-carrier and upper-gauge
inputs. The carrier is now constructed from arbitrarily small local ball
charges, including measurability and finite generalized Hausdorff bounds.
The all-scale bin census and its positive-upper-density consequence still
need arithmetic/analytic producers. `root_support_cantor_of_gauge_and_comparison` then
gives the full headline nullity, topology and dimension deduction. The folding
and countability arguments give almost sure transcendence on every cell.

The clock results prove the Jordan variation, the convolution-to-gap-formula
identity, the a.e. exponential ODE, positivity and nonconstancy of the actual
kernel integral, and the shrinking-support empty-bin limit. The signed
derivative identity and irrational-rotation positivity argument remain unported.
`ReciprocalCapCertificate` is explicitly conditional: the finite automaton's
survival counts and its path charging are not certified here. Neither (DR)
nor the avoiding-5 census is assumed globally or claimed verified.
`reciprocalCapCertificate_of_survival_and_charge` discharges the boundary and
tail fields, but does not produce the remaining fields. Thus the reciprocal
caps are NOT unconditional in this development. The located-interval scalar
and closure step are checked, conditional on the remaining orbit/census bound.

The abstract tree compactification is proved from cofinite child shrinking,
recursive subtree decomposition and diameter decay. Its Collatz tail producers,
the boundary measure construction, Borel comparison and local endpoint
estimates remain open. The valuation proof gives unique finite-node coding
once the product identity is supplied; infinite-word admissibility is unproved.

The cell CLT, marked-source landing minorant, all-scale bin census, full
boundary measure construction, exact entropy and
Burton--Juschenko spreading, quantitative digit/approximation exceptional
covers, and Paper 09's projection theorem remain outside this development.
No P02/P03 density-one suite is imported.

## Exported theorem inventory (131)

### CapNumerics (7)
* `cap_boundary_upper`
* `cap_tail_upper`
* `table_priced_cap_upper`
* `log_two_lower_precise`
* `avoiding_five_log_upper`
* `located_interval_scalar_bound`
* `located_interval_of_residue_bound`

### Carrier (4)
* `finite_gauge_of_arbitrarily_small_ball_charge`
* `gauge_carrier_of_ae_ball_charges`
* `critical_carrier_of_ae_ball_charges`
* `singular_of_ae_critical_ball_charges`

### Coding (3)
* `two_three_code_injective`
* `finiteResidueCode_injective`
* `node_residue_injective`

### Compactification (5)
* `isClosed_insert_iUnion_of_cofinite_shrinking`
* `closure_insert_iUnion_of_cofinite_shrinking`
* `path_of_not_finite_residue`
* `path_residues_tendsto`
* `tree_compactification`

### Convolution (9)
* `periodicSeams_closed`
* `periodicSeams_null`
* `rotationKernel_bounds`
* `rotationKernel_integrable`
* `convolution_modulation_positive`
* `rotationKernel_gap_identity`
* `convolution_gap_identity`
* `convolution_modulation_ae_derivative`
* `convolution_modulation_nonconstant`

### MarkedReserve (2)
* `finite_marked_fan_coarsening`
* `safe_harmonic_reserve_from_marked_family`

### Shell (5)
* `harmonic_shell_partial_summation`
* `harmonic_shell_zero_of_prefix_zero`
* `harmonic_shell_one_limit`
* `harmonic_shell_limit_of_prefix_mean`
* `harmonic_shell_Ico_limit_of_prefix_mean`

New proof-producing definitions are `markedShellInput_of_prefix_means` and
`reciprocalCapCertificate_of_survival_and_charge`; their remaining inputs
are explicit in their types.

### Cell (6)
* `cell_singular_of_gauge`
* `cell_atomless_of_gauge`
* `cell_singular_continuous_of_gauge`
* `cell_positive_mass_dimH_one`
* `cell_folded_transcendental`
* `root_support_cantor_of_gauge_and_comparison`

### Dynamics (12)
* `safePredecessors_refl`
* `safePredecessors_step_iff`
* `safePredecessors_five_two`
* `step_two_mul`
* `step_multiple_three_even`
* `predecessor_multiple_three_dyadic`
* `dyadic_mem_safePredecessors`
* `safePredecessors_multiple_three`
* `safe_sibling_step`
* `safe_sibling_unit`
* `cycle_entrance_predecessors_disjoint`
* `finite_density_budget`

### Gaps (11)
* `log_two_lower`
* `residue_increment_lt_linear`
* `log_gap_ratio_upper`
* `ordinary_increment_gap_bound`
* `residue_increment_le_seven`
* `directed_gap_bound`
* `gap_right_endpoint_not_path_limit`
* `gap_right_endpoint_finite`
* `gap_witness_trajectory`
* `unitLiftWeight_lt_half`
* `reciprocal_caps_of_certificate`

### Gauge (29)
* `criticalGauge_eq_half`
* `criticalGauge_zero`
* `logarithmicGauge_zero`
* `logarithmicGauge_exp`
* `criticalGauge_exp`
* `logarithmicGauge_div_critical`
* `subcritical_gauge_ratio_zero`
* `supercritical_gauge_ratio_infinite`
* `criticalGauge_exp_tendsto_zero`
* `power_modulus_exponent_room`
* `gaugeSmaller_of_real_littleO`
* `upperGauge_le_t_log`
* `log_inverse_tendsto_atTop`
* `upperGauge_div_power_zero`
* `upperGaugeHausdorff_ac_power`
* `gauge_measure_zero_of_finite`
* `gauge_null_countable_carrier`
* `no_large_gauge_carrier`
* `countable_exceptional_transfer`
* `countable_null_of_atomless`
* `upperGauge_div_supercritical_log_zero`
* `upperGauge_div_supercritical_log_at_zero`
* `upper_gauge_smaller_than_supercritical`
* `supercritical_no_sigmafinite_carrier`
* `subcritical_gauge_ratio_at_zero`
* `subcritical_logarithmic_gauge_smaller`
* `subcritical_logarithmic_carrier_null`
* `logarithmicHausdorff_zero_eq_volume`
* `singular_of_critical_carrier`

### Genericity (7)
* `fractional_part_fibers_countable`
* `map_atomless_of_countable_fibers`
* `folded_law_atomless`
* `transcendental_ae`
* `folded_transcendental_ae`
* `simultaneous_genericity_transfer`
* `approximation_events_eventually_avoided`

### HarmonicCharge (6)
* `finite_owner_source_charge`
* `harmonic_source_charge`
* `uniform_height_charge`
* `reciprocal_floor_of_marked_shell`
* `strict_reciprocal_floor`
* `safe_sibling_cycle_budget`

### Power (3)
* `uniform_power_modulus`
* `shifted_laws_atomless`
* `positive_mass_dimH_one`

### Shortcut (9)
* `totalVariation_sub_of_mutuallySingular`
* `shortcut_total_variation`
* `shortcut_period_mass`
* `kernel_derivative`
* `modulation_ae_derivative_of_gap_formula`
* `modulation_nonconstant_of_ae_derivative`
* `shortcut_window_width_tendsto_zero`
* `null_closed_neighborhoods`
* `empty_clock_proportion_tendsto_one`

### Support (8)
* `closed_support_nullity`
* `totallyDisconnected_of_volume_zero`
* `perfect_support`
* `nullSingletons_of_eventual_power_bound`
* `nullSingletons_of_power_modulus`
* `closed_support_cantor_geometry`
* `positive_cell_singular_continuous`
* `dimH_eq_one_of_subcritical_ac`

### Tree (5)
* `unused_sibling_charge`
* `finite_path_charge`
* `finite_path_diameter_budget`
* `infinite_path_diameter_budget`
* `safe_sibling_cycle_budget_from_density`
-/
