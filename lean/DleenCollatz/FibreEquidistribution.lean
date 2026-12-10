import DleenCollatz.FibreEquidistribution.Constants
import DleenCollatz.FibreEquidistribution.Words
import DleenCollatz.FibreEquidistribution.FiniteDiscrepancy
import DleenCollatz.FibreEquidistribution.Fibres
import DleenCollatz.FibreEquidistribution.Ternary
import DleenCollatz.FibreEquidistribution.Progressions
import DleenCollatz.FibreEquidistribution.DyadicPrefix
import DleenCollatz.FibreEquidistribution.Witnesses
import DleenCollatz.FibreEquidistribution.ShortcutPairBridge
import DleenCollatz.FibreEquidistribution.Excursions
import DleenCollatz.FibreEquidistribution.ThinTransfers

/-!
# Paper 24: Collatz fibre equidistribution, primes and excursions

This is a **partial** formalization of the supplied paper. The statements below
are proved for actual shortcut dynamics or for the finite arrays explicitly
appearing in their hypotheses. In particular, this entry point does not claim
to prove either headline fibre equidistribution theorem in full.

## Coverage and mathematical boundaries

* `Words` reuses `FirstReturn`'s actual parity coding and proves numerator
  injectivity, distinct quotient values in a type, the inverse-fibre identity
  (including the signed version), prefix height separation and visit transfer.
* `Fibres` defines the actual word-weighted `discrepancy k q`, verifies that
  each nonempty quotient law is normalized, and proves its elementary bounds.
* `Constants` proves exact prime-scale and ternary-scale balancing, the
  if-and-only-if two-core room condition, the early cap condition, and rational
  decimal enclosures for all six displayed exponents. The log 2 and log 3
  enclosures are derived from Mathlib's logarithm series, without oracle input.
* `FiniteDiscrepancy` proves the finite variance and centered-test arguments,
  the sieve mean inequality **given** the stated squared-energy and discard
  estimates, Markov exception counting and normalization. The interval-count
  theorem consumes its displayed arithmetic decomposition; that decomposition
  for the actual source/landing intervals is not proved here.
* `Ternary` (namespace `Digits`) proves the exact convolution factor 1/2,
  posterior convexity with zero-mass rows, finite conditional convolution with
  known carry permutations, the actual integer digit-addition carry identity,
  the spacer generating function and atom bound, ordered spacer averaging and
  the deduction of a word bound from per-digit loss bounds. The finite
  chi-square proofs are adapted from the companion repository's
  `N03TernaryChiSquare.lean`.
* `Excursions` proves the actual scheduled finite excursion and basin maximum
  inequalities given a cylinder and depth, the root-node suffix transfer,
  finite cylinder-count summation, and the symbolic fair-walk Ville bound.
  Its `maximum` is proved to dominate every iterate on starts visiting 1.
* `Progressions` proves the exact dyadic residue counting error, the
  progression failure bound from `BalancedAbsorptionInput`, and the strict
  equivalence of the polynomial threshold with `B0 * sqrt(log 3 / E) < h`.
* `ShortcutPairBridge` constructs `balancedAbsorptionInput_proved` from P07's
  exact residue count and uniform binary survival bound. It exports the
  progression failure and event bounds and both finite basin witness criteria
  with the absorption input discharged.
* `DyadicPrefix` proves `T^d(r) < 3^J` for `r < 2^d` using the negative
  integer lift of the **positive** map, the exact even-to-odd progression
  reduction, and the reduced-modulus bound `A' <= A^(log_2 3)`.
* `Witnesses` proves event transfer for every preserved-coordinate event and
  produces actual Collatz basin representatives from filled-interval density
  margins, including after dyadic prefix reduction.
* `ThinTransfers` proves the variance/L1 moment argument with varying finite
  sample spaces from `CorrelationMomentInput`, finite second-moment event
  domination, and optimization of the prime comparison to the cube-root
  bound, including reference masses zero and one.

## Remaining obligations

The real carry moment bound, application of the additive Fourier large sieve
and prime number theorem to the actual word fibres, the digit entropy budget,
the two-core identification with the actual conditional word laws, and the
endpoint-layer asymptotics remain unformalized. Consequently neither the
prime-modulus theorem nor the strict/endpoint ternary fibre theorem is claimed.

The P01 basin density and P19 fixed-node densities are not instantiated here.
The cylinder-count asymptotics needed for every-octave existence and scheduled
counts, the tilted CLT lower crossing count, and the affine-error and lattice
counting steps in the actual early-window upper count remain unformalized.

The global `O_E(A^(1+E))` witness bound still requires combining uniform basin
density and the asymptotic floor/ceiling schedules with the finite witness
criteria.

The Evans, Brun--Titchmarsh, PNT and RH short-interval results have not been
instantiated for prime/semiprime samples. `CorrelationMomentInput` records their
normalized moment obligations. The Brownian thick-source law, whole-clock
translation and initial-window control, and portmanteau transfer to actual
thin sources remain unformalized. The scalar cube-root comparison is not by
itself a prime closed-set theorem or a prime/semiprime weak-limit theorem.

## Complete public theorem inventory

All names except those in `Ternary` have prefix
`Collatz.FibreEquidistribution`; names in `Ternary` additionally have `.Digits`.
Definitions, structures, abbreviations and private helper lemmas are omitted
from this inventory.

### Constants

`log_two_bounds`, `log_three_bounds`, `L₃_bounds`, `L₃_pos`, `L₃_gt_one`, `L₃_lt_two`, `κ_pos`, `a_pos`, `a_lt_one`, `bStar_pos`, `bStar_lt_a`, `θ_pos`, `ρStar_pos`, `exponent_balance`, `prime_scale_iff`, `ternary_scale_iff`, `exists_ternary_depth`, `core_identities`, `two_block_room_iff`, `endpoint_count_identity`, `endpoint_excursion_identity`, `early_cap_iff`, `square_ratio_strictMono`, `fraction_strictMono`, `positive_mul_bounds`, `a_bounds`, `bStar_bounds`, `rStar_bounds`, `θ_bounds`, `ρStar_bounds`, `excursion_exponent_bounds`, `δCritical_bounds`, `countExponent_bounds`, `θ_log_formula`.

### DyadicPrefix

`integerShortcut_neg`, `integerShortcut_iterate_neg`, `integer_affine_of_dvd`, `dyadic_intercept_lt`, `dyadic_prefix_lift`, `progression_prefix_reduction`, `oddCount_le_length`, `two_rpow_L₃`, `reduced_modulus_bound`.

### Excursions

`Δ_pos`, `geometric_threshold`, `scheduled_excursion`, `scheduled_excursion_and_visit`, `affine_growth_lower`, `crossingMass_le`, `crossingMass_nonneg`, `early_symbolic_upper`, `forced_cylinder_count_lower`, `orbit_one_or_two`, `basin_orbit_bdd`, `iterate_le_maximum`, `scheduled_basin_maximum`.

### Fibres

`word_count`, `own_type_nonempty`, `quotientLaw_nonneg`, `quotientLaw_sum`, `uniformResidue_sum`, `l1_le_two`, `discrepancy_nonneg`, `discrepancy_le_two`, `discrepancy_one`, `quotient_injOn_fibre`, `invariant_iff_landing`.

### FiniteDiscrepancy

`l1_nonneg`, `centered_test_bound`, `test_le_tv`, `l1_sq_le_card_variance`, `l1_mixture_le`, `sum_le_sqrt_energy`, `sieve_mean_bound`, `exceptional_count`, `interval_count_comparison`, `interval_count_normalized`, `sample_size_correction`.

### Progressions

`residue_count_blocks`, `progression_residue_count`, `progression_residue_probability`, `progression_failure_bound`, `polynomial_threshold_iff`.

### ShortcutPairBridge

`progression_failure_bound_unconditional`, `progression_event_difference_unconditional`, `exists_basin_of_filled_density_unconditional`, `basin_witness_of_prefix_density_unconditional`.

### Ternary

`uniform_isProbability`, `chiSquare_uniform`, `chiSquare_nonneg`, `chiSquare_eq_three_mul_sum_sq_sub_one`, `sum_convolution`, `convolution_nonneg`, `convolution_isProbability`, `chiSquare_convolution`, `chiSquare_permute`, `chiSquare_le_two`, `mixture_isProbability`, `sq_mixture_sub_le`, `chiSquare_mixture_le`, `rowMass_nonneg`, `posterior_eq_uniform_of_rowMass_zero`, `mass_eq_zero_of_rowMass_zero`, `posterior_loss_zero`, `posterior_isProbability`, `rowMass_mul_chiSquare_posterior_le`, `posterior_average_le`, `finite_conditional_convolution_le`, `digit_add`, `spacer_generating_function`, `spacer_atom_bound`, `spacerMass_nonneg`, `spacer_average_le`, `ordered_two_spacer_bound`, `discrepancy_of_digit_losses`.

### ThinTransfers

`weighted_variance_identity`, `weightedL1_sq_le_variance`, `event_domination_of_second_moment`, `correlation_L1_limit`, `abs_sub_one_identity`, `prime_cube_root_bound`, `restricted_constant_identity`.

### Witnesses

`visits_one_iff_step`, `visits_one_iff_iterate`, `event_count_difference`, `progression_event_difference`, `exists_basin_of_filled_density`, `basin_witness_of_prefix_density`.

### Words

`parityWord_length`, `actual_affine`, `numerator_lt`, `quotient_lt`, `quotient_remainder`, `numerator_injective`, `quotient_injective_on_type`, `word_landing_injective`, `inverse_fibre`, `signed_inverse_fibre`, `prefix_height_lower`, `visits_iff_landing`, `visits_iff_landing_of_height`, `all_odd_endpoint`, `all_odd_growth`.

-/
