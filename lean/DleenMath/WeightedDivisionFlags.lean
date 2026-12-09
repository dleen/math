import DleenMath.WeightedDivisionFlags.Chain
import DleenMath.WeightedDivisionFlags.Weighted
import DleenMath.WeightedDivisionFlags.FiniteLocal
import DleenMath.WeightedDivisionFlags.Path
import DleenMath.WeightedDivisionFlags.Isotropy
import DleenMath.WeightedDivisionFlags.Heisenberg
import DleenMath.WeightedDivisionFlags.LabelledGroup
import DleenMath.WeightedDivisionFlags.NativeBoundary
import DleenMath.WeightedDivisionFlags.Arithmetic
import DleenMath.WeightedDivisionFlags.PointSum
import DleenMath.WeightedDivisionFlags.Controls
import DleenMath.WeightedDivisionFlags.MaskRank

/-!
# Paper 17: Weighted Prefix Division and Consecutive Flag Telescoping

Source: `preprints/17-weighted-division-consecutive-flags/paper.tex`, December 2026.
This module deliberately records the boundary between proved finite mathematics
and the remaining arithmetic geometry. Importing it does not assert a complete
formalization of every number-field statement in the paper.

## Coverage by manuscript label

* `thm:two-disp`: `surjective_of_surjective_mod_three`, `earliest_term_dominates`
  prove finite-depth lifting even when the marks are correlated;
  `shearedImage_eq_range`, `shearedImage_card`, `two_displacement_image_card`
  prove the sheared two-displacement image count; `displacement_smith_card`
  proves the Smith-model cardinality. `local_bill` and `borderline_bill` prove
  the numerical different bounds from explicitly stated fixed-fraction and
  different inequalities. `natural_depth_arithmetic`, `natural_depth_bill`,
  `weight_gap`, `age_exponent` prove the stopping/weight arithmetic, including
  `52/81`. `division_fibre_translation` proves the additive fibre invariance.
  NOT YET PROVED: the native Tate-lattice identifications, inertia action on
  embeddings, their fixed-fraction bounds, the local different formula, or
  the Neron-model unramified carrier construction and exact mandatory support.

* `prop:budget`: `full_prefix_savings` proves the finite weighted summation;
  `displacementError_at_age`, `displacementError_le_age` prove its exact
  geometric decay; `savingsConvolution_succ`, `sum_savingsConvolution_le`,
  `increment_div_le_log`, `sum_relative_increments_le_log`,
  `logarithmic_savings_budget`, `paper_logarithmic_budget` prove the full finite
  logarithmic budget, with exact constant `243/6560`.
  `quadratic_support_log_bound` proves the logarithmic consequence of quadratic
  support growth. `comparison_point_preimage` proves the additive comparison
  identity. NOT YET PROVED: prime-support growth on an escaping trajectory,
  the infinite weighted-tail estimate, the divergent-harmonic-set contradiction,
  or the arithmetic unramified-envelope/comparison-point transfer.

* `thm:chain`: `principal_sub_auxiliary`, `flagForm_eq_edge_difference`,
  `chain_telescope`, `boundary_contraction`, `interior_contraction_vanishes`,
  `boundary_contraction_mem_span`, `boundary_rank_le_four`,
  `recover_boundary_classes` prove the complete linear algebra on genuine
  bilinear forms over every field. `mask_summation_by_parts` handles arbitrary
  scalar masks. NOT YET PROVED: identifying actual native Kummer classes with
  these state-coordinate forms, including the receiver-discriminant cube input.

* `prop:symplectic-min`: `Heisenberg.card`, `Heisenberg.exponent_three`,
  `Heisenberg.commutator_formula`, `Heisenberg.polarization_card`,
  `Heisenberg.polarization_index`, `Heisenberg.polarization_misses_centre`,
  `Heisenberg.rank_four_degrees` prove the concrete finite Heisenberg model
  and its explicit polarization of index `3^(r+1)` in order `3^(2r+1)`.
  NOT YET PROVED: the general symplectic normal form/minimum, the passage from
  arbitrary arithmetic carriers to subgroup indices, or global central twists.

* `thm:native-boundary`: `opposite_weights_disjoint`,
  `native_boundary_inertia_disjoint`, `native_boundary_central_complement`
  prove the eigenspace disjointness and a simultaneous inertia-containing
  complement. `BoundaryInvolutionInput` EXPLICITLY records the arithmetic
  eigenspace datum, without assuming disjointness or a complement.
  `boundary_recurrence_zero`, `separated_boundary_owners`, `short_carries`,
  `carry_prime_panel`, `affine_state_separation` prove the elementary boundary
  recurrence, owner separation, and fixed-panel carry arithmetic.
  NOT YET PROVED: rational branch-cycle descent, owner-open integral models,
  purity/specialization, cube-neutral trimming/gluing, native field containment,
  degree bounds for those actual subfields, and base change.

* `lem:common-iso`: `constant_area_dimension_bound`,
  `common_isotropic_dimension_bound`, `evenEmbedding_injective`,
  `even_subspace_dimension`, `even_subspace_isotropic`,
  `common_isotropic_maximum` prove the EXACT simultaneous-isotropy maximum
  `ceil((N+2)/2)`. `path_common_radical` proves the zero common radical.
  The proof works over any field, in particular `ZMod 3`.

* `thm:labelled`(1): `pathFlag_coefficients_zero` and
  `principal_coefficients_zero` prove the universal-coordinate independence
  statements. `LabelledGroup.card`, `LabelledGroup.commutator_formula`,
  `LabelledGroup.exponent_three`, `LabelledGroup.projection_isotropic`,
  `LabelledGroup.projection_card`, `LabelledGroup.faithful_index_lower_bound`,
  `LabelledGroup.normal_faithful_eq_bot`, `LabelledGroup.normal_faithful_index`,
  `LabelledGroup.evenPolarization_faithful`,
  `LabelledGroup.evenPolarization_projection`,
  `LabelledGroup.evenPolarization_index`, `LabelledGroup.evenPolarization_core`,
  `LabelledGroup.exact_labelled_minimum` prove BOTH EXACT minima and attainment
  in the explicit native finite-group MODEL. No independence of actual state
  classes over the torsion field, identification of the arithmetic native
  quotient with this model, or unrestricted number-field carrier reduction is
  silently inferred from these universal-coordinate results.

* `thm:labelled`(2): `cubicRotation_three`, `cubicRotation_trace_zero`,
  `cyclicRotate_injective`, `weighted_ordinary_orbit_injective`,
  `weighted_ordinary_orbit_card` prove the exact `3^N` orbit count for arbitrary
  nonzero weights in independent rational cubic character planes.
  NOT YET PROVED: the native points' nontorsion and trace-zero properties,
  the arithmetic character-plane decomposition, or the actual point-field
  identification with the principal compositum.

* `thm:labelled`(3): `OddPath.shifted_step`, `OddPath.three_step_growth`,
  `OddPath.firstExit_threshold_lt`, `OddPath.no_three_fourfold`,
  `OddPath.no_three_dyadic_records` prove the no-`111` assertion for every
  literal positive-clock Syracuse path. `OddPath.clock_one_closed_form`
  proves the exact clock-one formula. NOT YET PROVED: the general run/matching
  rank floor or its number-field degree consequence for arbitrary masks.

* `ex:31-83`: `seed31_exact_joins`, `seed31_cut_departures`,
  `seed31_cut_first_exits`, `seed31_cut_weights`, `prime83_at_cut719`,
  `prime83_at_cut1619`, `prime83_absent_earlier_cuts`,
  `seed31_private_prime_certificate`, `seed31_bill_at_83`,
  `seed31_bill_at_719` certify the integer path, first exits, weights, prime
  divisibility/nondivisibility, and numerical local-bill constants.
  Native admission and arithmetic ramification conclusions remain separate.

* `ex:17-flag`: `source20_clock_one`, `recordMask17_crossings`,
  `recordMask17_all_levels`, `recordMask17_first_exits`,
  `recordMask17_count`, `recordMask17_no_triple` certify the actual printed
  mask. `recordMinor17_inverse_certificate`,
  `recordMatrix17_factorization_certificate`, `recordMask17_rank` certify its
  EXACT alternating rank `16` with kernel-checked matrix identities.
  `degree_controls` certifies the exponent arithmetic for both block sizes.
  NOT YET PROVED: native admission, valuation rank `19` over the torsion field,
  the `21` interior-prime enumeration, or the smaller-block arithmetic models.

* `prop:weber-steering`: not yet formalized. No synchronized-clock realization
  or CM Weber-level containment is claimed here.

## Manuscript discrepancy certified by the kernel

The printed mask `01011010110101011` has TEN ones, not eleven.
`recordMask17_count_ne_eleven` formally refutes the printed count. The direct
crossing calculation gives exactly the same mask, and its alternating rank is
indeed sixteen. Thus its record-count-only floor would be `3^6 = 729`, rather
than `3^7 = 2187`; the stronger rank-sixteen degree prediction `3^9` is unaffected.
The source manuscript is intentionally left unchanged.
-/
