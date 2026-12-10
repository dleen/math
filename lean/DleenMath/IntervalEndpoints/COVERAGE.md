# Paper 18 formalization coverage

**Status: incomplete. The original request to formalize all non-Subspace-Theorem results has not been achieved.**

The earlier verification covered 266 public source theorems, 1,317 private finite row checks and six private helper theorems, with 2,018 compiled declarations in that audit. The current entry point includes the additional modules listed under the newlinux verification below.

The full balanced-prefix proposition in base 4/3 is complete. The 5/2 transfer bounds are proved for all 405 and 10,125 states with constants 536 and 124, using positive subeigenvector certificates. Their normalized transfer bound has the factor 2^288. Finite balanced mechanical representations and the entire small-numerator balanced-carry exclusion q<P<q^2 are also proved.

The collision identification gap is now closed. The genuine sample space is two independently labelled groups of eight words, with cardinality |F|^16. Its congruence-collision count for the full sparse family equals M^b 1 at state 2. The continuous integral on [0,1] equals the exact-collision probability; the literal base-five grid average equals the congruence-collision probability. The K-zero padding injection proves the filling lower bound for every attainable boundary law, and therefore proves its moment estimates with the constants 536/124 and factor 2^288. These probabilities sample words uniformly from a finite admissible family; they do not assert a distribution theorem for bounded integer starts.

**The previous follow-up established the signed repeat, periodic Morse, finite graph, and quadratic support-gap components.** The two-gap quadratic discriminant lemma is now complete. The signed height/exclusion step from 71/100 repetition witnesses, Morse product/paired-value identities, Morse sign periodicity criterion, eventually-plus rational-start branch, and finite Mahler graph/primitive identity are proved. The general two-return transfer/towers, closed-arc endpoints, sharp E>=1 conclusion, full Sturmian/AP gap theorems, full Morse dichotomy/certificate, odd-count theorem, and final beyond-horizon counting theorem remain unfinished. For the explicit counting theorem, the remaining steps include separated sampling, the dyadic-end estimate, phase approximations, block-factorization and placement, and the final Fourier/arc assembly. No new unproved global mathematical input was introduced. The moving-start theorem is now unconditional: `SparseCongruenceInput` is proved from the Subspace Theorem (`SparseCongruenceUnconditional.lean`).

All source files for this paper were read: `preprints/18-exact-interval-endpoints-near-repetitions/paper.tex` (2775 lines; the only `.tex` file in the directory). No preprint was edited.

## Every named manuscript result

| Label | Title | Source line | Coverage |
|---|---|---:|---|
| `lem:sparse` | Finite sparse congruence | 62 | COMPLETE (manuscript hypotheses `(p,q)=1`, `p>q≥2`): `sparseCongruenceInput_unconditional` in `SparseCongruenceUnconditional.lean`, from the integer-vector `S`-adic Subspace Theorem `SubspaceBilu.integer_subspace_theorem` (derived from the proved `rawSchmidtSubspaceTheorem ℚ`). |
| `thm:moving` | Moving-start $D$-mismatch theorem | 103 | COMPLETE, UNCONDITIONAL: `moving_start_unconditional`, with exactly the logarithmic threshold. The conditional assembly `moving_start_of_sparse` is discharged by `sparseCongruenceInput_unconditional`. |
| `cor:changes` | Carry changes | 118 | PARTIAL: `eventually_many_local_changes_unconditional` proves the local-window consequence unconditionally; the ratio-to-logarithm limit is not proved. |
| `cor:gy` | All translates of the Gao--Yip count | 127 | NOT FORMALIZED. |
| `lem:rotation` | A shift of a rotation word | 146 | The lower and upper discrepancy bounds are proved for successive approximant data given by positive denominators, unimodularity and opposite-signed errors. The link from the continued-fraction API to those data is open. |
| `thm:endpoints` | Exact closed-arc endpoints | 153 | PARTIAL: bounded-carry shadow, aperiodicity, finite balanced mechanical representations and small-numerator balanced-carry exclusion are proved. Neither complete closed-arc endpoint assertion is proved. |
| `cor:radical-endpoint` | Radicals of rational bases | 176 | NOT FORMALIZED. |
| `thm:fast` | Fast approach | 210 | PARTIAL: its finite balanced mechanical representation is proved. The fast-approach theorem is not formalized. |
| `lem:two-return-label-series` | The series of a marked label | 275 | NOT FORMALIZED; neither transcendence assertion is proved. |
| `lem:two-return-transfer` | Finite-prefix transfer | 338 | NOT FORMALIZED. The preceding finite tile telescope and its real absolute-value bound are proved. |
| `prop:equaltiles` | Two comparable tiles, including equal lengths | 484 | NOT FORMALIZED. In particular there is no general two-tile exclusion in this development. |
| `lem:two-return-towers` | Two return towers | 532 | NOT FORMALIZED. |
| `thm:two-return-sturmian` | Exclusion of Sturmian carries for starting states of either sign | 600 | PARTIAL: `small_base_balanced_carries_excluded` excludes every fixed coding of an infinite balanced binary carry word for q<P<q^2, for either sign of the shadow. The general numerator range, finite-prefix transfer and rotation towers remain unformalized. |
| `thm:canonical-shift-errors` | One disagreement and a bounded number of disagreements | 648 | PARTIAL: E=0, the parity envelope, exact clean-stretch powers, isolated-error two-target divisibilities and both geometric difference bounds are proved. The appendix two-target asymptotic estimate and the sharp E>=1 conclusion remain unformalized. |
| `prop:four-thirds-balanced` | Repeated factors and balanced prefixes | 712 | COMPLETE: `canonical_repeated_factor_bound` proves the first assertion; `four_thirds_balanced_height_main`, `four_thirds_balanced_height` and `four_thirds_balanced_height_large` prove every height bound, including s>=8. Finite mechanical representation and the early-repeat pigeonhole argument are proved. |
| `thm:four-thirds-six-tiles` | Six equal-length tiles in base \(4/3\) | 742 | COMPLETE: `four_thirds_six_tiles`, allowing a dictionary of one or two words. |
| `thm:four` | Four equivalent improvements | 769 | NOT FORMALIZED. |
| `thm:history` | Finite-history bound | 820 | NOT FORMALIZED. Finite iteration and finite realization are proved, not the event-count exponential bound. |
| `thm:oddcount` | Odd-count lower bound at $5/2$ | 852 | OPEN. The stated asymptotic lower count and bound on the time of the j-th odd term are unformalized. |
| `lem:oddcount-two-gaps` | Two gaps and a quadratic discriminant | 871 | COMPLETE: `oddcount_two_gaps` proves quadratic nonvanishing and the exact stated order bound, including linear/constant cases. `oddcount_two_gaps_polynomial` is the actual bivariate-polynomial formulation. |
| `prop:oddcount-block` | Odd times in a multiplicative interval | 936 | PARTIAL: `five_odd_time_in_triple_interval` proves the initial odd-time assertion on [u,3u) under the stated height threshold (in power form). Simultaneous grid approximation and the >s block bound remain open. |
| `thm:sparse-horizon` | Counting beyond the binary horizon | 1182 | PARTIAL: sparse-word recurrence, root/exponential counts and residue bijection are proved. For p=5,K=1,2, actual collision probabilities and continuous/discrete boundary-law moments are now proved. The beyond-horizon saving itself remains unformalized. |
| `thm:sparse-local` | Local count and conditional parity law | 1196 | PARTIAL FOUNDATIONS ONLY: the residue bijection. Neither asymptotic counting nor the conditional parity law is proved. |
| `thm:sft-horizon` | Counting finite-type histories beyond the digit horizon | 1386 | PARTIAL FOUNDATIONS ONLY: residue bijection and translated-interval history count for lengths at most one residue period. The SFT/Fourier power saving is not proved. |
| `thm:sparse-explicit` | Explicit saving at $5/2$ | 1589 | PARTIAL OVERALL. COMPLETE COMPONENTS: all-state transfer certification, exact identification with actual sparse-word congruence collisions, exact-collision probability domination, |F|^16 normalization, continuous [0,1] and literal 5^b-grid orthogonality identities, and filling/moment bounds for every attainable boundary law (K=1,2). Remaining: separated sampling, dyadic-end estimate, phase approximation, block factorization/placement and final Fourier/arc assembly to the X^(theta-1/2000) count. The transfer uses verified alternative positive subeigenvectors rather than the exact displayed depth-9/depth-15 inequalities. |
| `thm:gaps-ap` | Height of an arithmetic progression of gaps | 1852 | PARTIAL: the finite telescope and its 2-adic order at the exact quadratic calendar length are proved, as is the lower height bound from the first gap alone. The two-prime Hankel determinant estimate, both requested asymptotic bounds, and infinite-tail exclusion remain open. |
| `lem:gaps-early-repeat` | An early repeat at every multiplicative scale | 2064 | PARTIAL: the exact 71/100 witness and containment are proved for rational slopes at scales at least twice the denominator and for lower words with separating approximant data 4q <= A and 4A+1 <= Q. The general irrational-scale statement and the return-loop argument remain open. |
| `thm:gaps-sturmian` | Linear logarithmic height for Sturmian gap words | 2200 | PARTIAL: an equal mechanical-letter repeat transfers to the binary tile calendar, with the exact mean and length discrepancy. The resulting signed height bound is proved at each certified scale, and the earlier unbounded-witness exclusion applies. Periodic tile sequences, including rational lower mechanical tails, are excluded. General witness existence and the unconditional theorem remain open. |
| `lem:gaps-morse-value` | The rational value associated with paired gaps | 2276 | COMPLETE: the unit-ball binary recurrence has a unique 2-adic orbit, with the prescribed parity. The calendar series equals the paired series, yielding the paper’s starting-value formula. Rationality is equivalent to existence of an odd-denominator rational orbit with the actual parity digits. The eventually-plus periodic rational orbit and strict starting interval were proved earlier. |
| `prop:gaps-morse-certificate` | Finite Mahler certificate through multiplier \(29\) | 2316 | PARTIAL: the integer cofactor identity, finite-product prefix congruence, 2-adic substitution and leading term, cleared-numerator divisibility, and local-to-real height contradiction are proved. The bad-window graph, unbounded good-window implication and multiplier margin are available. Identifying the determinant zero set in Lean, instantiating the clearing factor and its real bound on actual rational tails, and the resulting irrationality theorem remain open. |
| `thm:gaps-morse-all-p` | Rational-start dichotomy for every odd multiplier | 2441 | PARTIAL: the eventually-plus rational realization, bounded scaled-orbit implication, and eventual periodicity criterion are proved. The exact equivalence between rational realization and rationality of the calendar’s 2-adic product is proved. The unbounded branch still needs 2-adic irrationality for infinitely many negative signs or the general two-tile transfer. The real transcendence result has a different evaluation field. |
| `lem:integer-roth-index` | Roth's index argument at integer points | 2550 | NOT FORMALIZED. |
| `thm:integer-two-targets` | Two-target integer estimate | 2669 | NOT FORMALIZED. |

## Every proved Lean theorem

All declarations below are in namespace `DleenMath.IntervalEndpoints`. “Step” and “only” are intentional scope restrictions, not claims of full manuscript coverage.

### `Core.lean`

| Theorem | Manuscript mapping |
|---|---|
| `wordCode_zero` | Definition of finite affine numerator. |
| `wordCode_succ` | Definition of finite affine numerator. |
| `finite_iteration` | eq:finite; finite lift iteration. |
| `wordCode_eq_sum` | C(e) in thm:sft-horizon. |
| `difference_congruence` | thm:moving, subtraction of eq:finite. |
| `equal_factor_dvd` | prop:four-thirds-balanced; thm:gaps-sturmian, clean-factor divisibility. |
| `exists_shadow` | eq:growth; thm:two-return-sturmian, signed geometric shadow. |

### `Moving.lean`

| Theorem | Manuscript mapping |
|---|---|
| `shadow_ne_zero` | eq:growth, unbounded implies nonzero multiplier. |
| `shadow_difference_bounds` | thm:moving, uniform upper and lower state-difference estimates. |
| `eventually_mul_pow_le_pow` | thm:moving, absorption of a fixed height constant. |
| `moving_start_of_sparse_exp` | thm:moving, conditional assembly with an exponential slope hypothesis. |
| `moving_start_of_sparse` | thm:moving, conditional assembly at the exact logarithmic threshold. |
| `eventually_many_local_changes` | cor:changes, local-window consequence only. |

### `SparseCongruenceUnconditional.lean`

| Theorem | Manuscript mapping |
|---|---|
| `ultra_exists_mem` | lem:sparse, passage to a subsequence (ultrafilter pigeonhole). |
| `sUnit_prod` | lem:sparse, product formula for the `S`-unit coordinates. |
| `padic_first_le` | lem:sparse, local bound for the first form at the primes of `Pq`. |
| `linearIndependent_cons_tail` | lem:sparse, independence of the local systems. |
| `prod_split`, `eventually_le_m`, `eventually_lt_pow_m`, `small_lt_rpow` | lem:sparse, bookkeeping of the product inequality `≤ |u| q^{-m} ≤ ‖X‖^{-δ}`. |
| `sparse_core` | lem:sparse, Subspace step and induction on the number of `S`-unit terms. A fixed relation either bounds `u` or eliminates one term; this replaces the gap-clustering of the manuscript. |
| `sparseCongruenceInput_unconditional` | lem:sparse, complete. |
| `moving_start_unconditional` | thm:moving, complete. |
| `eventually_many_local_changes_unconditional` | cor:changes, local-window consequence, unconditional. |

`SubspaceBiluAdapter.lean` (namespace `DleenMath.SubspaceBilu`) supplies
`integer_subspace_theorem` (integer-vector `S`-adic Subspace Theorem over `ℚ` with raw local
values and sup norm, nonprimitive vectors allowed) and `exists_int_relation`.

### `Canonical.lean`

| Theorem | Manuscript mapping |
|---|---|
| `ceilingStep_equation` | sec:canonical-shift-errors; sec:gaps, integer ceiling recurrence. |
| `ceilingDigit_bounds` | sec:canonical-shift-errors; thm:sft-horizon, digit alphabet. |
| `ceilingStep_eq_ceil` | sec:canonical-shift-errors, identification with the real ceiling. |
| `ceilingOrbit_zero` | Definition of the canonical orbit. |
| `ceilingOrbit_succ` | Definition of the canonical orbit. |
| `ceilingOrbit_equation` | sec:canonical-shift-errors, orbit recurrence. |
| `carry_ceilingOrbit` | sec:canonical-shift-errors, canonical carry identification. |
| `ceilingStep_gt` | sec:canonical-shift-errors, increase of positive states. |
| `ceilingOrbit_strictMono` | sec:canonical-shift-errors, increase of the full positive orbit. |
| `ceilingOrbit_growth` | sec:canonical-shift-errors, exact lower and upper geometric bounds. |
| `ceilingDigit_two` | sec:gaps, binary carry equals parity for odd P. |
| `ceilingStep_lt_of_negative` | thm:gaps-sturmian, decrease of negative states for P>=5. |
| `wordCode_eq_zero` | thm:canonical-shift-errors, clean-interval affine numerator. |
| `prescribed_gap` | eq:gaps-ap-recurrence, iteration across a single prescribed gap. |
| `arithmetic_gap_times` | eq:gaps-ap-recurrence, calendar-time polynomial. |

### `Prescribed.lean`

| Theorem | Manuscript mapping |
|---|---|
| `wordCode_head` | thm:sft-horizon, successive reduction modulo q. |
| `ceilingOrbit_restart` | sec:gaps, restarting at an odd time. |
| `ceilingDigit_of_equation` | thm:sft-horizon, uniqueness of the digit in 0,...,q-1. |
| `realizes_of_congruence` | thm:sft-horizon, final divisibility implies all intermediate integrality. |
| `exists_prescribed_residue` | thm:sparse-horizon; thm:sft-horizon, existence of a starting residue. |
| `realizing_congruence` | thm:sparse-horizon; thm:sft-horizon, necessity of the residue congruence. |
| `prescribed_residue_unique` | thm:sparse-horizon; thm:sft-horizon, uniqueness modulo q^m. |
| `exists_unique_prescribed_residue` | thm:sparse-horizon; thm:sparse-local; thm:sft-horizon, complete residue bijection. |
| `exists_positive_prescribed_start` | sec:gaps, finite-word construction with explicit upper height. |
| `gapTime_strictMono` | sec:gaps, positive gaps give increasing odd times. |
| `exists_prescribed_gaps` | sec:gaps, finite prescribed-gap construction with exact parity support; supplementary finite result. |

### `SparseWords.lean`

| Theorem | Manuscript mapping |
|---|---|
| `mem_sparseWords` | sec:sparse-starts, definition of E_s by its forced-zero automaton. |
| `sparseCount_zero` | sec:sparse-starts, empty word count. |
| `sparseCount_free_succ` | sec:sparse-starts, partition by first bit. |
| `sparseCount_forced_succ` | sec:sparse-starts, forced-zero transition. |
| `sparseCount_forced_shift` | sec:sparse-starts, removal of forced initial zeroes. |
| `sparseCount_forced_short` | sec:sparse-starts, unique all-zero filling. |
| `sparseWordCount_initial` | sec:sparse-starts, W_K(s)=s+1 for s<=K. |
| `sparseWordCount_recurrence` | sec:sparse-starts, W_K(s)=W_K(s-1)+W_K(s-K-1). |
| `sparseWordCount_bounds` | sec:sparse-starts, two-sided exponential word-count bounds. |
| `sparseWordCount_le_four` | thm:sparse-explicit, W_K(s)<=4 lambda_K^s for K=1,2. |
| `exists_unique_sparse_root` | sec:sparse-starts, existence and uniqueness of lambda_K in (1,2). |

### `Counts.lean`

| Theorem | Manuscript mapping |
|---|---|
| `digitHistory_injective_on_interval` | thm:sft-horizon, distinct starts in one residue period have distinct histories. |
| `count_histories_in_interval` | thm:sft-horizon, arbitrary allowed-history count at the digit horizon. |
| `decode_binaryHistory` | thm:sparse-horizon, equivalent Boolean and arithmetic histories. |
| `sparse_count_at_digit_horizon` | thm:sparse-horizon, translated-interval count AT the horizon only. |

### `Explicit.lean`

| Theorem | Manuscript mapping |
|---|---|
| `nine_block_constants` | thm:sparse-explicit, rational nine-block fit bounds. |
| `search_ratio_certificate` | thm:sparse-explicit, (5/2)^7>2^9. |
| `moment_constants_one` | thm:sparse-explicit, rational moment comparisons for K=1. |
| `moment_constants_two` | thm:sparse-explicit, rational moment comparisons for K=2. |
| `entropy_constants_two` | thm:sparse-explicit, rational entropy and root comparisons for K=2. |
| `explicit_delta_margins` | thm:sparse-explicit, both displayed Delta bounds exceed 1/20+1/2000. |
| `explicit_delta_bounds` | thm:sparse-explicit, extraction of Delta from the entropy bounds. |
| `explicit_exponent_absorption` | thm:sparse-explicit, absorption of 2^165 at log_2 X>=10^8. |
| `sturmian_gap_constant` | thm:gaps-sturmian, (5/2)^71<2^100. |
| `progression_gain_positive` | thm:gaps-ap, positivity of log(128/125). |
| `error_positions_bound` | thm:canonical-shift-errors, elementary two-parity induction only. |
| `one_error_threshold` | thm:canonical-shift-errors, simplification of the E=0,1 thresholds. |

### `Repetitions.lean`

| Theorem | Manuscript mapping |
|---|---|
| `canonical_repeated_factor_bound` | prop:four-thirds-balanced, complete repeated-factor inequality generalized to every positive rational base. |
| `canonical_zero_disagreements` | thm:canonical-shift-errors, complete unconditional E=0 case only. |
| `monotone_power_difference` | thm:four-thirds-six-tiles, numerical monotonicity helper. |
| `six_tile_numerical_obstruction` | thm:four-thirds-six-tiles, complete exponential numerical obstruction. |
| `four_thirds_six_tiles` | thm:four-thirds-six-tiles, complete theorem. |

### `ReturnWords.lean`

| Theorem | Manuscript mapping |
|---|---|
| `tile_telescope` | eq:two-return-telescope, exact finite discounted identity. |
| `periodic_carries_force_periodic_states` | thm:endpoints, periodic carries force periodic states. |
| `periodic_state_prefix_cover` | thm:endpoints, finite cover for eventually periodic states. |
| `unbounded_not_eventually_periodic_carries` | thm:endpoints, complete aperiodicity step for either sign. |
| `tileValue_bound` | eq:two-return-telescope, complete signed-alphabet absolute-value bound. |

## Initial foundation files

- `lean/DleenMath/IntervalEndpointsNearRepetitions.lean`
- `lean/DleenMath/IntervalEndpoints/Core.lean`
- `lean/DleenMath/IntervalEndpoints/Moving.lean`
- `lean/DleenMath/IntervalEndpoints/SparseCongruenceUnconditional.lean`
- `lean/DleenMath/SubspaceBiluAdapter.lean`
- `lean/DleenMath/IntervalEndpoints/Canonical.lean`
- `lean/DleenMath/IntervalEndpoints/Prescribed.lean`
- `lean/DleenMath/IntervalEndpoints/SparseWords.lean`
- `lean/DleenMath/IntervalEndpoints/Counts.lean`
- `lean/DleenMath/IntervalEndpoints/Explicit.lean`
- `lean/DleenMath/IntervalEndpoints/Repetitions.lean`
- `lean/DleenMath/IntervalEndpoints/ReturnWords.lean`
- `lean/DleenMath/IntervalEndpoints/COVERAGE.md`

The initial delivery created these files. This follow-up modifies the entry module and this coverage report and adds the files listed below. No file outside the authorized paths was edited. All builds were module-scoped.


## Follow-up proved theorems

Transfer and certificate theorems are in namespace `DleenMath.IntervalEndpoints.MomentTransfer`; the others are in `DleenMath.IntervalEndpoints`.

### `Balanced.lean`

| Theorem | Manuscript mapping |
|---|---|
| `ones_zero` | Definition of finite factor counts. |
| `ones_succ` | prop:four-thirds-balanced: adjoining one letter to a factor count. |
| `ones_add` | prop:four-thirds-balanced: additivity of adjacent factor counts. |
| `ones_bounds` | prop:four-thirds-balanced: finite binary counting bounds. |
| `balanced_density_separation` | thm:fast / prop:four-thirds-balanced: complete length-and-count descent. |
| `balanced_common_slope` | thm:fast / prop:four-thirds-balanced: common irrational slope for all finite factors. |
| `balanced_mechanical_representation` | thm:fast / prop:four-thirds-balanced: full finite balanced mechanical representation, including cut intercepts. |
| `floor_phase_bounds` | prop:four-thirds-balanced: zero-or-one change in prefix floors. |
| `mechanicalKey_bounds` | prop:four-thirds-balanced: at most m+1 factor-key values. |
| `mechanicalKey_identifies` | prop:four-thirds-balanced: equal keys identify all factor letters. |
| `lowerMechanical_shift` | Rotation-word suffix/intercept identity, including boundary phases. |
| `mechanical_early_repeat` | prop:four-thirds-balanced: repeated length-m factor with second start at most m+1. |
| `balanced_early_repeat` | prop:four-thirds-balanced: coded finite balanced early repeat; not the stronger 71/100 lemma. |
| `four_thirds_balanced_height_main` | prop:four-thirds-balanced: z >= (3/4)(9/4)^floor((s-1)/2)-2. |
| `four_thirds_balanced_height` | prop:four-thirds-balanced: z >= (1/3)(3/2)^s-2. |
| `four_thirds_balanced_height_large` | prop:four-thirds-balanced: z >= (3/2)^(s/2) for s>=8. |

### `CanonicalErrors.lean`

| Theorem | Manuscript mapping |
|---|---|
| `clean_stretch_powers` | thm:canonical-shift-errors: q^g at the start and P^g at the end of a clean stretch. |
| `isolated_error_targets` | thm:canonical-shift-errors: exact P^(g+1)|X and q^h|(X+d), including adjacent errors. |
| `ceilingOrbit_restart_add` | sec:canonical-shift-errors: restart at any integer time. |
| `canonicalDifference_equation` | eq:canonical-differences: exact signed difference recurrence. |
| `canonicalDifference_pos` | eq:canonical-differences: strict positivity for positive shifts. |
| `canonicalDifference_bounds` | eq:canonical-differences and E>=1 proof: both geometric bounds. |

### `MomentTransfer.lean`

| Theorem | Manuscript mapping |
|---|---|
| `stateCount_one` | eq:sparse-certificates: 405 K=1 states. |
| `stateCount_two` | eq:sparse-certificates: 10125 K=2 states. |
| `historyPairs_valid` | eq:sparse-certificates: validity and correct ranking of the 45 triangular histories. |
| `pairRank_history` | eq:sparse-certificates: every admissible occupancy pair is represented. |
| `iterate_le_of_certificate` | eq:sparse-collision: positive subeigenvector bounds on every iterate. |
| `iterate_uniform_bound` | eq:sparse-collision: exact all-length factor 2^224. |
| `join_blocks` | Combining the finite ranges of kernel certificate checks. |

### `MomentCertificates.lean`

| Theorem | Manuscript mapping |
|---|---|
| `certificateOne` | All 405 rows: positive v<=2^224, closed transitions and Mv<=536v. |
| `collision_bound_one` | eq:sparse-collision: M^b 1(i)<=2^224*536^b, all K=1 states and lengths. |
| `certificateTwo` | All 10125 rows: positive v<=2^224, closed transitions and Mv<=124v. |
| `collision_bound_two` | eq:sparse-collision: M^b 1(i)<=2^224*124^b, all K=2 states and lengths. |

### `CollisionBounds.lean`

| Theorem | Manuscript mapping |
|---|---|
| `collision_carry_closed` | eq:sparse-certificates: filtered carry stays in {-4,-2,0,2,4}. |
| `collision_normalization` | eq:sparse-collision: normalization by N^16 gives exactly 2^288(C/lambda^16)^b if N>=lambda^(b-2K). |
| `sparse_collision_bound_one` | Normalized K=1 transfer bound with C=536, all states and b>=2. The identification with actual boundary-law probabilities is now proved in CollisionProbability/SparseBoundary. |
| `sparse_collision_bound_two` | Normalized K=2 transfer bound with C=124, all states and b>=4. The identification with actual boundary-law probabilities is now proved in CollisionProbability/SparseBoundary. |
| `collision_bound_with_sparse_fillings_one` | eq:sparse-collision: K=1 normalization by the actual sparseWordCount(1,b-2), with its lower bound proved from the characteristic root. |
| `collision_bound_with_sparse_fillings_two` | eq:sparse-collision: K=2 normalization by the actual sparseWordCount(2,b-4), with its lower bound proved from the characteristic root. |

### `SmallBase.lean`

| Theorem | Manuscript mapping |
|---|---|
| `small_base_balanced_carries_excluded` | thm:two-return-sturmian: complete unconditional balanced-carry exclusion for q<P<q^2, arbitrary two-letter coding and either sign of the unbounded shadow. |

Private checks are `checkOne_i` for i=0,8,...,400 (51 theorems), and `checkTwo_i` for i=0,8,...,10120 (1266 theorems). Each checks eight rows, except the final five-row blocks. The complete certificates combine every check using `join_blocks`; [AXIOMS.txt](AXIOMS.txt) lists every compiled name and its dependencies.

`MomentVectors.lean` stores positive integer certificate vectors in balanced lookup trees. The generator computes the paper's depth-8/depth-14 vectors plus one. The proofs rely only on the subsequently checked positivity, bounds, transition closure and subeigenvector inequalities. Python is not trusted as a proof step, and the Lean proofs use no native evaluation. The zero-occupancy, zero-carry starting state is index 2, which is covered by the all-state bounds.

## Follow-up file inventory

Modified:

- `lean/DleenMath/IntervalEndpointsNearRepetitions.lean`
- `lean/DleenMath/IntervalEndpoints/COVERAGE.md`

Created:

- `lean/DleenMath/IntervalEndpoints/Balanced.lean`
- `lean/DleenMath/IntervalEndpoints/CanonicalErrors.lean`
- `lean/DleenMath/IntervalEndpoints/SmallBase.lean`
- `lean/DleenMath/IntervalEndpoints/MomentTransfer.lean`
- `lean/DleenMath/IntervalEndpoints/MomentVectors.lean`
- `lean/DleenMath/IntervalEndpoints/MomentCertificates.lean`
- `lean/DleenMath/IntervalEndpoints/CollisionBounds.lean`
- `lean/DleenMath/IntervalEndpoints/GenerateMomentCertificate.py`
- `lean/DleenMath/IntervalEndpoints/VerifyPaper18.py`
- `lean/DleenMath/IntervalEndpoints/AXIOMS.txt`
- `lean/DleenMath/IntervalEndpoints/VERIFICATION.txt`

## Actual-collision and Fourier-moment identification

This delivery adds 95 public theorems. For the four `Collision*.lean` files below, names are in `DleenMath.IntervalEndpoints.CollisionModel`; `SparseBoundary.lean` uses `DleenMath.IntervalEndpoints`.

### `CollisionModel.lean`

| Proved theorem | Manuscript role |
|---|---|
| `initial_valid` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `mask_card_le` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `disjoint_card_le` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `choice_subsets` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `advance_valid` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `pairRank_lt` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `historyRank_lt` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `historyRank_decode` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `encode_properties` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `free_card` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `encode_advance` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `encode_initial` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `passes_encode` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `sum_powerset_by_card` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `sum_choices_by_card` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `words_length` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `card_words_succ` | eq:sparse-certificates / eq:sparse-collision: labelled-path states, admissible masks, occupancy encoding and binomial counting. |
| `card_words_eq_iterate` | eq:sparse-collision: exact cardinality of labelled accepted histories equals the occupancy iterate for every valid state and horizon. |

### `CollisionIdentification.lean`

| Proved theorem | Manuscript role |
|---|---|
| `forced_zero` | eq:sparse-collision: per-row sparsity and exact integer-code congruence, independently characterizing accepted histories. |
| `forced_hit` | eq:sparse-collision: per-row sparsity and exact integer-code congruence, independently characterizing accepted histories. |
| `forced_miss` | eq:sparse-collision: per-row sparsity and exact integer-code congruence, independently characterizing accepted histories. |
| `sparseRows_cons` | eq:sparse-collision: per-row sparsity and exact integer-code congruence, independently characterizing accepted histories. |
| `binaryCode_wordCode` | eq:sparse-collision: per-row sparsity and exact integer-code congruence, independently characterizing accepted histories. |
| `binaryCode_weights` | D_b(e) in thm:sparse-explicit: exactly sum e_i*5^i*2^(b-1-i). |
| `digitCode_rows` | eq:sparse-collision: per-row sparsity and exact integer-code congruence, independently characterizing accepted histories. |
| `target_cons` | eq:sparse-collision: per-row sparsity and exact integer-code congruence, independently characterizing accepted histories. |
| `target_step` | eq:sparse-collision: per-row sparsity and exact integer-code congruence, independently characterizing accepted histories. |
| `target_filter` | eq:sparse-collision: per-row sparsity and exact integer-code congruence, independently characterizing accepted histories. |
| `target_initial` | eq:sparse-collision: per-row sparsity and exact integer-code congruence, independently characterizing accepted histories. |
| `mem_words_iff` | Exact iff: accepted history = sixteen sparse rows plus the integer 5^b divisibility target. This is not an assumed transfer interpretation. |

### `CollisionProbability.lean`

| Proved theorem | Manuscript role |
|---|---|
| `columns_length` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `leftRow_columns` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `rightRow_columns` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `columns_rows` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `columns_injective` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `sample_properties` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `digitCode_columns` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `collision_to_words` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `words_to_collision` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `actual_collision_count` | Exact iff/bijection yields actual 16-word congruence-collision count = M^b 1(2), for every b and K=1,2. |
| `sampleSpace_card` | The independently sampled labelled sixteen-word space has exactly |F|^16 outcomes. |
| `probability_eq` | Correct finite uniform normalization of the actual collision numerator by |F|^16. |
| `collisions_mono` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `actual_collision_count_le` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `probability_bound_one` | eq:sparse-collision: genuine K=1 congruence-collision probability <= 2^288*(536/lambda^16)^b for every sparse subfamily with the stated filling bound. |
| `probability_bound_two` | eq:sparse-collision: genuine K=2 congruence-collision probability <= 2^288*(124/lambda^16)^b. |
| `probability_full_one` | K=1 full sparse family: the filling bound is discharged by the characteristic-root estimate. |
| `probability_full_two` | K=2 full sparse family: the filling bound is discharged by the characteristic-root estimate. |
| `exactCollisions_subset` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `exactProbability_le` | eq:sparse-collision: finite uniform samples of two eight-word groups and their genuine collision probabilities. |
| `exact_probability_bound_one` | eq:sparse-collision: the same K=1 bound for actual exact eight-versus-eight code-sum collisions. |
| `exact_probability_bound_two` | eq:sparse-collision: the same K=2 exact-collision bound. |

### `CollisionFourier.lean`

| Proved theorem | Manuscript role |
|---|---|
| `sixteenth_expansion` | Complete finite algebraic expansion of the sixteenth absolute moment as the sum over sixteen independent words. |
| `circle_expansion` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `circle_character_integrable` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `circle_character_integral` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `circle_moment_unnormalized` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `circle_moment_eq_exactProbability` | Exact continuous Fourier moment on the normalized unit circle = genuine exact-collision probability. |
| `circlePolynomial_coe` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `circleMoment_eq_interval` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `interval_moment_eq_exactProbability` | Literal integral from 0 to 1 of the paper polynomial absolute value to power 16 = actual exact-collision probability. |
| `circle_moment_bound_one` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `circle_moment_bound_two` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `residue_expansion` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `residue_moment_unnormalized` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `residue_moment_eq_probability` | Full dual-group sixteenth-moment average = actual collision probability modulo 5^b. |
| `residue_moment_bound_one` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `residue_moment_bound_two` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `residuePolynomial_eq_phase` | Standard residue characters equal the literal exponential-polynomial samples at k.val/5^b. |
| `gridMoment_eq_residueMoment` | eq:sparse-collision / eq:sparse-sampling / base-five-end paragraph: sixteenth-moment expansion and orthogonality. |
| `gridMoment_eq_probability` | Literal base-five grid average = actual congruence-collision probability, not only an abstract dual-group expression. |

### `SparseBoundary.lean`

| Proved theorem | Manuscript role |
|---|---|
| `sparseEnd_le` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparseEnd_append` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparseAllowed_append` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparseEnd_zeros` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparseAllowed_zeros` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparseAllowed_mono` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparsePadding_injective` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparsePadding_length` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparsePadding_admissible` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparsePadding_end` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparsePadding_boundary` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparseBoundaryWords_card_lower` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparseBoundaryWords_exteriors` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparseBoundaryWords_card_lower_attainable` | Every nonempty actual boundary law contains an injected copy of all (b-2K)-letter free sparse words. |
| `sparse_boundary_circle_moment_one` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparse_boundary_circle_moment_two` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparse_boundary_residue_moment_one` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparse_boundary_residue_moment_two` | thm:sparse-explicit collision step: actual boundary-law filling counts and continuous/discrete moment bounds. |
| `sparse_boundary_probability_one` | Full actual congruence-collision bound for every attainable K=1 boundary law, with no external filling premise. |
| `sparse_boundary_probability_two` | Full actual congruence-collision bound for every attainable K=2 boundary law. |
| `sparse_boundary_interval_moment_one` | Literal [0,1] sixteenth-moment estimate, constant 536, for every attainable K=1 boundary law. |
| `sparse_boundary_interval_moment_two` | Literal [0,1] sixteenth-moment estimate, constant 124, for every attainable K=2 boundary law. |
| `sparse_boundary_grid_moment_one` | Literal base-five grid sixteenth-moment estimate for every attainable K=1 boundary law. |
| `sparse_boundary_grid_moment_two` | Literal base-five grid sixteenth-moment estimate for every attainable K=2 boundary law. |

The five additional private helper proofs are `code_digits` (occupancy encoding), `group_cons` (forced-zero row transition), and `character_sum`, `eighth_expansion`, `norm_sixteen` (Fourier-moment algebra). They are included in the complete dependency audit together with all 1,317 existing finite row checks and all generated owned proofs.

### File changes in this delivery

Created:

- `lean/DleenMath/IntervalEndpoints/CollisionModel.lean`
- `lean/DleenMath/IntervalEndpoints/CollisionIdentification.lean`
- `lean/DleenMath/IntervalEndpoints/CollisionProbability.lean`
- `lean/DleenMath/IntervalEndpoints/CollisionFourier.lean`
- `lean/DleenMath/IntervalEndpoints/SparseBoundary.lean`

Modified:

- `lean/DleenMath/IntervalEndpointsNearRepetitions.lean` (imports and coverage description)
- `lean/DleenMath/IntervalEndpoints/VerifyPaper18.py` (asserts that every public source theorem is present in the compiled audit; separates private helpers from finite row checks)
- `lean/DleenMath/IntervalEndpoints/COVERAGE.md`
- `lean/DleenMath/IntervalEndpoints/AXIOMS.txt`
- `lean/DleenMath/IntervalEndpoints/VERIFICATION.txt`

No other repository file was edited in this delivery. No global build was run.

## Gap-closing follow-up (2026-12-08)

This follow-up adds **55 public theorems and one private polynomial expansion** in seven new modules. It closes one complete named manuscript lemma, `lem:oddcount-two-gaps`, and the following substantial components of the requested gap results. No new assumed Diophantine theorem, custom axiom, or opaque certificate is introduced.

- **Two gaps:** the exact support hypotheses and bound `max (2*(h1+d)) (h2+3*d+1)` are proved for every nonzero polynomial of y-degree at most two and x-degree at most d. The proof includes the nonzero-discriminant differential argument and the zero-discriminant, linear, and constant cases.
- **Sturmian analytic step:** the signed inequality is `(log 2 - (71/100)*log(5/2))*mu*m - (log 2 + log(5/2))*delta < log(abs(z)+1/3)`. The coefficient is strictly positive. Actual equal carry blocks and their encoded length/start bounds are explicit hypotheses. Arbitrarily long such witnesses are excluded for every nonzero integer start. This does not prove that mechanical words supply these stronger witnesses.
- **Morse value:** the finite Euler-product identity, absolute convergence, infinite product/series equality, paired-contribution formula, and rationality equivalence are proved in complete normed fields. Thus they can be instantiated in Q_2, but the z=2/p norm specialization and identification with the entire prescribed calendar parity series have not been supplied. Unique arbitrary prescribed starts in Z_2 are not claimed.
- **Morse periodic branch:** the actual sign definition is the product over the set bits, not an abstract sequence with its desired properties assumed. Eventual periodicity iff eventual plus signs, binary block alignment, and calendar periodicity are proved. For every odd p>=3 and distinct positive gaps, eventual plus signs give an actual odd-denominator rational orbit with numerator parity equal to the prescribed calendar digits and start in `(-1/(p-2),0)`. This entire branch is excluded on integer orbits, including p=3 and negative starts. The missing two-tile transfer still prevents the full rational-start necessity and all-stream integer exclusion.
- **Finite Mahler components:** the stated last-row bad-window graph, all candidate transitions, deletion layers, infinite-path consequence, numerical multiplier margin, and primitive all-minus identity are checked. The supplied bad-window predicate is exactly the displayed list. It is **not yet proved to equal the determinant zero set modulo 65521**. In particular these checks alone do not prove irrationality through multiplier 29.

No progress is claimed on the AP determinant valuation/height argument, the actual 71/100 early-repeat existence theorem, sharp E>=1 asymptotics, or general two-return endpoints. The two-target integer theorem and finite-prefix transfer remain missing rather than hidden hypotheses of a claimed complete result.

### Complete list of newly proved public theorems

All names below are in `DleenMath.IntervalEndpoints`. The seven files below are new in this follow-up.

#### `OddCountGaps.lean` (8 public theorems)

- `gap_product_coefficient`
- `oddcount_linear_gap`
- `coeff_euler_derivative`
- `oddcount_differential_two_gaps`
- `quadratic_discriminant_identity`
- `order_le_euler_wronskian`
- `oddcount_two_gaps`
- `oddcount_two_gaps_polynomial`

#### `GapHeights.lean` (6 public theorems)

- `ceilingOrbit_five_abs_growth`
- `ceilingOrbit_five_strictAnti`
- `five_signed_repeated_factor_bound`
- `sturmian_height_gain_positive`
- `sturmian_height_of_early_repeat`
- `early_repetitions_exclude_integer`

#### `MorseSigns.lean` (15 public theorems)

- `morseSignPrefix_stable`
- `morseSign_eq_prefix`
- `morseSign_sq`
- `morseSign_two_pow`
- `morseSign_complement`
- `morseSign_periodic_of_eventually_plus`
- `morseSign_eventually_plus_of_eventually_periodic`
- `morseSign_eventually_periodic_iff`
- `morseSign_block_factorization`
- `morseSign_zero`
- `morseParity_binary`
- `morseParity_zero`
- `morseParity_contains_zero`
- `morseParity_periodic`
- `morseParity_periodic_of_eventually_plus`

#### `MorseProducts.lean` (7 public theorems)

- `morseSign_add_two_pow`
- `morse_finite_product`
- `morse_series_summable`
- `morse_product_multipliable`
- `morse_product_eq_series`
- `paired_morse_value`
- `paired_morse_value_rational_iff`

#### `PeriodicGaps.lean` (10 public theorems)

- `wordCode_ones`
- `wordCode_binary_strict_bounds`
- `periodicBinaryStart_bounds`
- `periodicBinaryStart_not_integer`
- `periodic_wordCode_rotate`
- `periodicBinaryStart_recurrence`
- `periodic_binary_integer_excluded`
- `periodicBinaryStart_odd_denominator`
- `rational_binary_parity`
- `periodicBinaryStart_parity`

#### `MorseGaps.lean` (2 public theorems)

- `morse_eventually_plus_rational_start`
- `morse_eventually_plus_integer_excluded`

#### `MorseCertificate.lean` (7 public theorems)

- `mahler_bad_graph_rank`
- `mahler_bad_graph_layers`
- `mahler_bad_graph_rank_bound`
- `mahler_bad_windows_eventually_zero`
- `mahler_multiplier_margin`
- `mahler_minus_coefficient_certificate`
- `mahler_minus_primitive_identity`

The private `mahler_minus_expansion` proves the full integer polynomial equality with an explicit remainder; all sixteen low coefficients and the X^16 divisibility follow from it. Graph and layer checks use kernel reduction; polynomial checks use ring normalization.

### Files changed in this follow-up

Created: `OddCountGaps.lean`, `GapHeights.lean`, `MorseSigns.lean`, `MorseProducts.lean`, `PeriodicGaps.lean`, `MorseGaps.lean`, `MorseCertificate.lean` (all in this directory).

Modified: `../IntervalEndpointsNearRepetitions.lean`, `COVERAGE.md`, `VerifyPaper18.py`, `AXIOMS.txt`, `VERIFICATION.txt`. No file outside the two owned paths was edited.

## Historical verification

`VerifyPaper18.py` runs the scoped build, rejects warnings, and invokes `lake env lean --stdin` to audit every owned compiled theorem, including private finite checks and generated proofs. Every dependency outside `{propext, Classical.choice, Quot.sound}` causes failure. It also generates an owned temporary Lean file containing `#print axioms` for every public source theorem, runs it, and deletes it in a `finally` block. The print transcript is appended to `AXIOMS.txt`.

The existing generated transfer certificates were retained. Historical verification output for those earlier modules:

```text
$ lake env lean --version
Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
Mathlib input revision: v4.36.0
Mathlib commit: fc4f59e577feb1a4956671bc04ac18aaaf8cd842

$ lake build DleenMath.IntervalEndpointsNearRepetitions
Build completed successfully (18307 jobs).

Owned Lean files: 29
Public source theorems: 266
Private source theorems: 1323
Private finite row checks: 1317
Compiled theorem declarations audited: 2018
Axiom union: [propext, Classical.choice, Quot.sound]
Nonstandard axioms: []
Forbidden-token occurrences: 0
Permanent #print axioms commands: 0
Trailing-whitespace occurrences: 0
Public #print axioms checks: 266
Temporary audit files remaining: 0
```

The full dependency audit is preserved in [AXIOMS.txt](AXIOMS.txt); the exact verification transcript is [VERIFICATION.txt](VERIFICATION.txt).

The collision/probability/moment identification, boundary-law estimates, and two-gap quadratic lemma are complete. The general endpoint, sharp E>=1, full Sturmian/AP exclusions, full Morse certificate/dichotomy, odd-count theorem and final beyond-horizon counting theorem remain unfinished. Successful checking certifies the statements present, not those missing results. Both the compiled dependency collection and explicit public `#print axioms` audit leave no temporary checker or permanent Lean diagnostic command.

## Additional modules

| Module | Paper 18 mapping |
|---|---|
| `SturmianEarlyRepeat.lean` | `lem:gaps-early-repeat`: exact rational period, scaled rational witness, periodic-tile integer exclusion, and transfer of any uniform irrational-scale result to finite balanced prefixes. `thm:gaps-sturmian`: telescoping mechanical counts, encoded-length discrepancy, matching calendar blocks and the signed height estimate at a repeat or scale. |
| `RotationShift.lean` | `lem:rotation`: lattice separation and both cut conventions for unimodular approximants. `lem:gaps-early-repeat`: 71/100 witness at scales with a sufficiently large separating denominator. |
| `ArithmeticProgressionGaps.lean` | `thm:gaps-ap`: exact finite shifted telescope, full calendar-order 2-adic approximation, and first-gap logarithmic height. |
| `MorsePadicValue.lean` | `lem:gaps-morse-value`: odd-multiplier norm, binary orbit existence and uniqueness, parity, calendar grouping and explicit paired value. `thm:gaps-morse-all-p`: exact reduction of rational realization to rationality of the 2-adic product. |
| `MahlerTwoAdicCertificate.lean` | `prop:gaps-morse-certificate`: adjugate construction, product truncation, two-adic lifting and leading term, divisibility after clearing, unbounded good-window positions and height contradiction. |
| `OddCountBlock.lean` | `prop:oddcount-block`: existence of an odd time in [u,3u) at the manuscript’s height threshold. |

The last-row modular calculation was independently reproduced outside Lean for all 128 windows. It yields 32 zero determinants and D_8 = 2170 modulo 65521. The modular calculation has no role in any compiled proof.

## Verification on newlinux

Lean 4.36.0 (x86_64 Linux) and Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) were verified on the
shared checkout. The scoped build ran under `/tmp/lake_dleen_math.lock`
with `/tmp/lean436_wrap6`, `LAKE_OVERRIDE_LEAN=true`, and
`LEAN_NUM_THREADS=4`.

```text
lake build DleenMath.IntervalEndpointsNearRepetitions
Exit status: 0
Build completed successfully (18622 jobs).

Public source theorems added: 35
Private source theorems added: 5
Compiled theorem declarations in new modules: 128
Total compiled theorem declarations audited: 2249
Axiom union: [propext, Classical.choice, Quot.sound]
Nonstandard axiom dependencies: 0
Custom axiom declarations: 0
Forbidden proof-token occurrences across 39 Lean source files: 0
Public #print axioms commands run on stdin: 35
Permanent #print axioms commands: 0
```

Both compiled-declaration collection and the public declaration checks
ran through `lake env lean --stdin` on newlinux.
