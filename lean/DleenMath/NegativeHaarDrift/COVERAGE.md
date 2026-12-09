# Paper 22 Lean coverage and verification

The universal cubic binary return ladder is **still incomplete**. This entry point
is not a 100% manuscript certificate. The exact-rate/raw-word construction,
state-history transcendence, both odd-prime linear bounds, and the main
Haar/coding claims now have checked proofs.

The continuation added 23 Lean modules and updated the entry point, this report
and `verification.txt`. There are 42 owned Lean modules in total. The original
18 non-entry-point Lean modules were preserved. All repository edits stay inside
the three paths authorized by the user.

## Manuscript catalog

All TeX files in the Paper 22 directory were read. There is one, `paper.tex`, with
nine theorem/proposition/lemma environments and no corollaries. Remark 2 accounts
for the jump from Theorem 1 to Proposition 3. Line numbers below refer to the
current read-only manuscript snapshot; its hash is in the verification receipt.

| Statement | Status | Checked declarations | Remaining work |
| --- | --- | --- | --- | --- |
| Theorem 1, `thm:exact`, lines 106–150 | Checked | `GeneralExact.exact_degree`, `orbit_prime_field`, `raw_residue`, `numerator_identity`, `actual_raw_not_eventually_periodic`, `full_residue_factor_bound`, `actual_raw_series`; `ExactRaw.series_equation`, `series_algebraic`, `series_not_rational`; `Completion.U_measurePreserving`, `itinerary_isHomeomorph`, `same_residue_expansion`, `cylinder_measure`, `exact_haar_drift`. | None for the explicit exact-rate family. The algebraic orbit and completed map are connected by `U_polynomial`. |
| Proposition 3, `prop:tagged`, lines 241–243 | Checked | `StateTags.state_tagged_transcendental`, `degree_tagged_transcendental`; generic `FrobeniusHistory.tagged_transcendental`. The full bivariate statement following the proposition is `BivariateHistory.finite_field_history_transcendental`. | None for the tagged, degree-tagged and bivariate full-state transcendence assertions. |
| Theorem 4, `thm:prime`, lines 321–330 | Checked | `prime_field_divergence`, `prime_field_drift`, `prime_field_drift_negative`, `prime_field_binary_drift_zero`; sharp rate supplied by Theorem 8 below. | None for this theorem. |
| Lemma 5, `lem:last-digits`, lines 413–421 | Checked | `last_two_digits`, `digits_block_period`, `last_digit_zero`, `penultimate_digit`. | None for the three identities; `2 ≤ p^J` records the consequence of the paper's `J ≥ 1`. |
| Proposition 6, `prop:extension`, lines 451–457 | Checked | `general_field_divergence`, `T_two_embed`, `T_even_embed`, `single_quadratic_drift`; general unit-affine completion preservation is `Completion.fixed_divisor_measurePreserving`. | The broader prose classification after the proposition is separately listed below. |
| Lemma 7, `lem:block`, lines 527–540 | Checked | `p_step_return_zero`, `p_step_return_nonzero`, `low_nonzero_block`, `K_low_block_digits`, `W_run_X_pow`, `climbCount_affine`. | The branch order is derived by the initial climb, nonzero digit interval, final climb run and prefix-preservation lemmas; there is no single exported word-equality packaging. |
| Theorem 8, `thm:rate`, lines 571–590 | Checked | `odd_prime_linear_bound`, `odd_prime_sharp_bound`, `normalized_T_degree`; `ternary_linear_degree_bound`, `TernaryRateReplay.degree_5`, `degree_9`. `alpha`, `residueSum`, `twoOrder`, `sharpIntercept` are the manuscript constants. | Both degree bounds and equality examples are proved. The separate comparison B_p ≥ -C_p is not exported as a named theorem. |
| Theorem 9, `thm:twin`, lines 658–667 | Checked | `ternary_dichotomy`, `S_degree_tendsto_of_hitsTwo`, `S_purely_periodic_of_avoid`, `ternary_seed_divergence`, `ternary_seed_sqrt_bound`. | None for the stated dichotomy and quantitative bound. |
| Theorem 10, `thm:ladder`, lines 776–783 | Incomplete | `Binary.Q_mul_start`, `start_natDegree`, `start_sixteen_degree`; `BinaryReplay.V_start_sixteen_return`, `V_start_sixteen_odd_count`, `V_start_sixteen_floor`. | The symbolic 14M return for all M=2^k with k≥5, its 11M odd count and degree floor, and hence the universal ladder/divergence argument remain unproved. The M=16 case is fully kernel checked. |

The polynomial maps are the actual residue-dependent maps, rather than a degree
sequence substituted for an orbit. `GeneralExact.numerator_identity` proves
exact division; `Completion.U_polynomial` connects the completed and polynomial
maps. Histories use the standard Laurent-series realizations of k(t) and
k(x)(z). The state tag is the literal little-endian base-p encoding of polynomial
coefficients, whose injectivity is proved. Haar measure is an actual normalized
additive Haar measure on the power-series completion with its product topology
and Borel measurable structure.

## Remaining unnumbered supporting statements

- The local-parameter generating-function identity for the general linear
  operator K in Section 4 is not separately formalized. The exact-rate raw
  construction uses a directly proved state-series identity instead.
- The general zero-digit divergence/periodicity classification for all initial
  induced states, described after Proposition 6, is not fully packaged. The
  sufficient divergence criterion and the ternary dichotomy are checked.
- Haar nullity of the closures of the exceptional affine families over k[x²]
  and F3[x⁶] has not been proved. `polynomials_haar_null` proves nullity of the
  polynomial ring itself and does not assert anything about its closure.
- General fixed-divisor Haar preservation covers arbitrary unit affine branches.
  The full-shift/cylinder theorems are instantiated for the exact-rate family;
  their generic all-multiplier coding formulation is not separately exported.

For the cubic ladder, exact integer-bit tests at M=16,32,64,128,256,512,1024 also
matched the return/count/floor assertions, but these tests are **not Lean proofs**
and are not a premise of any Lean result. The formal proof currently covers only
M=16. No theorem with the universal return as an unproved hypothesis is presented
as the missing theorem.

## Owned files

- [Collatz/F3Twin/Avoidance.lean](<../../Collatz/F3Twin/Avoidance.lean>): Theorem 9 (`thm:twin`), abstract periodic ternary partial-sum avoidance; ported companion.
- [Collatz/F3Twin/FrobeniusTime.lean](<../../Collatz/F3Twin/FrobeniusTime.lean>): Theorem 9 (`thm:twin`), Frobenius periodicity of the linear non-climb operator; ported companion.
- [Collatz/F3Twin/Renormalization.lean](<../../Collatz/F3Twin/Renormalization.lean>): Theorem 9 (`thm:twin`), six-step identity, branch words and seed; ported companion.
- [DleenMath/NegativeHaarDrift/Binary.lean](<Binary.lean>): Theorem 10 (`thm:ladder`), polynomial starts and their degrees only; no return or divergence theorem.
- [DleenMath/NegativeHaarDrift/BinaryReplay.lean](<BinaryReplay.lean>): Theorem 10, M=16 only: executable list/polynomial equivalence, kernel replay, actual quotient endpoints, odd count and all intermediate degree floors.
- [DleenMath/NegativeHaarDrift/BivariateSeries.lean](<BivariateSeries.lean>): Unnumbered bivariate full-state history after Proposition 3: literal history coefficients and clock-exponent isolation.
- [DleenMath/NegativeHaarDrift/BivariateTranscendence.lean](<BivariateTranscendence.lean>): Unnumbered bivariate full-state history after Proposition 3: degree separation and actual finite-field orbit transcendence.
- [DleenMath/NegativeHaarDrift/BlockReturn.lean](<BlockReturn.lean>): Lemma 7 (`lem:block`), both polynomial return identities and exact climb counts.
- [DleenMath/NegativeHaarDrift/Coding.lean](<Coding.lean>): Theorem 1: complete residue prefix uniqueness, realization, full-shift topological coding and alphabet cardinality.
- [DleenMath/NegativeHaarDrift/Completion.lean](<Completion.lean>): Theorem 1 and introductory fixed-divisor setup: actual power-series residue/tail decomposition and affine branch bijections.
- [DleenMath/NegativeHaarDrift/CompletionBridge.lean](<CompletionBridge.lean>): Theorem 1: the completed map restricts to the actual polynomial map, and exact local valuation/norm expansion.
- [DleenMath/NegativeHaarDrift/Digits.lean](<Digits.lean>): Lemma 5 (`lem:last-digits`), all three digit identities.
- [DleenMath/NegativeHaarDrift/Drift.lean](<Drift.lean>): Equation `drift`; numerical branch averages for Theorems 1, 4 and 10 and Proposition 6. Does not prove measure preservation.
- [DleenMath/NegativeHaarDrift/Dynamics.lean](<Dynamics.lean>): Proposition 6 (`prop:extension`), centering, exact two-step induction and degrees.
- [DleenMath/NegativeHaarDrift/ExactBinary.lean](<ExactBinary.lean>): Theorem 1 (`thm:exact`), degree formula over F2 only; no raw-word or measure assertion.
- [DleenMath/NegativeHaarDrift/ExactDrift.lean](<ExactDrift.lean>): Theorem 1: drift calculated from the actual polynomial multiplier degrees on the full residue alphabet.
- [DleenMath/NegativeHaarDrift/ExactMap.lean](<ExactMap.lean>): Theorem 1: exact numerator quotient, actual full-residue complexity/aperiodicity and literal raw-series identification.
- [DleenMath/NegativeHaarDrift/ExactRaw.lean](<ExactRaw.lean>): Theorem 1: sparse series equation, state-series recursion identifying actual auxiliary digits, and general auxiliary degree law.
- [DleenMath/NegativeHaarDrift/FrobeniusHistory.lean](<FrobeniusHistory.lean>): Proposition 3 and its bivariate follow-up: algebraicity forces a polynomial-coefficient Frobenius relation; prime-part uniqueness.
- [DleenMath/NegativeHaarDrift/GeneralExact.lean](<GeneralExact.lean>): Theorem 1: actual exceptional-residue orbit, exact degree, raw residues and prime-field subring witness.
- [DleenMath/NegativeHaarDrift/HaarCompletion.lean](<HaarCompletion.lean>): Theorem 1 and introductory Haar claim: actual normalized Haar preservation, including arbitrary unit affine residue branches.
- [DleenMath/NegativeHaarDrift/HaarCylinders.lean](<HaarCylinders.lean>): Theorem 1: joint branch law, independent uniform cylinders, atomlessness and Haar-null polynomial ring.
- [DleenMath/NegativeHaarDrift/Linear.lean](<Linear.lean>): Lemma 5 (`lem:last-digits`), linear operator and last-digit machinery; supports Proposition 6.
- [DleenMath/NegativeHaarDrift/OddAverages.lean](<OddAverages.lean>): Theorem 8: multiplicative order, periodic residue averages and averaged completed-block bound.
- [DleenMath/NegativeHaarDrift/OddBlocks.lean](<OddBlocks.lean>): Theorem 8: normalized exponent dynamics and exact pre-averaging block degree accounting.
- [DleenMath/NegativeHaarDrift/OddIntercept.lean](<OddIntercept.lean>): Theorem 8: exact within-block trough estimates used in B_p.
- [DleenMath/NegativeHaarDrift/OddLinear.lean](<OddLinear.lean>): Theorem 8: the stated all-time bound with alpha_p and C_p over arbitrary fields of odd characteristic.
- [DleenMath/NegativeHaarDrift/OddNormalization.lean](<OddNormalization.lean>): Theorem 8: every original-time degree is independent of the nonzero multiplier coefficient after normalization.
- [DleenMath/NegativeHaarDrift/Orbit.lean](<Orbit.lean>): Theorem 4 (`thm:prime`) and Proposition 6 (`prop:extension`), divergence at every original time.
- [DleenMath/NegativeHaarDrift/RawAlgebraic.lean](<RawAlgebraic.lean>): Theorem 1: algebraicity and nonrationality in the literal Laurent-series embedding of k(t).
- [DleenMath/NegativeHaarDrift/RawWord.lean](<RawWord.lean>): Theorem 1: explicit-word aperiodicity and factor complexity at most 3L+1.
- [DleenMath/NegativeHaarDrift/Returns.lean](<Returns.lean>): Lemma 7 (`lem:block`), affine perturbations, climb runs, binomial digits and the low-block return.
- [DleenMath/NegativeHaarDrift/SharpOdd.lean](<SharpOdd.lean>): Theorem 8: the literal finite-minimum B_p and its sharper all-time bound.
- [DleenMath/NegativeHaarDrift/StateTags.lean](<StateTags.lean>): Proposition 3: the literal base-p coefficient encoding, its injectivity, and actual-state/degree history transcendence.
- [DleenMath/NegativeHaarDrift/TaggedHistory.lean](<TaggedHistory.lean>): Proposition 3: transcendence for injective prime-to-p state tags and the linear degree-tag specialization.
- [DleenMath/NegativeHaarDrift/Ternary.lean](<Ternary.lean>): Theorem 9 (`thm:twin`), coordinate conjugacy and pure periodicity.
- [DleenMath/NegativeHaarDrift/TernaryBounds.lean](<TernaryBounds.lean>): Theorem 9 (`thm:twin`), bounded inter-climb times and quadratic hitting time.
- [DleenMath/NegativeHaarDrift/TernaryGrowth.lean](<TernaryGrowth.lean>): Theorem 9 (`thm:twin`), recurrent climbs, dichotomy and all-time divergence.
- [DleenMath/NegativeHaarDrift/TernaryIntermediate.lean](<TernaryIntermediate.lean>): Theorem 9 (`thm:twin`), the degree floor inside each six-step word.
- [DleenMath/NegativeHaarDrift/TernaryRate.lean](<TernaryRate.lean>): Theorem 8: alpha_3=1/2, B_3=3/2, sharp ternary inequality and equality examples at times 5 and 9.
- [DleenMath/NegativeHaarDrift/TernarySquareBound.lean](<TernarySquareBound.lean>): Theorem 9 (`thm:twin`), the exact stated square-root lower bound.
- [DleenMath/PolynomialCollatzNegativeDrift.lean](<../PolynomialCollatzNegativeDrift.lean>): Entry point importing every owned Lean module. No claim that the symbolic binary ladder is proved.
- `COVERAGE.md`: this catalog, scope statement and exhaustive source-theorem inventory.
- `verification.txt`: prior receipt retained, followed by the continuation's exact final checks, audit driver, per-theorem axiom lists and hashes.

## Every explicit source theorem

The mapping given for each file applies to its supporting lemmas as well as its
main results. Names below are fully qualified; private source helpers are marked.
The environment audit additionally checks generated proof helpers and definitions.

### Collatz/F3Twin/Avoidance.lean

Theorem 9 (`thm:twin`), abstract periodic ternary partial-sum avoidance; ported companion.

| Declaration | Line |
| --- | --- |
| `Collatz.F3Twin.sum_Icc_one_eq_sum_range` | 29 |
| `Collatz.F3Twin.partialSum_mul_period` | 36 |
| `Collatz.F3Twin.exists_partialSum_eq_two` | 57 |
| `Collatz.F3Twin.exists_climb_eq_two` | 89 |

### Collatz/F3Twin/FrobeniusTime.lean

Theorem 9 (`thm:twin`), Frobenius periodicity of the linear non-climb operator; ported companion.

| Declaration | Line |
| --- | --- |
| `Collatz.F3Twin.three_eq_zero_poly` (private) | 29 |
| `Collatz.F3Twin.one_add_pow_three_pow` | 34 |
| `Collatz.F3Twin.coe_sigma` | 51 |
| `Collatz.F3Twin.three_eq_zero_end` | 59 |
| `Collatz.F3Twin.one_add_sigma_pow_three_pow` | 65 |
| `Collatz.F3Twin.coe_one_add_sigma` | 68 |
| `Collatz.F3Twin.L_iterate` | 70 |
| `Collatz.F3Twin.coeff_divX_iterate` | 73 |
| `Collatz.F3Twin.divX_iterate_eq_zero` | 82 |
| `Collatz.F3Twin.L_iterate_three_pow` | 88 |
| `Collatz.F3Twin.L_iterate_three_pow_of_natDegree_lt` | 93 |
| `Collatz.F3Twin.g_periodic` | 98 |
| `Collatz.F3Twin.exists_climb_eq_two_of_g` | 105 |

### Collatz/F3Twin/Renormalization.lean

Theorem 9 (`thm:twin`), six-step identity, branch words and seed; ported companion.

| Declaration | Line |
| --- | --- |
| `Collatz.F3Twin.three_eq_zero` | 66 |
| `Collatz.F3Twin.zmod3_cases` | 70 |
| `Collatz.F3Twin.coeff_zero_C_add_X_mul` | 74 |
| `Collatz.F3Twin.divX_C_add_X_mul` | 78 |
| `Collatz.F3Twin.divX_X_mul` | 82 |
| `Collatz.F3Twin.coeff_zero_X_mul_add_C` | 86 |
| `Collatz.F3Twin.D_eq_factored` | 91 |
| `Collatz.F3Twin.X_mul_S_of_coeff_zero_eq_zero` | 97 |
| `Collatz.F3Twin.X_mul_S_of_coeff_zero_eq_one` | 103 |
| `Collatz.F3Twin.X_mul_S_of_coeff_zero_eq_two` | 110 |
| `Collatz.F3Twin.R_X_mul_add_C_zero` | 117 |
| `Collatz.F3Twin.R_X_mul_add_C_one` | 123 |
| `Collatz.F3Twin.R_X_mul_add_C_two` | 130 |
| `Collatz.F3Twin.X_mul_R_of_coeff_zero_eq_zero` | 137 |
| `Collatz.F3Twin.X_mul_R_of_coeff_zero_eq_one` | 144 |
| `Collatz.F3Twin.X_mul_R_of_coeff_zero_eq_two` | 151 |
| `Collatz.F3Twin.S_add_X_mul` | 162 |
| `Collatz.F3Twin.ofList_addL` | 194 |
| `Collatz.F3Twin.coeff_zero_ofList` | 201 |
| `Collatz.F3Twin.S_ofList` | 205 |
| `Collatz.F3Twin.S_iterate_ofList_add` | 216 |
| `Collatz.F3Twin.classes_E` | 239 |
| `Collatz.F3Twin.stepL_six_E` | 242 |
| `Collatz.F3Twin.onesL_six_E` | 244 |
| `Collatz.F3Twin.classes_A` | 247 |
| `Collatz.F3Twin.stepL_six_A` | 252 |
| `Collatz.F3Twin.onesL_six_A` | 256 |
| `Collatz.F3Twin.classes_G` | 259 |
| `Collatz.F3Twin.stepL_six_G` | 264 |
| `Collatz.F3Twin.onesL_six_G` | 266 |
| `Collatz.F3Twin.one_add_X_sq_pow_three` | 271 |
| `Collatz.F3Twin.iota_X_mul_add_C` | 274 |
| `Collatz.F3Twin.S_iterate_six_iota_X_mul_add_C` | 279 |
| `Collatz.F3Twin.S_iterate_six_iota` | 312 |
| `Collatz.F3Twin.S_iterate_six_mul_iota` | 317 |
| `Collatz.F3Twin.iota_one` | 326 |
| `Collatz.F3Twin.S_iterate_six_mul_seed` | 331 |

### DleenMath/NegativeHaarDrift/Binary.lean

Theorem 10 (`thm:ladder`), polynomial starts and their degrees only; no return or divergence theorem.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.Binary.Q_monic` | 16 |
| `DleenMath.NegativeHaarDrift.Binary.Q_natDegree` | 22 |
| `DleenMath.NegativeHaarDrift.Binary.returnState_eq_pow` | 24 |
| `DleenMath.NegativeHaarDrift.Binary.Q_dvd_returnState_add_one` | 29 |
| `DleenMath.NegativeHaarDrift.Binary.Q_mul_start` | 41 |
| `DleenMath.NegativeHaarDrift.Binary.returnState_natDegree` | 47 |
| `DleenMath.NegativeHaarDrift.Binary.start_natDegree` | 57 |
| `DleenMath.NegativeHaarDrift.Binary.start_sixteen_degree` | 62 |

### DleenMath/NegativeHaarDrift/BinaryReplay.lean

Theorem 10, M=16 only: executable list/polynomial equivalence, kernel replay, actual quotient endpoints, odd count and all intermediate degree floors.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.BinaryReplay.ofList_addL` | 35 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.coeff_zero_ofList` | 40 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.divX_ofList` | 44 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.ofList_cubicL` | 48 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.ofList_drop_two` | 55 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.V_ofList` | 61 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.V_iterate_ofList` | 67 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.coeff_ofList_last` | 73 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.degree_floor_of_trace` | 82 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.replay_return` | 111 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.replay_odd_count` | 115 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.replay_degree_floor` | 119 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.V_initial_return` | 122 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.V_initial_degree_floor` | 125 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.ofList_QmulL` | 131 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.ofList_zeros_append` | 135 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.ofList_sparse` | 141 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.seed_Q_identity` | 150 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.seed16_is_start` | 164 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.seed32_is_start` | 171 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.V_start_sixteen_return` | 178 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.V_start_sixteen_floor` | 181 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.oddCount_ofList` | 190 |
| `DleenMath.NegativeHaarDrift.BinaryReplay.V_start_sixteen_odd_count` | 196 |

### DleenMath/NegativeHaarDrift/BivariateSeries.lean

Unnumbered bivariate full-state history after Proposition 3: literal history coefficients and clock-exponent isolation.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.BivariateHistory.coeff_history_power` | 14 |
| `DleenMath.NegativeHaarDrift.BivariateHistory.coeff_history_zero` | 18 |
| `DleenMath.NegativeHaarDrift.BivariateHistory.coeff_q_power` | 27 |
| `DleenMath.NegativeHaarDrift.BivariateHistory.coeff_history_power_power` | 33 |
| `DleenMath.NegativeHaarDrift.BivariateHistory.coeff_history_power_zero` | 46 |
| `DleenMath.NegativeHaarDrift.BivariateHistory.isolated_power` | 63 |
| `DleenMath.NegativeHaarDrift.BivariateHistory.product_coeff` | 81 |

### DleenMath/NegativeHaarDrift/BivariateTranscendence.lean

Unnumbered bivariate full-state history after Proposition 3: degree separation and actual finite-field orbit transcendence.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.BivariateHistory.intDegree_pow` | 11 |
| `DleenMath.NegativeHaarDrift.BivariateHistory.intDegree_sum_le` | 20 |
| `DleenMath.NegativeHaarDrift.BivariateHistory.sum_ne_zero_of_unique_degree` | 31 |
| `DleenMath.NegativeHaarDrift.BivariateHistory.history_transcendental` | 56 |
| `DleenMath.NegativeHaarDrift.BivariateHistory.exact_orbit_history_transcendental` | 149 |
| `DleenMath.NegativeHaarDrift.BivariateHistory.finite_field_history_transcendental` | 164 |

### DleenMath/NegativeHaarDrift/BlockReturn.lean

Lemma 7 (`lem:block`), both polynomial return identities and exact climb counts.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.multiplier_one` | 10 |
| `DleenMath.NegativeHaarDrift.W_C_mul` | 12 |
| `DleenMath.NegativeHaarDrift.W_iterate_C_mul` | 17 |
| `DleenMath.NegativeHaarDrift.climbCount_C_mul` | 23 |
| `DleenMath.NegativeHaarDrift.climbCount_affine` | 31 |
| `DleenMath.NegativeHaarDrift.climbCount_zero_of_no_zero` | 41 |
| `DleenMath.NegativeHaarDrift.low_nonzero_block` | 56 |
| `DleenMath.NegativeHaarDrift.p_step_return_zero` | 82 |
| `DleenMath.NegativeHaarDrift.p_step_return_nonzero` | 104 |

### DleenMath/NegativeHaarDrift/Coding.lean

Theorem 1: complete residue prefix uniqueness, realization, full-shift topological coding and alphabet cardinality.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.Completion.itinerary_shift` | 12 |
| `DleenMath.NegativeHaarDrift.Completion.same_head_difference` | 17 |
| `DleenMath.NegativeHaarDrift.Completion.same_head_U_difference` | 26 |
| `DleenMath.NegativeHaarDrift.Completion.lift_difference_divisibility` | 35 |
| `DleenMath.NegativeHaarDrift.Completion.same_prefix_divisible` | 50 |
| `DleenMath.NegativeHaarDrift.Completion.itinerary_injective` | 62 |
| `DleenMath.NegativeHaarDrift.Completion.head_inverseBranch` | 76 |
| `DleenMath.NegativeHaarDrift.Completion.U_inverseBranch` | 80 |
| `DleenMath.NegativeHaarDrift.Completion.realizePrefix_spec` | 90 |
| `DleenMath.NegativeHaarDrift.Completion.continuous_itinerary` | 107 |
| `DleenMath.NegativeHaarDrift.Completion.itinerary_surjective` | 114 |
| `DleenMath.NegativeHaarDrift.Completion.itinerary_isHomeomorph` | 143 |
| `DleenMath.NegativeHaarDrift.Completion.residue_alphabet_card` | 148 |

### DleenMath/NegativeHaarDrift/Completion.lean

Theorem 1 and introductory fixed-divisor setup: actual power-series residue/tail decomposition and affine branch bijections.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.Completion.coeff_tail` | 15 |
| `DleenMath.NegativeHaarDrift.Completion.coeff_low` | 18 |
| `DleenMath.NegativeHaarDrift.Completion.head_low` | 39 |
| `DleenMath.NegativeHaarDrift.Completion.tail_low` | 43 |
| `DleenMath.NegativeHaarDrift.Completion.tail_X_pow` | 47 |
| `DleenMath.NegativeHaarDrift.Completion.tail_add` | 51 |
| `DleenMath.NegativeHaarDrift.Completion.head_join` | 55 |
| `DleenMath.NegativeHaarDrift.Completion.tail_join` | 59 |
| `DleenMath.NegativeHaarDrift.Completion.low_head` | 62 |
| `DleenMath.NegativeHaarDrift.Completion.join_head_tail` | 67 |
| `DleenMath.NegativeHaarDrift.Completion.split_surjective` | 76 |
| `DleenMath.NegativeHaarDrift.Completion.U_join` | 89 |
| `DleenMath.NegativeHaarDrift.Completion.U_split` | 94 |
| `DleenMath.NegativeHaarDrift.Completion.multiplier_isUnit` | 99 |
| `DleenMath.NegativeHaarDrift.Completion.branch_bijective` | 105 |
| `DleenMath.NegativeHaarDrift.Completion.branch_difference` | 123 |
| `DleenMath.NegativeHaarDrift.Completion.continuous_of_coeff` | 131 |
| `DleenMath.NegativeHaarDrift.Completion.continuous_head` | 139 |
| `DleenMath.NegativeHaarDrift.Completion.continuous_tail` | 144 |
| `DleenMath.NegativeHaarDrift.Completion.continuous_split` | 149 |
| `DleenMath.NegativeHaarDrift.Completion.continuous_branch` | 166 |
| `DleenMath.NegativeHaarDrift.Completion.continuous_U` | 170 |

### DleenMath/NegativeHaarDrift/CompletionBridge.lean

Theorem 1: the completed map restricts to the actual polynomial map, and exact local valuation/norm expansion.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.Completion.tail_polynomial` | 9 |
| `DleenMath.NegativeHaarDrift.Completion.low_head_polynomial` | 14 |
| `DleenMath.NegativeHaarDrift.Completion.low_oneResidue` | 22 |
| `DleenMath.NegativeHaarDrift.Completion.branch_condition_polynomial` | 31 |
| `DleenMath.NegativeHaarDrift.Completion.U_polynomial` | 56 |
| `DleenMath.NegativeHaarDrift.Completion.same_residue_order` | 69 |
| `DleenMath.NegativeHaarDrift.Completion.same_residue_expansion` | 80 |

### DleenMath/NegativeHaarDrift/Digits.lean

Lemma 5 (`lem:last-digits`), all three digit identities.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.K_C_mul` | 8 |
| `DleenMath.NegativeHaarDrift.K_iterate_C_mul` | 11 |
| `DleenMath.NegativeHaarDrift.K_block` | 20 |
| `DleenMath.NegativeHaarDrift.digits_block_period` | 26 |
| `DleenMath.NegativeHaarDrift.L_penultimate_state` | 35 |
| `DleenMath.NegativeHaarDrift.penultimate_digit` | 57 |
| `DleenMath.NegativeHaarDrift.last_two_digits` | 88 |

### DleenMath/NegativeHaarDrift/Drift.lean

Equation `drift`; numerical branch averages for Theorems 1, 4 and 10 and Proposition 6. Does not prove measure preservation.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.single_quadratic_drift` | 18 |
| `DleenMath.NegativeHaarDrift.two_branch_drift` | 30 |
| `DleenMath.NegativeHaarDrift.exact_drift_neg_iff` | 53 |
| `DleenMath.NegativeHaarDrift.exists_negative_drift_exponent` | 70 |
| `DleenMath.NegativeHaarDrift.binary_cubic_drift` | 76 |
| `DleenMath.NegativeHaarDrift.prime_field_drift` | 82 |
| `DleenMath.NegativeHaarDrift.prime_field_drift_negative` | 86 |
| `DleenMath.NegativeHaarDrift.prime_field_binary_drift_zero` | 91 |

### DleenMath/NegativeHaarDrift/Dynamics.lean

Proposition 6 (`prop:extension`), centering, exact two-step induction and degrees.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.divX_X_mul` | 24 |
| `DleenMath.NegativeHaarDrift.coeff_center` | 28 |
| `DleenMath.NegativeHaarDrift.divX_center` | 31 |
| `DleenMath.NegativeHaarDrift.T_center` | 40 |
| `DleenMath.NegativeHaarDrift.divX_expand_two` | 50 |
| `DleenMath.NegativeHaarDrift.expand_multiplier` | 57 |
| `DleenMath.NegativeHaarDrift.coeff_expand_two_zero` | 61 |
| `DleenMath.NegativeHaarDrift.centeredStep_expand_two` | 64 |
| `DleenMath.NegativeHaarDrift.centeredStep_two` | 75 |
| `DleenMath.NegativeHaarDrift.T_two_embed` | 87 |
| `DleenMath.NegativeHaarDrift.T_even_embed` | 93 |
| `DleenMath.NegativeHaarDrift.W_eq_K` | 101 |
| `DleenMath.NegativeHaarDrift.W_natDegree` | 104 |
| `DleenMath.NegativeHaarDrift.embed_natDegree` | 116 |
| `DleenMath.NegativeHaarDrift.T_degree_lower` | 130 |

### DleenMath/NegativeHaarDrift/ExactBinary.lean

Theorem 1 (`thm:exact`), degree formula over F2 only; no raw-word or measure assertion.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.ExactBinary.drop_add` | 23 |
| `DleenMath.NegativeHaarDrift.ExactBinary.drop_X_pow` | 27 |
| `DleenMath.NegativeHaarDrift.ExactBinary.drop_C` | 35 |
| `DleenMath.NegativeHaarDrift.ExactBinary.drop_expand` | 40 |
| `DleenMath.NegativeHaarDrift.ExactBinary.residue_expand` | 46 |
| `DleenMath.NegativeHaarDrift.ExactBinary.residue_coeff_eq_zero` | 54 |
| `DleenMath.NegativeHaarDrift.ExactBinary.U_expand` | 60 |
| `DleenMath.NegativeHaarDrift.ExactBinary.auxiliary_natDegree` | 76 |
| `DleenMath.NegativeHaarDrift.ExactBinary.auxiliary_iterate_degree` | 85 |
| `DleenMath.NegativeHaarDrift.ExactBinary.U_iterate_expand` | 97 |
| `DleenMath.NegativeHaarDrift.ExactBinary.exact_binary_degree` | 105 |
| `DleenMath.NegativeHaarDrift.ExactBinary.binary_divisor_three` | 113 |

### DleenMath/NegativeHaarDrift/ExactDrift.lean

Theorem 1: drift calculated from the actual polynomial multiplier degrees on the full residue alphabet.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.Completion.residue_zero_ne_one` | 13 |
| `DleenMath.NegativeHaarDrift.Completion.polynomialMultiplier_degree` | 18 |
| `DleenMath.NegativeHaarDrift.Completion.exact_haar_drift` | 27 |

### DleenMath/NegativeHaarDrift/ExactMap.lean

Theorem 1: exact numerator quotient, actual full-residue complexity/aperiodicity and literal raw-series identification.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.GeneralExact.residue_add` | 10 |
| `DleenMath.NegativeHaarDrift.GeneralExact.residue_X_pow` | 14 |
| `DleenMath.NegativeHaarDrift.GeneralExact.numerator_identity` | 18 |
| `DleenMath.NegativeHaarDrift.GeneralExact.full_residue_factor_bound` | 38 |
| `DleenMath.NegativeHaarDrift.GeneralExact.actual_raw_not_eventually_periodic` | 62 |
| `DleenMath.NegativeHaarDrift.GeneralExact.actual_raw_series` | 76 |

### DleenMath/NegativeHaarDrift/ExactRaw.lean

Theorem 1: sparse series equation, state-series recursion identifying actual auxiliary digits, and general auxiliary degree law.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.ExactRaw.position_zero` | 18 |
| `DleenMath.NegativeHaarDrift.ExactRaw.position_succ` | 19 |
| `DleenMath.NegativeHaarDrift.ExactRaw.position_strictMono` | 21 |
| `DleenMath.NegativeHaarDrift.ExactRaw.position_gap` | 27 |
| `DleenMath.NegativeHaarDrift.ExactRaw.position_ge_index` | 36 |
| `DleenMath.NegativeHaarDrift.ExactRaw.position_bound` | 39 |
| `DleenMath.NegativeHaarDrift.ExactRaw.coeff_series` | 52 |
| `DleenMath.NegativeHaarDrift.ExactRaw.digit_zero` | 55 |
| `DleenMath.NegativeHaarDrift.ExactRaw.digit_position` | 58 |
| `DleenMath.NegativeHaarDrift.ExactRaw.digit_zero_or_one` | 61 |
| `DleenMath.NegativeHaarDrift.ExactRaw.digit_mul_succ` | 65 |
| `DleenMath.NegativeHaarDrift.ExactRaw.digit_eq_zero_of_not_dvd` | 80 |
| `DleenMath.NegativeHaarDrift.ExactRaw.coeff_pow_char` | 91 |
| `DleenMath.NegativeHaarDrift.ExactRaw.series_equation` | 99 |
| `DleenMath.NegativeHaarDrift.ExactRaw.auxiliary_identity` | 131 |
| `DleenMath.NegativeHaarDrift.ExactRaw.stateSeries_recursion` | 145 |
| `DleenMath.NegativeHaarDrift.ExactRaw.stateSeries_constant` | 155 |
| `DleenMath.NegativeHaarDrift.ExactRaw.stateSeries_coeff` | 161 |
| `DleenMath.NegativeHaarDrift.ExactRaw.auxiliary_orbit_digit` | 170 |
| `DleenMath.NegativeHaarDrift.ExactRaw.auxiliary_natDegree` | 175 |
| `DleenMath.NegativeHaarDrift.ExactRaw.auxiliary_iterate_degree` | 185 |

### DleenMath/NegativeHaarDrift/FrobeniusHistory.lean

Proposition 3 and its bivariate follow-up: algebraicity forces a polynomial-coefficient Frobenius relation; prime-part uniqueness.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.FrobeniusHistory.algebraic_relation` | 18 |
| `DleenMath.NegativeHaarDrift.FrobeniusHistory.prime_power_parts_unique` | 95 |

### DleenMath/NegativeHaarDrift/GeneralExact.lean

Theorem 1: actual exceptional-residue orbit, exact degree, raw residues and prime-field subring witness.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.GeneralExact.drop_add` | 14 |
| `DleenMath.NegativeHaarDrift.GeneralExact.drop_X_pow` | 18 |
| `DleenMath.NegativeHaarDrift.GeneralExact.drop_C` | 26 |
| `DleenMath.NegativeHaarDrift.GeneralExact.drop_expand` | 31 |
| `DleenMath.NegativeHaarDrift.GeneralExact.residue_expand` | 37 |
| `DleenMath.NegativeHaarDrift.GeneralExact.residue_coeff_eq_zero` | 44 |
| `DleenMath.NegativeHaarDrift.GeneralExact.U_expand` | 55 |
| `DleenMath.NegativeHaarDrift.GeneralExact.orbit` | 74 |
| `DleenMath.NegativeHaarDrift.GeneralExact.exact_degree` | 85 |
| `DleenMath.NegativeHaarDrift.GeneralExact.raw_residue` | 91 |
| `DleenMath.NegativeHaarDrift.GeneralExact.auxiliary_map` | 95 |
| `DleenMath.NegativeHaarDrift.GeneralExact.orbit_prime_field` | 102 |

### DleenMath/NegativeHaarDrift/HaarCompletion.lean

Theorem 1 and introductory Haar claim: actual normalized Haar preservation, including arbitrary unit affine residue branches.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.Completion.measurePreserving_branches` | 29 |
| `DleenMath.NegativeHaarDrift.Completion.split_measurePreserving` | 58 |
| `DleenMath.NegativeHaarDrift.Completion.branch_measurePreserving` | 62 |
| `DleenMath.NegativeHaarDrift.Completion.unit_affine_measurePreserving` | 81 |
| `DleenMath.NegativeHaarDrift.Completion.fixed_divisor_measurePreserving` | 98 |
| `DleenMath.NegativeHaarDrift.Completion.U_measurePreserving` | 107 |

### DleenMath/NegativeHaarDrift/HaarCylinders.lean

Theorem 1: joint branch law, independent uniform cylinders, atomlessness and Haar-null polynomial ring.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.Completion.measurePreserving_skew` | 11 |
| `DleenMath.NegativeHaarDrift.Completion.head_U_measurePreserving` | 32 |
| `DleenMath.NegativeHaarDrift.Completion.compactHaar_residue_singleton` | 45 |
| `DleenMath.NegativeHaarDrift.Completion.cylinder_closed` | 64 |
| `DleenMath.NegativeHaarDrift.Completion.cylinder_succ` | 72 |
| `DleenMath.NegativeHaarDrift.Completion.cylinder_measure` | 89 |
| `DleenMath.NegativeHaarDrift.Completion.polynomials_haar_null` | 116 |

### DleenMath/NegativeHaarDrift/Linear.lean

Lemma 5 (`lem:last-digits`), linear operator and last-digit machinery; supports Proposition 6.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.L_apply` | 26 |
| `DleenMath.NegativeHaarDrift.multiplier_coeff_zero` | 29 |
| `DleenMath.NegativeHaarDrift.multiplier_ne_zero` | 32 |
| `DleenMath.NegativeHaarDrift.multiplier_natDegree` | 37 |
| `DleenMath.NegativeHaarDrift.X_mul_L` | 42 |
| `DleenMath.NegativeHaarDrift.K_mul_multiplier` | 48 |
| `DleenMath.NegativeHaarDrift.K_iterate_mul_multiplier` | 58 |
| `DleenMath.NegativeHaarDrift.linearDigit_mul_multiplier` | 65 |
| `DleenMath.NegativeHaarDrift.coeff_divX_iterate` | 69 |
| `DleenMath.NegativeHaarDrift.divX_iterate_eq_zero` | 76 |
| `DleenMath.NegativeHaarDrift.L_pow_char_pow` | 85 |
| `DleenMath.NegativeHaarDrift.L_pow_char_pow_apply` | 99 |
| `DleenMath.NegativeHaarDrift.L_pow_char_pow_of_natDegree_lt` | 104 |
| `DleenMath.NegativeHaarDrift.last_digit_zero` | 110 |
| `DleenMath.NegativeHaarDrift.exists_zero_digit_square` | 132 |

### DleenMath/NegativeHaarDrift/OddAverages.lean

Theorem 8: multiplicative order, periodic residue averages and averaged completed-block bound.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.twoOrder_pos` | 16 |
| `DleenMath.NegativeHaarDrift.two_residue_periodic` | 28 |
| `DleenMath.NegativeHaarDrift.residueSum_lt` | 37 |
| `DleenMath.NegativeHaarDrift.periodic_sum_divmod` | 59 |
| `DleenMath.NegativeHaarDrift.periodic_sum_deficit` | 89 |
| `DleenMath.NegativeHaarDrift.odd_block_linear_bound` | 113 |

### DleenMath/NegativeHaarDrift/OddBlocks.lean

Theorem 8: normalized exponent dynamics and exact pre-averaging block degree accounting.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.W_iterate_natDegree` | 9 |
| `DleenMath.NegativeHaarDrift.normalize_block_exponent` | 22 |
| `DleenMath.NegativeHaarDrift.odd_block_degree_accounting` | 47 |

### DleenMath/NegativeHaarDrift/OddIntercept.lean

Theorem 8: exact within-block trough estimates used in B_p.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.climbCount_le` | 9 |
| `DleenMath.NegativeHaarDrift.climbCount_succ_last` | 17 |
| `DleenMath.NegativeHaarDrift.climbCount_trailing` | 28 |
| `DleenMath.NegativeHaarDrift.climbCount_first` | 35 |
| `DleenMath.NegativeHaarDrift.T_prefix_trough_floors` | 43 |
| `DleenMath.NegativeHaarDrift.T_prefix_trough` | 87 |

### DleenMath/NegativeHaarDrift/OddLinear.lean

Theorem 8: the stated all-time bound with alpha_p and C_p over arbitrary fields of odd characteristic.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.T_seed_even_degree` | 11 |
| `DleenMath.NegativeHaarDrift.T_seed_odd_degree` | 20 |
| `DleenMath.NegativeHaarDrift.T_seed_block_floor` | 33 |
| `DleenMath.NegativeHaarDrift.odd_prime_linear_bound` | 68 |

### DleenMath/NegativeHaarDrift/OddNormalization.lean

Theorem 8: every original-time degree is independent of the nonzero multiplier coefficient after normalization.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.rescale_coeff` | 11 |
| `DleenMath.NegativeHaarDrift.rescale_natDegree` | 14 |
| `DleenMath.NegativeHaarDrift.rescale_divX` | 18 |
| `DleenMath.NegativeHaarDrift.W_rescale` | 24 |
| `DleenMath.NegativeHaarDrift.W_iterate_rescale` | 30 |
| `DleenMath.NegativeHaarDrift.normalized_degree` | 40 |
| `DleenMath.NegativeHaarDrift.normalized_zero_test` | 49 |
| `DleenMath.NegativeHaarDrift.center_natDegree` | 59 |
| `DleenMath.NegativeHaarDrift.T_embed_odd_degree` | 72 |
| `DleenMath.NegativeHaarDrift.normalized_T_degree` | 91 |

### DleenMath/NegativeHaarDrift/Orbit.lean

Theorem 4 (`thm:prime`) and Proposition 6 (`prop:extension`), divergence at every original time.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.W_iterate_positive` | 12 |
| `DleenMath.NegativeHaarDrift.W_degree_monotone` | 20 |
| `DleenMath.NegativeHaarDrift.W_iterate_eq_K_of_no_zero` | 27 |
| `DleenMath.NegativeHaarDrift.hitsZero_future_gain` | 36 |
| `DleenMath.NegativeHaarDrift.T_degree_lower_all_times` | 52 |
| `DleenMath.NegativeHaarDrift.hitsZero_W` | 77 |
| `DleenMath.NegativeHaarDrift.hitsZero_W_iterate` | 89 |
| `DleenMath.NegativeHaarDrift.W_degree_tendsto_of_hitsZero` | 98 |
| `DleenMath.NegativeHaarDrift.W_seed_degree_tendsto` | 115 |
| `DleenMath.NegativeHaarDrift.general_field_divergence` | 120 |
| `DleenMath.NegativeHaarDrift.prime_field_divergence` | 136 |

### DleenMath/NegativeHaarDrift/RawAlgebraic.lean

Theorem 1: algebraicity and nonrationality in the literal Laurent-series embedding of k(t).

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.ExactRaw.isolated_one` | 12 |
| `DleenMath.NegativeHaarDrift.ExactRaw.no_polynomial_denominator` | 35 |
| `DleenMath.NegativeHaarDrift.ExactRaw.series_not_rational` | 74 |
| `DleenMath.NegativeHaarDrift.ExactRaw.series_algebraic` | 98 |

### DleenMath/NegativeHaarDrift/RawWord.lean

Theorem 1: explicit-word aperiodicity and factor complexity at most 3L+1.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.ExactRaw.digit_eq_one_iff` | 8 |
| `DleenMath.NegativeHaarDrift.ExactRaw.digit_between` | 12 |
| `DleenMath.NegativeHaarDrift.ExactRaw.not_eventually_periodic` | 23 |
| `DleenMath.NegativeHaarDrift.ExactRaw.no_two_tail_ones` | 47 |
| `DleenMath.NegativeHaarDrift.ExactRaw.tail_window_singleton` | 60 |
| `DleenMath.NegativeHaarDrift.ExactRaw.factor_complexity_bound` | 92 |

### DleenMath/NegativeHaarDrift/Returns.lean

Lemma 7 (`lem:block`), affine perturbations, climb runs, binomial digits and the low-block return.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.W_add_X_mul` | 15 |
| `DleenMath.NegativeHaarDrift.W_iterate_affine` | 21 |
| `DleenMath.NegativeHaarDrift.climbCount_add` | 35 |
| `DleenMath.NegativeHaarDrift.W_run_X_pow` | 45 |
| `DleenMath.NegativeHaarDrift.L_one_coeff` | 65 |
| `DleenMath.NegativeHaarDrift.choose_cast_ne_zero_of_lt` | 92 |
| `DleenMath.NegativeHaarDrift.K_low_block` | 104 |
| `DleenMath.NegativeHaarDrift.K_low_block_digits` | 126 |

### DleenMath/NegativeHaarDrift/SharpOdd.lean

Theorem 8: the literal finite-minimum B_p and its sharper all-time bound.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.alpha_range` | 19 |
| `DleenMath.NegativeHaarDrift.alpha_mul_prime` | 29 |
| `DleenMath.NegativeHaarDrift.two_residue_mod` | 35 |
| `DleenMath.NegativeHaarDrift.sharpIntercept_le` | 41 |
| `DleenMath.NegativeHaarDrift.block_phase_surplus` | 50 |
| `DleenMath.NegativeHaarDrift.odd_prime_sharp_bound` | 80 |

### DleenMath/NegativeHaarDrift/StateTags.lean

Proposition 3: the literal base-p coefficient encoding, its injectivity, and actual-state/degree history transcendence.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.StateTags.encodingN_stable` | 18 |
| `DleenMath.NegativeHaarDrift.StateTags.encoding_injective` | 34 |
| `DleenMath.NegativeHaarDrift.StateTags.tag_injective` | 55 |
| `DleenMath.NegativeHaarDrift.StateTags.tag_prime_to_p` | 61 |
| `DleenMath.NegativeHaarDrift.StateTags.orbit_injective` | 67 |
| `DleenMath.NegativeHaarDrift.StateTags.state_tagged_transcendental` | 75 |
| `DleenMath.NegativeHaarDrift.StateTags.degree_tagged_transcendental` | 84 |

### DleenMath/NegativeHaarDrift/TaggedHistory.lean

Proposition 3: transcendence for injective prime-to-p state tags and the linear degree-tag specialization.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.FrobeniusHistory.coeff_pow_char_pow` | 15 |
| `DleenMath.NegativeHaarDrift.FrobeniusHistory.coeff_tagged_pow` | 22 |
| `DleenMath.NegativeHaarDrift.FrobeniusHistory.tagged_exponents_injective` | 50 |
| `DleenMath.NegativeHaarDrift.FrobeniusHistory.late_collision` | 57 |
| `DleenMath.NegativeHaarDrift.FrobeniusHistory.isolated_product_coeff` | 95 |
| `DleenMath.NegativeHaarDrift.FrobeniusHistory.tagged_transcendental` | 137 |
| `DleenMath.NegativeHaarDrift.FrobeniusHistory.linear_degree_tag_transcendental` | 181 |

### DleenMath/NegativeHaarDrift/Ternary.lean

Theorem 9 (`thm:twin`), coordinate conjugacy and pure periodicity.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.divX_mul_multiplier` | 17 |
| `DleenMath.NegativeHaarDrift.twinStep_coordinate` | 22 |
| `DleenMath.NegativeHaarDrift.twinStep_iterate_coordinate` | 64 |
| `DleenMath.NegativeHaarDrift.ternary_K_period` | 72 |
| `DleenMath.NegativeHaarDrift.twinStep_periodic_of_avoid` | 77 |
| `DleenMath.NegativeHaarDrift.twinCoordinate_injective` | 92 |
| `DleenMath.NegativeHaarDrift.S_purely_periodic_of_avoid` | 98 |

### DleenMath/NegativeHaarDrift/TernaryBounds.lean

Theorem 9 (`thm:twin`), bounded inter-climb times and quadratic hitting time.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.twinCoordinate_coeff` | 13 |
| `DleenMath.NegativeHaarDrift.twin_climb_output` | 17 |
| `DleenMath.NegativeHaarDrift.R_coeff_eq_one_of_linearDigit_eq_two` | 29 |
| `DleenMath.NegativeHaarDrift.R_degree_of_no_two` | 40 |
| `DleenMath.NegativeHaarDrift.neg_one_pow_ternary_block` | 56 |
| `DleenMath.NegativeHaarDrift.twin_next_climb_bounded` | 65 |
| `DleenMath.NegativeHaarDrift.twin_seed_reaches_degree` | 107 |
| `DleenMath.NegativeHaarDrift.twin_seed_degree_after_square` | 131 |

### DleenMath/NegativeHaarDrift/TernaryGrowth.lean

Theorem 9 (`thm:twin`), recurrent climbs, dichotomy and all-time divergence.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.twin_climb_hitsTwo` | 13 |
| `DleenMath.NegativeHaarDrift.twinStep_iterate_eq_K_of_no_two` | 44 |
| `DleenMath.NegativeHaarDrift.hitsTwo_R` | 54 |
| `DleenMath.NegativeHaarDrift.R_natDegree` | 67 |
| `DleenMath.NegativeHaarDrift.R_degree_monotone` | 119 |
| `DleenMath.NegativeHaarDrift.hitsTwo_R_iterate` | 126 |
| `DleenMath.NegativeHaarDrift.hitsTwo_future_gain` | 132 |
| `DleenMath.NegativeHaarDrift.R_degree_tendsto_of_hitsTwo` | 149 |
| `DleenMath.NegativeHaarDrift.S_degree_lower` | 163 |
| `DleenMath.NegativeHaarDrift.S_iterate_degree_lower` | 179 |
| `DleenMath.NegativeHaarDrift.iota_natDegree` | 188 |
| `DleenMath.NegativeHaarDrift.S_degree_tendsto_of_hitsTwo` | 201 |
| `DleenMath.NegativeHaarDrift.ternary_dichotomy` | 225 |
| `DleenMath.NegativeHaarDrift.ternary_seed_divergence` | 235 |

### DleenMath/NegativeHaarDrift/TernaryIntermediate.lean

Theorem 9 (`thm:twin`), the degree floor inside each six-step word.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.S_degree_step` | 8 |
| `DleenMath.NegativeHaarDrift.onesL_succ_last` | 22 |
| `DleenMath.NegativeHaarDrift.S_prefix_coeff` | 33 |
| `DleenMath.NegativeHaarDrift.S_prefix_degree` | 43 |
| `DleenMath.NegativeHaarDrift.three_words_floor` | 59 |
| `DleenMath.NegativeHaarDrift.S_prefix_degree_lower` | 64 |
| `DleenMath.NegativeHaarDrift.S_iota_intermediate_degree` | 75 |

### DleenMath/NegativeHaarDrift/TernaryRate.lean

Theorem 8: alpha_3=1/2, B_3=3/2, sharp ternary inequality and equality examples at times 5 and 9.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.twoOrder_three` | 9 |
| `DleenMath.NegativeHaarDrift.residueSum_three` | 18 |
| `DleenMath.NegativeHaarDrift.alpha_three` | 21 |
| `DleenMath.NegativeHaarDrift.sharpIntercept_three` | 23 |
| `DleenMath.NegativeHaarDrift.ternary_linear_degree_bound` | 41 |
| `DleenMath.NegativeHaarDrift.TernaryRateReplay.ofList_neg` | 58 |
| `DleenMath.NegativeHaarDrift.TernaryRateReplay.T_ofList` | 63 |
| `DleenMath.NegativeHaarDrift.TernaryRateReplay.T_iterate_ofList` | 72 |
| `DleenMath.NegativeHaarDrift.TernaryRateReplay.seed` | 78 |
| `DleenMath.NegativeHaarDrift.TernaryRateReplay.step_5` | 82 |
| `DleenMath.NegativeHaarDrift.TernaryRateReplay.degree_5` | 84 |
| `DleenMath.NegativeHaarDrift.TernaryRateReplay.step_9` | 89 |
| `DleenMath.NegativeHaarDrift.TernaryRateReplay.degree_9` | 91 |

### DleenMath/NegativeHaarDrift/TernarySquareBound.lean

Theorem 9 (`thm:twin`), the exact stated square-root lower bound.

| Declaration | Line |
| --- | --- |
| `DleenMath.NegativeHaarDrift.R_seed_ne_zero` | 8 |
| `DleenMath.NegativeHaarDrift.ternary_seed_sqrt_bound` | 22 |

Explicit source theorem inventory: **393 declarations** (188 from the foundation, 205 added in the continuation).

## Verification

The final check is a module-scoped `lake build DleenMath.PolynomialCollatzNegativeDrift`.
No global build was run. Lean and Mathlib are version 4.36.0. The static scan rejects
forbidden proof tokens and embedded axiom-print commands. A temporary audit passed
through `lake env lean --stdin` checks that all owned modules were imported, rejects
new axioms and rejects any transitive dependency outside
`{propext, Classical.choice, Quot.sound}`. It includes private and generated helpers.

The exact output, including any style-linter warnings, is preserved in
[verification.txt](verification.txt). Warnings are not suppressed. Successful
kernel checking applies to the propositions listed above; the universal cubic
binary ladder and the supporting gaps remain open in this formalization.

Latest verified result (see the continuation section and inventory correction in
`verification.txt`):

```text
Build completed successfully (18333 jobs).
AUDIT PASSED: 1001 declarations; 862 theorem declarations
AXIOM UNION: [propext, Classical.choice, Quot.sound]
NONSTANDARD AXIOMS: 0
```

The inventory contains 393 explicit source theorems. The compiler audit also
covers generated helpers. The original source counter missed the one-line
`@[simp] theorem multiplier_one`; both compiler audits included it. All 42 Lean
source hashes still match the final build and audit. The static scan has zero
forbidden proof tokens and zero embedded axiom-print commands.
