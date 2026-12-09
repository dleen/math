# Paper 26: formalization coverage

This is a **partial formalization**, not a 100% formalization of Paper 26.
The entry point is `DleenMath.LatticeSkewness`. All theorem declarations
listed below have proofs; missing results are not represented by placeholders
or by theorems that assume their own conclusions.

Current mathematical status: Lemma 2.1, Proposition 1.3 and **Corollary 5.1**
are unconditionally complete. The composite Gauss polynomial congruences,
both local roots, their unit conditions, the actual cyclic sign reference,
and its CRT integer filter polynomial are constructed without supplied Gauss,
root, spectral or kernel certificates. Theorem 1.1 has its full uniform lower
half and an unconditional unmarked upper construction at every width above
a chosen squarefree base period, with arbitrary fitting prefixes and full
affine rank. Its marked upper construction and parameter selection are not
complete. Corollary 1.2 still requires that finite extremal prefix-extension
construction. Counts in the earlier receipts below refer to their labeled
historical snapshots.

Latest verified snapshot: **288 explicit source theorem proofs in 54 Lean
files** (248 public and 40 private), with **652 theorem constants** audited
including private and generated helpers. `#print axioms` ran for all **564
public theorem constants**. All owned modules are imported by the entry point.

## Manuscript inventory

All TeX sources were read: the directory contains one TeX source, `paper.tex`
(418 lines at the start of this task).

| Number and label | Manuscript result | Formal coverage and remaining work |
| --- | --- | --- |
| Theorem 1.1, `thm:main` | Uniform extremal-distance asymptotic for all counts; distinct-window asymptotic in the growing range; a common word, prescribed prefix, Hamming gaps, aperiodicity and primitivity | The full uniform **lower** asymptotic is proved, with one error function whose ratio to the width tends to zero and an explicit logarithmic error bound. The actual unmarked finite upper construction, arbitrary fitting prescribed prefixes, full affine rank, and `1/M` upper bound are now proved, simultaneously for every admissible count. Distinctness implies finite aperiodicity and primitivity. The marked construction, upper asymptotic and quantitative Hamming gaps remain outstanding. |
| Corollary 1.2, `cor:infinite` | A universal non-eventually-periodic infinite word attaining the bound along increasing widths | The general diagonal implication from arbitrary finite prefix extensions is proved, including universality and non-eventual-periodicity. The finite extremal extension hypothesis has not been established. |
| Proposition 1.3, `prop:cube` | Existence of a word with all cube windows; lower bound `1/2`; impossibility beyond `2^ℓ` | **Complete, unconditionally.** `fullCube_word_exists` constructs a single cyclic matching of the overlap transition relation. `full_cube` combines existence with the distance and counting bounds. |
| Lemma 2.1, `lem:lower` | Cofactor lower bound for every word and every rank | **Complete, unconditionally.** `cofactor_lower_bound` assumes only `ℓ + 2 ≤ N`; `cofactorLower_eq` gives the manuscript's exact real-power normalization. Row basis selection, nonsingular column block selection, Euclidean restriction, and the rank comparison are all proved. |
| Lemma 3.1, `lem:filter` | One changed sign: full affine rank, positive distance, and the short projection estimate | The full-period cyclic case is instantiated unconditionally with the actual squarefree reference: arbitrary prefix edits, full affine rank, nonmembership of the first coordinate direction, constructed integer impulse and positive `1/M` bound. The general sparse-spectrum/marked case and the sharper projection-factor estimate remain outstanding. |
| Corollary 5.1, `cor:square-hankel` | Binary Hankel matrices of order `d(8p+1)`, nullity `d`, and integer kernel norm at least `(p^(2p)-1)/(p²-1)` | **Complete, unconditionally.** `square_hankel_sharpness` constructs the binary word, proves clean-block injectivity from the prime Fourier spectrum, constructs the modular syndrome, proves rectangular nullity one and the exact modulus formula, then proves zero interlacing and residue-class dilation preserve the lower bound and give nullity `d`. |
| Lemma 7.1, `lem:sieve` | A squarefree parameter near a target, with forbidden primes and totient control | The prime-counting upper/lower estimates, the small-primorial bound, and the totient-deficit inequality are proved. The short-interval survivor and reciprocal-prime-square tail estimate remain open. |

The manuscript also contains the following unnumbered proof obligations:

- Section 2: projection of the integer lattice equals the dual relation lattice,
  discreteness, covolume ratios, and the primitive rank-one normalization.
  These are not proved here. `delta` uses an extended infimum; attainment of
  the minimum is not separately proved.
- Section 4: the composite Gauss and nonunit polynomial congruences, local
  roots, unit conditions, CRT weighted root, actual cyclic sign reference,
  constant-residue integer filter and filter polynomial degree bound are now
  proved. `JacobiNormalization.lean` identifies the global sign between
  additive CRT coordinates and the manuscript's product of quadratic
  characters, and proves the exact Jacobi Gauss square congruence. The filter
  reference uses the additive CRT normalization; it is a genuine `±1` cyclic
  sequence and all its stated congruences are proved. Oddness, coprimality,
  positivity and the size bound for the actual moduli are proved. Presence of
  every frequency is proved for the prime case used in Section 5 and, in
  `CompositeSpectrum.lean`, the full squarefree four-class transform is proved
  nonzero at every pair of period roots. The unmarked filter is now connected
  to an actual full-rank prefix-edited window construction. The remaining spectral work concerns the marked
  reference and the general sparse-spectrum case of Lemma 3.1.
- Section 5: the prime kernel modulus now has the explicit expansion
  `0 ≤ log M - (2p-2) log p ≤ 2/p²`. Dilation preserves the exact extended
  infimum of nonzero integral kernel norms; when nonempty, that infimum is
  attained. The prime-parameter expansion and least-norm equality are proved;
  the displayed reparameterization in `q = 8p+1` is not separately stated.
- Section 6: `K` is defined with exact degree, constant coefficient one,
  monicity, precisely the stated union of roots, simple roots, and exactly
  `e` distinct roots. The annihilator/filter degree costs are proved. The
  algebraic-integer obstruction behind modular noncancellation is proved.
  Actual marker support/Fourier coefficients, application of noncancellation
  to those coefficients, preservation of the congruence, and both quantitative
  separation cases remain outstanding.
- Section 7: elementary prime-counting estimates, the small-primorial bound
  and the totient-deficit inequality are proved. The prime-square tail, sieve
  survivor, parameter choices, growing count range, fixed-ratio Hamming gap
  and uniform upper error estimate remain outstanding. The lower error
  estimate and its `o(ℓ)` limit are proved.
  The final diagonal implication is proved conditionally on the finite
  prefix-extension property.
- Section 8: exhaustive finite optimality and the large exact finite examples
  are not certified here.

## Complete theorem correspondence

All public names have prefix `DleenMath.LatticeSkewness.`. Private lemmas are
marked explicitly.

| File | Theorems | Correspondence |
| --- | --- | --- |
| `Basic.lean` | `distinctWindows_card_le`; `distinctWindows_not_period` | Proposition 1.3 pigeonhole assertion; Section 7 short-period contradiction used in Theorem 1.1. |
| `Cube.lean` | `increment_eq_of_face_zero`; `affine_of_face_zero` | Proposition 1.3: vanishing mixed differences imply affineness. |
| `Cube.lean` | `four_coordinate_bound` (private); `face_abs_le`; `face_eq_zero_of_mem_affineSpace`; `exists_nonzero_face` | Proposition 1.3: norm-two integral face separators. |
| `Cube.lean` | `cube_dist_ge_half`; `cube_infEDist_ge_half`; `affineSpace_dist_ge_half`; `fullCube_delta_ge_half`; `fullCube_distinctExtremalDistance_ge_half` | Proposition 1.3: Euclidean distance bound, coordinate reindexing, and the stated lower bound for `D_dist`. No de Bruijn existence assertion. |
| `Determinant.lean` | `prod_le_card_pow_of_sum_le` (private); `det_sq_le_card_pow`; `det_signNormalize`; `binary_cofactor_sq_bound` | Lemma 2.1: AM–GM on the Gram spectrum; binary row normalization; squared Hadamard bound. |
| `Cofactors.lean` | `cofactor_pairing_eq_det`; `cofactor_annihilates_rows`; `cofactor_mem_orthogonal` | Lemma 2.1: signed maximal minors give an integral separating relation. |
| `Cofactors.lean` | `signedCofactors_sq_bound`; `signedCofactors_norm_bound`; `cofactor_infEDist_lower` | Lemma 2.1: coordinate, Euclidean norm and distance bounds for a supplied nonsingular augmented block. The denominator is written `sqrt((k+2)*(k+1)^(k+1))`. |
| `Geometry.lean` | `inner_intVector`; `one_le_abs_intCast` (private); `integer_separator_dist_lower`; `integer_separator_infEDist_lower` | Lemma 2.1: integral nonzero pairings have magnitude at least one; Cauchy–Schwarz gives the distance bound. |
| `Geometry.lean` | `short_integer_point_of_impulse`; `delta_le_of_impulse` | Lemma 3.1: geometric implication from a supplied affine impulse. No construction or rank assertion. |
| `Arithmetic.lean` | `primeGaussSum_sq` | Section 4, Gauss identity at a primitive prime-order root, using Mathlib `gaussSum_sq`. |
| `Arithmetic.lean` | `cyclotomic_abs_lower`; `cyclotomic_modulus_lower` | Section 4, root-product lower bound for the two cyclotomic evaluations, including negative arguments. |
| `Arithmetic.lean` | `geometricSum_mul_neg`; `geometricSum_mul_neg_eq` | Section 4, algebraic identity giving the displayed prime-modulus quotient for odd exponents. |
| `Filters.lean` | `cyclic_sum_shift`; `cyclic_weighted_sum_shift` | Section 4: cyclic invariance of the ordinary sum and vanishing weighted sums. |
| `Filters.lean` | `cyclicFilter_zero`; `cyclicFilter_last`; `cyclicFilter_constant`; `exists_integer_cyclicFilter` | Section 4: normalized geometric filter, vanishing last coefficient, constant output and integer lifts. The weighted character and normalizing unit are explicit hypotheses. |
| `Diagonal.lean` | `not_eventuallyPeriodic_of_containsAllStrings`; `enumeratedString_surjective` (private); `exists_universal_diagonal` | Section 7 final paragraph: enumeration and diagonal extension, with increasing widths and all finite strings. The finite extension property is an explicit hypothesis. |
| `Kernel.lean` | `kernel_coordinate_dvd`; `integer_kernel_l1_lower` | Corollary 5.1 first paragraph: modular syndrome and injectivity force a large integral kernel coordinate and hence a large `ℓ¹` norm. |
| `BlockSelection.lean` | `exists_nonsingular_column_block`; `exists_row_basis_with_first`; `exists_augmented_nonsingular_block` | Lemma 2.1: retain the constant row in a basis and select distinct starts with a nonsingular augmented minor, without a full-rank assumption on the original matrix. |
| `BlockSelection.lean` | `norm_restrictCoordinates_le`; `dist_restrictCoordinates_le`; `restrictCoordinates_mem_rowSpace` | Lemma 2.1: restricting starts preserves row-space membership and contracts Euclidean distance. |
| `CofactorLower.lean` | `cofactorLower_pos`; `cofactorLower_eq`; `two_mul_pow_le_succ_pow` (private); `cofactorNormSq_monotone` (private); `cofactorLower_antitone` | Lemma 2.1: positivity, exact manuscript normalization, Bernoulli estimate and monotone rank comparison. |
| `CofactorLower.lean` | `independent_rows_dist_lower`; `binary_rowSpace_infEDist_lower`; `windowSpace_eq_integerRowSpace`; `cofactor_lower_bound`; `extremalDistance_lower_bound`; `distinctExtremalDistance_lower_bound`; `delta_pos` | The full unconditional lower bound for arbitrary-rank binary/window matrices and both extrema. Positivity also supplies the positivity assertion of Lemma 3.1. |
| `DeBruijn.lean` | `sameCycle_mul_swap_of_not_sameCycle`; `sameCycle_mono_mul_swap` | Proposition 1.3 existence: splicing two distinct transition cycles joins their orbits and preserves old orbit relations. |
| `CyclicMatching.lean` | `exists_cyclic_matching` | Proposition 1.3 existence: a connected rectangular transition relation with a matching has a single-cycle matching. |
| `FullCube.lean` | `interpolateWindow_zero` (private); `interpolateWindow_last` (private); `interpolateWindow_step` (private); `windowTransition_reachable`; `exists_cyclic_window_permutation`; `firstBit_pow_eq_coordinate` (private); `fullCube_word_exists`; `full_cube` | The full unconditional Proposition 1.3, including a de Bruijn word at every width. |
| `CyclotomicModuli.lean` | `cyclotomic_eval_dvd_geometricSum`; `odd_geometricSum` (private); `cyclotomicFactor_odd`; `cyclotomicFactor_coprime`; `cyclotomicFactors_coprime`; `cyclotomicModulus_odd`; `cyclotomicModulus_pos`; `cyclotomicModulus_lower` | Section 4 arithmetic assertions about the actual integer moduli, without squarefreeness assumptions. |
| `CRTFilter.lean` | `exists_integer_cyclicFilter_of_root`; `exists_weighted_root_CRT`; `exists_integer_cyclicFilter_CRT` | Section 4 general normalization/gluing lemmas. `LocalRoots.lean` and `FourClassFilter.lean` now discharge their local-root hypotheses for odd squarefree moduli. |
| `LowerAsymptotic.lean` | `log_cofactorLower`; `cofactorLogError_eq`; `cofactorLogError_bounds`; `cofactorLogError_div_tendsto`; `uniform_lower_asymptotic` | Theorem 1.1 lower half: exact logarithmic expression, explicit error in `[-log(ℓ+2)-1/2, 0]` for `ℓ≥1`, and a single `o(ℓ)` error valid for all `N≥ℓ+2`. No upper estimate is asserted. |
| `GaussPolynomial.lean` | `primeGaussPolynomial_aeval`; `primeGaussPolynomial_sq_congruence`; `primeGaussPolynomial_sq_eval` | Section 4 prime Gauss identity over `ℤ[X]/(Φ_p)` and in every commutative ring where `Φ_p(U)=0`. |

## Mathlib 4.36.0 investigation

The local installed source and toolchain were checked, rather than relying on
the names or statements of results from another Mathlib version.

| Machinery | Relevant local APIs / findings |
| --- | --- |
| Quadratic Gauss sums | `gaussSum_sq`, `quadraticChar`, `quadraticChar_ne_one`, `quadraticChar_isQuadratic`, `MulChar.ringHomComp_ne_one_iff`, `AddChar.zmodChar_primitive_of_primitive_root`; used in `Arithmetic.lean`. The integral congruence uses `Polynomial.cyclotomic_eq_minpoly` and `minpoly.isIntegrallyClosed_dvd`. |
| Cyclotomic polynomials and roots | `Polynomial.cyclotomic`, `cyclotomic_eq_prod_X_sub_primitiveRoots`, `cyclotomic.eval_apply_ofReal`, `Complex.card_primitiveRoots`, `IsPrimitiveRoot.norm'_eq_one`; used in the root-product estimate. `sub_one_pow_totient_le_cyclotomic_eval` exists for positive real arguments; the proved absolute-value variant also handles negative ones. |
| Finite Fourier transforms | `Mathlib.Analysis.Fourier.ZMod`: DFT, inversion and transforms of primitive Dirichlet characters. Investigated; not yet connected to the four-class/marker construction. |
| Lattices and covolumes | `Mathlib.Algebra.Module.ZLattice.Basic`, `.Covolume`, `ZLattice.covolume_eq_det`, `BilinForm.dualSubmodule` and basis duality. Investigated; the rational projection/dual-lattice identification is not proved. |
| Minkowski | `Mathlib.MeasureTheory.Group.GeometryOfNumbers` has lattice-point existence results. Investigated; not needed for the proved face or cofactor estimates. |
| Determinants and spectra | `Matrix.PosSemidef.eigenvalues_nonneg`, `IsHermitian.trace_eq_sum_eigenvalues`, `IsHermitian.det_eq_prod_eigenvalues`, `Real.geom_mean_le_arith_mean`, `Matrix.det_eq_of_forall_row_eq_smul_add_const`, `Matrix.det_mul_column`, `Matrix.det_succ_row_zero`, `RingHom.map_det`; used in `Determinant.lean` and `Cofactors.lean`. |
| Euclidean geometry | `EuclideanSpace.real_norm_sq_eq`, `abs_real_inner_le_norm`, `LinearIsometryEquiv.piLpCongrLeft`, `Metric.le_infEDist`; used in the distance proofs. |
| de Bruijn/Euler existence | No ready theorem was found. The proof here uses finite permutation cycle splicing and maximal orbit-pair count, followed by `Equiv.Perm.IsCycleOn.injOn_pow_apply`. It does not require a general directed Eulerian-tour theorem. |

Only module-scoped Lake builds are used. No shared aggregators, manuscript
files, package settings, or other workers' source files are edited.

## Previous foundation verification receipt

The root and Mathlib toolchains both read `leanprover/lean4:v4.36.0`;
`git -C .lake/packages/mathlib describe --tags --exact-match HEAD` returned
`v4.36.0`.

A temporary owned module, `DleenMath.LatticeSkewness.Verification`, inspected
every theorem constant in this namespace, including private and generated
helpers, using `Lean.collectAxioms`. It rejected any dependency outside
`propext`, `Classical.choice`, and `Quot.sound`, and rejected custom axiom
declarations. There were 45 explicit source theorems and 87 theorem constants
after elaboration. The temporary module also printed dependencies of the six
principal proved ingredients. Its source was deleted after the successful
audit so no audit commands remain in the final Lean files.

Exact output from `lake build DleenMath.LatticeSkewness.Verification`:

```text
ℹ [18270/18271] Built DleenMath.LatticeSkewness.Verification (8.2s)
info: DleenMath/LatticeSkewness/Verification.lean:5:0: Checked 87 theorem declarations, including private and generated helpers.
info: DleenMath/LatticeSkewness/Verification.lean:5:0: Axiom union: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:29:0: 'DleenMath.LatticeSkewness.fullCube_distinctExtremalDistance_ge_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:30:0: 'DleenMath.LatticeSkewness.cofactor_infEDist_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:31:0: 'DleenMath.LatticeSkewness.primeGaussSum_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:32:0: 'DleenMath.LatticeSkewness.exists_integer_cyclicFilter' depends on axioms: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:33:0: 'DleenMath.LatticeSkewness.exists_universal_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:34:0: 'DleenMath.LatticeSkewness.integer_kernel_l1_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (18271 jobs).
```

The final source scan reported:

```text
Source scan passed: 10 Lean files; no forbidden proof commands, audit commands, or trailing whitespace.
Explicit theorem declarations: 45
```

After deleting the temporary audit source, the requested entry-point command
`lake build DleenMath.LatticeSkewness` returned exit code zero with exact output:

```text
Build completed successfully (18269 jobs).
```

A successful build and standard dependencies certify the proofs that are
present. They do not fill the mathematical gaps in the inventory above.

## Current continuation verification receipt

The continuation adds 48 explicit theorem proofs, bringing the total to 93.
The temporary audit inspected 185 theorem constants, including private and
generated helpers. Every dependency was checked against exactly the permitted
set `{propext, Classical.choice, Quot.sound}`. No custom axiom declarations
were accepted. The audit source was removed after verification.

Exact output from `lake build DleenMath.LatticeSkewness.Verification`:

```text
✔ [18286/18289] Built DleenMath.LatticeSkewness (7.4s)
ℹ [18288/18289] Built DleenMath.LatticeSkewness.Verification (8.0s)
info: DleenMath/LatticeSkewness/Verification.lean:5:0: Checked 185 theorem declarations, including private and generated helpers.
info: DleenMath/LatticeSkewness/Verification.lean:5:0: Axiom union: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:29:0: 'DleenMath.LatticeSkewness.cofactor_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:30:0: 'DleenMath.LatticeSkewness.full_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:31:0: 'DleenMath.LatticeSkewness.uniform_lower_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:32:0: 'DleenMath.LatticeSkewness.cyclotomicFactors_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:33:0: 'DleenMath.LatticeSkewness.exists_integer_cyclicFilter_CRT' depends on axioms: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:34:0: 'DleenMath.LatticeSkewness.primeGaussPolynomial_sq_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (18289 jobs).
```

The source scan, excluding the removed temporary audit source, reported:

```text
Source scan passed: 19 Lean files; no forbidden proof commands, audit commands, or trailing whitespace.
Explicit theorem declarations: 93
```

New retained modules in this continuation are `BlockSelection.lean`,
`CofactorLower.lean`, `DeBruijn.lean`, `CyclicMatching.lean`, `FullCube.lean`,
`CyclotomicModuli.lean`, `CRTFilter.lean`, `LowerAsymptotic.lean`, and
`GaussPolynomial.lean`. The entry point and this coverage document were updated.
No source outside the owned entry point and directory was edited.

After removing the temporary audit source, the requested command
`lake build DleenMath.LatticeSkewness` exited zero with exact output:

```text
Build completed successfully (18287 jobs).
```

## Composite-filter and square-Hankel proof mapping
The following continuation adds 131 explicit theorem proofs. Together with
the preceding tables this lists all 224 explicit source theorem declarations
in 42 retained Lean files. Private helpers are marked explicitly.

| File | Theorems | Manuscript mapping |
| --- | --- | --- |
| `CompositeGauss.lean` | `compositeGaussSign_sq`; `compositeGaussSign_eq_one_or_neg_one`; `primitive_prime_factor` (private); `compositeGaussPolynomial_sq_aeval`; `compositeGaussPolynomial_sq_congruence`; `compositeNonunitPolynomial_aeval`; `compositeNonunitPolynomial_congruence`; `composite_gauss_identities` | Section 4: composite Gauss square and nonunit congruences over integers and arbitrary commutative residue rings. |
| `CompositeSpectrum.lean` | `compositeGaussValue_product`; `compositeNonunitValue_product`; `primeGaussSum_one` (private); `compositeGaussValue_zero_of_imprimitive`; `geometricSum_zero` (private); `compositeNonunitValue_ne_zero`; `fourClassTransform_ne_zero_of_norm` (private); `composite_fourClass_transform_ne_zero` | Section 4: every base four-class frequency occurs for odd squarefree moduli; includes imprimitive frequencies. |
| `CyclicBits.lean` | `fourClassBit_binary`; `fourClassBit_two`; `fourClassReference_natCast`; `fourClassBit_zero`; `geometricSum_eq_zero_of_unit_sub_one`; `exists_fourClass_bit_weighted_root` | Section 5: transfer of the constructed weighted root from signs to bits and every cyclic shift. |
| `CyclotomicRoots.lean` | `cyclotomic_dvd_reverse`; `cyclotomic_root_inv`; `cyclotomic_root_factor`; `cyclotomic_root_equations` | Section 4: reciprocity, inversion over rings with zero divisors, and roots in the defining residue rings. |
| `FactorSigns.lean` | `factor_zero_values`; `factor_sign_cases`; `zmod_geometric_sum`; `nonzero_zmod_sum` (private); `factorNonunitIndicator_fourier` | Section 4: actual cyclic character and zero-filling values, their sign cases and the nonunit Fourier polynomial. |
| `FourClassFilter.lean` | `four_coprime_of_odd` (private); `fourClassReference_sign`; `fourClassCRT_weight` (private); `fourClassReference_fourier`; `exists_fourClass_weighted_root`; `exists_fourClass_integer_filter` | Section 4: actual cyclic sign reference, unconditional CRT weighted root and integer filter; no root or unit certificates supplied. |
| `FourClassFourier.lean` | `fourClassSigns_sign`; `cyclic_fourier_shift`; `fourClassSigns_fourier` | Section 4: the four sign classes, their sign values, shift law and both Fourier formulas. |
| `HankelDilation.lean` | `residueEquiv_val`; `columnResidueEquiv_val`; `residue_sum_last` (private); `dilatedHankel_block_entry`; `dilated_mul_row`; `dilated_kernel_iff`; `dilated_nullity`; `integerL1_subsample_le`; `dilated_kernel_lower` | Section 5: exact residue blocks, kernel equivalence, nullity multiplication and preservation of the integer norm lower bound. |
| `JacobiNormalization.lean` | `jacobiCharacter_neg_one`; `jacobiNormalization_sq`; `jacobiCharacter_eq_factorCharacter`; `jacobiCharacter_fourier`; `jacobiGaussPolynomial_sq_congruence` | Section 4: exact global normalization to the manuscript Jacobi character, its value at minus one, and its Gauss square congruence. |
| `LocalRootAlgebra.lean` | `fourClassTransform_even`; `fourClassTransform_odd`; `isUnit_mul_sub_one_of_geometricSum`; `fourth_pow_eq_one` (private); `product_period` (private); `local_root_even`; `local_root_odd` | Section 4: algebraic local-root formulas, period equations and the unit proof for rho minus one. |
| `LocalRoots.lean` | `nonunitTransformSign_sq`; `half_period` (private); `radicand_dvd` (private); `gaussModuli_coprime`; `gaussModuli_mul`; `positiveGauss_local_root`; `negativeGauss_local_root` | Section 4: both local roots are constructed for every odd squarefree modulus, with their transforms and unit conditions proved. |
| `OffDiagonalKernel.lean` | `offDiagonal_mulVec_inl`; `offDiagonal_mulVec_inr`; `rectangular_transpose_ker_eq_bot`; `offDiagonal_nullity_one`; `offDiagonal_integer_kernel_lower` | Section 5: explicit zero-interlacing kernel equivalence, transpose injectivity, nullity one and integer kernel bound. |
| `PairFourier.lean` | `pairCharacter_apply`; `dft_character_sum` (private); `pair_fourier_injective`; `shifted_character_sum` (private); `hankel_fourier_factor`; `pair_hankel_kernel_eq_zero` | Section 5: completeness of product characters by two DFT inversions and injectivity of cyclic Hankel blocks. |
| `PolynomialFilter.lean` | `polynomial_of_cyclic_coefficients`; `finEquiv_natCast`; `exists_fourClass_polynomial_filter` | Section 4: normalized integer filter polynomial with constant coefficient one and degree at most 4m minus two. |
| `PrimeBitSpectrum.lean` | `cyclicCharacter_apply`; `cyclicCharacter_period`; `fourClassSigns_character_fourier`; `primePairBit_binary`; `primePairBit_two`; `primePairBit_zero`; `primePairSign_spectrum`; `primePairBit_spectrum`; `primePairBit_hankel_kernel_eq_zero` | Section 5: nonvanishing of both sign and bit spectra, including the constant bit frequency, and clean-block injectivity. |
| `PrimeCyclicBlock.lean` | `primePairBit_hankel_kernel_rat`; `primePairCyclicMatrix_det_ne_zero`; `primeNaturalEquiv_apply`; `primeCleanBlock_det_ne_zero` | Section 5: rational nonsingularity and reindexing to the actual consecutive clean starts. |
| `PrimeKernel.lean` | `primeCyclicBit_eq_fourClassBit`; `primeFlippedBit_eq`; `exists_prime_bit_weight`; `exists_primeRectangular_syndrome`; `primeRectangular_kernel_l1_lower` | Section 5: explicit modular syndrome of the flipped rectangular block and its integer kernel norm bound. |
| `PrimeModulus.lean` | `cyclotomicModulus_prime_eq`; `primeRectangular_kernel_l1_lower_exact` | Sections 4 and 5: the exact prime quotient formula for the modulus and the printed kernel lower bound. |
| `PrimeRectangular.lean` | `rectangular_first_coordinate_injective`; `rectangular_nullity_one`; `primeFlippedBit_binary`; `primeRectangularBlock_binary`; `primeRectangularBlock_clean`; `primeRectangularBlock_nullity`; `primeRectangularBlock_first_coordinate_injective` | Section 5: binary rectangular Hankel matrix, nonsingular clean tail, exact nullity one and injective first kernel coordinate. |
| `PrimeSpectrum.lean` | `compositeGaussPolynomial_prime`; `compositeNonunitPolynomial_prime`; `compositeGaussValue_prime`; `primeGaussValue_one` (private); `prime_fourClass_transform_ne_zero` | Section 5: all prime four-class complex frequencies are nonzero, using the Gauss identity. |
| `SquareHankel.lean` | `squareHankelWord_binary`; `squareHankelWord_nullity`; `squareHankelWord_kernel_lower`; `square_hankel_sharpness` | Corollary 5.1 in full: explicit binary Hankel word, nullity exactly d and the exact lower bound for every nonzero integer kernel vector. |
| `WeightedCRT.lean` | `prime_div_cofactor` (private); `weightedCRT_projection`; `weightedCRT_bijective`; `addChar_sum` (private); `weightedCRT_character`; `weightedCRT_fourier`; `factorCharacter_fourier` | Section 4: bijective additive CRT coordinates and factorization of the actual cyclic Fourier transform into prime Gauss sums. |
| `ZeroInterlace.lean` | `primeZeroInterlace_binary`; `primeBaseHankel_reindex`; `offDiagonal_map`; `nullity_submatrix_equiv`; `primeBaseHankel_nullity`; `primeBaseHankel_kernel_lower` | Section 5: binary square Hankel base of order 8p plus one, explicit even/odd block decomposition, nullity one and norm bound. |

## Remaining upper-construction dependencies

The following are still mathematical obligations, not supplied hypotheses
being counted as proofs:

1. Extend the proved full-period window bridge to the marked reference,
   whose number of frequencies is smaller than its period, and establish the
   sharper `dist(e₀,V)/M` projection-factor estimate. The actual unmarked
   prefix-edited construction no longer requires rank or impulse certificates.
2. Define the selector marker sequence and prove its support and Fourier
   coefficients. Apply the proved algebraic-integer noncancellation lemma,
   connect its spectrum to the proved simple roots of `K`, preserve the filter
   congruence, and prove both quantitative separation cases.
3. Complete Lemma 7.1: reciprocal-prime-square tail, progression counts,
   deletion estimates and existence of a squarefree survivor with totient
   control. Then prove the width/count parameter choices and uniform upper
   asymptotic, including the growing distinct-window range and Hamming gaps.
4. Instantiate `exists_universal_diagonal` with that actual marked extremal
   prefix-extension construction to close Corollary 1.2.

The previously recorded Section 2 projection/dual-lattice/covolume
identifications and Section 8 exhaustive finite checks also remain
unformalized. The Section 5 modulus expansion and least-norm equality under
dilation are now proved.
The numbered square-Hankel existence/nullity/norm statement itself is fully
proved by `square_hankel_sharpness`.

## Composite-filter and Hankel verification receipt

The temporary audit checked the exact list of all 224 explicit theorem names
from the retained sources, so it would fail if a new module or source theorem
were omitted from the entry point. It then checked every theorem constant in
the namespace against the permitted dependency set. Its source was removed
after the successful build.

Exact output from `lake build DleenMath.LatticeSkewness.Verification`:

```text
ℹ [18334/18335] Built DleenMath.LatticeSkewness.Verification (8.8s)
info: DleenMath/LatticeSkewness/Verification.lean:5:0: Verified all 224 explicit source theorems are imported.
info: DleenMath/LatticeSkewness/Verification.lean:5:0: Checked 506 theorem constants, including private and generated helpers.
info: DleenMath/LatticeSkewness/Verification.lean:5:0: Axiom union: [propext, Classical.choice, Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:260:0: 'DleenMath.LatticeSkewness.exists_fourClass_polynomial_filter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:261:0: 'DleenMath.LatticeSkewness.jacobiGaussPolynomial_sq_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:262:0: 'DleenMath.LatticeSkewness.composite_fourClass_transform_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: DleenMath/LatticeSkewness/Verification.lean:263:0: 'DleenMath.LatticeSkewness.square_hankel_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (18335 jobs).
```

The final source/reachability scan reported:

```text
Source scan passed: 42 Lean files; no forbidden proof commands, audit commands, or trailing whitespace.
Explicit theorem declarations: 224
Entry-point reachability passed for all 42 Lean files.
```

After removal of the temporary audit source, the final requested
`lake build DleenMath.LatticeSkewness` exited zero with exact output:

```text
Build completed successfully (18333 jobs).
```

## Prefix bridge and marker algebra continuation

This continuation does **not** complete Theorem 1.1 or Corollary 1.2.
The unconditional finite upper statements below apply to the unmarked
reference. No marked separation or asymptotic parameter-selection result is
being inferred from them. All names have prefix `DleenMath.LatticeSkewness.`

| File | Newly proved public theorems | Correspondence |
| --- | --- | --- |
| `PrefixBridge.lean` | `prefixEdit_prefix`; `prefixEdit_last`; `prefixEdit_clean`; `prefixEdit_affine_impulse_independent`; `mem_windowSpace_iff`; `prefixEdit_single_not_mem`; `prefixEdit_rows_linearIndependent`; `prefixEdit_finrank` | Arbitrary prefix edits; triangular coefficient elimination; exclusion of the first coordinate direction; full augmented affine rank. |
| `CyclicIndependence.lean` | `cyclicAffineIndependent_of_kernel` | An invertible cyclic bit matrix gives independence after replacing one row by the constant row. |
| `CompositeCyclic.lean` | `fourClassBool_bit`; `fourClassBool_cyclic_kernel`; `fourClassBool_affineIndependent` | The actual squarefree bit reference has an injective cyclic Hankel operator and discharges the affine-independence hypothesis. |
| `PrefixFilter.lean` | `intBit_cast`; `bitRow_mem_windowSpace`; `constant_mem_windowSpace`; `delta_le_of_modular_filter`; `prefixEdit_filter_difference`; `prefixEdit_delta_upper` | Exact integer division constructs the short point from a modular filter; the last prefix flip is an actual unit impulse. |
| `CompositeUpper.lean` | `exists_fourClassBool_filter`; `fourClass_prefixEdit_upper`; `exists_fourClass_upper`; `extremalDistance_upper_of_squarefree`; `extremalDistance_upper_of_prime` | Unconditional composite and prime upper constructions, fitting prescribed prefixes, full affine rank and positive `1/M` bounds for all admissible counts. |
| `MarkerPolynomial.lean` | `geometricPolynomial_monic`; `geometricPolynomial_coeff_zero`; `geometricPolynomial_natDegree`; `markerPolynomial_monic`; `markerPolynomial_natDegree`; `markerPolynomial_coeff_zero`; `complex_geometricSum_zero_iff`; `markerPolynomial_roots`; `markerPolynomial_roots_union`; `marked_annihilator`; `marked_filter_degree` | The actual marker polynomial, exact row cost, constant coefficient, monicity, root classes and filter/annihilator degree bounds. |
| `MarkerRoots.lean` | `markerPolynomial_separable`; `markerPolynomial_roots_card` | Pairwise coprime selector moduli give simple roots and exactly `e` distinct complex roots. |
| `MarkerNoncancellation.lean` | `nat_inverse_not_integral`; `algebraicInteger_noncancellation`; `rootOfUnity_noncancellation` | Algebraic-integer noncancellation for a coprime integer residue times a root of unity; application to actual Fourier coefficients remains open. |
| `SieveEstimates.lean` | `sieve_primorial_le`; `primeCounting_lower`; `primeCounting_upper`; `totient_deficit_le_prime_reciprocals` | Elementary prime-counting estimates, the small-primorial bound and the totient-deficit inequality; no sieve survivor is asserted. |
| `Primitivity.lean` | `repeated_hasPeriod`; `distinctWindows_not_hasPeriod`; `distinctWindows_primitive` | Distinct windows preclude every positive shorter finite-list period and every proper power. |
| `HankelMinimum.lean` | `dilated_kernel_embed`; `dilated_kernel_component`; `dilated_kernel_minimum`; `hankelKernelMinimum_attained` | Embedding, extraction and exact invariance of the least nonzero integral kernel norm under positive dilation. |
| `PrimeAsymptotic.lean` | `cyclotomicModulus_prime_mul`; `log_cyclotomicModulus_prime_bounds` | Exact prime modulus identity and explicit nonnegative logarithmic error bounded by `2/p²`. |

The continuation adds **64 explicit source theorem proofs**: 52 public
proofs listed above and 12 private helpers. The private source names are:

- `CompositeCyclic.lean`: `pairBit_binary`, `pairBit_two`, `pairBit_zero`, `pairBit_spectrum`.
- `MarkerPolynomial.lean`: `geometricPolynomial_eval_zero`.
- `MarkerRoots.lean`: `markerGeom_eq`, `markerGeom_eval`, `markerGeom_separable`, `markerGeom_coprime_base`, `markerGeom_coprime`.
- `SieveEstimates.lean`: `one_sub_prod_le_sum`.
- `Primitivity.lean`: `repeated_prefix`.

### Integrated build check

The entry-point build includes every one of the 54 retained Lean files.
The root and Mathlib toolchains are both `leanprover/lean4:v4.36.0`, and
Mathlib's checked-out exact Git tag is `v4.36.0`.

### Public theorem axiom check

A temporary owned `Verification.lean` checked reachability of every explicit
public source theorem, rejected custom axioms, and checked every theorem
constant in the namespace, including private and generated helpers. It
executed `#print axioms` for **all** public theorem constants, including
generated helpers. Exact summary from the successful audit build:

```text
Verified 248 explicit public source theorems are imported.
Checked 652 theorem constants including private and generated helpers.
Printed axioms for all 564 public theorem constants.
Axiom union: [propext, Quot.sound, Classical.choice]
Build completed successfully (18359 jobs).
```

No audit-build errors or warnings were emitted. The temporary audit source
and its output log were deleted after the successful check. The retained
sources contain no forbidden proof commands, audit commands or trailing
whitespace. All 54 Lean files are reachable from the entry point.

After deleting the temporary audit files, the exact requested command
`lake build DleenMath.LatticeSkewness` exited zero with no errors or warnings:

```text
✔ [18356/18357] Built DleenMath.LatticeSkewness (13s)
Build completed successfully (18357 jobs).
```

The final retained source scan confirmed 54 Lean files, 248 public and 40
private explicit theorem proofs, no forbidden commands or trailing whitespace,
and absence of the temporary audit source and log. Only the owned entry
point, this coverage ledger and the 12 new owned modules listed above were
changed by this continuation.
