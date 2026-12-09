import DleenCollatz.TiltedSyracuseLaws.Decoding
import DleenCollatz.TiltedSyracuseLaws.RootLaw
import DleenCollatz.TiltedSyracuseLaws.Potential
import DleenCollatz.TiltedSyracuseLaws.ExpectedEnvelope
import DleenCollatz.TiltedSyracuseLaws.Consumer

/-!
# Paper P12: tilted 3-adic Syracuse laws

Formalized against Lean 4.36.0 / Mathlib v4.36.0. All submodules and dependencies
are local or Mathlib; no companion-repository module is imported.

## Checked paper statements

* `lem:decode`: `Decoding.displayed_numerator`, `numerator_odd`, `numerator_pos`,
  `decode_last_gap`, `decode`, and `triple_injective`. The numerator is identified
  with the displayed rational sum, not merely an unrelated recursive encoding.
  Oddness and positivity correctly require a nonempty word.
* `lem:transfer`: `Transfer.transfer_mass`, `transfer_uniformLift`,
  `variation_transfer_le`, `variation_transfer_eq_of_nonneg`; the first-digit
  identities are `RootLaw.root_mass_zero`, `root_mass_even`, `root_mass_odd`.
  These use arbitrary `PMF ℕ+` and the actual quotients `ZMod (3^n)`.
* `lem:monotone`: `Information.information_eq_finiteInformationOf` identifies
  the quotient chi-square with the mean conditional-digit chi-square.
  `information_nonneg`, `information_le_two`, `information_succ_le`,
  `information_antitone`, `information_eq_zero_tail` give all finite claims.
* `lem:consumer`(a): `EntropyConsumer.cylinderEntropy_increment` and
  `cylinderEntropy_increment_bounds`; summable information also bounds the
  finite entropies and makes them converge (`cylinderEntropy_converges`).
* The infinite law for every `PMF ℕ+`: `InfiniteLaw.pathLaw` is the Kolmogorov
  projective limit of the actual finite laws. `pathLaw_marginal` and
  `pathLaw_compatible` identify its marginals and almost-sure inverse-limit
  support. `PadicLaw.law` realizes it as a Borel probability on `PadicInt 3`;
  `law_marginal` and `eq_law_of_marginals` give the exact cylinders and uniqueness.
  This constructs the measure through its cylinders; a separate explicit
  almost-sure infinite-gap-series random variable is not used.
* `lem:consumer`(b), for these actual laws and arbitrary normalized additive Haar
  measure: `DensityMartingale.W_martingale`, `W_uniformIntegrable`, `W_converges`,
  `absolutelyContinuous_of_summable_information`, `DensityEntropy.entropy_eq_limit`,
  `finiteEntropyDensity`, and `Consumer.summable_information_consumer`.
  The last theorem includes density normalization, finite entropy, a.e./L¹
  convergence, the exact KL entropy difference and its information-tail bound,
  and the paper's sharp `sqrt (2 * tail)` L¹ estimate. Zero-reference support is
  proved in `Consumer.density_support`. `Pinsker.integral_abs_sub_sq_le` proves
  the general probability-density Pinsker inequality without an L² premise.
  The consumer is not separately generalized here to every Borel probability
  unrelated to a positive-gap PMF.
* `lem:envelope`(a): `Envelope.simplexMaximum`, `oneHeavy_attains`.
  Part (b): `f_le_barf`, `barf_le_line`, `barf_concave`, `barf_antitone`,
  `barf_zero`, `barf_one`. Part (c): `g_concave`, `g_monotone`, `g_zero`,
  `g_mem_entropy_range`, with dilation supplied by `LogScale.concave_dilation_le`.
  Part (d), for any probability space: `ExpectedEnvelope.expected_entropy_le_barf`.
* The carry-aware finite convolution bound in `lem:product`(a):
  `DigitRefinement.finiteInformationOf_addition_le`. The lower-residue carry is
  explicit; no independence of posterior digits is postulated.
* `thm:interval`, complete scalar assertion including an exponent above one:
  `Interval.scalar_interval`, `Potential.Phi_one_eq_linearIntegralValue`,
  `interval_scalar_Phi`, `interval_scalar_summable_exponent`. The exact endpoint
  `68753/125000` is covered by a proportional rational conductor and an analytic
  monotonicity proof; all logarithm certificates are kernel-checked rational bounds.
* The last scalar assertion of `thm:criterion`:
  `Potential.exists_exponent_gt_one` (proved directly by concave dilation).
  `ScaleCriterion.isBigO_of_full_integral` and `summable_of_full_integral` prove
  the analytic averaging implication, with `LogScale.RawRowLowerBound` explicit.
  This is the continuous averaging argument cited by the paper, not a proof of
  its separate quantitative discrete `lem:averaging`.
* The secondary quarter scalar certificate recorded after `cor:quarter`:
  `Potential.quarter_scalar_41_40`, at `(c,κ)=(101/40,41/40)`.
* `prop:collision`: `Collision.cylinderEnergy_ge_pow` for arbitrary gap PMFs;
  `Geometric.gapCollision_eq`, `geometric_cylinderEnergy_ge` give exactly
  `s₂=θ/(2-θ)` and `‖W_n‖₂² ≥ (3θ/(2-θ))^n` for the actual geometric PMF.
  `geometric_energy_unbounded` proves the finite-energy obstruction for `θ>1/2`.
  `HaarDensity.integral_W_sq`, `energy_le_density_square`, and
  `geometric_no_L2_density` identify the actual Haar square integrals and prove
  Theorem D(a): the infinite law has no Haar L² density when `θ>1/2`.
* `prop:commute`: `Transfer.transfer_increment`, `variation_increment_antitone`.
* The root law, initial information and root entropy constants are computed
  from the actual geometric source: `RootLaw.quarter_root_mass`,
  `quarter_information_zero`, `quarter_cylinderEntropy_one` (`K₁` of `lem:root`).
  At the critical fair parameter, `fair_root_mass`, `fair_cylinderEnergy_one`,
  `fair_information_zero`, and `fair_cylinderEntropy_one` give exactly
  `(0,1/3,2/3)`, `5/3`, `2/3`, and `(2/3) log 2`.

## Remaining obligations

The stationary-law prefix entropy row needed to apply `thm:criterion` is still
unproved. Consequently the unconditional absolute-continuity conclusions of
`thm:criterion` / `thm:interval` and `cor:quarter`'s actual-law rate are not
claimed here. The exact `27/25` scalar certificate is also absent; the checked
quarter scalar certificate remains `41/40`. No conclusion about summability
of the actual law's information is inferred solely from scalar inequalities.

The quantitative discrete `lem:averaging`, critical fair-law asymptotic
obstruction (`prop:fair`), exact dipole norm and absence
of uniform contraction (`prop:dipole`, `prop:nocontract`), entropy dimension
(`thm:dim`), root-conditional entropy symmetry beyond the computed `K₁`, uniform
child caps and the `41/72` information bound (`lem:root`, `lem:cap`,
`lem:smallness`), and resonant Fourier limits (`prop:resonant`) remain unproved.
The fair root normalization checks above do not prove critical energy growth
or L² nonexistence at `θ=1/2`.
-/

namespace Collatz.TiltedSyracuseLaws

export Decoding (decode displayed_numerator numerator_odd numerator_pos decode_last_gap
  triple_injective)
export Transfer (transfer_mass transfer_uniformLift variation_transfer_le
  variation_transfer_eq_of_nonneg transfer_increment variation_increment_antitone)
export Information (information_eq_finiteInformationOf information_nonneg information_le_two
  information_succ_le information_antitone information_eq_zero_tail)
export EntropyConsumer (cylinderEntropy_increment cylinderEntropy_increment_bounds
  cylinderEntropy_converges)
export Potential (interval_scalar_Phi interval_scalar_summable_exponent
  exists_exponent_gt_one quarter_scalar_41_40)
export Collision (cylinderEnergy_ge_pow)
export PadicLaw (law_marginal eq_law_of_marginals)
export DensityMartingale (W_martingale W_uniformIntegrable W_converges
  absolutelyContinuous_of_summable_information)
export DensityEntropy (finiteEntropyDensity)
export Consumer (summable_information_consumer)
export HaarDensity (geometric_no_L2_density)

end Collatz.TiltedSyracuseLaws
