import DleenCollatz.PrescribedContinuations.Basic
import DleenCollatz.PrescribedContinuations.Counting
import DleenCollatz.PrescribedContinuations.PeakFibres
import DleenCollatz.PrescribedContinuations.Encoder
import DleenCollatz.PrescribedContinuations.CanonicalEncoder
import DleenCollatz.PrescribedContinuations.AffineSystems
import DleenCollatz.PrescribedContinuations.MixedShapes
import DleenCollatz.PrescribedContinuations.BugeaudTransfer
import DleenCollatz.PrescribedContinuations.Hankel
import DleenCollatz.PrescribedContinuations.HankelRankOne
import DleenCollatz.PrescribedContinuations.DigitFamilies
import DleenCollatz.PrescribedContinuations.RankArithmetic
import DleenCollatz.PrescribedContinuations.BinaryGaps
import DleenCollatz.PrescribedContinuations.DensityTwoThirds
import DleenCollatz.PrescribedContinuations.FirstParityHistogram
import DleenCollatz.PrescribedContinuations.FirstParityHistogramData
import DleenCollatz.PrescribedContinuations.SeventeenFortiethsCertificate
import DleenCollatz.PrescribedContinuations.AlternatingSchedules
import DleenCollatz.PrescribedContinuations.FiniteGrowth

/-!
# Paper 25: formally verified components

All declarations are in `Collatz.PrescribedContinuations`. This is a partial
formalization of `25-prescribed-collatz-continuations-horizon/paper.tex`.

* `Basic`: actual signed parity cylinders for every odd increment; cleared
  affine identities, the converse integrality criterion, unique canonical
  representatives, reflection, positive canonical endpoint bounds, and the
  exact restart/no-fresh-quotient obstruction. It also checks the concrete
  mixed and nine-step block constants and the appendix's conjugacy.
* `Counting`: the exact deletion-coefficient gain `log₂(2p)-ξ`, its strict
  improvement criterion, the excess-horizon exponent identity, quantitative
  pointwise loss conversion, event/projection relative-error transfer,
  Vandermonde's fixed-total convolution, and the ternary-complement polynomial
  and positive exponent. Pointwise analytic inequalities are explicit inputs
  wherever consumed; the off-critical slice law itself is not proved.
* `EightGapCertificateData`, `EightGapCertificate`, `Encoder`,
  `CanonicalEncoder`: a kernel-checked covering of all 13122 ternary units
  modulo `3^9` by eight positive inverse gaps of total cost at most 21;
  arbitrary positive lifts and repeated groups; conversion to actual parity
  cylinders and canonical endpoint covering; prescribed-word occurrence under
  the exact `3^(8B) ≥ 2^(t+1)` budget for prefixes of length `21B`, weight `8B`.
  The stored integers are witnesses only; each is checked with `decide +kernel`.
* `PeakFibres`: finite compatible-gap prefix counting from a uniform Syracuse
  cylinder peak bound, with an unconditional `r=8/15` instantiation from the
  existing library. The `1637/2500` specialization explicitly assumes the
  sharper peak estimate, which the imported library does not yet prove.
  `BinaryGaps` supplies the separate binary-word/reversed-gap bridge.
* `BinaryGaps`: mutually inverse binary-word and reversed-positive-gap
  encodings, with the initial-zero slack and zero-weight case; compatibility
  with the actual signed endpoint cylinder; binary endpoint fibre bounds
  from an arbitrary peak estimate, and an unconditional `8/15` corollary.
* `DensityTwoThirds`: the exact `2^38 ≤ 3^24` encoder budget; a distinct
  canonical start for every suffix of a fixed weight; at least `2^(m/1000)`
  starts for every prescribed word of length at most `0.32m`, for both signs,
  on `k = floor(2m/3)` once `m ≥ 10000`. The same count holds for `m ≥ 20000`
  throughout the integer band `|3k-2m| ≤ floor(m/1000)`, so in particular
  eventually along any sequence of slices with `k/m → 2/3`.
* `FirstParityHistogram`: the mod-nine hand bound and exact limiting arc
  enclosure for both signs and both ensembles; the universal reduced head
  histogram invariant, sliding update, half-period symmetry, and exact
  rational truncation enclosure.
* `FirstParityHistogramData`: the kernel-checked strict arc margins at
  depths 5 through 9, covering every exponent, and the eventual
  `[5/16,11/16]` enclosure at density `2/3` for both signs and both
  ensembles.
* `SeventeenFortiethsCertificate` verifies the stronger eventual
  `[17/40,23/40]` enclosure on a common set of exactly 2,194 classes
  of `m + 1` modulo 4,374 for both signs and both ensembles.
* `AffineSystems`, `MixedShapes`: integral coprime affine path criteria,
  exact restarts and source uniqueness, the positive fixed-point obstruction,
  exact finite-group translated counts and uniform-majorant obstructions,
  and the Fibonacci count of complete `U=111`, `V=110111` tilings in duration.
* `Hankel`, `HankelRankOne`: the general zero-rank and full cumulative
  counts, the exact `q²` cumulative and `q²-1` exact rank-one counts in every
  square size at least two, and the rational determinant/rank example `11011`.
  The rank-one classification and its parameter bijection are proved over
  every field, including characteristic two. Intermediate ranks at least
  two remain unproved.
* `DigitFamilies`: closed digit-constraint families, extension of every local
  prefix, exact `2^f(s)` prefix counts, the two-schedule factor-two enclosure
  conditional on the schedule free counts, and a mechanical schedule with
  exactly `2^⌊ps⌋` prefixes for every `0 ≤ p < 1`.
* `AlternatingSchedules`: an explicit paired free-digit rule for arbitrary
  zero-interval requests, gated by recovery of the opposite schedule; the
  exact factor-two prefix enclosure at every finite horizon for target
  `floor(ps)`; closedness, exact recovery counts in request-free gaps, and
  realization of every zero interval begun after opposite-class recovery.
  An infinite geometric arrangement of the required Hankel windows and its
  uniform integer-source growth are not proved.
* `FiniteGrowth`: injection of canonical sources into actual parity words,
  the binomial bound for every exact slice, and a finite binomial-sum upper
  bound for actual sustained-growth starts above any positive cutoff. This
  uses the necessary endpoint inequality `M rate^m < 3^k`, not the stronger
  ballot asymptotics or the manuscript's sustained-fibre constant.
* `RankArithmetic`: the appendix's shifted recurrence, nonzero sources, full
  homogeneous denominator divisibility, and exponential entrance-size bound
  for an all-zero block, for both signs; forward absolute growth and the
  corresponding all-zero-window bound on the original source, with offset
  cost included. Arbitrary integral Hankel annihilators give denominator
  divisibility and a source obstruction with explicit nonvanishing premise.
  Short-filter extraction and nonvanishing are not asserted.
* `BugeaudTransfer`: an explicit `BugeaudTheorem2` hypothesis structure for the
  numerical `c₁` specialization used in `path:bugeaud`, and a proof transferring
  it to `K log H (log(3s))²`, without independence or sign restrictions.

## Remaining paper-level gaps

The many-scale Fourier/sampling development and full off-critical/critical
slice laws, general beyond-horizon counting asymptotics,
the sharp `1637/2500` peak input, the affine
power-saving and sustained-growth asymptotics, the arbitrary
intermediate-rank Hankel enumeration, the short-filter construction and
nonvanishing needed for the general rank-deficit theorem, the infinite
alternating Hankel schedules with uniform source growth, and the
critical-density Fourier/descent transfers remain unproved here.
Bugeaud's theorem itself remains an explicit external hypothesis. No
unproved input is installed as an instance.
-/
