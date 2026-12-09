import DleenCollatz.WholeDescentBenford.Corollaries
import DleenCollatz.WholeDescentBenford.Deterministic
import DleenCollatz.WholeDescentBenford.Prefix

/-!
# Paper 23: whole-descent Benford statistics

This module is a **partial formalization**, not an unconditional verification of
all the main theorems of Paper 23.

Unconditional results:
* the positive attained odd minimum, distinctness through its first occurrence;
* the common shortcut/Syracuse minimum, the actual Syracuse stopping index,
  its odd-count dictionary, and exact halving-prefix stability of valuation averages;
* the ternary log-floor identity and its cycle corollary;
* exact matched-base logarithmic identities for all three maps, reciprocal
  correction bounds, and the exact Syracuse logarithmic product formula;
* the finite additive/window budget and two-limit transfer mechanism;
* the positive geometric product probability space and exact centering convention;
* finite-word marginalization, the parity/residue dictionary, and positive-density
  restriction, including nonempty progression/cylinder intersections;
* unconditional weighted Erdős–Turán (including empty restrictions), and
  finite-frequency reduction to the literal joint discrepancy;
* thin-source transfer through a sieve domination estimate and coupled stability;
* distinct-state reciprocal packing and logarithmic correction variation;
* character variation, Weyl/geometric and Abel bounds, signed small-divisor
  spacing and harmonic summation, and lossless integer-cutoff construction;
* the in-tree exponent-ten lower bound and an unconditional uniform
  `N^(-1/11) (log N)^2` interval-discrepancy rate for distinct shortcut segments;
* exact coupled-prefix lookahead and the interlaced `4jHσ²` assembly from
  per-residue Doob bounds; the probabilistic per-residue bounds remain inputs;
* the rational sharp-exponent calculation and exponent-parametric optimization.

Explicit unresolved analytic obligations:
* constructing the stopped-window exceptional-event estimates from frequency-zero
  landing comparisons, minimum tails, and the geometric prefix coupling;
* per-residue martingale/Doob estimates, sample-size divergence, marked Fourier-mode convergence,
  and the odd-octave-to-natural-density transfer used to discharge those inputs;
* Rhin's specific exponent 7.616 and the ordinary/base-6 and Syracuse/base-2
  quantitative rotation adapters. The checked exponent-ten shortcut rate does
  not assert the sharper paper exponent;
* source sieve/coalescence estimates and discarded unbounded valuation-block control.

Thus `joint_law_of_marked_fourier`, `valuation_ergodicity_of_centered_controls`,
`JointLaw.thin`, and the sharp `discrepancy_rate_of_real_cutoff` are conditional reductions.
Their required hypotheses remain in their types and are never hidden as axioms.
See the submodule docstrings and `STATUS.md` for the coverage map.
-/
