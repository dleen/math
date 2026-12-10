import DleenMath.AlgebraicBaseComplexityUnconditional
import DleenMath.SubspaceBiluAdapter

/-!
# Paper 01: unconditional coherence results

Entry module for the unconditional coherence results of Paper 01 (`thm:coherence`,
Theorem 4.1(3)). The proofs are in the final section of
`DleenMath.AlgebraicBaseComplexityUnconditional`, so that they lie in the default build graph:

* `hasSum_of_eventuallyPeriodic`, `coherence_of_eventuallyPeriodic`: eventually periodic words
  are coherent at every contracting completion, with an explicit common value in `K`.
* `AperiodicSubspaceCoherenceInput`, `subspaceCoherenceInput_of_aperiodic`,
  `subspaceCoherenceInput_iff_aperiodic`: `SubspaceCoherenceInput` is equivalent to its
  restriction to words that are not eventually periodic.
* `CoherentAt`, `SubspaceCoherenceInput.coherentAt`,
  `no_overlap_iff_low_complexity_transcendence_of_coherentAt`: Theorem 4.1(3) at a single base
  and alphabet, from coherence there.
* `coherentAt_integerBase`, `no_overlap_iff_low_complexity_transcendence_unconditional_integerBase`:
  for `K = ℚ`, `F = ℝ`, `t = 1/b` and digits in `{0, …, b-1}`, coherence and Theorem 4.1(3) hold
  unconditionally, by the Adamczewski–Bugeaud theorem `tendsto_factorComplexity_div_atTop`.

The general aperiodic core is not proved: the Rauzy-collapse/chunk assembly for an arbitrary
low-complexity word, the character-group formal vanishing (`lem:vanishing`), and the cut height
bound. `DleenMath.SubspaceBiluAdapter.integer_subspace_theorem` gives the integer-vector `S`-adic
Subspace Theorem over `ℚ`. That is the form the rational-base case of `lem:vanishing` needs.
-/
