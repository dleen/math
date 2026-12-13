import Langlands.MarkedIntegerGeometry
import Langlands.SyracuseReversePrediction

/-!
# Axiom Audit for Research Note Lean 4 Modules

Covers the 12 standalone Lean 4 modules accompanying `research/integer-geometry/`
and `research/ternary-reverse-prediction/`. Every audited theorem depends strictly
on Lean's standard axioms `{propext, Classical.choice, Quot.sound}` (or a subset
thereof).
-/

-- research/integer-geometry/
#print axioms MarkedArea.shear
#print axioms MarkedArea.push
#print axioms MarkedArea.push_sheared
#print axioms MarkedArea.decoder
#print axioms MarkedArea.contract
#print axioms MarkedArea.lower
#print axioms MarkedArea.upper

#print axioms MarkedCopies.missed_bound
#print axioms MarkedCopies.copy_carry
#print axioms MarkedCopies.rank_budget
#print axioms MarkedCopies.first_repeat

#print axioms MarkedDerivative.commute
#print axioms MarkedDerivative.read_sub
#print axioms MarkedDerivative.boundary

#print axioms MarkedHeckeOrbit.cyclo_two
#print axioms MarkedHeckeOrbit.factor
#print axioms MarkedHeckeOrbit.dimension

#print axioms MarkedLabels.split
#print axioms MarkedLabels.recover
#print axioms MarkedLabels.vanishing

#print axioms MarkedNewton.reduced_window
#print axioms MarkedNewton.no_three

#print axioms MarkedPairRank.extension_independent
#print axioms MarkedPairRank.triangular
#print axioms MarkedPairRank.telescope

#print axioms MarkedRigidity.propagate
#print axioms MarkedRigidity.product_propagate
#print axioms MarkedRigidity.branch_law

#print axioms MarkedRowDecoder.outputs
#print axioms MarkedRowDecoder.necessary
#print axioms MarkedRowDecoder.exact_ideal

#print axioms MarkedSecants.transported
#print axioms MarkedSecants.eliminate
#print axioms MarkedSecants.dyadic
#print axioms MarkedSecants.pivot
#print axioms MarkedSecants.two_breaks

#print axioms MarkedShiftTensor.scale_untouched
#print axioms MarkedShiftTensor.overlap
#print axioms MarkedShiftTensor.reads_of_isolated
#print axioms MarkedShiftTensor.mask_factor
#print axioms MarkedShiftTensor.wire_bound
#print axioms MarkedShiftTensor.mask_converse

-- research/ternary-reverse-prediction/
#print axioms Langlands.SyracuseReversePrediction.endpoint_only
#print axioms Langlands.SyracuseReversePrediction.count_le
#print axioms Langlands.SyracuseReversePrediction.extend
#print axioms Langlands.SyracuseReversePrediction.wrong_vote
#print axioms Langlands.SyracuseReversePrediction.mistake_bound
#print axioms Langlands.SyracuseReversePrediction.reverse_prediction
