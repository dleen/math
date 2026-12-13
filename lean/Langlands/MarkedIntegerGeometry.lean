import Langlands.MarkedArea
import Langlands.MarkedCopies
import Langlands.MarkedDerivative
import Langlands.MarkedHeckeOrbit
import Langlands.MarkedLabels
import Langlands.MarkedNewton
import Langlands.MarkedPairRank
import Langlands.MarkedRigidity
import Langlands.MarkedRowDecoder
import Langlands.MarkedSecants
import Langlands.MarkedShiftTensor

/-!
# Marked Integer Geometry Research Notes

Umbrella module assembling the 11 Lean 4 (`v4.36.0`) modules accompanying the
research notes in `research/integer-geometry/`:

- `MarkedArea`: Alternating lift for simultaneous derivative and reconstruction,
  norm inequalities, and decoder.
- `MarkedCopies`: Graph packing, carry substitution, rank budget, and repeat-rate
  optimization for the many-match argument.
- `MarkedDerivative`: Simultaneous interpolation and cancellation between the
  two marked-derivative problems.
- `MarkedHeckeOrbit`: Dimension lower bound for a rational cyclic operator span.
- `MarkedLabels`: Quantitative weight recovery from tests on bounded binary labels.
- `MarkedNewton`: Reduced Newton window and three-power exclusion.
- `MarkedPairRank`: Pairwise product independence and word-complexity telescoping.
- `MarkedRigidity`: Propagation of a quadratic branch law via tensor squares.
- `MarkedRowDecoder`: Fixed row operation and exact decoder ideal `(2^d)`.
- `MarkedSecants`: Transported secants and translated determinant separation.
- `MarkedShiftTensor`: Local tensor identities and wire-dimension bounds.
-/
