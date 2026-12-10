import DleenMath.IntervalEndpoints.Core
import DleenMath.IntervalEndpoints.Moving
import DleenMath.IntervalEndpoints.SparseCongruenceUnconditional
import DleenMath.IntervalEndpoints.Canonical
import DleenMath.IntervalEndpoints.Prescribed
import DleenMath.IntervalEndpoints.SparseWords
import DleenMath.IntervalEndpoints.Explicit
import DleenMath.IntervalEndpoints.Repetitions
import DleenMath.IntervalEndpoints.ReturnWords
import DleenMath.IntervalEndpoints.Counts

import DleenMath.IntervalEndpoints.Balanced
import DleenMath.IntervalEndpoints.CanonicalErrors
import DleenMath.IntervalEndpoints.CollisionBounds
import DleenMath.IntervalEndpoints.SmallBase
import DleenMath.IntervalEndpoints.SparseBoundary
import DleenMath.IntervalEndpoints.OddCountGaps
import DleenMath.IntervalEndpoints.GapHeights
import DleenMath.IntervalEndpoints.MorseSigns
import DleenMath.IntervalEndpoints.MorseProducts
import DleenMath.IntervalEndpoints.PeriodicGaps
import DleenMath.IntervalEndpoints.MorseGaps
import DleenMath.IntervalEndpoints.MorseCertificate
import DleenMath.IntervalEndpoints.MahlerNishioka
import DleenMath.IntervalEndpoints.SturmianEarlyRepeat
import DleenMath.IntervalEndpoints.RotationShift
import DleenMath.IntervalEndpoints.MorsePadicValue
import DleenMath.IntervalEndpoints.ArithmeticProgressionGaps
import DleenMath.IntervalEndpoints.MahlerTwoAdicCertificate
import DleenMath.IntervalEndpoints.OddCountBlock

/-!
# Paper 18: exact interval endpoints and near repetitions

This entry point includes finite balanced mechanical representations, the
complete 4/3 balanced-prefix and six-tile height bounds, canonical-error
arithmetic, and kernel-checked 5/2 collision-transfer bounds. Labelled sparse
words, their actual collision probabilities and continuous/discrete sixteenth
Fourier moments are identified, including attainable boundary laws. The finite sparse
congruence `lem:sparse` is proved from the `S`-adic Subspace Theorem, so the moving-start
theorem `thm:moving` is unconditional (`moving_start_unconditional`).
The two-gap quadratic nonvanishing/order lemma is complete. Signed early-repeat
height/exclusion estimates, convergent Morse products and paired values, the
Morse sign/calendar periodicity criteria, the eventually-plus rational-start
branch, and the bounded scaled-orbit exclusion are included. Nishioka proves
transcendence of the formal all-minus function. Real Morse products and paired
values at `1/q`, for integer `q ≥ 2` and infinitely many negative signs, are
transcendental by the complexity criterion. The primitive all-minus certificate
is lifted from its finite prefix to the infinite formal series.
For mechanical words the repeat-to-calendar conversion and the resulting
height estimate are proved. The 71/100 witness is proved at rational scales
above twice the period denominator and in the separated-approximant case.
The AP telescope gives a finite two-adic approximation at the exact calendar
length. The Morse calendar has a unique two-adic orbit, and its odd-denominator
rational realization is equivalent to rationality of the two-adic product.
Cofactors, the lift to two-adic substitution, and the local-to-real numerator
obstruction are proved. The general early-repeat theorem, the AP determinant
estimate, modular zero-set identification, and exclusion of the unbounded
nonperiodic Morse case remain open. See `IntervalEndpoints/COVERAGE.md`.
-/
