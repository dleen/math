import Collatz.F3Twin.Renormalization
import Collatz.F3Twin.Avoidance
import Collatz.F3Twin.FrobeniusTime
import DleenMath.NegativeHaarDrift.Binary
import DleenMath.NegativeHaarDrift.BinaryReplay
import DleenMath.NegativeHaarDrift.BivariateSeries
import DleenMath.NegativeHaarDrift.BivariateTranscendence
import DleenMath.NegativeHaarDrift.BlockReturn
import DleenMath.NegativeHaarDrift.Coding
import DleenMath.NegativeHaarDrift.Completion
import DleenMath.NegativeHaarDrift.CompletionBridge
import DleenMath.NegativeHaarDrift.Digits
import DleenMath.NegativeHaarDrift.Drift
import DleenMath.NegativeHaarDrift.Dynamics
import DleenMath.NegativeHaarDrift.ExactBinary
import DleenMath.NegativeHaarDrift.ExactDrift
import DleenMath.NegativeHaarDrift.ExactMap
import DleenMath.NegativeHaarDrift.ExactRaw
import DleenMath.NegativeHaarDrift.FrobeniusHistory
import DleenMath.NegativeHaarDrift.GeneralExact
import DleenMath.NegativeHaarDrift.HaarCompletion
import DleenMath.NegativeHaarDrift.HaarCylinders
import DleenMath.NegativeHaarDrift.Linear
import DleenMath.NegativeHaarDrift.OddAverages
import DleenMath.NegativeHaarDrift.OddBlocks
import DleenMath.NegativeHaarDrift.OddIntercept
import DleenMath.NegativeHaarDrift.OddLinear
import DleenMath.NegativeHaarDrift.OddNormalization
import DleenMath.NegativeHaarDrift.Orbit
import DleenMath.NegativeHaarDrift.RawAlgebraic
import DleenMath.NegativeHaarDrift.RawWord
import DleenMath.NegativeHaarDrift.Returns
import DleenMath.NegativeHaarDrift.SharpOdd
import DleenMath.NegativeHaarDrift.StateTags
import DleenMath.NegativeHaarDrift.TaggedHistory
import DleenMath.NegativeHaarDrift.Ternary
import DleenMath.NegativeHaarDrift.TernaryBounds
import DleenMath.NegativeHaarDrift.TernaryGrowth
import DleenMath.NegativeHaarDrift.TernaryIntermediate
import DleenMath.NegativeHaarDrift.TernaryRate
import DleenMath.NegativeHaarDrift.TernarySquareBound

/-!
# Paper 22: polynomial Collatz maps with negative Haar drift

This entry point imports the checked polynomial orbits, sparse raw-word
complexity, raw algebraicity/nonrationality, tagged and bivariate history
transcendence, odd-prime linear bound, completion coding, local expansion,
Haar preservation and uniform cylinder law. It also includes the ternary
dichotomy and bound and the kernel-checked initial cubic binary return.

`NegativeHaarDrift/COVERAGE.md` records exact manuscript coverage and the
remaining claims. This entry point does not assert full manuscript coverage.
-/
