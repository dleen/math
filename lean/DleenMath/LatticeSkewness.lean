import DleenMath.LatticeSkewness.Diagonal
import DleenMath.LatticeSkewness.LowerAsymptotic
import DleenMath.LatticeSkewness.FullCube
import DleenMath.LatticeSkewness.JacobiNormalization
import DleenMath.LatticeSkewness.SquareHankel
import DleenMath.LatticeSkewness.CompositeSpectrum
import DleenMath.LatticeSkewness.CompositeUpper
import DleenMath.LatticeSkewness.MarkerRoots
import DleenMath.LatticeSkewness.MarkerNoncancellation
import DleenMath.LatticeSkewness.SieveEstimates
import DleenMath.LatticeSkewness.Primitivity
import DleenMath.LatticeSkewness.HankelMinimum
import DleenMath.LatticeSkewness.PrimeAsymptotic

/-!
# Extremal lattice skewness of overlapping binary windows

This is a **partial formalization**, not a proof of every result of Paper 26.
The full-cube proposition, unconditional cofactor lower bound and uniform
lower asymptotic, composite Gauss/CRT filter and full base spectrum, and
square-Hankel sharpness corollary are proved. Dilation preserves the exact
least integral kernel norm, and the prime modulus has an explicit logarithmic
error bound. The actual composite filter yields prefix-edited words with full affine rank and a positive `1/M` upper
bound simultaneously for every admissible count. The marker polynomial has
its exact degree, simple root classes, and constant term proved, and the
algebraic-integer noncancellation obstruction is available. The marked
reference spectrum, separation, sieve survivor, and asymptotic parameter
selection remain open. The infinite-word diagonal theorem still requires
the finite extremal extension construction.

See `LatticeSkewness/COVERAGE.md` for the complete manuscript inventory,
correspondence of proofs with the paper, and outstanding statements.
-/
