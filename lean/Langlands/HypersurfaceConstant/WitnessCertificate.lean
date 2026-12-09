import Langlands.HypersurfaceConstant.WitnessArithmetic

/-! The three closed kernel reductions for the 462 inclusion–exclusion coefficients. -/

namespace Langlands.HypersurfaceConstant

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem witness_slice_first :
    batchInclusion 0 154 = ((witnessCoefficients.drop 0).take 154).map (↑· : ℕ → ℤ) := by
  decide +kernel

theorem witness_slice_second :
    batchInclusion 154 154 = ((witnessCoefficients.drop 154).take 154).map (↑· : ℕ → ℤ) := by
  decide +kernel

theorem witness_slice_third :
    batchInclusion 308 154 = ((witnessCoefficients.drop 308).take 154).map (↑· : ℕ → ℤ) := by
  decide +kernel

end Langlands.HypersurfaceConstant
