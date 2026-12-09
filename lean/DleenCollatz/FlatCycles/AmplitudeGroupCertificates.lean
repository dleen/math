import DleenCollatz.FlatCycles.AmplitudeGroupBatch4

/-! # Opaque assembly of the four grouped amplitude certificate batches -/
namespace Collatz.FlatCycles.AmplitudeGroups

def pieces : List Piece := batch1++(batch2++(batch3++batch4))

/-- All 2654 comparisons, assembled without reevaluating their checkers. -/
theorem all_groups_checked : checkPieces 65537 pieces = true := by
  unfold pieces
  apply batch1_prepend
  apply batch2_prepend
  apply batch3_prepend
  apply batch4_prepend
  decide +kernel

/-- Unconditional exclusion over the complete grouped interval. -/
theorem grouped_amplitude {R : ℕ} [NeZero R] (C : OddCycle R) (hR : R ≠ 1)
    (hlo : 65537 ≤ R) (hhi : R < 2^60) : (243/100 : ℝ) < C.amplitude :=
  checkPieces_sound pieces 65537 all_groups_checked R inferInstance hlo hhi C hR

end Collatz.FlatCycles.AmplitudeGroups
