import DleenMath.WeightedDivisionFlags.Controls

/-! A rank certificate for the actual 17-flag mask.  Both matrix certificates are
checked by Lean's kernel.  No external rank computation is trusted. -/

namespace DleenMath.WeightedDivisionFlags

def recordEdge17 (j : Fin 18) : ZMod 3 :=
  (if 0 < j.val then (recordMask17[j.val - 1]! : ZMod 3) else 0) -
    (if j.val < 17 then (recordMask17[j.val]! : ZMod 3) else 0)

/-- The zero-padded summation-by-parts path matrix of the literal mask. -/
def recordMatrix17 : Matrix (Fin 19) (Fin 19) (ZMod 3) := fun i j =>
  if h : i.val + 1 = j.val then recordEdge17 ⟨i.val, by omega⟩ else
    if h : j.val + 1 = i.val then -recordEdge17 ⟨j.val, by omega⟩ else 0

def recordPivots17 : Fin 16 → Fin 19 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18]

def recordMinor17 : Matrix (Fin 16) (Fin 16) (ZMod 3) :=
  recordMatrix17.submatrix recordPivots17 recordPivots17

def recordMinorInverse17 : Matrix (Fin 16) (Fin 16) (ZMod 3) := fun i j =>
  if (i.val, j.val) ∈ ([(0, 1), (2, 3), (3, 0), (4, 7), (5, 4), (7, 6),
    (8, 11), (9, 8), (10, 13), (11, 10), (13, 8), (13, 12), (15, 14)] : List (ℕ × ℕ))
    then 1 else
  if (i.val, j.val) ∈ ([(0, 3), (1, 0), (3, 2), (4, 5), (6, 7), (7, 4),
    (8, 9), (8, 13), (10, 11), (11, 8), (12, 13), (13, 10), (14, 15)] : List (ℕ × ℕ))
    then 2 else 0

def recordReconstruction17 : Matrix (Fin 16) (Fin 19) (ZMod 3) := fun i j =>
  if recordPivots17 i = j then 1 else
  if j.val = 9 ∧ (recordPivots17 i).val = 5 then -1 else
  if j.val = 9 ∧ (recordPivots17 i).val = 7 then 1 else
  if j.val = 16 ∧ (recordPivots17 i).val = 10 then 1 else
  if j.val = 16 ∧ (recordPivots17 i).val = 12 then -1 else
  if j.val = 16 ∧ (recordPivots17 i).val = 14 then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recordMinor17_inverse_certificate :
    recordMinorInverse17 * recordMinor17 = 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recordMatrix17_factorization_certificate :
    recordMatrix17.submatrix id recordPivots17 * recordReconstruction17 = recordMatrix17 := by
  decide

/-- Exact alternating rank 16 asserted in Example `ex:17-flag`. -/
theorem recordMask17_rank : recordMatrix17.rank = 16 := by
  have hminor : 16 ≤ recordMinor17.rank := by
    have h := Matrix.rank_mul_le_right recordMinorInverse17 recordMinor17
    rw [recordMinor17_inverse_certificate, Matrix.rank_one, Fintype.card_fin] at h
    exact h
  have hlower : 16 ≤ recordMatrix17.rank :=
    hminor.trans (Matrix.rank_submatrix_le _ _ _)
  have hupper : recordMatrix17.rank ≤ 16 := by
    rw [← recordMatrix17_factorization_certificate]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  omega

end DleenMath.WeightedDivisionFlags
