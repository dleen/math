import DleenCollatz.FlatCycles.Certificates
import DleenCollatz.FlatCycles.RotationArc

/-! # The 32-jump oscillation certificate

The following cell proofs use exact floors on all 32 half-open cells. The
rational slope bracket proves their order; no sampled phases are used.
-/
namespace Collatz.FlatCycles.Oscillation32
open scoped BigOperators
open RotationArc
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem cell_0 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (0 - 0*b) ≤ x) (hxhi : x < (46 - 29*b)) :
    rotationSum b 32 x = 32*x+496*b-771 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_1 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (46 - 29*b) ≤ x) (hxhi : x < (27 - 17*b)) :
    rotationSum b 32 x = 32*x+496*b-772 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_2 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (27 - 17*b) ≤ x) (hxhi : x < (8 - 5*b)) :
    rotationSum b 32 x = 32*x+496*b-773 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_3 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (8 - 5*b) ≤ x) (hxhi : x < (35 - 22*b)) :
    rotationSum b 32 x = 32*x+496*b-774 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_4 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (35 - 22*b) ≤ x) (hxhi : x < (16 - 10*b)) :
    rotationSum b 32 x = 32*x+496*b-775 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_5 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (16 - 10*b) ≤ x) (hxhi : x < (43 - 27*b)) :
    rotationSum b 32 x = 32*x+496*b-776 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_6 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (43 - 27*b) ≤ x) (hxhi : x < (24 - 15*b)) :
    rotationSum b 32 x = 32*x+496*b-777 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_7 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (24 - 15*b) ≤ x) (hxhi : x < (5 - 3*b)) :
    rotationSum b 32 x = 32*x+496*b-778 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_8 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (5 - 3*b) ≤ x) (hxhi : x < (32 - 20*b)) :
    rotationSum b 32 x = 32*x+496*b-779 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_9 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (32 - 20*b) ≤ x) (hxhi : x < (13 - 8*b)) :
    rotationSum b 32 x = 32*x+496*b-780 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_10 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (13 - 8*b) ≤ x) (hxhi : x < (40 - 25*b)) :
    rotationSum b 32 x = 32*x+496*b-781 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_11 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (40 - 25*b) ≤ x) (hxhi : x < (21 - 13*b)) :
    rotationSum b 32 x = 32*x+496*b-782 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_12 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (21 - 13*b) ≤ x) (hxhi : x < (2 - 1*b)) :
    rotationSum b 32 x = 32*x+496*b-783 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_13 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (2 - 1*b) ≤ x) (hxhi : x < (48 - 30*b)) :
    rotationSum b 32 x = 32*x+496*b-784 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (47 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_14 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (48 - 30*b) ≤ x) (hxhi : x < (29 - 18*b)) :
    rotationSum b 32 x = 32*x+496*b-785 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (28 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_15 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (29 - 18*b) ≤ x) (hxhi : x < (10 - 6*b)) :
    rotationSum b 32 x = 32*x+496*b-786 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (9 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_16 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (10 - 6*b) ≤ x) (hxhi : x < (37 - 23*b)) :
    rotationSum b 32 x = 32*x+496*b-787 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (36 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_17 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (37 - 23*b) ≤ x) (hxhi : x < (18 - 11*b)) :
    rotationSum b 32 x = 32*x+496*b-788 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (17 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_18 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (18 - 11*b) ≤ x) (hxhi : x < (45 - 28*b)) :
    rotationSum b 32 x = 32*x+496*b-789 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (44 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_19 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (45 - 28*b) ≤ x) (hxhi : x < (26 - 16*b)) :
    rotationSum b 32 x = 32*x+496*b-790 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (25 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_20 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (26 - 16*b) ≤ x) (hxhi : x < (7 - 4*b)) :
    rotationSum b 32 x = 32*x+496*b-791 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (6 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_21 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (7 - 4*b) ≤ x) (hxhi : x < (34 - 21*b)) :
    rotationSum b 32 x = 32*x+496*b-792 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (33 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_22 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (34 - 21*b) ≤ x) (hxhi : x < (15 - 9*b)) :
    rotationSum b 32 x = 32*x+496*b-793 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (14 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_23 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (15 - 9*b) ≤ x) (hxhi : x < (42 - 26*b)) :
    rotationSum b 32 x = 32*x+496*b-794 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (41 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_24 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (42 - 26*b) ≤ x) (hxhi : x < (23 - 14*b)) :
    rotationSum b 32 x = 32*x+496*b-795 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (22 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_25 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (23 - 14*b) ≤ x) (hxhi : x < (4 - 2*b)) :
    rotationSum b 32 x = 32*x+496*b-796 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_26 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (4 - 2*b) ≤ x) (hxhi : x < (50 - 31*b)) :
    rotationSum b 32 x = 32*x+496*b-797 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (49 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_27 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (50 - 31*b) ≤ x) (hxhi : x < (31 - 19*b)) :
    rotationSum b 32 x = 32*x+496*b-798 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (30 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (50 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_28 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (31 - 19*b) ≤ x) (hxhi : x < (12 - 7*b)) :
    rotationSum b 32 x = 32*x+496*b-799 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (11 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (50 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_29 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (12 - 7*b) ≤ x) (hxhi : x < (39 - 24*b)) :
    rotationSum b 32 x = 32*x+496*b-800 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (38 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (50 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_30 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (39 - 24*b) ≤ x) (hxhi : x < (20 - 12*b)) :
    rotationSum b 32 x = 32*x+496*b-801 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (19 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (50 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

private theorem cell_31 {b x : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    (hxlo : (20 - 12*b) ≤ x) (hxhi : x < 1) :
    rotationSum b 32 x = 32*x+496*b-802 := by
  have h0 : ⌊x+0*b⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h1 : ⌊x+1*b⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h2 : ⌊x+2*b⌋ = (4 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h3 : ⌊x+3*b⌋ = (5 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h4 : ⌊x+4*b⌋ = (7 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h5 : ⌊x+5*b⌋ = (8 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h6 : ⌊x+6*b⌋ = (10 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h7 : ⌊x+7*b⌋ = (12 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h8 : ⌊x+8*b⌋ = (13 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h9 : ⌊x+9*b⌋ = (15 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h10 : ⌊x+10*b⌋ = (16 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h11 : ⌊x+11*b⌋ = (18 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h12 : ⌊x+12*b⌋ = (20 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h13 : ⌊x+13*b⌋ = (21 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h14 : ⌊x+14*b⌋ = (23 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h15 : ⌊x+15*b⌋ = (24 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h16 : ⌊x+16*b⌋ = (26 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h17 : ⌊x+17*b⌋ = (27 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h18 : ⌊x+18*b⌋ = (29 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h19 : ⌊x+19*b⌋ = (31 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h20 : ⌊x+20*b⌋ = (32 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h21 : ⌊x+21*b⌋ = (34 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h22 : ⌊x+22*b⌋ = (35 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h23 : ⌊x+23*b⌋ = (37 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h24 : ⌊x+24*b⌋ = (39 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h25 : ⌊x+25*b⌋ = (40 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h26 : ⌊x+26*b⌋ = (42 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h27 : ⌊x+27*b⌋ = (43 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h28 : ⌊x+28*b⌋ = (45 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h29 : ⌊x+29*b⌋ = (46 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h30 : ⌊x+30*b⌋ = (48 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  have h31 : ⌊x+31*b⌋ = (50 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_ofNat]
    constructor <;> linarith
  simp only [rotationSum, Finset.sum_range_succ, Finset.sum_range_zero, Int.fract]
  norm_num only [Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
  push_cast
  ring

/-- The explicit 32 disjoint cells give uniform upper and lower envelopes. -/
theorem envelope {b : ℝ} (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -(9267/15601 : ℝ) < rotationSum b 32 x-(496*b-771) ∧
      rotationSum b 32 x-(496*b-771) < 73651/31867 := by
  by_cases h0 : x < 46-29*b
  · have he := cell_0 hlo hhi (by linarith) h0
    constructor <;> linarith
  by_cases h1 : x < 27-17*b
  · have he := cell_1 hlo hhi (by linarith [h0]) h1
    constructor <;> linarith
  by_cases h2 : x < 8-5*b
  · have he := cell_2 hlo hhi (by linarith [h1]) h2
    constructor <;> linarith
  by_cases h3 : x < 35-22*b
  · have he := cell_3 hlo hhi (by linarith [h2]) h3
    constructor <;> linarith
  by_cases h4 : x < 16-10*b
  · have he := cell_4 hlo hhi (by linarith [h3]) h4
    constructor <;> linarith
  by_cases h5 : x < 43-27*b
  · have he := cell_5 hlo hhi (by linarith [h4]) h5
    constructor <;> linarith
  by_cases h6 : x < 24-15*b
  · have he := cell_6 hlo hhi (by linarith [h5]) h6
    constructor <;> linarith
  by_cases h7 : x < 5-3*b
  · have he := cell_7 hlo hhi (by linarith [h6]) h7
    constructor <;> linarith
  by_cases h8 : x < 32-20*b
  · have he := cell_8 hlo hhi (by linarith [h7]) h8
    constructor <;> linarith
  by_cases h9 : x < 13-8*b
  · have he := cell_9 hlo hhi (by linarith [h8]) h9
    constructor <;> linarith
  by_cases h10 : x < 40-25*b
  · have he := cell_10 hlo hhi (by linarith [h9]) h10
    constructor <;> linarith
  by_cases h11 : x < 21-13*b
  · have he := cell_11 hlo hhi (by linarith [h10]) h11
    constructor <;> linarith
  by_cases h12 : x < 2-1*b
  · have he := cell_12 hlo hhi (by linarith [h11]) h12
    constructor <;> linarith
  by_cases h13 : x < 48-30*b
  · have he := cell_13 hlo hhi (by linarith [h12]) h13
    constructor <;> linarith
  by_cases h14 : x < 29-18*b
  · have he := cell_14 hlo hhi (by linarith [h13]) h14
    constructor <;> linarith
  by_cases h15 : x < 10-6*b
  · have he := cell_15 hlo hhi (by linarith [h14]) h15
    constructor <;> linarith
  by_cases h16 : x < 37-23*b
  · have he := cell_16 hlo hhi (by linarith [h15]) h16
    constructor <;> linarith
  by_cases h17 : x < 18-11*b
  · have he := cell_17 hlo hhi (by linarith [h16]) h17
    constructor <;> linarith
  by_cases h18 : x < 45-28*b
  · have he := cell_18 hlo hhi (by linarith [h17]) h18
    constructor <;> linarith
  by_cases h19 : x < 26-16*b
  · have he := cell_19 hlo hhi (by linarith [h18]) h19
    constructor <;> linarith
  by_cases h20 : x < 7-4*b
  · have he := cell_20 hlo hhi (by linarith [h19]) h20
    constructor <;> linarith
  by_cases h21 : x < 34-21*b
  · have he := cell_21 hlo hhi (by linarith [h20]) h21
    constructor <;> linarith
  by_cases h22 : x < 15-9*b
  · have he := cell_22 hlo hhi (by linarith [h21]) h22
    constructor <;> linarith
  by_cases h23 : x < 42-26*b
  · have he := cell_23 hlo hhi (by linarith [h22]) h23
    constructor <;> linarith
  by_cases h24 : x < 23-14*b
  · have he := cell_24 hlo hhi (by linarith [h23]) h24
    constructor <;> linarith
  by_cases h25 : x < 4-2*b
  · have he := cell_25 hlo hhi (by linarith [h24]) h25
    constructor <;> linarith
  by_cases h26 : x < 50-31*b
  · have he := cell_26 hlo hhi (by linarith [h25]) h26
    constructor <;> linarith
  by_cases h27 : x < 31-19*b
  · have he := cell_27 hlo hhi (by linarith [h26]) h27
    constructor <;> linarith
  by_cases h28 : x < 12-7*b
  · have he := cell_28 hlo hhi (by linarith [h27]) h28
    constructor <;> linarith
  by_cases h29 : x < 39-24*b
  · have he := cell_29 hlo hhi (by linarith [h28]) h29
    constructor <;> linarith
  by_cases h30 : x < 20-12*b
  · have he := cell_30 hlo hhi (by linarith [h29]) h30
    constructor <;> linarith
  have he := cell_31 hlo hhi (by linarith [h30]) hx1
  constructor <;> linarith

private theorem rotationSum_fract (b x : ℝ) :
    rotationSum b 32 (Int.fract x) = rotationSum b 32 x := by
  apply Finset.sum_congr rfl
  intro j _
  exact Int.fract_fract_add x (j*b)

/-- The exact certificate printed in the paper, valid at every pair of real phases. -/
theorem oscillation_certificate {b : ℝ}
    (hlo : (50508/31867 : ℝ) < b) (hhi : b < 24727/15601) (x y : ℝ) :
    |rotationSum b 32 x-rotationSum b 32 y| < (1444340740/497157067 : ℝ) := by
  have hx := envelope hlo hhi (Int.fract_nonneg x) (Int.fract_lt_one x)
  have hy := envelope hlo hhi (Int.fract_nonneg y) (Int.fract_lt_one y)
  rw [rotationSum_fract] at hx hy
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem slope_of_power_comparisons {p q p' q' : ℕ}
    (hq : 0 < q) (hq' : 0 < q')
    (h₁ : (2 : ℕ)^p < 3^q) (h₂ : (3 : ℕ)^q' < 2^p') :
    (p : ℝ)/q < Real.log 3/Real.log 2 ∧ Real.log 3/Real.log 2 < (p' : ℝ)/q' := by
  have h₁R : (2 : ℝ)^p < 3^q := by exact_mod_cast h₁
  have h₂R : (3 : ℝ)^q' < 2^p' := by exact_mod_cast h₂
  have hlog₁ := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 2) p) h₁R
  have hlog₂ := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 3) q') h₂R
  rw [Real.log_pow, Real.log_pow] at hlog₁ hlog₂
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  constructor
  · apply (lt_div_iff₀ hL).mpr
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hqR).mpr
    linarith only [hlog₁]
  · apply (div_lt_iff₀ hL).mpr
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ hq'R).mpr
    linarith only [hlog₂]

/-- Certification of the logarithmic slope bracket from integer power comparisons. -/
theorem log_slope_bracket :
    (50508/31867 : ℝ) < Real.log 3/Real.log 2 ∧
      Real.log 3/Real.log 2 < (24727/15601 : ℝ) := by
  simpa only [Nat.cast_ofNat] using slope_of_power_comparisons
    (by decide : 0 < 31867) (by decide : 0 < 15601)
    Certificates.arc_slope_powers.1 Certificates.arc_slope_powers.2

/-- The special logarithmic rotation has oscillation strictly below three. -/
theorem log_slope_oscillation (x y : ℝ) :
    |rotationSum (Real.log 3/Real.log 2) 32 x-
      rotationSum (Real.log 3/Real.log 2) 32 y| < 3 :=
  (oscillation_certificate log_slope_bracket.1 log_slope_bracket.2 x y).trans (by norm_num)

/-- The corresponding occupation estimate, with its exact half-open endpoint convention. -/
theorem left_arc_visits (x : ℝ) (m : ℕ) :
    (leftArcVisitCount (Real.log 3/Real.log 2)
      (Int.fract (-(32 : ℝ)*(Real.log 3/Real.log 2))) x m : ℝ) <
      m*Int.fract (-(32 : ℝ)*(Real.log 3/Real.log 2))+3 := by
  have he := leftArcVisitCount_sub_expected (Real.log 3/Real.log 2) x 32 m
  have hb := log_slope_oscillation
    (x+(m : ℝ)*(Real.log 3/Real.log 2)) x
  linarith [(abs_lt.mp hb).2]

end
end Collatz.FlatCycles.Oscillation32
