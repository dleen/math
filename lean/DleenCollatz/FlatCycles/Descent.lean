import DleenCollatz.FlatCycles.DescentCore

/-! # Paper 20: kernel-checked first descent through 399327 -/

namespace Collatz.FlatCycles.Descent

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A direct interval traversal avoids constructing intermediate lists. -/
def rangeCheck : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, count+1 => descendsWithin lo 278 lo && rangeCheck (lo+1) count

theorem rangeCheck_sound {lo count : ℕ} (hc : rangeCheck lo count = true)
    {n : ℕ} (hn : lo ≤ n) (hhi : n < lo+count) : descendsWithin n 278 n = true := by
  induction count generalizing lo with
  | zero => omega
  | succ count ih =>
    have hh : descendsWithin lo 278 lo = true ∧ rangeCheck (lo+1) count = true := by
      simpa only [rangeCheck, Bool.and_eq_true] using hc
    by_cases he : n = lo
    · simpa only [he] using hh.1
    · exact ih hh.2 (by omega) (by omega)

private def chunkCheck (k : ℕ) : Bool :=
  rangeCheck (2+8192*k) (min 8192 (399326-8192*k))

private theorem chunk_0 : chunkCheck 0 = true := by decide +kernel
private theorem chunk_1 : chunkCheck 1 = true := by decide +kernel
private theorem chunk_2 : chunkCheck 2 = true := by decide +kernel
private theorem chunk_3 : chunkCheck 3 = true := by decide +kernel
private theorem chunk_4 : chunkCheck 4 = true := by decide +kernel
private theorem chunk_5 : chunkCheck 5 = true := by decide +kernel
private theorem chunk_6 : chunkCheck 6 = true := by decide +kernel
private theorem chunk_7 : chunkCheck 7 = true := by decide +kernel
private theorem chunk_8 : chunkCheck 8 = true := by decide +kernel
private theorem chunk_9 : chunkCheck 9 = true := by decide +kernel
private theorem chunk_10 : chunkCheck 10 = true := by decide +kernel
private theorem chunk_11 : chunkCheck 11 = true := by decide +kernel
private theorem chunk_12 : chunkCheck 12 = true := by decide +kernel
private theorem chunk_13 : chunkCheck 13 = true := by decide +kernel
private theorem chunk_14 : chunkCheck 14 = true := by decide +kernel
private theorem chunk_15 : chunkCheck 15 = true := by decide +kernel
private theorem chunk_16 : chunkCheck 16 = true := by decide +kernel
private theorem chunk_17 : chunkCheck 17 = true := by decide +kernel
private theorem chunk_18 : chunkCheck 18 = true := by decide +kernel
private theorem chunk_19 : chunkCheck 19 = true := by decide +kernel
private theorem chunk_20 : chunkCheck 20 = true := by decide +kernel
private theorem chunk_21 : chunkCheck 21 = true := by decide +kernel
private theorem chunk_22 : chunkCheck 22 = true := by decide +kernel
private theorem chunk_23 : chunkCheck 23 = true := by decide +kernel
private theorem chunk_24 : chunkCheck 24 = true := by decide +kernel
private theorem chunk_25 : chunkCheck 25 = true := by decide +kernel
private theorem chunk_26 : chunkCheck 26 = true := by decide +kernel
private theorem chunk_27 : chunkCheck 27 = true := by decide +kernel
private theorem chunk_28 : chunkCheck 28 = true := by decide +kernel
private theorem chunk_29 : chunkCheck 29 = true := by decide +kernel
private theorem chunk_30 : chunkCheck 30 = true := by decide +kernel
private theorem chunk_31 : chunkCheck 31 = true := by decide +kernel
private theorem chunk_32 : chunkCheck 32 = true := by decide +kernel
private theorem chunk_33 : chunkCheck 33 = true := by decide +kernel
private theorem chunk_34 : chunkCheck 34 = true := by decide +kernel
private theorem chunk_35 : chunkCheck 35 = true := by decide +kernel
private theorem chunk_36 : chunkCheck 36 = true := by decide +kernel
private theorem chunk_37 : chunkCheck 37 = true := by decide +kernel
private theorem chunk_38 : chunkCheck 38 = true := by decide +kernel
private theorem chunk_39 : chunkCheck 39 = true := by decide +kernel
private theorem chunk_40 : chunkCheck 40 = true := by decide +kernel
private theorem chunk_41 : chunkCheck 41 = true := by decide +kernel
private theorem chunk_42 : chunkCheck 42 = true := by decide +kernel
private theorem chunk_43 : chunkCheck 43 = true := by decide +kernel
private theorem chunk_44 : chunkCheck 44 = true := by decide +kernel
private theorem chunk_45 : chunkCheck 45 = true := by decide +kernel
private theorem chunk_46 : chunkCheck 46 = true := by decide +kernel
private theorem chunk_47 : chunkCheck 47 = true := by decide +kernel
private theorem chunk_48 : chunkCheck 48 = true := by decide +kernel

private theorem all_chunks (k : Fin 49) : chunkCheck k = true := by
  fin_cases k
  · exact chunk_0
  · exact chunk_1
  · exact chunk_2
  · exact chunk_3
  · exact chunk_4
  · exact chunk_5
  · exact chunk_6
  · exact chunk_7
  · exact chunk_8
  · exact chunk_9
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
  · exact chunk_20
  · exact chunk_21
  · exact chunk_22
  · exact chunk_23
  · exact chunk_24
  · exact chunk_25
  · exact chunk_26
  · exact chunk_27
  · exact chunk_28
  · exact chunk_29
  · exact chunk_30
  · exact chunk_31
  · exact chunk_32
  · exact chunk_33
  · exact chunk_34
  · exact chunk_35
  · exact chunk_36
  · exact chunk_37
  · exact chunk_38
  · exact chunk_39
  · exact chunk_40
  · exact chunk_41
  · exact chunk_42
  · exact chunk_43
  · exact chunk_44
  · exact chunk_45
  · exact chunk_46
  · exact chunk_47
  · exact chunk_48

/-- Paper 20, Section 3: all starts `2..399327` descend within 278 steps. -/
theorem first_descent {n : ℕ} (hn : 2 ≤ n) (hnmax : n ≤ 399327) :
    ∃ k ≤ 278, 0 < fastStep^[k] n ∧ fastStep^[k] n < n := by
  let j := (n-2)/8192
  have hj : j < 49 := by dsimp [j]; omega
  have hcheck := all_chunks ⟨j, hj⟩
  have hlo : 2+8192*j ≤ n := by dsimp [j]; omega
  have hhi : n < 2+8192*j+min 8192 (399326-8192*j) := by dsimp [j]; omega
  have hh := rangeCheck_sound hcheck hlo hhi
  exact descendsWithin_sound (by omega) hh

end Collatz.FlatCycles.Descent
