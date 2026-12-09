import DleenMath.IntervalEndpoints.Core

/-!
# Elementary finite parts of the Mahler certificate

The kernel checks the displayed primitive all-minus identity, the complete
bad-window graph for the final row, and the multiplier margin through 29.
This file does not identify the modular determinant zero set with these
bad windows, or supply the 2-adic Diophantine estimate.
-/
namespace DleenMath.IntervalEndpoints
open Polynomial
open scoped BigOperators

/-- The final-row bad-window set listed in the manuscript. -/
def mahlerBadWindow (w : Fin 128) : Prop :=
  w.val % 64 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 32, 33, 34, 35, 48, 49] : List ℕ)

instance (w : Fin 128) : Decidable (mahlerBadWindow w) := by
  unfold mahlerBadWindow
  infer_instance

/-- Sliding a seven-sign window by one position. -/
def mahlerWindowNext (w : Fin 128) (b : Bool) : Fin 128 :=
  ⟨w.val / 2 + if b then 64 else 0, by split_ifs <;> omega⟩

/-- Rank from simultaneous indegree-zero deletions after removing `0 → 0`. -/
def mahlerWindowRank (w : Fin 128) : ℕ :=
  match w.val with
  | 4 | 5 | 6 | 7 | 68 | 69 | 70 | 71 => 0
  | 2 | 3 | 34 | 35 | 66 | 67 | 98 | 99 => 1
  | 1 | 17 | 33 | 49 | 65 | 81 | 97 | 113 => 2
  | 0 => 3
  | 64 => 4
  | 32 | 96 => 5
  | 16 | 48 | 80 | 112 => 6
  | _ => 0

/-- All 256 candidate edges are checked, including both possible new signs. -/
theorem mahler_bad_graph_rank :
    ∀ w : Fin 128, ∀ b : Bool, mahlerBadWindow w →
      mahlerBadWindow (mahlerWindowNext w b) →
      (w ≠ 0 ∨ mahlerWindowNext w b ≠ 0) →
      mahlerWindowRank w < mahlerWindowRank (mahlerWindowNext w b) := by
  decide

/-- The exact seven simultaneous-deletion layer sizes in the final row. -/
theorem mahler_bad_graph_layers :
    (List.range 7).map (fun r => ((Finset.univ : Finset (Fin 128)).filter
      (fun w => mahlerBadWindow w ∧ mahlerWindowRank w = r)).card) =
      [8, 8, 8, 1, 1, 2, 4] := by
  decide

/-- Every retained vertex has one of the seven certified ranks. -/
theorem mahler_bad_graph_rank_bound :
    ∀ w : Fin 128, mahlerBadWindow w → mahlerWindowRank w ≤ 6 := by
  decide

/-- An infinite path of bad windows must eventually be the all-plus window.
This isolates the exact finite-graph implication from the missing determinant
zero-set calculation. -/
theorem mahler_bad_windows_eventually_zero (w : ℕ → Fin 128) (b : ℕ → Bool)
    (hbad : ∀ n, mahlerBadWindow (w n))
    (hnext : ∀ n, w (n + 1) = mahlerWindowNext (w n) (b n)) :
    ∃ N, ∀ n ≥ N, w n = 0 := by
  classical
  have hstrict (n : ℕ) (hn : w n ≠ 0) :
      mahlerWindowRank (w n) < mahlerWindowRank (w (n + 1)) := by
    rw [hnext]
    exact mahler_bad_graph_rank (w n) (b n) (hbad n)
      (by rw [← hnext]; exact hbad (n + 1)) (Or.inl hn)
  have hmono : Monotone (fun n => mahlerWindowRank (w n)) := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases hn : w n = 0 ∧ w (n + 1) = 0
    · simp only [hn.1, hn.2, le_refl]
    · apply le_of_lt
      rw [hnext]
      apply mahler_bad_graph_rank (w n) (b n) (hbad n)
        (by rw [← hnext]; exact hbad (n + 1))
      by_cases hz : w n = 0
      · right
        intro h
        exact hn ⟨hz, by rw [hnext]; exact h⟩
      · exact Or.inl hz
  let seen := (Finset.range 7).filter (fun r => ∃ n, mahlerWindowRank (w n) = r)
  have hmem (n : ℕ) : mahlerWindowRank (w n) ∈ seen := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by have := mahler_bad_graph_rank_bound (w n) (hbad n); omega), n, rfl⟩
  have hnonempty : seen.Nonempty := ⟨_, hmem 0⟩
  obtain ⟨N, hN⟩ := (Finset.mem_filter.mp (Finset.max'_mem seen hnonempty)).2
  refine ⟨N, ?_⟩
  intro n hn
  by_contra hz
  have hinc := hstrict n hz
  have htop := Finset.le_max' seen (mahlerWindowRank (w (n + 1))) (hmem (n + 1))
  have hlow := hmono hn
  change mahlerWindowRank (w N) ≤ mahlerWindowRank (w n) at hlow
  rw [hN] at hlow
  omega

/-- The final numerical margin covers every multiplier up to 29. -/
theorem mahler_multiplier_margin (p : ℕ) (hp : p ≤ 29) : p ^ 16 < 2 ^ 79 := by
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hp 16) (by norm_num)

/-- The all-minus four-sign polynomial in the primitive identity. -/
noncomputable def mahlerMinusPolynomial : ℤ[X] :=
  (1 - X) * (1 - X ^ 2) * (1 - X ^ 4) * (1 - X ^ 8)

/-- The explicit bidegree-(3,3) auxiliary expression from the manuscript. -/
noncomputable def mahlerMinusAuxiliary (U : ℤ[X]) : ℤ[X] :=
  (-117 + 220 * X + 192 * X ^ 2 - 352 * X ^ 3) +
    (393 - 89 * X - 696 * X ^ 2 - 112 * X ^ 3) * U +
    (-307 - 426 * X + 41 * X ^ 2 + 188 * X ^ 3) * U ^ 2 +
    (31 + 167 * X + 109 * X ^ 2 + 61 * X ^ 3) * U ^ 3

/-- The exact remainder above degree fifteen; no determinant calculation
or external arithmetic oracle is used. -/
noncomputable def mahlerMinusRemainder : ℤ[X] :=
    (1472) * X ^ 0 +
    (132) * X ^ 1 +
    (-1296) * X ^ 2 +
    (548) * X ^ 3 +
    (-1596) * X ^ 4 +
    (956) * X ^ 5 +
    (2936) * X ^ 6 +
    (-292) * X ^ 7 +
    (-3888) * X ^ 8 +
    (348) * X ^ 9 +
    (2032) * X ^ 10 +
    (-900) * X ^ 11 +
    (3748) * X ^ 12 +
    (-1996) * X ^ 13 +
    (-5144) * X ^ 14 +
    (2276) * X ^ 15 +
    (2510) * X ^ 16 +
    (110) * X ^ 17 +
    (-104) * X ^ 18 +
    (-538) * X ^ 19 +
    (-2382) * X ^ 20 +
    (1022) * X ^ 21 +
    (2368) * X ^ 22 +
    (-966) * X ^ 23 +
    (-272) * X ^ 24 +
    (-370) * X ^ 25 +
    (-440) * X ^ 26 +
    (538) * X ^ 27 +
    (230) * X ^ 28 +
    (18) * X ^ 29 +
    (-160) * X ^ 30 +
    (-74) * X ^ 31 +
    (61) * X ^ 32

private theorem mahler_minus_expansion :
    mahlerMinusAuxiliary mahlerMinusPolynomial =
      -944 * X ^ 15 + mahlerMinusRemainder * X ^ 16 := by
  unfold mahlerMinusAuxiliary mahlerMinusPolynomial mahlerMinusRemainder
  ring

/-- All sixteen coefficients in the displayed primitive identity are
checked by polynomial normalization inside the kernel. -/
theorem mahler_minus_coefficient_certificate :
    ∀ n : Fin 16, (mahlerMinusAuxiliary mahlerMinusPolynomial).coeff n =
      if n.val = 15 then -944 else 0 := by
  intro n
  fin_cases n <;> rw [mahler_minus_expansion] <;> norm_num [coeff_mul_X_pow']

/-- The literal polynomial congruence modulo `X^16`. -/
theorem mahler_minus_primitive_identity :
    (X : ℤ[X]) ^ 16 ∣ mahlerMinusAuxiliary mahlerMinusPolynomial + 944 * X ^ 15 := by
  refine ⟨mahlerMinusRemainder, ?_⟩
  rw [mahler_minus_expansion]
  ring

end DleenMath.IntervalEndpoints
