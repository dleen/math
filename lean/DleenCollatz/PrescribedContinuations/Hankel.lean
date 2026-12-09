import Mathlib

/-!
# Paper 25: exact finite-field Hankel base cases

The arbitrary-size zero-rank and full cumulative counts, and the complete
two-square distribution, are proved. The general intermediate-rank Daykin
enumeration and the arithmetic rank-deficit theorem are not asserted here.
-/

namespace Collatz.PrescribedContinuations

open Finset Matrix

def hankelMatrix {K : Type*} (n : ℕ) (e : Fin (2*n+1) → K) :
    Matrix (Fin (n+1)) (Fin (n+1)) K :=
  fun i j => e ⟨i.val+j.val, by omega⟩

theorem hankel_injective {K : Type*} (n : ℕ) :
    Function.Injective (hankelMatrix (K := K) n) := by
  intro e f h
  funext k
  let i : Fin (n+1) := ⟨min k.val n, by omega⟩
  let j : Fin (n+1) := ⟨k.val-min k.val n, by omega⟩
  have hk : (⟨i.val+j.val, by omega⟩ : Fin (2*n+1)) = k := by
    apply Fin.ext
    dsimp [i,j]
    omega
  have h' := congrFun (congrFun h i) j
  simpa only [hankelMatrix, hk] using h'

theorem matrix_rank_zero_iff {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ K) : M.rank = 0 ↔ M = 0 := by
  classical
  constructor
  · intro h
    rw [Matrix.rank_eq_finrank_span_cols] at h
    have hs := Submodule.finrank_eq_zero.mp h
    ext i j
    have hc : M.col j ∈ Submodule.span K (Set.range M.col) :=
      Submodule.subset_span ⟨j,rfl⟩
    rw [hs, Submodule.mem_bot] at hc
    exact congrFun hc i
  · rintro rfl
    exact Matrix.rank_zero

noncomputable def hankelCumulativeCount (K : Type*) [Field K] [Fintype K]
    (n r : ℕ) : ℕ := by
  classical
  exact (univ.filter fun e : Fin (2*n+1) → K => (hankelMatrix n e).rank ≤ r).card

/-- The rank-zero case `q^0 = 1` holds in every nonempty square size. -/
theorem hankel_cumulative_zero (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    hankelCumulativeCount K n 0 = 1 := by
  classical
  have hz (e : Fin (2*n+1) → K) : (hankelMatrix n e).rank ≤ 0 ↔ e = 0 := by
    rw [Nat.le_zero, matrix_rank_zero_iff]
    constructor
    · intro h
      apply hankel_injective n
      exact h
    · rintro rfl
      rfl
  have he : (univ.filter fun e : Fin (2*n+1) → K => (hankelMatrix n e).rank ≤ 0) = {0} := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hz]
  unfold hankelCumulativeCount
  rw [he]
  exact card_singleton _

/-- At full rank the cumulative count is `q^(2n-1)`, not `q^(2n)`
(with the square size written here as `n+1`). -/
theorem hankel_cumulative_full (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    hankelCumulativeCount K n (n+1) = (Fintype.card K)^(2*n+1) := by
  classical
  have h (e : Fin (2*n+1) → K) : (hankelMatrix n e).rank ≤ n+1 :=
    Matrix.rank_le_width _
  simp [hankelCumulativeCount,h]

def hankelTwo {K : Type*} (a b c : K) : Matrix (Fin 2) (Fin 2) K := !![a,b;b,c]

theorem hankelTwo_rank_le_one {K : Type*} [Field K] (a b c : K) :
    (hankelTwo a b c).rank ≤ 1 ↔ a*c = b^2 := by
  classical
  constructor
  · intro h
    by_contra he
    have hdet : (hankelTwo a b c).det ≠ 0 := by
      simpa [hankelTwo, Matrix.det_fin_two, pow_two, sub_eq_zero] using he
    have hr := Matrix.rank_of_det_ne_zero hdet
    simp only [Fintype.card_fin] at hr
    omega
  · intro h
    by_cases ha : a = 0
    · have hb : b = 0 := by
        have : b^2 = 0 := by simpa [ha] using h.symm
        simpa only [sq_eq_zero_iff] using this
      subst a
      subst b
      have he : hankelTwo (0 : K) 0 c = Matrix.vecMulVec ![0,1] ![0,c] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hankelTwo,Matrix.vecMulVec]
      rw [he]
      exact Matrix.rank_vecMulVec_le _ _
    · have hc : c = b^2/a := (eq_div_iff ha).mpr (by simpa [mul_comm] using h)
      have he : hankelTwo a b c = Matrix.vecMulVec ![a,b] ![1,b/a] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hankelTwo,Matrix.vecMulVec,hc,pow_two]
        all_goals field_simp [ha]
      rw [he]
      exact Matrix.rank_vecMulVec_le _ _

private noncomputable def singularTripleEquiv (K : Type*) [Field K] [DecidableEq K] :
    {v : K × K × K // v.1*v.2.2 = v.2.1^2} ≃ K ⊕ ({a : K // a ≠ 0} × K) where
  toFun v := if h : v.val.1 = 0 then Sum.inl v.val.2.2 else
    Sum.inr (⟨v.val.1,h⟩,v.val.2.1)
  invFun v := match v with
    | .inl c => ⟨(0,0,c), by simp⟩
    | .inr ab => ⟨(ab.1.val,ab.2,ab.2^2/ab.1.val), by
      field_simp [ab.1.property]⟩
  left_inv v := by
    rcases v with ⟨⟨a,b,c⟩,h⟩
    by_cases ha : a = 0
    · have hb : b = 0 := by
        have : b^2 = 0 := by simpa [ha] using h.symm
        simpa only [sq_eq_zero_iff] using this
      subst a
      subst b
      simp
    · have hc : c = b^2/a := (eq_div_iff ha).mpr (by simpa [mul_comm] using h)
      simp [ha,hc]
  right_inv v := by
    rcases v with c | ⟨⟨a,ha⟩,b⟩
    · simp
    · simp [ha]

/-- The complete `r=1<n=2` finite-field Hankel count is `q²`. -/
theorem hankelTwo_cumulative_count (K : Type*) [Field K] [Fintype K] :
    Fintype.card {v : K × K × K // (hankelTwo v.1 v.2.1 v.2.2).rank ≤ 1} =
      (Fintype.card K)^2 := by
  classical
  let E : {v : K × K × K // (hankelTwo v.1 v.2.1 v.2.2).rank ≤ 1} ≃
      {v : K × K × K // v.1*v.2.2 = v.2.1^2} :=
    Equiv.subtypeEquivRight fun v => hankelTwo_rank_le_one _ _ _
  rw [Fintype.card_congr (E.trans (singularTripleEquiv K)), Fintype.card_sum,
    Fintype.card_prod]
  have hcard : Fintype.card {a : K // a ≠ 0} = Fintype.card K-1 := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [hcard]
  have hq : 0 < Fintype.card K := Fintype.card_pos
  have hsub : Fintype.card K-1+1 = Fintype.card K := Nat.sub_add_cancel hq
  nlinarith

/-- The concrete word `11011` witnesses that reduction modulo two can
strictly lower Hankel rank: the rational determinant is `-2`. -/
theorem rational_binary_hankel_determinant :
    (!![(1 : ℚ),1,0;1,0,1;0,1,1] : Matrix (Fin 3) (Fin 3) ℚ).det = -2 := by
  norm_num [Matrix.det_fin_three]

theorem rational_binary_hankel_rank :
    (!![(1 : ℚ),1,0;1,0,1;0,1,1] : Matrix (Fin 3) (Fin 3) ℚ).rank = 3 := by
  have h := Matrix.rank_of_det_ne_zero (by rw [rational_binary_hankel_determinant]; norm_num)
  simpa using h

end Collatz.PrescribedContinuations
