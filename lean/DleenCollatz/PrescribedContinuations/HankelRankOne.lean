import DleenCollatz.PrescribedContinuations.Hankel

/-! # The rank-one Hankel count in every square size

A rank-at-most-one Hankel word is either supported at its last position or
is a geometric progression with nonzero first term. This gives `q²` words
in every square size at least two, over every finite field.
-/
namespace Collatz.PrescribedContinuations

open Matrix Finset

theorem rank_one_minor {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ K) (h : M.rank ≤ 1) (i j : ι) (k l : κ) :
    M i k * M j l = M i l * M j k := by
  classical
  let N : Matrix (Fin 2) (Fin 2) K := M.submatrix ![i,j] ![k,l]
  have hr : N.rank ≤ 1 := (Matrix.rank_submatrix_le M _ _).trans h
  have hd : N.det = 0 := by
    by_contra hn
    have hh := Matrix.rank_of_det_ne_zero hn
    simp only [Fintype.card_fin] at hh
    omega
  rw [Matrix.det_fin_two] at hd
  simpa [N,Matrix.submatrix,sub_eq_zero] using hd

theorem symmetric_rank_one_zero_row {K ι : Type*} [Field K] [Fintype ι]
    (M : Matrix ι ι K) (h : M.rank ≤ 1) (hs : ∀ i j, M i j = M j i)
    (i : ι) (hi : M i i = 0) : ∀ j, M i j = 0 := by
  intro j
  have hm := rank_one_minor M h i j i j
  rw [hi,zero_mul,← hs i j] at hm
  exact mul_self_eq_zero.mp hm.symm

theorem hankel_rank_one_zero_head {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (e : Fin (2*n+1) → K) (hr : (hankelMatrix n e).rank ≤ 1)
    (he : e 0 = 0) : ∀ k : Fin (2*n+1), k.val < 2*n → e k = 0 := by
  have hrow : ∀ (i : ℕ) (hi : i < n), ∀ j : Fin (n+1),
      hankelMatrix n e ⟨i,by omega⟩ j = 0 := by
    intro i
    induction i with
    | zero =>
      intro hi
      apply symmetric_rank_one_zero_row _ hr (fun i j => by simp [hankelMatrix,Nat.add_comm])
      exact he
    | succ i ih =>
      intro hi
      have hz := ih (by omega) ⟨i+2,by omega⟩
      apply symmetric_rank_one_zero_row _ hr (fun i j => by simp [hankelMatrix,Nat.add_comm])
      have hidx : (i+1)+(i+1) = i+(i+2) := by omega
      simpa only [hankelMatrix,Fin.val_mk,Nat.succ_eq_add_one,hidx] using hz
  intro k hk
  let i : Fin (n+1) := ⟨min k.val (n-1),by omega⟩
  let j : Fin (n+1) := ⟨k.val-i.val,by dsimp [i]; omega⟩
  have hi : i.val < n := by dsimp [i]; omega
  have heq : (⟨i.val+j.val,by omega⟩ : Fin (2*n+1)) = k := by
    apply Fin.ext
    dsimp [i,j]
    omega
  have hh := hrow i.val hi j
  simpa only [hankelMatrix,heq] using hh

theorem hankel_rank_one_geometric {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (e : Fin (2*n+1) → K) (hr : (hankelMatrix n e).rank ≤ 1)
    (he : e 0 ≠ 0) :
    ∀ k : Fin (2*n+1), e k = e 0 * (e ⟨1,by omega⟩ / e 0)^k.val := by
  let a := e 0
  let t := e ⟨1,by omega⟩ / a
  have hat : a*t = e ⟨1,by omega⟩ := by
    dsimp [t]
    field_simp [show a ≠ 0 from he]
  have hN : n+1 ≤ 2*n+1 := by omega
  let lift : Fin (n+1) → Fin (2*n+1) := fun i =>
    ⟨i.val,Nat.lt_of_lt_of_le i.isLt hN⟩
  have hm (i j : Fin (n+1)) :
      a*e ⟨i.val+j.val,by omega⟩ = e (lift j)*e (lift i) := by
    have hh := rank_one_minor (hankelMatrix n e) hr
      (⟨0,by omega⟩ : Fin (n+1)) i (⟨0,by omega⟩ : Fin (n+1)) j
    change e ⟨0+0,by omega⟩ * e ⟨i.val+j.val,by omega⟩ =
      e ⟨0+j.val,by omega⟩ * e ⟨i.val+0,by omega⟩ at hh
    have hzero : (⟨0,by omega⟩ : Fin (2*n+1)) = 0 := by
      apply Fin.ext
      simp
    dsimp only [a,lift]
    simpa only [Nat.zero_add,Nat.add_zero,hzero] using hh
  have hinit : ∀ (i : ℕ) (hi : i ≤ n), e ⟨i,by omega⟩ = a*t^i := by
    intro i
    induction i with
    | zero => simp [a]
    | succ i ih =>
      intro hi
      have hh := hm ⟨i,by omega⟩ ⟨1,by omega⟩
      rw [ih (by omega)] at hh
      apply mul_left_cancel₀ he
      change a * e ⟨i+1,by omega⟩ = a*(a*t^(i+1))
      rw [hh]
      rw [← hat,pow_succ]
      ring
  intro k
  let i : Fin (n+1) := ⟨min k.val n,by omega⟩
  let j : Fin (n+1) := ⟨k.val-i.val,by dsimp [i]; omega⟩
  have heq : (⟨i.val+j.val,by omega⟩ : Fin (2*n+1)) = k := by
    apply Fin.ext
    dsimp [i,j]
    omega
  have hh := hm i j
  rw [heq,hinit j.val (by omega),hinit i.val (by omega)] at hh
  change e k = a*t^k.val
  apply mul_left_cancel₀ he
  rw [hh]
  have hsum : k.val = j.val+i.val := by dsimp [i,j]; omega
  rw [hsum,pow_add]
  ring

/-- The two disjoint rank-one families: a terminal spike, or a nonzero
geometric progression. -/
def rankOneWord {K : Type*} [Field K] (n : ℕ) :
    K ⊕ ({a : K // a ≠ 0} × K) → (Fin (2*n+1) → K)
  | .inl c => fun k => if k.val = 2*n then c else 0
  | .inr params => fun k => params.1.val * params.2^k.val

theorem rankOneWord_rank_le_one {K : Type*} [Field K] (n : ℕ)
    (v : K ⊕ ({a : K // a ≠ 0} × K)) :
    (hankelMatrix n (rankOneWord n v)).rank ≤ 1 := by
  rcases v with c | ⟨a,t⟩
  · have he : hankelMatrix n (rankOneWord n (.inl c)) = Matrix.vecMulVec
        (fun i : Fin (n+1) => if i.val = n then c else 0)
        (fun j : Fin (n+1) => if j.val = n then 1 else 0) := by
      ext i j
      simp only [hankelMatrix,rankOneWord,Matrix.vecMulVec]
      have hidx : i.val+j.val = 2*n ↔ i.val = n ∧ j.val = n := by omega
      simp only [hidx]
      by_cases hi : i.val = n <;> by_cases hj : j.val = n <;> simp [hi,hj]
    rw [he]
    exact Matrix.rank_vecMulVec_le _ _
  · have he : hankelMatrix n (rankOneWord n (.inr (a,t))) = Matrix.vecMulVec
        (fun i : Fin (n+1) => a.val*t^i.val) (fun j : Fin (n+1) => t^j.val) := by
      ext i j
      simp [hankelMatrix,rankOneWord,Matrix.vecMulVec,pow_add,mul_assoc]
    rw [he]
    exact Matrix.rank_vecMulVec_le _ _

noncomputable def rankOneHankelEquiv (K : Type*) [Field K] {n : ℕ} (hn : 0 < n) :
    {e : Fin (2*n+1) → K // (hankelMatrix n e).rank ≤ 1} ≃
      K ⊕ ({a : K // a ≠ 0} × K) := by
  classical
  exact {
    toFun := fun e => if h : e.val 0 = 0 then .inl (e.val ⟨2*n,by omega⟩)
      else .inr (⟨e.val 0,h⟩, e.val ⟨1,by omega⟩ / e.val 0)
    invFun := fun v => ⟨rankOneWord n v,rankOneWord_rank_le_one n v⟩
    left_inv := by
      intro e
      apply Subtype.ext
      dsimp only
      split_ifs with h
      · funext k
        by_cases hk : k.val = 2*n
        · have hk' : k = ⟨2*n,by omega⟩ := Fin.ext hk
          simp [rankOneWord,hk']
        · have hz := hankel_rank_one_zero_head hn e.val e.property h k (by omega)
          simp [rankOneWord,hk,hz]
      · exact (funext (hankel_rank_one_geometric hn e.val e.property h)).symm
    right_inv := by
      intro v
      rcases v with c | ⟨⟨a,ha⟩,t⟩
      · simp [rankOneWord,show (0 : ℕ) ≠ 2*n by omega]
      · simp [rankOneWord,ha] }

/-- The general intermediate `r=1` cumulative count in every square size
`n+1 ≥ 2`. Intermediate ranks `2,...,n` are not asserted here. -/
theorem hankel_cumulative_one (K : Type*) [Field K] [Fintype K] {n : ℕ} (hn : 0 < n) :
    hankelCumulativeCount K n 1 = (Fintype.card K)^2 := by
  classical
  have hc := Fintype.card_congr (rankOneHankelEquiv K hn)
  rw [Fintype.card_sum,Fintype.card_prod] at hc
  have hcard : Fintype.card {a : K // a ≠ 0} = Fintype.card K-1 := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [hcard] at hc
  have hq := Fintype.card_pos (α := K)
  have hcount : hankelCumulativeCount K n 1 =
      Fintype.card {e : Fin (2*n+1) → K // (hankelMatrix n e).rank ≤ 1} := by
    simp [hankelCumulativeCount,Fintype.card_subtype]
  rw [hcount,hc]
  have hsub : Fintype.card K-1+1 = Fintype.card K := Nat.sub_add_cancel hq
  nlinarith

theorem hankel_exact_one (K : Type*) [Field K] [Fintype K] {n : ℕ} (hn : 0 < n) :
    (by classical exact (univ.filter fun e : Fin (2*n+1) → K =>
      (hankelMatrix n e).rank = 1).card) = (Fintype.card K)^2-1 := by
  classical
  have hz (e : Fin (2*n+1) → K) :
      ((hankelMatrix n e).rank ≤ 1 ∧ (hankelMatrix n e).rank = 0) ↔
        (hankelMatrix n e).rank ≤ 0 := by omega
  have ho (e : Fin (2*n+1) → K) :
      ((hankelMatrix n e).rank ≤ 1 ∧ ¬ (hankelMatrix n e).rank = 0) ↔
        (hankelMatrix n e).rank = 1 := by omega
  have hp := card_filter_add_card_filter_not
    (s := univ.filter fun e : Fin (2*n+1) → K => (hankelMatrix n e).rank ≤ 1)
    (fun e => (hankelMatrix n e).rank = 0)
  simp only [filter_filter,hz,ho] at hp
  change hankelCumulativeCount K n 0 + _ = hankelCumulativeCount K n 1 at hp
  rw [hankel_cumulative_zero,hankel_cumulative_one K hn] at hp
  omega

end Collatz.PrescribedContinuations
