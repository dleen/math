import DleenMath.NegativeHaarDrift.ExactRaw

/-! # Aperiodicity and linear factor complexity of the explicit raw word -/
namespace DleenMath.NegativeHaarDrift.ExactRaw
open scoped Classical
variable {k : Type*} [Field k]

theorem digit_eq_one_iff (p n : ℕ) : (digit p n : k) = 1 ↔ ∃ j, n = position p j := by
  unfold digit
  split_ifs <;> simp_all

theorem digit_between {p : ℕ} (hp : 2 ≤ p) {j n : ℕ}
    (hlo : position p j < n) (hhi : n < position p (j + 1)) : (digit p n : k) = 0 := by
  unfold digit
  apply ite_eq_right
  rintro ⟨i, rfl⟩
  have hm := position_strictMono hp
  have hji : j < i := hm.lt_iff_lt.mp hlo
  have hij : i < j + 1 := hm.lt_iff_lt.mp hhi
  omega

/-- The explicit word in Theorem `exact` is not eventually periodic. -/
theorem not_eventually_periodic {p : ℕ} (hp : 2 ≤ p) :
    ¬ ∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → (digit p (n + P) : k) = digit p n := by
  rintro ⟨N, P, hP, hper⟩
  let j := N + P + 1
  have hj := position_ge_index hp j
  have hpow : j + 1 < p ^ (j + 1) := Nat.lt_pow_self (by omega)
  have hjN : N ≤ position p j := le_trans (by dsimp [j]; omega) hj
  have hjP : P ≤ j := by dsimp [j]; omega
  have hlo : position p j < position p j + P := by omega
  have hhi : position p j + P < position p (j + 1) := by
    have hgap := position_gap p j
    omega
  have hz := digit_between (k := k) hp hlo hhi
  have he := hper (position p j) hjN
  rw [hz, digit_position] at he
  exact zero_ne_one he

noncomputable def window (p L start : ℕ) : Fin L → k := fun i => digit p (start + i)
noncomputable def singletonWindow {L : ℕ} : Option (Fin L) → (Fin L → k)
  | none => fun _ => 0
  | some i => fun j => if j = i then 1 else 0

/-- Beyond `position K`, an interval of length at most the next gap cannot
contain two ones. -/
theorem no_two_tail_ones {p K L n m : ℕ} (hp : 2 ≤ p) (hL : L ≤ p ^ (K + 1))
    (hn : position p K ≤ n) (hnm : n < m) (hspan : m < n + L)
    (hdn : (digit p n : k) = 1) (hdm : (digit p m : k) = 1) : False := by
  obtain ⟨i, rfl⟩ := (digit_eq_one_iff p n).mp hdn
  obtain ⟨j, rfl⟩ := (digit_eq_one_iff p m).mp hdm
  have hm := position_strictMono hp
  have hKi : K ≤ i := hm.le_iff_le.mp hn
  have hij : i < j := hm.lt_iff_lt.mp hnm
  have hnext := hm.monotone (show i + 1 ≤ j by omega)
  have hgap : p ^ (K + 1) ≤ p ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [position_gap] at hnext
  omega

theorem tail_window_singleton {p K L start : ℕ} (hp : 2 ≤ p)
    (hL : L ≤ p ^ (K + 1)) (hs : position p K ≤ start) :
    ∃ i : Option (Fin L), window p L start = (singletonWindow i : Fin L → k) := by
  by_cases he : ∃ i : Fin L, (window p L start : Fin L → k) i = 1
  · obtain ⟨i, hi⟩ := he
    refine ⟨some i, ?_⟩
    funext j
    dsimp [singletonWindow]
    by_cases hj : j = i
    · subst j; simp [hi]
    · rw [ite_eq_right hj]
      rcases digit_zero_or_one (k := k) p (start + j) with hz | ho
      · exact hz
      · have hij : i.val < j.val ∨ j.val < i.val := by
          have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
          omega
        rcases hij with hlt | hlt
        · exact (no_two_tail_ones hp hL (by omega) (by omega) (by have := j.isLt; omega) hi ho).elim
        · exact (no_two_tail_ones hp hL (by omega) (by omega) (by have := i.isLt; omega) ho hi).elim
  · refine ⟨none, ?_⟩
    funext j
    dsimp [singletonWindow]
    rcases digit_zero_or_one (k := k) p (start + j) with hz | ho
    · exact hz
    · exact (he ⟨j, ho⟩).elim

/-- The number of distinct contiguous factors of length `L`. -/
noncomputable def factorComplexity (p L : ℕ) : ℕ :=
  (Set.range (window (k := k) p L)).ncard

/-- The factor-complexity bound `P_d(L) ≤ 3L+1`, without any finiteness
hypothesis on the coefficient field. -/
theorem factor_complexity_bound {p L : ℕ} (hp : 2 ≤ p) (hL : 0 < L) :
    factorComplexity (k := k) p L ≤ 3 * L + 1 := by
  let K := Nat.log p L
  have hpow : L ≤ p ^ (K + 1) := (Nat.lt_pow_succ_log_self (by omega) L).le
  have ha : position p K ≤ 2 * L := by
    have hb := position_bound hp K
    have hc := Nat.pow_log_le_self p hL.ne'
    dsimp [K] at hb ⊢
    omega
  let early : Finset (Fin L → k) := (Finset.range (position p K)).image (window p L)
  let sparse : Finset (Fin L → k) := Finset.univ.image (singletonWindow (k := k) (L := L))
  have hcover : Set.range (window (k := k) p L) ⊆ (↑(early ∪ sparse) : Set (Fin L → k)) := by
    rintro w ⟨start, rfl⟩
    by_cases hs : start < position p K
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨start, Finset.mem_range.mpr hs, rfl⟩
    · obtain ⟨i, hi⟩ := tail_window_singleton (k := k) hp hpow (by omega : position p K ≤ start)
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩
  have hc := Set.ncard_le_ncard hcover (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hc
  have he : early.card ≤ position p K := (Finset.card_image_le).trans_eq (Finset.card_range _)
  have hs : sparse.card ≤ L + 1 := by
    simpa [sparse, Fintype.card_option, Nat.add_comm] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Option (Fin L))))
        (f := singletonWindow (k := k)))
  have hu := Finset.card_union_le early sparse
  exact hc.trans (by omega)

end DleenMath.NegativeHaarDrift.ExactRaw
