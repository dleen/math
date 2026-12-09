import DleenMath.IntervalEndpoints.CollisionModel
import DleenMath.IntervalEndpoints.Prescribed

/-!
# Sparse binary words and the genuine integer collision congruence

The accepted labelled histories are identified with sparsity of every row
and the integer congruence for sums of eight rational-base digit codes.
-/
namespace DleenMath.IntervalEndpoints.CollisionModel
open scoped BigOperators

def memory (two : Bool) : ℕ := if two then 2 else 1

def forced (two : Bool) (new old : Mask) (i : Fin 8) : ℕ :=
  if i ∈ new then memory two else if i ∈ old then 1 else 0

def leftRow (w : List Column) (i : Fin 8) : List Bool := w.map fun c => decide (i ∈ c.1)
def rightRow (w : List Column) (i : Fin 8) : List Bool := w.map fun c => decide (i ∈ c.2)

def SparseRows (two : Bool) (s : Config) (w : List Column) : Prop :=
  (∀ i, SparseAllowed (memory two) (forced two s.leftNew s.leftOld i) (leftRow w i)) ∧
  (∀ i, SparseAllowed (memory two) (forced two s.rightNew s.rightOld i) (rightRow w i))

instance (two : Bool) (s : Config) (w : List Column) : Decidable (SparseRows two s w) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem forced_zero (two : Bool) (new old : Mask) (i : Fin 8) :
    forced two new old i = 0 ↔ i ∉ new ∧ i ∉ old := by
  cases two <;> by_cases hn : i ∈ new <;> by_cases ho : i ∈ old <;>
    simp [forced, memory, hn, ho]

theorem forced_hit (two : Bool) (new old : Mask) (i : Fin 8) (hi : i ∈ new) :
    forced two new old i = memory two := by simp [forced, hi]

theorem forced_miss (two : Bool) (new old A : Mask) (i : Fin 8) (hi : i ∉ A) :
    forced two A (if two then new else ∅) i = forced two new old i - 1 := by
  cases two <;> by_cases hn : i ∈ new <;> by_cases ho : i ∈ old <;>
    simp [forced, memory, hi, hn, ho]

private theorem group_cons (two : Bool) (new old A : Mask) (tail : Fin 8 → List Bool) :
    (∀ i, SparseAllowed (memory two) (forced two new old i) (decide (i ∈ A) :: tail i)) ↔
    A ⊆ Finset.univ \ (new ∪ old) ∧
      ∀ i, SparseAllowed (memory two) (forced two A (if two then new else ∅) i) (tail i) := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hh := h i
      simp only [hi, decide_true, SparseAllowed] at hh
      obtain ⟨hn, ho⟩ := (forced_zero two new old i).mp hh.1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using And.intro hn ho⟩
    · intro i
      have hh := h i
      by_cases hi : i ∈ A
      · simp only [hi, decide_true, SparseAllowed] at hh
        rw [forced_hit two A _ i hi]
        exact hh.2
      · simp only [hi, decide_false, SparseAllowed] at hh
        rwa [forced_miss two new old A i hi]
  · rintro ⟨hA, ht⟩ i
    by_cases hi : i ∈ A
    · have hn := (Finset.mem_sdiff.mp (hA hi)).2
      have hz : forced two new old i = 0 := (forced_zero two new old i).mpr (by simpa using hn)
      have hh := ht i
      rw [forced_hit two A _ i hi] at hh
      simpa only [hi, decide_true, SparseAllowed, hz, true_and] using hh
    · have hh := ht i
      rw [forced_miss two new old A i hi] at hh
      simpa only [hi, decide_false, SparseAllowed] using hh

theorem sparseRows_cons (two : Bool) (s : Config) (c : Column) (w : List Column) :
    SparseRows two s (c :: w) ↔ c ∈ choices s ∧ SparseRows two (advance two s c) w := by
  simp only [SparseRows, leftRow, rightRow, List.map_cons]
  rw [group_cons, group_cons]
  simp only [choices, freeLeft, freeRight, Finset.mem_product, Finset.mem_powerset, advance,
]
  tauto

/-- Ordinary rational-base code of one binary word. -/
def binaryCode : List Bool → ℤ
  | [] => 0
  | b :: w => 2 ^ w.length * (if b then 1 else 0) + 5 * binaryCode w

/-- Difference of the sums of eight word codes, read by columns. -/
def digitCode : List Column → ℤ
  | [] => 0
  | c :: w => 2 ^ w.length * error c + 5 * digitCode w

def groupCode (u : Fin 8 → List Bool) : ℤ := ∑ i, binaryCode (u i)

theorem binaryCode_wordCode (w : List Bool) :
    binaryCode w = wordCode 2 5 (fun j => if w[j]?.getD false then 1 else 0) w.length := by
  induction w with
  | nil => simp [binaryCode]
  | cons b w ih =>
    rw [binaryCode, List.length_cons, wordCode_head]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    rw [ih]
    simp only [List.getElem?_cons_succ]

/-- The digit code has exactly the weights D_b in the manuscript. -/
theorem binaryCode_weights (w : List Bool) :
    binaryCode w = ∑ j ∈ Finset.range w.length,
      (if w[j]?.getD false then (1 : ℤ) else 0) * 5 ^ j * 2 ^ (w.length - 1 - j) := by
  rw [binaryCode_wordCode, wordCode_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem digitCode_rows (w : List Column) :
    digitCode w = groupCode (leftRow w) - groupCode (rightRow w) := by
  have hcard (A : Mask) : (∑ i : Fin 8, if i ∈ A then (1 : ℤ) else 0) = A.card := by simp
  induction w with
  | nil => simp [digitCode, groupCode, leftRow, rightRow, binaryCode]
  | cons c w ih =>
    simp only [digitCode, leftRow, rightRow, List.map_cons, binaryCode, List.length_map,
      groupCode, Finset.sum_add_distrib, ← Finset.mul_sum, decide_eq_true_eq]
    rw [hcard, hcard]
    dsimp [error]
    simp only [groupCode, leftRow, rightRow] at ih
    nlinarith [congrArg (fun z : ℤ => 5 * z) ih]

/-- Remaining divisibility target after a labelled prefix has been consumed. -/
def target (s : Config) (w : List Column) : ℤ :=
  2 ^ w.length * s.carry + 2 * digitCode w

theorem target_cons (s : Config) (c : Column) (w : List Column) :
    target s (c :: w) = 2 ^ (w.length + 1) * (s.carry + error c) + 10 * digitCode w := by
  simp only [target, List.length_cons, digitCode, pow_succ]
  ring

theorem target_step (two : Bool) (s : Config) (c : Column) (w : List Column)
    (hp : passes s c) : target s (c :: w) = 5 * target (advance two s c) w := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hp
  have hd : (s.carry + error c) / 5 = k := by rw [hk]; simp
  rw [target_cons, hk]
  simp only [target, advance, hd, pow_succ]
  ring

theorem target_filter (two : Bool) (s : Config) (c : Column) (w : List Column) :
    5 ^ (w.length + 1) ∣ target s (c :: w) ↔
      passes s c ∧ 5 ^ w.length ∣ target (advance two s c) w := by
  have hcop : IsCoprime (2 : ℤ) 5 := ⟨-2, 1, by norm_num⟩
  constructor
  · intro h
    have hd : (5 : ℤ) ∣ target s (c :: w) :=
      dvd_trans (dvd_pow_self 5 (by omega : w.length + 1 ≠ 0)) h
    have hm : (5 : ℤ) ∣ 2 ^ (w.length + 1) * (s.carry + error c) := by
      have hh := dvd_sub hd (dvd_mul_right 5 (2 * digitCode w))
      rw [target_cons] at hh
      convert hh using 1; ring
    have hp : passes s c := Int.dvd_iff_emod_eq_zero.mp
      (hcop.pow_left.symm.dvd_of_dvd_mul_left hm)
    refine ⟨hp, ?_⟩
    rw [target_step two s c w hp, show (5 : ℤ) ^ (w.length + 1) = 5 * 5 ^ w.length by rw [pow_succ]; ring] at h
    exact (mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)).mp h
  · rintro ⟨hp, hd⟩
    rw [target_step two s c w hp, show (5 : ℤ) ^ (w.length + 1) = 5 * 5 ^ w.length by rw [pow_succ]; ring]
    exact mul_dvd_mul_left 5 hd

theorem target_initial (w : List Column) :
    5 ^ w.length ∣ target initial w ↔ 5 ^ w.length ∣ digitCode w := by
  simp only [target, initial, mul_zero, zero_add]
  have hcop : IsCoprime (5 : ℤ) 2 := ⟨1, -2, by norm_num⟩
  constructor
  · exact hcop.pow_left.dvd_of_dvd_mul_left
  · exact fun h => dvd_mul_of_dvd_right h 2

/-- Exact membership, independently described by sixteen sparse rows and
one integer divisibility condition. -/
theorem mem_words_iff (two : Bool) (s : Config) (n : ℕ) (w : List Column) :
    w ∈ words two s n ↔ w.length = n ∧ SparseRows two s w ∧ 5 ^ n ∣ target s w := by
  induction n generalizing s w with
  | zero =>
    cases w <;> simp [words, SparseRows, leftRow, rightRow, SparseAllowed, target, digitCode]
  | succ n ih =>
    cases w with
    | nil =>
      constructor
      · intro hw
        have hh := words_length two s (n + 1) [] hw
        simp at hh
      · rintro ⟨hh, _, _⟩
        simp at hh
    | cons c w =>
      have hmem : (c :: w) ∈ words two s (n + 1) ↔
          c ∈ choices s ∧ passes s c ∧ w ∈ words two (advance two s c) n := by
        constructor
        · intro hw
          obtain ⟨d, hd, hw⟩ := Finset.mem_biUnion.mp hw
          by_cases hp : passes s d
          · rw [ite_eq_left hp] at hw
            obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hw
            obtain ⟨rfl, rfl⟩ := List.cons.inj he
            exact ⟨hd, hp, hv⟩
          · simp [hp] at hw
        · rintro ⟨hc, hp, hw⟩
          apply Finset.mem_biUnion.mpr
          refine ⟨c, hc, ?_⟩
          rw [ite_eq_left hp]
          exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
      rw [hmem, ih, List.length_cons, Nat.succ_inj, sparseRows_cons]
      constructor
      · rintro ⟨hc, hp, hlen, hrows, hdiv⟩
        refine ⟨hlen, ⟨hc, hrows⟩, ?_⟩
        rw [← hlen]
        exact (target_filter two s c w).mpr ⟨hp, by simpa [hlen] using hdiv⟩
      · rintro ⟨hlen, ⟨hc, hrows⟩, hdiv⟩
        have hh := (target_filter two s c w).mp (by simpa [hlen] using hdiv)
        exact ⟨hc, hh.1, hlen, hrows, by simpa [hlen] using hh.2⟩

end DleenMath.IntervalEndpoints.CollisionModel
