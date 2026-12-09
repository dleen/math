import Mathlib

/-!
# Partition arithmetic for Paper 33

Partitions are lists of natural numbers.  This file defines the transpose,
rowwise sum, classical types, dominance and type-`J` collapse used in Theorems B
and C of *Fixed-Flag Twisted Character Germs, Bi-Torsor Wavefront Collapse, and the
`GL_5` Speh Quotient*, and proves the general identities used in the paper:

* transposition sends multiset union to rowwise sum (`partTranspose_append`);
* the transpose of a pure-pair Arthur partition is `2λ`, resp. `2λ + [1]`
  (`partTranspose_pair_even`, `partTranspose_pair_odd`);
* every partition with only even parts is symplectic and is its own type-`C`
  collapse (`isCollapse_double_C`);
* the collapse, when it exists, is unique (`IsCollapse.unique`);
* the computable enumeration `collapseGreatest` is sound for `IsCollapse`
  (`isCollapse_of_mem_collapseGreatest`), so kernel-checked finite computations give
  genuine collapse statements.
-/

namespace FixedFlagTwistedGerms

/-! ## Definitions -/

/-- The largest part (`0` for the empty partition). -/
def maxPart (l : List ℕ) : ℕ := l.foldr max 0

/-- The transpose partition: its `j`-th entry counts the rows of length `> j`. -/
def partTranspose (l : List ℕ) : List ℕ :=
  (List.range (maxPart l)).map fun j => l.countP fun x => decide (j + 1 ≤ x)

/-- Rowwise addition of partitions with zero padding. -/
def addRows : List ℕ → List ℕ → List ℕ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addRows l m

/-- Multiplication of every part by `2` (the rowwise sum `λ + λ`). -/
def double (l : List ℕ) : List ℕ := l.map (2 * ·)

/-- Dominance order, computed through partial sums with zero padding. -/
def dominates (high low : List ℕ) : Bool :=
  (List.range (max high.length low.length)).all fun i =>
    decide ((low.take (i + 1)).sum ≤ (high.take (i + 1)).sum)

/-- Classical types of nilpotent orbits. -/
inductive Kind | B | C | D
  deriving DecidableEq, Repr

/-- The parity of parts that must occur with even multiplicity: odd parts in type
`C`, even parts in types `B` and `D`. -/
def Kind.wrongParity : Kind → ℕ
  | .C => 1
  | _ => 0

/-- The classical-type condition on a partition. -/
def classical (l : List ℕ) (k : Kind) : Bool :=
  l.all fun x => x % 2 != k.wrongParity || l.count x % 2 == 0

/-- Weakly decreasing lists of positive integers. -/
def isPartition : List ℕ → Bool
  | [] => true
  | [a] => decide (0 < a)
  | a :: b :: l => decide (b ≤ a) && isPartition (b :: l)

/-- `ν` is the type-`k` collapse of `μ`: the largest type-`k` partition of the same
size dominated by `μ`. -/
def IsCollapse (k : Kind) (μ ν : List ℕ) : Prop :=
  isPartition ν = true ∧ ν.sum = μ.sum ∧ classical ν k = true ∧ dominates μ ν = true ∧
    ∀ κ : List ℕ, isPartition κ = true → κ.sum = μ.sum → classical κ k = true →
      dominates μ κ = true → dominates ν κ = true

/-- Candidate first parts, from `min n m` down to `1`. -/
def firstParts (n m : ℕ) : List ℕ := (List.range (min n m)).reverse.map (· + 1)

/-- Partitions of `n` with parts at most `m`, using `fuel` recursion steps. -/
def partsBounded : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | fuel + 1, n, m =>
      if n = 0 then [[]] else
        (firstParts n m).flatMap fun k => (partsBounded fuel (n - k) k).map (k :: ·)

/-- All partitions of `n`. -/
def partitions (n : ℕ) : List (List ℕ) := partsBounded n n n

/-- The type-`k` partitions of the same size dominated by `μ`. -/
def collapseChoices (μ : List ℕ) (k : Kind) : List (List ℕ) :=
  (partitions μ.sum).filter fun κ => classical κ k && dominates μ κ

/-- Greatest elements among the collapse choices. -/
def collapseGreatest (μ : List ℕ) (k : Kind) : List (List ℕ) :=
  (collapseChoices μ k).filter fun ν => (collapseChoices μ k).all fun κ => dominates ν κ

/-- Dimensions of classical nilpotent orbits (Collingwood--McGovern, Cor. 6.1.4). -/
def orbitDimension (l : List ℕ) (k : Kind) : ℕ :=
  let n := l.sum
  let colSq := ((partTranspose l).map fun c => c * c).sum
  let oddRows := (l.filter fun x => x % 2 = 1).length
  match k with
  | .C => (n * (n + 1) - colSq - oddRows) / 2
  | _ => (n * (n - 1) + oddRows - colSq) / 2

/-! ## Basic lemmas on the largest part and the transpose -/

theorem le_maxPart {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ maxPart l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.mem_cons] at hx
    simp only [maxPart, List.foldr_cons] at ih ⊢
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

theorem maxPart_le {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, x ≤ c) : maxPart l ≤ c := by
  induction l with
  | nil => simp [maxPart]
  | cons a l ih =>
    simp only [maxPart, List.foldr_cons] at ih ⊢
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem exists_gt_of_lt_maxPart {l : List ℕ} {j : ℕ} (h : j < maxPart l) : ∃ x ∈ l, j < x := by
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  exact absurd (maxPart_le hne) (by omega)

theorem maxPart_append (l m : List ℕ) : maxPart (l ++ m) = max (maxPart l) (maxPart m) := by
  induction l with
  | nil => simp [maxPart]
  | cons a l ih =>
    simp only [maxPart, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

theorem maxPart_perm {l m : List ℕ} (h : l.Perm m) : maxPart l = maxPart m :=
  le_antisymm (maxPart_le fun _ hx => le_maxPart (h.subset hx))
    (maxPart_le fun _ hx => le_maxPart (h.symm.subset hx))

theorem length_partTranspose (l : List ℕ) : (partTranspose l).length = maxPart l := by
  simp [partTranspose]

theorem partTranspose_getD (l : List ℕ) (j : ℕ) :
    (partTranspose l).getD j 0 = l.countP fun x => decide (j + 1 ≤ x) := by
  by_cases hj : j < maxPart l
  · rw [List.getD_eq_getElem _ _ (by simpa [length_partTranspose] using hj)]
    simp [partTranspose]
  · rw [List.getD_eq_default _ _ (by simp [length_partTranspose]; omega)]
    symm
    rw [List.countP_eq_zero]
    intro x hx
    have := le_maxPart hx
    simp only [decide_eq_true_eq]
    omega

theorem length_addRows (l m : List ℕ) : (addRows l m).length = max l.length m.length := by
  induction l generalizing m with
  | nil => simp [addRows]
  | cons a l ih =>
    cases m with
    | nil => simp [addRows]
    | cons b m => simp [addRows, ih, Nat.succ_max_succ]

theorem addRows_getD (l m : List ℕ) (j : ℕ) :
    (addRows l m).getD j 0 = l.getD j 0 + m.getD j 0 := by
  induction l generalizing m j with
  | nil => simp [addRows]
  | cons a l ih =>
    cases m with
    | nil => simp [addRows]
    | cons b m =>
      cases j with
      | zero => simp [addRows]
      | succ j => simp only [addRows, List.getD_cons_succ]; exact ih m j

/-- Lists with equal length and equal zero-padded entries are equal. -/
theorem list_ext_getD {l m : List ℕ} (hlen : l.length = m.length)
    (h : ∀ j, l.getD j 0 = m.getD j 0) : l = m := by
  apply List.ext_getElem hlen
  intro j h₁ h₂
  have := h j
  rwa [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at this

/-! ## Transpose of unions and of pure pairs -/

/-- Transposition sends multiset union to rowwise sum. -/
theorem partTranspose_append (l m : List ℕ) :
    partTranspose (l ++ m) = addRows (partTranspose l) (partTranspose m) := by
  apply list_ext_getD
  · simp [length_addRows, length_partTranspose, maxPart_append]
  · intro j
    rw [addRows_getD, partTranspose_getD, partTranspose_getD, partTranspose_getD,
      List.countP_append]

/-- The transpose depends only on the multiset of parts. -/
theorem partTranspose_perm {l m : List ℕ} (h : l.Perm m) : partTranspose l = partTranspose m := by
  unfold partTranspose
  rw [maxPart_perm h]
  congr 1
  funext j
  exact h.countP_eq _

theorem addRows_self (l : List ℕ) : addRows l l = double l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a + a) :: addRows l l = (2 * a) :: double l
    rw [ih, two_mul]

theorem partTranspose_one : partTranspose [1] = [1] := by decide

/-- The transpose of `ξ ∪ ξ` is the doubled transpose: `(p ∪ p)^t = 2 p^t`. -/
theorem partTranspose_pair_even (ξ : List ℕ) :
    partTranspose (ξ ++ ξ) = double (partTranspose ξ) := by
  rw [partTranspose_append, addRows_self]

/-- The transpose of `ξ ∪ ξ ∪ [1]` is `2 p^t + [1]`. -/
theorem partTranspose_pair_odd (ξ : List ℕ) :
    partTranspose (ξ ++ ξ ++ [1]) = addRows (double (partTranspose ξ)) [1] := by
  rw [partTranspose_append, partTranspose_pair_even, partTranspose_one]

/-! ## Partitions -/

theorem isPartition_head_pos : ∀ {a : ℕ} {l : List ℕ}, isPartition (a :: l) = true → 0 < a
  | a, [], h => by simpa [isPartition] using h
  | a, b :: l, h => by
      simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq] at h
      exact lt_of_lt_of_le (isPartition_head_pos h.2) h.1

theorem isPartition_cons (a : ℕ) (l : List ℕ) :
    isPartition (a :: l) = true ↔ 0 < a ∧ (∀ b ∈ l.head?, b ≤ a) ∧ isPartition l = true := by
  cases l with
  | nil => simp [isPartition]
  | cons b l =>
    simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq, List.head?_cons,
      Option.mem_def, Option.some.injEq, forall_eq']
    constructor
    · rintro ⟨hba, hrest⟩
      refine ⟨?_, hba, hrest⟩
      exact lt_of_lt_of_le (isPartition_head_pos hrest) hba
    · rintro ⟨_, hba, hrest⟩
      exact ⟨hba, hrest⟩

theorem isPartition_pos {l : List ℕ} (h : isPartition l = true) : ∀ x ∈ l, 0 < x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [isPartition_cons] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact ih h.2.2 x hx

theorem isPartition_le_head {a : ℕ} {l : List ℕ} (h : isPartition (a :: l) = true) :
    ∀ x ∈ l, x ≤ a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [isPartition_cons] at h
    obtain ⟨_, hba, hrest⟩ := h
    have hb : b ≤ a := hba b (by simp)
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hb
    · exact le_trans (ih hrest x hx) hb

/-- A list `(f 0, …, f (n-1))` with `f` antitone and positive is a partition. -/
theorem isPartition_map_range (n : ℕ) (f : ℕ → ℕ) (hanti : ∀ j, f (j + 1) ≤ f j)
    (hpos : ∀ j < n, 0 < f j) : isPartition ((List.range n).map f) = true := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, isPartition_cons]
    refine ⟨hpos 0 (by omega), ?_, ih (f ∘ Nat.succ) (fun j => hanti (j + 1))
      (fun j hj => hpos (j + 1) (by omega))⟩
    intro b hb
    cases n with
    | zero => simp at hb
    | succ n =>
      rw [List.range_succ_eq_map] at hb
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq,
        Function.comp_apply] at hb
      subst hb
      exact hanti 0

/-- Every transpose is a partition. -/
theorem isPartition_partTranspose (l : List ℕ) : isPartition (partTranspose l) = true := by
  apply isPartition_map_range
  · intro j
    apply List.countP_mono_left
    intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    omega
  · intro j hj
    obtain ⟨x, hx, hjx⟩ := exists_gt_of_lt_maxPart hj
    exact List.countP_pos_iff.mpr ⟨x, hx, by simpa using hjx⟩

theorem isPartition_double : ∀ l : List ℕ, isPartition (double l) = isPartition l
  | [] => rfl
  | [a] => by simp [double, isPartition]
  | a :: b :: l => by
      have ih := isPartition_double (b :: l)
      simp only [double, List.map_cons] at ih ⊢
      simp only [isPartition, ih]
      congr 1
      simp

theorem sum_double (l : List ℕ) : (double l).sum = 2 * l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [double, List.map_cons, List.sum_cons] at *; rw [ih]; ring

/-! ## Classical types -/

/-- Every partition with only even parts is of type `C`. -/
theorem classical_double_C (l : List ℕ) : classical (double l) .C = true := by
  simp only [classical, List.all_eq_true, double, List.mem_map]
  rintro x ⟨y, _, rfl⟩
  simp [Kind.wrongParity, Nat.mul_mod_right]

/-! ## Dominance and collapse -/

theorem dominates_iff (high low : List ℕ) :
    dominates high low = true ↔
      ∀ i < max high.length low.length, (low.take (i + 1)).sum ≤ (high.take (i + 1)).sum := by
  simp [dominates, List.all_eq_true]

theorem dominates_refl (l : List ℕ) : dominates l l = true := by
  rw [dominates_iff]; intro i _; exact le_refl _

theorem sum_take_succ_getD (l : List ℕ) (j : ℕ) :
    (l.take (j + 1)).sum = (l.take j).sum + l.getD j 0 := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => simp
    | succ j => simp only [List.take_succ_cons, List.sum_cons, ih, List.getD_cons_succ]; ring

/-- Dominance is antisymmetric on partitions of equal size. -/
theorem dominates_antisymm {μ ν : List ℕ} (hμ : isPartition μ = true) (hν : isPartition ν = true)
    (hsum : μ.sum = ν.sum) (h₁ : dominates μ ν = true) (h₂ : dominates ν μ = true) : μ = ν := by
  rw [dominates_iff] at h₁ h₂
  have htake : ∀ j, (μ.take j).sum = (ν.take j).sum := by
    intro j
    rcases j with _ | i
    · simp
    · by_cases hi : i < max μ.length ν.length
      · exact le_antisymm (h₂ i (by rwa [max_comm])) (h₁ i hi)
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), hsum]
  have hget : ∀ j, μ.getD j 0 = ν.getD j 0 := by
    intro j
    have a := sum_take_succ_getD μ j
    have b := sum_take_succ_getD ν j
    rw [htake (j + 1), htake j] at a
    omega
  apply list_ext_getD _ hget
  have pos : ∀ {l : List ℕ}, isPartition l = true → ∀ j < l.length, 0 < l.getD j 0 := by
    intro l hl j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact isPartition_pos hl _ (List.getElem_mem hj)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := pos hν μ.length hlt
    rw [← hget, List.getD_eq_default _ _ le_rfl] at this
    omega
  · have := pos hμ ν.length hlt
    rw [hget, List.getD_eq_default _ _ le_rfl] at this
    omega

/-- The type-`k` collapse, when it exists, is unique. -/
theorem IsCollapse.unique {k : Kind} {μ ν ν' : List ℕ} (h : IsCollapse k μ ν)
    (h' : IsCollapse k μ ν') : ν = ν' :=
  dominates_antisymm h.1 h'.1 (by rw [h.2.1, h'.2.1])
    (h.2.2.2.2 ν' h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1)
    (h'.2.2.2.2 ν h.1 h.2.1 h.2.2.1 h.2.2.2.1)

/-- A partition of type `k` is its own type-`k` collapse. -/
theorem isCollapse_self {k : Kind} {μ : List ℕ} (hμ : isPartition μ = true)
    (hk : classical μ k = true) : IsCollapse k μ μ :=
  ⟨hμ, rfl, hk, dominates_refl μ, fun _ _ _ _ h => h⟩

/-- **Symplectic collapse.** For every partition `p` with transpose `λ = p^t`, the
doubled partition `2λ` is symplectic and is its own type-`C` collapse. -/
theorem isCollapse_double_C (p : List ℕ) :
    IsCollapse .C (double (partTranspose p)) (double (partTranspose p)) :=
  isCollapse_self (by rw [isPartition_double]; exact isPartition_partTranspose p)
    (classical_double_C _)

/-! ## Soundness and completeness of the partition enumeration -/

theorem mem_firstParts {n m k : ℕ} : k ∈ firstParts n m ↔ 1 ≤ k ∧ k ≤ min n m := by
  simp only [firstParts, List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨k - 1, by omega, by omega⟩

theorem mem_partsBounded_sound :
    ∀ (fuel n m : ℕ) (κ : List ℕ), κ ∈ partsBounded fuel n m →
      isPartition κ = true ∧ κ.sum = n ∧ ∀ x ∈ κ, x ≤ m
  | 0, n, m, κ, h => by
      by_cases hn : n = 0
      · subst hn; simp [partsBounded] at h; subst h; simp [isPartition]
      · simp [partsBounded, hn] at h
  | fuel + 1, n, m, κ, h => by
      by_cases hn : n = 0
      · subst hn; simp [partsBounded] at h; subst h; simp [isPartition]
      · simp only [partsBounded, hn, ite_false, List.mem_flatMap, List.mem_map] at h
        obtain ⟨k, hk, rest, hrest, rfl⟩ := h
        rw [mem_firstParts] at hk
        obtain ⟨hp, hs, hle⟩ := mem_partsBounded_sound fuel (n - k) k rest hrest
        refine ⟨?_, ?_, ?_⟩
        · rw [isPartition_cons]
          refine ⟨by omega, ?_, hp⟩
          intro b hb
          exact hle b (List.mem_of_mem_head? hb)
        · simp only [List.sum_cons, hs]; omega
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact le_trans (hle x hx) (by omega)

theorem mem_partsBounded_complete :
    ∀ (κ : List ℕ), isPartition κ = true → ∀ (fuel n m : ℕ), κ.sum = n →
      (∀ x ∈ κ, x ≤ m) → n ≤ fuel → κ ∈ partsBounded fuel n m
  | [], _, fuel, n, m, hs, _, _ => by
      simp only [List.sum_nil] at hs
      subst hs
      cases fuel <;> simp [partsBounded]
  | k :: rest, hκ, fuel, n, m, hs, hle, hfuel => by
      have hk := isPartition_pos hκ k (by simp)
      have hrest_le := isPartition_le_head hκ
      have hrest : isPartition rest = true := ((isPartition_cons k rest).mp hκ).2.2
      simp only [List.sum_cons] at hs
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hn : n ≠ 0 := by omega
      simp only [partsBounded, hn, ite_false, List.mem_flatMap, List.mem_map]
      refine ⟨k, ?_, rest, ?_, rfl⟩
      · rw [mem_firstParts]
        exact ⟨hk, le_min (by omega) (hle k (by simp))⟩
      · exact mem_partsBounded_complete rest hrest f (n - k) k (by omega) hrest_le (by omega)

theorem mem_partitions_iff {n : ℕ} {κ : List ℕ} :
    κ ∈ partitions n ↔ isPartition κ = true ∧ κ.sum = n := by
  constructor
  · intro h
    obtain ⟨hp, hs, _⟩ := mem_partsBounded_sound n n n κ h
    exact ⟨hp, hs⟩
  · rintro ⟨hp, hs⟩
    apply mem_partsBounded_complete κ hp n n n hs _ le_rfl
    intro x hx
    rw [← hs]
    exact List.le_sum_of_mem hx

/-- Soundness of the computable collapse: any greatest element of the enumerated
choices is the type-`k` collapse. -/
theorem isCollapse_of_mem_collapseGreatest {μ ν : List ℕ} {k : Kind}
    (h : ν ∈ collapseGreatest μ k) : IsCollapse k μ ν := by
  simp only [collapseGreatest, collapseChoices, List.mem_filter, List.all_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨hmem, hcl, hdom⟩, hall⟩ := h
  rw [mem_partitions_iff] at hmem
  refine ⟨hmem.1, hmem.2, hcl, hdom, ?_⟩
  intro κ hκ hκs hκc hκd
  exact hall κ ⟨mem_partitions_iff.mpr ⟨hκ, hκs⟩, hκc, hκd⟩

/-- If the enumeration returns exactly `[ν]`, then `ν` is the collapse. -/
theorem isCollapse_of_collapseGreatest_eq {μ ν : List ℕ} {k : Kind}
    (h : collapseGreatest μ k = [ν]) : IsCollapse k μ ν :=
  isCollapse_of_mem_collapseGreatest (by rw [h]; simp)

end FixedFlagTwistedGerms

