import Mathlib

/-!
# Paper 28, Theorem A: the 22 shapes of degree eight

This file formalizes the combinatorial layer of Theorem A of Preprint 28
(`28-gl8-gl3-exterior-cube-converse`).

* `shapeTable` is Table 1 of the paper: for each partition of `8` it records the number
  `r` of summands, the automorphic upper bound for the exterior-cube pole order, and the
  maximum observed in the finite character tests of `verify_partitions.py`.
* `parts_mem_shapeSet` proves that the table lists *every* partition of `8`, and
  `card_partition_eight` that there are exactly `22`.
* `bound_le_r`, `bound_eq_r_iff`, `strict_count` prove that the bound is at most `r`
  on every row, with equality exactly on `8, 2+6, 3+5, 4+4, 2+3+3, 2^4` and strict
  inequality on the other `16` rows.
* `ExteriorCubePoleInput` packages the analytic per-shape pole bounds of
  Sections 3–6 of the paper (Shalika, Ginzburg–Rallis/Yamana, Hundley–Liu,
  Kim–Shahidi, Kim's `E_8` constant term) as an explicit hypothesis, and
  `theoremA_le` / `theoremA_equality` derive `p(∧³) ≤ r = p(Sym²)` and the equality
  classification from it.
-/

namespace Langlands.ExteriorCubeConverse

/-! ## Enumeration of partitions -/

/-- Nondecreasing lists of positive integers `≥ m` with sum `n`, using at most `f` parts. -/
def partsGe : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m =>
      if n = 0 then [[]] else
        ((List.range (n + 1)).filter (fun d => decide (m ≤ d ∧ 0 < d))).flatMap
          (fun d => (partsGe f (n - d) d).map (d :: ·))

theorem mem_partsGe : ∀ (f n m : ℕ) (l : List ℕ), l.Pairwise (· ≤ ·) →
    (∀ x ∈ l, m ≤ x ∧ 0 < x) → l.sum = n → l.length ≤ f → l ∈ partsGe f n m := by
  intro f
  induction f with
  | zero =>
    intro n m l _ _ hs hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [partsGe, ← hs]
  | succ f ih =>
    intro n m l hp hpos hs hl
    cases l with
    | nil => simp [partsGe, ← hs]
    | cons d t =>
      have hd := hpos d (by simp)
      simp only [List.sum_cons] at hs
      have hn : n ≠ 0 := by omega
      simp only [partsGe, hn, ite_false, List.mem_flatMap, List.mem_filter, List.mem_range,
        List.mem_map]
      refine ⟨d, ⟨by omega, by simp [hd.1, hd.2]⟩, t, ?_, rfl⟩
      rw [List.pairwise_cons] at hp
      refine ih (n - d) d t hp.2 (fun x hx => ⟨hp.1 x hx, (hpos x (by simp [hx])).2⟩)
        (by omega) (by simp at hl; omega)

/-! ## Table 1 -/

/-- A row of Table 1: shape, number of summands `r`, automorphic upper bound, finite maximum. -/
structure ShapeRow where
  shape : Multiset ℕ
  r : ℕ
  bound : ℕ
  finiteMax : ℕ
  deriving DecidableEq

/-- Table 1 of Paper 28, in the paper's order. -/
def shapeTable : List ShapeRow :=
  [⟨{8}, 1, 1, 1⟩, ⟨{1, 7}, 2, 1, 1⟩, ⟨{2, 6}, 2, 2, 2⟩, ⟨{3, 5}, 2, 2, 2⟩,
   ⟨{4, 4}, 2, 2, 2⟩, ⟨{1, 1, 6}, 3, 2, 2⟩, ⟨{1, 2, 5}, 3, 1, 1⟩, ⟨{1, 3, 4}, 3, 2, 2⟩,
   ⟨{2, 2, 4}, 3, 2, 1⟩, ⟨{2, 3, 3}, 3, 3, 3⟩, ⟨{1, 1, 1, 5}, 4, 1, 1⟩,
   ⟨{1, 1, 2, 4}, 4, 3, 3⟩, ⟨{1, 1, 3, 3}, 4, 3, 3⟩, ⟨{1, 2, 2, 3}, 4, 2, 2⟩,
   ⟨{2, 2, 2, 2}, 4, 4, 4⟩, ⟨{1, 1, 1, 1, 4}, 5, 4, 3⟩, ⟨{1, 1, 1, 2, 3}, 5, 3, 2⟩,
   ⟨{1, 1, 2, 2, 2}, 5, 4, 4⟩, ⟨{1, 1, 1, 1, 1, 3}, 6, 3, 2⟩,
   ⟨{1, 1, 1, 1, 2, 2}, 6, 5, 5⟩, ⟨{1, 1, 1, 1, 1, 1, 2}, 7, 5, 4⟩,
   ⟨{1, 1, 1, 1, 1, 1, 1, 1}, 8, 7, 7⟩]

/-- The set of shapes in Table 1. -/
def shapeSet : Finset (Multiset ℕ) := (shapeTable.map ShapeRow.shape).toFinset

/-- The six shapes on which equality is attained. -/
def equalityShapes : Finset (Multiset ℕ) :=
  {{8}, {2, 6}, {3, 5}, {4, 4}, {2, 3, 3}, {2, 2, 2, 2}}

theorem shapeTable_length : shapeTable.length = 22 := by decide

theorem shapeTable_shapes_nodup : (shapeTable.map ShapeRow.shape).Nodup := by decide

theorem shapeSet_card : shapeSet.card = 22 := by decide

/-- Every listed shape is a partition of `8`. -/
theorem shapeTable_partition : ∀ row ∈ shapeTable,
    (∀ i ∈ row.shape, 0 < i) ∧ row.shape.sum = 8 := by decide

/-- The column `r` is the number of summands. -/
theorem shapeTable_r : ∀ row ∈ shapeTable, row.r = Multiset.card row.shape := by decide

private theorem partsGe_eight_mem : ∀ l ∈ partsGe 8 8 1, (l : Multiset ℕ) ∈ shapeSet := by
  decide

/-- **Completeness.** Every partition of `8` occurs in Table 1. -/
theorem parts_mem_shapeSet (p : Nat.Partition 8) : p.parts ∈ shapeSet := by
  set l := p.parts.sort (· ≤ ·) with hl
  have hcoe : (l : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
  have hsum : l.sum = 8 := by
    rw [← Multiset.sum_coe, hcoe, p.parts_sum]
  have hcard : Multiset.card p.parts ≤ 8 := by
    have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1)
      (fun x hx => p.parts_pos hx)
    simpa [p.parts_sum] using h
  have hmem : l ∈ partsGe 8 8 1 := by
    refine mem_partsGe 8 8 1 l (Multiset.pairwise_sort _ _) ?_ hsum ?_
    · intro x hx
      have : x ∈ p.parts := by rw [← hcoe]; exact Multiset.mem_coe.2 hx
      have := p.parts_pos this
      exact ⟨this, this⟩
    · rw [Multiset.length_sort]; exact hcard
  rw [← hcoe]
  exact partsGe_eight_mem l hmem

/-- The listed shapes are exactly the multisets of parts of partitions of `8`. -/
theorem shapeSet_eq_partitions :
    ∀ s : Multiset ℕ, s ∈ shapeSet ↔ ∃ p : Nat.Partition 8, p.parts = s := by
  intro s
  constructor
  · intro hs
    have hs' : ∃ row ∈ shapeTable, row.shape = s := by
      simpa [shapeSet] using hs
    obtain ⟨row, hrow, rfl⟩ := hs'
    exact ⟨⟨row.shape, fun hi => (shapeTable_partition row hrow).1 _ hi,
      (shapeTable_partition row hrow).2⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact parts_mem_shapeSet p

/-- There are exactly `22` partitions of `8`. -/
theorem card_partition_eight : Fintype.card (Nat.Partition 8) = 22 := by
  rw [← shapeSet_card, ← Finset.card_univ]
  exact Finset.card_bij (fun p _ => p.parts) (fun p _ => parts_mem_shapeSet p)
    (fun p _ q _ h => Nat.Partition.ext h)
    (fun s hs => by
      obtain ⟨p, hp⟩ := (shapeSet_eq_partitions s).1 hs
      exact ⟨p, Finset.mem_univ _, hp⟩)

/-! ## The bounds of Theorem A -/

/-- The automorphic upper bound never exceeds the number of summands. -/
theorem bound_le_r : ∀ row ∈ shapeTable, row.bound ≤ row.r := by decide

/-- Equality `bound = r` holds exactly on the six shapes `8, 2+6, 3+5, 4+4, 2+3+3, 2^4`. -/
theorem bound_eq_r_iff :
    ∀ row ∈ shapeTable, row.bound = row.r ↔ row.shape ∈ equalityShapes := by
  decide

/-- Exactly sixteen rows have a strict bound. -/
theorem strict_count :
    (shapeTable.filter (fun row => decide (row.bound < row.r))).length = 16 := by
  decide

/-- Exactly six rows attain equality. -/
theorem equality_count :
    (shapeTable.filter (fun row => decide (row.bound = row.r))).length = 6 := by decide

/-- The finite character maxima respect the automorphic bounds. -/
theorem finiteMax_le_bound : ∀ row ∈ shapeTable, row.finiteMax ≤ row.bound := by decide

/-- The finite tests attain `r` exactly on the six equality shapes (the assertion
`eligible` of `verify_partitions.py`). -/
theorem finiteMax_eq_r_iff :
    ∀ row ∈ shapeTable, row.finiteMax = row.r ↔ row.shape ∈ equalityShapes := by decide

/-- Rows where the finite tests stop strictly below the automorphic bound. -/
theorem finiteMax_lt_bound_shapes :
    (shapeTable.filter (fun row => decide (row.finiteMax < row.bound))).map ShapeRow.shape =
      [{2, 2, 4}, {1, 1, 1, 1, 4}, {1, 1, 1, 2, 3}, {1, 1, 1, 1, 1, 3},
        {1, 1, 1, 1, 1, 1, 2}] := by decide

/-- The bound of a shape (looked up in Table 1; `0` off the table). -/
def boundOf (s : Multiset ℕ) : ℕ :=
  ((shapeTable.find? (fun row => decide (row.shape = s))).map ShapeRow.bound).getD 0

theorem boundOf_le_card : ∀ s ∈ shapeSet, boundOf s ≤ Multiset.card s := by decide

theorem boundOf_eq_card_iff :
    ∀ s ∈ shapeSet, boundOf s = Multiset.card s ↔ s ∈ equalityShapes := by decide

/-! ## Theorem A, conditional on the analytic per-shape bounds -/

/-- Analytic input for one isobaric sum `Π = ⊞ A_i` of distinct unitary orthogonal cusps
on `GL_8` with trivial central character.  `poleWedge3` and `poleSym2` are the pole orders
`p(L^S(s, Π, ∧³))` and `p(L^S(s, Π, Sym²))` at `s = 1`.

* `poleSym2_eq` is the symmetric-square count of Section 2: one simple pole per diagonal
  term `Sym² A_i` and no pole in the Rankin–Selberg cross terms (Jacquet–Shalika, Shahidi).
* `poleWedge3_le` is the per-shape analytic bound proved in Sections 3–6 of the paper.

These are hypotheses: the automorphic `L`-function theory is not formalized. -/
structure ExteriorCubePoleInput where
  shape : Multiset ℕ
  shape_partition : ∃ p : Nat.Partition 8, p.parts = shape
  poleWedge3 : ℤ
  poleSym2 : ℤ
  poleSym2_eq : poleSym2 = Multiset.card shape
  poleWedge3_le : poleWedge3 ≤ boundOf shape

/-- **Theorem A** (pole bound): `p(∧³) ≤ r = p(Sym²)`. -/
theorem theoremA_le (P : ExteriorCubePoleInput) :
    P.poleWedge3 ≤ Multiset.card P.shape ∧ P.poleSym2 = Multiset.card P.shape := by
  refine ⟨le_trans P.poleWedge3_le ?_, P.poleSym2_eq⟩
  have hs := (shapeSet_eq_partitions P.shape).2 P.shape_partition
  exact_mod_cast boundOf_le_card _ hs

/-- **Theorem A** (equality classification): equality forces one of the six shapes. -/
theorem theoremA_equality (P : ExteriorCubePoleInput)
    (h : P.poleWedge3 = Multiset.card P.shape) : P.shape ∈ equalityShapes := by
  have hs := (shapeSet_eq_partitions P.shape).2 P.shape_partition
  have h1 := P.poleWedge3_le
  have h2 := boundOf_le_card _ hs
  have : boundOf P.shape = Multiset.card P.shape := by
    have : (Multiset.card P.shape : ℤ) ≤ boundOf P.shape := h ▸ h1
    omega
  exact (boundOf_eq_card_iff _ hs).1 this

end Langlands.ExteriorCubeConverse


