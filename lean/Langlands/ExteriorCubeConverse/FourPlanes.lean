import Mathlib

/-!
# Paper 28, Section 4.1: four orthogonal planes (shape `2^4`)

Let `V_1, …, V_4` be orthogonal Weil planes with common quadratic field `K`; on `W_K` the
plane `V_i` has the opposite pair of weights `{±x_i}` (written additively).  The triple
multiplicity `m_{ijl}` is the number of signed vanishing sums `±x_i ± x_j ± x_l = 0` up to
global sign.

* `saturation_pattern`: the inequalities `m_{ijl} + m_{ijh} ≤ 2` together with
  `Σ m = 4` force every triple multiplicity to be `1`.
* `four_plane_rigidity` (**the rigidity theorem**): if four opposite pairs in an abelian
  group are distinct and every triple has a vanishing signed sum, then every weight has
  order dividing `3` (`3 • x_i = 0`), and `x_1, x_2` are nonzero and not proportional
  over `{0, ±1}`, so they generate a copy of `𝔽₃²`.
* `zmod9_unique`: in `(ℤ/9)²` the only fourfold saturated quadruple of opposite pairs is
  the order-three subgroup (the census of `four_pairs.py`, proved structurally rather
  than by enumerating the `91,390` quadruples).
* `f3_converse`: conversely the four opposite pairs of `𝔽₃²` give multiplicity one in each
  triple; the `𝔽₅²` and `ℤ²` controls give only two saturated triples.
* The order-18 group `C_3² ⋊ C_2`: traces `(8,56,36)`, `(-1,2,0)`, `(0,0,4)` and the averaged
  multiplicities `4 = 4`.
* `mixed_control`: the mixed-determinant `S_3 × S_3` control has cube multiplicity `0`.
* The arithmetic example `x³ - d`, `d = 2, 5, 10, 50`: root counts at `7, 11, 127`.
-/

namespace Langlands.ExteriorCubeConverse.FourPlanes

/-! ## Saturation -/

/-- Triples of four planes are indexed by the omitted plane; the pair `{i, j}` lies in the
two triples omitting its complement.  So the six inequalities `2 m_{ijl} + 2 m_{ijh} ≤ 4` say
`m_a + m_b ≤ 2` for every pair `a ≠ b`. -/
theorem saturation_pattern (m : Fin 4 → ℕ) (hpair : ∀ a b, a ≠ b → m a + m b ≤ 2)
    (hsum : m 0 + m 1 + m 2 + m 3 = 4) : ∀ a, m a = 1 := by
  have h01 := hpair 0 1 (by decide); have h02 := hpair 0 2 (by decide)
  have h03 := hpair 0 3 (by decide); have h12 := hpair 1 2 (by decide)
  have h13 := hpair 1 3 (by decide); have h23 := hpair 2 3 (by decide)
  intro a; fin_cases a <;> simp <;> omega

/-- The finite pattern check of `four_pairs.py`: the only multiplicity vectors in
`{0,1,2}⁴` with sum `4` and pairwise sums `≤ 2` is `(1,1,1,1)`. -/
theorem saturation_patterns_finite :
    ∀ m : Fin 4 → Fin 3, (∑ i, (m i : ℕ)) = 4 → (∀ a b, a ≠ b → (m a : ℕ) + m b ≤ 2) →
      ∀ a, (m a : ℕ) = 1 := by decide

/-! ## Signed vanishing sums -/

variable {G : Type*} [AddCommGroup G]

/-- Some signed sum `±x ± y ± z` vanishes (the first sign normalized). -/
def SZ (x y z : G) : Prop := x + y + z = 0 ∨ x + y - z = 0 ∨ x - y + z = 0 ∨ x - y - z = 0

/-- Distinct opposite pairs `{±x} ≠ {±y}`. -/
def DistinctPairs (x y : G) : Prop := x ≠ y ∧ x ≠ -y

/-- Close an abelian-group linear goal from `h` or `-h` (fails if neither works). -/
macro "lcab " h:term : tactic =>
  `(tactic| first
    | linear_combination (norm := abel1) $h:term
    | linear_combination (norm := abel1) -$h:term
    | linear_combination (norm := abel1) (2 : ℤ) • $h:term
    | linear_combination (norm := abel1) (-2 : ℤ) • $h:term)

theorem SZ_neg_snd {x y z : G} : SZ x (-y) z ↔ SZ x y z := by
  unfold SZ
  constructor
  · rintro (h | h | h | h)
    · right; right; left; lcab h
    · right; right; right; lcab h
    · left; lcab h
    · right; left; lcab h
  · rintro (h | h | h | h)
    · right; right; left; lcab h
    · right; right; right; lcab h
    · left; lcab h
    · right; left; lcab h

theorem SZ_neg_thd {x y z : G} : SZ x y (-z) ↔ SZ x y z := by
  unfold SZ
  constructor
  · rintro (h | h | h | h)
    · right; left; lcab h
    · left; lcab h
    · right; right; right; lcab h
    · right; right; left; lcab h
  · rintro (h | h | h | h)
    · right; left; lcab h
    · left; lcab h
    · right; right; right; lcab h
    · right; right; left; lcab h

theorem SZ_swap {x y z : G} : SZ x z y ↔ SZ x y z := by
  unfold SZ
  constructor
  · rintro (h | h | h | h)
    · left; lcab h
    · right; right; left; lcab h
    · right; left; lcab h
    · right; right; right; lcab h
  · rintro (h | h | h | h)
    · left; lcab h
    · right; right; left; lcab h
    · right; left; lcab h
    · right; right; right; lcab h

theorem DP_neg {x y : G} : DistinctPairs x (-y) ↔ DistinctPairs x y := by
  unfold DistinctPairs; rw [neg_neg]; exact and_comm

theorem DP_symm {x y : G} : DistinctPairs x y → DistinctPairs y x := by
  rintro ⟨h1, h2⟩; exact ⟨fun h => h1 h.symm, fun h => h2 (by rw [h, neg_neg])⟩

theorem not_DP_of_pm {y z : G} (h : z = y ∨ z = -y) : ¬ DistinctPairs y z := by
  rintro ⟨h1, h2⟩
  rcases h with rfl | rfl
  · exact h1 rfl
  · exact h2 (by rw [neg_neg])

/-- The third weight of a vanishing triple is `±(x + y)` or `±(x - y)`. -/
theorem SZ_third {x y z : G} (h : SZ x y z) :
    z = x + y ∨ z = -(x + y) ∨ z = x - y ∨ z = -(x - y) := by
  rcases h with h | h | h | h
  · right; left; lcab h
  · left; lcab h
  · right; right; right; lcab h
  · right; right; left; lcab h

/-- A vanishing triple through `0` has its other two pairs equal. -/
theorem not_DP_of_SZ_zero {y z : G} (h : SZ 0 y z) : ¬ DistinctPairs y z := by
  apply not_DP_of_pm
  rcases h with h | h | h | h
  · right; lcab h
  · left; lcab h
  · left; lcab h
  · right; lcab h

/-- **Normalized core.** Weights `a, b, a+b, a-b` with distinct pairs and vanishing
triples `{a, a+b, a-b}` and `{b, a+b, a-b}` satisfy `3a = 3b = 0`. -/
theorem core (a b : G) (ha3 : DistinctPairs a (a + b))
    (ha4 : DistinctPairs a (a - b)) (hb3 : DistinctPairs b (a + b))
    (hb4 : DistinctPairs b (a - b))
    (h134 : SZ a (a + b) (a - b)) (h234 : SZ b (a + b) (a - b)) :
    3 • a = 0 ∧ 3 • b = 0 := by
  have n1 : a + 2 • b ≠ 0 := fun h => hb3.2 (by lcab h)
  have n2 : a - 2 • b ≠ 0 := fun h => hb4.1 (by lcab h)
  have n3 : 2 • a + b ≠ 0 := fun h => ha3.2 (by lcab h)
  have n4 : b - 2 • a ≠ 0 := fun h => ha4.2 (by lcab h)
  have n5 : a ≠ 0 := fun h => hb3.1 (by rw [h, zero_add])
  have n6 : b ≠ 0 := fun h => ha3.1 (by rw [h, add_zero])
  constructor
  · rcases h134 with h | h | h | h
    · lcab h
    · exact (n1 (by lcab h)).elim
    · exact (n2 (by lcab h)).elim
    · exact (n5 (by lcab h)).elim
  · rcases h234 with h | h | h | h
    · exact (n3 (by lcab h)).elim
    · lcab h
    · exact (n6 (by lcab h)).elim
    · exact (n4 (by lcab h)).elim

/-- The core with the two remaining weights given up to sign. -/
theorem core' (a b c d : G) (hc : c = a + b ∨ c = -(a + b)) (hd : d = a - b ∨ d = -(a - b))
    (pac : DistinctPairs a c) (pad : DistinctPairs a d) (pbc : DistinctPairs b c)
    (pbd : DistinctPairs b d) (sa : SZ a c d) (sb : SZ b c d) : 3 • a = 0 ∧ 3 • b = 0 := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    (try simp only [SZ_neg_snd, SZ_neg_thd, DP_neg] at *) <;> exact core a b pac pad pbc pbd sa sb

/-- **Four-plane rigidity** (Section 4.1).  Four distinct opposite pairs `{±x_i}` in an
abelian group, each triple of which has a vanishing signed sum, consist of nonzero elements
of order dividing three. -/
theorem four_plane_rigidity (x : Fin 4 → G)
    (hd : ∀ i j, i ≠ j → DistinctPairs (x i) (x j))
    (hsz : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → SZ (x i) (x j) (x l)) :
    (∀ i, 3 • x i = 0) ∧ (∀ i, x i ≠ 0) := by
  have d02 := hd 0 2 (by decide); have d03 := hd 0 3 (by decide)
  have d12 := hd 1 2 (by decide); have d13 := hd 1 3 (by decide)
  have d23 := hd 2 3 (by decide)
  have s012 := hsz 0 1 2 (by decide) (by decide) (by decide)
  have s013 := hsz 0 1 3 (by decide) (by decide) (by decide)
  have s023 := hsz 0 2 3 (by decide) (by decide) (by decide)
  have s123 := hsz 1 2 3 (by decide) (by decide) (by decide)
  have fam : ∀ z : G, SZ (x 0) (x 1) z →
      (z = x 0 + x 1 ∨ z = -(x 0 + x 1)) ∨ (z = x 0 - x 1 ∨ z = -(x 0 - x 1)) := by
    intro z hz
    rcases SZ_third hz with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have same : ∀ w : G, (x 2 = w ∨ x 2 = -w) → (x 3 = w ∨ x 3 = -w) → False := by
    intro w h2 h3
    apply not_DP_of_pm _ d23
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · left; rw [h2, h3]
    · right; rw [h2, h3]
    · right; rw [h2, h3, neg_neg]
    · left; rw [h2, h3]
  have key : 3 • x 0 = 0 ∧ 3 • x 1 = 0 := by
    rcases fam _ s012 with hc | hc <;> rcases fam _ s013 with hd' | hd'
    · exact (same _ hc hd').elim
    · exact core' _ _ _ _ hc hd' d02 d03 d12 d13 s023 s123
    · exact core' _ _ _ _ hd' hc d03 d02 d13 d12 (SZ_swap.2 s023) (SZ_swap.2 s123)
    · exact (same _ hc hd').elim
  have h3 : ∀ z : G, (z = x 0 + x 1 ∨ z = -(x 0 + x 1) ∨ z = x 0 - x 1 ∨ z = -(x 0 - x 1)) →
      3 • z = 0 := by
    rintro z (rfl | rfl | rfl | rfl) <;> simp [smul_add, smul_sub, key.1, key.2]
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · fin_cases i
    · exact key.1
    · exact key.2
    · exact h3 _ (SZ_third s012)
    · exact h3 _ (SZ_third s013)
  · obtain ⟨j, l, hij, hil, hjl⟩ : ∃ j l : Fin 4, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
      fin_cases i
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    have := hsz i j l hij hil hjl
    rw [hi] at this
    exact not_DP_of_SZ_zero this (hd j l hjl)

/-! ## Uniqueness in `(ℤ/9)²` -/

/-- The eight nonzero elements of the order-three subgroup of `(ℤ/9)²`. -/
def torsion3 : Finset (ZMod 9 × ZMod 9) :=
  (Finset.univ.filter fun v => 3 • v = 0 ∧ v ≠ 0)

theorem torsion3_card : torsion3.card = 8 := by decide

/-- Its four opposite pairs. -/
def torsion3Pairs : Finset (Finset (ZMod 9 × ZMod 9)) := torsion3.image fun v => {v, -v}

theorem torsion3Pairs_card : torsion3Pairs.card = 4 := by decide

/-- **Unique fourfold saturation in `(ℤ/9)²`** (`four_pairs.py`: exactly one of the
`91,390` quadruples).  Any four distinct opposite pairs in `(ℤ/9)²` with all four triples
saturated are the four opposite pairs of the order-three subgroup. -/
theorem zmod9_unique (x : Fin 4 → ZMod 9 × ZMod 9)
    (hd : ∀ i j, i ≠ j → DistinctPairs (x i) (x j))
    (hsz : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → SZ (x i) (x j) (x l)) :
    Finset.univ.image (fun i => ({x i, -x i} : Finset (ZMod 9 × ZMod 9))) = torsion3Pairs := by
  obtain ⟨h3, hnz⟩ := four_plane_rigidity x hd hsz
  have hsub : Finset.univ.image (fun i => ({x i, -x i} : Finset (ZMod 9 × ZMod 9))) ⊆
      torsion3Pairs := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_image.2 ⟨x i, by simp only [torsion3, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h3 i, hnz i⟩, rfl⟩
  have hinj : Function.Injective (fun i => ({x i, -x i} : Finset (ZMod 9 × ZMod 9))) := by
    intro i j hij
    by_contra hne
    have hmem : x i ∈ ({x j, -x j} : Finset _) := by
      have : x i ∈ ({x i, -x i} : Finset _) := by simp
      simpa [hij] using this
    rcases Finset.mem_insert.1 hmem with h | h
    · exact (hd i j hne).1 h
    · exact (hd i j hne).2 (Finset.mem_singleton.1 h)
  have hcard : (Finset.univ.image (fun i => ({x i, -x i} : Finset (ZMod 9 × ZMod 9)))).card = 4 := by
    rw [Finset.card_image_of_injective _ hinj]; rfl
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, torsion3Pairs_card])

/-! ## Converse and controls -/

/-- Multiplicity of the trivial character in `V_x ⊗ V_y ⊗ V_z`: the number of the eight
signed sums vanishing, divided by two (the outer coset exchanges opposite signs). -/
def tripleMult {H : Type*} [AddCommGroup H] [DecidableEq H] (x y z : H) : ℕ :=
  ((Finset.univ : Finset (Bool × Bool × Bool)).filter fun e =>
      (if e.1 then x else -x) + (if e.2.1 then y else -y) + (if e.2.2 then z else -z) = 0).card / 2

/-- **Converse over `𝔽₃²`**: the four opposite pairs `a, b, a+b, a-b` give multiplicity one
in each of the four triples. -/
theorem f3_converse :
    let w : Fin 4 → ZMod 3 × ZMod 3 := ![(1, 0), (0, 1), (1, 1), (1, 2)]
    tripleMult (w 1) (w 2) (w 3) = 1 ∧ tripleMult (w 0) (w 2) (w 3) = 1 ∧
      tripleMult (w 0) (w 1) (w 3) = 1 ∧ tripleMult (w 0) (w 1) (w 2) = 1 := by decide

/-- Control: the same pattern `a, b, a+b, a-b` with independent `a, b ∈ 𝔽₅²` saturates only
two triples (pole order `2 < 4`). -/
theorem f5_control :
    let w : Fin 4 → ZMod 5 × ZMod 5 := ![(1, 0), (0, 1), (1, 1), (1, 4)]
    tripleMult (w 1) (w 2) (w 3) + tripleMult (w 0) (w 2) (w 3) +
      tripleMult (w 0) (w 1) (w 3) + tripleMult (w 0) (w 1) (w 2) = 2 := by decide

/-- Control: the free rank-two lattice version also gives `2`. -/
theorem z2_control :
    let w : Fin 4 → ℤ × ℤ := ![(1, 0), (0, 1), (1, 1), (1, -1)]
    tripleMult (w 1) (w 2) (w 3) + tripleMult (w 0) (w 2) (w 3) +
      tripleMult (w 0) (w 1) (w 3) + tripleMult (w 0) (w 1) (w 2) = 2 := by decide

/-! ## The group of order 18 -/

/-- The group `𝔽₃² ⋊ C₂` (inversion), elements `(v, e)`. -/
abbrev G18 := (ZMod 3 × ZMod 3) × Bool

def mul18 (g h : G18) : G18 :=
  (g.1 + (if g.2 then -h.1 else h.1), xor g.2 h.2)

/-- Character of `V = V_1 ⊕ ⋯ ⊕ V_4`: the sum of the eight nontrivial characters of `N`
on `N`, which is `9[n = 0] - 1`, and `0` off `N` (the planes are induced). -/
def chi18 (g : G18) : ℤ := if g.2 then 0 else if g.1 = 0 then 8 else -1

def pow2_18 (g : G18) : G18 := mul18 g g
def pow3_18 (g : G18) : G18 := mul18 g (mul18 g g)

def ext18 (g : G18) : ℤ :=
  chi18 g ^ 3 - 3 * chi18 g * chi18 (pow2_18 g) + 2 * chi18 (pow3_18 g)
def sym18 (g : G18) : ℤ := chi18 g ^ 2 + chi18 (pow2_18 g)

/-- Traces `(V, ∧³V, Sym²V)`: `(8,56,36)` at the identity, `(-1,2,0)` on rotations and
`(0,0,4)` on reflections (the Newton numerators are `6·∧³` and `2·Sym²`). -/
theorem traces18 :
    (∀ g : G18, g.2 = false → g.1 = 0 → (chi18 g, ext18 g, sym18 g) = (8, 6 * 56, 2 * 36)) ∧
    (∀ g : G18, g.2 = false → g.1 ≠ 0 → (chi18 g, ext18 g, sym18 g) = (-1, 6 * 2, 2 * 0)) ∧
    (∀ g : G18, g.2 = true → (chi18 g, ext18 g, sym18 g) = (0, 6 * 0, 2 * 4)) := by decide

/-- Both averaged multiplicities are four: `dim (∧³V)^G = dim (Sym²V)^G = 4`. -/
theorem averages18 : (∑ g : G18, ext18 g) = 6 * 18 * 4 ∧ (∑ g : G18, sym18 g) = 2 * 18 * 4 := by
  decide

/-- The mixed-determinant `S₃ × S₃` control: cube multiplicity `0`, symmetric-square
multiplicity `4`.  Classes: identity, transposition, three-cycle. -/
theorem mixed_control :
    let sizes : Fin 3 → ℤ := ![1, 3, 2]
    let sgn : Fin 3 → ℤ := ![1, -1, 1]
    let U : Fin 3 → ℤ := ![2, 0, -1]
    let sq : Fin 3 → Fin 3 := ![0, 0, 2]
    let cu : Fin 3 → Fin 3 := ![0, 1, 0]
    let tr : Fin 3 → Fin 3 → ℤ := fun i j => U i * (1 + sgn j) + U j * (1 + sgn i)
    (∑ i, ∑ j, sizes i * sizes j *
        (tr i j ^ 3 - 3 * tr i j * tr (sq i) (sq j) + 2 * tr (cu i) (cu j))) = 0 ∧
    (∑ i, ∑ j, sizes i * sizes j * (tr i j ^ 2 + tr (sq i) (sq j))) = 2 * 36 * 4 := by
  decide

/-! ## The arithmetic example over `ℚ` -/

/-- Number of cube roots of `d` modulo `p`. -/
def cubeRoots (p d : ℕ) : ℕ := ((Finset.range p).filter fun x => x ^ 3 % p = d % p).card

/-- Root counts of `x³ - d`, `d = 2, 5, 10, 50`, at `7, 11, 127`: the three possible
Frobenius classes (adjoint traces `-1, 0, 8`). -/
theorem root_counts :
    (cubeRoots 7 2, cubeRoots 7 5, cubeRoots 7 10, cubeRoots 7 50) = (0, 0, 0, 3) ∧
    (cubeRoots 11 2, cubeRoots 11 5, cubeRoots 11 10, cubeRoots 11 50) = (1, 1, 1, 1) ∧
    (cubeRoots 127 2, cubeRoots 127 5, cubeRoots 127 10, cubeRoots 127 50) = (3, 3, 3, 3) := by
  decide

end Langlands.ExteriorCubeConverse.FourPlanes





