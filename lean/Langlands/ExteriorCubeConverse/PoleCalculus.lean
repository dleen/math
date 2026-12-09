import Mathlib

/-!
# Paper 28, Section 2: the pole-counting calculus

Character-level formalization of the counting tools of Section 2 of Preprint 28.

* **The exterior-cube decomposition (2.1).**  For Satake multisets `s, t` (eigenvalues of
  `V, W`) the elementary symmetric functions satisfy
  `e₃(s + t) = e₃ s + e₂ s · e₁ t + e₁ s · e₂ t + e₃ t`, which is the trace identity for
  `∧³(V ⊕ W) = ∧³V ⊕ ∧²V ⊗ W ⊕ V ⊗ ∧²W ⊕ ∧³W` (`esymm_three_add`); iterating gives the
  full formula (2.1) for any number of summands.  The symmetric square splits as
  diagonal terms plus one Rankin–Selberg cross term per pair (`hsymm_two_add`).
* **Newton identities** used by `verify_partitions.py`:
  `2 e₂ = p₁² - p₂` and `6 e₃ = p₁³ - 3 p₁ p₂ + 2 p₃` (`two_esymm_two`, `six_esymm_three`).
* **Dimension check of (2.1)** on all 22 shapes.
* **Triples of quadratic characters (Section 3).**  For a finite set `X` of distinct
  quadratic characters (elements of a Boolean group, written additively) let `T(X)` be the
  number of 3-subsets with trivial product.  We prove: two triples share at most one
  member; `3 T(X) ≤ |X|(|X|-1)/2`; `T(X) ≤ 1` for `|X| ≤ 4`; `T(X) ≤ 2` for `|X| = 5`;
  `T(X) ≤ 4` for `|X| = 6`; and `T(X) ≤ 7` for eight characters with trivial product,
  with `T(X) ≤ 5` when `𝟙 ∉ X`.  The seven Fano triples with the trivial line attain `7`.
-/

namespace Langlands.ExteriorCubeConverse.PoleCalculus

open Multiset

/-! ## Elementary symmetric functions of Satake multisets -/

section Esymm

variable {R : Type*} [CommRing R]

/-- Power sums. -/
def psum (s : Multiset R) (k : ℕ) : R := (s.map (· ^ k)).sum

@[simp] theorem psum_zero (k : ℕ) : psum (0 : Multiset R) k = 0 := by simp [psum]

@[simp] theorem psum_cons (a : R) (s : Multiset R) (k : ℕ) :
    psum (a ::ₘ s) k = a ^ k + psum s k := by simp [psum]

theorem psum_add (s t : Multiset R) (k : ℕ) : psum (s + t) k = psum s k + psum t k := by
  simp [psum]

theorem esymm_cons_succ (a : R) (s : Multiset R) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.prod_cons, Multiset.sum_map_mul_left]

@[simp] theorem esymm_zero_mset (n : ℕ) : (0 : Multiset R).esymm (n + 1) = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_right]

theorem esymm_one_eq (s : Multiset R) : s.esymm 1 = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [esymm_cons_succ, ih]; simp [add_comm]

/-- Newton: `2 e₂ = p₁² - p₂`. -/
theorem two_esymm_two (s : Multiset R) : 2 * s.esymm 2 = psum s 1 ^ 2 - psum s 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [esymm_cons_succ, esymm_one_eq, psum_cons, psum_cons]
    have h1 : psum s 1 = s.sum := by simp [psum]
    rw [h1] at ih ⊢
    linear_combination ih

/-- Newton: `6 e₃ = p₁³ - 3 p₁ p₂ + 2 p₃` (the exterior-cube character formula). -/
theorem six_esymm_three (s : Multiset R) :
    6 * s.esymm 3 = psum s 1 ^ 3 - 3 * psum s 1 * psum s 2 + 2 * psum s 3 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have e : (a ::ₘ s).esymm 3 = s.esymm 3 + a * s.esymm 2 := esymm_cons_succ a s 2
    rw [e, psum_cons, psum_cons, psum_cons]
    have h2 := two_esymm_two s
    linear_combination ih + 3 * a * h2

/-- Additivity of `e₁, e₂, e₃` under direct sum (the decomposition (2.1)). -/
theorem esymm_add_low (s t : Multiset R) :
    (s + t).esymm 1 = s.esymm 1 + t.esymm 1 ∧
    (s + t).esymm 2 = s.esymm 2 + s.esymm 1 * t.esymm 1 + t.esymm 2 ∧
    (s + t).esymm 3 =
      s.esymm 3 + s.esymm 2 * t.esymm 1 + s.esymm 1 * t.esymm 2 + t.esymm 3 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Multiset.cons_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [esymm_cons_succ, esymm_cons_succ, h1]; simp only [Multiset.esymm_zero]; ring
    · rw [esymm_cons_succ, esymm_cons_succ, h2, h1, esymm_cons_succ]
      simp only [Multiset.esymm_zero]; ring
    · rw [esymm_cons_succ, esymm_cons_succ, h3, h2, esymm_cons_succ, esymm_cons_succ]
      simp only [Multiset.esymm_zero]; ring

/-- **(2.1) for two summands**: `∧³(V ⊕ W) = ∧³V ⊕ ∧²V⊗W ⊕ V⊗∧²W ⊕ ∧³W` on traces. -/
theorem esymm_three_add (s t : Multiset R) :
    (s + t).esymm 3 =
      s.esymm 3 + s.esymm 2 * t.esymm 1 + s.esymm 1 * t.esymm 2 + t.esymm 3 :=
  (esymm_add_low s t).2.2

/-- **(2.1) for three summands**, displaying the pure cubes, the six square–linear terms
`∧²V_i ⊗ V_j` (`i ≠ j`) and the triple term `V_1 ⊗ V_2 ⊗ V_3`. -/
theorem esymm_three_add_three (s t u : Multiset R) :
    (s + t + u).esymm 3 =
      (s.esymm 3 + t.esymm 3 + u.esymm 3) +
      (s.esymm 2 * t.esymm 1 + s.esymm 2 * u.esymm 1 + t.esymm 2 * s.esymm 1 +
        t.esymm 2 * u.esymm 1 + u.esymm 2 * s.esymm 1 + u.esymm 2 * t.esymm 1) +
      s.esymm 1 * t.esymm 1 * u.esymm 1 := by
  obtain ⟨a1, a2, a3⟩ := esymm_add_low s t
  rw [esymm_three_add, a1, a2, a3]
  ring

/-- Complete homogeneous degree two (trace of `Sym²`): `h₂ = (p₁² + p₂)/2`, written
without division as `e₁² - e₂`. -/
def hsymm2 (s : Multiset R) : R := s.esymm 1 ^ 2 - s.esymm 2

theorem two_hsymm2 (s : Multiset R) : 2 * hsymm2 s = psum s 1 ^ 2 + psum s 2 := by
  have h := two_esymm_two s
  have h1 : psum s 1 = s.esymm 1 := by rw [esymm_one_eq]; simp [psum]
  unfold hsymm2
  rw [h1] at h ⊢
  linear_combination -h

/-- **Symmetric square of an isobaric sum**: diagonal terms `Sym² V, Sym² W` plus one
Rankin–Selberg term `V ⊗ W`. -/
theorem hsymm_two_add (s t : Multiset R) :
    hsymm2 (s + t) = hsymm2 s + s.esymm 1 * t.esymm 1 + hsymm2 t := by
  obtain ⟨a1, a2, -⟩ := esymm_add_low s t
  unfold hsymm2
  rw [a1, a2]
  ring

end Esymm

/-! ## Dimension check of (2.1) on all shapes -/

/-- Dimension identity behind (2.1): `C(n+m,3) = C(n,3) + C(n,2) m + n C(m,2) + C(m,3)`. -/
theorem choose_three_add (n m : ℕ) :
    Nat.choose (n + m) 3 = Nat.choose n 3 + Nat.choose n 2 * m + n * Nat.choose m 2 +
      Nat.choose m 3 := by
  have := Nat.add_choose_eq n m 3
  rw [this]
  simp [Finset.Nat.antidiagonal_succ, Nat.choose_one_right]
  ring

/-- Every shape of degree eight gives `dim ∧³ = 56` and `dim Sym² = 36`. -/
theorem dims_eight : Nat.choose 8 3 = 56 ∧ Nat.choose 9 2 = 36 := by decide

/-! ## Triples of quadratic characters -/

section Boolean

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The triples of `X` with trivial product (additively: zero sum). -/
def triples (X : Finset G) : Finset (Finset G) :=
  (X.powersetCard 3).filter (fun t => t.sum id = 0)

/-- `T(X)`. -/
def T (X : Finset G) : ℕ := (triples X).card

theorem mem_triples {X t : Finset G} :
    t ∈ triples X ↔ t ⊆ X ∧ t.card = 3 ∧ t.sum id = 0 := by
  simp [triples, Finset.mem_powersetCard, and_assoc]

variable (h2 : ∀ x : G, x + x = 0)
include h2

omit [DecidableEq G] in
theorem neg_eq_self' (x : G) : -x = x := neg_eq_of_add_eq_zero_right (h2 x)

/-- A triple containing two distinct members `x, y` is `{x, y, x + y}`. -/
theorem triple_eq {X t : Finset G} (ht : t ∈ triples X) {x y : G} (hx : x ∈ t) (hy : y ∈ t)
    (hxy : x ≠ y) : t = {x, y, x + y} := by
  rw [mem_triples] at ht
  obtain ⟨-, hc, hs⟩ := ht
  have hy' : y ∈ t.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have hc2 : ((t.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hc]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hc2
  have hsum : t.sum id = x + (y + z) := by
    rw [← Finset.add_sum_erase t id hx, ← Finset.add_sum_erase _ id hy', hz]
    simp
  have hz' : z = x + y := by
    rw [hsum] at hs
    have : z = -(x + y) := by
      rw [eq_neg_iff_add_eq_zero]; rw [← hs]; abel
    rw [this, neg_eq_self' h2]
  have : t = insert x (insert y ((t.erase x).erase y)) := by
    rw [Finset.insert_erase hy', Finset.insert_erase hx]
  rw [this, hz, hz']

/-- **Two triples share at most one member.** -/
theorem triples_inter_card_le_one {X t u : Finset G} (ht : t ∈ triples X) (hu : u ∈ triples X)
    (htu : t ≠ u) : (t ∩ u).card ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hlt
  rw [Finset.mem_inter] at hx hy
  exact htu ((triple_eq h2 ht hx.1 hy.1 hxy).trans (triple_eq h2 hu hx.2 hy.2 hxy).symm)

/-- No triple contains `0` (the trivial character): `0 + y + z = 0` forces `y = z`. -/
theorem zero_not_mem_triple {X t : Finset G} (ht : t ∈ triples X) : (0 : G) ∉ t := by
  intro h0
  have hc := (mem_triples.1 ht).2.1
  obtain ⟨y, hy, hy0⟩ := Finset.exists_mem_ne (show 1 < t.card by omega) 0
  have he := triple_eq h2 ht h0 hy hy0.symm
  have : ({0, y, 0 + y} : Finset G) = {0, y} := by rw [zero_add]; ext; simp
  rw [he, this] at hc
  have := Finset.card_le_two (a := (0 : G)) (b := y)
  omega

/-- The triples through `x`. -/
def triplesThrough (X : Finset G) (x : G) : Finset (Finset G) := (triples X).filter (x ∈ ·)

/-- **Degree bound.** The triples through `x` pair off the other points:
`2 · #(triples through x) ≤ |X| - 1`. -/
theorem two_mul_card_triplesThrough_le (X : Finset G) (x : G) :
    2 * (triplesThrough X x).card ≤ (X.erase x).card := by
  have hdisj : ((triplesThrough X x : Set (Finset G))).PairwiseDisjoint (fun t => t.erase x) := by
    intro t ht u hu htu
    simp only [Finset.coe_filter, triplesThrough, Set.mem_ofPred_eq] at ht hu
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzt hzu
    rw [Finset.mem_erase] at hzt hzu
    have hi := triples_inter_card_le_one h2 ht.1 hu.1 htu
    have : 1 < (t ∩ u).card := Finset.one_lt_card.2
      ⟨x, Finset.mem_inter.2 ⟨ht.2, hu.2⟩, z, Finset.mem_inter.2 ⟨hzt.2, hzu.2⟩, hzt.1.symm⟩
    omega
  have hsub : (triplesThrough X x).biUnion (fun t => t.erase x) ⊆ X.erase x := by
    intro z hz
    simp only [Finset.mem_biUnion, triplesThrough, Finset.mem_filter] at hz
    obtain ⟨t, ⟨ht, -⟩, hz⟩ := hz
    rw [Finset.mem_erase] at hz ⊢
    exact ⟨hz.1, (mem_triples.1 ht).1 hz.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  have : ∀ t ∈ triplesThrough X x, (t.erase x).card = 2 := by
    intro t ht
    simp only [triplesThrough, Finset.mem_filter] at ht
    rw [Finset.card_erase_of_mem ht.2, (mem_triples.1 ht.1).2.1]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul] at hcard
  omega

omit h2 in
theorem inter_triple_card {X t : Finset G} (ht : t ∈ triples X) : (X ∩ t).card = 3 := by
  rw [Finset.inter_eq_right.2 (mem_triples.1 ht).1, (mem_triples.1 ht).2.1]

omit h2 in
/-- Double counting with a degree bound `n`: `3 T(X) ≤ |X| n`. -/
theorem three_mul_T_le_of_degree (X : Finset G) (n : ℕ)
    (hdeg : ∀ a ∈ X, (triplesThrough X a).card ≤ n) : 3 * T X ≤ X.card * n := by
  have key := Finset.sum_card_inter_le (s := X) (B := triples X) (n := n) hdeg
  rw [Finset.sum_congr rfl (fun t ht => inter_triple_card ht), Finset.sum_const,
    smul_eq_mul] at key
  unfold T
  linarith

/-- **Double counting.** `3 T(X) ≤ |X| · ⌊(|X| - 1)/2⌋`. -/
theorem three_mul_T_le (X : Finset G) : 3 * T X ≤ X.card * ((X.card - 1) / 2) := by
  refine three_mul_T_le_of_degree X _ (fun a ha => ?_)
  have h := two_mul_card_triplesThrough_le h2 X a
  rw [Finset.card_erase_of_mem ha] at h
  omega

/-- Two distinct triples cover at least five points. -/
theorem card_union_two {X t u : Finset G} (ht : t ∈ triples X) (hu : u ∈ triples X)
    (htu : t ≠ u) : 5 ≤ (t ∪ u).card := by
  have := Finset.card_union_add_card_inter t u
  have hi := triples_inter_card_le_one h2 ht hu htu
  rw [(mem_triples.1 ht).2.1, (mem_triples.1 hu).2.1] at this
  omega

/-- Three distinct triples cover at least six points. -/
theorem card_union_three {X t u v : Finset G} (ht : t ∈ triples X) (hu : u ∈ triples X)
    (hv : v ∈ triples X) (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) :
    6 ≤ (t ∪ u ∪ v).card := by
  have h1 := Finset.card_union_add_card_inter t u
  have h2' := Finset.card_union_add_card_inter (t ∪ u) v
  have hi1 := triples_inter_card_le_one h2 ht hu htu
  have hi2 := triples_inter_card_le_one h2 ht hv htv
  have hi3 := triples_inter_card_le_one h2 hu hv huv
  have hd : ((t ∪ u) ∩ v).card ≤ (t ∩ v).card + (u ∩ v).card := by
    rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _
  rw [(mem_triples.1 ht).2.1, (mem_triples.1 hu).2.1] at h1
  rw [(mem_triples.1 hv).2.1] at h2'
  omega

omit h2 in
theorem triples_union_subset {X t u : Finset G} (ht : t ∈ triples X) (hu : u ∈ triples X) :
    t ∪ u ⊆ X := Finset.union_subset (mem_triples.1 ht).1 (mem_triples.1 hu).1

/-- `T(X) ≤ 1` when `|X| ≤ 4` (rows `1^3+5`, `1^3+2+3`, `1^4+4`, `1^4+2^2`). -/
theorem T_le_one (X : Finset G) (hX : X.card ≤ 4) : T X ≤ 1 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨t, ht, u, hu, htu⟩ := Finset.one_lt_card.1 h
  have := card_union_two h2 ht hu htu
  have := Finset.card_le_card (triples_union_subset ht hu)
  omega

/-- `T(X) ≤ 2` when `|X| ≤ 5` (row `1^5+3`). -/
theorem T_le_two (X : Finset G) (hX : X.card ≤ 5) : T X ≤ 2 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨t, u, v, ht, hu, hv, htu, htv, huv⟩ := Finset.two_lt_card_iff.1 h
  have := card_union_three h2 ht hu hv htu htv huv
  have hs : t ∪ u ∪ v ⊆ X :=
    Finset.union_subset (triples_union_subset ht hu) (mem_triples.1 hv).1
  have := Finset.card_le_card hs
  omega

/-- `T(X) ≤ 4` when `|X| = 6` (row `1^6+2`). -/
theorem T_le_four (X : Finset G) (hX : X.card = 6) : T X ≤ 4 := by
  have := three_mul_T_le h2 X
  rw [hX] at this
  omega

/-- `T(X) ≤ 7` when `|X| = 7`. -/
theorem T_le_seven_of_card_seven (X : Finset G) (hX : X.card = 7) : T X ≤ 7 := by
  have := three_mul_T_le h2 X
  rw [hX] at this
  omega

theorem triples_erase_zero (X : Finset G) : triples (X.erase 0) = triples X := by
  ext t
  constructor
  · intro ht
    exact mem_triples.2 ⟨(mem_triples.1 ht).1.trans (Finset.erase_subset _ _),
      (mem_triples.1 ht).2⟩
  · intro ht
    refine mem_triples.2 ⟨?_, (mem_triples.1 ht).2⟩
    intro z hz
    exact Finset.mem_erase.2 ⟨fun h => zero_not_mem_triple h2 ht (h ▸ hz),
      (mem_triples.1 ht).1 hz⟩

/-- Union of three triples through a common point: seven points with sum zero. -/
theorem three_triples_through {X t u v : Finset G} {x : G}
    (ht : t ∈ triples X) (hu : u ∈ triples X) (hv : v ∈ triples X)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) (hxt : x ∈ t) (hxu : x ∈ u) (hxv : x ∈ v) :
    (t ∪ u ∪ v).card = 7 ∧ (t ∪ u ∪ v).sum id = 0 := by
  have single : ∀ {a b : Finset G}, a ∈ triples X → b ∈ triples X → a ≠ b → x ∈ a → x ∈ b →
      a ∩ b = {x} := by
    intro a b ha hb hab hxa hxb
    have hle := triples_inter_card_le_one h2 ha hb hab
    have hmem : x ∈ a ∩ b := Finset.mem_inter.2 ⟨hxa, hxb⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (le_antisymm hle (Finset.card_pos.2 ⟨x, hmem⟩))
    rw [hy] at hmem ⊢
    rw [Finset.mem_singleton.1 hmem]
  have i1 := single ht hu htu hxt hxu
  have i2 : (t ∪ u) ∩ v = {x} := by
    rw [Finset.union_inter_distrib_right, single ht hv htv hxt hxv, single hu hv huv hxu hxv,
      Finset.union_self]
  have c1 := Finset.card_union_add_card_inter t u
  have c2 := Finset.card_union_add_card_inter (t ∪ u) v
  have s1 := Finset.sum_union_inter (s₁ := t) (s₂ := u) (f := id)
  have s2 := Finset.sum_union_inter (s₁ := t ∪ u) (s₂ := v) (f := id)
  rw [i1] at c1 s1
  rw [i2] at c2 s2
  rw [(mem_triples.1 ht).2.1, (mem_triples.1 hu).2.1] at c1
  rw [(mem_triples.1 hv).2.1] at c2
  rw [(mem_triples.1 ht).2.2, (mem_triples.1 hu).2.2] at s1
  rw [(mem_triples.1 hv).2.2] at s2
  simp only [Finset.card_singleton, Finset.sum_singleton, id_eq, add_zero] at c1 c2 s1 s2
  refine ⟨by omega, ?_⟩
  have hx : x + x = 0 := h2 x
  have e1 : ∑ y ∈ t ∪ u, y = x := by
    calc ∑ y ∈ t ∪ u, y = ∑ y ∈ t ∪ u, y + x + x := by rw [add_assoc, hx, add_zero]
      _ = x := by rw [s1, zero_add]
  rw [e1] at s2
  show ∑ y ∈ t ∪ u ∪ v, id y = 0
  simp only [id_eq]
  calc ∑ y ∈ t ∪ u ∪ v, y = ∑ y ∈ t ∪ u ∪ v, y + x + x := by rw [add_assoc, hx, add_zero]
    _ = x + x := by rw [s2]
    _ = 0 := hx

/-- In an 8-set with zero sum avoiding `0`, every point lies on at most two triples. -/
theorem degree_le_two_of_eight (X : Finset G) (hX : X.card = 8) (hsum : X.sum id = 0)
    (h0 : (0 : G) ∉ X) (a : G) : (triplesThrough X a).card ≤ 2 := by
  by_contra hdeg
  rw [not_le] at hdeg
  obtain ⟨t, u, v, ht, hu, hv, htu, htv, huv⟩ := Finset.two_lt_card_iff.1 hdeg
  simp only [triplesThrough, Finset.mem_filter] at ht hu hv
  obtain ⟨hc, hs⟩ := three_triples_through h2 ht.1 hu.1 hv.1 htu htv huv ht.2 hu.2 hv.2
  have hsub : t ∪ u ∪ v ⊆ X := Finset.union_subset
    (triples_union_subset ht.1 hu.1) (mem_triples.1 hv.1).1
  have hd : (X \ (t ∪ u ∪ v)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hX, hc]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hd
  have hsd := Finset.sum_sdiff (f := id) hsub
  rw [hz, hs, hsum] at hsd
  simp only [Finset.sum_singleton, id, add_zero] at hsd
  have hzX : z ∈ X := by
    have : z ∈ X \ (t ∪ u ∪ v) := by rw [hz]; simp
    exact (Finset.mem_sdiff.1 this).1
  exact h0 (hsd ▸ hzX)

/-- **The row `1^8`.** For eight distinct quadratic characters with trivial product,
`T(X) ≤ 7`; if moreover `𝟙 ∉ X` then `T(X) ≤ 5`. -/
theorem T_eight (X : Finset G) (hX : X.card = 8) (hsum : X.sum id = 0) :
    T X ≤ 7 ∧ ((0 : G) ∉ X → T X ≤ 5) := by
  have hno0 : (0 : G) ∉ X → T X ≤ 5 := by
    intro h0
    have := three_mul_T_le_of_degree X 2
      (fun a _ => degree_le_two_of_eight h2 X hX hsum h0 a)
    rw [hX] at this
    omega
  refine ⟨?_, hno0⟩
  by_cases h0 : (0 : G) ∈ X
  · have := T_le_seven_of_card_seven h2 (X.erase 0) (by rw [Finset.card_erase_of_mem h0, hX])
    unfold T at this ⊢
    rwa [triples_erase_zero h2] at this
  · have := hno0 h0
    omega

end Boolean

/-- **Attainment for `1^8`.** The seven Fano triples of `𝔽₂³` (with the trivial line in
`X`): `T = 7`. -/
theorem fano_T : T (Finset.univ : Finset (ZMod 2 × ZMod 2 × ZMod 2)) = 7 := by decide

theorem fano_sum : (Finset.univ : Finset (ZMod 2 × ZMod 2 × ZMod 2)).sum id = 0 := by decide


end Langlands.ExteriorCubeConverse.PoleCalculus








