import Langlands.TwoLevelWeightBZSV.SlTwoString

/-!
# Two-level weight connectivity (Paper 29, Theorem A)

Paper 29, Theorem A: let `V` be a finite-dimensional irreducible module of a
connected reductive group in characteristic zero.  On the weights of
principal heights `t` and `t - 1` put an edge of label `i` between `u` and
`u - a_i` when `f_i : V_u → V_{u-a_i}` is nonzero.  Then this graph is connected.

## Model

A `WeightRep k ι L V` records exactly the data used in the paper:

* a weight lattice `L` with simple roots `a i` and coroots `h i : L →+ ℤ`,
  `h i (a i) = 2`;
* the principal height `ht : L →+ ℚ` (`= ⟨-, ρ^∨⟩`) with `ht (a i) = 1`;
* the weight-space decomposition `Vw : L → Submodule k V` (independent);
* Chevalley operators `e i`, `f i` shifting weights by `± a i` with
  `[e i, f j] = δ_{ij} h_i` on weight vectors;
* irreducibility under the Lie algebra `𝔨 = 𝔱 ⊕ ⨁ 𝔨_β`, which is generated
  by the `e i`, `f i` and the Cartan subalgebra `𝔱`.  A subspace is
  `𝔱`-stable exactly when it is spanned by its intersections with the weight
  spaces, so irreducibility is: every weight-graded subspace stable under all
  `e i`, `f i` is `⊥` or `⊤`.

The paper reduces general words in the enveloping algebra to alternating words.
We instead prove connectivity with an explicitly constructed graded invariant
subspace (raising-closure of the upper part of a component plus
lowering-closure of its lower part); this is the same commutator argument
organised as an induction on generators.  The edge symmetry needed to close
the construction is the sl2-string statement of `SlTwoString` (Lemma 2.1).

We prove slightly more than Theorem A: the graph is connected as soon as
*one* of the two levels is nonempty.
-/

namespace Langlands.TwoLevelWeightBZSV

open Module Submodule

/-- Weight-module data for a finite-dimensional representation with simple-root
Chevalley operators (see the module docstring). -/
structure WeightRep (k : Type*) [Field k] (ι : Type*) (L : Type*) [AddCommGroup L]
    (V : Type*) [AddCommGroup V] [Module k V] where
  a : ι → L
  h : ι → L →+ ℤ
  ht : L →+ ℚ
  h_a : ∀ i, h i (a i) = 2
  ht_a : ∀ i, ht (a i) = 1
  Vw : L → Submodule k V
  indep : iSupIndep Vw
  span_top : ⨆ μ, Vw μ = ⊤
  e : ι → Module.End k V
  f : ι → Module.End k V
  e_mem : ∀ i {μ : L} {x : V}, x ∈ Vw μ → e i x ∈ Vw (μ + a i)
  f_mem : ∀ i {μ : L} {x : V}, x ∈ Vw μ → f i x ∈ Vw (μ - a i)
  comm_self : ∀ i {μ : L} {x : V}, x ∈ Vw μ → e i (f i x) - f i (e i x) = ((h i μ : ℤ) : k) • x
  comm_ne : ∀ i j, i ≠ j → ∀ {μ : L} {x : V}, x ∈ Vw μ → e i (f j x) - f j (e i x) = 0
  irred : ∀ W : Submodule k V, (∀ i, ∀ x ∈ W, e i x ∈ W) → (∀ i, ∀ x ∈ W, f i x ∈ W) →
    W ≤ (⨆ μ, W ⊓ Vw μ) → W = ⊥ ∨ W = ⊤

namespace WeightRep

variable {k : Type*} [Field k] {ι : Type*} {L : Type*} [AddCommGroup L]
variable {V : Type*} [AddCommGroup V] [Module k V]
variable (R : WeightRep k ι L V)

/-- `μ` is a weight of `V`. -/
def IsWt (μ : L) : Prop := R.Vw μ ≠ ⊥

theorem exists_ne_zero_of_isWt {μ : L} (h : R.IsWt μ) : ∃ x ∈ R.Vw μ, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot h

theorem isWt_of_mem {μ : L} {x : V} (hx : x ∈ R.Vw μ) (h0 : x ≠ 0) : R.IsWt μ := by
  intro h; rw [h] at hx; exact h0 ((Submodule.mem_bot k).mp hx)

theorem ht_sub_a (u : L) (i : ι) : R.ht (u - R.a i) = R.ht u - 1 := by
  rw [map_sub, R.ht_a]

theorem ht_add_a (u : L) (i : ι) : R.ht (u + R.a i) = R.ht u + 1 := by
  rw [map_add, R.ht_a]

/-- Closure of a set of generators under a linear map. -/
theorem span_map_mem {s : Set V} {P : Submodule k V} {g : Module.End k V}
    (h : ∀ x ∈ s, g x ∈ P) : ∀ x ∈ span k s, g x ∈ P := by
  have : span k s ≤ P.comap g := by
    rw [Submodule.span_le]; intro x hx; exact h x hx
  intro x hx; exact this hx

/-- A subspace contained in the span of the weight spaces different from `w`
misses the weight space `V_w`. -/
theorem eq_bot_of_le_top {w : L} {W : Submodule k V} (hW : W = ⊤)
    (hgen : W ≤ ⨆ μ ∈ {μ | μ ≠ w}, R.Vw μ) : R.Vw w = ⊥ := by
  have hd := R.indep.disjoint_biSup (x := w) (y := {μ | μ ≠ w}) (by simp)
  exact hd.eq_bot_of_le (le_trans (by rw [hW]; exact le_top) hgen)

theorem le_biSup_ne {w μ : L} (h : μ ≠ w) : R.Vw μ ≤ ⨆ ν ∈ {ν | ν ≠ w}, R.Vw ν :=
  le_iSup₂_of_le (f := fun ν (_ : ν ∈ {ν | ν ≠ w}) => R.Vw ν) μ h le_rfl

/-! ### The sl2-string through a weight -/

theorem zsmul_a_injective (μ : L) (i : ι) : Function.Injective fun j : ℤ => μ + j • R.a i := by
  intro j j' hjj
  have h1 : j • R.a i = j' • R.a i := add_left_cancel hjj
  have h2 := congrArg (R.h i) h1
  simp only [map_zsmul, R.h_a, smul_eq_mul] at h2
  omega

variable [FiniteDimensional k V]

theorem finite_wts : {μ : L | R.IsWt μ}.Finite := by
  have : Finite {μ // R.Vw μ ≠ ⊥} := by
    have := R.indep.fintypeNeBotOfFiniteDimensional; infer_instance
  exact Set.finite_coe_iff.mp this

/-- The simple-root string through `μ` in direction `i`. -/
def string (μ : L) (i : ι) : SlTwoString k V where
  E := R.e i
  F := R.f i
  W := fun j => R.Vw (μ + j • R.a i)
  m := R.h i μ
  E_mem := by
    intro j x hx
    have := R.e_mem i hx
    rwa [add_assoc, ← add_one_zsmul] at this
  F_mem := by
    intro j x hx
    convert R.f_mem i hx using 2
    rw [sub_zsmul, one_zsmul]; abel
  comm := by
    intro j x hx
    rw [R.comm_self i hx]
    congr 2
    simp only [map_add, map_zsmul, R.h_a, smul_eq_mul]
    ring
  finite := by
    have := (R.finite_wts).preimage (f := fun j : ℤ => μ + j • R.a i)
      (fun a _ b _ h => R.zsmul_a_injective μ i h)
    exact this

@[simp] theorem string_W (μ : L) (i : ι) (j : ℤ) :
    (R.string μ i).W j = R.Vw (μ + j • R.a i) := rfl
@[simp] theorem string_E (μ : L) (i : ι) : (R.string μ i).E = R.e i := rfl
@[simp] theorem string_F (μ : L) (i : ι) : (R.string μ i).F = R.f i := rfl
@[simp] theorem string_m (μ : L) (i : ι) : (R.string μ i).m = R.h i μ := rfl

variable [CharZero k]

/-- Lowering is injective on a weight space of positive coroot pairing. -/
theorem f_injOn {μ : L} {i : ι} (hpos : 1 ≤ R.h i μ) {x : V} (hx : x ∈ R.Vw μ)
    (hf : R.f i x = 0) : x = 0 :=
  (R.string μ i).eq_zero_of_F_eq_zero (j := 0) (by simpa using hx) (by simpa using hpos) hf

/-- Raising is injective on a weight space of negative coroot pairing. -/
theorem e_injOn {μ : L} {i : ι} (hneg : R.h i μ ≤ -1) {x : V} (hx : x ∈ R.Vw μ)
    (he : R.e i x = 0) : x = 0 :=
  (R.string μ i).eq_zero_of_E_eq_zero (j := 0) (by simpa using hx) (by simpa using hneg) he

/-- If `⟨μ, h_i⟩ ≥ 1` then `μ - a_i` is a weight. -/
theorem isWt_sub_a {μ : L} {i : ι} (hμ : R.IsWt μ) (hpos : 1 ≤ R.h i μ) :
    R.IsWt (μ - R.a i) := by
  obtain ⟨x, hx, hx0⟩ := R.exists_ne_zero_of_isWt hμ
  exact R.isWt_of_mem (R.f_mem i hx) fun h => hx0 (R.f_injOn hpos hx h)

/-- If `⟨μ, h_i⟩ ≤ -1` then `μ + a_i` is a weight. -/
theorem isWt_add_a {μ : L} {i : ι} (hμ : R.IsWt μ) (hneg : R.h i μ ≤ -1) :
    R.IsWt (μ + R.a i) := by
  obtain ⟨x, hx, hx0⟩ := R.exists_ne_zero_of_isWt hμ
  exact R.isWt_of_mem (R.e_mem i hx) fun h => hx0 (R.e_injOn hneg hx h)

/-- **Lemma 2.1 (lowering rank).** -/
theorem finrank_map_f (μ : L) (i : ι) :
    finrank k ((R.Vw μ).map (R.f i)) = min (finrank k (R.Vw μ)) (finrank k (R.Vw (μ - R.a i))) := by
  have := (R.string (μ - R.a i) i).finrank_map_F 0
  have h1 : (R.string (μ - R.a i) i).W (0 + 1) = R.Vw μ := by
    simp only [string_W, zero_add, one_zsmul, sub_add_cancel]
  have h0 : (R.string (μ - R.a i) i).W 0 = R.Vw (μ - R.a i) := by
    simp only [string_W, zero_zsmul, add_zero]
  rw [h1, h0] at this
  exact this

/-- **Lemma 2.1 (reverse raising rank).** -/
theorem finrank_map_e (μ : L) (i : ι) :
    finrank k ((R.Vw (μ - R.a i)).map (R.e i)) =
      min (finrank k (R.Vw μ)) (finrank k (R.Vw (μ - R.a i))) := by
  have := (R.string (μ - R.a i) i).finrank_map_E 0
  have h1 : (R.string (μ - R.a i) i).W (0 + 1) = R.Vw μ := by
    simp only [string_W, zero_add, one_zsmul, sub_add_cancel]
  have h0 : (R.string (μ - R.a i) i).W 0 = R.Vw (μ - R.a i) := by
    simp only [string_W, zero_zsmul, add_zero]
  rw [h1, h0] at this
  exact this

/-- Edge symmetry: `f_i : V_u → V_{u-a_i}` is nonzero iff
`e_i : V_{u-a_i} → V_u` is nonzero. -/
theorem f_ne_zero_iff_e_ne_zero (u : L) (i : ι) :
    (∃ x ∈ R.Vw u, R.f i x ≠ 0) ↔ (∃ y ∈ R.Vw (u - R.a i), R.e i y ≠ 0) := by
  constructor
  · rintro ⟨x, hx, hfx⟩
    obtain ⟨y, hy, hy0⟩ := (R.string (u - R.a i) i).exists_E_ne_zero (j := 0) (y := x)
      (by simpa using hx) hfx
    exact ⟨y, by simpa using hy, hy0⟩
  · rintro ⟨y, hy, hey⟩
    obtain ⟨x, hx, hx0⟩ := (R.string (u - R.a i) i).exists_F_ne_zero (j := 0) (x := y)
      (by simpa using hy) hey
    exact ⟨x, by simpa using hx, hx0⟩

end WeightRep

/-! ### Generated subspaces -/

namespace WeightRep

variable {k : Type*} [Field k] {ι : Type*} {L : Type*} [AddCommGroup L]
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- Weight vectors obtained from base vectors by simple raising operators. -/
inductive UpGen (R : WeightRep k ι L V) (B : L → V → Prop) : L → V → Prop
  | base {u : L} {x : V} : B u x → UpGen R B u x
  | raise {u : L} {x : V} (i : ι) : UpGen R B u x → UpGen R B (u + R.a i) (R.e i x)

/-- Weight vectors obtained from base vectors by simple lowering operators. -/
inductive DnGen (R : WeightRep k ι L V) (B : L → V → Prop) : L → V → Prop
  | base {u : L} {x : V} : B u x → DnGen R B u x
  | lower {u : L} {x : V} (i : ι) : DnGen R B u x → DnGen R B (u - R.a i) (R.f i x)

/-- Weight vectors obtained from base vectors by arbitrary simple root operators. -/
inductive WordGen (R : WeightRep k ι L V) (B : L → V → Prop) : L → V → Prop
  | base {u : L} {x : V} : B u x → WordGen R B u x
  | raise {u : L} {x : V} (i : ι) : WordGen R B u x → WordGen R B (u + R.a i) (R.e i x)
  | lower {u : L} {x : V} (i : ι) : WordGen R B u x → WordGen R B (u - R.a i) (R.f i x)

variable (R : WeightRep k ι L V)

theorem UpGen.mem {B : L → V → Prop} (hB : ∀ u x, B u x → x ∈ R.Vw u) {u : L} {x : V}
    (h : UpGen R B u x) : x ∈ R.Vw u := by
  induction h with
  | base hb => exact hB _ _ hb
  | raise i _ ih => exact R.e_mem i ih

theorem DnGen.mem {B : L → V → Prop} (hB : ∀ u x, B u x → x ∈ R.Vw u) {u : L} {x : V}
    (h : DnGen R B u x) : x ∈ R.Vw u := by
  induction h with
  | base hb => exact hB _ _ hb
  | lower i _ ih => exact R.f_mem i ih

theorem WordGen.mem {B : L → V → Prop} (hB : ∀ u x, B u x → x ∈ R.Vw u) {u : L} {x : V}
    (h : WordGen R B u x) : x ∈ R.Vw u := by
  induction h with
  | base hb => exact hB _ _ hb
  | raise i _ ih => exact R.e_mem i ih
  | lower i _ ih => exact R.f_mem i ih

/-- A raised vector is a base vector or lies at least one level above a base. -/
theorem UpGen.cases {B : L → V → Prop} {u : L} {x : V} (h : UpGen R B u x) :
    (∃ x', B u x') ∨ ∃ u' x', B u' x' ∧ R.ht u' + 1 ≤ R.ht u := by
  induction h with
  | base hb => exact Or.inl ⟨_, hb⟩
  | @raise u x i _ ih =>
    right
    rcases ih with ⟨x', hx'⟩ | ⟨u', x', hb, hle⟩
    · exact ⟨u, x', hx', by rw [R.ht_add_a]⟩
    · exact ⟨u', x', hb, by rw [R.ht_add_a]; linarith⟩

/-- A lowered vector is a base vector or lies at least one level below a base. -/
theorem DnGen.cases {B : L → V → Prop} {u : L} {x : V} (h : DnGen R B u x) :
    (∃ x', B u x') ∨ ∃ u' x', B u' x' ∧ R.ht u + 1 ≤ R.ht u' := by
  induction h with
  | base hb => exact Or.inl ⟨_, hb⟩
  | @lower u x i _ ih =>
    right
    rcases ih with ⟨x', hx'⟩ | ⟨u', x', hb, hle⟩
    · exact ⟨u, x', hx', by rw [R.ht_sub_a]; linarith⟩
    · exact ⟨u', x', hb, by rw [R.ht_sub_a]; linarith⟩

/-- Every word-generated weight differs from a base weight by an integral root sum. -/
theorem WordGen.sub_mem {B : L → V → Prop} {u : L} {x : V} (h : WordGen R B u x) :
    ∃ u' x', B u' x' ∧ u - u' ∈ AddSubgroup.closure (Set.range R.a) := by
  induction h with
  | base hb => exact ⟨_, _, hb, by simp⟩
  | @raise u x i _ ih =>
    obtain ⟨u', x', hb, hm⟩ := ih
    refine ⟨u', x', hb, ?_⟩
    have : u + R.a i - u' = (u - u') + R.a i := by abel
    rw [this]
    exact add_mem hm (AddSubgroup.subset_closure ⟨i, rfl⟩)
  | @lower u x i _ ih =>
    obtain ⟨u', x', hb, hm⟩ := ih
    refine ⟨u', x', hb, ?_⟩
    have : u - R.a i - u' = (u - u') - R.a i := by abel
    rw [this]
    exact _root_.sub_mem hm (AddSubgroup.subset_closure ⟨i, rfl⟩)

/-- The span of a set of weight vectors is weight-graded. -/
theorem span_graded (s : Set V) (hs : ∀ x ∈ s, ∃ μ, x ∈ R.Vw μ) :
    span k s ≤ ⨆ μ, span k s ⊓ R.Vw μ := by
  rw [Submodule.span_le]
  intro x hx
  obtain ⟨μ, hμ⟩ := hs x hx
  exact Submodule.mem_iSup_of_mem μ ⟨Submodule.subset_span hx, hμ⟩

/-- If a span of weight vectors, none of weight `w`, is the whole space, then
`w` is not a weight. -/
theorem not_isWt_of_span_top {s : Set V} (htop : span k s = ⊤) {w : L}
    (hs : ∀ x ∈ s, ∃ μ, μ ≠ w ∧ x ∈ R.Vw μ) : ¬ R.IsWt w := by
  intro hw
  apply hw
  apply R.eq_bot_of_le_top htop
  rw [Submodule.span_le]
  intro x hx
  obtain ⟨μ, hμw, hμ⟩ := hs x hx
  exact R.le_biSup_ne hμw hμ

/-! ### Lowest and highest weight vectors -/

/-- The span of the raising-closure of a vector killed by all lowerings is
invariant. -/
theorem span_upGen_single_top {μ : L} {x0 : V} (hx0 : x0 ∈ R.Vw μ) (hne : x0 ≠ 0)
    (hf : ∀ i, R.f i x0 = 0) :
    span k {x | ∃ u, UpGen R (fun u x => u = μ ∧ x = x0) u x} = ⊤ := by
  set B : L → V → Prop := fun u x => u = μ ∧ x = x0
  set S := span k {x | ∃ u, UpGen R B u x}
  have hBm : ∀ u x, B u x → x ∈ R.Vw u := by rintro u x ⟨rfl, rfl⟩; exact hx0
  have hE : ∀ i, ∀ x ∈ S, R.e i x ∈ S := fun i =>
    span_map_mem fun x ⟨u, hu⟩ => Submodule.subset_span ⟨_, UpGen.raise i hu⟩
  have hFgen : ∀ j u x, UpGen R B u x → R.f j x ∈ S := by
    intro j u x hux
    induction hux with
    | base hb => obtain ⟨rfl, rfl⟩ := hb; rw [hf]; exact zero_mem _
    | @raise u x i hux ih =>
      have hxm := UpGen.mem R hBm hux
      by_cases hij : i = j
      · subst hij
        have hc := R.comm_self i hxm
        have : R.f i (R.e i x) = R.e i (R.f i x) - ((R.h i u : ℤ) : k) • x := by
          rw [← hc]; abel
        rw [this]
        exact sub_mem (hE i _ ih) (smul_mem _ _ (Submodule.subset_span ⟨u, hux⟩))
      · have hc := R.comm_ne i j hij hxm
        have : R.f j (R.e i x) = R.e i (R.f j x) := by rw [sub_eq_zero] at hc; exact hc.symm
        rw [this]; exact hE i _ ih
  have hF : ∀ j, ∀ x ∈ S, R.f j x ∈ S := fun j =>
    span_map_mem fun x ⟨u, hu⟩ => hFgen j u x hu
  rcases R.irred S hE hF (R.span_graded _ fun x ⟨u, hu⟩ => ⟨u, UpGen.mem R hBm hu⟩) with h | h
  · exfalso
    have : x0 ∈ S := Submodule.subset_span ⟨μ, UpGen.base ⟨rfl, rfl⟩⟩
    rw [h] at this
    exact hne ((Submodule.mem_bot k).mp this)
  · exact h

/-- **Lowest weight vectors.**  A nonzero weight vector killed by all simple
lowerings has the least height among all weights. -/
theorem ht_le_of_lowest {μ : L} {x0 : V} (hx0 : x0 ∈ R.Vw μ) (hne : x0 ≠ 0)
    (hf : ∀ i, R.f i x0 = 0) {ν : L} (hν : R.IsWt ν) : R.ht μ ≤ R.ht ν := by
  by_contra hlt
  push Not at hlt
  apply R.not_isWt_of_span_top (R.span_upGen_single_top hx0 hne hf) _ hν
  rintro x ⟨u, hu⟩
  refine ⟨u, ?_, UpGen.mem R (by rintro u x ⟨rfl, rfl⟩; exact hx0) hu⟩
  rintro rfl
  rcases UpGen.cases R hu with ⟨x', rfl, -⟩ | ⟨u', x', ⟨rfl, -⟩, hle⟩
  · exact lt_irrefl _ hlt
  · linarith

/-- The span of the lowering-closure of a vector killed by all raisings is
invariant. -/
theorem span_dnGen_single_top {μ : L} {x0 : V} (hx0 : x0 ∈ R.Vw μ) (hne : x0 ≠ 0)
    (he : ∀ i, R.e i x0 = 0) :
    span k {x | ∃ u, DnGen R (fun u x => u = μ ∧ x = x0) u x} = ⊤ := by
  set B : L → V → Prop := fun u x => u = μ ∧ x = x0
  set S := span k {x | ∃ u, DnGen R B u x}
  have hBm : ∀ u x, B u x → x ∈ R.Vw u := by rintro u x ⟨rfl, rfl⟩; exact hx0
  have hF : ∀ i, ∀ x ∈ S, R.f i x ∈ S := fun i =>
    span_map_mem fun x ⟨u, hu⟩ => Submodule.subset_span ⟨_, DnGen.lower i hu⟩
  have hEgen : ∀ j u x, DnGen R B u x → R.e j x ∈ S := by
    intro j u x hux
    induction hux with
    | base hb => obtain ⟨rfl, rfl⟩ := hb; rw [he]; exact zero_mem _
    | @lower u x i hux ih =>
      have hxm := DnGen.mem R hBm hux
      by_cases hij : i = j
      · subst hij
        have hc := R.comm_self i hxm
        have : R.e i (R.f i x) = R.f i (R.e i x) + ((R.h i u : ℤ) : k) • x := by
          rw [← hc]; abel
        rw [this]
        exact add_mem (hF i _ ih) (smul_mem _ _ (Submodule.subset_span ⟨u, hux⟩))
      · have hc := R.comm_ne j i (Ne.symm hij) hxm
        have : R.e j (R.f i x) = R.f i (R.e j x) := by rw [sub_eq_zero] at hc; exact hc
        rw [this]; exact hF i _ ih
  have hE : ∀ j, ∀ x ∈ S, R.e j x ∈ S := fun j =>
    span_map_mem fun x ⟨u, hu⟩ => hEgen j u x hu
  rcases R.irred S hE hF (R.span_graded _ fun x ⟨u, hu⟩ => ⟨u, DnGen.mem R hBm hu⟩) with h | h
  · exfalso
    have : x0 ∈ S := Submodule.subset_span ⟨μ, DnGen.base ⟨rfl, rfl⟩⟩
    rw [h] at this
    exact hne ((Submodule.mem_bot k).mp this)
  · exact h

/-- **Highest weight vectors.**  A nonzero weight vector killed by all simple
raisings has the greatest height among all weights. -/
theorem ht_le_of_highest {μ : L} {x0 : V} (hx0 : x0 ∈ R.Vw μ) (hne : x0 ≠ 0)
    (he : ∀ i, R.e i x0 = 0) {ν : L} (hν : R.IsWt ν) : R.ht ν ≤ R.ht μ := by
  by_contra hlt
  push Not at hlt
  apply R.not_isWt_of_span_top (R.span_dnGen_single_top hx0 hne he) _ hν
  rintro x ⟨u, hu⟩
  refine ⟨u, ?_, DnGen.mem R (by rintro u x ⟨rfl, rfl⟩; exact hx0) hu⟩
  rintro rfl
  rcases DnGen.cases R hu with ⟨x', rfl, -⟩ | ⟨u', x', ⟨rfl, -⟩, hle⟩
  · exact lt_irrefl _ hlt
  · linarith

/-- **All weights lie in one root coset.** -/
theorem sub_mem_rootLattice {μ ν : L} (hμ : R.IsWt μ) (hν : R.IsWt ν) :
    ν - μ ∈ AddSubgroup.closure (Set.range R.a) := by
  obtain ⟨x0, hx0, hne⟩ := R.exists_ne_zero_of_isWt hμ
  set B : L → V → Prop := fun u x => u = μ ∧ x = x0
  set S := span k {x | ∃ u, WordGen R B u x}
  have hBm : ∀ u x, B u x → x ∈ R.Vw u := by rintro u x ⟨rfl, rfl⟩; exact hx0
  have hE : ∀ i, ∀ x ∈ S, R.e i x ∈ S := fun i =>
    span_map_mem fun x ⟨u, hu⟩ => Submodule.subset_span ⟨_, WordGen.raise i hu⟩
  have hF : ∀ i, ∀ x ∈ S, R.f i x ∈ S := fun i =>
    span_map_mem fun x ⟨u, hu⟩ => Submodule.subset_span ⟨_, WordGen.lower i hu⟩
  have htop : S = ⊤ := by
    rcases R.irred S hE hF (R.span_graded _ fun x ⟨u, hu⟩ => ⟨u, WordGen.mem R hBm hu⟩)
      with h | h
    · exfalso
      have : x0 ∈ S := Submodule.subset_span ⟨μ, WordGen.base ⟨rfl, rfl⟩⟩
      rw [h] at this
      exact hne ((Submodule.mem_bot k).mp this)
    · exact h
  by_contra hnot
  apply R.not_isWt_of_span_top htop _ hν
  rintro x ⟨u, hu⟩
  refine ⟨u, ?_, WordGen.mem R hBm hu⟩
  rintro rfl
  obtain ⟨u', x', ⟨rfl, -⟩, hm⟩ := WordGen.sub_mem R hu
  exact hnot hm

/-- Heights of root-lattice elements are integers. -/
theorem ht_rootLattice {δ : L} (hδ : δ ∈ AddSubgroup.closure (Set.range R.a)) :
    ∃ n : ℤ, R.ht δ = n := by
  induction hδ using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨1, by simp [R.ht_a]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx; obtain ⟨n, hn⟩ := hy; exact ⟨m + n, by simp [hm, hn]⟩
  | neg x _ hx => obtain ⟨m, hm⟩ := hx; exact ⟨-m, by simp [hm]⟩

/-- Heights of two weights differ by an integer. -/
theorem ht_sub_int {μ ν : L} (hμ : R.IsWt μ) (hν : R.IsWt ν) :
    ∃ n : ℤ, R.ht ν = R.ht μ + n := by
  obtain ⟨n, hn⟩ := R.ht_rootLattice (R.sub_mem_rootLattice hμ hν)
  exact ⟨n, by rw [← hn, map_sub]; ring⟩

/-! ### The two-level graph -/

/-- Vertices: weights of height `t` or `t - 1`. -/
def Level (t : ℚ) (u : L) : Prop := R.IsWt u ∧ (R.ht u = t ∨ R.ht u = t - 1)

/-- The labelled lowering relation: `f_i : V_u → V_{u-a_i}` is nonzero. -/
def LowerEdge (i : ι) (u v : L) : Prop := v = u - R.a i ∧ ∃ x ∈ R.Vw u, R.f i x ≠ 0

/-- **The two-level weight graph** of Theorem A. -/
def graph (t : ℚ) : SimpleGraph {u // R.Level t u} :=
  SimpleGraph.fromRel fun u v => ∃ i, R.LowerEdge i u.1 v.1

theorem graph_adj_of_lowerEdge {t : ℚ} {u v : {u // R.Level t u}} {i : ι}
    (h : R.LowerEdge i u.1 v.1) : (R.graph t).Adj u v := by
  rw [graph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨i, h⟩⟩
  intro huv
  have h1 := congrArg R.ht h.1
  rw [R.ht_sub_a, ← huv] at h1
  linarith

variable [FiniteDimensional k V] [CharZero k]

/-- **Theorem A (Two-Level Weight Connectivity), strong form.**  If some weight
has height `t` or `t - 1`, the two-level graph is connected. -/
theorem graph_connected {t : ℚ} (hne : ∃ u, R.Level t u) : (R.graph t).Connected := by
  obtain ⟨u0, hu0⟩ := hne
  let v0 : {u // R.Level t u} := ⟨u0, hu0⟩
  -- the component of `v0`, as a set of weights
  let S : Set L := {v | ∃ hv : R.Level t v, (R.graph t).Reachable v0 ⟨v, hv⟩}
  let Bup : L → V → Prop := fun u x => u ∈ S ∧ R.ht u = t ∧ x ∈ R.Vw u
  let Bdn : L → V → Prop := fun u x => u ∈ S ∧ R.ht u = t - 1 ∧ x ∈ R.Vw u
  have hBup : ∀ u x, Bup u x → x ∈ R.Vw u := fun _ _ h => h.2.2
  have hBdn : ∀ u x, Bdn u x → x ∈ R.Vw u := fun _ _ h => h.2.2
  -- closure of the component under nonzero lowering from the top level
  have hcl_f : ∀ u x j, Bup u x → R.f j x ≠ 0 → Bdn (u - R.a j) (R.f j x) := by
    rintro u x j ⟨⟨hu, hreach⟩, hut, hx⟩ hfx
    have hlev : R.Level t (u - R.a j) :=
      ⟨R.isWt_of_mem (R.f_mem j hx) hfx, Or.inr (by rw [R.ht_sub_a, hut])⟩
    refine ⟨⟨hlev, hreach.trans (R.graph_adj_of_lowerEdge (u := ⟨u, hu⟩)
      (v := ⟨_, hlev⟩) ⟨rfl, x, hx, hfx⟩).reachable⟩, by rw [R.ht_sub_a, hut], R.f_mem j hx⟩
  -- closure under nonzero raising from the bottom level (edge symmetry)
  have hcl_e : ∀ u x i, Bdn u x → R.e i x ≠ 0 → Bup (u + R.a i) (R.e i x) := by
    rintro u x i ⟨⟨hu, hreach⟩, hut, hx⟩ hex
    have hsymm := (R.f_ne_zero_iff_e_ne_zero (u + R.a i) i).mpr
      ⟨x, by simpa using hx, hex⟩
    obtain ⟨z, hz, hz0⟩ := hsymm
    have hlev : R.Level t (u + R.a i) :=
      ⟨R.isWt_of_mem (R.e_mem i hx) hex, Or.inl (by rw [R.ht_add_a, hut]; ring)⟩
    have hadj : (R.graph t).Adj ⟨_, hlev⟩ ⟨u, hu⟩ :=
      R.graph_adj_of_lowerEdge ⟨by simp, z, hz, hz0⟩
    exact ⟨⟨hlev, hreach.trans hadj.symm.reachable⟩, by rw [R.ht_add_a, hut]; ring,
      R.e_mem i hx⟩
  let up := {x | ∃ u, UpGen R Bup u x}
  let dn := {x | ∃ u, DnGen R Bdn u x}
  let Wsp := span k (up ∪ dn)
  have hup_sub : up ⊆ Wsp := fun x hx => Submodule.subset_span (Or.inl hx)
  have hdn_sub : dn ⊆ Wsp := fun x hx => Submodule.subset_span (Or.inr hx)
  -- `A = span (up ∪ dnBase)` is mapped by every `e_i` into `span up`
  let dnBase := {x | ∃ u, Bdn u x}
  let upBase := {x | ∃ u, Bup u x}
  have hA_e : ∀ i, ∀ x ∈ span k (up ∪ dnBase), R.e i x ∈ span k up := by
    intro i
    apply span_map_mem
    rintro x (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact Submodule.subset_span ⟨_, UpGen.raise i hu⟩
    · by_cases hex : R.e i x = 0
      · rw [hex]; exact zero_mem _
      · exact Submodule.subset_span ⟨_, UpGen.base (hcl_e u x i hu hex)⟩
  have hB_f : ∀ j, ∀ x ∈ span k (dn ∪ upBase), R.f j x ∈ span k dn := by
    intro j
    apply span_map_mem
    rintro x (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact Submodule.subset_span ⟨_, DnGen.lower j hu⟩
    · by_cases hfx : R.f j x = 0
      · rw [hfx]; exact zero_mem _
      · exact Submodule.subset_span ⟨_, DnGen.base (hcl_f u x j hu hfx)⟩
  have hup_le : span k up ≤ span k (up ∪ dnBase) := Submodule.span_mono Set.subset_union_left
  have hdn_le : span k dn ≤ span k (dn ∪ upBase) := Submodule.span_mono Set.subset_union_left
  -- lowering a raised vector stays in `A`
  have hf_up : ∀ j u x, UpGen R Bup u x → R.f j x ∈ span k (up ∪ dnBase) := by
    intro j u x hux
    induction hux with
    | @base u x hb =>
      by_cases hfx : R.f j x = 0
      · rw [hfx]; exact zero_mem _
      · exact Submodule.subset_span (Or.inr ⟨_, hcl_f u x j hb hfx⟩)
    | @raise u x i hux ih =>
      have hxm := UpGen.mem R hBup hux
      by_cases hij : i = j
      · subst hij
        have hc := R.comm_self i hxm
        have : R.f i (R.e i x) = R.e i (R.f i x) - ((R.h i u : ℤ) : k) • x := by
          rw [← hc]; abel
        rw [this]
        exact sub_mem (hup_le (hA_e i _ ih))
          (smul_mem _ _ (Submodule.subset_span (Or.inl ⟨u, hux⟩)))
      · have hc := R.comm_ne i j hij hxm
        have : R.f j (R.e i x) = R.e i (R.f j x) := by rw [sub_eq_zero] at hc; exact hc.symm
        rw [this]; exact hup_le (hA_e i _ ih)
  have he_dn : ∀ j u x, DnGen R Bdn u x → R.e j x ∈ span k (dn ∪ upBase) := by
    intro j u x hux
    induction hux with
    | @base u x hb =>
      by_cases hex : R.e j x = 0
      · rw [hex]; exact zero_mem _
      · exact Submodule.subset_span (Or.inr ⟨_, hcl_e u x j hb hex⟩)
    | @lower u x i hux ih =>
      have hxm := DnGen.mem R hBdn hux
      by_cases hij : i = j
      · subst hij
        have hc := R.comm_self i hxm
        have : R.e i (R.f i x) = R.f i (R.e i x) + ((R.h i u : ℤ) : k) • x := by
          rw [← hc]; abel
        rw [this]
        exact add_mem (hdn_le (hB_f i _ ih))
          (smul_mem _ _ (Submodule.subset_span (Or.inl ⟨u, hux⟩)))
      · have hc := R.comm_ne j i (Ne.symm hij) hxm
        have : R.e j (R.f i x) = R.f i (R.e j x) := by rw [sub_eq_zero] at hc; exact hc
        rw [this]; exact hdn_le (hB_f i _ ih)
  have hA_W : span k (up ∪ dnBase) ≤ Wsp := by
    rw [Submodule.span_le]
    rintro x (hx | ⟨u, hu⟩)
    · exact hup_sub hx
    · exact hdn_sub ⟨u, DnGen.base hu⟩
  have hB_W : span k (dn ∪ upBase) ≤ Wsp := by
    rw [Submodule.span_le]
    rintro x (hx | ⟨u, hu⟩)
    · exact hdn_sub hx
    · exact hup_sub ⟨u, UpGen.base hu⟩
  have hspan_up : span k up ≤ Wsp := Submodule.span_le.mpr hup_sub
  have hspan_dn : span k dn ≤ Wsp := Submodule.span_le.mpr hdn_sub
  have hWe : ∀ i, ∀ x ∈ Wsp, R.e i x ∈ Wsp := by
    intro i
    apply span_map_mem
    rintro x (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact hup_sub ⟨_, UpGen.raise i hu⟩
    · exact hB_W (he_dn i u x hu)
  have hWf : ∀ i, ∀ x ∈ Wsp, R.f i x ∈ Wsp := by
    intro i
    apply span_map_mem
    rintro x (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact hA_W (hf_up i u x hu)
    · exact hdn_sub ⟨_, DnGen.lower i hu⟩
  have hgen_wt : ∀ x ∈ up ∪ dn, ∃ μ, x ∈ R.Vw μ := by
    rintro x (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact ⟨u, UpGen.mem R hBup hu⟩
    · exact ⟨u, DnGen.mem R hBdn hu⟩
  have hu0S : u0 ∈ S := ⟨hu0, SimpleGraph.Reachable.refl _⟩
  have htop : Wsp = ⊤ := by
    rcases R.irred Wsp hWe hWf (R.span_graded _ hgen_wt) with h | h
    · exfalso
      obtain ⟨x, hx, hx0⟩ := R.exists_ne_zero_of_isWt hu0.1
      have hxW : x ∈ Wsp := by
        rcases hu0.2 with ht | ht
        · exact hup_sub ⟨u0, UpGen.base ⟨hu0S, ht, hx⟩⟩
        · exact hdn_sub ⟨u0, DnGen.base ⟨hu0S, ht, hx⟩⟩
      rw [h] at hxW
      exact hx0 ((Submodule.mem_bot k).mp hxW)
    · exact h
  -- every vertex lies in the component of `v0`
  have hall : ∀ w (hw : R.Level t w), w ∈ S := by
    intro w hw
    by_contra hwS
    apply R.not_isWt_of_span_top htop _ hw.1
    rintro x (⟨u, hu⟩ | ⟨u, hu⟩)
    · refine ⟨u, ?_, UpGen.mem R hBup hu⟩
      rintro rfl
      rcases UpGen.cases R hu with ⟨x', hb⟩ | ⟨u', x', hb, hle⟩
      · exact hwS hb.1
      · rcases hw.2 with h | h <;> linarith [hb.2.1]
    · refine ⟨u, ?_, DnGen.mem R hBdn hu⟩
      rintro rfl
      rcases DnGen.cases R hu with ⟨x', hb⟩ | ⟨u', x', hb, hle⟩
      · exact hwS hb.1
      · rcases hw.2 with h | h <;> linarith [hb.2.1]
  rw [SimpleGraph.connected_iff]
  refine ⟨fun v w => ?_, ⟨v0⟩⟩
  obtain ⟨hv, hrv⟩ := hall v.1 v.2
  obtain ⟨hw, hrw⟩ := hall w.1 w.2
  exact hrv.symm.trans hrw

/-- **Theorem A (Two-Level Weight Connectivity), as stated in Paper 29.**
If both levels `t` and `t - 1` contain a weight, the graph is connected. -/
theorem twoLevel_connected {t : ℚ}
    (_htop : ∃ u, R.IsWt u ∧ R.ht u = t) (hbot : ∃ u, R.IsWt u ∧ R.ht u = t - 1) :
    (R.graph t).Connected := by
  obtain ⟨u, hu, hut⟩ := hbot
  exact R.graph_connected ⟨u, hu, Or.inr hut⟩

end WeightRep

end Langlands.TwoLevelWeightBZSV
