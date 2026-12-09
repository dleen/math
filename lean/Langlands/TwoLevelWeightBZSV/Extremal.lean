import Langlands.TwoLevelWeightBZSV.Connectivity

/-!
# Highest weights, simple reflections and extremal weights

Supporting results for Paper 29, Proposition 3.4 and Theorem B.

* `WeylForm`: a positive-definite rational form on the weight lattice,
  compatible with the Cartan pairing, `⟨x, h_i⟩ (a_i, a_i) = 2 (a_i, x)`.
  This is the Weyl-invariant inner product used in the paper
  ("`‖u - a_i‖² > ‖u‖²` for a Weyl-invariant inner product").
* `HighestVec`: a highest weight vector of an irreducible `WeightRep`.
* `MultRefl`: invariance of weight multiplicities under simple reflections
  `μ ↦ μ - ⟨μ, h_i⟩ a_i`.  This is the classical theorem that the Weyl group
  permutes weight spaces (Humphreys, *Lie algebras*, Thm. 21.2).  It is
  **not** proved here: it is carried as an explicit hypothesis wherever used.

Proved here (no further hypotheses): every weight is `λ - (ℕ-sum of simple
roots)`; `λ` is dominant; the highest weight line is one-dimensional; and,
assuming `MultRefl`, every weight satisfies `‖μ‖ ≤ ‖λ‖`, with equality only on
lines — i.e. the "convex hull of the Weyl orbit" input of Proposition 3.4,
reduced to the reflection invariance of multiplicities.
-/

namespace Langlands.TwoLevelWeightBZSV

open Module Submodule

variable {ι : Type*} {L : Type*} [AddCommGroup L]

/-- The simple reflection `s_i x = x - ⟨x, h_i⟩ a_i`. -/
def srefl (a : ι → L) (h : ι → L →+ ℤ) (i : ι) (x : L) : L := x - h i x • a i

/-- The relation "`y` is a simple reflection of `x`". -/
def ReflRel (a : ι → L) (h : ι → L →+ ℤ) (x y : L) : Prop := ∃ i, y = srefl a h i x

/-- The nonnegative integral cone spanned by the simple roots. -/
abbrev rootCone (a : ι → L) : AddSubmonoid L := AddSubmonoid.closure (Set.range a)

/-- A Weyl-invariant positive-definite rational form compatible with the
Cartan pairing. -/
structure WeylForm (a : ι → L) (h : ι → L →+ ℤ) where
  B : L →+ L →+ ℚ
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x
  h_a : ∀ i, h i (a i) = 2
  cartan : ∀ i x, (h i x : ℚ) * B (a i) (a i) = 2 * B (a i) x

namespace WeylForm

variable {a : ι → L} {h : ι → L →+ ℤ} (Q : WeylForm a h)

theorem a_ne_zero (Q : WeylForm a h) (i : ι) : a i ≠ 0 := by
  intro h0; have := Q.h_a i; rw [h0, map_zero] at this; exact absurd this (by norm_num)

theorem aa_pos (i : ι) : 0 < Q.B (a i) (a i) := Q.pos _ (a_ne_zero Q i)

/-- Expansion of the norm along a root direction. -/
theorem B_add_smul (x : L) (c : ℤ) (i : ι) :
    Q.B (x + c • a i) (x + c • a i) =
      Q.B x x + (c : ℚ) * (h i x) * Q.B (a i) (a i) + (c : ℚ) ^ 2 * Q.B (a i) (a i) := by
  have hc := Q.cartan i x
  have hs := Q.symm x (a i)
  simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
    zsmul_eq_mul]
  rw [hs]
  linear_combination (-(c : ℚ)) * hc

/-- Simple reflections preserve the form. -/
theorem B_srefl (i : ι) (x : L) : Q.B (srefl a h i x) (srefl a h i x) = Q.B x x := by
  have := Q.B_add_smul x (-(h i x)) i
  rw [srefl, sub_eq_add_neg, ← neg_zsmul, this]
  push_cast; ring

theorem B_a_nonneg {i : ι} {x : L} (hx : 0 ≤ h i x) : 0 ≤ Q.B (a i) x := by
  have hc := Q.cartan i x
  have ha := Q.aa_pos i
  have : (0 : ℚ) ≤ (h i x : ℚ) * Q.B (a i) (a i) := mul_nonneg (by exact_mod_cast hx) ha.le
  linarith

/-- A dominant weight pairs nonnegatively with the root cone. -/
theorem B_cone_nonneg {x : L} (hx : ∀ i, 0 ≤ h i x) {δ : L} (hδ : δ ∈ rootCone a) :
    0 ≤ Q.B x δ := by
  induction hδ using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [Q.symm]; exact Q.B_a_nonneg (hx i)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; linarith

/-- **Norm comparison of dominant weights.**  If `λ, ν` are dominant and
`λ - ν` lies in the root cone, then `‖ν‖² ≤ ‖λ‖²`, with equality only if
`ν = λ`. -/
theorem B_le_of_dominant {lam ν : L} (hlam : ∀ i, 0 ≤ h i lam) (hν : ∀ i, 0 ≤ h i ν)
    (hδ : lam - ν ∈ rootCone a) :
    Q.B ν ν ≤ Q.B lam lam ∧ (Q.B ν ν = Q.B lam lam → ν = lam) := by
  obtain ⟨δ, rfl⟩ : ∃ δ, lam = ν + δ := ⟨lam - ν, by abel⟩
  rw [add_sub_cancel_left] at hδ
  have h1 := Q.B_cone_nonneg hlam hδ
  have h2 := Q.B_cone_nonneg hν hδ
  have hs := Q.symm δ ν
  simp only [map_add, AddMonoidHom.add_apply] at h1 ⊢
  refine ⟨by linarith, fun heq => ?_⟩
  have hdd : Q.B δ δ = 0 := by linarith
  by_contra hne
  have : δ ≠ 0 := by
    intro h0; apply hne; rw [h0, add_zero]
  exact absurd hdd (Q.pos δ this).ne'

end WeylForm

/-! ### Highest weight vectors -/

namespace WeightRep

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
variable (R : WeightRep k ι L V)

/-- A highest weight vector of weight `lam`. -/
structure HighestVec (lam : L) where
  x : V
  mem : x ∈ R.Vw lam
  ne : x ≠ 0
  ann : ∀ i, R.e i x = 0

/-- **Hypothesis (classical, not proved here)**: weight multiplicities are
invariant under the simple reflections (Humphreys, Thm. 21.2). -/
def MultRefl : Prop :=
  ∀ μ i, finrank k (R.Vw μ) = finrank k (R.Vw (srefl R.a R.h i μ))

theorem ht_srefl (i : ι) (μ : L) : R.ht (srefl R.a R.h i μ) = R.ht μ - R.h i μ := by
  simp [srefl, map_sub, map_zsmul, R.ht_a]

theorem DnGen.sub_mem_cone {lam : L} {x0 : V} {u : L} {x : V}
    (hg : DnGen R (fun u x => u = lam ∧ x = x0) u x) : lam - u ∈ rootCone R.a := by
  induction hg with
  | base hb => obtain ⟨rfl, rfl⟩ := hb; simp
  | @lower u x i _ ih =>
    rw [show lam - (u - R.a i) = (lam - u) + R.a i by abel]
    exact add_mem ih (AddSubmonoid.subset_closure ⟨i, rfl⟩)

theorem isWt_iff_finrank [FiniteDimensional k V] (μ : L) :
    R.IsWt μ ↔ finrank k (R.Vw μ) ≠ 0 := by
  rw [IsWt, not_iff_not, Submodule.finrank_eq_zero]

theorem isWt_srefl [FiniteDimensional k V] (hm : R.MultRefl) {μ : L} (i : ι)
    (hμ : R.IsWt μ) : R.IsWt (srefl R.a R.h i μ) := by
  rw [isWt_iff_finrank] at hμ ⊢; rwa [← hm]

theorem orbit_facts [FiniteDimensional k V] (hm : R.MultRefl) (Q : WeylForm R.a R.h)
    {μ ν : L} (hr : Relation.ReflTransGen (ReflRel R.a R.h) μ ν) :
    finrank k (R.Vw μ) = finrank k (R.Vw ν) ∧ Q.B μ μ = Q.B ν ν := by
  induction hr with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hst ih =>
    obtain ⟨i, rfl⟩ := hst
    exact ⟨ih.1.trans (hm _ i), ih.2.trans (Q.B_srefl i _).symm⟩

theorem isWt_of_orbit [FiniteDimensional k V] (hm : R.MultRefl) (Q : WeylForm R.a R.h)
    {μ ν : L} (hr : Relation.ReflTransGen (ReflRel R.a R.h) μ ν) (hμ : R.IsWt μ) :
    R.IsWt ν := by
  rw [isWt_iff_finrank] at hμ ⊢; rwa [← (R.orbit_facts hm Q hr).1]

/-- Every weight has a dominant weight in its simple-reflection orbit. -/
theorem exists_dominant [FiniteDimensional k V] (hm : R.MultRefl) {μ : L} (hμ : R.IsWt μ) :
    ∃ ν, Relation.ReflTransGen (ReflRel R.a R.h) μ ν ∧ R.IsWt ν ∧ ∀ i, 0 ≤ R.h i ν := by
  set S := {ν | R.IsWt ν ∧ Relation.ReflTransGen (ReflRel R.a R.h) μ ν}
  have hfin : S.Finite := R.finite_wts.subset fun ν hν => hν.1
  obtain ⟨ν, ⟨hνw, hνr⟩, hmax⟩ := Set.exists_max_image S R.ht hfin ⟨μ, hμ, .refl⟩
  refine ⟨ν, hνr, hνw, fun i => ?_⟩
  by_contra hneg
  push Not at hneg
  have hmem : srefl R.a R.h i ν ∈ S :=
    ⟨R.isWt_srefl hm i hνw, hνr.tail ⟨i, rfl⟩⟩
  have := hmax _ hmem
  rw [R.ht_srefl] at this
  have : (R.h i ν : ℚ) < 0 := by exact_mod_cast hneg
  linarith

variable [FiniteDimensional k V] [CharZero k]

variable {R}

/-- Every weight lies below the highest weight in the root cone. -/
theorem HighestVec.sub_mem_cone {lam : L} (hv : R.HighestVec lam) {μ : L} (hμ : R.IsWt μ) :
    lam - μ ∈ rootCone R.a := by
  by_contra hnot
  apply R.not_isWt_of_span_top (R.span_dnGen_single_top hv.mem hv.ne hv.ann) _ hμ
  rintro x ⟨u, hu⟩
  refine ⟨u, ?_, DnGen.mem R (by rintro u x ⟨rfl, rfl⟩; exact hv.mem) hu⟩
  rintro rfl
  exact hnot (DnGen.sub_mem_cone R hu)

/-- The highest weight is dominant. -/
theorem HighestVec.dominant {lam : L} (hv : R.HighestVec lam) (i : ι) : 0 ≤ R.h i lam := by
  by_contra hneg
  push Not at hneg
  exact hv.ne (R.e_injOn (by omega) hv.mem (hv.ann i))

theorem HighestVec.isWt {lam : L} (hv : R.HighestVec lam) : R.IsWt lam :=
  R.isWt_of_mem hv.mem hv.ne

/-- **The highest weight line is one-dimensional.** -/
theorem HighestVec.finrank_eq_one {lam : L} (hv : R.HighestVec lam) :
    finrank k (R.Vw lam) = 1 := by
  have htop := R.span_dnGen_single_top hv.mem hv.ne hv.ann
  set gens := {x | ∃ u, DnGen R (fun u x => u = lam ∧ x = hv.x) u x}
  have hle : span k gens ≤ span k {hv.x} ⊔ ⨆ μ ∈ {μ | μ ≠ lam}, R.Vw μ := by
    rw [Submodule.span_le]
    rintro x ⟨u, hu⟩
    have hxm := DnGen.mem R (by rintro u x ⟨rfl, rfl⟩; exact hv.mem) hu
    by_cases hul : u = lam
    · subst hul
      rcases DnGen.cases R hu with ⟨x', -, -⟩ | ⟨u', x', ⟨rfl, -⟩, hlt⟩
      · -- a generator at weight `lam` is the base vector
        have : x = hv.x := by
          cases hu with
          | base hb => exact hb.2
          | lower i hu' =>
            exfalso
            rcases DnGen.cases R hu' with ⟨x'', hb, -⟩ | ⟨u'', x'', ⟨hb, -⟩, hlt⟩
            · have := congrArg R.ht hb
              rw [R.ht_sub_a] at *
              rename_i u0 _
              have h2 : R.ht u0 = R.ht (u0 - R.a i) + 1 := by rw [R.ht_sub_a]; ring
              linarith [congrArg R.ht hb]
            · subst hb
              rename_i u0 _
              have : R.ht (u0 - R.a i) = R.ht u0 - 1 := R.ht_sub_a u0 i
              linarith
        rw [this]
        exact Submodule.mem_sup_left (Submodule.subset_span rfl)
      · linarith
    · exact Submodule.mem_sup_right (R.le_biSup_ne hul hxm)
  have hsub : R.Vw lam ≤ span k {hv.x} := by
    intro v hv'
    have hvt : v ∈ span k {hv.x} ⊔ ⨆ μ ∈ {μ | μ ≠ lam}, R.Vw μ := hle (htop ▸ trivial)
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hvt
    have hy' : y ∈ R.Vw lam := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact smul_mem _ _ hv.mem
    have hzl : z ∈ R.Vw lam := by
      have := _root_.sub_mem hv' hy'
      rwa [add_sub_cancel_left] at this
    have hd := R.indep.disjoint_biSup (x := lam) (y := {μ | μ ≠ lam}) (by simp)
    have : z = 0 := (Submodule.disjoint_def.mp hd) z hzl hz
    rw [this, add_zero]; exact hy
  have h1 : finrank k (R.Vw lam) ≤ 1 := by
    rw [← finrank_span_singleton (K := k) hv.ne]; exact Submodule.finrank_mono hsub
  have h0 : finrank k (R.Vw lam) ≠ 0 := (R.isWt_iff_finrank lam).mp hv.isWt
  omega

/-- **Norm bound.**  Every weight satisfies `‖μ‖² ≤ ‖λ‖²` (assuming the
reflection invariance of multiplicities). -/
theorem HighestVec.B_le {lam : L} (hv : R.HighestVec lam) (hm : R.MultRefl)
    (Q : WeylForm R.a R.h) {μ : L} (hμ : R.IsWt μ) : Q.B μ μ ≤ Q.B lam lam := by
  obtain ⟨ν, hr, hνw, hνd⟩ := R.exists_dominant hm hμ
  rw [(R.orbit_facts hm Q hr).2]
  exact (Q.B_le_of_dominant hv.dominant hνd (hv.sub_mem_cone hνw)).1

/-- A dominant weight of maximal norm is the highest weight. -/
theorem HighestVec.eq_of_dominant {lam : L} (hv : R.HighestVec lam) (Q : WeylForm R.a R.h)
    {ν : L} (hνw : R.IsWt ν) (hνd : ∀ i, 0 ≤ R.h i ν) (hB : Q.B ν ν = Q.B lam lam) :
    ν = lam :=
  (Q.B_le_of_dominant hv.dominant hνd (hv.sub_mem_cone hνw)).2 hB

/-- **Extremal weights are lines.**  A weight of maximal norm has a
one-dimensional weight space. -/
theorem HighestVec.finrank_eq_one_of_B {lam : L} (hv : R.HighestVec lam) (hm : R.MultRefl)
    (Q : WeylForm R.a R.h) {μ : L} (hμ : R.IsWt μ) (hB : Q.B μ μ = Q.B lam lam) :
    finrank k (R.Vw μ) = 1 := by
  obtain ⟨ν, hr, hνw, hνd⟩ := R.exists_dominant hm hμ
  have hf := R.orbit_facts hm Q hr
  have : ν = lam := hv.eq_of_dominant Q hνw hνd (hf.2 ▸ hB)
  rw [hf.1, this, hv.finrank_eq_one]

end WeightRep

end Langlands.TwoLevelWeightBZSV
