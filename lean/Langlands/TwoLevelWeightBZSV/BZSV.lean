import Langlands.TwoLevelWeightBZSV.ColorCut

/-!
# BZSV §4.3, Conjecture 4.3.16 (Paper 29, Theorem B)

The module `S_X` of BZSV is the direct sum of the irreducibles `V_λ` whose
highest weights `λ` run over the maximal dominant translates `𝒟_X^max` of the
even-sphere color weights.  Every statement of Theorem B is a statement about
the summands `V_λ` (one `Cut` each, the color `b` being any color in the
Weyl orbit of `λ`) together with the fact that distinct summands have distinct
highest weights.  We prove, for every summand:

* **Maximality** `𝒟_X^max = 𝒟_X` (`cut_maximal`): no dominant color
  translate lies strictly below another in the root order.
* **Part (1)** (`color_mult_le_one`, `color_summand_unique`,
  `color_occurs_in_own_summand`): a color weight has multiplicity `≤ 1` in
  each summand, and occurs only in the summand whose highest weight is its
  dominant translate (where it does occur).  Hence multiplicity one in `S_X`.
* **Part (2)** (`part2_split`, `part2_monoid`): every weight has `p ≠ 0`;
  weights with `p > 0` lie in `ℕC + Σ ℕ a_i`, those with `p < 0` in its
  negative.
* **Part (3)** (`part3_positive_preserved`, `part3_crossing_source`,
  `part3_lowering_bijective`, `part3_surjective`, `part3_color_lines`):
  lowering preserves the positive part away from `C_i`; on `C_i` it maps
  `(S_X)_{C_i}` onto `(S_X)_{-C_i}` — the map `V_b → V_{-(a_i-b)}` being a
  linear isomorphism for every `b ∈ C_i`, with *arbitrary* multiplicities —
  and color lines go isomorphically onto lines.
* **Symplecticity, combinatorial part** (`dual_summand`, `selfDual_t`,
  `selfDual_two_ht_odd`): contragredience permutes the summands; in a
  self-dual summand `t = 1/2` and `⟨λ, 2ρ^∨⟩` is odd.  The remaining step —
  "a self-dual irreducible with `⟨λ, 2ρ^∨⟩` odd carries an invariant
  alternating form" (Steinberg's sign `(-1)^{⟨λ,2ρ^∨⟩}`) — is the classical
  theorem recorded as the explicit hypothesis `FrobeniusSchurSign`; with it,
  `selfDual_symplectic` concludes.

The geometric inputs (Lemmas 3.1, 3.2 of the paper) are the fields of
`ColorDatum`; reflection-invariance of multiplicities is `MultRefl`.
-/

namespace Langlands.TwoLevelWeightBZSV

open Module Submodule

variable {ι : Type*} {L : Type*} [AddCommGroup L]
variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
variable {R : WeightRep k ι L V} {Q : WeylForm R.a R.h} {D : ColorDatum R.a R.h}

/-- The monoid `ℕC + Σ ℕ a_i` of Conjecture 4.3.16 (2). -/
def colorMonoid (a : ι → L) (C : Set L) : AddSubmonoid L :=
  AddSubmonoid.closure (C ∪ Set.range a)

theorem mem_colorMonoid {a : ι → L} {C : Set L} {d δ : L} (hd : d ∈ C)
    (hδ : δ ∈ rootCone a) : d + δ ∈ colorMonoid a C := by
  refine add_mem (AddSubmonoid.subset_closure (Or.inl hd)) ?_
  exact (AddSubmonoid.closure_mono Set.subset_union_right) hδ

/-- A dominant translate of a color: a dominant weight in the reflection orbit
of a color weight. -/
def IsDomTranslate (a : ι → L) (h : ι → L →+ ℤ) (C : Set L) (ν : L) : Prop :=
  (∀ i, 0 ≤ h i ν) ∧ ∃ d ∈ C, Relation.ReflTransGen (ReflRel a h) ν d

namespace Cut

variable (X : Cut R Q D) [FiniteDimensional k V] [CharZero k]
include X

theorem lam_domTranslate : IsDomTranslate R.a R.h D.C X.lam :=
  ⟨X.hv.dominant, X.b, X.hb, X.horb⟩

/-- A dominant translate of a color that is a weight of `V_λ` equals `λ`. -/
theorem domTranslate_eq_lam {ν : L} (hν : IsDomTranslate R.a R.h D.C ν) (hνw : R.IsWt ν) :
    ν = X.lam := by
  obtain ⟨hdom, d, hd, hr⟩ := hν
  have hdw : R.IsWt d := R.isWt_of_orbit X.hm Q hr hνw
  obtain ⟨-, hE, -⟩ := X.color_on_cut hd hdw
  have hB := (R.orbit_facts X.hm Q hr).2
  exact X.hv.eq_of_dominant Q hνw hdom (hB.trans hE.2)

/-- **Maximality `𝒟_X^max = 𝒟_X`.**  If `ν` is a dominant color translate with
`λ - ν` in the root cone, then `ν = λ`. -/
theorem cut_maximal {ν : L} (hν : IsDomTranslate R.a R.h D.C ν)
    (hle : X.lam - ν ∈ rootCone R.a) : ν = X.lam := by
  obtain ⟨n, hn⟩ := R.ht_cone hle
  exact X.domTranslate_eq_lam hν
    (R.isWt_of_dominant_below Q hν.1 n X.lam X.hv.isWt hle hn)

/-- **Part (1), multiplicity in a summand.** -/
theorem color_mult_le_one {d : L} (hd : d ∈ D.C) : finrank k (R.Vw d) ≤ 1 := by
  by_cases hw : R.IsWt d
  · exact (X.color_on_cut hd hw).2.2.le
  · rw [WeightRep.IsWt, not_not] at hw; rw [hw, finrank_bot]; omega

/-- **Part (1), the summand of a color.**  If a color weight `d` occurs in
`V_λ`, then every dominant translate of `d` is `λ`. -/
theorem color_summand {d : L} (hd : d ∈ D.C) (hdw : R.IsWt d) {ν : L} (hνd : ∀ i, 0 ≤ R.h i ν)
    (hr : Relation.ReflTransGen (ReflRel R.a R.h) ν d) : ν = X.lam :=
  X.domTranslate_eq_lam ⟨hνd, d, hd, hr⟩
    (R.isWt_of_orbit X.hm Q (reflTransGen_symm R.h_a hr) hdw)

/-- **Part (1), existence.**  A color in the orbit of `λ` occurs in `V_λ` on a
line. -/
theorem color_occurs_in_own_summand {d : L} (hd : d ∈ D.C)
    (hr : Relation.ReflTransGen (ReflRel R.a R.h) X.lam d) : finrank k (R.Vw d) = 1 :=
  X.hv.finrank_eq_one_of_B X.hm Q (R.isWt_of_orbit X.hm Q hr X.hv.isWt)
    (R.orbit_facts X.hm Q hr).2.symm

/-- **Part (2).**  Every weight of `V_λ` has `p ≠ 0`; positive weights are
`d + (ℕ-root sum)`, negative weights are `-(d + ℕ-root sum)`. -/
theorem part2_split {u : L} (hu : R.IsWt u) :
    (0 < D.p u ∧ ∃ d ∈ D.C, ∃ δ ∈ rootCone R.a, u = d + δ) ∨
      (D.p u < 0 ∧ ∃ d ∈ D.C, ∃ δ ∈ rootCone R.a, u = -(d + δ)) := by
  rcases X.above_or_below hu with ⟨n, hn⟩ | ⟨n, hn⟩
  · left
    obtain ⟨d, hd, hm⟩ := X.upper_form n u hu hn
    exact ⟨X.p_pos_above hu n hn, d, hd, u - d, hm, by abel⟩
  · right
    obtain ⟨d, hd, hm⟩ := X.lower_form n u hu hn
    exact ⟨X.p_neg_below hu n hn, d, hd, -u - d, hm, by abel⟩

/-- **Part (2), monoid membership.** -/
theorem part2_monoid {u : L} (hu : R.IsWt u) :
    (0 < D.p u ∧ u ∈ colorMonoid R.a D.C) ∨ (D.p u < 0 ∧ -u ∈ colorMonoid R.a D.C) := by
  rcases X.part2_split hu with ⟨hp, d, hd, δ, hδ, rfl⟩ | ⟨hp, d, hd, δ, hδ, rfl⟩
  · exact Or.inl ⟨hp, mem_colorMonoid hd hδ⟩
  · exact Or.inr ⟨hp, by rw [neg_neg]; exact mem_colorMonoid hd hδ⟩

/-- **Part (3), crossing sources.**  A nonzero lowering from a positive weight to a
negative weight has its source in `C_i` (and on the cut). -/
theorem part3_crossing_source {u : L} {i : ι} {x : V} (hx : x ∈ R.Vw u) (hfx : R.f i x ≠ 0)
    (hp : 0 < D.p u) (hp' : D.p (u - R.a i) < 0) : u ∈ D.Ci i ∧ R.ht u = X.t := by
  have hu := R.isWt_of_mem hx (fun h0 => hfx (by rw [h0, map_zero]))
  have hu' := R.isWt_of_mem (R.f_mem i hx) hfx
  obtain ⟨n, hn⟩ := (X.above_iff_p_pos hu).mpr hp
  obtain ⟨m, hm⟩ := (X.below_iff_p_neg hu').mpr hp'
  rw [R.ht_sub_a, hn] at hm
  have hn0 : (n : ℚ) = 0 := by
    have : (0 : ℚ) ≤ n := n.cast_nonneg; have : (0 : ℚ) ≤ m := m.cast_nonneg; linarith
  have ht : R.ht u = X.t := by rw [hn, hn0, add_zero]
  exact ⟨(X.crossing_iff hu ht i).mp ⟨x, hx, hfx⟩, ht⟩

/-- **Part (3), positive part preserved away from `C_i`** (zero images allowed). -/
theorem part3_positive_preserved {u : L} {i : ι} (hp : 0 < D.p u) (hui : u ∉ D.Ci i)
    {x : V} (hx : x ∈ R.Vw u) : R.f i x = 0 ∨ 0 < D.p (u - R.a i) := by
  by_cases hfx : R.f i x = 0
  · exact Or.inl hfx
  · right
    have hu' := R.isWt_of_mem (R.f_mem i hx) hfx
    rcases lt_or_gt_of_ne (X.p_ne_zero hu') with hneg | hpos
    · exact absurd (X.part3_crossing_source hx hfx hp hneg).1 hui
    · exact hpos

/-- **Part (3), color lines.**  For `b ∈ C_i` occurring in `V_λ`, the source and
target of the crossing are lines and `f_i` is an isomorphism between them. -/
theorem part3_color_lines {b : L} {i : ι} (hbi : b ∈ D.Ci i) (hbw : R.IsWt b) :
    finrank k (R.Vw b) = 1 ∧ finrank k (R.Vw (-(R.a i - b))) = 1 ∧
      (R.Vw b).map (R.f i) = R.Vw (-(R.a i - b)) := by
  have hb := D.Ci_sub i hbi
  obtain ⟨hbt, -, h1⟩ := X.color_on_cut hb hbw
  have hpos : 1 ≤ R.h i b := by rw [D.inc_mem b hb i hbi]
  have hw' := R.isWt_sub_a hbw hpos
  have heq : -(R.a i - b) = b - R.a i := by abel
  obtain ⟨-, -, h2⟩ := X.bot_level hw' (by rw [R.ht_sub_a, hbt])
  refine ⟨h1, heq ▸ h2, ?_⟩
  rw [heq]
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, hx, rfl⟩; exact R.f_mem i hx
  · rw [R.finrank_map_f, h1, h2]; rfl

end Cut

/-! ### Part (3) with arbitrary multiplicities -/

namespace WeightRep

variable (R) [FiniteDimensional k V] [CharZero k]

/-- **Exact linear crossing.**  If `⟨b, h_i⟩ = 1`, lowering `V_b → V_{b - a_i}` is a
linear isomorphism, whatever the multiplicities (Lemma 2.1). -/
theorem map_f_eq_of_h_one {b : L} {i : ι} (h1 : R.h i b = 1) :
    (R.Vw b).map (R.f i) = R.Vw (b - R.a i) := by
  have hle : (R.Vw b).map (R.f i) ≤ R.Vw (b - R.a i) := by
    rintro _ ⟨x, hx, rfl⟩; exact R.f_mem i hx
  have hd1 : finrank k (R.Vw b) ≤ finrank k (R.Vw (b - R.a i)) := by
    have := R.finrank_map_f b i
    have hinj : finrank k ((R.Vw b).map (R.f i)) = finrank k (R.Vw b) :=
      SlTwoString.finrank_map_of_injOn fun x hx h => R.f_injOn (μ := b) (i := i) (by omega) hx h
    have := Submodule.finrank_mono hle
    omega
  have hd2 : finrank k (R.Vw (b - R.a i)) ≤ finrank k (R.Vw b) := by
    have hneg : R.h i (b - R.a i) ≤ -1 := by rw [map_sub, R.h_a, h1]; norm_num
    have hleE : (R.Vw (b - R.a i)).map (R.e i) ≤ R.Vw b := by
      rintro _ ⟨x, hx, rfl⟩; simpa using R.e_mem i hx
    have hinj : finrank k ((R.Vw (b - R.a i)).map (R.e i)) = finrank k (R.Vw (b - R.a i)) :=
      SlTwoString.finrank_map_of_injOn fun x hx h => R.e_injOn (μ := b - R.a i) (i := i) hneg hx h
    have := Submodule.finrank_mono hleE
    omega
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [R.finrank_map_f]; omega

theorem part3_lowering_bijective {b : L} {i : ι} (h1 : R.h i b = 1) :
    Function.Bijective ((R.f i).restrict (p := R.Vw b) (q := R.Vw (b - R.a i))
      (fun x hx => R.f_mem i hx)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (R.f_injOn (μ := b) (i := i) (by omega) x.2 (by simpa using congrArg Subtype.val hx))
  · intro y
    have : y.1 ∈ (R.Vw b).map (R.f i) := by rw [R.map_f_eq_of_h_one h1]; exact y.2
    obtain ⟨x, hx, hxy⟩ := this
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- **Part (3): `ǧ_{-a_i} (S_X)_{C_i} = (S_X)_{-C_i}`** in each summand, with
arbitrary interior multiplicities. -/
theorem part3_surjective (D : ColorDatum R.a R.h) (i : ι) :
    (⨆ b ∈ D.Ci i, R.Vw b).map (R.f i) = ⨆ c ∈ D.Ci i, R.Vw (-c) := by
  rw [Submodule.map_iSup]
  simp_rw [Submodule.map_iSup]
  apply le_antisymm
  · refine iSup₂_le fun b hb => ?_
    rw [R.map_f_eq_of_h_one (D.inc_mem b (D.Ci_sub i hb) i hb)]
    refine le_iSup₂_of_le (f := fun c (_ : c ∈ D.Ci i) => R.Vw (-c)) (R.a i - b)
      (D.invol i b hb) ?_
    rw [neg_sub]
  · refine iSup₂_le fun c hc => ?_
    have hb := D.invol i c hc
    have h1 := D.inc_mem _ (D.Ci_sub i hb) i hb
    refine le_iSup₂_of_le (f := fun b (_ : b ∈ D.Ci i) => (R.Vw b).map (R.f i))
      (R.a i - c) hb ?_
    rw [R.map_f_eq_of_h_one h1, show R.a i - c - R.a i = -c by abel]

end WeightRep

/-! ### Symplecticity -/

namespace Cut

variable (X : Cut R Q D) [FiniteDimensional k V] [CharZero k]
include X

/-- **Contragredience permutes the summands.**  `-λ` lies in the orbit of a color,
namely `b' = a_i - b` for a mover `i` of `b`. -/
theorem dual_summand : ∃ b' ∈ D.C, Relation.ReflTransGen (ReflRel R.a R.h) (-X.lam) b' := by
  obtain ⟨i, hi⟩ := X.exists_mover
  refine ⟨R.a i - X.b, D.Ci_sub i (D.invol i _ hi), ?_⟩
  have h1 := D.inc_mem _ X.hb i hi
  have hstep : Relation.ReflTransGen (ReflRel R.a R.h) X.lam (-(R.a i - X.b)) :=
    X.horb.tail ⟨i, by rw [srefl_of_h_one h1]; abel⟩
  have := reflTransGen_neg hstep
  rwa [neg_neg] at this

omit X in
/-- Self-duality of the summand: its weights are closed under negation. -/
def SelfDual (_X : Cut R Q D) : Prop := ∀ u, R.IsWt u → R.IsWt (-u)

/-- **In a self-dual summand, `t = 1/2`.** -/
theorem selfDual_t (hsd : X.SelfDual) : X.t = 1 / 2 := by
  have hb := X.b_isWt
  have hnb := hsd _ hb
  have hp : D.p (-X.b) < 0 := by rw [map_neg]; linarith [D.p_C _ X.hb]
  obtain ⟨n, hn⟩ := (X.below_iff_p_neg hnb).mpr hp
  obtain ⟨w, hw, hwt⟩ := X.exists_wt_below
  have hnw := hsd _ hw
  have hpw : 0 < D.p (-w) := by
    have : D.p w < 0 := X.p_neg_below hw 0 (by simpa using hwt)
    rw [map_neg]; linarith
  obtain ⟨m, hm⟩ := (X.above_iff_p_pos hnw).mpr hpw
  rw [map_neg] at hn hm
  unfold t at *
  have h0 : (0 : ℚ) ≤ n := n.cast_nonneg
  have h0' : (0 : ℚ) ≤ m := m.cast_nonneg
  rw [hwt] at hm
  linarith

/-- **In a self-dual summand, `⟨λ, 2ρ^∨⟩ = 2 H(λ)` is an odd integer.** -/
theorem selfDual_two_ht_odd (hsd : X.SelfDual) : ∃ n : ℤ, 2 * R.ht X.lam = 2 * n + 1 := by
  obtain ⟨n, hn⟩ := R.ht_sub_int X.b_isWt X.hv.isWt
  refine ⟨n, ?_⟩
  have := X.selfDual_t hsd
  unfold t at this
  rw [hn, this]; ring

/-- **Hypothesis (classical, not proved here; Steinberg).**  A self-dual
irreducible module whose highest weight has odd `⟨λ, 2ρ^∨⟩` carries a nonzero
invariant alternating bilinear form. -/
def FrobeniusSchurSign (R : WeightRep k ι L V) : Prop :=
  ∀ lam : L, R.HighestVec lam → (∃ n : ℤ, 2 * R.ht lam = 2 * n + 1) →
    ∃ ω : LinearMap.BilinForm k V, ω ≠ 0 ∧ (∀ x, ω x x = 0) ∧
      (∀ i x y, ω (R.e i x) y + ω x (R.e i y) = 0) ∧ (∀ i x y, ω (R.f i x) y + ω x (R.f i y) = 0)

/-- **Symplecticity of a self-dual summand** (given the Frobenius–Schur sign). -/
theorem selfDual_symplectic (hsd : X.SelfDual) (hFS : FrobeniusSchurSign R) :
    ∃ ω : LinearMap.BilinForm k V, ω ≠ 0 ∧ (∀ x, ω x x = 0) ∧
      (∀ i x y, ω (R.e i x) y + ω x (R.e i y) = 0) ∧
        (∀ i x y, ω (R.f i x) y + ω x (R.f i y) = 0) :=
  hFS X.lam X.hv (X.selfDual_two_ht_odd hsd)

end Cut

/-- **Symplecticity of a dual pair of summands.**  On `V ⊕ V^*` the evaluation
form `ω((v,φ),(w,ψ)) = ψ v - φ w` is alternating and nondegenerate. -/
def evalForm (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    LinearMap.BilinForm k (V × Module.Dual k V) :=
  LinearMap.mk₂ k (fun p q => q.2 p.1 - p.2 q.1)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring)

theorem evalForm_alt (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    (p : V × Module.Dual k V) : evalForm k V p p = 0 := by
  simp [evalForm]

theorem evalForm_nondeg (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (p : V × Module.Dual k V) (hp : ∀ q, evalForm k V p q = 0) :
    p = 0 := by
  obtain ⟨v, φ⟩ := p
  have hφ : φ = 0 := by
    ext w
    have := hp (w, 0)
    simp [evalForm] at this
    simpa using this
  have hv : v = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff k v).mp
    intro ψ
    have := hp (0, ψ)
    simpa [evalForm, hφ] using this
  rw [hv, hφ]; rfl

end Langlands.TwoLevelWeightBZSV
