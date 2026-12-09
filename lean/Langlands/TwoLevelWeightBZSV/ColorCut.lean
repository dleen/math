import Langlands.TwoLevelWeightBZSV.Extremal

/-!
# Color data and the two-level cut (Paper 29, §3)

* `ColorDatum` packages the two *geometric* inputs that Paper 29 isolates as
  "the only spherical inputs to the weight argument":
  - Lemma 3.1 (incidences): for every color weight `b ∈ C` and every `j`,
    `max(0, ⟨b, h_j⟩) = 1_{b ∈ C_j}`, and `b ∈ C_j ⇒ a_j - b ∈ C_j`;
  - Lemma 3.2 (strict positivity): a linear functional `p` strictly positive
    on `C` and on all simple roots.
  These are proved in the paper from Luna's axioms, BZSV (4.6), (4.10), (4.11),
  (4.18) and Knop–Schalke; they are **not** re-derived here and enter as fields.
  Also every color belongs to at least one root group (`covers`).
* `Cut` is the setting of Proposition 3.4: an irreducible module with highest
  weight `λ`, a color `b` in the simple-reflection orbit of `λ`, a Weyl form,
  and the (classical, not formalized) reflection invariance of multiplicities.

Proved (Proposition 3.4): with `t = H(b)`, the weights of height `t` are color
weights, those of height `t - 1` are negatives of color weights, all of these
are extremal lines; the crossing edges of label `i` are exactly
`d ↦ -(a_i - d)` with `d ∈ C_i`; every weight is `d + (ℕ-root sum)` above the
cut and `-d - (ℕ-root sum)` below it; `p > 0` above and `p < 0` below; and
every color occurring anywhere is extremal and lies on level `t`.
-/

namespace Langlands.TwoLevelWeightBZSV

open Module Submodule

variable {ι : Type*} {L : Type*} [AddCommGroup L]

/-- The two geometric inputs (Lemmas 3.1 and 3.2 of Paper 29). -/
structure ColorDatum (a : ι → L) (h : ι → L →+ ℤ) where
  C : Set L
  Ci : ι → Set L
  Ci_sub : ∀ i, Ci i ⊆ C
  covers : ∀ b ∈ C, ∃ i, b ∈ Ci i
  inc_mem : ∀ b ∈ C, ∀ j, b ∈ Ci j → h j b = 1
  inc_nonmem : ∀ b ∈ C, ∀ j, b ∉ Ci j → h j b ≤ 0
  invol : ∀ j, ∀ b ∈ Ci j, a j - b ∈ Ci j
  p : L →+ ℚ
  p_C : ∀ b ∈ C, 0 < p b
  p_a : ∀ i, 0 < p (a i)

namespace ColorDatum

variable {a : ι → L} {h : ι → L →+ ℤ} (D : ColorDatum a h)

/-- Lemma 3.1 in the paper's form `max(0, ⟨b, h_j⟩) = 1_{b ∈ C_j}`. -/
theorem incidence (b : L) (hb : b ∈ D.C) (j : ι) [Decidable (b ∈ D.Ci j)] :
    max 0 (h j b) = if b ∈ D.Ci j then 1 else 0 := by
  split_ifs with hj
  · rw [D.inc_mem b hb j hj]; rfl
  · exact max_eq_left (D.inc_nonmem b hb j hj)

theorem pos_of_mem {b : L} (hb : b ∈ D.C) {j : ι} (hpos : 0 < h j b) : b ∈ D.Ci j := by
  by_contra hn; have := D.inc_nonmem b hb j hn; omega

theorem p_cone_nonneg {δ : L} (hδ : δ ∈ rootCone a) : 0 ≤ D.p δ := by
  induction hδ using AddSubmonoid.closure_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact (D.p_a i).le
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; linarith

end ColorDatum

/-! ### Elementary facts on reflections and the root cone -/

theorem srefl_srefl {a : ι → L} {h : ι → L →+ ℤ} (ha : ∀ i, h i (a i) = 2) (i : ι) (x : L) :
    srefl a h i (srefl a h i x) = x := by
  simp only [srefl, map_sub, map_zsmul, ha, smul_eq_mul]
  rw [show (h i x - h i x * 2) • a i = -(h i x • a i) by
    rw [show h i x - h i x * 2 = -h i x by ring, neg_zsmul]]
  abel

theorem srefl_neg {a : ι → L} {h : ι → L →+ ℤ} (i : ι) (x : L) :
    srefl a h i (-x) = -srefl a h i x := by
  simp [srefl, map_neg]; abel

theorem reflTransGen_symm {a : ι → L} {h : ι → L →+ ℤ} (ha : ∀ i, h i (a i) = 2) {x y : L}
    (hr : Relation.ReflTransGen (ReflRel a h) x y) : Relation.ReflTransGen (ReflRel a h) y x := by
  induction hr with
  | refl => exact .refl
  | tail _ hst ih =>
    obtain ⟨i, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨i, (srefl_srefl ha i _).symm⟩ ih

theorem reflTransGen_neg {a : ι → L} {h : ι → L →+ ℤ} {x y : L}
    (hr : Relation.ReflTransGen (ReflRel a h) x y) :
    Relation.ReflTransGen (ReflRel a h) (-x) (-y) := by
  induction hr with
  | refl => exact .refl
  | tail _ hst ih =>
    obtain ⟨i, rfl⟩ := hst
    exact ih.tail ⟨i, (srefl_neg i _).symm⟩

namespace WeightRep

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
variable (R : WeightRep k ι L V)

theorem ht_cone {δ : L} (hδ : δ ∈ rootCone R.a) : ∃ n : ℕ, R.ht δ = n := by
  induction hδ using AddSubmonoid.closure_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨1, by simp [R.ht_a]⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy; obtain ⟨n, hn⟩ := hz; exact ⟨m + n, by simp [hm, hn]⟩

theorem eq_zero_of_cone_ht {δ : L} (hδ : δ ∈ rootCone R.a) (h0 : R.ht δ = 0) : δ = 0 := by
  induction hδ using AddSubmonoid.closure_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; rw [R.ht_a] at h0; norm_num at h0
  | zero => rfl
  | add y z hy hz ihy ihz =>
    obtain ⟨m, hm⟩ := R.ht_cone hy; obtain ⟨n, hn⟩ := R.ht_cone hz
    rw [map_add, hm, hn] at h0
    have hm0 : (m : ℚ) = 0 := by
      have : (0 : ℚ) ≤ m := by positivity
      have : (0 : ℚ) ≤ n := by positivity
      linarith
    have hn0 : (n : ℚ) = 0 := by linarith
    rw [ihy (by rw [hm, hm0]), ihz (by rw [hn, hn0]), add_zero]

/-- A cone element with positive pairing against `μ` has a simple-root step. -/
theorem cone_step (Q : WeylForm R.a R.h) (μ : L) {δ : L} (hδ : δ ∈ rootCone R.a)
    (hpos : 0 < Q.B μ δ) : ∃ i, 0 < Q.B μ (R.a i) ∧ δ - R.a i ∈ rootCone R.a := by
  induction hδ using AddSubmonoid.closure_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨i, hpos, by simp⟩
  | zero => simp at hpos
  | add y z hy hz ihy ihz =>
    rw [map_add] at hpos
    by_cases hy0 : 0 < Q.B μ y
    · obtain ⟨i, hi, hm⟩ := ihy hy0
      exact ⟨i, hi, by rw [show y + z - R.a i = (y - R.a i) + z by abel]; exact add_mem hm hz⟩
    · obtain ⟨i, hi, hm⟩ := ihz (by linarith)
      exact ⟨i, hi, by rw [show y + z - R.a i = y + (z - R.a i) by abel]; exact add_mem hy hm⟩

variable [FiniteDimensional k V] [CharZero k]

/-- **Dominant weights below a weight occur.**  If `μ` is a weight, `ν` is
dominant and `μ - ν` lies in the root cone, then `ν` is a weight (the descent
argument in the proof of Theorem B). -/
theorem isWt_of_dominant_below (Q : WeylForm R.a R.h) {ν : L} (hν : ∀ i, 0 ≤ R.h i ν) :
    ∀ n : ℕ, ∀ μ, R.IsWt μ → μ - ν ∈ rootCone R.a → R.ht (μ - ν) = n → R.IsWt ν := by
  intro n
  induction n with
  | zero =>
    intro μ hμ hδ h0
    have := R.eq_zero_of_cone_ht hδ (by simpa using h0)
    rwa [sub_eq_zero.mp this] at hμ
  | succ n ih =>
    intro μ hμ hδ hn
    set δ := μ - ν with hδdef
    have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hn; norm_cast at hn
    have hμe : μ = ν + δ := by rw [hδdef]; abel
    have hpos : 0 < Q.B μ δ := by
      have h1 := Q.B_cone_nonneg hν hδ
      have h2 := Q.pos δ hδ0
      rw [hμe, map_add, AddMonoidHom.add_apply]; linarith
    obtain ⟨i, hi, hm⟩ := R.cone_step Q μ hδ hpos
    have hhi : 1 ≤ R.h i μ := by
      have hc := Q.cartan i μ
      have ha := Q.aa_pos i
      rw [Q.symm] at hi
      have : (0 : ℚ) < R.h i μ := by
        by_contra hle; push Not at hle
        have : (R.h i μ : ℚ) * Q.B (R.a i) (R.a i) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle ha.le
        linarith
      exact_mod_cast this
    refine ih (μ - R.a i) (R.isWt_sub_a hμ hhi)
      (by rw [show μ - R.a i - ν = δ - R.a i by rw [hδdef]; abel]; exact hm) ?_
    rw [show μ - R.a i - ν = δ - R.a i by rw [hδdef]; abel, R.ht_sub_a, hn]
    push_cast; ring

end WeightRep

/-! ### The cut -/

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The setting of Proposition 3.4. -/
structure Cut (R : WeightRep k ι L V) (Q : WeylForm R.a R.h) (D : ColorDatum R.a R.h) where
  lam : L
  hv : R.HighestVec lam
  hm : R.MultRefl
  b : L
  hb : b ∈ D.C
  horb : Relation.ReflTransGen (ReflRel R.a R.h) lam b

namespace Cut

variable {R : WeightRep k ι L V} {Q : WeylForm R.a R.h} {D : ColorDatum R.a R.h}
variable (X : Cut R Q D)

/-- The cut height `t = H(b)`. -/
def t : ℚ := R.ht X.b

/-- Extremal weights: weights of maximal norm. -/
def Ext (u : L) : Prop := R.IsWt u ∧ Q.B u u = Q.B X.lam X.lam

/-- The "good" vertices of the two-level graph. -/
def Good (u : L) : Prop :=
  (R.ht u = X.t ∧ u ∈ D.C ∧ X.Ext u) ∨ (R.ht u = X.t - 1 ∧ -u ∈ D.C ∧ X.Ext u)

variable [FiniteDimensional k V] [CharZero k]

theorem b_isWt : R.IsWt X.b := R.isWt_of_orbit X.hm Q X.horb X.hv.isWt

theorem ext_b : X.Ext X.b := ⟨X.b_isWt, (R.orbit_facts X.hm Q X.horb).2.symm⟩

theorem ext_finrank {u : L} (hu : X.Ext u) : finrank k (R.Vw u) = 1 :=
  X.hv.finrank_eq_one_of_B X.hm Q hu.1 hu.2

theorem ext_srefl {u : L} (hu : X.Ext u) (i : ι) : X.Ext (srefl R.a R.h i u) :=
  ⟨R.isWt_srefl X.hm i hu.1, (Q.B_srefl i u).trans hu.2⟩

/-- At an extremal weight, a nonzero lowering forces positive pairing. -/
theorem lower_pos {u : L} (hu : X.Ext u) {i : ι} (hf : ∃ x ∈ R.Vw u, R.f i x ≠ 0) :
    0 < R.h i u := by
  obtain ⟨x, hx, hfx⟩ := hf
  have hw : R.IsWt (u - R.a i) := R.isWt_of_mem (R.f_mem i hx) hfx
  have hle := X.hv.B_le X.hm Q hw
  have hexp := Q.B_add_smul u (-1) i
  rw [neg_one_zsmul, ← sub_eq_add_neg] at hexp
  have ha := Q.aa_pos i
  rw [hexp, ← hu.2] at hle
  have : (1 - (R.h i u : ℚ)) * Q.B (R.a i) (R.a i) ≤ 0 := by push_cast at hle; nlinarith
  have : (1 : ℚ) - R.h i u ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  have : (1 : ℚ) ≤ R.h i u := by linarith
  have : (1 : ℤ) ≤ R.h i u := by exact_mod_cast this
  omega

/-- At an extremal weight, a nonzero raising forces negative pairing. -/
theorem raise_neg {v : L} (hv : X.Ext v) {i : ι} (he : ∃ y ∈ R.Vw v, R.e i y ≠ 0) :
    R.h i v < 0 := by
  obtain ⟨y, hy, hey⟩ := he
  have hw : R.IsWt (v + R.a i) := R.isWt_of_mem (R.e_mem i hy) hey
  have hle := X.hv.B_le X.hm Q hw
  have hexp := Q.B_add_smul v 1 i
  rw [one_zsmul] at hexp
  have ha := Q.aa_pos i
  rw [hexp, ← hv.2] at hle
  have : (1 + (R.h i v : ℚ)) * Q.B (R.a i) (R.a i) ≤ 0 := by push_cast at hle; nlinarith
  have : (1 : ℚ) + R.h i v ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  have : (R.h i v : ℚ) ≤ -1 := by linarith
  have : R.h i v ≤ -1 := by exact_mod_cast this
  omega

theorem srefl_of_h_one {u : L} {i : ι} (h1 : R.h i u = 1) : srefl R.a R.h i u = u - R.a i := by
  simp [srefl, h1]

theorem srefl_of_h_neg_one {u : L} {i : ι} (h1 : R.h i u = -1) :
    srefl R.a R.h i u = u + R.a i := by
  simp [srefl, h1]

/-- Good vertices are preserved along a nonzero lowering edge between the levels. -/
theorem good_lowerEdge {v w : L} (hvl : R.Level X.t v) (hwl : R.Level X.t w) {i : ι}
    (he : R.LowerEdge i v w) : (X.Good v ↔ X.Good w) := by
  obtain ⟨rfl, x, hx, hfx⟩ := he
  have hvt : R.ht v = X.t := by
    rcases hvl.2 with h | h
    · exact h
    · exfalso; have h2 := hwl.2; rw [R.ht_sub_a] at h2; rcases h2 with h' | h' <;> linarith
  have hwt : R.ht (v - R.a i) = X.t - 1 := by rw [R.ht_sub_a, hvt]
  constructor
  · rintro (⟨-, hvC, hvE⟩ | ⟨h, -, -⟩)
    · have hpos := X.lower_pos hvE ⟨x, hx, hfx⟩
      have hvi := D.pos_of_mem hvC hpos
      have h1 := D.inc_mem v hvC i hvi
      right
      refine ⟨hwt, ?_, ?_⟩
      · rw [neg_sub]; exact D.Ci_sub i (D.invol i v hvi)
      · rw [← srefl_of_h_one h1]; exact X.ext_srefl hvE i
    · exfalso; linarith
  · rintro (⟨h, -, -⟩ | ⟨-, hwC, hwE⟩)
    · exfalso; linarith
    · obtain ⟨y, hy, hey⟩ := (R.f_ne_zero_iff_e_ne_zero v i).mp ⟨x, hx, hfx⟩
      have hneg := X.raise_neg hwE ⟨y, hy, hey⟩
      have hpos : 0 < R.h i (-(v - R.a i)) := by rw [map_neg]; omega
      have hwi := D.pos_of_mem hwC hpos
      have h1 := D.inc_mem _ hwC i hwi
      rw [map_neg] at h1
      left
      refine ⟨hvt, ?_, ?_⟩
      · have := D.Ci_sub i (D.invol i _ hwi)
        rwa [sub_neg_eq_add, add_sub_cancel] at this
      · have := X.ext_srefl hwE i
        rwa [srefl_of_h_neg_one (by omega), sub_add_cancel] at this

theorem good_adj {v w : {u // R.Level X.t u}} (hadj : (R.graph X.t).Adj v w) (hv : X.Good v.1) :
    X.Good w.1 := by
  rw [WeightRep.graph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with ⟨i, he⟩ | ⟨i, he⟩
  · exact (X.good_lowerEdge v.2 w.2 he).mp hv
  · exact (X.good_lowerEdge w.2 v.2 he).mpr hv

theorem good_of_walk {v w : {u // R.Level X.t u}} (p : (R.graph X.t).Walk v w)
    (hv : X.Good v.1) : X.Good w.1 := by
  induction p with
  | nil => exact hv
  | cons hadj _ ih => exact ih (X.good_adj hadj hv)

theorem b_level : R.Level X.t X.b := ⟨X.b_isWt, Or.inl rfl⟩

/-- **Every vertex of the two-level graph at the cut is good** (uses Theorem A). -/
theorem good_of_level {u : L} (hu : R.Level X.t u) : X.Good u := by
  have hconn := R.graph_connected ⟨X.b, X.b_level⟩
  obtain ⟨p⟩ := hconn.preconnected ⟨X.b, X.b_level⟩ ⟨u, hu⟩
  exact X.good_of_walk p (Or.inl ⟨rfl, X.hb, X.ext_b⟩)

/-- **Prop. 3.4 (top level).**  Weights at height `t` are color weights and
extremal lines. -/
theorem top_level {u : L} (hu : R.IsWt u) (ht : R.ht u = X.t) :
    u ∈ D.C ∧ X.Ext u ∧ finrank k (R.Vw u) = 1 := by
  rcases X.good_of_level ⟨hu, Or.inl ht⟩ with ⟨-, hC, hE⟩ | ⟨h, -, -⟩
  · exact ⟨hC, hE, X.ext_finrank hE⟩
  · exfalso; linarith

/-- **Prop. 3.4 (bottom level).**  Weights at height `t - 1` are negatives of
color weights and extremal lines. -/
theorem bot_level {u : L} (hu : R.IsWt u) (ht : R.ht u = X.t - 1) :
    -u ∈ D.C ∧ X.Ext u ∧ finrank k (R.Vw u) = 1 := by
  rcases X.good_of_level ⟨hu, Or.inr ht⟩ with ⟨h, -, -⟩ | ⟨-, hC, hE⟩
  · exfalso; linarith
  · exact ⟨hC, hE, X.ext_finrank hE⟩

/-- **Prop. 3.4 (crossing edges).**  Across the cut, the edges of label `i` are
exactly the pairs `d, -(a_i - d)` with `d ∈ C_i` occurring at height `t`. -/
theorem crossing_iff {u : L} (hu : R.IsWt u) (ht : R.ht u = X.t) (i : ι) :
    (∃ x ∈ R.Vw u, R.f i x ≠ 0) ↔ u ∈ D.Ci i := by
  obtain ⟨hC, hE, -⟩ := X.top_level hu ht
  constructor
  · intro hf; exact D.pos_of_mem hC (X.lower_pos hE hf)
  · intro hi
    obtain ⟨x, hx, hx0⟩ := R.exists_ne_zero_of_isWt hu
    refine ⟨x, hx, fun h0 => hx0 (R.f_injOn ?_ hx h0)⟩
    rw [D.inc_mem u hC i hi]

theorem crossing_target (u : L) (i : ι) : u - R.a i = -(R.a i - u) := by abel

/-- The mover of the base color. -/
theorem exists_mover : ∃ i, X.b ∈ D.Ci i := D.covers X.b X.hb

theorem exists_wt_below : ∃ u, R.IsWt u ∧ R.ht u = X.t - 1 := by
  obtain ⟨i, hi⟩ := X.exists_mover
  refine ⟨X.b - R.a i, R.isWt_sub_a X.b_isWt ?_, by rw [R.ht_sub_a]; rfl⟩
  rw [D.inc_mem _ X.hb i hi]

/-- **Prop. 3.4 (integral form above the cut).** -/
theorem upper_form : ∀ n : ℕ, ∀ u, R.IsWt u → R.ht u = X.t + n →
    ∃ d ∈ D.C, u - d ∈ rootCone R.a := by
  intro n
  induction n with
  | zero =>
    intro u hu ht
    exact ⟨u, (X.top_level hu (by simpa using ht)).1, by simp⟩
  | succ n ih =>
    intro u hu ht
    obtain ⟨x0, hx0, hne⟩ := R.exists_ne_zero_of_isWt hu
    by_cases hall : ∀ i, R.f i x0 = 0
    · exfalso
      obtain ⟨w, hw, hwt⟩ := X.exists_wt_below
      have := R.ht_le_of_lowest hx0 hne hall hw
      rw [ht, hwt] at this; push_cast at this; linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨d, hd, hm⟩ := ih (u - R.a i) (R.isWt_of_mem (R.f_mem i hx0) hi)
        (by rw [R.ht_sub_a, ht]; push_cast; ring)
      refine ⟨d, hd, ?_⟩
      rw [show u - d = (u - R.a i - d) + R.a i by abel]
      exact add_mem hm (AddSubmonoid.subset_closure ⟨i, rfl⟩)

/-- **Prop. 3.4 (integral form below the cut).** -/
theorem lower_form : ∀ n : ℕ, ∀ u, R.IsWt u → R.ht u = X.t - 1 - n →
    ∃ d ∈ D.C, -u - d ∈ rootCone R.a := by
  intro n
  induction n with
  | zero =>
    intro u hu ht
    exact ⟨-u, (X.bot_level hu (by simpa using ht)).1, by simp⟩
  | succ n ih =>
    intro u hu ht
    obtain ⟨x0, hx0, hne⟩ := R.exists_ne_zero_of_isWt hu
    by_cases hall : ∀ i, R.e i x0 = 0
    · exfalso
      have := R.ht_le_of_highest hx0 hne hall X.b_isWt
      rw [ht] at this; unfold t at this; push_cast at this
      linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨d, hd, hm⟩ := ih (u + R.a i) (R.isWt_of_mem (R.e_mem i hx0) hi)
        (by rw [R.ht_add_a, ht]; push_cast; ring)
      refine ⟨d, hd, ?_⟩
      rw [show -u - d = (-(u + R.a i) - d) + R.a i by abel]
      exact add_mem hm (AddSubmonoid.subset_closure ⟨i, rfl⟩)

/-- Heights of weights lie in `t + ℤ`, so every weight is above or below the cut. -/
theorem above_or_below {u : L} (hu : R.IsWt u) :
    (∃ n : ℕ, R.ht u = X.t + n) ∨ (∃ n : ℕ, R.ht u = X.t - 1 - n) := by
  obtain ⟨m, hm⟩ := R.ht_sub_int X.b_isWt hu
  rcases le_or_gt 0 m with h | h
  · left
    refine ⟨m.toNat, ?_⟩
    have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg h
    have hq : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast this
    rw [hm, hq]; rfl
  · right
    refine ⟨(-m - 1).toNat, ?_⟩
    rw [hm]; unfold t
    have : ((-m - 1).toNat : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
    have hq : (((-m - 1).toNat : ℕ) : ℚ) = -(m : ℚ) - 1 := by exact_mod_cast this
    rw [hq]; ring

/-- **The sign of `p` separates the two halves.** -/
theorem p_pos_above {u : L} (hu : R.IsWt u) (n : ℕ) (ht : R.ht u = X.t + n) : 0 < D.p u := by
  obtain ⟨d, hd, hm⟩ := X.upper_form n u hu ht
  have h1 := D.p_C d hd; have h2 := D.p_cone_nonneg hm
  rw [map_sub] at h2; linarith

theorem p_neg_below {u : L} (hu : R.IsWt u) (n : ℕ) (ht : R.ht u = X.t - 1 - n) : D.p u < 0 := by
  obtain ⟨d, hd, hm⟩ := X.lower_form n u hu ht
  have h1 := D.p_C d hd; have h2 := D.p_cone_nonneg hm
  rw [map_sub, map_neg] at h2; linarith

theorem above_iff_p_pos {u : L} (hu : R.IsWt u) : (∃ n : ℕ, R.ht u = X.t + n) ↔ 0 < D.p u := by
  constructor
  · rintro ⟨n, hn⟩; exact X.p_pos_above hu n hn
  · intro hp
    rcases X.above_or_below hu with h | ⟨n, hn⟩
    · exact h
    · exact absurd (X.p_neg_below hu n hn) (not_lt.mpr hp.le)

theorem below_iff_p_neg {u : L} (hu : R.IsWt u) :
    (∃ n : ℕ, R.ht u = X.t - 1 - n) ↔ D.p u < 0 := by
  constructor
  · rintro ⟨n, hn⟩; exact X.p_neg_below hu n hn
  · intro hp
    rcases X.above_or_below hu with ⟨n, hn⟩ | h
    · exact absurd (X.p_pos_above hu n hn) (not_lt.mpr hp.le)
    · exact h

include X in
theorem p_ne_zero {u : L} (hu : R.IsWt u) : D.p u ≠ 0 := by
  rcases X.above_or_below hu with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact (X.p_pos_above hu n hn).ne'
  · exact (X.p_neg_below hu n hn).ne

/-- **Prop. 3.4 (last assertion).**  Every color occurring anywhere in `V` lies
on level `t` and is an extremal line. -/
theorem color_on_cut {d : L} (hd : d ∈ D.C) (hdw : R.IsWt d) :
    R.ht d = X.t ∧ X.Ext d ∧ finrank k (R.Vw d) = 1 := by
  obtain ⟨i, hi⟩ := D.covers d hd
  have h1 := D.inc_mem d hd i hi
  have hw' : R.IsWt (d - R.a i) := R.isWt_sub_a hdw (by omega)
  have hpd := D.p_C d hd
  have hpd' : D.p (d - R.a i) < 0 := by
    have := D.p_C _ (D.Ci_sub i (D.invol i d hi))
    rw [map_sub] at this ⊢; linarith
  have hab : ∃ n : ℕ, R.ht d = X.t + n := (X.above_iff_p_pos hdw).mpr hpd
  have hbe : ∃ n : ℕ, R.ht (d - R.a i) = X.t - 1 - n := (X.below_iff_p_neg hw').mpr hpd'
  obtain ⟨n, hn⟩ := hab; obtain ⟨m, hm⟩ := hbe
  rw [R.ht_sub_a, hn] at hm
  have hn0 : (n : ℚ) = 0 := by
    have : (0 : ℚ) ≤ n := n.cast_nonneg; have : (0 : ℚ) ≤ m := m.cast_nonneg; linarith
  have hdt : R.ht d = X.t := by rw [hn, hn0, add_zero]
  obtain ⟨-, hE, hf⟩ := X.top_level hdw hdt
  exact ⟨hdt, hE, hf⟩

end Cut

end Langlands.TwoLevelWeightBZSV
