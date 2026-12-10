import Langlands.WhittakerTwistedBZSV.Abstract
import Langlands.TwoLevelWeightBZSV.BZSV

/-!
# Bridge C: Paper 29 weight representations as Paper 31 constituents

Paper 31 (§2, Theorem A) works with an abstract `CutData.Constituent`, whose fields are the
standard highest-weight facts used in its proof.  Paper 29 proves those facts for genuine
weight representations `WeightRep` (Chevalley generators `e_i`, `f_i` on an irreducible
finite-dimensional module).  This file discharges every field of `Constituent` from
Paper 29, so Theorem A applies directly to irreducible weight representations.

* `WeightRep.basedDatum`: the integral coroots `h_i : L →+ ℤ` of Paper 29 cast to the
  rational coroots `L →+ ℚ` of Paper 31.
* `WeightRep.cutData`: a finite Paper 29 `ColorDatum` (Lemmas 3.1, 3.2 of Paper 29) as a
  Paper 31 `CutData` (hypotheses (1)–(3) of Paper 31, §2).
* `CutData.Constituent.ofWeightRep`: the constituent attached to a Paper 29 `Cut`.  The fields
  come from Paper 29's results:
  - `connected` from `WeightRep.graph_connected` (Theorem A of Paper 29);
  - `lower_of_pos` from `WeightRep.isWt_sub_a` (Lemma 2.1 of Paper 29);
  - `step_down`, `step_up` from `WeightRep.ht_le_of_lowest`, `WeightRep.ht_le_of_highest`;
  - `height_int` from `WeightRep.ht_sub_int`;
  - `mult_extremal` from `Cut.ext_finrank`, which reduces to `HighestVec.finrank_eq_one` along
    the reflection orbit;
  - the extremal lowering and raising criteria from the Weyl-form norm bound
    `HighestVec.B_le`.
  The only classical input is the hypothesis `WeightRep.MultRefl` (Weyl invariance of weight
  multiplicities). It is a field of Paper 29's `Cut` and is never an axiom.
* `WeightRepBridge.crossingIso`: `WeightRep.part3_lowering_bijective` as a genuine linear
  isomorphism `V_b ≃ₗ V_{b - a_i}` for every mover `b ∈ C_i`.  `crossing_linear` combines it
  with Paper 31's crossing theorem.
* `WeightRepBridge.theoremA_ofWeightRep`: Paper 31's Theorem A conclusions for a genuine
  weight representation: signed integral support, colors only on the cut with multiplicity
  one, positivity of all non-crossing lowerings, `t = 1/2` and odd `2ρ^∨` pairing for
  self-dual constituents, and the color in the contragredient.
-/

namespace Langlands.WhittakerTwistedBZSV
set_option autoImplicit false

open Module
open Langlands.TwoLevelWeightBZSV (WeightRep ColorDatum WeylForm Cut srefl)

variable {k : Type*} [Field k] {ι : Type*} {L : Type*} [AddCommGroup L]
variable {V : Type*} [AddCommGroup V] [Module k V]

/-! ### Root data and cut data -/

/-- The Paper 31 based root datum of a Paper 29 weight representation: the same simple
roots with the integral coroots cast to rational ones. -/
def _root_.Langlands.TwoLevelWeightBZSV.WeightRep.basedDatum (R : WeightRep k ι L V) :
    BasedDatum ι L where
  root := R.a
  coroot i := (Int.castAddHom ℚ).comp (R.h i)
  pair_self i := by
    show ((R.h i (R.a i) : ℤ) : ℚ) = 2
    rw [R.h_a]; norm_num

namespace WeightRepBridge

theorem coroot_apply (R : WeightRep k ι L V) (i : ι) (x : L) :
    R.basedDatum.coroot i x = ((R.h i x : ℤ) : ℚ) := rfl

theorem root_eq (R : WeightRep k ι L V) (i : ι) : R.basedDatum.root i = R.a i := rfl

end WeightRepBridge

open WeightRepBridge

/-- A finite Paper 29 color datum as Paper 31 cut data. -/
noncomputable def _root_.Langlands.TwoLevelWeightBZSV.WeightRep.cutData
    (R : WeightRep k ι L V) (D : ColorDatum R.a R.h) (hC : D.C.Finite) :
    CutData R.basedDatum where
  C := hC.toFinset
  mover i := (hC.subset (D.Ci_sub i)).toFinset
  p := D.p
  mover_sub i b hb := by
    rw [Set.Finite.mem_toFinset] at hb ⊢; exact D.Ci_sub i hb
  cover b hb := by
    obtain ⟨i, hi⟩ := D.covers b ((Set.Finite.mem_toFinset _).1 hb)
    exact ⟨i, (Set.Finite.mem_toFinset _).2 hi⟩
  pos_iff i b hb := by
    rw [Set.Finite.mem_toFinset] at hb
    rw [Set.Finite.mem_toFinset, coroot_apply]
    constructor
    · intro h
      exact D.pos_of_mem hb (by exact_mod_cast h)
    · intro h
      rw [D.inc_mem b hb i h]; norm_num
  pair_one i b hb := by
    rw [Set.Finite.mem_toFinset] at hb
    rw [coroot_apply, D.inc_mem b (D.Ci_sub i hb) i hb]; norm_num
  partner i b hb := by
    rw [Set.Finite.mem_toFinset] at hb ⊢; exact D.invol i b hb
  sep_C b hb := D.p_C b ((Set.Finite.mem_toFinset _).1 hb)
  sep_root i := D.p_a i

namespace WeightRepBridge

variable {R : WeightRep k ι L V} {D : ColorDatum R.a R.h} {hC : D.C.Finite}

theorem cutData_C_iff {b : L} : b ∈ (R.cutData D hC).C ↔ b ∈ D.C := Set.Finite.mem_toFinset _

theorem cutData_mover_iff {i : ι} {b : L} : b ∈ (R.cutData D hC).mover i ↔ b ∈ D.Ci i :=
  Set.Finite.mem_toFinset _

theorem cutData_p : (R.cutData D hC).p = D.p := rfl

/-- Membership in Paper 31's cone `C + Q_+` for a Paper 29 color datum. -/
theorem inCone_iff {x : L} : (R.cutData D hC).InCone x ↔
    ∃ b ∈ D.C, ∃ l : List ι, x = b + (l.map R.a).sum := by
  constructor
  · rintro ⟨b, hb, l, h⟩; exact ⟨b, cutData_C_iff.1 hb, l, h⟩
  · rintro ⟨b, hb, l, h⟩; exact ⟨b, cutData_C_iff.2 hb, l, h⟩

/-- Movers pair to one with their own integral coroot. -/
theorem h_eq_one_of_mover {i : ι} {b : L} (hb : b ∈ (R.cutData D hC).mover i) :
    R.h i b = 1 :=
  D.inc_mem b (D.Ci_sub i (cutData_mover_iff.1 hb)) i (cutData_mover_iff.1 hb)

/-- Membership in the weight support of a finite-dimensional weight representation. -/
theorem mem_wts [FiniteDimensional k V] {μ : L} :
    μ ∈ R.finite_wts.toFinset ↔ R.IsWt μ := Set.Finite.mem_toFinset _

end WeightRepBridge

/-! ### Extremal criteria from the norm bound -/

section Criteria

variable {R : WeightRep k ι L V} {Q : WeylForm R.a R.h} {D : ColorDatum R.a R.h}
variable [FiniteDimensional k V] [CharZero k]

/-- At an extremal weight, if `u - a_i` is a weight then `⟨u, h_i⟩ > 0`. -/
theorem _root_.Langlands.TwoLevelWeightBZSV.Cut.lower_pos_of_isWt (X : Cut R Q D) {u : L}
    (hu : X.Ext u) {i : ι} (hw : R.IsWt (u - R.a i)) : 0 < R.h i u := by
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

/-- At an extremal weight, if `v + a_i` is a weight then `⟨v, h_i⟩ < 0`. -/
theorem _root_.Langlands.TwoLevelWeightBZSV.Cut.raise_neg_of_isWt (X : Cut R Q D) {v : L}
    (hv : X.Ext v) {i : ι} (hw : R.IsWt (v + R.a i)) : R.h i v < 0 := by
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

end Criteria

/-! ### The constituent of a genuine weight representation -/

namespace CutData.Constituent

open WeightRepBridge

variable {R : WeightRep k ι L V} {Q : WeylForm R.a R.h} {D : ColorDatum R.a R.h}
variable [FiniteDimensional k V] [CharZero k]

/-- **Bridge C.**  A Paper 29 cut (an irreducible weight representation with highest
weight `λ`, a color `b` in the reflection orbit of `λ`, a Weyl form and the
multiplicity-reflection hypothesis) is a Paper 31 constituent.  Every field is
discharged by a theorem of Paper 29. -/
noncomputable def ofWeightRep (X : Cut R Q D) (hC : D.C.Finite) :
    Constituent (R.cutData D hC) where
  W := R.finite_wts.toFinset
  mult μ := finrank k (R.Vw μ)
  mult_pos w := by
    show 0 < finrank k (R.Vw w) ↔ w ∈ R.finite_wts.toFinset
    rw [mem_wts, R.isWt_iff_finrank]
    exact Nat.pos_iff_ne_zero
  H := R.ht
  H_root := R.ht_a
  extremal := X.Ext
  seed := X.b
  seed_mem := mem_wts.2 X.b_isWt
  seed_C := cutData_C_iff.2 X.hb
  seed_extremal := X.ext_b
  height_int w hw := R.ht_sub_int X.b_isWt (mem_wts.1 hw)
  lower_crit u _ he i hw := by
    rw [coroot_apply]
    exact_mod_cast X.lower_pos_of_isWt he (mem_wts.1 hw)
  raise_crit u _ he i hw := by
    rw [coroot_apply]
    exact_mod_cast X.raise_neg_of_isWt he (mem_wts.1 hw)
  extremal_lower u i he h1 := by
    have h1' : ((R.h i u : ℤ) : ℚ) = 1 := h1
    have h : R.h i u = 1 := by exact_mod_cast h1'
    have e : srefl R.a R.h i u = u - R.a i := by simp [srefl, h]
    have := X.ext_srefl he i
    rw [e] at this
    exact this
  extremal_raise u i he h1 := by
    have h1' : ((R.h i u : ℤ) : ℚ) = -1 := h1
    have h : R.h i u = -1 := by exact_mod_cast h1'
    have e : srefl R.a R.h i u = u + R.a i := by simp [srefl, h]
    have := X.ext_srefl he i
    rw [e] at this
    exact this
  mult_extremal u _ he := X.ext_finrank he
  lower_of_pos u hu i hpos := by
    have hpos' : (0 : ℚ) < ((R.h i u : ℤ) : ℚ) := hpos
    have : (0 : ℤ) < R.h i u := by exact_mod_cast hpos'
    exact mem_wts.2 (R.isWt_sub_a (mem_wts.1 hu) (by omega))
  step_down w hw := by
    rintro ⟨v, hv, hlt⟩
    by_contra hno
    obtain ⟨x, hx, hx0⟩ := R.exists_ne_zero_of_isWt (mem_wts.1 hw)
    have hf : ∀ i, R.f i x = 0 := fun i => by
      by_contra h
      exact hno ⟨i, mem_wts.2 (R.isWt_of_mem (R.f_mem i hx) h)⟩
    have := R.ht_le_of_lowest hx hx0 hf (mem_wts.1 hv)
    exact absurd hlt (not_lt.2 this)
  step_up w hw := by
    rintro ⟨v, hv, hlt⟩
    by_contra hno
    obtain ⟨x, hx, hx0⟩ := R.exists_ne_zero_of_isWt (mem_wts.1 hw)
    have he : ∀ i, R.e i x = 0 := fun i => by
      by_contra h
      exact hno ⟨i, mem_wts.2 (R.isWt_of_mem (R.e_mem i hx) h)⟩
    have := R.ht_le_of_highest hx hx0 he (mem_wts.1 hv)
    exact absurd hlt (not_lt.2 this)
  connected t _ _ x hx y hy hxl hyl := by
    have hxL : R.Level t x := ⟨mem_wts.1 hx, hxl⟩
    have hyL : R.Level t y := ⟨mem_wts.1 hy, hyl⟩
    have hreach := (R.graph_connected (t := t) ⟨x, hxL⟩).preconnected ⟨x, hxL⟩ ⟨y, hyL⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    refine hreach.lift Subtype.val (fun a b hab => ?_)
    rw [WeightRep.graph, SimpleGraph.fromRel_adj] at hab
    obtain ⟨-, hab⟩ := hab
    refine ⟨mem_wts.2 a.2.1, mem_wts.2 b.2.1, a.2.2, b.2.2, ?_⟩
    rcases hab with ⟨i, hi, -⟩ | ⟨i, hi, -⟩
    · exact ⟨i, Or.inl hi⟩
    · refine ⟨i, Or.inr ?_⟩
      show b.1 = a.1 + R.a i
      rw [hi, sub_add_cancel]

variable (X : Cut R Q D) (hC : D.C.Finite)

@[simp] theorem ofWeightRep_W : (ofWeightRep X hC).W = R.finite_wts.toFinset := rfl
@[simp] theorem ofWeightRep_H : (ofWeightRep X hC).H = R.ht := rfl
@[simp] theorem ofWeightRep_seed : (ofWeightRep X hC).seed = X.b := rfl
theorem ofWeightRep_t : (ofWeightRep X hC).t = R.ht X.b := rfl
theorem ofWeightRep_mult (μ : L) : (ofWeightRep X hC).mult μ = finrank k (R.Vw μ) := rfl

end CutData.Constituent

/-! ### Linear crossing isomorphisms -/

namespace WeightRepBridge

open CutData

variable {R : WeightRep k ι L V} {Q : WeylForm R.a R.h} {D : ColorDatum R.a R.h}
variable {hC : D.C.Finite}
variable [FiniteDimensional k V] [CharZero k]

/-- For a mover `b ∈ C_i`, the lowering `f_i : V_b → V_{b - a_i}` is a linear isomorphism
(`WeightRep.part3_lowering_bijective`, with arbitrary multiplicities). -/
noncomputable def crossingIso {i : ι} {b : L} (hb : b ∈ (R.cutData D hC).mover i) :
    R.Vw b ≃ₗ[k] R.Vw (b - R.a i) :=
  LinearEquiv.ofBijective _ (R.part3_lowering_bijective (h_eq_one_of_mover hb))

theorem crossingIso_apply {i : ι} {b : L} (hb : b ∈ (R.cutData D hC).mover i) (x : R.Vw b) :
    (crossingIso hb x : V) = R.f i x := rfl

/-- **Crossing, realized linearly.** Paper 31's crossing theorem for the constituent of a
genuine weight representation gives the following. For a mover `b ∈ C_i` that is a
weight, `f_i` is a linear isomorphism between the one-dimensional lines `V_b` and
`V_{b - a_i}`. It crosses from positive to negative separator, and its target is the
negative of the partner color `a_i - b`. -/
theorem crossing_linear (X : Cut R Q D) {i : ι} {b : L}
    (hb : b ∈ (R.cutData D hC).mover i) (hw : R.IsWt b) :
    R.IsWt (b - R.a i) ∧ 0 < D.p b ∧ D.p (b - R.a i) < 0 ∧ R.a i - b ∈ D.Ci i ∧
      finrank k (R.Vw b) = 1 ∧ finrank k (R.Vw (b - R.a i)) = 1 ∧
      ∃ e : R.Vw b ≃ₗ[k] R.Vw (b - R.a i), ∀ x, (e x : V) = R.f i x := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ :=
    (Constituent.ofWeightRep X hC).crossing i b hb (mem_wts.2 hw)
  exact ⟨mem_wts.1 h1, h2, h3, D.invol i b (cutData_mover_iff.1 hb), h5, h6, crossingIso hb,
    fun _ => rfl⟩

/-- The crossing isomorphisms assemble Paper 29's part (3): `f_i` maps the mover block
`⨁_{b ∈ C_i} V_b` onto `⨁_{c ∈ C_i} V_{-c}`. -/
theorem crossing_block (i : ι) :
    (⨆ b ∈ D.Ci i, R.Vw b).map (R.f i) = ⨆ c ∈ D.Ci i, R.Vw (-c) :=
  R.part3_surjective D i

/-! ### Theorem A for genuine weight representations -/

/-- **Paper 31, Theorem A, for an irreducible weight representation** (via Bridge C).
With cut level `t = H(b)`:
1. every weight has nonzero separator, positive exactly at height `≥ t` and then lying in
   `C + Q_+`, negative exactly at height `≤ t - 1` and then lying in `-(C + Q_+)`;
2. colors occur only on the cut, as extremal lines of multiplicity one;
3. every non-crossing lowering of a positive weight stays positive;
4. self-dual constituents have `t = 1/2` and every weight has odd pairing with `2ρ^∨`;
5. the contragredient contains a color. -/
theorem theoremA_ofWeightRep (X : Cut R Q D) (hC : D.C.Finite) :
    (∀ w, R.IsWt w →
      (0 < D.p w ↔ R.ht X.b ≤ R.ht w) ∧ (D.p w < 0 ↔ R.ht w ≤ R.ht X.b - 1) ∧ D.p w ≠ 0 ∧
      (0 < D.p w → ∃ c ∈ D.C, ∃ l : List ι, w = c + (l.map R.a).sum) ∧
      (D.p w < 0 → ∃ c ∈ D.C, ∃ l : List ι, -w = c + (l.map R.a).sum)) ∧
    (∀ d ∈ D.C, R.IsWt d → R.ht d = R.ht X.b ∧ X.Ext d ∧ finrank k (R.Vw d) = 1) ∧
    (∀ i w, R.IsWt w → 0 < D.p w → w ∉ D.Ci i → R.IsWt (w - R.a i) →
      0 < D.p (w - R.a i)) ∧
    ((∀ w, R.IsWt w → R.IsWt (-w)) →
      R.ht X.b = 1 / 2 ∧ ∀ lam, R.IsWt lam → ∃ n : ℤ, Odd n ∧ 2 * R.ht lam = n) ∧
    (∃ c ∈ D.C, R.IsWt (-c)) := by
  set C := Constituent.ofWeightRep X hC
  refine ⟨fun w hw => ?_, fun d hd hdw => ?_, fun i w hw hp hni hlow => ?_, fun hsd => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := C.sign_of_weight w (mem_wts.2 hw)
    exact ⟨h1, h2, h3, fun h => inCone_iff.1 (h4 h), fun h => inCone_iff.1 (h5 h)⟩
  · exact C.color_on_cut d (cutData_C_iff.2 hd) (mem_wts.2 hdw)
  · exact C.lower_preserves_pos i w (mem_wts.2 hw) hp (fun h => hni (cutData_mover_iff.1 h))
      (mem_wts.2 hlow)
  · have hsd' : ∀ w ∈ C.W, -w ∈ C.W := fun w hw => mem_wts.2 (hsd w (mem_wts.1 hw))
    refine ⟨C.selfDual_half hsd', fun lam hl => ?_⟩
    obtain ⟨n, hn, h2, -⟩ := C.selfDual_odd hsd' lam (mem_wts.2 hl)
    exact ⟨n, hn, h2⟩
  · obtain ⟨c, hc, hcW⟩ := C.dual_contains_color
    exact ⟨c, cutData_C_iff.1 hc, mem_wts.1 hcW⟩

end WeightRepBridge

end Langlands.WhittakerTwistedBZSV
