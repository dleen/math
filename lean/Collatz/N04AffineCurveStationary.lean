import Collatz.N04SlopeStationary
import Collatz.N04AffineCurveTransport
import Collatz.N04ExponentInjective
import Mathlib

/-!
# Stationary restriction and countable affine-curve labels for N04

The restriction theorem is over arbitrary measurable spaces with the literal
equal-weight pair of pushforwards. The curve intersection theorem uses the
concrete continuous exponent and its proved injectivity. No curve intersection
or slope transport is assumed away: the exact unresolved label-construction
interfaces, if any, are kept separate from the final slope-law consumer.
-/

namespace Collatz.N04AffineCurveStationary

noncomputable section

attribute [local instance] Classical.propDecidable

open Set MeasureTheory Function Filter
open scoped ENNReal

section General

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

def fairPush (f₀ f₁ : α → α) (μ : Measure α) : Measure α :=
  (2 : ℝ≥0∞)⁻¹ • Measure.map f₀ μ + (2 : ℝ≥0∞)⁻¹ • Measure.map f₁ μ

def FairStationary (f₀ f₁ : α → α) (μ : Measure α) : Prop :=
  μ = fairPush f₀ f₁ μ

private theorem map_smul_measurable (f : α → β) (hf : Measurable f)
    (c : ℝ≥0∞) (μ : Measure α) :
    Measure.map f (c • μ) = c • Measure.map f μ := by
  ext s hs
  simp only [Measure.map_apply hf hs, smul_apply, smul_eq_mul]

/-- A finite stationary measure restricted to a measurable invariant set
remains stationary. Both literal branches must preserve that set. -/
theorem stationary_restrict (f₀ f₁ : α → α) (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (μ : Measure α) [IsFiniteMeasure μ]
    (hμ : FairStationary f₀ f₁ μ) (G : Set α) (hG : MeasurableSet G)
    (h₀ : MapsTo f₀ G G) (h₁ : MapsTo f₁ G G) :
    FairStationary f₀ f₁ (μ.restrict G) := by
  have hsub₀ : G ⊆ f₀ ⁻¹' G := h₀
  have hsub₁ : G ⊆ f₁ ⁻¹' G := h₁
  have hm₀ : Measure.map f₀ (μ.restrict G) ≤ (Measure.map f₀ μ).restrict G := by
    rw [Measure.restrict_map hf₀ hG]
    exact Measure.map_mono (Measure.restrict_mono_set μ hsub₀) hf₀
  have hm₁ : Measure.map f₁ (μ.restrict G) ≤ (Measure.map f₁ μ).restrict G := by
    rw [Measure.restrict_map hf₁ hG]
    exact Measure.map_mono (Measure.restrict_mono_set μ hsub₁) hf₁
  have hle : fairPush f₀ f₁ (μ.restrict G) ≤ μ.restrict G := by
    have hrestrict := congrArg (fun ν : Measure α => ν.restrict G) hμ
    change μ.restrict G = (fairPush f₀ f₁ μ).restrict G at hrestrict
    have hcomp : fairPush f₀ f₁ (μ.restrict G) ≤ (fairPush f₀ f₁ μ).restrict G := by
      rw [fairPush, fairPush, Measure.restrict_add,
        Measure.restrict_smul, Measure.restrict_smul]
      exact add_le_add (smul_le_smul_left _ hm₀) (smul_le_smul_left _ hm₁)
    rw [← hrestrict] at hcomp
    exact hcomp
  have hmass : fairPush f₀ f₁ (μ.restrict G) univ = μ.restrict G univ := by
    simp only [fairPush, add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply hf₀ MeasurableSet.univ,
      Measure.map_apply hf₁ MeasurableSet.univ, preimage_univ]
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have : IsFiniteMeasure (fairPush f₀ f₁ (μ.restrict G)) :=
    isFiniteMeasure_of_le (μ.restrict G) hle
  exact (Measure.eq_of_le_of_measure_univ_eq hle hmass).symm

/-- Almost-sure stationary properties hold at the child under each branch. -/
theorem ae_children (f₀ f₁ : α → α) (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (μ : Measure α) (hμ : FairStationary f₀ f₁ μ)
    {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    (∀ᵐ x ∂μ, p (f₀ x)) ∧ (∀ᵐ x ∂μ, p (f₁ x)) := by
  rw [hμ] at hp
  change ∀ᵐ x ∂((2 : ℝ≥0∞)⁻¹ • Measure.map f₀ μ +
    (2 : ℝ≥0∞)⁻¹ • Measure.map f₁ μ), p x at hp
  rcases ae_add_measure_iff.mp hp with ⟨h₀, h₁⟩
  have hc : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
  exact ⟨ae_of_ae_map hf₀.aemeasurable ((Measure.ae_ennreal_smul_measure_iff hc).mp h₀),
    ae_of_ae_map hf₁.aemeasurable ((Measure.ae_ennreal_smul_measure_iff hc).mp h₁)⟩

/-- An almost-sure measurable semiconjugacy pushes fair stationarity forward. -/
theorem stationary_map (f₀ f₁ : α → α) (g₀ g₁ : β → β)
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁)
    (μ : Measure α) (hμ : FairStationary f₀ f₁ μ)
    (L : α → β) (hL : Measurable L)
    (h₀ : ∀ᵐ x ∂μ, L (f₀ x) = g₀ (L x))
    (h₁ : ∀ᵐ x ∂μ, L (f₁ x) = g₁ (L x)) :
    FairStationary g₀ g₁ (Measure.map L μ) := by
  have h := congrArg (Measure.map L) hμ
  have hmap₀ : Measure.map (L ∘ f₀) μ = Measure.map (g₀ ∘ L) μ := Measure.map_congr h₀
  have hmap₁ : Measure.map (L ∘ f₁) μ = Measure.map (g₁ ∘ L) μ := Measure.map_congr h₁
  change Measure.map L μ = Measure.map L (fairPush f₀ f₁ μ) at h
  rw [fairPush, Measure.map_add _ _ hL,
    map_smul_measurable L hL, map_smul_measurable L hL,
    Measure.map_map hL hf₀, Measure.map_map hL hf₁,
    hmap₀, hmap₁,
    ← Measure.map_map hg₀ hL, ← Measure.map_map hg₁ hL] at h
  exact h

/-- Scalar normalization preserves the exact fair stationarity equation. -/
theorem stationary_smul (f₀ f₁ : α → α) (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (μ : Measure α) (hμ : FairStationary f₀ f₁ μ)
    (c : ℝ≥0∞) : FairStationary f₀ f₁ (c • μ) := by
  change c • μ = fairPush f₀ f₁ (c • μ)
  calc
    c • μ = c • fairPush f₀ f₁ μ := congrArg (fun ν : Measure α => c • ν) hμ
    _ = fairPush f₀ f₁ (c • μ) := by
      rw [fairPush, fairPush, smul_add, map_smul_measurable f₀ hf₀,
        map_smul_measurable f₁ hf₁]
      simp only [smul_smul, mul_comm]

end General

open Collatz.N04RawCompact Collatz.N04SlopeBalls
open Collatz.N04WordSignature

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩
local instance : MeasurableSpace (Padic 2) := borel (Padic 2)
local instance : BorelSpace (Padic 2) := ⟨rfl⟩

def RawStationary (μ : Measure RawState) : Prop := FairStationary raw0 raw1 μ

def affineCurve (A B : Padic 2) : Set RawState := {z | OnAffineCurve A B z}

theorem measurableSet_affineCurve (A B : Padic 2) : MeasurableSet (affineCurve A B) := by
  have hD : Continuous (fun z : RawState => (z.2 : Padic 2)) :=
    PadicInt.isOpenEmbedding_coe.continuous.comp continuous_snd
  have hX : Continuous (fun z : RawState => (threePow z.1 : Padic 2)) :=
    PadicInt.isOpenEmbedding_coe.continuous.comp (continuous_threePow.comp continuous_fst)
  exact (isClosed_eq hD (continuous_const.add (continuous_const.mul hX))).measurableSet

/-- Two distinct concrete affine curves intersect over at most one level. -/
theorem intersection_level_unique {A B A' B' : Padic 2}
    (hcoeff : (A, B) ≠ (A', B')) {z w : RawState}
    (hz : OnAffineCurve A B z) (hz' : OnAffineCurve A' B' z)
    (hw : OnAffineCurve A B w) (hw' : OnAffineCurve A' B' w) : z.1 = w.1 := by
  change (z.2 : Padic 2) = A + B * (threePow z.1 : Padic 2) at hz
  change (z.2 : Padic 2) = A' + B' * (threePow z.1 : Padic 2) at hz'
  change (w.2 : Padic 2) = A + B * (threePow w.1 : Padic 2) at hw
  change (w.2 : Padic 2) = A' + B' * (threePow w.1 : Padic 2) at hw'
  have hBB : B - B' ≠ 0 := by
    intro h
    have hB : B = B' := sub_eq_zero.mp h
    have hA : A = A' := by rw [hB] at hz; linear_combination -hz + hz'
    exact hcoeff (Prod.ext hA hB)
  have hmul : (B - B') *
      ((threePow z.1 : Padic 2) - (threePow w.1 : Padic 2)) = 0 := by
    linear_combination -hz + hz' + hw - hw'
  have hX := (mul_eq_zero.mp hmul).resolve_left hBB
  exact threePow_injective (PadicInt.ext (sub_eq_zero.mp hX))

/-- Atomless level fibers make every distinct-curve intersection null. -/
theorem affineCurve_inter_null (μ : Measure RawState)
    (hlevel : ∀ s : Z2, μ {z | z.1 = s} = 0)
    {A B A' B' : Padic 2} (hcoeff : (A, B) ≠ (A', B')) :
    μ (affineCurve A B ∩ affineCurve A' B') = 0 := by
  by_cases hempty : affineCurve A B ∩ affineCurve A' B' = ∅
  · rw [hempty, measure_empty]
  · obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hsub : affineCurve A B ∩ affineCurve A' B' ⊆ {w | w.1 = z.1} := by
      intro w hw
      exact intersection_level_unique hcoeff hw.1 hw.2 hz.1 hz.2
    exact measure_mono_null hsub (hlevel z.1)

/-- Countably many affine curves have a unique coefficient pair almost surely.
Repeated identical labels are permitted; distinct-label intersections are proved null. -/
theorem ae_unique_curve_coefficients (c : ℕ → Padic 2 × Padic 2)
    (μ : Measure RawState) (hlevel : ∀ s : Z2, μ {z | z.1 = s} = 0) :
    ∀ᵐ z ∂μ, ∀ i j : ℕ,
      OnAffineCurve (c i).1 (c i).2 z → OnAffineCurve (c j).1 (c j).2 z → c i = c j := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases h : c i = c j
  · exact Filter.Eventually.of_forall (fun _ _ _ => h)
  · apply ae_iff.mpr
    have hn := affineCurve_inter_null μ hlevel h
    apply measure_mono_null _ hn
    intro z hz
    change ¬ (OnAffineCurve (c i).1 (c i).2 z →
      OnAffineCurve (c j).1 (c j).2 z → c i = c j) at hz
    change OnAffineCurve (c i).1 (c i).2 z ∧ OnAffineCurve (c j).1 (c j).2 z
    by_contra hnot
    exact hz (fun hi hj => (hnot ⟨hi, hj⟩).elim)

def curveUnion (c : ℕ → Padic 2 × Padic 2) : Set RawState :=
  ⋃ i : ℕ, affineCurve (c i).1 (c i).2

theorem measurableSet_curveUnion (c : ℕ → Padic 2 × Padic 2) :
    MeasurableSet (curveUnion c) :=
  MeasurableSet.iUnion (fun i => measurableSet_affineCurve (c i).1 (c i).2)

private theorem curveLabel_exists (c : ℕ → Padic 2 × Padic 2) (z : RawState) :
    ∃ i : ℕ, OnAffineCurve (c i).1 (c i).2 z ∨ z ∉ curveUnion c := by
  by_cases h : z ∈ curveUnion c
  · rcases Set.mem_iUnion.mp h with ⟨i, hi⟩
    exact ⟨i, Or.inl hi⟩
  · exact ⟨0, Or.inr h⟩

/-- The first curve label, with label zero outside the union. It does not
claim labels unique at intersections. -/
def curveLabel (c : ℕ → Padic 2 × Padic 2) (z : RawState) : Padic 2 × Padic 2 :=
  c (Nat.find (curveLabel_exists c z))

theorem measurable_curveLabel (c : ℕ → Padic 2 × Padic 2) : Measurable (curveLabel c) := by
  let : (n : ℕ) → DecidablePred (fun z : RawState =>
      OnAffineCurve (c n).1 (c n).2 z ∨ z ∉ curveUnion c) :=
    fun _ _ => inferInstance
  exact Measurable.find (mβ := inferInstance)
    (f := fun i (_ : RawState) => c i)
    (p := fun i z => OnAffineCurve (c i).1 (c i).2 z ∨ z ∉ curveUnion c)
    (fun _ => measurable_const)
    (fun i => (measurableSet_affineCurve (c i).1 (c i).2).union
      (measurableSet_curveUnion c).compl) (curveLabel_exists c)

theorem curveLabel_mem {c : ℕ → Padic 2 × Padic 2} {z : RawState}
    (hz : z ∈ curveUnion c) :
    OnAffineCurve (curveLabel c z).1 (curveLabel c z).2 z := by
  have h := Nat.find_spec (curveLabel_exists c z)
  exact h.resolve_right (not_not.mpr hz)

/-- On the full-measure unique-label set, the measurable first label equals
every coefficient pair whose curve contains the point. -/
theorem ae_curveLabel_eq (c : ℕ → Padic 2 × Padic 2) (μ : Measure RawState)
    (hlevel : ∀ s : Z2, μ {z | z.1 = s} = 0) :
    ∀ᵐ z ∂μ, ∀ i : ℕ, OnAffineCurve (c i).1 (c i).2 z → curveLabel c z = c i := by
  filter_upwards [ae_unique_curve_coefficients c μ hlevel] with z hz
  intro i hi
  have hmem : z ∈ curveUnion c := Set.mem_iUnion.mpr ⟨i, hi⟩
  exact hz (Nat.find (curveLabel_exists c z)) i (curveLabel_mem hmem) hi

/-- Closing the coefficient family under all four concrete rows makes its
union forward invariant under both raw branches. -/
theorem curveUnion_mapsTo (c : ℕ → Padic 2 × Padic 2)
    (hclosed : ∀ i : ℕ, ∀ p b : Bool, ∃ j : ℕ,
      c j = (curveIntercept p b (c i).1, affineMinusStep b (c i).2)) :
    MapsTo raw0 (curveUnion c) (curveUnion c) ∧
      MapsTo raw1 (curveUnion c) (curveUnion c) := by
  constructor
  · intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hclosed i (Collatz.ShortcutPair.parityP z.2) false
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    rw [hj]
    exact raw0_affine_curve (c i).1 (c i).2 z hi
  · intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hclosed i (Collatz.ShortcutPair.parityP z.2) true
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    rw [hj]
    exact raw1_affine_curve (c i).1 (c i).2 z hi

/-- Measurable unique curve labels transport by the literal table almost
surely, with intersections paid by the atomless-level premise. -/
theorem ae_curveLabel_transport (c : ℕ → Padic 2 × Padic 2)
    (hclosed : ∀ i : ℕ, ∀ p b : Bool, ∃ j : ℕ,
      c j = (curveIntercept p b (c i).1, affineMinusStep b (c i).2))
    (μ : Measure RawState) (hμ : RawStationary μ)
    (hlevel : ∀ s : Z2, μ {z | z.1 = s} = 0)
    (hcover : ∀ᵐ z ∂μ, z ∈ curveUnion c) :
    (∀ᵐ z ∂μ, (curveLabel c (raw0 z)).2 = affineMinusStep false (curveLabel c z).2) ∧
    (∀ᵐ z ∂μ, (curveLabel c (raw1 z)).2 = affineMinusStep true (curveLabel c z).2) := by
  have hchildren := ae_children raw0 raw1 continuous_raw0.measurable
    continuous_raw1.measurable μ hμ (ae_curveLabel_eq c μ hlevel)
  have hzero : ∀ᵐ z ∂μ,
      (curveLabel c (raw0 z)).2 = affineMinusStep false (curveLabel c z).2 := by
    filter_upwards [hcover, hchildren.1] with z hz hchild
    let i := Nat.find (curveLabel_exists c z)
    have hi : OnAffineCurve (c i).1 (c i).2 z := curveLabel_mem hz
    obtain ⟨j, hj⟩ := hclosed i (Collatz.ShortcutPair.parityP z.2) false
    have hjmem : OnAffineCurve (c j).1 (c j).2 (raw0 z) := by
      rw [hj]
      exact raw0_affine_curve (c i).1 (c i).2 z hi
    have heq := hchild j hjmem
    rw [heq, hj]
    rfl
  have hone : ∀ᵐ z ∂μ,
      (curveLabel c (raw1 z)).2 = affineMinusStep true (curveLabel c z).2 := by
    filter_upwards [hcover, hchildren.2] with z hz hchild
    let i := Nat.find (curveLabel_exists c z)
    have hi : OnAffineCurve (c i).1 (c i).2 z := curveLabel_mem hz
    obtain ⟨j, hj⟩ := hclosed i (Collatz.ShortcutPair.parityP z.2) true
    have hjmem : OnAffineCurve (c j).1 (c j).2 (raw1 z) := by
      rw [hj]
      exact raw1_affine_curve (c i).1 (c i).2 z hi
    have heq := hchild j hjmem
    rw [heq, hj]
    rfl
  exact ⟨hzero, hone⟩

/-- The actual raw restriction uses both literal branches, not a refreshed bit. -/
theorem raw_stationary_restrict (μ : Measure RawState) [IsFiniteMeasure μ]
    (hμ : RawStationary μ) (G : Set RawState) (hG : MeasurableSet G)
    (h₀ : MapsTo raw0 G G) (h₁ : MapsTo raw1 G G) : RawStationary (μ.restrict G) :=
  stationary_restrict raw0 raw1 continuous_raw0.measurable continuous_raw1.measurable
    μ hμ G hG h₀ h₁

/-- A genuine measurable transported slope label would contradict the compiled
nonexistence theorem. The label and its transport are explicit consumer hypotheses. -/
theorem no_raw_stationary_slope_label (μ : Measure RawState) [IsProbabilityMeasure μ]
    (hμ : RawStationary μ) (L : RawState → Padic 2) (hL : Measurable L)
    (h₀ : ∀ᵐ z ∂μ, L (raw0 z) = affineMinusStep false (L z))
    (h₁ : ∀ᵐ z ∂μ, L (raw1 z) = affineMinusStep true (L z)) : False := by
  have : IsProbabilityMeasure (Measure.map L μ) :=
    inferInstance
  have hstat := stationary_map raw0 raw1
    (fun B : Padic 2 => slopeStep B false) (fun B : Padic 2 => slopeStep B true)
    continuous_raw0.measurable continuous_raw1.measurable
    (continuous_slopeStep false).measurable (continuous_slopeStep true).measurable
    μ hμ L hL h₀ h₁
  exact no_stationary_slope_probability (Measure.map L μ) hstat

/-- A probability stationary for the actual raw kernel cannot be supported
on a forward-closed countable affine family with atomless level fibers. -/
theorem no_stationary_closed_curve_support (c : ℕ → Padic 2 × Padic 2)
    (hclosed : ∀ i : ℕ, ∀ p b : Bool, ∃ j : ℕ,
      c j = (curveIntercept p b (c i).1, affineMinusStep b (c i).2))
    (μ : Measure RawState) [IsProbabilityMeasure μ] (hμ : RawStationary μ)
    (hlevel : ∀ s : Z2, μ {z | z.1 = s} = 0)
    (hcover : ∀ᵐ z ∂μ, z ∈ curveUnion c) : False := by
  have ht := ae_curveLabel_transport c hclosed μ hμ hlevel hcover
  exact no_raw_stationary_slope_label μ hμ (fun z => (curveLabel c z).2)
    (measurable_snd.comp (measurable_curveLabel c)) ht.1 ht.2

/-- Every forward-closed countable affine union has zero stationary mass
under the actual raw kernel and the atomless-level premise. -/
theorem stationary_closed_curve_union_null (c : ℕ → Padic 2 × Padic 2)
    (hclosed : ∀ i : ℕ, ∀ p b : Bool, ∃ j : ℕ,
      c j = (curveIntercept p b (c i).1, affineMinusStep b (c i).2))
    (μ : Measure RawState) [IsProbabilityMeasure μ] (hμ : RawStationary μ)
    (hlevel : ∀ s : Z2, μ {z | z.1 = s} = 0) : μ (curveUnion c) = 0 := by
  by_contra hmass
  let G := curveUnion c
  have hG : MeasurableSet G := measurableSet_curveUnion c
  have hclosedG := curveUnion_mapsTo c hclosed
  let ν := μ.restrict G
  let η := (μ G)⁻¹ • ν
  have hηprob : IsProbabilityMeasure η := by
    constructor
    change ((μ G)⁻¹ • μ.restrict G) univ = 1
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter]
    exact ENNReal.inv_mul_cancel hmass (measure_ne_top μ G)
  let : IsProbabilityMeasure η := hηprob
  have hνstat : RawStationary ν :=
    raw_stationary_restrict μ hμ G hG hclosedG.1 hclosedG.2
  have hηstat : RawStationary η := stationary_smul raw0 raw1
    continuous_raw0.measurable continuous_raw1.measurable ν hνstat (μ G)⁻¹
  have hνlevel : ∀ s : Z2, ν {z | z.1 = s} = 0 := by
    intro s
    apply le_antisymm _ bot_le
    exact (Measure.restrict_le_self (μ := μ) (s := G) {z | z.1 = s}).trans
      (le_of_eq (hlevel s))
  have hηlevel : ∀ s : Z2, η {z | z.1 = s} = 0 := by
    intro s
    change ((μ G)⁻¹ • ν) {z | z.1 = s} = 0
    rw [smul_apply, hνlevel, smul_zero]
  have hηcover : ∀ᵐ z ∂η, z ∈ curveUnion c := by
    have hc : (μ G)⁻¹ ≠ 0 := by simp [ENNReal.inv_eq_zero, measure_ne_top μ G]
    exact (Measure.ae_ennreal_smul_measure_iff hc).mpr (ae_restrict_mem hG)
  exact no_stationary_closed_curve_support c hclosed η hηstat hηlevel hηcover

def coefficientStep (p b : Bool) (a : Padic 2 × Padic 2) : Padic 2 × Padic 2 :=
  (curveIntercept p b a.1, affineMinusStep b a.2)

def coefficientWord : List (Bool × Bool) → (Padic 2 × Padic 2) → (Padic 2 × Padic 2)
  | [], a => a
  | pb :: w, a => coefficientWord w (coefficientStep pb.1 pb.2 a)

theorem coefficientWord_append (u v : List (Bool × Bool)) (a : Padic 2 × Padic 2) :
    coefficientWord (u ++ v) a = coefficientWord v (coefficientWord u a) := by
  induction u generalizing a with
  | nil => rfl
  | cons pb u ih => simp only [List.cons_append, coefficientWord, ih]

def closureCode (n : ℕ) : ℕ × List (Bool × Bool) :=
  (Encodable.decode n).getD (0, [])

theorem closureCode_surjective : Function.Surjective closureCode :=
  Encodable.surjective_decode_getD (ℕ × List (Bool × Bool)) (0, [])

/-- A concrete countable closure under all four arithmetic coefficient rows. -/
def closedCoefficients (c : ℕ → Padic 2 × Padic 2) (n : ℕ) : Padic 2 × Padic 2 :=
  coefficientWord (closureCode n).2 (c (closureCode n).1)

theorem closedCoefficients_closed (c : ℕ → Padic 2 × Padic 2) :
    ∀ i : ℕ, ∀ p b : Bool, ∃ j : ℕ,
      closedCoefficients c j =
        (curveIntercept p b (closedCoefficients c i).1,
          affineMinusStep b (closedCoefficients c i).2) := by
  intro i p b
  obtain ⟨j, hj⟩ := closureCode_surjective
    ((closureCode i).1, (closureCode i).2 ++ [(p, b)])
  refine ⟨j, ?_⟩
  simp only [closedCoefficients, hj, coefficientWord_append, coefficientWord, coefficientStep]

theorem curveUnion_subset_closed (c : ℕ → Padic 2 × Padic 2) :
    curveUnion c ⊆ curveUnion (closedCoefficients c) := by
  intro z hz
  rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
  obtain ⟨j, hj⟩ := closureCode_surjective (i, [])
  apply Set.mem_iUnion.mpr
  refine ⟨j, ?_⟩
  simpa only [closedCoefficients, hj, coefficientWord] using hi

/-- The actual N04 zero-mass theorem for every countable affine family.
The closure, measurable labels, intersection payment and fair slope
pushforward are proved above rather than supplied as extra assumptions. -/
theorem stationary_countable_affine_curves_null (c : ℕ → Padic 2 × Padic 2)
    (μ : Measure RawState) [IsProbabilityMeasure μ] (hμ : RawStationary μ)
    (hlevel : ∀ s : Z2, μ {z | z.1 = s} = 0) : μ (curveUnion c) = 0 := by
  exact measure_mono_null (curveUnion_subset_closed c)
    (stationary_closed_curve_union_null (closedCoefficients c)
      (closedCoefficients_closed c) μ hμ hlevel)

/-- The projected-level atomlessness hypothesis gives the literal null fibers. -/
theorem level_fibers_null_of_noAtoms (μ : Measure RawState)
    [NullSingletonClass (Measure.map (Prod.fst : RawState → Z2) μ)] :
    ∀ s : Z2, μ {z | z.1 = s} = 0 := by
  intro s
  have h : Measure.map (Prod.fst : RawState → Z2) μ {s} = 0 := measure_singleton s
  rw [Measure.map_apply measurable_fst (measurableSet_singleton s)] at h
  exact h

/-- The reviewed prose curve theorem in its actual atomless-level measure form. -/
theorem stationary_countable_affine_curves_null_of_atomless_level
    (c : ℕ → Padic 2 × Padic 2) (μ : Measure RawState) [IsProbabilityMeasure μ]
    [NullSingletonClass (Measure.map (Prod.fst : RawState → Z2) μ)]
    (hμ : RawStationary μ) : μ (curveUnion c) = 0 :=
  stationary_countable_affine_curves_null c μ hμ (level_fibers_null_of_noAtoms μ)

end
end Collatz.N04AffineCurveStationary
