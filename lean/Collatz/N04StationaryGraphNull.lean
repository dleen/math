import Collatz.N04RawWordTrees

/-!
# Graph-nullity from literal stationary free trees

Fixed-length raw words have equal weights, and their ordinary level displacement
is in `[-n,n]`. Almost-sure endpoint injectivity therefore bounds hits on every
measurable set with at most `M` offsets above each level. Stationarity then forces
that set to have zero measure. No arbitrary-graph nullity is assumed.
-/

namespace Collatz.N04StationaryGraphNull

noncomputable section
attribute [local instance] Classical.propDecidable

open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology
open Collatz.ShortcutPair Collatz.N04RawCompact
open Collatz.N04AffineCurveStationary Collatz.N04RawWordTrees

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

/-- A recursive finite type enumerating each chronological Boolean word once. -/
def Word : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Word n

instance wordFintype (n : ℕ) : Fintype (Word n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
      letI : Fintype (Word n) := ih
      exact inferInstanceAs (Fintype (Bool × Word n))

def wordList : {n : ℕ} → Word n → List Bool
  | 0, _ => []
  | _ + 1, w => w.1 :: wordList w.2

theorem wordList_length {n : ℕ} (w : Word n) : (wordList w).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordList, List.length_cons, ih]

theorem wordList_injective (n : ℕ) : Function.Injective (@wordList n) := by
  induction n with
  | zero => intro u v _; exact @Subsingleton.elim Unit inferInstance u v
  | succ n ih =>
      intro u v h
      have he := List.cons.inj h
      exact Prod.ext he.1 (ih he.2)

theorem word_card (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by
  induction n with
  | zero =>
      let : Unique (Word 0) := inferInstanceAs (Unique Unit)
      exact Fintype.card_unique
  | succ n ih =>
      change Fintype.card (Bool × Word n) = 2 ^ (n + 1)
      rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ]
      exact Nat.mul_comm _ _

theorem continuous_rawWord (w : List Bool) : Continuous (rawWord w) := by
  induction w with
  | nil => exact continuous_id
  | cons b w ih =>
      cases b
      · exact ih.comp continuous_raw0
      · exact ih.comp continuous_raw1

/-- Unnormalized sum over all literal length-`n` words. -/
def wordSum (n : ℕ) (g : RawState → ℝ≥0∞) (z : RawState) : ℝ≥0∞ :=
  ∑ w : Word n, g (rawWord (wordList w) z)

theorem measurable_wordSum (n : ℕ) (g : RawState → ℝ≥0∞) (hg : Measurable g) :
    Measurable (wordSum n g) :=
  Finset.measurable_fun_sum _ fun w _ => hg.comp (continuous_rawWord (wordList w)).measurable

theorem wordSum_zero (g : RawState → ℝ≥0∞) (z : RawState) : wordSum 0 g z = g z := by
  simp only [wordSum, wordList, rawWord, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, word_card, pow_zero, Nat.cast_one, one_mul]

theorem wordSum_succ (n : ℕ) (g : RawState → ℝ≥0∞) (z : RawState) :
    wordSum (n + 1) g z = wordSum n g (raw0 z) + wordSum n g (raw1 z) := by
  change (∑ w : Bool × Word n, g (rawWord (@wordList (n + 1) w) z)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [wordList, rawWord, rawStep, ite_true, Bool.false_eq_true, ite_false]
  exact add_comm _ _

/-- The one-step stationary integral identity uses the actual two raw maps. -/
theorem stationary_child_lintegral_sum (μ : Measure RawState) (hμ : RawStationary μ)
    (g : RawState → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g (raw0 z) ∂μ) + (∫⁻ z, g (raw1 z) ∂μ) =
      2 * ∫⁻ z, g z ∂μ := by
  have hs : (∫⁻ z, g z ∂μ) = (2 : ℝ≥0∞)⁻¹ * (∫⁻ z, g (raw0 z) ∂μ) +
      (2 : ℝ≥0∞)⁻¹ * (∫⁻ z, g (raw1 z) ∂μ) := by
    conv_lhs => rw [hμ]
    simp only [fairPush, lintegral_add_measure, lintegral_smul_measure,
      smul_eq_mul, lintegral_map hg continuous_raw0.measurable,
      lintegral_map hg continuous_raw1.measurable]
  have h := congrArg (fun x : ℝ≥0∞ => 2 * x) hs
  have htwo : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  simpa only [mul_add, ← mul_assoc, htwo, one_mul] using h.symm

/-- Exact finite-word stationarity for arbitrary measurable nonnegative tests. -/
theorem stationary_wordSum_lintegral (μ : Measure RawState) (hμ : RawStationary μ)
    (n : ℕ) (g : RawState → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, wordSum n g z ∂μ) = (2 : ℝ≥0∞) ^ n * ∫⁻ z, g z ∂μ := by
  induction n with
  | zero => simp only [wordSum_zero, pow_zero, one_mul]
  | succ n ih =>
      simp_rw [wordSum_succ]
      rw [lintegral_add_left (f := fun z => wordSum n g (raw0 z))
        ((measurable_wordSum n g hg).comp continuous_raw0.measurable),
        stationary_child_lintegral_sum μ hμ (wordSum n g) (measurable_wordSum n g hg), ih,
        pow_succ]
      ring

/-- The pointwise finite-subset formulation of "at most `M` offsets per level".
It imposes cardinality only, not regularity or stationarity of the target. -/
def BoundedFibers (M : ℕ) (G : Set RawState) : Prop :=
  ∀ s : Z2, ∀ t : Finset Z2, (∀ D ∈ t, (s, D) ∈ G) → t.card ≤ M

def hitWords (n : ℕ) (G : Set RawState) (z : RawState) : Finset (Word n) :=
  Finset.univ.filter (fun w => rawWord (wordList w) z ∈ G)

def displacement {n : ℕ} (w : Word n) (z : RawState) : ℤ :=
  historyDisplacement (rawHistory (wordList w) z)

theorem displacement_bounds {n : ℕ} (w : Word n) (z : RawState) :
    -(n : ℤ) ≤ displacement w z ∧ displacement w z ≤ (n : ℤ) := by
  simpa only [displacement, rawHistory_length, wordList_length] using
    historyDisplacement_bounds (rawHistory (wordList w) z)

/-- The decisive finite hit count; the only source-dependent premise is endpoint
injectivity at this length. It will be supplied almost everywhere below. -/
theorem hitWords_card_le (n M : ℕ) (G : Set RawState) (hG : BoundedFibers M G)
    (z : RawState)
    (hfree : Function.Injective (fun w : Word n => rawWord (wordList w) z)) :
    (hitWords n G z).card ≤ M * (2 * n + 1) := by
  let H := hitWords n G z
  let I := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hmaps : (H : Set (Word n)).MapsTo (fun w => displacement w z) I := by
    intro w _
    exact Finset.mem_Icc.mpr (displacement_bounds w z)
  have hfiber (k : ℤ) : (H.filter (fun w => displacement w z = k)).card ≤ M := by
    let F := H.filter (fun w => displacement w z = k)
    let D := F.image (fun w => (rawWord (wordList w) z).2)
    have hinj : Set.InjOn (fun w : Word n => (rawWord (wordList w) z).2) F := by
      intro u hu v hv he
      apply hfree
      apply Prod.ext
      · have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
        simp only [rawWord_level]
        change z.1 + (displacement u z : Z2) = z.1 + (displacement v z : Z2)
        rw [hu', hv']
      · exact he
    have hD : D.card ≤ M := hG (z.1 + (k : Z2)) D (by
      intro d hd
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
      have hk := (Finset.mem_filter.mp hw).2
      have hhit := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      have hlevel : (rawWord (wordList w) z).1 = z.1 + (k : Z2) := by
        rw [rawWord_level]
        change z.1 + (displacement w z : Z2) = z.1 + (k : Z2)
        rw [hk]
      rw [← hlevel]
      exact hhit)
    rw [Finset.card_image_of_injOn hinj] at hD
    exact hD
  have hI : I.card = 2 * n + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  calc
    H.card = ∑ k ∈ I, (H.filter (fun w => displacement w z = k)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _k ∈ I, M := Finset.sum_le_sum fun k _ => hfiber k
    _ = M * (2 * n + 1) := by simp [hI, Nat.mul_comm]

theorem wordSum_indicator_eq_card (n : ℕ) (G : Set RawState) (z : RawState) :
    wordSum n (G.indicator (fun _ => (1 : ℝ≥0∞))) z = (hitWords n G z).card := by
  simp only [wordSum, Set.indicator_apply, hitWords]
  exact Finset.sum_boole _ _

/-- Normalize the exact stationary word sum. -/
theorem stationary_word_average (μ : Measure RawState) (hμ : RawStationary μ)
    (n : ℕ) (g : RawState → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z ∂μ) =
      ∫⁻ z, ((2 : ℝ≥0∞)⁻¹) ^ n * wordSum n g z ∂μ := by
  rw [lintegral_const_mul _ (measurable_wordSum n g hg),
    stationary_wordSum_lintegral μ hμ n g hg]
  have hhalf : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [← mul_assoc, ← mul_pow, hhalf, one_pow, one_mul]

/-- Almost-sure graph-count estimate for the literal stationary measure. -/
theorem stationary_bounded_fibers_mass_le (μ : Measure RawState) [IsProbabilityMeasure μ]
    [NullSingletonClass (Measure.map (Prod.fst : RawState → Z2) μ)]
    (hμ : RawStationary μ) (M : ℕ) (G : Set RawState) (hG : MeasurableSet G)
    (hbounded : BoundedFibers M G) (n : ℕ) :
    μ G ≤ ((2 : ℝ≥0∞)⁻¹) ^ n * (M * (2 * n + 1) : ℕ) := by
  have hfree : ∀ᵐ z ∂μ,
      Function.Injective (fun w : Word n => rawWord (wordList w) z) := by
    filter_upwards [ae_rawWord_injective_of_atomless_level μ hμ] with z hz
    intro u v he
    apply wordList_injective n
    have heq := hz n (a₁ := ⟨wordList u, wordList_length u⟩)
      (a₂ := ⟨wordList v, wordList_length v⟩) he
    exact congrArg Subtype.val heq
  have havg := stationary_word_average μ hμ n
    (G.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hG)
  rw [lintegral_indicator_const hG] at havg
  simp only [one_mul] at havg
  rw [havg]
  calc
    (∫⁻ z, ((2 : ℝ≥0∞)⁻¹) ^ n *
        wordSum n (G.indicator (fun _ => (1 : ℝ≥0∞))) z ∂μ) ≤
        ∫⁻ _z, ((2 : ℝ≥0∞)⁻¹) ^ n * (M * (2 * n + 1) : ℕ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hfree] with z hz
      rw [wordSum_indicator_eq_card]
      gcongr
      exact_mod_cast hitWords_card_le n M G hbounded z hz
    _ = ((2 : ℝ≥0∞)⁻¹) ^ n * (M * (2 * n + 1) : ℕ) := by simp

theorem graph_bound_tendsto_zero (M : ℕ) :
    Tendsto (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n * (M * (2 * n + 1) : ℕ))
      atTop (𝓝 0) := by
  have hlinear := tendsto_self_mul_const_pow_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hreal : Tendsto (fun n : ℕ =>
      ((M : ℝ) * (2 * (n : ℝ) + 1)) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (M : ℝ) *
        (2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ n))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((hlinear.const_mul 2).add hpow).const_mul (M : ℝ)
    exact h.congr' (Filter.Eventually.of_forall (fun n => by ring))
  have heq (n : ℕ) : ENNReal.ofReal
      (((M : ℝ) * (2 * (n : ℝ) + 1)) * (1 / 2 : ℝ) ^ n) =
      ((2 : ℝ≥0∞)⁻¹) ^ n * (M * (2 * n + 1) : ℕ) := by
    have hcast : (M : ℝ) * (2 * (n : ℝ) + 1) = ((M * (2 * n + 1) : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num)]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [hhalf]
    exact mul_comm _ _
  simpa only [heq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal

/-- Every measurable set with uniformly bounded offset fibers has zero mass
under literal raw stationarity and atomless projected level. -/
theorem stationary_bounded_fibers_null (μ : Measure RawState) [IsProbabilityMeasure μ]
    [NullSingletonClass (Measure.map (Prod.fst : RawState → Z2) μ)]
    (hμ : RawStationary μ) (M : ℕ) (G : Set RawState) (hG : MeasurableSet G)
    (hbounded : BoundedFibers M G) : μ G = 0 := by
  apply le_antisymm _ bot_le
  exact ge_of_tendsto (graph_bound_tendsto_zero M)
    (Filter.Eventually.of_forall (stationary_bounded_fibers_mass_le μ hμ M G hG hbounded))

/-- A graph has at most one offset at every level, independently of regularity. -/
theorem boundedFibers_functionGraph (f : Z2 → Z2) :
    BoundedFibers 1 {z : RawState | z.2 = f z.1} := by
  intro s t ht
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact (ht a ha).trans (ht b hb).symm

/-- In particular every measurable full graph has zero stationary mass.
Measurability is a target-set hypothesis, never a graph-null premise. -/
theorem stationary_functionGraph_null (μ : Measure RawState) [IsProbabilityMeasure μ]
    [NullSingletonClass (Measure.map (Prod.fst : RawState → Z2) μ)]
    (hμ : RawStationary μ) (f : Z2 → Z2)
    (hgraph : MeasurableSet {z : RawState | z.2 = f z.1}) :
    μ {z : RawState | z.2 = f z.1} = 0 :=
  stationary_bounded_fibers_null μ hμ 1 _ hgraph (boundedFibers_functionGraph f)

end
end Collatz.N04StationaryGraphNull
