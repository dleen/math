import Collatz.N04RandomSumTail

/-!
# Adapted random-sum composition from finite departure tests

The primitive law interface below concerns finite sums of conditional tests
at the actual departures. No final tail bound, IID law, or independent
departure count is included in that interface.
-/

namespace Collatz.N04RandomSumComposition

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

variable {Ω D : Type*} [MeasurableSpace Ω]

def stoppedSum (M : Ω → ℕ) (f : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (M ω), f i ω

def prefixSum (M : Ω → ℕ) (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (min (M ω) n), f i ω

theorem measurable_stoppedSum (M : Ω → ℕ) (f : ℕ → Ω → ℝ)
    (hM : Measurable M) (hf : ∀ i, Measurable (f i)) :
    Measurable (stoppedSum M f) := by
  have hp : Measurable (fun p : Ω × ℕ => ∑ i ∈ Finset.range p.2, f i p.1) :=
    measurable_from_prod_countable_left (fun n =>
      (show Measurable (fun x : Ω => ∑ i ∈ Finset.range n, f i x) from
        Finset.measurable_fun_sum _ (fun i _ => hf i)))
  exact hp.comp (measurable_id.prodMk hM)

omit [MeasurableSpace Ω] in
theorem stoppedSum_nonneg (M : Ω → ℕ) (f : ℕ → Ω → ℝ)
    (hf : ∀ i ω, 0 ≤ f i ω) (ω : Ω) : 0 ≤ stoppedSum M f ω :=
  Finset.sum_nonneg (fun i _ => hf i ω)

omit [MeasurableSpace Ω] in
theorem stoppedSum_bound (M : Ω → ℕ) (f : ℕ → Ω → ℝ) (C : ℝ)
    (hf : ∀ i ω, f i ω ≤ C) (ω : Ω) : stoppedSum M f ω ≤ C * (M ω : ℝ) := by
  calc
    stoppedSum M f ω ≤ ∑ _i ∈ Finset.range (M ω), C :=
      Finset.sum_le_sum (fun i _ => hf i ω)
    _ = C * (M ω : ℝ) := by simp [mul_comm]

theorem integrable_stoppedSum (μ : Measure Ω) (M : Ω → ℕ)
    (f : ℕ → Ω → ℝ) (C : ℝ) (hM : Measurable M)
    (hint : Integrable (fun ω => (M ω : ℝ)) μ)
    (hf : ∀ i, Measurable (f i)) (hnonneg : ∀ i ω, 0 ≤ f i ω)
    (hbound : ∀ i ω, f i ω ≤ C) : Integrable (stoppedSum M f) μ := by
  apply (hint.const_mul C).mono'
    (measurable_stoppedSum M f hM hf).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (stoppedSum_nonneg M f hnonneg ω)]
  exact stoppedSum_bound M f C hbound ω

/-- Finite M is used pointwise, and integrable M dominates the whole
random sum. Offsets and the count may depend on earlier excursions. -/
theorem stopped_mixture_limit (μ : Measure Ω) (M : Ω → ℕ)
    (f : ℝ → ℕ → Ω → ℝ) (c C : ℝ) (hM : Measurable M)
    (hint : Integrable (fun ω => (M ω : ℝ)) μ)
    (hmeas : ∀ t i, Measurable (f t i))
    (hnonneg : ∀ t i ω, 0 ≤ f t i ω) (hbound : ∀ t i ω, f t i ω ≤ C)
    (hlim : ∀ i ω, Tendsto (fun t => f t i ω) atTop (𝓝 c)) :
    Tendsto (fun t => ∫ ω, stoppedSum M (f t) ω ∂μ) atTop
      (𝓝 (c * ∫ ω, (M ω : ℝ) ∂μ)) := by
  have hd : ∀ᶠ t : ℝ in atTop, ∀ᵐ ω ∂μ,
      ‖stoppedSum M (f t) ω‖ ≤ C * (M ω : ℝ) := by
    exact Eventually.of_forall (fun t => ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (stoppedSum_nonneg M (f t) (hnonneg t) ω)]
      exact stoppedSum_bound M (f t) C (hbound t) ω))
  have hl : ∀ᵐ ω ∂μ, Tendsto (fun t => stoppedSum M (f t) ω) atTop
      (𝓝 (c * (M ω : ℝ))) := by
    apply ae_of_all
    intro ω
    simpa [stoppedSum, mul_comm] using tendsto_finsetSum (Finset.range (M ω))
      (fun i _ => hlim i ω)
  simpa only [integral_const_mul] using tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℝ)) (f := fun ω => c * (M ω : ℝ))
    (fun ω => C * (M ω : ℝ))
    (Eventually.of_forall (fun t =>
      (measurable_stoppedSum M (f t) hM (hmeas t)).aestronglyMeasurable))
    hd (hint.const_mul C) hl

def activeLong (M : Ω → ℕ) (R : ℕ → Ω → ℝ) (i : ℕ) (t : ℝ) : Set Ω :=
  {ω | i < M ω ∧ t < R i ω}

def gatedLong (M : Ω → ℕ) (R B : ℕ → Ω → ℝ) (i : ℕ) (t : ℝ) : Set Ω :=
  {ω | i < M ω ∧ B i ω ≤ t ∧ t < R i ω}

def earlierLong (R : ℕ → Ω → ℝ) (j : ℕ) (t : ℝ) (ω : Ω) : Prop :=
  ∃ i < j, t < R i ω

instance earlierLongDecidable (R : ℕ → Ω → ℝ) (j : ℕ) (t : ℝ) (ω : Ω) :
    Decidable (earlierLong R j t ω) := Classical.propDecidable _

def laterLong (M : Ω → ℕ) (R : ℕ → Ω → ℝ) (j : ℕ) (t : ℝ) : Set Ω :=
  {ω | j < M ω ∧ earlierLong R j t ω ∧ t < R j ω}

def tailMass (M : Ω → ℕ) (d : ℕ → Ω → D) (φ : ℝ → D → ℝ) (t : ℝ) : Ω → ℝ :=
  stoppedSum M (fun i ω => φ t (d i ω))

def gateMass (M : Ω → ℕ) (d : ℕ → Ω → D) (B : ℕ → Ω → ℝ)
    (φ : ℝ → D → ℝ) (t : ℝ) : Ω → ℝ :=
  stoppedSum M (fun i ω => if B i ω ≤ t then φ t (d i ω) else 0)

def earlierMass (M : Ω → ℕ) (d : ℕ → Ω → D) (R : ℕ → Ω → ℝ)
    (φ : ℝ → D → ℝ) (t : ℝ) : Ω → ℝ :=
  stoppedSum M (fun j ω => if earlierLong R j t ω then φ t (d j ω) else 0)

def smallReward (R : ℕ → Ω → ℝ) (t : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if R i ω ≤ t then R i ω else 0

/-- The three pre-departure tests used by the assembly. This history is
allowed to contain the entire offset process, not just excursion lengths. -/
structure PredictableDepartureTests (M : Ω → ℕ) (R B : ℕ → Ω → ℝ) where
  history : ℕ → MeasurableSpace Ω
  history_le : ∀ i, history i ≤ ‹MeasurableSpace Ω›
  active : ∀ i, MeasurableSet[history i] {ω | i < M ω}
  gatedPast : ∀ i t, MeasurableSet[history i] {ω | i < M ω ∧ B i ω ≤ t}
  earlierPast : ∀ j t, MeasurableSet[history j]
    {ω | j < M ω ∧ earlierLong R j t ω}

/-- Genuine source primitive behind the finite test identities. Its event
is selected before departure i; it does not condition on future survival. -/
structure DepartureKernelLaw [MeasurableSpace D] (μ : Measure Ω) (M : Ω → ℕ)
    (R B : ℕ → Ω → ℝ) (d : ℕ → Ω → D) (φ : ℝ → D → ℝ) (C : ℝ) where
  predictable : PredictableDepartureTests M R B
  offsetPast : ∀ i, @Measurable Ω D (predictable.history i) ‹MeasurableSpace D› (d i)
  tail : ∀ i H, MeasurableSet[predictable.history i] H → H ⊆ {ω | i < M ω} →
    ∀ t, 0 < t → μ.real (H ∩ {ω | t < R i ω}) = ∫ ω in H, φ t (d i ω) ∂μ
  truncated : ∀ i H, MeasurableSet[predictable.history i] H → H ⊆ {ω | i < M ω} →
    ∀ t, 0 < t → (∫ ω in H, smallReward R t i ω ∂μ) ≤
      2 * C * Real.sqrt t * μ.real H

/-- Finite test identities supplied by the actual stopped-state law.
`marked` conditions at j, after every i<j has already finished. `small`
is the genuine finite conditional truncated-reward estimate. -/
structure FiniteDepartureLaw (μ : Measure Ω) (M : Ω → ℕ)
    (R B : ℕ → Ω → ℝ) (d : ℕ → Ω → D) (φ : ℝ → D → ℝ) (C : ℝ) : Prop where
  big : ∀ n t, 0 < t →
    (∑ i ∈ Finset.range n, μ.real (activeLong M R i t)) =
      ∫ ω, prefixSum M (fun i ω => φ t (d i ω)) n ω ∂μ
  gated : ∀ n t, 0 < t →
    (∑ i ∈ Finset.range n, μ.real (gatedLong M R B i t)) =
      ∫ ω, prefixSum M (fun i ω => if B i ω ≤ t then φ t (d i ω) else 0) n ω ∂μ
  marked : ∀ n t, 0 < t →
    (∑ j ∈ Finset.range n, μ.real (laterLong M R j t)) =
      ∫ ω, prefixSum M (fun j ω =>
        if earlierLong R j t ω then φ t (d j ω) else 0) n ω ∂μ
  small : ∀ n t, 0 < t →
    (∫ ω, prefixSum M (smallReward R t) n ω ∂μ) ≤
      2 * C * Real.sqrt t * ∫ ω, ((min (M ω) n : ℕ) : ℝ) ∂μ

/-- Extend finite prefix probability bounds through monotone unions. -/
theorem union_le_of_prefix (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ℕ → Set Ω) (a : ℝ)
    (h : ∀ n, μ.real (⋃ i ∈ Finset.range n, E i) ≤ a) :
    μ.real (⋃ i, E i) ≤ a := by
  have hm : Monotone (fun n => ⋃ i ∈ Finset.range n, E i) := by
    intro n m hnm ω hω
    simp only [Set.mem_iUnion] at hω ⊢
    obtain ⟨i, hi, hω⟩ := hω
    exact ⟨i, Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hnm), hω⟩
  have heq : (⋃ n, ⋃ i ∈ Finset.range n, E i) = ⋃ i, E i := by
    ext ω
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, i, _, hω⟩
      exact ⟨i, hω⟩
    · rintro ⟨i, hω⟩
      exact ⟨i + 1, i, Finset.mem_range.2 (Nat.lt_succ_self i), hω⟩
  have ht := (ENNReal.tendsto_toReal (show μ (⋃ i, E i) ≠ ⊤ by finiteness)).comp
    (by simpa only [heq] using tendsto_measure_iUnion_atTop (μ := μ) hm)
  exact le_of_tendsto ht (Eventually.of_forall h)

omit [MeasurableSpace Ω] in
theorem prefixSum_le_stoppedSum (M : Ω → ℕ) (f : ℕ → Ω → ℝ)
    (hf : ∀ i ω, 0 ≤ f i ω) (n : ℕ) (ω : Ω) :
    prefixSum M f n ω ≤ stoppedSum M f ω := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (min_le_left _ _))
  intro i _ _
  exact hf i ω

omit [MeasurableSpace Ω] in
theorem prefixSum_tendsto (M : Ω → ℕ) (f : ℕ → Ω → ℝ) (ω : Ω) :
    Tendsto (fun n => prefixSum M f n ω) atTop (𝓝 (stoppedSum M f ω)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (M ω)] with n hn
  simp [prefixSum, stoppedSum, min_eq_left hn]

theorem integrable_minCount (μ : Measure Ω) (M : Ω → ℕ) (n : ℕ)
    (hM : Measurable M) (hint : Integrable (fun ω => (M ω : ℝ)) μ) :
    Integrable (fun ω => ((min (M ω) n : ℕ) : ℝ)) μ := by
  have hm : Measurable (fun ω => ((min (M ω) n : ℕ) : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (hM.min measurable_const)
  apply hint.mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast min_le_left (M ω) n

theorem integrable_prefixSum (μ : Measure Ω) (M : Ω → ℕ)
    (f : ℕ → Ω → ℝ) (C : ℝ) (n : ℕ) (hM : Measurable M)
    (hint : Integrable (fun ω => (M ω : ℝ)) μ)
    (hf : ∀ i, Measurable (f i)) (hnonneg : ∀ i ω, 0 ≤ f i ω)
    (hbound : ∀ i ω, f i ω ≤ C) : Integrable (prefixSum M f n) μ :=
  integrable_stoppedSum μ (fun ω => min (M ω) n) f C
    (hM.min measurable_const) (integrable_minCount μ M n hM hint) hf hnonneg hbound

theorem integral_prefixSum_tendsto (μ : Measure Ω) (M : Ω → ℕ)
    (f : ℕ → Ω → ℝ) (C : ℝ) (hM : Measurable M)
    (hint : Integrable (fun ω => (M ω : ℝ)) μ)
    (hf : ∀ i, Measurable (f i)) (hnonneg : ∀ i ω, 0 ≤ f i ω)
    (hbound : ∀ i ω, f i ω ≤ C) :
    Tendsto (fun n => ∫ ω, prefixSum M f n ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedSum M f ω ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun ω => C * (M ω : ℝ))
  · intro n
    exact (measurable_stoppedSum (fun ω => min (M ω) n) f
      (hM.min measurable_const) hf).aestronglyMeasurable
  · exact hint.const_mul C
  · intro n
    apply ae_of_all
    intro ω
    have hp := stoppedSum_nonneg (fun ω => min (M ω) n) f hnonneg ω
    change 0 ≤ prefixSum M f n ω at hp
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact (prefixSum_le_stoppedSum M f hnonneg n ω).trans
      (stoppedSum_bound M f C hbound ω)
  · exact ae_of_all _ (prefixSum_tendsto M f)

theorem minCount_integral_tendsto (μ : Measure Ω) (M : Ω → ℕ)
    (hM : Measurable M) (hint : Integrable (fun ω => (M ω : ℝ)) μ) :
    Tendsto (fun n => ∫ ω, ((min (M ω) n : ℕ) : ℝ) ∂μ) atTop
      (𝓝 (∫ ω, (M ω : ℝ) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun ω => (M ω : ℝ))
  · intro n
    exact ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (hM.min measurable_const)).aestronglyMeasurable
  · exact hint
  · intro n
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast min_le_left (M ω) n
  · apply ae_of_all
    intro ω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (M ω)] with n hn
    simp [min_eq_left hn]

omit [MeasurableSpace Ω] in
theorem gated_disjoint (M : Ω → ℕ) (R B : ℕ → Ω → ℝ)
    (hB : ∀ i ω, 0 ≤ B i ω)
    (hchron : ∀ i j ω, i < j → j < M ω → B i ω + R i ω ≤ B j ω)
    (t : ℝ) : _root_.Pairwise (fun i j => Disjoint (gatedLong M R B i t) (gatedLong M R B j t)) := by
  intro i j hij
  apply Set.disjoint_left.2
  intro ω hi hj
  change i < M ω ∧ B i ω ≤ t ∧ t < R i ω at hi
  change j < M ω ∧ B j ω ≤ t ∧ t < R j ω at hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := hchron i j ω hlt hj.1
    linarith [hB i ω]
  · have h := hchron j i ω hgt hi.1
    linarith [hB j ω]

omit [MeasurableSpace Ω] in
theorem gated_subset_total (M : Ω → ℕ) (R B : ℕ → Ω → ℝ)
    (A coast : Ω → ℝ) (hR : ∀ i ω, 0 ≤ R i ω) (hcoast : ∀ ω, 0 ≤ coast ω)
    (hA : ∀ ω, A ω = stoppedSum M R ω + coast ω) (i : ℕ) (t : ℝ) :
    gatedLong M R B i t ⊆ {ω | t < A ω} := by
  intro ω hω
  change i < M ω ∧ B i ω ≤ t ∧ t < R i ω at hω
  change t < A ω
  have h := N04RandomSumTail.excursion_le_sum M R hR ω hω.1
  change R i ω ≤ stoppedSum M R ω at h
  rw [hA ω]
  linarith [hcoast ω]

/-- Exact gated finite laws yield the full lower probability bound,
paying finite-prefix truncation by dominated convergence in M. -/
theorem gated_probability_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : Ω → ℕ) (R B : ℕ → Ω → ℝ) (d : ℕ → Ω → D)
    (A coast : Ω → ℝ) (φ : ℝ → D → ℝ) (C : ℝ)
    (hLaw : FiniteDepartureLaw μ M R B d φ C)
    (hM : Measurable M) (hMi : Integrable (fun ω => (M ω : ℝ)) μ)
    (hφm : ∀ t i, Measurable (fun ω => φ t (d i ω)))
    (hφ0 : ∀ t x, 0 ≤ φ t x) (hR : ∀ i ω, 0 ≤ R i ω)
    (hcoast : ∀ ω, 0 ≤ coast ω) (hA : ∀ ω, A ω = stoppedSum M R ω + coast ω)
    (hB : ∀ i ω, 0 ≤ B i ω)
    (hchron : ∀ i j ω, i < j → j < M ω → B i ω + R i ω ≤ B j ω)
    (hgateMeas : ∀ i t, MeasurableSet (gatedLong M R B i t))
    (hBm : ∀ i, Measurable (B i)) {t p : ℝ} (ht : 0 < t)
    (hp : 0 ≤ p) (hbound : ∀ x, φ t x ≤ p) :
    (∫ ω, gateMass M d B φ t ω ∂μ) ≤ μ.real {ω | t < A ω} := by
  let f : ℕ → Ω → ℝ := fun i ω => if B i ω ≤ t then φ t (d i ω) else 0
  have hf : ∀ i, Measurable (f i) := fun i =>
    Measurable.ite (measurableSet_le (hBm i) measurable_const) (hφm t i) measurable_const
  have hf0 : ∀ i ω, 0 ≤ f i ω := by
    intro i ω
    dsimp [f]
    split_ifs
    · exact hφ0 t _
    · exact le_rfl
  have hfp : ∀ i ω, f i ω ≤ p := by
    intro i ω
    dsimp [f]
    split_ifs
    · exact hbound _
    · exact hp
  have hlim := integral_prefixSum_tendsto μ M f p hM hMi hf hf0 hfp
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  have hd := gated_disjoint M R B hB hchron t
  have hu := measureReal_biUnion_finset (μ := μ) (s := Finset.range n)
    (fun i _ j _ hij => hd hij) (fun i _ => hgateMeas i t)
  have hsub : (⋃ i ∈ Finset.range n, gatedLong M R B i t) ⊆ {ω | t < A ω} := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    obtain ⟨i, _, hi⟩ := hω
    exact gated_subset_total M R B A coast hR hcoast hA i t hi
  rw [← hLaw.gated n t ht, ← hu]
  exact measureReal_mono (μ := μ) hsub

/-- Both unrestricted and deadline-gated departure mixtures converge to
the same coefficient times E[M]. -/
theorem sqrt_gateMass_limit (μ : Measure Ω) (M : Ω → ℕ)
    (d : ℕ → Ω → D) (B : ℕ → Ω → ℝ) (φ : ℝ → D → ℝ) (c C : ℝ)
    (hC : 0 ≤ C) (hM : Measurable M) (hint : Integrable (fun ω => (M ω : ℝ)) μ)
    (hφm : ∀ t i, Measurable (fun ω => φ t (d i ω))) (hBm : ∀ i, Measurable (B i))
    (hφ0 : ∀ t x, 0 ≤ Real.sqrt t * φ t x)
    (hbound : ∀ t x, Real.sqrt t * φ t x ≤ C)
    (hlim : ∀ x, Tendsto (fun t => Real.sqrt t * φ t x) atTop (𝓝 c)) :
    Tendsto (fun t => Real.sqrt t * ∫ ω, gateMass M d B φ t ω ∂μ) atTop
      (𝓝 (c * ∫ ω, (M ω : ℝ) ∂μ)) := by
  let f : ℝ → ℕ → Ω → ℝ := fun t i ω =>
    if B i ω ≤ t then Real.sqrt t * φ t (d i ω) else 0
  have hm : ∀ t i, Measurable (f t i) := fun t i =>
    Measurable.ite (measurableSet_le (hBm i) measurable_const)
      (measurable_const.mul (hφm t i)) measurable_const
  have h0 : ∀ t i ω, 0 ≤ f t i ω := by
    intro t i ω
    dsimp [f]
    split_ifs
    · exact hφ0 t _
    · exact le_rfl
  have hb : ∀ t i ω, f t i ω ≤ C := by
    intro t i ω
    dsimp [f]
    split_ifs
    · exact hbound t _
    · exact hC
  have hl : ∀ i ω, Tendsto (fun t => f t i ω) atTop (𝓝 c) := by
    intro i ω
    apply (hlim (d i ω)).congr'
    filter_upwards [eventually_ge_atTop (B i ω)] with t ht
    simp [f, ht]
  have h := stopped_mixture_limit μ M f c C hM hint hm h0 hb hl
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    simp only [stoppedSum, gateMass, f, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp)

theorem sqrt_tailMass_limit (μ : Measure Ω) (M : Ω → ℕ)
    (d : ℕ → Ω → D) (φ : ℝ → D → ℝ) (c C : ℝ)
    (hM : Measurable M) (hint : Integrable (fun ω => (M ω : ℝ)) μ)
    (hφm : ∀ t i, Measurable (fun ω => φ t (d i ω)))
    (hφ0 : ∀ t x, 0 ≤ Real.sqrt t * φ t x)
    (hbound : ∀ t x, Real.sqrt t * φ t x ≤ C)
    (hlim : ∀ x, Tendsto (fun t => Real.sqrt t * φ t x) atTop (𝓝 c)) :
    Tendsto (fun t => Real.sqrt t * ∫ ω, tailMass M d φ t ω ∂μ) atTop
      (𝓝 (c * ∫ ω, (M ω : ℝ) ∂μ)) := by
  have h := stopped_mixture_limit μ M (fun t i ω => Real.sqrt t * φ t (d i ω))
    c C hM hint (fun t i => measurable_const.mul (hφm t i))
    (fun t i ω => hφ0 t (d i ω)) (fun t i ω => hbound t (d i ω))
    (fun i ω => hlim (d i ω))
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun ω => by simp only [stoppedSum, tailMass, Finset.mul_sum]))

theorem measurable_earlierLong (R : ℕ → Ω → ℝ) (hR : ∀ i, Measurable (R i))
    (j : ℕ) (t : ℝ) : MeasurableSet {ω | earlierLong R j t ω} := by
  have heq : {ω | earlierLong R j t ω} =
      ⋃ i ∈ Finset.range j, {ω | t < R i ω} := by
    ext ω
    simp [earlierLong, Finset.mem_range]
  rw [heq]
  exact Finset.measurableSet_biUnion _ (fun i _ =>
    measurableSet_lt measurable_const (hR i))

omit [MeasurableSpace Ω] in
theorem earlierMass_bound (M : Ω → ℕ) (R : ℕ → Ω → ℝ) (d : ℕ → Ω → D)
    (φ : ℝ → D → ℝ) {t p : ℝ} (hp : 0 ≤ p) (hbound : ∀ x, φ t x ≤ p)
    (ω : Ω) : earlierMass M d R φ t ω ≤ p * N04RandomSumTail.markedSquare M R t ω := by
  classical
  have hpoint j : (if earlierLong R j t ω then φ t (d j ω) else 0) ≤
      p * (((Finset.range j).filter (fun i => t < R i ω)).card : ℝ) := by
    by_cases hj : earlierLong R j t ω
    · obtain ⟨i, hi, hlong⟩ := hj
      have hc : 1 ≤ ((Finset.range j).filter (fun i => t < R i ω)).card := by
        exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hlong⟩⟩
      have hc' : (1 : ℝ) ≤ ((Finset.range j).filter (fun i => t < R i ω)).card := by
        exact_mod_cast hc
      rw [ite_eq_left (show earlierLong R j t ω from ⟨i, hi, hlong⟩)]
      exact (hbound _).trans (by nlinarith)
    · rw [ite_eq_right hj]
      positivity
  calc
    earlierMass M d R φ t ω ≤ ∑ j ∈ Finset.range (M ω),
        p * (((Finset.range j).filter (fun i => t < R i ω)).card : ℝ) :=
      show stoppedSum M (fun j ω => if earlierLong R j t ω then φ t (d j ω) else 0) ω ≤
        ∑ j ∈ Finset.range (M ω), p * (((Finset.range j).filter (fun i => t < R i ω)).card : ℝ)
        from Finset.sum_le_sum (fun j _ => hpoint j)
    _ = p * (∑ j ∈ Finset.range (M ω),
        ((Finset.range j).filter (fun i => t < R i ω)).card : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ p * N04RandomSumTail.markedSquare M R t ω :=
      mul_le_mul_of_nonneg_left (N04RandomSumTail.later_pair_mark_bound M R t ω) hp

omit [MeasurableSpace Ω] in
theorem markedSquare_bound (M : Ω → ℕ) (R : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    N04RandomSumTail.markedSquare M R t ω ≤ (M ω : ℝ) ^ 2 := by
  dsimp [N04RandomSumTail.markedSquare]
  split_ifs
  · exact le_rfl
  · positivity

/-- Conditional tests at the later departure give the complete pair
payment. The previous mark is retained inside the same history. -/
theorem pair_probability_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : Ω → ℕ) (R B : ℕ → Ω → ℝ) (d : ℕ → Ω → D)
    (φ : ℝ → D → ℝ) (C : ℝ) (hLaw : FiniteDepartureLaw μ M R B d φ C)
    (hM : Measurable M) (hM2 : Integrable (fun ω => (M ω : ℝ) ^ 2) μ)
    (hRm : ∀ i, Measurable (R i))
    (hφm : ∀ t i, Measurable (fun ω => φ t (d i ω)))
    (hφ0 : ∀ t x, 0 ≤ φ t x)
    (hmarkedMeas : ∀ t, AEStronglyMeasurable (N04RandomSumTail.markedSquare M R t) μ)
    {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (hbound : ∀ x, φ t x ≤ p) :
    μ.real (⋃ j, laterLong M R j t) ≤ p * ∫ ω, N04RandomSumTail.markedSquare M R t ω ∂μ := by
  let f : ℕ → Ω → ℝ := fun j ω => if earlierLong R j t ω then φ t (d j ω) else 0
  have hf : ∀ j, Measurable (f j) := fun j =>
    Measurable.ite (measurable_earlierLong R hRm j t) (hφm t j) measurable_const
  have hf0 : ∀ j ω, 0 ≤ f j ω := by
    intro j ω
    dsimp [f]
    split_ifs
    · exact hφ0 t _
    · exact le_rfl
  have hfull : Integrable (earlierMass M d R φ t) μ := by
    apply (hM2.const_mul p).mono'
      (measurable_stoppedSum M f hM hf).aestronglyMeasurable
    apply ae_of_all
    intro ω
    change ‖stoppedSum M f ω‖ ≤ p * (M ω : ℝ) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (stoppedSum_nonneg M f hf0 ω)]
    exact (earlierMass_bound M R d φ hp hbound ω).trans
      (mul_le_mul_of_nonneg_left (markedSquare_bound M R t ω) hp)
  have hmark : Integrable (N04RandomSumTail.markedSquare M R t) μ := by
    apply hM2.mono' (hmarkedMeas t)
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs]
    dsimp [N04RandomSumTail.markedSquare]
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]
    · simpa only [abs_zero] using sq_nonneg (M ω : ℝ)
  apply union_le_of_prefix
  intro n
  have hpre : Integrable (prefixSum M f n) μ := by
    apply (hM2.const_mul p).mono'
      (measurable_stoppedSum (fun ω => min (M ω) n) f
        (hM.min measurable_const) hf).aestronglyMeasurable
    apply ae_of_all
    intro ω
    change ‖stoppedSum (fun ω => min (M ω) n) f ω‖ ≤ p * (M ω : ℝ) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg
      (stoppedSum_nonneg (fun ω => min (M ω) n) f hf0 ω)]
    exact ((prefixSum_le_stoppedSum M f hf0 n ω).trans
      (earlierMass_bound M R d φ hp hbound ω)).trans
      (mul_le_mul_of_nonneg_left (markedSquare_bound M R t ω) hp)
  calc
    μ.real (⋃ j ∈ Finset.range n, laterLong M R j t) ≤
        ∑ j ∈ Finset.range n, μ.real (laterLong M R j t) :=
      measureReal_biUnion_finset_le _ _
    _ = ∫ ω, prefixSum M f n ω ∂μ := hLaw.marked n t ht
    _ ≤ ∫ ω, earlierMass M d R φ t ω ∂μ :=
      integral_mono hpre hfull (prefixSum_le_stoppedSum M f hf0 n)
    _ ≤ ∫ ω, p * N04RandomSumTail.markedSquare M R t ω ∂μ :=
      integral_mono hfull (hmark.const_mul p) (earlierMass_bound M R d φ hp hbound)
    _ = _ := integral_const_mul _ _

/-- The finite conditional truncated-reward estimates pass to all actual
departures by integrable M; no finite mean of the untruncated R is used. -/
theorem small_reward_expectation_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : Ω → ℕ) (R B : ℕ → Ω → ℝ) (d : ℕ → Ω → D)
    (φ : ℝ → D → ℝ) (C : ℝ) (hLaw : FiniteDepartureLaw μ M R B d φ C)
    (hM : Measurable M) (hMi : Integrable (fun ω => (M ω : ℝ)) μ)
    (hRm : ∀ i, Measurable (R i)) (hR0 : ∀ i ω, 0 ≤ R i ω)
    {t : ℝ} (ht : 0 < t) :
    (∫ ω, stoppedSum M (smallReward R t) ω ∂μ) ≤
      2 * C * Real.sqrt t * ∫ ω, (M ω : ℝ) ∂μ := by
  have hf : ∀ i, Measurable (smallReward R t i) := fun i =>
    Measurable.ite (measurableSet_le (hRm i) measurable_const) (hRm i) measurable_const
  have h0 : ∀ i ω, 0 ≤ smallReward R t i ω := by
    intro i ω
    dsimp [smallReward]
    split_ifs
    · exact hR0 i ω
    · exact le_rfl
  have hb : ∀ i ω, smallReward R t i ω ≤ t := by
    intro i ω
    dsimp [smallReward]
    split_ifs with h
    · exact h
    · exact ht.le
  exact le_of_tendsto_of_tendsto
    (integral_prefixSum_tendsto μ M _ t hM hMi hf h0 hb)
    ((minCount_integral_tendsto μ M hM hMi).const_mul (2 * C * Real.sqrt t))
    (Eventually.of_forall (fun n => hLaw.small n t ht))

omit [MeasurableSpace Ω] in
theorem total_clock_cover (M : Ω → ℕ) (R : ℕ → Ω → ℝ) (A coast : Ω → ℝ)
    (hA : ∀ ω, A ω = stoppedSum M R ω + coast ω) {ε t : ℝ}
    (_hε : 0 < ε) (hε1 : ε < 1) (ht : 0 < t) :
    {ω | t < A ω} ⊆
      (⋃ i, activeLong M R i ((1 - ε) ^ 2 * t)) ∪
      ((⋃ j, laterLong M R j (ε ^ 4 * ((1 - ε) * t))) ∪
      ({ω | ε * ((1 - ε) * t) <
        stoppedSum M (smallReward R (ε ^ 4 * ((1 - ε) * t))) ω} ∪
      {ω | ε * t < coast ω})) := by
  intro ω hω
  change t < A ω at hω
  by_cases hc : ε * t < coast ω
  · exact Or.inr (Or.inr (Or.inr hc))
  have hsum : (1 - ε) * t < stoppedSum M R ω := by
    rw [hA ω] at hω
    linarith [le_of_not_gt hc]
  have hdebit : 0 ≤ (1 - ε) * ((1 - ε) * t) := by positivity
  have h := N04RandomSumTail.one_big_jump_cover (Finset.range (M ω))
    (fun i => R i ω) ε ((1 - ε) * t) (ε ^ 4 * ((1 - ε) * t)) hdebit hsum
  rcases h with hbig | hpair | hsmall
  · obtain ⟨i, hi, hbig⟩ := hbig
    apply Or.inl
    exact mem_iUnion.2 ⟨i, Finset.mem_range.1 hi, by nlinarith only [hbig]⟩
  · obtain ⟨i, _, j, hj, hij, hi, hjlong⟩ := hpair
    apply Or.inr
    apply Or.inl
    exact mem_iUnion.2 ⟨j, Finset.mem_range.1 hj, ⟨i, hij, hi⟩, hjlong⟩
  · exact Or.inr (Or.inr (Or.inl hsmall))

/-- Source requirements for the full adapted composition. The only
asymptotic input is the ONE-excursion law; all random-sum premises are
finite conditional tests, chronological identities, or moment bounds. -/
structure AssemblyPremises (μ : Measure Ω) (M : Ω → ℕ) (R B : ℕ → Ω → ℝ)
    (d : ℕ → Ω → D) (A coast : Ω → ℝ) (φ : ℝ → D → ℝ) (c C : ℝ) : Prop where
  law : FiniteDepartureLaw μ M R B d φ C
  measurableCount : Measurable M
  meanCount : Integrable (fun ω => (M ω : ℝ)) μ
  secondCount : Integrable (fun ω => (M ω : ℝ) ^ 2) μ
  measurableExcursion : ∀ i, Measurable (R i)
  measurableDeadline : ∀ i, Measurable (B i)
  measurableTail : ∀ t i, Measurable (fun ω => φ t (d i ω))
  measurableMark : ∀ t, AEStronglyMeasurable (N04RandomSumTail.markedSquare M R t) μ
  excursionNonneg : ∀ i ω, 0 ≤ R i ω
  deadlineNonneg : ∀ i ω, 0 ≤ B i ω
  chronology : ∀ i j ω, i < j → j < M ω → B i ω + R i ω ≤ B j ω
  coastNonneg : ∀ ω, 0 ≤ coast ω
  meanCoast : Integrable coast μ
  totalClock : ∀ ω, A ω = stoppedSum M R ω + coast ω
  constantNonneg : 0 ≤ C
  tailNonneg : ∀ t x, 0 ≤ φ t x
  tailBound : ∀ t x, Real.sqrt t * φ t x ≤ C
  excursionLimit : ∀ x, Tendsto (fun t => Real.sqrt t * φ t x) atTop (𝓝 c)

theorem tail_bound_div {φ : ℝ → D → ℝ} {C t : ℝ} (ht : 0 < t)
    (hb : ∀ x, Real.sqrt t * φ t x ≤ C) (x : D) :
    φ t x ≤ C / Real.sqrt t := by
  apply (le_div_iff₀ (Real.sqrt_pos.2 ht)).2
  simpa only [mul_comm] using hb x

/-- Exact finite laws and prefix union bounds suffice for the largest
excursion. No random-sum asymptotic is assumed. -/
theorem large_probability_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : Ω → ℕ) (R B : ℕ → Ω → ℝ) (d : ℕ → Ω → D)
    (φ : ℝ → D → ℝ) (C : ℝ) (hLaw : FiniteDepartureLaw μ M R B d φ C)
    (hM : Measurable M) (hMi : Integrable (fun ω => (M ω : ℝ)) μ)
    (hφm : ∀ t i, Measurable (fun ω => φ t (d i ω)))
    (hφ0 : ∀ t x, 0 ≤ φ t x) {t p : ℝ} (ht : 0 < t)
    (hp : ∀ x, φ t x ≤ p) :
    μ.real (⋃ i, activeLong M R i t) ≤ ∫ ω, tailMass M d φ t ω ∂μ := by
  apply union_le_of_prefix
  intro n
  have hfull := integrable_stoppedSum μ M (fun i ω => φ t (d i ω)) p hM hMi
    (hφm t) (fun i ω => hφ0 t (d i ω)) (fun i ω => hp (d i ω))
  have hpre := integrable_prefixSum μ M (fun i ω => φ t (d i ω)) p n
    hM hMi (hφm t) (fun i ω => hφ0 t (d i ω)) (fun i ω => hp (d i ω))
  calc
    μ.real (⋃ i ∈ Finset.range n, activeLong M R i t) ≤
        ∑ i ∈ Finset.range n, μ.real (activeLong M R i t) :=
      measureReal_biUnion_finset_le _ _
    _ = _ := hLaw.big n t ht
    _ ≤ ∫ ω, tailMass M d φ t ω ∂μ := by
      exact integral_mono hpre hfull (prefixSum_le_stoppedSum M _
        (fun i ω => hφ0 t (d i ω)) n)

theorem total_probability_upper (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : Ω → ℕ) (R B : ℕ → Ω → ℝ) (d : ℕ → Ω → D)
    (A coast : Ω → ℝ) (φ : ℝ → D → ℝ) (c C : ℝ)
    (h : AssemblyPremises μ M R B d A coast φ c C)
    {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (ht : 0 < t) :
    μ.real {ω | t < A ω} ≤
      (∫ ω, tailMass M d φ ((1 - ε) ^ 2 * t) ω ∂μ) +
      C / Real.sqrt (ε ^ 4 * ((1 - ε) * t)) *
        (∫ ω, N04RandomSumTail.markedSquare M R (ε ^ 4 * ((1 - ε) * t)) ω ∂μ) +
      (2 * C * Real.sqrt (ε ^ 4 * ((1 - ε) * t)) *
        (∫ ω, (M ω : ℝ) ∂μ)) / (ε * ((1 - ε) * t)) +
      μ.real {ω | ε * t < coast ω} := by
  have ha : 0 < (1 - ε) ^ 2 * t := by positivity
  have hx : 0 < ε ^ 4 * ((1 - ε) * t) := by positivity
  have hz : 0 < ε * ((1 - ε) * t) := by positivity
  have hlarge := large_probability_le μ M R B d φ C h.law h.measurableCount h.meanCount
    h.measurableTail h.tailNonneg ha (fun x => tail_bound_div ha (h.tailBound _) x)
  have hpair := pair_probability_le μ M R B d φ C h.law h.measurableCount h.secondCount
    h.measurableExcursion h.measurableTail h.tailNonneg h.measurableMark hx
    (div_nonneg h.constantNonneg (Real.sqrt_nonneg _))
    (fun x => tail_bound_div hx (h.tailBound _) x)
  have hsmall0 : ∀ i ω, 0 ≤ smallReward R (ε ^ 4 * ((1 - ε) * t)) i ω := by
    intro i ω
    dsimp [smallReward]
    split_ifs
    · exact h.excursionNonneg i ω
    · exact le_rfl
  have hsmallb : ∀ i ω, smallReward R (ε ^ 4 * ((1 - ε) * t)) i ω ≤
      ε ^ 4 * ((1 - ε) * t) := by
    intro i ω
    dsimp [smallReward]
    split_ifs with hh
    · exact hh
    · exact hx.le
  have hsmallm : ∀ i, Measurable (smallReward R (ε ^ 4 * ((1 - ε) * t)) i) := fun i =>
    Measurable.ite (measurableSet_le (h.measurableExcursion i) measurable_const)
      (h.measurableExcursion i) measurable_const
  have hsmalli := integrable_stoppedSum μ M _ _ h.measurableCount h.meanCount
    hsmallm hsmall0 hsmallb
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (stoppedSum_nonneg M _ hsmall0)) hsmalli (ε * ((1 - ε) * t))
  have hs := small_reward_expectation_le μ M R B d φ C h.law h.measurableCount
    h.meanCount h.measurableExcursion h.excursionNonneg hx
  have hsmall : μ.real {ω | ε * ((1 - ε) * t) <
      stoppedSum M (smallReward R (ε ^ 4 * ((1 - ε) * t))) ω} ≤
      (2 * C * Real.sqrt (ε ^ 4 * ((1 - ε) * t)) *
        (∫ ω, (M ω : ℝ) ∂μ)) / (ε * ((1 - ε) * t)) := by
    apply (le_div_iff₀ hz).2
    have hsub : {ω | ε * ((1 - ε) * t) <
        stoppedSum M (smallReward R (ε ^ 4 * ((1 - ε) * t))) ω} ⊆
        {ω | ε * ((1 - ε) * t) ≤
        stoppedSum M (smallReward R (ε ^ 4 * ((1 - ε) * t))) ω} := by
      intro ω hh
      change ε * ((1 - ε) * t) <
        stoppedSum M (smallReward R (ε ^ 4 * ((1 - ε) * t))) ω at hh
      exact hh.le
    have hb := ((mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) hz.le).trans hm).trans hs
    simpa only [mul_comm] using hb
  have hu := (measureReal_mono (μ := μ) (total_clock_cover M R A coast h.totalClock hε hε1 ht)).trans
    (measureReal_union_le (μ := μ) _ _)
  have hu2 := measureReal_union_le (μ := μ)
    (⋃ j, laterLong M R j (ε ^ 4 * ((1 - ε) * t)))
    ({ω | ε * ((1 - ε) * t) <
      stoppedSum M (smallReward R (ε ^ 4 * ((1 - ε) * t))) ω} ∪ {ω | ε * t < coast ω})
  have hu3 := measureReal_union_le (μ := μ)
    {ω | ε * ((1 - ε) * t) <
      stoppedSum M (smallReward R (ε ^ 4 * ((1 - ε) * t))) ω} {ω | ε * t < coast ω}
  linarith

theorem sqrt_deadline_ratio {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Real.sqrt t * (1 / Real.sqrt (a * t)) = 1 / Real.sqrt a := by
  rw [Real.sqrt_mul ha.le]
  field_simp [ne_of_gt (Real.sqrt_pos.2 ha), ne_of_gt (Real.sqrt_pos.2 ht)]

theorem multiplied_tail_limit (p : ℝ → ℝ) (L : ℝ)
    (hp : Tendsto (fun t => Real.sqrt t * p t) atTop (𝓝 L))
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => Real.sqrt t * p (a * t)) atTop (𝓝 (L / Real.sqrt a)) := by
  have h := N04WalkTail.scaled_tail_limit p L hp (one_div_pos.2 ha)
  have hc : Real.sqrt (1 / a) * L = L / Real.sqrt a := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    ring
  rw [hc] at h
  convert h using 1
  funext t
  congr 1
  field_simp [ne_of_gt ha]

theorem small_payment_normalization {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (ht : 0 < t)
    (C m : ℝ) :
    Real.sqrt t * ((2 * C * Real.sqrt (ε ^ 4 * ((1 - ε) * t)) * m) /
      (ε * ((1 - ε) * t))) = 2 * C * m * ε / Real.sqrt (1 - ε) := by
  have he : 0 < 1 - ε := sub_pos.2 hε1
  have he4 : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
  rw [Real.sqrt_mul (pow_nonneg hε.le 4), he4,
    Real.sqrt_sq (sq_nonneg ε), Real.sqrt_mul he.le]
  have hsε : Real.sqrt (1 - ε) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 he)
  have hst : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
  have hs1 := Real.sq_sqrt he.le
  have hs2 := Real.sq_sqrt ht.le
  field_simp [ne_of_gt hε, ne_of_gt he, ne_of_gt ht, hsε, hst]
  calc
    _ = Real.sqrt t ^ 2 * C * Real.sqrt (1 - ε) ^ 2 * m := by ring
    _ = _ := by rw [hs1, hs2]; ring

/-- Complete adapted random-sum asymptotic from finite conditional laws,
M/M² moments, chronological departure clocks, and integrable total coast.
The auxiliary schedule only chooses epsilon decreasing to zero. -/
theorem random_sum_limit (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : Ω → ℕ) (R B : ℕ → Ω → ℝ) (d : ℕ → Ω → D)
    (A coast : Ω → ℝ) (φ : ℝ → D → ℝ) (c C : ℝ)
    (h : AssemblyPremises μ M R B d A coast φ c C)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n < 1)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun t => Real.sqrt t * μ.real {ω | t < A ω}) atTop
      (𝓝 (c * ∫ ω, (M ω : ℝ) ∂μ)) := by
  let m : ℝ := ∫ ω, (M ω : ℝ) ∂μ
  let L : ℝ := c * m
  let lower : ℕ → ℝ → ℝ := fun _ t =>
    Real.sqrt t * ∫ ω, gateMass M d B φ t ω ∂μ
  let upper : ℕ → ℝ → ℝ := fun n t =>
    Real.sqrt t * (∫ ω, tailMass M d φ ((1 - ε n) ^ 2 * t) ω ∂μ) +
    Real.sqrt t * (C / Real.sqrt (ε n ^ 4 * ((1 - ε n) * t)) *
      (∫ ω, N04RandomSumTail.markedSquare M R (ε n ^ 4 * ((1 - ε n) * t)) ω ∂μ)) +
    Real.sqrt t * ((2 * C * Real.sqrt (ε n ^ 4 * ((1 - ε n) * t)) * m) /
      (ε n * ((1 - ε n) * t))) + Real.sqrt t * μ.real {ω | ε n * t < coast ω}
  have hφ0 : ∀ t x, 0 ≤ Real.sqrt t * φ t x := fun t x =>
    mul_nonneg (Real.sqrt_nonneg t) (h.tailNonneg t x)
  have htail := sqrt_tailMass_limit μ M d φ c C h.measurableCount h.meanCount
    h.measurableTail hφ0 h.tailBound h.excursionLimit
  have hgate := sqrt_gateMass_limit μ M d B φ c C h.constantNonneg
    h.measurableCount h.meanCount h.measurableTail h.measurableDeadline
    hφ0 h.tailBound h.excursionLimit
  have hmark := N04RandomSumTail.marked_second_moment_tendsto_zero μ M R
    h.excursionNonneg h.secondCount h.measurableMark
  apply N04WalkTail.tendsto_of_parameter_squeezes _ lower upper
    (fun _ => L) (fun n => L / (1 - ε n) + 2 * C * m * ε n / Real.sqrt (1 - ε n)) L
  · intro n
    exact hgate
  · intro n
    have he : 0 < 1 - ε n := sub_pos.2 (hε1 n)
    have ha : 0 < (1 - ε n) ^ 2 := sq_pos_of_pos he
    have hb : 0 < ε n ^ 4 * (1 - ε n) := mul_pos (pow_pos (hε n) 4) he
    have hlarge := multiplied_tail_limit _ L htail ha
    rw [Real.sqrt_sq he.le] at hlarge
    have htime : Tendsto (fun t : ℝ => (ε n ^ 4 * (1 - ε n)) * t) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hb).2 tendsto_id
    have hmarked : Tendsto (fun t : ℝ =>
        ∫ ω, N04RandomSumTail.markedSquare M R (ε n ^ 4 * ((1 - ε n) * t)) ω ∂μ)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_assoc] using hmark.comp htime
    have hpair : Tendsto (fun t : ℝ => Real.sqrt t *
        (C / Real.sqrt (ε n ^ 4 * ((1 - ε n) * t)) *
        (∫ ω, N04RandomSumTail.markedSquare M R (ε n ^ 4 * ((1 - ε n) * t)) ω ∂μ)))
        atTop (𝓝 0) := by
      have hh := hmarked.const_mul (C / Real.sqrt (ε n ^ 4 * (1 - ε n)))
      simp only [mul_zero] at hh
      apply hh.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hcut : ε n ^ 4 * ((1 - ε n) * t) = (ε n ^ 4 * (1 - ε n)) * t := by ring
      rw [hcut, Real.sqrt_mul hb.le]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hb), ne_of_gt (Real.sqrt_pos.2 ht)]
    have hsmall : Tendsto (fun t : ℝ => Real.sqrt t *
        ((2 * C * Real.sqrt (ε n ^ 4 * ((1 - ε n) * t)) * m) /
          (ε n * ((1 - ε n) * t)))) atTop
        (𝓝 (2 * C * m * ε n / Real.sqrt (1 - ε n))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (small_payment_normalization (hε n) (hε1 n) ht C m).symm
    have hcoast := N04RandomSumTail.coast_tail_negligible μ coast
      h.coastNonneg h.meanCoast (hε n)
    simpa only [upper, add_zero] using ((hlarge.add hpair).add hsmall).add hcoast
  · exact tendsto_const_nhds
  · have hd : Tendsto (fun n => 1 - ε n) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub hε0
    have hf : Tendsto (fun n => L / (1 - ε n)) atTop (𝓝 L) := by
      have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => L) atTop (𝓝 L)).div
        hd (one_ne_zero : (1 : ℝ) ≠ 0)
      change Tendsto (fun n => L / (1 - ε n)) atTop (𝓝 (L / 1)) at hh
      simpa only [div_one] using hh
    have hs := (hε0.const_mul (2 * C * m)).div hd.sqrt
      (by norm_num : Real.sqrt (1 : ℝ) ≠ 0)
    change Tendsto (fun n => (2 * C * m * ε n) / Real.sqrt (1 - ε n)) atTop
      (𝓝 ((2 * C * m * 0) / Real.sqrt 1)) at hs
    simpa using hf.add hs
  · intro n
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hgates : ∀ i t, MeasurableSet (gatedLong M R B i t) := by
      intro i t
      exact (measurableSet_lt measurable_const h.measurableCount).inter
        ((measurableSet_le (h.measurableDeadline i) measurable_const).inter
          (measurableSet_lt measurable_const (h.measurableExcursion i)))
    have hh := gated_probability_le μ M R B d A coast φ C h.law
      h.measurableCount h.meanCount h.measurableTail h.tailNonneg h.excursionNonneg
      h.coastNonneg h.totalClock h.deadlineNonneg h.chronology hgates h.measurableDeadline ht
      (div_nonneg h.constantNonneg (Real.sqrt_nonneg t))
      (fun x => tail_bound_div ht (h.tailBound t) x)
    exact mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg t)
  · intro n
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hh := total_probability_upper μ M R B d A coast φ c C h (hε n) (hε1 n) ht
    have hs := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg t)
    simpa only [upper, m, mul_add] using hs

def epsilonSchedule (n : ℕ) : ℝ := 1 / ((n + 2 : ℕ) : ℝ)

theorem epsilonSchedule_pos (n : ℕ) : 0 < epsilonSchedule n := by
  unfold epsilonSchedule
  positivity

theorem epsilonSchedule_lt_one (n : ℕ) : epsilonSchedule n < 1 := by
  unfold epsilonSchedule
  apply (div_lt_one (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))).2
  push_cast
  linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

theorem epsilonSchedule_tendsto : Tendsto epsilonSchedule atTop (𝓝 0) := by
  exact (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)

/-- The exact N04 coefficient is a consequence of the genuine departure
tests and the physical ONE-excursion coefficient. Actual source adapters
must instantiate `AssemblyPremises` before this becomes canonical N04. -/
theorem physical_coefficient_from_finite_laws (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : Ω → ℕ) (R B : ℕ → Ω → ℝ) (d : ℕ → Ω → D)
    (A coast : Ω → ℝ) (φ : ℝ → D → ℝ) (C : ℝ)
    (h : AssemblyPremises μ M R B d A coast φ (2 / Real.sqrt Real.pi) C) :
    Tendsto (fun t => Real.sqrt t * μ.real {ω | t < A ω}) atTop
      (𝓝 (2 * (∫ ω, (M ω : ℝ) ∂μ) / Real.sqrt Real.pi)) := by
  convert random_sum_limit μ M R B d A coast φ (2 / Real.sqrt Real.pi) C h
    epsilonSchedule epsilonSchedule_pos epsilonSchedule_lt_one epsilonSchedule_tendsto using 1
  congr 1
  ring

end
end Collatz.N04RandomSumComposition
