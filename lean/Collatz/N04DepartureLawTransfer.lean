import Collatz.N04StoppedStateLaw
import Collatz.N04RandomSumComposition
import Collatz.N04ExcursionProcess

/-!
# Finite departure laws from genuine prefix-selected cuts

The source interface below contains cuts and pathwise identifications,
not conditional expectation identities. A cut selects the signed offset,
predeparture deadline and preceding excursion lengths. The current
excursion is then evaluated on the original future tape. Product
factorization proves the four finite tests consumed by the audited
random-sum assembly.

The canonical departure-cut construction and actual one-excursion
truncated-moment estimate remain explicit source obligations.
-/

namespace Collatz.N04DepartureLawTransfer

noncomputable section

open Set MeasureTheory Function
open Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04StoppedStateLaw Collatz.N04RandomSumComposition
open scoped ENNReal BigOperators
open scoped Classical

variable {D S : Type*} [MeasurableSpace D] [MeasurableSpace S]

omit [MeasurableSpace D] in
/-- Every active departure belongs to exactly one finite prefix cut.
The selected state may contain arbitrarily much previously exposed history.
All previous lengths used in the later-departure mark are retained. -/
structure PrefixDepartureSource (M : Tape → ℕ) (R B : ℕ → Tape → ℝ)
    (d : ℕ → Tape → D) (futureLength : D → Tape → ℝ)
    (offset : S → D) (deadline : S → ℝ) (previous : S → ℕ → ℝ) where
  cuts : (i n : ℕ) → Set (Fin n → Bool)
  selectedPrefix : (i n : ℕ) → (Fin n → Bool) → S
  selected : ℕ → Tape → S
  measurableCount : Measurable M
  measurableSelected : ∀ i, Measurable (selected i)
  measurableExcursion : ∀ i, Measurable (R i)
  measurableCuts : ∀ i n, MeasurableSet (cuts i n)
  disjointCuts : ∀ i, _root_.Pairwise (fun n m =>
    Disjoint (prefixEvent n (cuts i n)) (prefixEvent m (cuts i m)))
  activeUnion : ∀ i, (⋃ n, prefixEvent n (cuts i n)) =ᵐ[clockTapeLaw] {Z | i < M Z}
  selectedAtCut : ∀ i n Z, Z ∈ prefixEvent n (cuts i n) →
    selected i Z = prefixState n (selectedPrefix i n) Z
  excursionAtCut : ∀ i n Z, Z ∈ prefixEvent n (cuts i n) →
    R i Z = futureLength (offset (selected i Z)) (shift n Z)
  offsetSelected : ∀ i Z, offset (selected i Z) = d i Z
  deadlineSelected : ∀ i Z, deadline (selected i Z) = B i Z
  previousSelected : ∀ i j Z, j < i → previous (selected i Z) j = R j Z

variable {M : Tape → ℕ} {R B : ℕ → Tape → ℝ} {d : ℕ → Tape → D}
  {futureLength : D → Tape → ℝ} {offset : S → D} {deadline : S → ℝ}
  {previous : S → ℕ → ℝ}

/-- One bounded real reward on one cut, proved from the existing exact
joint-state/future product law. -/
theorem cut_reward_transfer (n : ℕ) (C : Set (Fin n → Bool))
    (hC : MeasurableSet C) (g : (Fin n → Bool) → S)
    (a : Tape → S) (f : Tape → ℝ) (F : S × Tape → ℝ)
    (hF : Measurable F) (bound : ℝ) (hbound : ∀ w, ‖F w‖ ≤ bound)
    (ha : ∀ Z ∈ prefixEvent n C, a Z = prefixState n g Z)
    (hf : ∀ Z ∈ prefixEvent n C, f Z = F (a Z, shift n Z)) :
    (∫ Z in prefixEvent n C, f Z ∂clockTapeLaw) =
      ∫ Z in prefixEvent n C, (∫ W, F (a Z, W) ∂clockTapeLaw) ∂clockTapeLaw := by
  have hcut := measurableSet_prefixEvent n C hC
  have hg := measurable_prefixState n g
  have hj : Measurable (fun Z : Tape => (prefixState n g Z, shift n Z)) :=
    hg.prodMk (measurable_shift n)
  let : IsFiniteMeasure (cutStateLaw n C g) :=
    (clockTapeLaw.restrict (prefixEvent n C)).isFiniteMeasure_map _
  have hFi : Integrable F ((cutStateLaw n C g).prod clockTapeLaw) :=
    Integrable.of_bound hF.aestronglyMeasurable bound (ae_of_all _ hbound)
  have hmean : StronglyMeasurable (fun s => ∫ W, F (s, W) ∂clockTapeLaw) :=
    hF.stronglyMeasurable.integral_prod_right'
  calc
    (∫ Z in prefixEvent n C, f Z ∂clockTapeLaw) =
        ∫ Z in prefixEvent n C, F (prefixState n g Z, shift n Z) ∂clockTapeLaw := by
      apply setIntegral_congr_fun hcut
      intro Z hZ
      rw [hf Z hZ, ha Z hZ]
    _ = ∫ w, F w ∂cutJointLaw n C g := by
      symm
      exact integral_map_of_stronglyMeasurable hj hF.stronglyMeasurable
    _ = ∫ s, (∫ W, F (s, W) ∂clockTapeLaw) ∂cutStateLaw n C g := by
      rw [cutJointLaw_eq_prod n C hC g]
      exact integral_prod F hFi
    _ = ∫ Z in prefixEvent n C,
        (∫ W, F (prefixState n g Z, W) ∂clockTapeLaw) ∂clockTapeLaw :=
      integral_map_of_stronglyMeasurable hg hmean
    _ = _ := by
      apply setIntegral_congr_fun hcut
      intro Z hZ
      change (∫ W, F (prefixState n g Z, W) ∂clockTapeLaw) =
        ∫ W, F (a Z, W) ∂clockTapeLaw
      rw [ha Z hZ]

omit [MeasurableSpace D] in
/-- Countably many disjoint prefix cuts give the actual active-departure
identity; nonarrival contributes zero and no mass is renormalized. -/
theorem active_reward_transfer
    (src : PrefixDepartureSource M R B d futureLength offset deadline previous)
    (i : ℕ) (f : Tape → ℝ) (F : S × Tape → ℝ) (hF : Measurable F)
    (bound : ℝ) (hbound : ∀ w, ‖F w‖ ≤ bound)
    (hf : Integrable f clockTapeLaw)
    (hmean : Integrable (fun Z => ∫ W, F (src.selected i Z, W) ∂clockTapeLaw) clockTapeLaw)
    (hatCut : ∀ n Z, Z ∈ prefixEvent n (src.cuts i n) →
      f Z = F (src.selected i Z, shift n Z)) :
    (∫ Z in {Z | i < M Z}, f Z ∂clockTapeLaw) =
      ∫ Z in {Z | i < M Z}, (∫ W, F (src.selected i Z, W) ∂clockTapeLaw) ∂clockTapeLaw := by
  rw [← Measure.restrict_congr_set (src.activeUnion i)]
  rw [integral_iUnion (fun n => measurableSet_prefixEvent n _ (src.measurableCuts i n))
      (src.disjointCuts i) hf.integrableOn,
    integral_iUnion (fun n => measurableSet_prefixEvent n _ (src.measurableCuts i n))
      (src.disjointCuts i) hmean.integrableOn]
  apply tsum_congr
  intro n
  exact cut_reward_transfer n _ (src.measurableCuts i n) (src.selectedPrefix i n)
    (src.selected i) f F hF bound hbound (src.selectedAtCut i n) (hatCut n)

def tailProbability (futureLength : D → Tape → ℝ) (t : ℝ) (x : D) : ℝ :=
  clockTapeLaw.real {W | t < futureLength x W}

def truncatedLength (futureLength : D → Tape → ℝ) (t : ℝ) (x : D) (W : Tape) : ℝ :=
  if futureLength x W ≤ t then futureLength x W else 0

omit [MeasurableSpace D] in
theorem tailProbability_bounds (futureLength : D → Tape → ℝ) (t : ℝ) (x : D) :
    0 ≤ tailProbability futureLength t x ∧ tailProbability futureLength t x ≤ 1 := by
  constructor
  · exact measureReal_nonneg
  · have h := measureReal_mono (μ := clockTapeLaw)
      (show {W | t < futureLength x W} ⊆ univ from subset_univ _)
    simpa only [tailProbability, measureReal_def, measure_univ, ENNReal.toReal_one] using h

def tailReward (futureLength : D → Tape → ℝ) (offset : S → D)
    (E : Set S) (t : ℝ) (w : S × Tape) : ℝ :=
  if w.1 ∈ E ∧ t < futureLength (offset w.1) w.2 then 1 else 0

theorem measurable_tailReward (hfuture : Measurable (fun p : D × Tape => futureLength p.1 p.2))
    (hoffset : Measurable offset) (E : Set S) (hE : MeasurableSet E) (t : ℝ) :
    Measurable (tailReward futureLength offset E t) := by
  unfold tailReward
  apply Measurable.ite
    ((hE.preimage measurable_fst).inter
      (measurableSet_lt measurable_const
        (hfuture.comp ((hoffset.comp measurable_fst).prodMk measurable_snd))))
    measurable_const measurable_const

omit [MeasurableSpace S] in
theorem tailReward_mean (hfuture : Measurable (fun p : D × Tape => futureLength p.1 p.2))
    (E : Set S) (t : ℝ) (s : S) :
    (∫ W, tailReward futureLength offset E t (s, W) ∂clockTapeLaw) =
      if s ∈ E then tailProbability futureLength t (offset s) else 0 := by
  classical
  by_cases hs : s ∈ E
  · have hset : MeasurableSet {W | t < futureLength (offset s) W} :=
      measurableSet_lt measurable_const (hfuture.comp (measurable_const.prodMk measurable_id))
    simp only [tailReward, hs, true_and, ite_true]
    change (∫ W, {W | t < futureLength (offset s) W}.indicator (1 : Tape → ℝ) W
      ∂clockTapeLaw) = _
    exact integral_indicator_one hset
  · simp [tailReward, hs]

theorem measurable_tailProbability
    (hfuture : Measurable (fun p : D × Tape => futureLength p.1 p.2)) (t : ℝ) :
    Measurable (tailProbability futureLength t) := by
  let F : D × Tape → ℝ := fun w => if t < futureLength w.1 w.2 then 1 else 0
  have hF : Measurable F := Measurable.ite (measurableSet_lt measurable_const hfuture)
    measurable_const measurable_const
  have hmean : Measurable (fun x : D => ∫ W, F (x, W) ∂clockTapeLaw) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  convert hmean using 1
  funext x
  have hset : MeasurableSet {W | t < futureLength x W} :=
    measurableSet_lt measurable_const (hfuture.comp (measurable_const.prodMk measurable_id))
  exact (integral_indicator_one hset).symm

/-- A measurable predeparture test is transported with its selected offset.
The earlier-mark test is selected at the LATER departure. -/
theorem past_selected_tail_identity
    (src : PrefixDepartureSource M R B d futureLength offset deadline previous)
    (hfuture : Measurable (fun p : D × Tape => futureLength p.1 p.2))
    (hoffset : Measurable offset) (i : ℕ) (E : Set S) (hE : MeasurableSet E) (t : ℝ) :
    clockTapeLaw.real {Z | i < M Z ∧ src.selected i Z ∈ E ∧ t < R i Z} =
      ∫ Z, (if i < M Z then
        (if src.selected i Z ∈ E then tailProbability futureLength t (d i Z) else 0)
        else 0) ∂clockTapeLaw := by
  classical
  have hactive : MeasurableSet {Z | i < M Z} := by
    exact measurableSet_lt measurable_const src.measurableCount
  let f : Tape → ℝ := fun Z => if src.selected i Z ∈ E ∧ t < R i Z then 1 else 0
  let F := tailReward futureLength offset E t
  have hF := measurable_tailReward hfuture hoffset E hE t
  have hmeanm : Measurable (fun Z =>
      ∫ W, F (src.selected i Z, W) ∂clockTapeLaw) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable.comp (src.measurableSelected i)
  have hbound : ∀ w, ‖F w‖ ≤ (1 : ℝ) := by
    intro w
    dsimp [F, tailReward]
    split_ifs <;> norm_num
  have hmeanb : ∀ Z, ‖∫ W, F (src.selected i Z, W) ∂clockTapeLaw‖ ≤ (1 : ℝ) := by
    intro Z
    rw [tailReward_mean hfuture]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (tailProbability_bounds futureLength t _).1]
      exact (tailProbability_bounds futureLength t _).2
    · norm_num
  have hfm : Measurable f := by
    exact Measurable.ite ((hE.preimage (src.measurableSelected i)).inter
      (measurableSet_lt measurable_const (src.measurableExcursion i)))
      measurable_const measurable_const
  have hfi : Integrable f clockTapeLaw :=
    Integrable.of_bound hfm.aestronglyMeasurable 1
      (ae_of_all _ (fun Z => by dsimp [f]; split_ifs <;> norm_num))
  have hmi : Integrable (fun Z => ∫ W, F (src.selected i Z, W) ∂clockTapeLaw) clockTapeLaw :=
    Integrable.of_bound hmeanm.aestronglyMeasurable 1 (ae_of_all _ hmeanb)
  have htr := active_reward_transfer src i f F hF 1 hbound hfi hmi (fun n Z hZ => by
    dsimp [f, F, tailReward]
    rw [src.excursionAtCut i n Z hZ])
  have hevent : {Z | i < M Z ∧ src.selected i Z ∈ E ∧ t < R i Z} =
      {Z | i < M Z} ∩ {Z | src.selected i Z ∈ E ∧ t < R i Z} := by ext Z; rfl
  have htest : MeasurableSet {Z | src.selected i Z ∈ E ∧ t < R i Z} := by
    exact (hE.preimage (src.measurableSelected i)).inter
      (measurableSet_lt measurable_const (src.measurableExcursion i))
  rw [hevent]
  have hleft : clockTapeLaw.real ({Z | i < M Z} ∩
      {Z | src.selected i Z ∈ E ∧ t < R i Z}) =
      ∫ Z in {Z | i < M Z}, f Z ∂clockTapeLaw := by
    rw [Set.inter_comm, ← measureReal_restrict_apply htest]
    simpa only [f, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
      (integral_indicator_one (μ := clockTapeLaw.restrict {Z | i < M Z}) htest).symm
  rw [hleft, htr, ← integral_indicator hactive]
  apply integral_congr_ae
  apply ae_of_all
  intro Z
  by_cases hZ : i < M Z
  · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left hZ]
    dsimp only [F]
    rw [tailReward_mean hfuture, src.offsetSelected i Z]
  · simp [hZ]

theorem prefixSum_eq_active_sum (M : Tape → ℕ) (f : ℕ → Tape → ℝ) (n : ℕ) (Z : Tape) :
    prefixSum M f n Z = ∑ i ∈ Finset.range n, if i < M Z then f i Z else 0 := by
  classical
  have heq : (Finset.range n).filter (fun i => i < M Z) = Finset.range (min (M Z) n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, heq]
  rfl

omit [MeasurableSpace D] in
theorem measurable_active (src : PrefixDepartureSource M R B d futureLength offset deadline previous)
    (i : ℕ) : MeasurableSet {Z | i < M Z} := by
  exact measurableSet_lt measurable_const src.measurableCount

theorem finite_tail_tests
    (src : PrefixDepartureSource M R B d futureLength offset deadline previous)
    (hfuture : Measurable (fun p : D × Tape => futureLength p.1 p.2))
    (hoffset : Measurable offset) (E : ℕ → Set S) (hE : ∀ i, MeasurableSet (E i))
    (n : ℕ) (t : ℝ) :
    (∑ i ∈ Finset.range n, clockTapeLaw.real
      {Z | i < M Z ∧ src.selected i Z ∈ E i ∧ t < R i Z}) =
      ∫ Z, prefixSum M (fun i Z =>
        if src.selected i Z ∈ E i then tailProbability futureLength t (d i Z) else 0) n Z
        ∂clockTapeLaw := by
  classical
  let f : ℕ → Tape → ℝ := fun i Z => if i < M Z then
    (if src.selected i Z ∈ E i then tailProbability futureLength t (d i Z) else 0) else 0
  have hdm i : Measurable (d i) := by
    convert hoffset.comp (src.measurableSelected i) using 1
    funext Z
    exact (src.offsetSelected i Z).symm
  have hfm i : Measurable (f i) :=
    Measurable.ite (measurable_active src i)
      (Measurable.ite ((hE i).preimage (src.measurableSelected i))
        ((measurable_tailProbability hfuture t).comp (hdm i)) measurable_const) measurable_const
  have hfi i : Integrable (f i) clockTapeLaw := by
    apply Integrable.of_bound (hfm i).aestronglyMeasurable 1
    apply ae_of_all
    intro Z
    dsimp [f]
    split_ifs
    · rw [abs_of_nonneg (tailProbability_bounds futureLength t _).1]
      exact (tailProbability_bounds futureLength t _).2
    · norm_num
    · norm_num
  calc
    _ = ∑ i ∈ Finset.range n, ∫ Z, f i Z ∂clockTapeLaw := by
      apply Finset.sum_congr rfl
      intro i _
      exact past_selected_tail_identity src hfuture hoffset i (E i) (hE i) t
    _ = ∫ Z, (∑ i ∈ Finset.range n, f i Z) ∂clockTapeLaw :=
      (integral_finsetSum _ (fun i _ => hfi i)).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro Z
      dsimp only [f]
      exact (prefixSum_eq_active_sum M
        (fun i Z => if src.selected i Z ∈ E i then tailProbability futureLength t (d i Z) else 0)
        n Z).symm

omit [MeasurableSpace D] in
theorem truncatedLength_bounds {t : ℝ} (ht : 0 < t)
    (hnonneg : ∀ x W, 0 ≤ futureLength x W) (x : D) (W : Tape) :
    0 ≤ truncatedLength futureLength t x W ∧ truncatedLength futureLength t x W ≤ t := by
  dsimp [truncatedLength]
  split_ifs with h
  · exact ⟨hnonneg x W, h⟩
  · exact ⟨le_rfl, ht.le⟩

theorem truncated_departure_expectation_le
    (src : PrefixDepartureSource M R B d futureLength offset deadline previous)
    (hfuture : Measurable (fun p : D × Tape => futureLength p.1 p.2))
    (hoffset : Measurable offset) (hR0 : ∀ i Z, 0 ≤ R i Z)
    (hfuture0 : ∀ x W, 0 ≤ futureLength x W) {t K : ℝ} (ht : 0 < t)
    (hmoment : ∀ x, (∫ W, truncatedLength futureLength t x W ∂clockTapeLaw) ≤ K)
    (i : ℕ) :
    (∫ Z in {Z | i < M Z}, smallReward R t i Z ∂clockTapeLaw) ≤
      K * clockTapeLaw.real {Z | i < M Z} := by
  let F : S × Tape → ℝ := fun w => truncatedLength futureLength t (offset w.1) w.2
  have hFm : Measurable F := by
    have hlen := hfuture.comp ((hoffset.comp measurable_fst).prodMk measurable_snd)
    exact Measurable.ite (measurableSet_le hlen measurable_const) hlen measurable_const
  have hFb : ∀ w, ‖F w‖ ≤ t := by
    intro w
    rw [Real.norm_eq_abs, abs_of_nonneg (truncatedLength_bounds ht hfuture0 _ _).1]
    exact (truncatedLength_bounds ht hfuture0 _ _).2
  have hfactual : Integrable (smallReward R t i) clockTapeLaw := by
    have hm : Measurable (smallReward R t i) :=
      Measurable.ite (measurableSet_le (src.measurableExcursion i) measurable_const)
        (src.measurableExcursion i) measurable_const
    apply Integrable.of_bound hm.aestronglyMeasurable t
    apply ae_of_all
    intro Z
    dsimp [smallReward]
    split_ifs with h
    · rw [abs_of_nonneg (hR0 i Z)]
      exact h
    · simpa using ht.le
  have hmeanm : Measurable (fun Z => ∫ W, F (src.selected i Z, W) ∂clockTapeLaw) :=
    hFm.stronglyMeasurable.integral_prod_right'.measurable.comp (src.measurableSelected i)
  have hmeanb : ∀ Z, ‖∫ W, F (src.selected i Z, W) ∂clockTapeLaw‖ ≤ t := by
    intro Z
    have hs : Measurable (fun W => F (src.selected i Z, W)) :=
      hFm.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun W => F (src.selected i Z, W)) clockTapeLaw :=
      Integrable.of_bound hs.aestronglyMeasurable t (ae_of_all _ (fun W => hFb _))
    calc
      _ ≤ ∫ W, ‖F (src.selected i Z, W)‖ ∂clockTapeLaw := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Tape, t ∂clockTapeLaw := integral_mono hi.norm (integrable_const t)
        (fun W => hFb _)
      _ = t := by simp
  have hmean : Integrable (fun Z => ∫ W, F (src.selected i Z, W) ∂clockTapeLaw) clockTapeLaw :=
    Integrable.of_bound hmeanm.aestronglyMeasurable t (ae_of_all _ hmeanb)
  have htr := active_reward_transfer src i (smallReward R t i) F hFm t hFb hfactual hmean
    (fun n Z hZ => by
      dsimp [smallReward, F, truncatedLength]
      rw [src.excursionAtCut i n Z hZ])
  rw [htr]
  calc
    _ ≤ ∫ _ in {Z | i < M Z}, K ∂clockTapeLaw :=
      integral_mono hmean.integrableOn (integrable_const K)
        (fun Z => hmoment (offset (src.selected i Z)))
    _ = K * clockTapeLaw.real {Z | i < M Z} := by simp [mul_comm]

theorem finite_truncated_tests
    (src : PrefixDepartureSource M R B d futureLength offset deadline previous)
    (hfuture : Measurable (fun p : D × Tape => futureLength p.1 p.2))
    (hoffset : Measurable offset) (hR0 : ∀ i Z, 0 ≤ R i Z)
    (hfuture0 : ∀ x W, 0 ≤ futureLength x W) {t K : ℝ} (ht : 0 < t)
    (hmoment : ∀ x, (∫ W, truncatedLength futureLength t x W ∂clockTapeLaw) ≤ K)
    (n : ℕ) :
    (∫ Z, prefixSum M (smallReward R t) n Z ∂clockTapeLaw) ≤
      K * ∫ Z, ((min (M Z) n : ℕ) : ℝ) ∂clockTapeLaw := by
  classical
  let f : ℕ → Tape → ℝ := fun i Z => if i < M Z then smallReward R t i Z else 0
  have hfi i : Integrable (f i) clockTapeLaw := by
    have hm : Measurable (f i) := Measurable.ite (measurable_active src i)
      (Measurable.ite (measurableSet_le (src.measurableExcursion i) measurable_const)
        (src.measurableExcursion i) measurable_const) measurable_const
    apply Integrable.of_bound hm.aestronglyMeasurable t
    apply ae_of_all
    intro Z
    dsimp [f, smallReward]
    split_ifs
    · rw [abs_of_nonneg (hR0 i Z)]
      assumption
    · simpa using ht.le
    · simpa using ht.le
  have hcount : (∑ i ∈ Finset.range n, clockTapeLaw.real {Z | i < M Z}) =
      ∫ Z, ((min (M Z) n : ℕ) : ℝ) ∂clockTapeLaw := by
    calc
      _ = ∑ i ∈ Finset.range n, ∫ Z, (if i < M Z then (1 : ℝ) else 0) ∂clockTapeLaw := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
          (integral_indicator_one (μ := clockTapeLaw) (measurable_active src i)).symm
      _ = ∫ Z, (∑ i ∈ Finset.range n, if i < M Z then (1 : ℝ) else 0) ∂clockTapeLaw := by
        symm
        apply integral_finsetSum
        intro i _
        have hconst : Integrable (fun _ : Tape => (1 : ℝ)) clockTapeLaw := integrable_const 1
        have heq : (fun Z : Tape => if i < M Z then (1 : ℝ) else 0) =
            {Z | i < M Z}.indicator (fun _ : Tape => (1 : ℝ)) := by
          funext Z
          by_cases h : i < M Z <;> simp [Set.indicator, h]
        rw [heq]
        exact hconst.indicator (measurable_active src i)
      _ = _ := by
        apply integral_congr_ae
        apply ae_of_all
        intro Z
        dsimp only
        rw [← prefixSum_eq_active_sum M (fun _ _ => (1 : ℝ)) n Z]
        simp [prefixSum]
  calc
    _ = ∫ Z, (∑ i ∈ Finset.range n, f i Z) ∂clockTapeLaw := by
      apply integral_congr_ae
      exact ae_of_all _ (prefixSum_eq_active_sum M _ n)
    _ = ∑ i ∈ Finset.range n, ∫ Z, f i Z ∂clockTapeLaw :=
      integral_finsetSum _ (fun i _ => hfi i)
    _ ≤ ∑ i ∈ Finset.range n, K * clockTapeLaw.real {Z | i < M Z} := by
      apply Finset.sum_le_sum
      intro i _
      have hi : f i = {Z | i < M Z}.indicator (smallReward R t i) := by
        funext Z
        by_cases h : i < M Z <;> simp [f, Set.indicator, h]
      rw [hi]
      rw [integral_indicator (measurable_active src i)]
      exact truncated_departure_expectation_le src hfuture hoffset hR0 hfuture0 ht hmoment i
    _ = _ := by rw [← Finset.mul_sum, hcount]

/-- All four finite assembly tests are now conclusions of prefix-cut
factorization, pathwise excursion identification, and a ONE-excursion
truncated-moment bound. None is accepted as a supplier premise. -/
theorem finiteDepartureLaw_from_prefix_cuts
    (src : PrefixDepartureSource M R B d futureLength offset deadline previous)
    (hfuture : Measurable (fun p : D × Tape => futureLength p.1 p.2))
    (hoffset : Measurable offset) (hdeadline : Measurable deadline)
    (hprevious : ∀ j, Measurable (fun s => previous s j))
    (hR0 : ∀ i Z, 0 ≤ R i Z) (hfuture0 : ∀ x W, 0 ≤ futureLength x W)
    (C : ℝ) (hmoment : ∀ t, 0 < t → ∀ x,
      (∫ W, truncatedLength futureLength t x W ∂clockTapeLaw) ≤ 2 * C * Real.sqrt t) :
    FiniteDepartureLaw clockTapeLaw M R B d (tailProbability futureLength) C := by
  classical
  constructor
  · intro n t _
    simpa [activeLong] using finite_tail_tests src hfuture hoffset
      (fun _ => univ) (fun _ => MeasurableSet.univ) n t
  · intro n t _
    let E : ℕ → Set S := fun _ => {s | deadline s ≤ t}
    have hm : ∀ i, MeasurableSet (E i) := fun _ => measurableSet_le hdeadline measurable_const
    have hh := finite_tail_tests src hfuture hoffset E hm n t
    simpa only [E, Set.mem_ofPred_eq, src.deadlineSelected, gatedLong] using hh
  · intro n t _
    let E : ℕ → Set S := fun i => {s | ∃ j < i, t < previous s j}
    have hm : ∀ i, MeasurableSet (E i) := by
      intro i
      have heq : E i = ⋃ j ∈ Finset.range i, {s | t < previous s j} := by
        ext s
        simp [E, Finset.mem_range]
      rw [heq]
      exact Finset.measurableSet_biUnion _ (fun j _ =>
        measurableSet_lt measurable_const (hprevious j))
    have heq : ∀ i Z, src.selected i Z ∈ E i ↔ earlierLong R i t Z := by
      intro i Z
      dsimp [E, earlierLong]
      constructor
      · rintro ⟨j, hj, h⟩
        exact ⟨j, hj, by rwa [src.previousSelected i j Z hj] at h⟩
      · rintro ⟨j, hj, h⟩
        exact ⟨j, hj, by rwa [src.previousSelected i j Z hj]⟩
    have hh := finite_tail_tests src hfuture hoffset E hm n t
    simpa only [heq, laterLong] using hh
  · intro n t ht
    exact finite_truncated_tests src hfuture hoffset hR0 hfuture0 ht (hmoment t ht) n

/-! The actual full-process prefix cuts, retaining all compact-trial
departures. These definitions do not freeze at the first return. -/

open Collatz.ShortcutPair

def canonicalPath : ℕ → Tape → State
  | 0, _ => ⟨0, 1⟩
  | n + 1, Z => advance (canonicalPath n Z) (Z n)

def canonicalDeparture (p : State) : ℕ :=
  if p.level = 0 ∧ p.offset % 2 ≠ 0 then 1 else 0

def canonicalDepartureCount (n : ℕ) (Z : Tape) : ℕ :=
  ∑ k ∈ Finset.range n, canonicalDeparture (canonicalPath k Z)

def canonicalDepartureCut (i n : ℕ) : Set Tape :=
  {Z | canonicalDepartureCount n Z = i ∧ canonicalDeparture (canonicalPath n Z) = 1}

theorem canonicalPath_prefix (n : ℕ) (Z Z' : Tape)
    (h : ∀ k < n, Z k = Z' k) : canonicalPath n Z = canonicalPath n Z' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [canonicalPath]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem canonicalDepartureCount_prefix (n : ℕ) (Z Z' : Tape)
    (h : ∀ k < n, Z k = Z' k) :
    canonicalDepartureCount n Z = canonicalDepartureCount n Z' := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [canonicalPath_prefix k Z Z' (fun j hj => h j (hj.trans (Finset.mem_range.1 hk)))]

local instance departureMeasurableState : MeasurableSpace State := ⊤

local instance departureCountableState : Countable State :=
  Function.Injective.countable (f := fun p : State => (p.level, p.offset)) (by
    intro p q h
    cases p
    cases q
    simpa only [Prod.mk.injEq, State.mk.injEq] using h)

theorem measurable_canonicalPath (n : ℕ) : Measurable (canonicalPath n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ha : Measurable (fun p : State × Bool => advance p.1 p.2) := measurable_of_countable _
    exact ha.comp (ih.prodMk (measurable_pi_apply n))

theorem measurable_canonicalDepartureCount (n : ℕ) : Measurable (canonicalDepartureCount n) :=
  Finset.measurable_fun_sum _ (fun k _ =>
    (measurable_of_countable canonicalDeparture).comp (measurable_canonicalPath k))

theorem measurable_canonicalDepartureCut (i n : ℕ) : MeasurableSet (canonicalDepartureCut i n) :=
  (measurableSet_eq_fun (measurable_canonicalDepartureCount n) measurable_const).inter
    (measurableSet_eq_fun ((measurable_of_countable canonicalDeparture).comp
      (measurable_canonicalPath n)) measurable_const)

def canonicalCutCylinder (i n : ℕ) : Set (Fin n → Bool) :=
  {w | N04ExcursionProcess.extendPrefix n w ∈ canonicalDepartureCut i n}

theorem canonicalDepartureCut_prefix (i n : ℕ) (Z Z' : Tape)
    (h : ∀ k < n, Z k = Z' k) :
    Z ∈ canonicalDepartureCut i n ↔ Z' ∈ canonicalDepartureCut i n := by
  dsimp [canonicalDepartureCut]
  rw [canonicalPath_prefix n Z Z' h, canonicalDepartureCount_prefix n Z Z' h]

theorem canonicalDepartureCut_eq_prefixEvent (i n : ℕ) :
    canonicalDepartureCut i n = prefixEvent n (canonicalCutCylinder i n) := by
  ext Z
  change Z ∈ canonicalDepartureCut i n ↔
    N04ExcursionProcess.extendPrefix n (tapePrefix n Z) ∈ canonicalDepartureCut i n
  apply canonicalDepartureCut_prefix
  intro k hk
  simp [N04ExcursionProcess.extendPrefix, tapePrefix, hk]

theorem canonicalDepartureCount_succ (n : ℕ) (Z : Tape) :
    canonicalDepartureCount (n + 1) Z = canonicalDepartureCount n Z +
      canonicalDeparture (canonicalPath n Z) := Finset.sum_range_succ _ _

theorem canonicalDepartureCount_mono (Z : Tape) : Monotone (fun n => canonicalDepartureCount n Z) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [canonicalDepartureCount_succ]
  omega

theorem canonicalDepartureCuts_disjoint (i : ℕ) :
    _root_.Pairwise (fun n m => Disjoint (canonicalDepartureCut i n) (canonicalDepartureCut i m)) := by
  intro n m hnm
  apply Set.disjoint_left.2
  intro Z hn hm
  change canonicalDepartureCount n Z = i ∧ canonicalDeparture (canonicalPath n Z) = 1 at hn
  change canonicalDepartureCount m Z = i ∧ canonicalDeparture (canonicalPath m Z) = 1 at hm
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have hle := canonicalDepartureCount_mono Z (show n + 1 ≤ m by omega)
    change canonicalDepartureCount (n + 1) Z ≤ canonicalDepartureCount m Z at hle
    rw [canonicalDepartureCount_succ, hn.1, hn.2, hm.1] at hle
    omega
  · have hle := canonicalDepartureCount_mono Z (show m + 1 ≤ n by omega)
    change canonicalDepartureCount (m + 1) Z ≤ canonicalDepartureCount n Z at hle
    rw [canonicalDepartureCount_succ, hm.1, hm.2, hn.1] at hle
    omega

/-- Past raw-step costs attributed to excursion j, observed BEFORE a
later departure at n. The initial departure step is included. Zero-level
coasts contribute zero. This preserves the chronological mark explicitly. -/
def canonicalPastExcursionLength (n j : ℕ) (Z : Tape) : ℝ :=
  ∑ k ∈ Finset.range n,
    if canonicalDepartureCount (k + 1) Z = j + 1 ∧
      (canonicalDeparture (canonicalPath k Z) = 1 ∨ 0 < (canonicalPath k Z).level)
    then (1 : ℝ) else 0

theorem canonicalPastExcursionLength_prefix (n j : ℕ) (Z Z' : Tape)
    (h : ∀ k < n, Z k = Z' k) :
    canonicalPastExcursionLength n j Z = canonicalPastExcursionLength n j Z' := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.1 hk
  rw [canonicalDepartureCount_prefix (k + 1) Z Z' (fun q hq => h q (by omega)),
    canonicalPath_prefix k Z Z' (fun q hq => h q (by omega))]

end
end Collatz.N04DepartureLawTransfer
