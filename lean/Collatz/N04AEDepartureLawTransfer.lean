import Collatz.N04StoppedStateLaw
import Collatz.N04RandomSumComposition
import Collatz.N04ExcursionProcess
import Collatz.N04DepartureLawTransfer
import Collatz.N04CanonicalTapeLaw

/-!
# Almost-everywhere departure laws from genuine prefix-selected cuts

The source interface below contains cuts and pathwise identifications,
not conditional expectation identities. A cut selects the signed offset,
predeparture deadline and preceding excursion lengths. The current
excursion is then evaluated on the original future tape. Product
factorization proves the four finite tests consumed by the audited
random-sum assembly.

The canonical departure-cut construction and actual one-excursion
truncated-moment estimate remain explicit source obligations.
-/

namespace Collatz.N04AEDepartureLawTransfer

noncomputable section

open Set MeasureTheory Function
open Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04StoppedStateLaw Collatz.N04RandomSumComposition
open scoped ENNReal BigOperators
open scoped Classical

variable {D S : Type*} [MeasurableSpace D] [MeasurableSpace S]

/-- Every active departure belongs to exactly one finite prefix cut.
The selected state may contain arbitrarily much previously exposed history.
All previous lengths used in the later-departure mark are retained. -/
structure AEPrefixDepartureSource (M : Tape → ℕ) (R B : ℕ → Tape → ℝ)
    (d : ℕ → Tape → D) (futureLength : D → Tape → ℝ)
    (offset : S → D) (deadline : S → ℝ) (previous : S → ℕ → ℝ) where
  cuts : (i n : ℕ) → Set (Fin n → Bool)
  selectedPrefix : (i n : ℕ) → (Fin n → Bool) → S
  selected : ℕ → Tape → S
  measurableCount : Measurable M
  measurableSelected : ∀ i, Measurable (selected i)
  measurableExcursion : ∀ i, Measurable (R i)
  measurableOffset : ∀ i, Measurable (d i)
  measurableCuts : ∀ i n, MeasurableSet (cuts i n)
  disjointCuts : ∀ i, _root_.Pairwise (fun n m =>
    Disjoint (prefixEvent n (cuts i n)) (prefixEvent m (cuts i m)))
  activeUnion : ∀ i, (⋃ n, prefixEvent n (cuts i n)) =ᵐ[clockTapeLaw] {Z | i < M Z}
  selectedAtCut : ∀ i n, ∀ᵐ Z ∂clockTapeLaw, Z ∈ prefixEvent n (cuts i n) →
    selected i Z = prefixState n (selectedPrefix i n) Z
  excursionAtCut : ∀ i n, ∀ᵐ Z ∂clockTapeLaw, Z ∈ prefixEvent n (cuts i n) →
    R i Z = futureLength (offset (selected i Z)) (shift n Z)
  offsetSelected : ∀ i, (fun Z => offset (selected i Z)) =ᵐ[clockTapeLaw] d i
  deadlineSelected : ∀ i, (fun Z => deadline (selected i Z)) =ᵐ[clockTapeLaw] B i
  previousSelected : ∀ i, ∀ᵐ Z ∂clockTapeLaw,
    ∀ j < i, previous (selected i Z) j = R j Z

variable {M : Tape → ℕ} {R B : ℕ → Tape → ℝ} {d : ℕ → Tape → D}
  {futureLength : D → Tape → ℝ} {offset : S → D} {deadline : S → ℝ}
  {previous : S → ℕ → ℝ}

/-- One bounded real reward on one cut, proved from the existing exact
joint-state/future product law. -/
theorem cut_reward_transfer (n : ℕ) (C : Set (Fin n → Bool))
    (hC : MeasurableSet C) (g : (Fin n → Bool) → S)
    (a : Tape → S) (f : Tape → ℝ) (F : S × Tape → ℝ)
    (hF : Measurable F) (bound : ℝ) (hbound : ∀ w, ‖F w‖ ≤ bound)
    (ha : ∀ᵐ Z ∂clockTapeLaw, Z ∈ prefixEvent n C → a Z = prefixState n g Z)
    (hf : ∀ᵐ Z ∂clockTapeLaw, Z ∈ prefixEvent n C → f Z = F (a Z, shift n Z)) :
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
      apply setIntegral_congr_ae hcut
      filter_upwards [hf, ha] with Z hfZ haZ
      intro hZ
      rw [hfZ hZ, haZ hZ]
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
      apply setIntegral_congr_ae hcut
      filter_upwards [ha] with Z haZ
      intro hZ
      rw [haZ hZ]

/-- Countably many disjoint prefix cuts give the actual active-departure
identity; nonarrival contributes zero and no mass is renormalized. -/
theorem active_reward_transfer
    (src : AEPrefixDepartureSource M R B d futureLength offset deadline previous)
    (i : ℕ) (f : Tape → ℝ) (F : S × Tape → ℝ) (hF : Measurable F)
    (bound : ℝ) (hbound : ∀ w, ‖F w‖ ≤ bound)
    (hf : Integrable f clockTapeLaw)
    (hmean : Integrable (fun Z => ∫ W, F (src.selected i Z, W) ∂clockTapeLaw) clockTapeLaw)
    (hatCut : ∀ n, ∀ᵐ Z ∂clockTapeLaw, Z ∈ prefixEvent n (src.cuts i n) →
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
    (src : AEPrefixDepartureSource M R B d futureLength offset deadline previous)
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
  have htr := active_reward_transfer src i f F hF 1 hbound hfi hmi (fun n => by
    filter_upwards [src.excursionAtCut i n] with Z hZ
    intro hcut
    dsimp [f, F, tailReward]
    rw [hZ hcut])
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
  filter_upwards [src.offsetSelected i] with Z hoff
  by_cases hZ : i < M Z
  · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left hZ]
    dsimp only [F]
    rw [tailReward_mean hfuture, hoff]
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

theorem measurable_active (src : AEPrefixDepartureSource M R B d futureLength offset deadline previous)
    (i : ℕ) : MeasurableSet {Z | i < M Z} := by
  exact measurableSet_lt measurable_const src.measurableCount

theorem finite_tail_tests
    (src : AEPrefixDepartureSource M R B d futureLength offset deadline previous)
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
  have hdm i : Measurable (d i) := src.measurableOffset i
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
    (src : AEPrefixDepartureSource M R B d futureLength offset deadline previous)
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
    (fun n => by
      filter_upwards [src.excursionAtCut i n] with Z hZ
      intro hcut
      dsimp [smallReward, F, truncatedLength]
      rw [hZ hcut])
  rw [htr]
  calc
    _ ≤ ∫ _ in {Z | i < M Z}, K ∂clockTapeLaw :=
      integral_mono hmean.integrableOn (integrable_const K)
        (fun Z => hmoment (offset (src.selected i Z)))
    _ = K * clockTapeLaw.real {Z | i < M Z} := by simp [mul_comm]

theorem finite_truncated_tests
    (src : AEPrefixDepartureSource M R B d futureLength offset deadline previous)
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
    (src : AEPrefixDepartureSource M R B d futureLength offset deadline previous)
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
    calc
      _ = ∑ i ∈ Finset.range n, clockTapeLaw.real
          {Z | i < M Z ∧ src.selected i Z ∈ E i ∧ t < R i Z} := by
        apply Finset.sum_congr rfl
        intro i _
        apply measureReal_congr
        filter_upwards [src.deadlineSelected i] with Z hZ
        change (i < M Z ∧ B i Z ≤ t ∧ t < R i Z) ↔
          (i < M Z ∧ deadline (src.selected i Z) ≤ t ∧ t < R i Z)
        rw [hZ]
      _ = _ := hh
      _ = _ := by
        apply integral_congr_ae
        have hbind : ∀ᵐ Z ∂clockTapeLaw, ∀ i, deadline (src.selected i Z) = B i Z :=
          ae_all_iff.2 src.deadlineSelected
        filter_upwards [hbind] with Z hZ
        apply Finset.sum_congr rfl
        intro i _
        simp only [E, Set.mem_ofPred_eq, hZ i]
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
    have heq : ∀ i, ∀ᵐ Z ∂clockTapeLaw,
        src.selected i Z ∈ E i ↔ earlierLong R i t Z := by
      intro i
      filter_upwards [src.previousSelected i] with Z hprev
      dsimp [E, earlierLong]
      constructor
      · rintro ⟨j, hj, h⟩
        exact ⟨j, hj, by rwa [hprev j hj] at h⟩
      · rintro ⟨j, hj, h⟩
        exact ⟨j, hj, by rwa [hprev j hj]⟩
    have hh := finite_tail_tests src hfuture hoffset E hm n t
    calc
      _ = ∑ i ∈ Finset.range n, clockTapeLaw.real
          {Z | i < M Z ∧ src.selected i Z ∈ E i ∧ t < R i Z} := by
        apply Finset.sum_congr rfl
        intro i _
        apply measureReal_congr
        filter_upwards [heq i] with Z hZ
        change (i < M Z ∧ earlierLong R i t Z ∧ t < R i Z) ↔
          (i < M Z ∧ src.selected i Z ∈ E i ∧ t < R i Z)
        rw [hZ]
      _ = _ := hh
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.2 heq] with Z hZ
        apply Finset.sum_congr rfl
        intro i _
        simp only [hZ i]
  · intro n t ht
    exact finite_truncated_tests src hfuture hoffset hR0 hfuture0 ht (hmoment t ht) n

/-! Canonical finite count binding. The old module already uses AE cut
coverage; this module also permits every pathwise binding to hold AE. -/

open Collatz.ShortcutPair Collatz.N04StoppedHoldingMoments
open Collatz.N04DepartureLawTransfer

local instance aeDepartureMeasurableState : MeasurableSpace State := ⊤
local instance aeDepartureMeasurableSingletonState : MeasurableSingletonClass State :=
  ⟨fun _ => trivial⟩
local instance aeDepartureCountableState : Countable State :=
  Function.Injective.countable (f := fun p : State => (p.level, p.offset)) (by
    intro p q h
    rcases p with ⟨s, D⟩
    rcases q with ⟨t, E⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl)

/-- The supplied exceptional cycle is a literal kernel calculation. -/
theorem exceptional_cycle_kernel :
    advance (advance (⟨0, 1⟩ : State) true) true = ⟨0, -1⟩ ∧
    advance (⟨0, -1⟩ : State) false = ⟨1, -1⟩ ∧
    advance (⟨1, -1⟩ : State) true = ⟨0, -1⟩ := by decide

theorem canonicalPath_eq_driverRun (n : ℕ) (Z : Tape) :
    canonicalPath n Z = driverRun advance n (⟨0, 1⟩ : State) Z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [canonicalPath, driverRun_succ_end, ih]

def canonicalAbsorbs (Z : Tape) : Prop := ∃ n, canonicalPath n Z = absorbed

theorem measurableSet_canonicalAbsorbs : MeasurableSet {Z | canonicalAbsorbs Z} := by
  have heq : {Z | canonicalAbsorbs Z} = ⋃ n, {Z | canonicalPath n Z = absorbed} := by
    ext Z
    simp [canonicalAbsorbs]
  rw [heq]
  exact MeasurableSet.iUnion (fun n =>
    measurableSet_eq_fun (measurable_canonicalPath n) measurable_const)

theorem canonicalAbsorbs_ae : ∀ᵐ Z ∂clockTapeLaw, canonicalAbsorbs Z := by
  simpa only [canonicalAbsorbs, canonicalPath_eq_driverRun] using
    N04CanonicalTapeLaw.tape_absorption (⟨0, 1⟩ : State)

def absorptionCandidate (Z : Tape) (n : ℕ) : Prop :=
  canonicalPath n Z = absorbed ∨ (n = 0 ∧ ¬ canonicalAbsorbs Z)

theorem absorptionCandidate_exists (Z : Tape) : ∃ n, absorptionCandidate Z n := by
  by_cases h : canonicalAbsorbs Z
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩

/-- First absorption on absorbing tapes, zero on the null exceptional set.
The totalization does not assert absorption of every deterministic tape. -/
def canonicalAbsorptionTime (Z : Tape) : ℕ := Nat.find (absorptionCandidate_exists Z)

theorem measurable_canonicalAbsorptionTime : Measurable canonicalAbsorptionTime := by
  unfold canonicalAbsorptionTime
  apply measurable_find absorptionCandidate_exists
  intro n
  by_cases hn : n = 0
  · subst n
    have hm : MeasurableSet ({Z | canonicalPath 0 Z = absorbed} ∪
        {Z | canonicalAbsorbs Z}ᶜ) :=
      (measurableSet_eq_fun (measurable_canonicalPath 0) measurable_const).union
      measurableSet_canonicalAbsorbs.compl
    have heq : {Z | absorptionCandidate Z 0} =
        {Z | canonicalPath 0 Z = absorbed} ∪ {Z | canonicalAbsorbs Z}ᶜ := by
      ext Z
      simp [absorptionCandidate]
    rw [heq]
    exact hm
  · have heq : {Z | absorptionCandidate Z n} = {Z | canonicalPath n Z = absorbed} := by
      ext Z
      simp [absorptionCandidate, hn]
    rw [heq]
    exact measurableSet_eq_fun (measurable_canonicalPath n) measurable_const

theorem canonicalAbsorptionTime_hits (Z : Tape) (hZ : canonicalAbsorbs Z) :
    canonicalPath (canonicalAbsorptionTime Z) Z = absorbed := by
  have h := Nat.find_spec (absorptionCandidate_exists Z)
  rcases h with h | h
  · exact h
  · exact (h.2 hZ).elim

def canonicalFiniteDepartureCount (Z : Tape) : ℕ :=
  canonicalDepartureCount (canonicalAbsorptionTime Z) Z

theorem measurable_canonicalFiniteDepartureCount : Measurable canonicalFiniteDepartureCount := by
  have hm : Measurable (fun p : Tape × ℕ => canonicalDepartureCount p.2 p.1) :=
    measurable_from_prod_countable_left (fun n =>
      (show Measurable (fun Z : Tape => canonicalDepartureCount n Z) from
        measurable_canonicalDepartureCount n))
  exact hm.comp (measurable_id.prodMk measurable_canonicalAbsorptionTime)

theorem canonicalPath_absorbed_add (n m : ℕ) (Z : Tape)
    (hn : canonicalPath n Z = absorbed) : canonicalPath (n + m) Z = absorbed := by
  induction m with
  | zero => simpa using hn
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega, canonicalPath, ih, advance_absorbed]

theorem canonicalDepartureCount_absorbed_add (n m : ℕ) (Z : Tape)
    (hn : canonicalPath n Z = absorbed) :
    canonicalDepartureCount (n + m) Z = canonicalDepartureCount n Z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega,
      canonicalDepartureCount_succ, ih, canonicalPath_absorbed_add n m Z hn]
    simp [canonicalDeparture, absorbed]

theorem canonicalDeparture_le_one (p : State) : canonicalDeparture p ≤ 1 := by
  unfold canonicalDeparture
  split_ifs <;> omega

theorem canonical_cut_exists_before (N i : ℕ) (Z : Tape)
    (hi : i < canonicalDepartureCount N Z) :
    ∃ n < N, Z ∈ canonicalDepartureCut i n := by
  induction N with
  | zero => simp [canonicalDepartureCount] at hi
  | succ N ih =>
    by_cases h : i < canonicalDepartureCount N Z
    · obtain ⟨n, hn, hcut⟩ := ih h
      exact ⟨n, by omega, hcut⟩
    · have hb := canonicalDeparture_le_one (canonicalPath N Z)
      rw [canonicalDepartureCount_succ] at hi
      refine ⟨N, by omega, ?_⟩
      change canonicalDepartureCount N Z = i ∧ canonicalDeparture (canonicalPath N Z) = 1
      constructor <;> omega

def exceptionalTape (n : ℕ) : Bool :=
  if n < 2 then true else decide (n % 2 = 1)

theorem exceptionalTape_cycle (k : ℕ) :
    canonicalPath (2 + 2 * k) exceptionalTape = (⟨0, -1⟩ : State) := by
  induction k with
  | zero =>
    simp [canonicalPath, exceptionalTape, advance]
  | succ k ih =>
    have hb0 : exceptionalTape (2 + 2 * k) = false := by
      simp [exceptionalTape, show ¬(2 + 2 * k < 2) by omega]
    have hb1 : exceptionalTape (2 + 2 * k + 1) = true := by
      simp [exceptionalTape, show ¬(2 + 2 * k + 1 < 2) by omega,
        show (2 + 2 * k + 1) % 2 = 1 by omega]
    rw [show 2 + 2 * (k + 1) = (2 + 2 * k + 1) + 1 by omega,
      canonicalPath, canonicalPath, ih, hb0, hb1]
    rw [exceptional_cycle_kernel.2.1, exceptional_cycle_kernel.2.2]

theorem exceptionalTape_count_unbounded (k : ℕ) :
    k + 1 ≤ canonicalDepartureCount (3 + 2 * k) exceptionalTape := by
  induction k with
  | zero =>
    have h := canonicalDepartureCount_mono exceptionalTape (show 1 ≤ 3 + 2 * 0 by omega)
    dsimp only at h
    have hone : canonicalDepartureCount 1 exceptionalTape = 1 := by
      rw [canonicalDepartureCount, Finset.sum_range_one]
      decide
    rw [hone] at h
    simpa using h
  | succ k ih =>
    have hm := canonicalDepartureCount_mono exceptionalTape
      (show 3 + 2 * k ≤ 2 + 2 * (k + 1) by omega)
    dsimp only at hm
    have hc : canonicalDeparture (canonicalPath (2 + 2 * (k + 1)) exceptionalTape) = 1 := by
      rw [exceptionalTape_cycle]
      norm_num [canonicalDeparture]
    have hs := canonicalDepartureCount_succ (2 + 2 * (k + 1)) exceptionalTape
    rw [hc] at hs
    have hn : 3 + 2 * (k + 1) = (2 + 2 * (k + 1)) + 1 := by omega
    rw [hn, hs]
    omega

/-- Exact pointwise coverage by a finite natural count fails for the
exceptional periodic tape. This is an encoding obstruction, not a failure
of the canonical probability statement. -/
theorem no_pointwise_finite_departure_count :
    ¬ ∃ M : Tape → ℕ, ∀ i, (⋃ n, canonicalDepartureCut i n) = {Z | i < M Z} := by
  rintro ⟨M, hM⟩
  let i := M exceptionalTape
  have hi : i < canonicalDepartureCount (3 + 2 * i) exceptionalTape :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (exceptionalTape_count_unbounded i)
  obtain ⟨n, _, hn⟩ := canonical_cut_exists_before _ _ _ hi
  have hmem : exceptionalTape ∈ ⋃ n, canonicalDepartureCut i n := mem_iUnion.2 ⟨n, hn⟩
  rw [hM i] at hmem
  exact (Nat.lt_irrefl i) hmem

theorem canonicalCount_le_final (n : ℕ) (Z : Tape) (hZ : canonicalAbsorbs Z) :
    canonicalDepartureCount n Z ≤ canonicalFiniteDepartureCount Z := by
  by_cases hn : n ≤ canonicalAbsorptionTime Z
  · exact canonicalDepartureCount_mono Z hn
  · have heq : n = canonicalAbsorptionTime Z + (n - canonicalAbsorptionTime Z) := by omega
    rw [heq, canonicalDepartureCount_absorbed_add _ _ Z (canonicalAbsorptionTime_hits Z hZ)]
    exact le_rfl

/-- The literal canonical cuts cover the actual finite count almost surely.
This proves the AE active-union input, without any M or M² moment premise. -/
theorem canonical_activeUnion_ae (i : ℕ) :
    (⋃ n, prefixEvent n (canonicalCutCylinder i n)) =ᵐ[clockTapeLaw]
      {Z | i < canonicalFiniteDepartureCount Z} := by
  filter_upwards [canonicalAbsorbs_ae] with Z hZ
  change (Z ∈ ⋃ n, prefixEvent n (canonicalCutCylinder i n)) ↔ i < canonicalFiniteDepartureCount Z
  simp only [← canonicalDepartureCut_eq_prefixEvent, Set.mem_iUnion]
  constructor
  · rintro ⟨n, hcut⟩
    have hn := canonicalCount_le_final (n + 1) Z hZ
    change canonicalDepartureCount n Z = i ∧ canonicalDeparture (canonicalPath n Z) = 1 at hcut
    rw [canonicalDepartureCount_succ, hcut.1, hcut.2] at hn
    omega
  · intro hi
    obtain ⟨n, _, hn⟩ := canonical_cut_exists_before (canonicalAbsorptionTime Z) i Z hi
    exact ⟨n, hn⟩

end
end Collatz.N04AEDepartureLawTransfer
