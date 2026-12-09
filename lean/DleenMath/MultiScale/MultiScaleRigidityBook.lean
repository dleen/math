import DleenMath.MultiScale.TwoScaleCovering
import DleenMath.MultiScale.TwoScaleLogGauge
import DleenMath.MultiScale.CartierFiveSlot
import DleenMath.MultiScale.MixedFiveSlotCantor

/-!
# Multi-scale preimage rigidity on the circle

Polynomial-logarithmic gauge non-nullity forces full Hausdorff dimension. A closed nonempty
multi-scale set and its absolutely normal part are both non-null at degree `A.card - 1`. For five-slot survivors,
the same rigidity holds in the two pure classes, while the mixed examples have exact
dimension `1 / N` and the Dirichlet covering floor applies to all survivors.
-/

namespace DleenMath.MultiScale.MultiScaleRigidityBook

open Set Metric MeasureTheory
open DleenMath.MultiScale.TwoScaleCovering DleenMath.MultiScale.TwoScaleLogGauge
open DleenMath.MultiScale.CartierFiveSlot DleenMath.MultiScale.MixedFiveSlotCantor
open scoped ENNReal NNReal

/-- The degree-`k` polynomial-logarithmic gauge, with a nonnegative logarithmic factor. -/
noncomputable def polyLogGauge (k : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t * (1 + max 0 (Real.log (1 / t))) ^ k

/-- Zero Hausdorff content for the degree-`k` polynomial-logarithmic gauge. -/
def IsPolyLogGaugeNull (k : ℕ) (E : Set CircleT) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (U : ℕ → Set CircleT) (r : ℕ → ℝ),
      (∀ n, 0 ≤ r n) ∧ (E ⊆ ⋃ n, U n) ∧
      (∀ n, ∀ x ∈ U n, ∀ y ∈ U n, dist x y ≤ r n) ∧
      Summable (fun n => polyLogGauge k (r n)) ∧ ∑' n, polyLogGauge k (r n) < ε

private lemma polyLogGauge_zero (k : ℕ) : polyLogGauge k 0 = 0 := by
  simp [polyLogGauge]

private lemma polyLogGauge_nonneg (k : ℕ) (t : ℝ) : 0 ≤ polyLogGauge k t := by
  by_cases ht : t ≤ 0
  · simp [polyLogGauge, ht]
  · rw [polyLogGauge, if_neg ht]
    exact mul_nonneg (le_of_not_ge ht) (pow_nonneg (by positivity) _)

private lemma le_polyLogGauge (k : ℕ) (t : ℝ) : t ≤ polyLogGauge k t := by
  by_cases ht : t ≤ 0
  · simp [polyLogGauge, ht]
  · rw [polyLogGauge, if_neg ht]
    simpa using
      mul_le_mul_of_nonneg_left (one_le_pow₀ (le_add_of_nonneg_right (le_max_left 0 _)) (n := k))
        (le_of_not_ge ht)

private lemma polyLogGauge_of_pos_le_one (k : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    polyLogGauge k t = t * (1 + Real.log (1 / t)) ^ k := by
  rw [polyLogGauge, if_neg ht.not_ge, max_eq_right (Real.log_nonneg ((one_le_div ht).2 ht1))]

theorem isPolyLogGaugeNull_mono {k : ℕ} {E F : Set CircleT} (hEF : E ⊆ F)
    (hF : IsPolyLogGaugeNull k F) : IsPolyLogGaugeNull k E := by
  intro ε hε
  obtain ⟨U, r, hr, hcov, hdiam, hsum, hlt⟩ := hF ε hε
  exact ⟨U, r, hr, hEF.trans hcov, hdiam, hsum, hlt⟩

/-- A countable cover indexed by an encodable type can be padded with empty sets. -/
private lemma polyLogGaugeNull_of_cover {ι : Type*} [Encodable ι] {k : ℕ} {E : Set CircleT}
    {ε : ℝ} (U : ι → Set CircleT) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hcov : E ⊆ ⋃ i, U i) (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ r i)
    (hsum : Summable fun i => polyLogGauge k (r i)) (hlt : ∑' i, polyLogGauge k (r i) < ε) :
    ∃ (V : ℕ → Set CircleT) (s : ℕ → ℝ),
      (∀ n, 0 ≤ s n) ∧ (E ⊆ ⋃ n, V n) ∧
      (∀ n, ∀ x ∈ V n, ∀ y ∈ V n, dist x y ≤ s n) ∧
      Summable (fun n => polyLogGauge k (s n)) ∧ ∑' n, polyLogGauge k (s n) < ε := by
  classical
  let e := Encodable.equivRangeEncode ι
  let V (n : ℕ) := if hn : n ∈ Set.range (@Encodable.encode ι _) then U (e.symm ⟨n, hn⟩) else ∅
  let s (n : ℕ) := if hn : n ∈ Set.range (@Encodable.encode ι _) then r (e.symm ⟨n, hn⟩) else 0
  have hcost : HasSum (fun n => polyLogGauge k (s n)) (∑' i, polyLogGauge k (r i)) := by
    have h := (e.symm.hasSum_iff).2 hsum.hasSum
    have hsub : HasSum ((fun n => polyLogGauge k (s n)) ∘ Subtype.val)
        (∑' i, polyLogGauge k (r i)) := h.congr_fun fun n => by
      simp only [Function.comp_apply, s, dif_pos n.property]
    refine (hasSum_subtype_iff_indicator.mp hsub).congr_fun fun n => ?_
    by_cases hn : n ∈ Set.range (@Encodable.encode ι _)
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn]
      simp only [s, dif_neg hn, polyLogGauge_zero]
  refine ⟨V, s, fun n => ?_, ?_, ?_, hcost.summable, hcost.tsum_eq ▸ hlt⟩
  · dsimp [s]
    split_ifs with hn
    · exact hr _
    · exact le_rfl
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    have hn : Encodable.encode i ∈ Set.range (@Encodable.encode ι _) := ⟨i, rfl⟩
    refine mem_iUnion.mpr ⟨Encodable.encode i, ?_⟩
    simpa only [V, dif_pos hn, show (⟨Encodable.encode i, hn⟩ : Set.range (@Encodable.encode ι _)) =
      e i from rfl, e.symm_apply_apply] using hi
  · intro n x hx y hy
    by_cases hn : n ∈ Set.range (@Encodable.encode ι _)
    · simp only [V, dif_pos hn] at hx hy
      simpa only [s, dif_pos hn] using hdiam (e.symm ⟨n, hn⟩) x hx y hy
    · simp only [V, dif_neg hn, mem_empty_iff_false] at hx

/-- Polynomial-logarithmic gauge nullity is stable under countable unions. -/
theorem isPolyLogGaugeNull_iUnion {ι : Type*} [Countable ι] {k : ℕ} {E : ι → Set CircleT}
    (hE : ∀ i, IsPolyLogGaugeNull k (E i)) : IsPolyLogGaugeNull k (⋃ i, E i) := by
  classical
  let := Encodable.ofCountable ι
  intro ε hε
  let budget (n : ℕ) := (ε / 4) * (1 / 2 : ℝ) ^ n
  have hbudget : Summable budget := summable_geometric_two.mul_left _
  have htotal : ∑' n, budget n = ε / 2 := by
    simp only [budget, tsum_mul_left, tsum_geometric_two]
    ring
  choose U r hr hcov hdiam hsum hlt using fun i => hE i (budget (Encodable.encode i)) (by
    dsimp [budget]; positivity)
  have hrows : Summable (fun i => ∑' n, polyLogGauge k (r i n)) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => polyLogGauge_nonneg _ _)
      (fun i => (hlt i).le) (hbudget.comp_injective Encodable.encode_injective)
  have hcost : Summable (fun p : ι × ℕ => polyLogGauge k (r p.1 p.2)) :=
    (summable_prod_of_nonneg (fun _ => polyLogGauge_nonneg _ _)).2 ⟨hsum, hrows⟩
  refine polyLogGaugeNull_of_cover (fun p : ι × ℕ => U p.1 p.2) (fun p => r p.1 p.2)
    (fun p => hr p.1 p.2) ?_ (fun p => hdiam p.1 p.2) hcost ?_
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov i hi)
    exact mem_iUnion.mpr ⟨(i, n), hn⟩
  · rw [hcost.tsum_prod]
    calc
      ∑' i, ∑' n, polyLogGauge k (r i n) ≤ ∑' i, budget (Encodable.encode i) :=
        hrows.tsum_le_tsum (fun i => (hlt i).le) (hbudget.comp_injective Encodable.encode_injective)
      _ ≤ ∑' n, budget n := (hbudget.comp_injective Encodable.encode_injective).tsum_le_tsum_of_inj
        Encodable.encode Encodable.encode_injective (fun n _ => by dsimp [budget]; positivity)
        (fun _ => le_rfl) hbudget
      _ < ε := by rw [htotal]; linarith

theorem isLogGaugeNull_iff_isPolyLogGaugeNull_one {E : Set CircleT} :
    IsLogGaugeNull E ↔ IsPolyLogGaugeNull 1 E := by
  have h (t : ℝ) : polyLogGauge 1 t = logGauge t := by
    rcases le_or_gt t 0 with ht | ht
    · simp [polyLogGauge, logGauge, ht]
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [polyLogGauge_of_pos_le_one 1 ht ht1, pow_one, logGauge_of_pos_le_one ht ht1]
    · have hlog := Real.log_nonpos (by positivity : 0 ≤ 1 / t) ((div_le_one ht).2 ht1.le)
      rw [polyLogGauge, if_neg ht.not_ge, max_eq_left hlog, add_zero, one_pow, mul_one,
        logGauge_of_gt_one ht1]
  simp only [IsLogGaugeNull, IsPolyLogGaugeNull, h]

private lemma polyLogGauge_le_const_mul_rpow (k : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Icc (0 : ℝ) 1, polyLogGauge k r ≤ C * r ^ σ := by
  let η : ℝ := (1 - σ) / (k + 1)
  have hη : 0 < η := div_pos (sub_pos.mpr hσ1) (by positivity)
  refine ⟨(1 + 1 / η) ^ (k + 1), by positivity, ?_⟩
  intro r hr
  rcases hr.1.eq_or_lt with hr0 | hr0
  · simp [← hr0, polyLogGauge_zero, Real.zero_rpow hσ0.ne']
  have hinv : 1 ≤ 1 / r := (one_le_div hr0).2 hr.2
  have hpow : 1 ≤ (1 / r) ^ η := Real.one_le_rpow hinv hη.le
  have hbase : 1 + Real.log (1 / r) ≤ (1 + 1 / η) * (1 / r) ^ η := by
    linarith [Real.log_le_rpow_div (zero_le_one.trans hinv) hη,
      show (1 / r) ^ η / η = 1 / η * (1 / r) ^ η by ring]
  have hlog : 1 ≤ 1 + Real.log (1 / r) := le_add_of_nonneg_right (Real.log_nonneg hinv)
  rw [polyLogGauge_of_pos_le_one k hr0 hr.2]
  calc
    r * (1 + Real.log (1 / r)) ^ k ≤ r * ((1 + 1 / η) * (1 / r) ^ η) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hlog (Nat.le_succ _)).trans
        (pow_le_pow_left₀ (zero_le_one.trans hlog) hbase _)) hr0.le
    _ = (1 + 1 / η) ^ (k + 1) * r ^ σ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 / r)]
      push_cast
      rw [show η * (↑k + 1) = 1 - σ by dsimp [η]; field_simp]
      rw [mul_left_comm]
      congr 1
      rw [one_div, Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le]
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr0, show 1 + -(1 - σ) = σ by ring]

private lemma hausdorffMeasure_ne_zero_of_not_isPolyLogGaugeNull {k : ℕ} {E : Set CircleT}
    (hE : ¬ IsPolyLogGaugeNull k E) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    μH[σ] E ≠ 0 := by
  intro hzero
  apply hE
  intro ε hε
  obtain ⟨C, hC, hCbound⟩ := polyLogGauge_le_const_mul_rpow k hσ0 hσ1
  have hbudget : 0 < ε / C := div_pos hε hC
  have hcost (U : Set CircleT) : (⨆ _ : U.Nonempty, ediam U ^ σ) = ediam U ^ σ := by
    by_cases hU : U.Nonempty
    · simp [hU]
    · simp [Set.not_nonempty_iff_eq_empty.mp hU, ENNReal.zero_rpow_of_pos hσ0]
  rw [Measure.hausdorffMeasure_apply] at hzero
  simp_rw [hcost] at hzero
  have hinf : (⨅ (U : ℕ → Set CircleT) (_ : E ⊆ ⋃ n, U n)
        (_ : ∀ n, ediam (U n) ≤ 1), ∑' n, ediam (U n) ^ σ) < ENNReal.ofReal (ε / C) := by
    exact (le_iSup₂_of_le (1 : ℝ≥0∞) zero_lt_one le_rfl).trans_lt
      (hzero ▸ ENNReal.ofReal_pos.mpr hbudget)
  obtain ⟨U, hcov, hdiam, hsum⟩ := by simpa only [iInf_lt_iff] using hinf
  let r (n : ℕ) : ℝ := diam (U n)
  have hfinite : ∀ n, ediam (U n) ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (hdiam n)
  have hsum_finite := ne_top_of_lt (hsum.trans ENNReal.ofReal_lt_top)
  have hpower_sum : Summable (fun n => r n ^ σ) := by
    simpa only [r, Metric.diam, ENNReal.toReal_rpow] using ENNReal.summable_toReal hsum_finite
  have hpower_lt : ∑' n, r n ^ σ < ε / C := by
    simp only [r, Metric.diam, ENNReal.toReal_rpow]
    rw [← ENNReal.tsum_toReal_eq (fun n => ne_top_of_le_ne_top hsum_finite (ENNReal.le_tsum n))]
    exact ENNReal.toReal_lt_of_lt_ofReal hsum
  have hbound (n : ℕ) : polyLogGauge k (r n) ≤ C * r n ^ σ :=
    hCbound _ ⟨diam_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hdiam n)⟩
  have hlog_sum : Summable (fun n => polyLogGauge k (r n)) :=
    Summable.of_nonneg_of_le (fun n => polyLogGauge_nonneg k (r n)) hbound (hpower_sum.mul_left C)
  refine ⟨U, r, fun _ => diam_nonneg, hcov,
    fun n _ hx _ hy => dist_le_diam_of_mem' (hfinite n) hx hy, hlog_sum, ?_⟩
  calc
    ∑' n, polyLogGauge k (r n) ≤ ∑' n, C * r n ^ σ :=
      hlog_sum.tsum_le_tsum hbound (hpower_sum.mul_left C)
    _ = C * ∑' n, r n ^ σ := tsum_mul_left
    _ < ε := (lt_div_iff₀' hC).mp hpower_lt

/-- Every polynomial-logarithmic gauge non-null subset of the circle has dimension one. -/
theorem dimH_eq_one_of_not_isPolyLogGaugeNull {k : ℕ} {E : Set CircleT}
    (hE : ¬ IsPolyLogGaugeNull k E) :
    dimH E = 1 := by
  refine le_antisymm (dimH_le_one E) (le_of_not_gt fun hlt => ?_)
  obtain ⟨σ, hσ_gt, hσ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hσ0 : (0 : ℝ≥0) < σ := by exact_mod_cast (zero_le (a := dimH E)).trans_lt hσ_gt
  have hσ1 : (σ : ℝ) < 1 := by exact_mod_cast hσ_lt
  exact hσ_gt.not_ge (le_dimH_of_hausdorffMeasure_ne_zero
    (hausdorffMeasure_ne_zero_of_not_isPolyLogGaugeNull hE (by exact_mod_cast hσ0) hσ1))

/-- Logarithmic-gauge non-nullity forces positive Hausdorff measure at exponents in `(0, 1)`. -/
theorem hausdorffMeasure_ne_zero_of_not_isLogGaugeNull {E : Set CircleT}
    (hE : ¬ IsLogGaugeNull E) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    μH[σ] E ≠ 0 :=
  hausdorffMeasure_ne_zero_of_not_isPolyLogGaugeNull
    (fun h => hE (isLogGaugeNull_iff_isPolyLogGaugeNull_one.mpr h)) hσ0 hσ1

/-- Every logarithmic-gauge non-null subset of the circle has Hausdorff dimension one. -/
theorem dimH_eq_one_of_not_isLogGaugeNull {E : Set CircleT} (hE : ¬ IsLogGaugeNull E) :
    dimH E = 1 :=
  dimH_eq_one_of_not_isPolyLogGaugeNull
    (fun h => hE (isLogGaugeNull_iff_isPolyLogGaugeNull_one.mpr h))

private lemma continuousAt_polyLogGauge (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (polyLogGauge k) t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    obtain ⟨C, hC, hbound⟩ := polyLogGauge_le_const_mul_rpow k (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    rw [ContinuousAt, polyLogGauge_zero]
    refine squeeze_zero' (g := fun u : ℝ => C * |u| ^ (1 / 2 : ℝ))
      (Filter.Eventually.of_forall (polyLogGauge_nonneg k)) ?_ ?_
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
      rcases le_or_gt u 0 with hu0 | hu0
      · rw [polyLogGauge, if_pos hu0]
        positivity
      · have hu1 : u ≤ 1 := by
          simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu0] at hu
          exact hu.le
        simpa only [abs_of_pos hu0] using hbound u ⟨hu0.le, hu1⟩
    · have hpow := continuous_abs.continuousAt (x := (0 : ℝ)) |>.rpow_const
          (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
      simpa only [abs_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] using
        (hpow.const_mul C).tendsto
  · have hlog : ContinuousAt (fun u : ℝ => Real.log (1 / u)) t :=
      (Real.continuousAt_log (div_ne_zero one_ne_zero h.ne')).comp
        (continuousAt_const.div continuousAt_id h.ne')
    have hformula : ContinuousAt (fun u => u * (1 + max 0 (Real.log (1 / u))) ^ k) t :=
      continuousAt_id.mul ((continuousAt_const.add (continuousAt_const.max hlog)).pow k)
    apply hformula.congr
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr h)] with u hu
    have hu' : 0 < u := Set.mem_Ioi.mp hu
    simp [polyLogGauge, hu'.not_ge]

/-- Each small ball fits a depth whose stars-and-bars cost is bounded by the gauge of its radius. -/
private lemma exists_depth_cost {d : ℕ} (hd : 2 ≤ d) {A : Finset ℕ} (hAne : A.Nonempty)
    {t : ℝ} (ht : 0 < t) (ht1 : 2 * t ≤ 1) :
    ∃ m : ℕ, 2 * t ≤ ((d : ℝ) ^ m)⁻¹ ∧
      ((mulProducts A m).card : ℝ) * ((d : ℝ) ^ m)⁻¹ ≤
        (2 * (d : ℝ) * ((A.card - 1 : ℕ) + 1 / Real.log d) ^ (A.card - 1)) *
          polyLogGauge (A.card - 1) t := by
  let k := A.card - 1
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  let u := Real.log (1 / (2 * t)) / Real.log (d : ℝ)
  have ht2 : 0 < 2 * t := by positivity
  have hu : 0 ≤ u := div_nonneg (Real.log_nonneg ((one_le_div ht2).2 ht1)) hlogd.le
  let m := ⌊u⌋₊
  have hlo := (le_div_iff₀ hlogd).mp (Nat.floor_le hu : (m : ℝ) ≤ u)
  have hhi := (div_lt_iff₀ hlogd).mp (Nat.lt_floor_add_one u)
  have hpow_lo : (d : ℝ) ^ m ≤ 1 / (2 * t) := by
    apply (Real.log_le_log_iff (pow_pos hd0 m) (by positivity)).mp
    rwa [Real.log_pow]
  have hpow_hi : 1 / (2 * t) < (d : ℝ) ^ (m + 1) := by
    apply (Real.log_lt_log_iff (by positivity) (pow_pos hd0 (m + 1))).mp
    rw [Real.log_pow, Nat.cast_succ]
    exact hhi
  have hscale : ((d : ℝ) ^ m)⁻¹ ≤ 2 * (d : ℝ) * t := by
    have h := (div_lt_iff₀ ht2).mp hpow_hi
    apply (inv_le_iff_one_le_mul₀ (pow_pos hd0 m)).2
    rw [pow_succ] at h
    linarith only [h, show (d : ℝ) ^ m * (2 * (d : ℝ) * t) = (d : ℝ) ^ m * d * (2 * t) by ring]
  refine ⟨m, ?_, ?_⟩
  · exact (le_inv_comm₀ ht2 (pow_pos hd0 m)).2 (by simpa only [one_div] using hpow_lo)
  have ht_le : t ≤ 1 := by linarith
  have hlogt : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div ht).2 ht_le)
  have hm : (m : ℝ) ≤ Real.log (1 / t) / Real.log d := by
    apply (le_div_iff₀ hlogd).2
    exact hlo.trans (Real.log_le_log (by positivity) (one_div_le_one_div_of_le ht (by linarith)))
  have hcard : ((mulProducts A m).card : ℝ) ≤ ((m : ℝ) + (k : ℝ)) ^ k := by
    have h := mulProducts_card_le_choose A hAne m
    have hrewrite : m + A.card - 1 = m + k := by have := hAne.card_pos; omega
    rw [hrewrite] at h
    exact_mod_cast h.trans (Nat.choose_le_pow _ _)
  have hbase : (m : ℝ) + (k : ℝ) ≤ ((k : ℝ) + 1 / Real.log d) * (1 + Real.log (1 / t)) := by
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hinv0 : 0 ≤ (1 / Real.log (d : ℝ)) := by positivity
    nlinarith [mul_nonneg hk0 hlogt, show Real.log (1 / t) / Real.log (d : ℝ) =
      (1 / Real.log (d : ℝ)) * Real.log (1 / t) by ring]
  rw [polyLogGauge_of_pos_le_one _ ht ht_le]
  change _ ≤ (2 * (d : ℝ) * ((k : ℝ) + 1 / Real.log d) ^ k) * _
  calc
    _ ≤ (((k : ℝ) + 1 / Real.log d) * (1 + Real.log (1 / t))) ^ k * (2 * (d : ℝ) * t) :=
      mul_le_mul (hcard.trans (pow_le_pow_left₀ (by positivity) hbase _)) hscale (by positivity)
        (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Closed nonempty multi-scale sets have positive polynomial-logarithmic gauge content. -/
theorem not_isPolyLogGaugeNull_of_multiScale {d : ℕ} (hd : 2 ≤ d) {A : Finset ℕ}
    (hAne : A.Nonempty) (hcop : ∀ a ∈ A, Nat.Coprime d a) {B : Set CircleT}
    (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → ∃ a ∈ A, a • x ∈ B) :
    ¬ IsPolyLogGaugeNull (A.card - 1) B := by
  classical
  let k := A.card - 1
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlogd := Real.log_pos hd1
  let C : ℝ := 2 * (d : ℝ) * ((k : ℝ) + 1 / Real.log d) ^ k
  have hC : 0 < C := by dsimp [C]; positivity
  let ε : ℝ := min (1 / 4) (1 / (4 * C))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  intro hnull
  obtain ⟨U, r, hr, hcov, hdiam, hsum, hlt⟩ := hnull ε hε
  let budget (n : ℕ) : ℝ := (ε / 4) * (1 / 2 : ℝ) ^ n
  have hbudget : Summable budget := summable_geometric_two.mul_left _
  have htotal : ∑' n, budget n = ε / 2 := by
    simp only [budget, tsum_mul_left, tsum_geometric_two]
    ring
  have henlarge (n : ℕ) : ∃ t : ℝ, r n < t ∧ 2 * t ≤ 1 ∧
      polyLogGauge k t ≤ polyLogGauge k (r n) + budget n := by
    have hrlt : r n < 1 / 4 := (le_polyLogGauge k _).trans_lt
      ((hsum.le_tsum n (fun i _ => polyLogGauge_nonneg k (r i))).trans_lt
        (hlt.trans_le (min_le_left _ _)))
    obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp (continuousAt_polyLogGauge k (hr n))
      (budget n) (by dsimp [budget]; positivity)
    let δ := min (η / 2) (1 / 4)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
    have hδ_lt : δ < η := (min_le_left _ _).trans_lt (by linarith)
    have hclose := hnear (x := r n + δ) (by simpa [Real.dist_eq, abs_of_pos hδ] using hδ_lt)
    rw [Real.dist_eq, abs_lt] at hclose
    exact ⟨r n + δ, by linarith, by linarith, by linarith [hclose.2]⟩
  choose t ht ht1 hcost using henlarge
  have ht0 n : 0 < t n := (hr n).trans_lt (ht n)
  let V (n : ℕ) := if h : (U n).Nonempty then Metric.ball h.some (t n) else ∅
  have hVopen n : IsOpen (V n) := by
    dsimp [V]
    split_ifs
    · exact isOpen_ball
    · exact isOpen_empty
  have hUV n : U n ⊆ V n := by
    intro x hx
    have hne : (U n).Nonempty := ⟨x, hx⟩
    simp only [V, dif_pos hne, Metric.mem_ball]
    exact (hdiam n x hx hne.some hne.some_mem).trans_lt (ht n)
  obtain ⟨s, hs⟩ := hBclosed.isCompact.elim_finite_subcover V hVopen
    (hcov.trans (Set.iUnion_mono hUV))
  choose m hm hmcost using fun n => exists_depth_cost hd hAne (ht0 n) (ht1 n)
  have hVdiam n (_ : n ∈ s) (x : CircleT) (hx : x ∈ V n) (y : CircleT) (hy : y ∈ V n) :
      dist x y < ((d : ℝ) ^ m n)⁻¹ := by
    by_cases hne : (U n).Nonempty
    · simp only [V, dif_pos hne, Metric.mem_ball] at hx hy
      rw [dist_comm y] at hy
      exact (dist_triangle x hne.some y).trans_lt
        ((add_lt_add hx hy).trans_le (by simpa only [two_mul] using hm n))
    · simp only [V, dif_neg hne, mem_empty_iff_false] at hx
  have hsum_lt : ∑ n ∈ s, polyLogGauge k (t n) < ε + ε / 2 := by
    calc
      _ ≤ ∑ n ∈ s, (polyLogGauge k (r n) + budget n) := Finset.sum_le_sum fun n _ => hcost n
      _ ≤ (∑' n, polyLogGauge k (r n)) + ε / 2 := by
        rw [Finset.sum_add_distrib, ← htotal]
        exact add_le_add (hsum.sum_le_tsum _ fun n _ => polyLogGauge_nonneg _ _)
          (hbudget.sum_le_tsum _ fun n _ => by dsimp [budget]; positivity)
      _ < _ := add_lt_add_left hlt _
  have hlower := multiScale_covering_bound hd hcop hBne hB s V m hs hVdiam
  have hle : (1 : ℝ) ≤ C * ∑ n ∈ s, polyLogGauge k (t n) :=
    hlower.trans (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ => hmcost n)
  have hεC : ε * (4 * C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  nlinarith [mul_lt_mul_of_pos_left hsum_lt hC]

/-- Allowing the identity as an additional branch gives non-nullity at degree `A.card`. -/
theorem not_isPolyLogGaugeNull_of_multiScale_or_mem {d : ℕ} (hd : 2 ≤ d) {A : Finset ℕ}
    (hcop : ∀ a ∈ A, Nat.Coprime d a) {B : Set CircleT} (hBclosed : IsClosed B)
    (hBne : B.Nonempty) (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ ∃ a ∈ A, a • x ∈ B) :
    ¬ IsPolyLogGaugeNull A.card B := by
  have hcop' : ∀ a ∈ insert 1 A, Nat.Coprime d a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Nat.coprime_one_right d
    · exact hcop a ha
  have hB' (x : CircleT) (hx : d • x ∈ B) : ∃ a ∈ insert 1 A, a • x ∈ B := by
    rcases hB x hx with hx | ⟨a, ha, hax⟩
    · exact ⟨1, Finset.mem_insert_self _ _, by simpa only [one_nsmul] using hx⟩
    · exact ⟨a, Finset.mem_insert_of_mem ha, hax⟩
  intro hnull
  apply not_isPolyLogGaugeNull_of_multiScale hd ⟨1, Finset.mem_insert_self _ _⟩ hcop'
    hBclosed hBne hB'
  intro ε hε
  obtain ⟨U, r, hr, hcov, hdiam, hsum, hlt⟩ := hnull ε hε
  have hk : (insert 1 A).card - 1 ≤ A.card := by
    have := Finset.card_insert_le (a := 1) (s := A)
    omega
  have hle n : polyLogGauge ((insert 1 A).card - 1) (r n) ≤ polyLogGauge A.card (r n) := by
    by_cases hn : r n ≤ 0
    · simp [polyLogGauge, hn]
    · simp only [polyLogGauge, if_neg hn]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_right (le_max_left 0 _)) hk) (hr n)
  have hsum' := Summable.of_nonneg_of_le (fun n => polyLogGauge_nonneg _ (r n)) hle hsum
  exact ⟨U, r, hr, hcov, hdiam, hsum', (hsum'.tsum_le_tsum hle hsum).trans_lt hlt⟩

private noncomputable def alignedWordCount (b : ℕ) (w : List ℕ) (x : CircleT) (r M : ℕ) : ℕ :=
  ((Finset.range M).filter fun i =>
    ∀ j : Fin w.length, baseDigitT b x (r + i * w.length + j.val) = w[j]).card

private def deviantAligned (b : ℕ) (w : List ℕ) (r : ℕ) (δ : ℝ) : Set CircleT :=
  {x | ∀ M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧
    δ * (M : ℝ) ≤ |(alignedWordCount b w x r M : ℝ) - (M : ℝ) * ((b : ℝ) ^ w.length)⁻¹|}

/-- The limsup of deviant aligned blocks has arbitrarily small polynomial-logarithmic covers.
The cylinder counting and digit readout follow `TwoScaleLogGauge.isLogGaugeNull_bad_aligned`. -/
private lemma isPolyLogGaugeNull_bad_aligned (k : ℕ) {b : ℕ} (hb : 2 ≤ b) (w : List ℕ)
    (hw_dig : ∀ d ∈ w, d < b) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsPolyLogGaugeNull k (deviantAligned b w r δ) := by
  classical
  set L := w.length
  set B := b ^ L
  have hB1 : 1 ≤ B := Nat.one_le_pow L b (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  -- Encode the word `w` as a single integer `wCode < b^L`.
  let encodeList : List ℕ → ℕ := fun ls => ls.foldl (fun acc d => acc * b + d) 0
  have henc_lt : ∀ ls : List ℕ, (∀ d ∈ ls, d < b) → encodeList ls < b ^ ls.length := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil => intro _; simp [encodeList]
    | append_singleton ls d ih =>
      intro hdig
      have hls : encodeList ls < b ^ ls.length := ih fun x hx => hdig x (by simp [hx])
      have hd : d < b := hdig d (by simp)
      dsimp [encodeList] at hls ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton, pow_succ]
      nlinarith
  have henc_digit : ∀ (ls : List ℕ), (∀ d ∈ ls, d < b) → ∀ j : Fin ls.length,
      (encodeList ls / b ^ (ls.length - 1 - j.val)) % b = ls[j] := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil => intro _ j; exact Fin.elim0 j
    | append_singleton ls d ih =>
      intro hdig j
      have hd : d < b := hdig d (by simp)
      have hls_dig : ∀ x ∈ ls, x < b := fun x hx => hdig x (by simp [hx])
      have hval : encodeList (ls ++ [d]) = encodeList ls * b + d := by
        simp [encodeList]
      rw [hval]
      by_cases hj : j.val = ls.length
      · have hexp : (ls ++ [d]).length - 1 - j.val = 0 := by simp [hj]
        rw [hexp, pow_zero, Nat.div_one, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd]
        simp [hj]
      · have hjlt : j.val < ls.length := by have := j.isLt; simp at this; omega
        have hexp : (ls ++ [d]).length - 1 - j.val = (ls.length - 1 - j.val) + 1 := by simp; omega
        rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul, mul_comm (encodeList ls) b,
          Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hd, add_zero]
        have hget : (ls ++ [d])[j] = ls[j.val]'hjlt := List.getElem_append_left hjlt
        rw [hget]
        exact ih hls_dig ⟨j.val, hjlt⟩
  let wCode : Fin B := ⟨encodeList w, henc_lt w hw_dig⟩
  -- For each `M : ℕ`, define the finite set `badCyl M : Finset (Fin (b ^ (r + M * L)))`
  -- of bad cylinders at level `K = r + M * L`.
  let blockOf (M : ℕ) (u : Fin (b ^ (r + M * L))) (i : Fin M) : Fin B :=
    ⟨(u.val / b ^ ((M - 1 - i.val) * L)) % B, Nat.mod_lt _ (pow_pos (by omega) L)⟩
  let badCyl (M : ℕ) : Finset (Fin (b ^ (r + M * L))) :=
    Finset.univ.filter fun u =>
      δ * (M : ℝ) ≤ |((Finset.univ.filter fun i : Fin M => blockOf M u i = wCode).card : ℝ) -
        (M : ℝ) * (B : ℝ)⁻¹|
  -- Inject each cylinder into `Fin (b ^ r) × (Fin M → Fin B)` using its prefix and aligned blocks.
  have hbad_card : ∀ M : ℕ, ((badCyl M).card : ℝ) ≤
      2 * (b : ℝ) ^ (r + M * L) * Real.exp (-((min 1 (δ / 2)) ^ 2) * (M : ℝ)) := by
    intro M
    let toPair (u : Fin (b ^ (r + M * L))) : Fin (b ^ r) × (Fin M → Fin B) :=
      (⟨u.val / b ^ (M * L), by
        have hlt : u.val < b ^ r * b ^ (M * L) := by simpa [pow_add] using u.isLt
        exact Nat.div_lt_of_lt_mul (mul_comm (b ^ r) (b ^ (M * L)) ▸ hlt)⟩,
       blockOf M u)
    have htoPair_inj : Function.Injective toPair := by
      -- Prove by induction on `M` that `u < b ^ (r + M * L)` is determined by `u / b^(M*L)` and `blockOf M u`.
      intro u₁ u₂ hpair
      have hhead : u₁.val / b ^ (M * L) = u₂.val / b ^ (M * L) :=
        congrArg (fun p => p.1.val) hpair
      have hblk : ∀ i : Fin M, (u₁.val / b ^ ((M - 1 - i.val) * L)) % B =
          (u₂.val / b ^ ((M - 1 - i.val) * L)) % B := fun i =>
        congrArg (fun p => (p.2 i).val) hpair
      apply Fin.ext
      -- Prove `u₁.val / b ^ ((M - k) * L) = u₂.val / b ^ ((M - k) * L)` by induction on `k ≤ M`.
      have hstep : ∀ k ≤ M, u₁.val / b ^ ((M - k) * L) = u₂.val / b ^ ((M - k) * L) := by
        intro k
        induction k with
        | zero => intro _; simpa using hhead
        | succ k ihk =>
          intro hkM
          have hprev := ihk (by omega)
          have h1 : (M - k) * L = (M - (k + 1)) * L + L := by
            have : M - k = (M - (k + 1)) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          have hdiv1 : u₁.val / b ^ ((M - (k + 1)) * L) / B = u₁.val / b ^ ((M - k) * L) := by
            rw [Nat.div_div_eq_div_mul, ← pow_add, ← h1]
          have hdiv2 : u₂.val / b ^ ((M - (k + 1)) * L) / B = u₂.val / b ^ ((M - k) * L) := by
            rw [Nat.div_div_eq_div_mul, ← pow_add, ← h1]
          have hmod_eq : u₁.val / b ^ ((M - (k + 1)) * L) % B =
              u₂.val / b ^ ((M - (k + 1)) * L) % B := by
            have h := hblk ⟨k, hkM⟩
            have heq : M - 1 - k = M - (k + 1) := by omega
            simpa [heq] using h
          have ha := Nat.div_add_mod (u₁.val / b ^ ((M - (k + 1)) * L)) B
          have hb' := Nat.div_add_mod (u₂.val / b ^ ((M - (k + 1)) * L)) B
          rw [hdiv1, hprev, ← hdiv2] at ha
          omega
      simpa using hstep M le_rfl
    let badF : Finset (Fin M → Fin B) :=
      Finset.univ.filter fun f : Fin M → Fin B =>
        δ * (M : ℝ) ≤ |((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
          (M : ℝ) * (B : ℝ)⁻¹|
    have hmaps : Set.MapsTo toPair (badCyl M : Set _)
        ((Finset.univ ×ˢ badF : Finset (Fin (b ^ r) × (Fin M → Fin B))) : Set _) := by
      intro u hu
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, badCyl, badF,
        Finset.mem_filter, toPair] at hu ⊢
      exact hu
    have hcard_nat : (badCyl M).card ≤ b ^ r * badF.card := by
      have h1 := Finset.card_le_card_of_injOn toPair hmaps (htoPair_inj.injOn)
      simpa [Finset.card_product, Finset.card_univ, Fintype.card_fin] using h1
    have hch := chernoff_fin_count hB1 wCode M hδ
    have hcard_R : ((badCyl M).card : ℝ) ≤ (b : ℝ) ^ r * (badF.card : ℝ) := by exact_mod_cast hcard_nat
    calc ((badCyl M).card : ℝ)
        ≤ (b : ℝ) ^ r * (badF.card : ℝ) := hcard_R
      _ ≤ (b : ℝ) ^ r * (2 * (B : ℝ) ^ M * Real.exp (-((min 1 (δ / 2)) ^ 2) * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hch (by positivity)
      _ = 2 * (b : ℝ) ^ (r + M * L) * Real.exp (-((min 1 (δ / 2)) ^ 2) * (M : ℝ)) := by
          dsimp [B]; rw [pow_add, mul_comm M L, pow_mul]; push_cast; ring
  -- Show every point `x` whose `M`-block count deviates by `≥ δ M` lies in some cylinder `u ∈ badCyl M`.
  let cylSet (M : ℕ) (u : Fin (b ^ (r + M * L))) : Set CircleT :=
    (fun t : ℝ => (t : CircleT)) ''
      Set.Ico ((u.val : ℝ) / (b : ℝ) ^ (r + M * L)) (((u.val + 1 : ℕ) : ℝ) / (b : ℝ) ^ (r + M * L))
  have hcyl_diam : ∀ (M : ℕ) (u : Fin (b ^ (r + M * L))),
      ∀ x ∈ cylSet M u, ∀ y ∈ cylSet M u, dist x y ≤ ((b : ℝ) ^ (r + M * L))⁻¹ := by
    intro M u x hx y hy
    rcases hx with ⟨s, hs, rfl⟩
    rcases hy with ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    have hsub : (s : CircleT) - (t : CircleT) = ((s - t : ℝ) : CircleT) :=
      (QuotientAddGroup.mk_sub _ s t).symm
    rw [hsub]
    calc ‖((s - t : ℝ) : CircleT)‖ ≤ |s - t| := norm_mk_le_abs (s - t)
      _ ≤ ((b : ℝ) ^ (r + M * L))⁻¹ := by
        have hdiff : (((u.val + 1 : ℕ) : ℝ) / (b : ℝ) ^ (r + M * L)) -
            ((u.val : ℝ) / (b : ℝ) ^ (r + M * L)) = ((b : ℝ) ^ (r + M * L))⁻¹ := by
          push_cast; rw [← sub_div]; ring_nf
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hmem_badCyl (M : ℕ) (x : CircleT)
      (hdev : δ * (M : ℝ) ≤ |(alignedWordCount b w x r M : ℝ) - (M : ℝ) * (B : ℝ)⁻¹|) :
      ∃ u ∈ badCyl M, x ∈ cylSet M u := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    let t₀ : ℝ := Int.fract t
    have ht₀_eq : (t₀ : CircleT) = (t : CircleT) := by
      change QuotientAddGroup.mk t₀ = QuotientAddGroup.mk t
      rw [QuotientAddGroup.eq]
      refine ⟨⌊t⌋, ?_⟩
      change (⌊t⌋ : ℤ) • (1 : ℝ) = -Int.fract t + t; rw [zsmul_eq_mul, mul_one, Int.fract]; ring
    have ht₀_nn : 0 ≤ t₀ := Int.fract_nonneg t
    have ht₀_lt : t₀ < 1 := Int.fract_lt_one t
    set K := r + M * L
    let uval : ℕ := ⌊(b : ℝ) ^ K * t₀⌋₊
    have hu_lt : uval < b ^ K := by
      have h1 : (b : ℝ) ^ K * t₀ < ((b ^ K : ℕ) : ℝ) := by
        push_cast; nlinarith [pow_pos hb_pos K]
      exact (Nat.floor_lt (mul_nonneg (pow_pos hb_pos K).le ht₀_nn)).mpr h1
    let u : Fin (b ^ K) := ⟨uval, hu_lt⟩
    have hu_lo : (uval : ℝ) / (b : ℝ) ^ K ≤ t₀ := by
      rw [div_le_iff₀ (pow_pos hb_pos K), mul_comm]
      exact Nat.floor_le (mul_nonneg (pow_pos hb_pos K).le ht₀_nn)
    have hu_hi : t₀ < ((uval + 1 : ℕ) : ℝ) / (b : ℝ) ^ K := by
      rw [lt_div_iff₀ (pow_pos hb_pos K), mul_comm]
      push_cast
      exact Nat.lt_floor_add_one ((b : ℝ) ^ K * t₀)
    -- Show `blockOf M u i = wCode ↔ ∀ j : Fin L, baseDigitT b (t₀ : CircleT) (r + i * L + j) = w[j]`.
    have hblock_iff : ∀ i : Fin M,
        blockOf M u i = wCode ↔
          ∀ j : Fin L, baseDigitT b (t₀ : CircleT) (r + i.val * L + j.val) = w[j] := by
      intro i
      -- Both sides compare `L` base-`b` digits!
      have hdig : ∀ j : Fin L,
          baseDigitT b (t₀ : CircleT) (r + i.val * L + j.val) =
            ((blockOf M u i).val / b ^ (L - 1 - j.val)) % b := by
        intro j
        rw [baseDigitT_mk]
        have hkj : r + i.val * L + j.val < K := by
          have hi := i.isLt; have hj := j.isLt
          dsimp [K]
          have : (i.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L hi
          nlinarith
        rw [baseDigit_of_cylinder hb hkj hu_lo hu_hi]
        dsimp [blockOf, u]
        have hexp : K - 1 - (r + i.val * L + j.val) = (M - 1 - i.val) * L + (L - 1 - j.val) := by
          have hi := i.isLt; have hj := j.isLt
          dsimp [K]
          have h1 : (M - 1 - i.val) * L + i.val * L + L = M * L := by
            have : (M - 1 - i.val) + i.val + 1 = M := by omega
            calc (M - 1 - i.val) * L + i.val * L + L
                = ((M - 1 - i.val) + i.val + 1) * L := by ring
              _ = M * L := by rw [this]
          omega
        rw [hexp, pow_add, ← Nat.div_div_eq_div_mul]
        -- `((x / b^s) % b^L) / b^t % b = (x / b^s / b^t) % b` since `t + 1 ≤ L`!
        set X := uval / b ^ ((M - 1 - i.val) * L)
        set texp := L - 1 - j.val
        have htexp_lt : texp + 1 ≤ L := by omega
        have hB_fac : B = b ^ (L - texp) * b ^ texp := by
          dsimp [B]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hmod_div : (X % B) / b ^ texp % b = (X / b ^ texp) % b := by
          have hE_pos : 0 < b ^ texp := pow_pos (by omega) texp
          have h1 : X % B = ((X / b ^ texp) % b ^ (L - texp)) * b ^ texp + X % b ^ texp := by
            rw [hB_fac]
            have := Nat.div_add_mod X (b ^ texp)
            have := Nat.div_add_mod (X / b ^ texp) (b ^ (L - texp))
            have := Nat.div_add_mod X (b ^ (L - texp) * b ^ texp)
            have hdiv : X / (b ^ (L - texp) * b ^ texp) = (X / b ^ texp) / b ^ (L - texp) := by
              rw [mul_comm (b ^ (L - texp)), ← Nat.div_div_eq_div_mul]
            have hlt1 : X % b ^ texp < b ^ texp := Nat.mod_lt X hE_pos
            have hlt2 : (X / b ^ texp) % b ^ (L - texp) < b ^ (L - texp) :=
              Nat.mod_lt _ (pow_pos (by omega) _)
            nlinarith
          rw [h1, add_comm, Nat.add_mul_div_right _ _ hE_pos, Nat.div_eq_of_lt (Nat.mod_lt X hE_pos), zero_add]
          have hdvd : b ∣ b ^ (L - texp) := dvd_pow_self b (by omega)
          exact Nat.mod_mod_of_dvd (X / b ^ texp) hdvd
        exact hmod_div.symm
      constructor
      · intro hbw j
        rw [hdig j, hbw]
        exact henc_digit w hw_dig j
      · intro hall
        apply Fin.ext
        -- Two numbers `< b^L` with identical base-`b` digits are equal!
        have heq_dig : ∀ j : Fin L,
            ((blockOf M u i).val / b ^ (L - 1 - j.val)) % b =
              (wCode.val / b ^ (L - 1 - j.val)) % b := by
          intro j
          rw [← hdig j, hall j, ← henc_digit w hw_dig j]
        have hstep : ∀ k ≤ L, (blockOf M u i).val / b ^ (L - k) = wCode.val / b ^ (L - k) := by
          intro k
          induction k with
          | zero =>
            intro _
            rw [Nat.sub_zero, Nat.div_eq_of_lt (blockOf M u i).isLt, Nat.div_eq_of_lt wCode.isLt]
          | succ k ihk =>
            intro hkL
            have hprev := ihk (by omega)
            have h1 : L - k = (L - (k + 1)) + 1 := by omega
            have hdiv1 : (blockOf M u i).val / b ^ (L - (k + 1)) / b =
                (blockOf M u i).val / b ^ (L - k) := by
              rw [Nat.div_div_eq_div_mul, ← pow_succ, ← h1]
            have hdiv2 : wCode.val / b ^ (L - (k + 1)) / b = wCode.val / b ^ (L - k) := by
              rw [Nat.div_div_eq_div_mul, ← pow_succ, ← h1]
            have hmod := heq_dig ⟨k, hkL⟩
            have heq' : L - 1 - k = L - (k + 1) := by omega
            rw [heq'] at hmod
            have ha := Nat.div_add_mod ((blockOf M u i).val / b ^ (L - (k + 1))) b
            have hb' := Nat.div_add_mod (wCode.val / b ^ (L - (k + 1))) b
            rw [hdiv1, hprev, ← hdiv2] at ha
            omega
        simpa using hstep L le_rfl
    have hcard_eq : (Finset.univ.filter fun i : Fin M => blockOf M u i = wCode).card =
        alignedWordCount b w (t : CircleT) r M := by
      unfold alignedWordCount
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_range.mpr i.isLt, ?_⟩
        rw [← ht₀_eq]
        exact (hblock_iff i).mp hi.2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hblock_iff ⟨i, hi.1⟩).mpr ?_⟩
        rw [ht₀_eq]
        exact hi.2
    refine ⟨u, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ u, by simpa only [hcard_eq] using hdev⟩
    · exact ⟨t₀, ⟨hu_lo, hu_hi⟩, ht₀_eq⟩
  let c : ℝ := (min 1 (δ / 2)) ^ 2
  have hc : 0 < c := sq_pos_of_pos (lt_min one_pos (by linarith))
  let D : ℝ := 1 + (r + (L : ℝ)) * Real.log b
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hlogb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg hb1
  let radius (M : ℕ) := ((b : ℝ) ^ (r + M * L))⁻¹
  let cost (M : ℕ) := ((badCyl M).card : ℝ) * polyLogGauge k (radius M)
  have hcost_nonneg (M : ℕ) : 0 ≤ cost M :=
    mul_nonneg (Nat.cast_nonneg _) (polyLogGauge_nonneg _ _)
  have hcost_sum : Summable cost := by
    have hgeom : Summable (fun M : ℕ => (2 * D ^ k * Real.exp c) *
        (((M + 1 : ℕ) : ℝ) ^ k * Real.exp (-c * ((M + 1 : ℕ) : ℝ)))) :=
      ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k hc)).mul_left _
    refine Summable.of_nonneg_of_le hcost_nonneg (fun M => ?_) hgeom
    have hpow := pow_pos hb_pos (r + M * L)
    have hradius1 : radius M ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
    have hbase : 1 + ((r + M * L : ℕ) : ℝ) * Real.log (b : ℝ) ≤ D * (M + 1) := by
      dsimp [D]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hlogb),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hlogb]
    have hcancel : ((badCyl M).card : ℝ) * radius M ≤ 2 * Real.exp (-c * (M : ℝ)) := by
      dsimp [radius]
      rw [← div_eq_mul_inv, div_le_iff₀ hpow]
      simpa only [c, mul_assoc, mul_left_comm, mul_comm] using hbad_card M
    dsimp only [cost]
    rw [polyLogGauge_of_pos_le_one k (inv_pos.mpr hpow) hradius1, ← mul_assoc,
      show 1 / radius M = (b : ℝ) ^ (r + M * L) by simp [radius], Real.log_pow]
    calc
      _ ≤ (2 * Real.exp (-c * (M : ℝ))) * (D * (M + 1)) ^ k :=
        mul_le_mul hcancel (pow_le_pow_left₀ (by positivity) hbase _) (by positivity) (by positivity)
      _ = _ := by
        push_cast
        rw [mul_pow, show -c * (M : ℝ) = c + -c * ((M : ℝ) + 1) by ring, Real.exp_add]
        ring
  intro ε hε
  obtain ⟨M₀, htail⟩ := Filter.eventually_atTop.mp
    ((tendsto_sum_nat_add cost).eventually (gt_mem_nhds hε))
  let I := Σ M : ℕ, ↥(badCyl (M + M₀))
  let U (i : I) := cylSet (i.1 + M₀) i.2.val
  let rad (i : I) := radius (i.1 + M₀)
  have hrow (M : ℕ) : (∑' u : ↥(badCyl (M + M₀)), polyLogGauge k (radius (M + M₀))) =
      cost (M + M₀) := by
    rw [tsum_fintype]
    simp [cost, nsmul_eq_mul]
  have htail_sum := (summable_nat_add_iff M₀).2 hcost_sum
  have hall : Summable (fun i : I => polyLogGauge k (rad i)) :=
    (summable_sigma_of_nonneg (fun _ => polyLogGauge_nonneg _ _)).2
      ⟨fun _ => (hasSum_fintype _).summable, htail_sum.congr fun M => (hrow M).symm⟩
  let := Encodable.ofCountable I
  refine polyLogGaugeNull_of_cover U rad (fun M => by dsimp [rad, radius]; positivity) ?_
    (fun i => hcyl_diam (i.1 + M₀) i.2.val) hall ?_
  · intro x hx
    obtain ⟨M, hM, hdev⟩ := (show x ∈ deviantAligned b w r δ from hx) M₀
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hM
    have hindex : M = m + M₀ := hm.trans (Nat.add_comm _ _)
    clear hm
    subst M
    obtain ⟨u, hu, hxu⟩ := hmem_badCyl (m + M₀) x (by simpa [L, B] using hdev)
    exact mem_iUnion.mpr ⟨⟨m, ⟨u, hu⟩⟩, hxu⟩
  · rw [hall.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
    simp_rw [rad, hrow]
    exact htail M₀ le_rfl

private lemma isPolyLogGaugeNull_not_word_normal (k : ℕ) {b : ℕ} (hb : 2 ≤ b) (w : List ℕ)
    (hwL : 0 < w.length) (hw_dig : ∀ d ∈ w, d < b) :
    IsPolyLogGaugeNull k {x : CircleT |
      ¬ Filter.Tendsto (fun N : ℕ => (blockCount b w x N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (((b : ℝ) ^ w.length)⁻¹))} := by
  classical
  set L := w.length
  set p : ℝ := ((b : ℝ) ^ L)⁻¹
  have hsub : {x : CircleT |
      ¬ Filter.Tendsto (fun N : ℕ => (blockCount b w x N : ℝ) / (N : ℝ)) Filter.atTop (nhds p)} ⊆
      ⋃ m : ℕ, ⋃ r : Fin L, deviantAligned b w r.val (1 / (4 * ((m + 1 : ℕ) : ℝ))) := by
    intro x hx
    rw [Set.mem_ofPred_eq, Metric.tendsto_atTop] at hx
    push Not at hx
    obtain ⟨ε, hε_pos, hinf⟩ := hx
    -- Pick `m : ℕ` so `1 / (m + 1) ≤ ε`.
    set m : ℕ := Nat.ceil (1 / ε)
    have hm_le : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ε := by
      have h1 : 1 / ε ≤ ((m + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil (1 / ε)
        push_cast; linarith
      rw [div_le_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
      rwa [mul_one_div_cancel hε_pos.ne'] at h2
    -- Eventual control on every residue class gives a common threshold.
    by_contra hnone
    simp only [mem_iUnion, deviantAligned, mem_ofPred_eq, not_exists] at hnone
    have hfin_r : ∀ r : Fin L, ∃ M₀ : ℕ, ∀ M ≥ M₀,
        |(alignedWordCount b w x r.val M : ℝ) - (M : ℝ) * p| <
          (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (M : ℝ) := by
      intro r
      have h := hnone m r
      push Not at h
      exact h
    choose M₀ hM₀ using hfin_r
    let Mmax : ℕ := Finset.univ.sup M₀
    let N₀ : ℕ := max (Mmax * L + L) (4 * L * (m + 1) + 1)
    obtain ⟨N, hN_ge, hN_dev⟩ := hinf N₀
    set M : ℕ := N / L
    have hM_ge : ∀ r : Fin L, M₀ r ≤ M := fun r => by
      have h1 : M₀ r ≤ Mmax := Finset.le_sup (f := M₀) (Finset.mem_univ r)
      have h2 : Mmax * L ≤ N := by
        have := le_trans (le_max_left _ _) hN_ge; omega
      exact h1.trans ((Nat.le_div_iff_mul_le hwL).mpr h2)
    have hML_le : M * L ≤ N := Nat.div_mul_le_self N L
    have hN_lt : N < (M + 1) * L := by
      have h1 := Nat.div_add_mod N L
      have h2 := Nat.mod_lt N hwL
      dsimp [M]; nlinarith
    -- Decompose `blockCount b w x N` into `r < L` aligned counts of length `M` plus remainder `< L`.
    have hdecomp : |(blockCount b w x N : ℝ) -
        ∑ r : Fin L, (alignedWordCount b w x r.val M : ℝ)| ≤ (L : ℝ) := by
      let S_all := (Finset.range N).filter fun k =>
        ∀ j : Fin L, baseDigitT b x (k + j.val) = w[j]
      let S_main := (Finset.range (M * L)).filter fun k =>
        ∀ j : Fin L, baseDigitT b x (k + j.val) = w[j]
      have hmain_eq : (S_main.card : ℝ) = ∑ r : Fin L, (alignedWordCount b w x r.val M : ℝ) := by
        have hnat : S_main.card = ∑ r : Fin L, alignedWordCount b w x r.val M := by
          unfold alignedWordCount
          have hbi : S_main = Finset.univ.biUnion (fun r : Fin L =>
              ((Finset.range M).filter fun i =>
                ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).image
                (fun i => r.val + i * L)) := by
            ext k
            simp only [S_main, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
              Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨hk, hdig⟩
              refine ⟨⟨k % L, Nat.mod_lt k hwL⟩, k / L, ⟨?_, ?_⟩, ?_⟩
              · exact (Nat.div_lt_iff_lt_mul hwL).mpr hk
              · intro j
                have hkeq : k % L + k / L * L = k := by
                  rw [mul_comm, add_comm]; exact Nat.div_add_mod k L
                rw [hkeq]; exact hdig j
              · rw [mul_comm, add_comm]; exact Nat.div_add_mod k L
            · rintro ⟨r, i, ⟨hi, hdig⟩, rfl⟩
              refine ⟨?_, hdig⟩
              have hr := r.isLt
              nlinarith
          rw [hbi, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun r _ => Finset.card_image_of_injective _ ?_
            intro i₁ i₂ heq
            have : i₁ * L = i₂ * L := Nat.add_left_cancel heq
            exact Nat.eq_of_mul_eq_mul_right hwL this
          · intro r₁ _ r₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro k hk₁ hk₂
            rcases Finset.mem_image.mp hk₁ with ⟨i₁, _, rfl⟩
            rcases Finset.mem_image.mp hk₂ with ⟨i₂, _, heq⟩
            apply hne; apply Fin.ext
            have h1 := congrArg (· % L) heq
            simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₁.isLt,
              Nat.mod_eq_of_lt r₂.isLt] at h1
            exact h1.symm
        exact_mod_cast hnat
      have hsub : S_main ⊆ S_all := Finset.filter_subset_filter _ (Finset.range_mono hML_le)
      have hdiff_le : S_all.card - S_main.card ≤ L := by
        have h1 : S_all \ S_main ⊆ Finset.Ico (M * L) N := by
          intro k hk
          rw [Finset.mem_sdiff] at hk
          have hk1 := (Finset.mem_filter.mp hk.1).1
          rw [Finset.mem_range] at hk1
          have hk2 : ¬ k < M * L := fun hlt =>
            hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (Finset.mem_filter.mp hk.1).2⟩)
          exact Finset.mem_Ico.mpr ⟨by omega, hk1⟩
        have h2 : (S_all \ S_main).card ≤ (Finset.Ico (M * L) N).card := Finset.card_le_card h1
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Ico] at h2
        have hN_sub : N - M * L ≤ L := by
          have : (M + 1) * L = M * L + L := by ring
          omega
        omega
      have hcard_ge : S_main.card ≤ S_all.card := Finset.card_le_card hsub
      rw [← hmain_eq]
      change |(S_all.card : ℝ) - (S_main.card : ℝ)| ≤ (L : ℝ)
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hcard_ge))]
      have : ((S_all.card - S_main.card : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdiff_le
      rwa [Nat.cast_sub hcard_ge] at this
    let aligned (r : Fin L) : ℝ := (alignedWordCount b w x r.val M : ℝ) - (M : ℝ) * p
    let τ : ℝ := 1 / (4 * ((m + 1 : ℕ) : ℝ))
    have hsum : |∑ r : Fin L, aligned r| ≤ (L : ℝ) * (τ * M) := by
      calc
        _ ≤ ∑ r : Fin L, |aligned r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin L, τ * M := Finset.sum_le_sum fun r _ => (hM₀ r M (hM_ge r)).le
        _ = _ := by simp [nsmul_eq_mul]
    have hML_R : (M : ℝ) * (L : ℝ) ≤ N := by exact_mod_cast hML_le
    have hrest : (N : ℝ) - (M : ℝ) * L ≤ L := by
      have h : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * L := by exact_mod_cast hN_lt.le
      push_cast at h
      linarith
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega)))
    have htail : |(M : ℝ) * (L : ℝ) * p - N * p| ≤ (L : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hML_R hp0))]
      nlinarith [mul_le_mul hrest hp1 (by positivity) (Nat.cast_nonneg (α := ℝ) L)]
    have hτ0 : 0 ≤ τ := by positivity
    have htotal : |(blockCount b w x N : ℝ) - (N : ℝ) * p| ≤ 2 * (L : ℝ) + τ * N := by
      let a : ℝ := (blockCount b w x N : ℝ) -
        ∑ r : Fin L, (alignedWordCount b w x r.val M : ℝ)
      let c : ℝ := (M : ℝ) * (L : ℝ) * p - N * p
      have heq : (blockCount b w x N : ℝ) - (N : ℝ) * p = a + (∑ r, aligned r) + c := by
        dsimp [a, aligned, c]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hML_R hτ0
      linarith only [abs_add_le (a + (∑ r, aligned r)) c, abs_add_le a (∑ r, aligned r),
        hdecomp, hsum, htail, hmul,
        show (L : ℝ) * (τ * M) = τ * (M * (L : ℝ)) by ring]
    have hNlarge : 4 * (L : ℝ) * ((m + 1 : ℕ) : ℝ) < N := by
      exact_mod_cast (show 4 * L * (m + 1) < N by
        have := (le_max_right (Mmax * L + L) _).trans hN_ge
        omega)
    have hN_pos : (0 : ℝ) < N := (by positivity : (0 : ℝ) ≤ 4 * (L : ℝ) * ((m + 1 : ℕ) : ℝ)).trans_lt hNlarge
    have hgap : (L : ℝ) < τ * N := by
      dsimp [τ]
      rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
      simpa only [mul_left_comm (L : ℝ) 4, mul_assoc] using hNlarge
    have htolerance : 4 * τ ≤ ε := by
      convert hm_le using 1
      dsimp [τ]
      field_simp
    rw [Real.dist_eq] at hN_dev
    have hdev : ε * (N : ℝ) ≤ |(blockCount b w x N : ℝ) - N * p| := by
      apply (le_div_iff₀ hN_pos).1
      have hratio : |(blockCount b w x N : ℝ) - N * p| / N =
          |(blockCount b w x N : ℝ) / N - p| := by
        have h := abs_div ((blockCount b w x N : ℝ) - N * p) (N : ℝ)
        rw [abs_of_pos hN_pos, sub_div, mul_div_cancel_left₀ _ hN_pos.ne'] at h
        exact h.symm
      exact hratio ▸ hN_dev
    linarith only [htotal, hgap, hdev, mul_le_mul_of_nonneg_right htolerance hN_pos.le]
  refine isPolyLogGaugeNull_mono hsub (isPolyLogGaugeNull_iUnion fun m =>
    isPolyLogGaugeNull_iUnion fun r => ?_)
  exact isPolyLogGaugeNull_bad_aligned k hb w hw_dig r.val (by positivity)

/-- The non-absolutely-normal points on the circle are null for every polynomial-logarithmic gauge. -/
theorem isPolyLogGaugeNull_not_absolutelyNormal (k : ℕ) :
    IsPolyLogGaugeNull k {x : CircleT | ¬ IsAbsolutelyNormal x} := by
  let I := { bw : ℕ × List ℕ // 2 ≤ bw.1 ∧ 0 < bw.2.length ∧ ∀ a ∈ bw.2, a < bw.1 }
  let E (i : I) : Set CircleT := {x |
    ¬ Filter.Tendsto (fun N : ℕ => (blockCount i.val.1 i.val.2 x N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (((i.val.1 : ℝ) ^ i.val.2.length)⁻¹))}
  refine isPolyLogGaugeNull_mono (F := ⋃ i, E i) ?_
    (isPolyLogGaugeNull_iUnion fun i =>
      isPolyLogGaugeNull_not_word_normal k i.property.1 i.val.2 i.property.2.1 i.property.2.2)
  intro x hx
  simp only [mem_ofPred_eq, IsAbsolutelyNormal, IsNormalInBase] at hx
  push Not at hx
  obtain ⟨b, hb, w, hwL, hw, h⟩ := hx
  exact mem_iUnion.mpr ⟨⟨(b, w), hb, hwL, hw⟩, h⟩

private lemma not_isPolyLogGaugeNull_inter_absolutelyNormal {k : ℕ} {E : Set CircleT}
    (hE : ¬ IsPolyLogGaugeNull k E) : ¬ IsPolyLogGaugeNull k (E ∩ {x | IsAbsolutelyNormal x}) := by
  intro hnormal
  let U (b : Bool) : Set CircleT :=
    if b then E ∩ {x | IsAbsolutelyNormal x} else {x | ¬ IsAbsolutelyNormal x}
  apply hE (isPolyLogGaugeNull_mono (F := ⋃ b, U b) ?_ (isPolyLogGaugeNull_iUnion fun b => ?_))
  · intro x hx
    by_cases hn : IsAbsolutelyNormal x
    · exact mem_iUnion.mpr ⟨true, by simp [U, hx, hn]⟩
    · exact mem_iUnion.mpr ⟨false, by simp [U, hn]⟩
  · cases b
    · exact isPolyLogGaugeNull_not_absolutelyNormal k
    · exact hnormal

/-- Multi-scale preimage closure gives gauge non-nullity and dimension one, including on
its absolutely normal part. -/
theorem multiScale_full_rigidity {d : ℕ} (hd : 2 ≤ d) {A : Finset ℕ} (hAne : A.Nonempty)
    (hcop : ∀ a ∈ A, Nat.Coprime d a) {B : Set CircleT} (hBclosed : IsClosed B)
    (hBne : B.Nonempty) (hB : ∀ x : CircleT, d • x ∈ B → ∃ a ∈ A, a • x ∈ B) :
    (¬ IsPolyLogGaugeNull (A.card - 1) B) ∧ dimH B = 1 ∧
    (¬ IsPolyLogGaugeNull (A.card - 1) (B ∩ {x | IsAbsolutelyNormal x})) ∧
    dimH (B ∩ {x | IsAbsolutelyNormal x}) = 1 := by
  have hnull := not_isPolyLogGaugeNull_of_multiScale hd hAne hcop hBclosed hBne hB
  have hnormal := not_isPolyLogGaugeNull_inter_absolutelyNormal hnull
  exact ⟨hnull, dimH_eq_one_of_not_isPolyLogGaugeNull hnull,
    hnormal, dimH_eq_one_of_not_isPolyLogGaugeNull hnormal⟩

private lemma not_isLogGaugeNull_inter_absolutelyNormal {E : Set CircleT}
    (hE : ¬ IsLogGaugeNull E) : ¬ IsLogGaugeNull (E ∩ {x | IsAbsolutelyNormal x}) :=
  fun h => not_isPolyLogGaugeNull_inter_absolutelyNormal
    (fun h' => hE (isLogGaugeNull_iff_isPolyLogGaugeNull_one.mpr h'))
    (isLogGaugeNull_iff_isPolyLogGaugeNull_one.mp h)

private lemma not_subset_countable_beurlingCarleson {E : Set CircleT}
    (hE : ¬ IsLogGaugeNull E) :
    ¬ ∃ F : ℕ → Set CircleT, (∀ k, IsBeurlingCarleson (F k)) ∧ E ⊆ ⋃ k, F k := by
  rintro ⟨F, hF, hsub⟩
  exact hE (isLogGaugeNull_mono hsub
    (isLogGaugeNull_iUnion fun k => isLogGaugeNull_of_beurlingCarleson (hF k)))

private lemma not_isLogGaugeNull_of_pure_fiveSlotSurvivor {K : Set CircleT}
    (hK : IsClosed K) (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K)
    (hpure : AntipodalFree K ∨ Symmetric K) : ¬ IsLogGaugeNull K :=
  hpure.elim (not_isLogGaugeNull_of_antipodalFree hK hKne hsurv)
    (not_isLogGaugeNull_of_symmetric hK hKne hsurv)

private lemma twoScale_logGauge_nonnull {d e : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d e)
    {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B) : ¬ IsLogGaugeNull B := by
  have hcop' (a : ℕ) (ha : a ∈ ({e} : Finset ℕ)) : Nat.Coprime d a := by
    rwa [Finset.mem_singleton.mp ha]
  have hB' (x : CircleT) (hx : d • x ∈ B) : x ∈ B ∨ ∃ a ∈ ({e} : Finset ℕ), a • x ∈ B :=
    (hB x hx).imp id fun he => ⟨e, Finset.mem_singleton_self e, he⟩
  intro hnull
  exact not_isPolyLogGaugeNull_of_multiScale_or_mem hd hcop' hBclosed hBne hB'
    (by simpa only [Finset.card_singleton] using isLogGaugeNull_iff_isPolyLogGaugeNull_one.mp hnull)

/-- The absolutely normal part of a closed nonempty two-scale set has dimension one. -/
theorem dimH_inter_absolutelyNormal_eq_one_of_twoScale {d e : ℕ} (hd : 2 ≤ d)
    (hcop : Nat.Coprime d e) {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B) :
    dimH (B ∩ {x | IsAbsolutelyNormal x}) = 1 :=
  dimH_eq_one_of_not_isLogGaugeNull
    (not_isLogGaugeNull_inter_absolutelyNormal (twoScale_logGauge_nonnull hd hcop hBclosed hBne hB))

/-- No countable union of Beurling–Carleson sets covers the absolutely normal part. -/
theorem inter_absolutelyNormal_not_subset_countable_beurlingCarleson_of_twoScale
    {d e : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d e) {B : Set CircleT}
    (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B) :
    ¬ ∃ E : ℕ → Set CircleT, (∀ k, IsBeurlingCarleson (E k)) ∧
      B ∩ {x | IsAbsolutelyNormal x} ⊆ ⋃ k, E k :=
  not_subset_countable_beurlingCarleson
    (not_isLogGaugeNull_inter_absolutelyNormal (twoScale_logGauge_nonnull hd hcop hBclosed hBne hB))

/-- The absolutely normal part of a closed nonempty pure five-slot survivor has dimension one. -/
theorem dimH_inter_absolutelyNormal_eq_one_of_pure_fiveSlotSurvivor {K : Set CircleT}
    (hK : IsClosed K) (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K)
    (hpure : AntipodalFree K ∨ Symmetric K) :
    dimH (K ∩ {x | IsAbsolutelyNormal x}) = 1 :=
  dimH_eq_one_of_not_isLogGaugeNull (not_isLogGaugeNull_inter_absolutelyNormal
    (not_isLogGaugeNull_of_pure_fiveSlotSurvivor hK hKne hsurv hpure))

/-- Exact dimension, logarithmic-gauge non-nullity, and Beurling–Carleson exclusion for
two-scale sets, with exact dimension and logarithmic-gauge non-nullity on the normal part. -/
theorem twoScale_four_pillar_rigidity {d e : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d e)
    {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B) :
    dimH B = 1 ∧ ¬ IsLogGaugeNull B ∧
      (¬ ∃ E : ℕ → Set CircleT, (∀ k, IsBeurlingCarleson (E k)) ∧ B ⊆ ⋃ k, E k) ∧
      ¬ IsLogGaugeNull (B ∩ {x | IsAbsolutelyNormal x}) ∧
      dimH (B ∩ {x | IsAbsolutelyNormal x}) = 1 := by
  have hnull := twoScale_logGauge_nonnull hd hcop hBclosed hBne hB
  have hnormal := not_isLogGaugeNull_inter_absolutelyNormal hnull
  exact ⟨dimH_eq_one_of_not_isLogGaugeNull hnull, hnull,
    not_subset_countable_beurlingCarleson hnull, hnormal,
    dimH_eq_one_of_not_isLogGaugeNull hnormal⟩

/-- Multi-scale preimage closure yields dimension one and the finite-cover product bound. -/
theorem multiScale_rigidity_theorem {d : ℕ} (hd : 2 ≤ d) {A : Finset ℕ} (hAne : A.Nonempty)
    (hcop : ∀ a ∈ A, Nat.Coprime d a) {B : Set CircleT} (hBclosed : IsClosed B)
    (hBne : B.Nonempty) (hB : ∀ x : CircleT, d • x ∈ B → ∃ a ∈ A, a • x ∈ B) :
    dimH B = 1 ∧
      ∀ {ι : Type*} (s : Finset ι) (J : ι → Set CircleT) (m : ι → ℕ),
        B ⊆ ⋃ i ∈ s, J i →
        (∀ i ∈ s, ∀ x ∈ J i, ∀ y ∈ J i, dist x y < ((d : ℝ) ^ m i)⁻¹) →
        (1 : ℝ) ≤ ∑ i ∈ s, ((mulProducts A (m i)).card : ℝ) * ((d : ℝ) ^ m i)⁻¹ :=
  ⟨(multiScale_full_rigidity hd hAne hcop hBclosed hBne hB).2.1,
    multiScale_covering_bound hd hcop hBne hB⟩

/-- Pure survivor rigidity, the exact-dimensional mixed family, and the universal covering floor. -/
theorem pure_vs_mixed_fiveSlot_phase_transition :
    (∀ {K : Set CircleT}, IsClosed K → K.Nonempty → FiveSlotSurvivor K →
      AntipodalFree K ∨ Symmetric K →
      dimH K = 1 ∧ ¬ IsLogGaugeNull K ∧ ¬ IsBeurlingCarleson K ∧
        dimH (K ∩ {x | IsAbsolutelyNormal x}) = 1) ∧
    (∀ N : ℕ, 2 ≤ N →
      IsCompact (mixedCantorSharp N) ∧ (mixedCantorSharp N).Nonempty ∧
        interior (mixedCantorSharp N) = ∅ ∧ μH[(1 : ℝ)] (mixedCantorSharp N) = 0 ∧
        ReflectionInvariant (mixedCantorSharp N) ∧ RotationInvariant120 (mixedCantorSharp N) ∧
        FiveSlotSurvivor (mixedCantorSharp N) ∧ dimH (mixedCantorSharp N) = (N : ℝ≥0∞)⁻¹ ∧
        (∀ {L : Set CircleT}, IsClosed L → L.Nonempty → FiveSlotSurvivor L →
          L ⊆ mixedCantorSharp N → ¬ AntipodalFree L ∧ ¬ Symmetric L)) ∧
    (∀ {ι : Type*} {K : Set CircleT}, K.Nonempty → FiveSlotSurvivor K →
      ∀ (s : Finset ι) (J : ι → Set CircleT) {δ : ℝ}, 0 ≤ δ →
        K ⊆ ⋃ i ∈ s, J i → (∀ i ∈ s, ∀ x ∈ J i, ∀ y ∈ J i, dist x y ≤ δ) →
        (1 : ℝ) ≤ (48 : ℝ) ^ (s.card + 1) * δ) := by
  refine ⟨?_, ?_, fiveSlotSurvivor_universal_covering_bound⟩
  · intro K hK hKne hsurv hpure
    have hnull := not_isLogGaugeNull_of_pure_fiveSlotSurvivor hK hKne hsurv hpure
    exact ⟨dimH_eq_one_of_not_isLogGaugeNull hnull, hnull,
      fun hBC => hnull (isLogGaugeNull_of_beurlingCarleson hBC),
      dimH_inter_absolutelyNormal_eq_one_of_pure_fiveSlotSurvivor hK hKne hsurv hpure⟩
  · intro N hN
    exact ⟨isCompact_mixedCantorSharp hN, mixedCantorSharp_nonempty hN,
      mixedCantorSharp_interior_eq_empty hN, mixedCantorSharp_hausdorffMeasure_one_eq_zero hN,
      mixedCantorSharp_reflectionInvariant, mixedCantorSharp_rotation120,
      mixedCantorSharp_fiveSlotSurvivor hN, mixedCantorSharp_dimH_eq_inv hN,
      subsurvivor_not_pure_of_subset_mixedCantorSharp hN⟩

end DleenMath.MultiScale.MultiScaleRigidityBook
