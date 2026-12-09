import Collatz.N04ReplicaSecondMoment

/-!+# Literal replica-product decomposition at a fixed physical horizon

All target rewards are the censored actual word scanners. Far contributions
are selected by the earlier replica's first-arrival prefix and the other
replica's count at that prefix, before looking at its later target outcome.
-/

namespace Collatz.N04ReplicaProductDecomposition

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockTypicality
open Collatz.N04HaarCesaroBias Collatz.N04LaggedBiasControl Collatz.N04ReplicaCancellation
open Collatz.N04ReplicaSecondMoment
open scoped BigOperators ENNReal Classical

local instance replicaProductMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance replicaProductBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

def farWordProduct (k q ell ell' : ℕ) (w w' : List Bool) (z : RawState) : ℝ :=
  ∑ n ∈ Finset.range (w.length + 1),
    if wordFirstArrival (w.take n) ell z ∧ q ≤ ell' - wordEpochCount (w'.take n) z then
      cappedBias k (rawWord (w.take n) z) * wordReward k ell' z w'
    else 0

def closeWordProduct (k q ell ell' : ℕ) (w w' : List Bool) (z : RawState) : ℝ :=
  wordReward k ell z w * wordReward k ell' z w' -
    farWordProduct k q ell ell' w w' z - farWordProduct k q ell' ell w' w z

theorem farWordProduct_at_arrival (k q ell ell' : ℕ) (w w' : List Bool) (z : RawState)
    (hA : ∃ n, n ≤ w.length ∧ wordFirstArrival (w.take n) ell z) :
    farWordProduct k q ell ell' w w' z =
      if q ≤ ell' - wordEpochCount (w'.take (wordArrivalTime w ell z)) z then
        wordReward k ell z w * wordReward k ell' z w' else 0 := by
  obtain ⟨n, hn, hfirst⟩ := hA
  rw [wordArrivalTime_of_arrival w ell n z hn hfirst]
  unfold farWordProduct
  rw [Finset.sum_eq_single n]
  · have hr := wordReward_after_arrival k ell (w.take n) (w.drop n) z hfirst
    rw [List.take_append_drop] at hr
    simp only [hfirst, true_and, hr]
  · intro m hm hmn
    have hmle : m ≤ w.length := by have := Finset.mem_range.mp hm; omega
    have hnot : ¬wordFirstArrival (w.take m) ell z := by
      intro hsecond
      exact hmn (wordFirstArrival_take_unique w ell m n z hmle hn hsecond hfirst)
    simp only [hnot, false_and, ite_false]
  · intro hnnot
    exact (hnnot (Finset.mem_range.mpr (by omega))).elim

theorem farWordProduct_no_first_arrival (k q ell ell' : ℕ) (w w' : List Bool) (z : RawState)
    (hA : ¬∃ n, n ≤ w.length ∧ wordFirstArrival (w.take n) ell z) :
    farWordProduct k q ell ell' w w' z = 0 := by
  unfold farWordProduct
  apply Finset.sum_eq_zero
  intro n hn
  have hnot : ¬wordFirstArrival (w.take n) ell z := by
    intro hf
    exact hA ⟨n, by have := Finset.mem_range.mp hn; omega, hf⟩
  simp only [hnot, false_and, ite_false]

theorem farWordProduct_no_second_arrival (k q ell ell' : ℕ) (w w' : List Bool) (z : RawState)
    (hell' : 0 < ell') (hA : ¬∃ n, n ≤ w'.length ∧ wordFirstArrival (w'.take n) ell' z) :
    farWordProduct k q ell ell' w w' z = 0 := by
  have hr := wordReward_no_arrival k ell' w' z hell' hA
  simp only [farWordProduct, hr, mul_zero, ite_self, Finset.sum_const_zero]

theorem arrival_time_spec (w : List Bool) (ell : ℕ) (z : RawState)
    (hA : ∃ n, n ≤ w.length ∧ wordFirstArrival (w.take n) ell z) :
    wordArrivalTime w ell z ≤ w.length ∧
      wordFirstArrival (w.take (wordArrivalTime w ell z)) ell z := by
  obtain ⟨n, hn, hf⟩ := hA
  rw [wordArrivalTime_of_arrival w ell n z hn hf]
  exact ⟨hn, hf⟩

/-- A genuinely far target finishes after the earlier observed arrival;
this is proved from literal count monotonicity, not assumed as an ordering law. -/
theorem far_gap_forces_later_arrival (q ell ell' : ℕ) (w w' : List Bool) (z : RawState)
    (hq : 0 < q)
    (hA : ∃ n, n ≤ w.length ∧ wordFirstArrival (w.take n) ell z)
    (hB : ∃ n, n ≤ w'.length ∧ wordFirstArrival (w'.take n) ell' z)
    (hgap : q ≤ ell' - wordEpochCount (w'.take (wordArrivalTime w ell z)) z) :
    wordArrivalTime w ell z < wordArrivalTime w' ell' z := by
  have hb := arrival_time_spec w' ell' z hB
  have hcount : wordEpochCount (w'.take (wordArrivalTime w' ell' z)) z = ell' := hb.2.2.1
  by_contra hle
  have hc := wordEpochCount_take_mono w' z (show wordArrivalTime w' ell' z ≤
    wordArrivalTime w ell z by omega)
  dsimp at hc
  rw [hcount] at hc
  omega

theorem actual_close_strip_membership (L q ell ell' : ℕ) (w w' : List Bool) (z : RawState)
    (hI : ell ∈ Finset.Icc L (2 * L)) (hI' : ell' ∈ Finset.Icc L (2 * L))
    (hA : ∃ n, n ≤ w.length ∧ wordFirstArrival (w.take n) ell z)
    (hB : ∃ n, n ≤ w'.length ∧ wordFirstArrival (w'.take n) ell' z)
    (hnotA : ¬q ≤ ell' - wordEpochCount (w'.take (wordArrivalTime w ell z)) z)
    (hnotB : ¬q ≤ ell - wordEpochCount (w.take (wordArrivalTime w' ell' z)) z) :
    (ell, ell') ∈ actualClosePairStrips w w' L q z := by
  have ha := arrival_time_spec w ell z hA
  have hb := arrival_time_spec w' ell' z hB
  have hca : wordEpochCount (w.take (wordArrivalTime w ell z)) z = ell := ha.2.2.1
  have hcb : wordEpochCount (w'.take (wordArrivalTime w' ell' z)) z = ell' := hb.2.2.1
  unfold actualClosePairStrips closePairStrips
  by_cases ht : wordArrivalTime w ell z ≤ wordArrivalTime w' ell' z
  · apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨ell, hI, ?_⟩
    unfold closeRow
    apply Finset.mem_product.mpr
    refine ⟨by simp, Finset.mem_inter.mpr ⟨hI', ?_⟩⟩
    apply Finset.mem_Ico.mpr
    have hc := wordEpochCount_take_mono w' z ht
    dsimp at hc
    rw [hcb] at hc
    refine ⟨hc, ?_⟩
    change ell' < wordEpochCount (w'.take (wordArrivalTime w ell z)) z + q
    omega
  · apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨ell', hI', ?_⟩
    unfold closeColumn
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_inter.mpr ⟨hI, ?_⟩, by simp⟩
    apply Finset.mem_Ico.mpr
    have hc := wordEpochCount_take_mono w z (show wordArrivalTime w' ell' z ≤
      wordArrivalTime w ell z by omega)
    dsimp at hc
    rw [hca] at hc
    refine ⟨hc, ?_⟩
    change ell < wordEpochCount (w.take (wordArrivalTime w' ell' z)) z + q
    omega

/-- Outside the two actual close strips the residual product vanishes;
inside them it costs at most one product of bounded literal rewards. -/
theorem closeWordProduct_le_strip (k L q ell ell' : ℕ) (w w' : List Bool) (z : RawState)
    (hL : 0 < L) (hq : 0 < q)
    (hI : ell ∈ Finset.Icc L (2 * L)) (hI' : ell' ∈ Finset.Icc L (2 * L)) :
    closeWordProduct k q ell ell' w w' z ≤
      if (ell, ell') ∈ actualClosePairStrips w w' L q z then ((k : ℝ) + 1) ^ 2 else 0 := by
  have he : 0 < ell := lt_of_lt_of_le hL (Finset.mem_Icc.mp hI).1
  have he' : 0 < ell' := lt_of_lt_of_le hL (Finset.mem_Icc.mp hI').1
  have hB : 0 ≤ ((k : ℝ) + 1) ^ 2 := sq_nonneg _
  have hzero_le : (0 : ℝ) ≤ if (ell, ell') ∈ actualClosePairStrips w w' L q z then
      ((k : ℝ) + 1) ^ 2 else 0 := by split_ifs <;> positivity
  by_cases hA : ∃ n, n ≤ w.length ∧ wordFirstArrival (w.take n) ell z
  · by_cases hA' : ∃ n, n ≤ w'.length ∧ wordFirstArrival (w'.take n) ell' z
    · have hfa := farWordProduct_at_arrival k q ell ell' w w' z hA
      have hfb := farWordProduct_at_arrival k q ell' ell w' w z hA'
      by_cases hg : q ≤ ell' - wordEpochCount (w'.take (wordArrivalTime w ell z)) z
      · have ht := far_gap_forces_later_arrival q ell ell' w w' z hq hA hA' hg
        have hng : ¬q ≤ ell - wordEpochCount (w.take (wordArrivalTime w' ell' z)) z := by
          intro hx
          have hs := far_gap_forces_later_arrival q ell' ell w' w z hq hA' hA hx
          omega
        simp only [closeWordProduct, hfa, hfb, hg, hng, ite_true, ite_false, sub_self]
        exact hzero_le
      · by_cases hg' : q ≤ ell - wordEpochCount (w.take (wordArrivalTime w' ell' z)) z
        · simp only [closeWordProduct, hfa, hfb, hg, hg', ite_true, ite_false, sub_zero]
          have hc : wordReward k ell z w * wordReward k ell' z w' -
              wordReward k ell' z w' * wordReward k ell z w = 0 := by ring
          rw [hc]
          exact hzero_le
        · have hmem := actual_close_strip_membership L q ell ell' w w' z hI hI' hA hA' hg hg'
          simp only [closeWordProduct, hfa, hfb, hg, hg', ite_false, sub_zero, hmem, ite_true]
          calc
            _ ≤ |wordReward k ell z w * wordReward k ell' z w'| := le_abs_self _
            _ = |wordReward k ell z w| * |wordReward k ell' z w'| := abs_mul _ _
            _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) :=
              mul_le_mul (wordReward_abs_le k ell w z) (wordReward_abs_le k ell' w' z)
                (abs_nonneg _) (by positivity)
            _ = _ := by ring
    · simp only [closeWordProduct, wordReward_no_arrival k ell' w' z he' hA', mul_zero,
        farWordProduct_no_second_arrival k q ell ell' w w' z he' hA',
        farWordProduct_no_first_arrival k q ell' ell w' w z hA', sub_self]
      exact hzero_le
  · simp only [closeWordProduct, wordReward_no_arrival k ell w z he hA, zero_mul,
      farWordProduct_no_first_arrival k q ell ell' w w' z hA,
      farWordProduct_no_second_arrival k q ell' ell w' w z he hA, sub_self]
    exact hzero_le

/-- Pathwise close contribution to the complete Cesaro-lag square. This
bound is uniform in both literal words, their physical horizons and offsets. -/
theorem closeWordProduct_double_sum_le (k L q : ℕ) (w w' : List Bool) (z : RawState)
    (hL : 0 < L) (hq : 0 < q) :
    (∑ ell ∈ Finset.Icc L (2 * L), ∑ ell' ∈ Finset.Icc L (2 * L),
      closeWordProduct k q ell ell' w w' z) ≤
      (2 * q * (L + 1) : ℕ) * ((k : ℝ) + 1) ^ 2 := by
  let I := Finset.Icc L (2 * L)
  let S := actualClosePairStrips w w' L q z
  have hB : 0 ≤ ((k : ℝ) + 1) ^ 2 := sq_nonneg _
  have hsum : (∑ ell ∈ I, ∑ ell' ∈ I, closeWordProduct k q ell ell' w w' z) ≤
      ∑ p ∈ I ×ˢ I, if p ∈ S then ((k : ℝ) + 1) ^ 2 else 0 := by
    rw [Finset.sum_product]
    apply Finset.sum_le_sum
    intro ell hell
    apply Finset.sum_le_sum
    intro ell' hell'
    exact closeWordProduct_le_strip k L q ell ell' w w' z hL hq hell hell'
  have hcard : ((I ×ˢ I).filter (fun p => p ∈ S)).card ≤ S.card := by
    apply Finset.card_le_card
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hcount : (∑ p ∈ I ×ˢ I, if p ∈ S then ((k : ℝ) + 1) ^ 2 else 0) ≤
      (S.card : ℝ) * ((k : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
  have hstrip : (S.card : ℝ) ≤ (2 * q * (L + 1) : ℕ) := by
    exact_mod_cast actualClosePairStrips_card_le w w' L q z
  exact (hsum.trans hcount).trans (mul_le_mul_of_nonneg_right hstrip hB)

theorem expect_div_const {S : Type*} (step : S → Bool → S) (n : ℕ) (f : S → ℝ) (c : ℝ) (z : S) :
    Binary.expect step n (fun x => f x / c) z = Binary.expect step n f z / c := by
  simpa only [div_eq_mul_inv, mul_comm] using Binary.expect_smul step c⁻¹ f n z

/-- Independent finite fair-word expectations can be interchanged exactly. -/
theorem expect_commute {S T : Type*} (step : S → Bool → S) (step' : T → Bool → T)
    (n m : ℕ) (F : S → T → ℝ) (z : S) (z' : T) :
    Binary.expect step n (fun x => Binary.expect step' m (F x) z') z =
      Binary.expect step' m (fun y => Binary.expect step n (fun x => F x y) z) z' := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [Binary.expect_succ, Binary.avg]
    rw [ih (step z false), ih (step z true)]
    rw [expect_div_const, Binary.expect_add]

theorem expect_length_congr (n : ℕ) (F G : List Bool → ℝ) (v : List Bool)
    (h : ∀ w, w.length = v.length + n → F w = G w) :
    Binary.expect appendBit n F v = Binary.expect appendBit n G v := by
  induction n generalizing v with
  | zero => exact h v (by omega)
  | succ n ih =>
    simp only [Binary.expect_succ, Binary.avg]
    congr 1
    apply congrArg₂ (· + ·)
    · apply ih
      intro w hw
      apply h
      simp only [appendBit, List.length_append, List.length_singleton] at hw
      omega
    · apply ih
      intro w hw
      apply h
      simp only [appendBit, List.length_append, List.length_singleton] at hw
      omega

theorem expect_take_congr (n H : ℕ) (F G : List Bool → ℝ) (v : List Bool)
    (hn : n ≤ v.length) (h : ∀ w, w.take n = v.take n → F w = G w) :
    Binary.expect appendBit H F v = Binary.expect appendBit H G v := by
  induction H generalizing v with
  | zero => exact h v rfl
  | succ H ih =>
    have htake (b : Bool) : (appendBit v b).take n = v.take n := by
      exact List.take_append_of_le_length hn
    have hlen (b : Bool) : n ≤ (appendBit v b).length := by
      simp only [appendBit, List.length_append, List.length_singleton]
      omega
    have hs (b : Bool) : Binary.expect appendBit H F (appendBit v b) =
        Binary.expect appendBit H G (appendBit v b) := by
      apply ih _ (hlen b)
      intro w hw
      exact h w (hw.trans (htake b))
    simp only [Binary.expect_succ, Binary.avg, hs]

/-- Splitting both literal driver words at the same deterministic raw time
preserves independent suffixes. Their source offset is still shared. -/
theorem joint_expect_split (n m : ℕ) (F : List Bool → List Bool → ℝ) :
    Binary.expect appendBit (n + m) (fun w => Binary.expect appendBit (n + m) (F w) []) [] =
      Binary.expect appendBit n (fun v => Binary.expect appendBit n (fun v' =>
        Binary.expect appendBit m (fun w => Binary.expect appendBit m (F w) v') v) []) [] := by
  rw [Binary.expect_add_time]
  have hinner (v : List Bool) : Binary.expect appendBit m
      (fun w => Binary.expect appendBit (n + m) (F w) []) v =
      Binary.expect appendBit n (fun v' =>
        Binary.expect appendBit m (fun w => Binary.expect appendBit m (F w) v') v) [] := by
    simp only [Binary.expect_add_time]
    exact expect_commute appendBit appendBit m n
      (fun w v' => Binary.expect appendBit m (F w) v') v []
  change Binary.expect appendBit n (fun v => Binary.expect appendBit m
    (fun w => Binary.expect appendBit (n + m) (F w) []) v) [] = _
  simp only [hinner]

def farWordProductAt (k q ell ell' n : ℕ) (w w' : List Bool) (z : RawState) : ℝ :=
  if wordFirstArrival (w.take n) ell z ∧ q ≤ ell' - wordEpochCount (w'.take n) z then
    cappedBias k (rawWord (w.take n) z) * wordReward k ell' z w' else 0

/-- On an actual length-n two-prefix cell, averaging the censored product
over both independent suffixes gives precisely the source conditional reward. -/
theorem farWordProductAt_suffix_expect (k q ell ell' n m : ℕ) (v v' : List Bool) (z : RawState)
    (hq : 0 < q) (hv : v.length = n) (hv' : v'.length = n) :
    Binary.expect appendBit m (fun w => Binary.expect appendBit m
      (fun w' => farWordProductAt k q ell ell' n w w' z) v') v =
      if wordFirstArrival v ell z ∧ q ≤ ell' - wordEpochCount v' z then
        cappedBias k (rawWord v z) *
          finiteEpochReward (cappedBias k) m (ell' - wordEpochCount v' z) (rawWord v' z)
      else 0 := by
  have ht : v.take n = v := by rw [← hv, List.take_length]
  have ht' : v'.take n = v' := by rw [← hv', List.take_length]
  have hinner (w : List Bool) : Binary.expect appendBit m
      (fun w' => farWordProductAt k q ell ell' n w w' z) v' =
      Binary.expect appendBit m (fun w' =>
        if wordFirstArrival (w.take n) ell z ∧ q ≤ ell' - wordEpochCount v' z then
          cappedBias k (rawWord (w.take n) z) * wordReward k ell' z w' else 0) v' := by
    apply expect_take_congr n m _ _ v' (by omega)
    intro w' hw'
    unfold farWordProductAt
    rw [hw', ht']
  simp only [hinner]
  have houter := expect_take_congr n m
    (fun w => Binary.expect appendBit m (fun w' =>
      if wordFirstArrival (w.take n) ell z ∧ q ≤ ell' - wordEpochCount v' z then
        cappedBias k (rawWord (w.take n) z) * wordReward k ell' z w' else 0) v')
    (fun _ => Binary.expect appendBit m (fun w' =>
      if wordFirstArrival v ell z ∧ q ≤ ell' - wordEpochCount v' z then
        cappedBias k (rawWord v z) * wordReward k ell' z w' else 0) v') v (by omega) (by
      intro w hw
      rw [hw, ht])
  rw [houter, Binary.expect_const]
  by_cases hg : wordFirstArrival v ell z ∧ q ≤ ell' - wordEpochCount v' z
  · simp only [hg.1, hg.2, and_self, ite_true]
    rw [Binary.expect_smul, wordReward_suffix_expect k m ell' v' z (by omega)]
  · simp only [hg, ite_false, Binary.expect_const]

def conditionalFarPrefix (k q H ell ell' : ℕ) (v v' : List Bool) (s D : Z2) : ℝ :=
  ∑ h ∈ Finset.range (v'.length + 1), stoppedPrefixProduct k q H ell ell' h v v' s D

theorem conditionalFarPrefix_eq (k q H ell ell' : ℕ) (v v' : List Bool) (s D : Z2) :
    conditionalFarPrefix k q H ell ell' v v' s D =
      if wordFirstArrival v ell (s, D) ∧ q ≤ ell' - wordEpochCount v' (s, D) then
        cappedBias k (rawWord v (s, D)) *
          finiteEpochReward (cappedBias k) H (ell' - wordEpochCount v' (s, D)) (rawWord v' (s, D))
      else 0 := by
  unfold conditionalFarPrefix
  rw [Finset.sum_eq_single (wordEpochCount v' (s, D))]
  · simp only [stoppedPrefixProduct, true_and]
  · intro h _ hne
    have hn : wordEpochCount v' (s, D) ≠ h := Ne.symm hne
    simp only [stoppedPrefixProduct, hn, false_and, and_false, ite_false]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by have := wordEpochCount_le v' (s, D); omega))).elim

theorem continuous_conditionalFarPrefix (k q H ell ell' : ℕ) (v v' : List Bool) (s : Z2) :
    Continuous (conditionalFarPrefix k q H ell ell' v v' s) :=
  continuous_finsetSum _ (fun h _ => continuous_stoppedPrefixProduct k q H ell ell' h v v' s)

theorem conditionalFarPrefix_Haar_odd_zero (k q H ell ell' : ℕ) (v v' : List Bool) (s : Z2)
    (hlen : v.length = v'.length) (hp : k + 1 ≤ q) :
    (∫ x, conditionalFarPrefix k q H ell ell' v v' s (2 * x + 1) ∂haar) = 0 := by
  unfold conditionalFarPrefix
  have hi (h : ℕ) : Integrable
      (fun x : Z2 => stoppedPrefixProduct k q H ell ell' h v v' s (2 * x + 1)) haar :=
    ((continuous_stoppedPrefixProduct k q H ell ell' h v v' s).comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun h _ => hi h)]
  apply Finset.sum_eq_zero
  intro h _
  exact stoppedPrefixProduct_Haar_odd_zero k q H ell ell' h v v' s hlen hp

/-- The finite stopping-cell decomposition is an identity for the actual
two-driver reward, with no selected future-arrival restriction. -/
theorem farWordProductAt_expect_split (k q ell ell' n m : ℕ) (s D : Z2) (hq : 0 < q) :
    Binary.expect appendBit (n + m) (fun w => Binary.expect appendBit (n + m)
      (fun w' => farWordProductAt k q ell ell' n w w' (s, D)) []) [] =
      Binary.expect appendBit n (fun v => Binary.expect appendBit n
        (fun v' => conditionalFarPrefix k q m ell ell' v v' s D) []) [] := by
  rw [joint_expect_split]
  apply expect_length_congr n _ _ []
  intro v hv
  have hvn : v.length = n := by simpa only [List.length_nil, zero_add] using hv
  apply expect_length_congr n _ _ []
  intro v' hv'
  have hvn' : v'.length = n := by simpa only [List.length_nil, zero_add] using hv'
  rw [farWordProductAt_suffix_expect k q ell ell' n m v v' (s, D) hq hvn hvn',
    conditionalFarPrefix_eq]

theorem continuous_word_expect (n : ℕ) (F : List Bool → Z2 → ℝ)
    (hc : ∀ w, Continuous (F w)) (v : List Bool) :
    Continuous (fun D => Binary.expect appendBit n (fun w => F w D) v) := by
  induction n generalizing v with
  | zero => exact hc v
  | succ n ih =>
    exact ((ih (appendBit v false)).add (ih (appendBit v true))).div_const 2

/-- Finite actual-driver expectation commutes with the original Haar
integral. Continuity supplies integrability of its finite family. -/
theorem integral_word_expect (n : ℕ) (F : List Bool → Z2 → ℝ)
    (hc : ∀ w, Continuous (F w)) (v : List Bool) :
    (∫ D, Binary.expect appendBit n (fun w => F w D) v ∂haar) =
      Binary.expect appendBit n (fun w => ∫ D, F w D ∂haar) v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have hi (b : Bool) : Integrable
        (fun D => Binary.expect appendBit n (fun w => F w D) (appendBit v b)) haar :=
      (continuous_word_expect n F hc _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change (∫ D, (Binary.expect appendBit n (fun w => F w D) (appendBit v false) +
      Binary.expect appendBit n (fun w => F w D) (appendBit v true)) / 2 ∂haar) = _
    rw [integral_div]
    have hs := integral_add (hi false) (hi true)
    change (∫ D, Binary.expect appendBit n (fun w => F w D) (appendBit v false) +
      Binary.expect appendBit n (fun w => F w D) (appendBit v true) ∂haar) = _ at hs
    rw [hs, ih, ih]
    rfl

theorem conditionalFarPrefix_word_expect_Haar_odd_zero (k q n m ell ell' : ℕ) (s : Z2)
    (hp : k + 1 ≤ q) :
    (∫ x, Binary.expect appendBit n (fun v => Binary.expect appendBit n
      (fun v' => conditionalFarPrefix k q m ell ell' v v' s (2 * x + 1)) []) [] ∂haar) = 0 := by
  have hc (v v' : List Bool) : Continuous
      (fun x : Z2 => conditionalFarPrefix k q m ell ell' v v' s (2 * x + 1)) :=
    (continuous_conditionalFarPrefix k q m ell ell' v v' s).comp (by fun_prop)
  rw [integral_word_expect n _ (fun v => continuous_word_expect n _ (hc v) []) []]
  have hinner (v : List Bool) :
      (∫ x, Binary.expect appendBit n
        (fun v' => conditionalFarPrefix k q m ell ell' v v' s (2 * x + 1)) [] ∂haar) =
        Binary.expect appendBit n
          (fun v' => ∫ x, conditionalFarPrefix k q m ell ell' v v' s (2 * x + 1) ∂haar) [] :=
    integral_word_expect n _ (hc v) []
  simp only [hinner]
  have heq : Binary.expect appendBit n (fun v => Binary.expect appendBit n
      (fun v' => ∫ x, conditionalFarPrefix k q m ell ell' v v' s (2 * x + 1) ∂haar) []) [] =
      Binary.expect appendBit n (fun _ => (0 : ℝ)) [] := by
    apply expect_length_congr n _ _ []
    intro v hv
    have hvn : v.length = n := by simpa only [List.length_nil, zero_add] using hv
    have heq' : Binary.expect appendBit n
        (fun v' => ∫ x, conditionalFarPrefix k q m ell ell' v v' s (2 * x + 1) ∂haar) [] =
        Binary.expect appendBit n (fun _ => (0 : ℝ)) [] := by
      apply expect_length_congr n _ _ []
      intro v' hv'
      have hvn' : v'.length = n := by simpa only [List.length_nil, zero_add] using hv'
      exact conditionalFarPrefix_Haar_odd_zero k q m ell ell' v v' s (hvn.trans hvn'.symm) hp
    rw [heq', Binary.expect_const]
  rw [heq, Binary.expect_const]

/-- Actual signed far-product contribution for one earlier stopping time.
Its Haar-odd mean is exactly zero at every finite physical horizon. -/
theorem farWordProductAt_Haar_odd_zero (k q H ell ell' n : ℕ) (s : Z2)
    (hn : n ≤ H) (hp : k + 1 ≤ q) :
    (∫ x, Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => farWordProductAt k q ell ell' n w w' (s, 2 * x + 1)) []) [] ∂haar) = 0 := by
  have he : H = n + (H - n) := by omega
  rw [he]
  simp only [farWordProductAt_expect_split k q ell ell' n (H - n) s _ (by omega : 0 < q)]
  exact conditionalFarPrefix_word_expect_Haar_odd_zero k q n (H - n) ell ell' s hp

theorem expect_finite_sum {S I : Type*} (step : S → Bool → S) (n : ℕ)
    (A : Finset I) (F : I → S → ℝ) (z : S) :
    Binary.expect step n (fun x => ∑ i ∈ A, F i x) z =
      ∑ i ∈ A, Binary.expect step n (F i) z := by
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Binary.expect_const]
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Binary.expect_add, ih]

theorem farWordProduct_expect_as_stopping_sum (k q H ell ell' : ℕ) (z : RawState) :
    Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => farWordProduct k q ell ell' w w' z) []) [] =
      ∑ n ∈ Finset.range (H + 1), Binary.expect appendBit H (fun w => Binary.expect appendBit H
        (fun w' => farWordProductAt k q ell ell' n w w' z) []) [] := by
  have heq : Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => farWordProduct k q ell ell' w w' z) []) [] =
      Binary.expect appendBit H (fun w => Binary.expect appendBit H
        (fun w' => ∑ n ∈ Finset.range (H + 1), farWordProductAt k q ell ell' n w w' z) []) [] := by
    apply expect_length_congr H _ _ []
    intro w hw
    have hlen : w.length = H := by simpa only [List.length_nil, zero_add] using hw
    congr 1
    funext w'
    simp only [farWordProduct, farWordProductAt, hlen]
  rw [heq]
  simp only [expect_finite_sum]

theorem farWordProduct_Haar_odd_zero (k q H ell ell' : ℕ) (s : Z2) (hp : k + 1 ≤ q) :
    (∫ x, Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => farWordProduct k q ell ell' w w' (s, 2 * x + 1)) []) [] ∂haar) = 0 := by
  have hq : 0 < q := by omega
  have hc (n : ℕ) (hn : n ∈ Finset.range (H + 1)) : Continuous
      (fun x : Z2 => Binary.expect appendBit H (fun w => Binary.expect appendBit H
        (fun w' => farWordProductAt k q ell ell' n w w' (s, 2 * x + 1)) []) []) := by
    have hnH : n ≤ H := by have := Finset.mem_range.mp hn; omega
    have he : n + (H - n) = H := by omega
    have hfun : (fun x : Z2 => Binary.expect appendBit H (fun w => Binary.expect appendBit H
        (fun w' => farWordProductAt k q ell ell' n w w' (s, 2 * x + 1)) []) []) =
        fun x => Binary.expect appendBit n (fun v => Binary.expect appendBit n
          (fun v' => conditionalFarPrefix k q (H - n) ell ell' v v' s (2 * x + 1)) []) [] := by
      funext x
      simpa only [he] using farWordProductAt_expect_split k q ell ell' n (H - n) s (2 * x + 1) hq
    rw [hfun]
    apply continuous_word_expect
    intro v
    apply continuous_word_expect
    intro v'
    exact (continuous_conditionalFarPrefix k q (H - n) ell ell' v v' s).comp (by fun_prop)
  simp only [farWordProduct_expect_as_stopping_sum]
  rw [integral_finsetSum _ (fun n hn => (hc n hn).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_eq_zero
  intro n hn
  exact farWordProductAt_Haar_odd_zero k q H ell ell' n s
    (by have := Finset.mem_range.mp hn; omega) hp

theorem farWordProduct_expect_prefix_sum (k q H ell ell' : ℕ) (s D : Z2) (hq : 0 < q) :
    Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => farWordProduct k q ell ell' w w' (s, D)) []) [] =
      ∑ n ∈ Finset.range (H + 1), Binary.expect appendBit n (fun v => Binary.expect appendBit n
        (fun v' => conditionalFarPrefix k q (H - n) ell ell' v v' s D) []) [] := by
  rw [farWordProduct_expect_as_stopping_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have he : n + (H - n) = H := by have := Finset.mem_range.mp hn; omega
  simpa only [he] using farWordProductAt_expect_split k q ell ell' n (H - n) s D hq

theorem continuous_farWordProduct_expect (k q H ell ell' : ℕ) (s : Z2) (hq : 0 < q) :
    Continuous (fun D => Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => farWordProduct k q ell ell' w w' (s, D)) []) []) := by
  simp only [farWordProduct_expect_prefix_sum k q H ell ell' s _ hq]
  apply continuous_finsetSum
  intro n _
  apply continuous_word_expect
  intro v
  apply continuous_word_expect
  intro v'
  exact continuous_conditionalFarPrefix k q (H - n) ell ell' v v' s

theorem expect_sub {S : Type*} (step : S → Bool → S) (n : ℕ) (F G : S → ℝ) (z : S) :
    Binary.expect step n (fun x => F x - G x) z =
      Binary.expect step n F z - Binary.expect step n G z := by
  have heq : (fun x => F x - G x) = fun x => F x + (-1) * G x := by funext x; ring
  rw [heq, Binary.expect_add, Binary.expect_smul]
  ring

theorem replica_reward_expect_product (k H ell ell' : ℕ) (z : RawState) :
    Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => wordReward k ell z w * wordReward k ell' z w') []) [] =
      finiteEpochReward (cappedBias k) H ell z * finiteEpochReward (cappedBias k) H ell' z := by
  simp only [Binary.expect_smul, word_expect_reward]
  have h := Binary.expect_smul appendBit (finiteEpochReward (cappedBias k) H ell' z)
    (wordReward k ell z) H []
  rw [word_expect_reward] at h
  simpa only [mul_comm] using h

theorem closeWordProduct_expect_eq (k q H ell ell' : ℕ) (z : RawState) :
    Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => closeWordProduct k q ell ell' w w' z) []) [] =
      finiteEpochReward (cappedBias k) H ell z * finiteEpochReward (cappedBias k) H ell' z -
        Binary.expect appendBit H (fun w => Binary.expect appendBit H
          (fun w' => farWordProduct k q ell ell' w w' z) []) [] -
        Binary.expect appendBit H (fun w => Binary.expect appendBit H
          (fun w' => farWordProduct k q ell' ell w w' z) []) [] := by
  simp only [closeWordProduct, expect_sub]
  rw [replica_reward_expect_product]
  have hs := expect_commute appendBit appendBit H H
    (fun w w' => farWordProduct k q ell' ell w' w z) [] []
  rw [hs]

theorem continuous_closeWordProduct_expect (k q H ell ell' : ℕ) (s : Z2) (hq : 0 < q) :
    Continuous (fun D => Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => closeWordProduct k q ell ell' w w' (s, D)) []) []) := by
  simp only [closeWordProduct_expect_eq]
  exact (((continuous_epochReward_offset k H ell s).mul
    (continuous_epochReward_offset k H ell' s)).sub
      (continuous_farWordProduct_expect k q H ell ell' s hq)).sub
      (continuous_farWordProduct_expect k q H ell' ell s hq)

theorem closeWordProduct_expect_integral (k q H ell ell' : ℕ) (s : Z2) (hp : k + 1 ≤ q) :
    (∫ x, Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => closeWordProduct k q ell ell' w w' (s, 2 * x + 1)) []) [] ∂haar) =
      ∫ x, finiteEpochReward (cappedBias k) H ell (s, 2 * x + 1) *
        finiteEpochReward (cappedBias k) H ell' (s, 2 * x + 1) ∂haar := by
  have hq : 0 < q := by omega
  have hiP : Integrable (fun x : Z2 => finiteEpochReward (cappedBias k) H ell (s, 2 * x + 1) *
      finiteEpochReward (cappedBias k) H ell' (s, 2 * x + 1)) haar :=
    (((continuous_epochReward_offset k H ell s).mul (continuous_epochReward_offset k H ell' s)).comp
      (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiA : Integrable (fun x : Z2 => Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => farWordProduct k q ell ell' w w' (s, 2 * x + 1)) []) []) haar :=
    ((continuous_farWordProduct_expect k q H ell ell' s hq).comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiB : Integrable (fun x : Z2 => Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => farWordProduct k q ell' ell w w' (s, 2 * x + 1)) []) []) haar :=
    ((continuous_farWordProduct_expect k q H ell' ell s hq).comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [closeWordProduct_expect_eq]
  have hs := integral_sub (hiP.sub hiA) hiB
  change (∫ x, finiteEpochReward (cappedBias k) H ell (s, 2 * x + 1) *
    finiteEpochReward (cappedBias k) H ell' (s, 2 * x + 1) -
      Binary.expect appendBit H (fun w => Binary.expect appendBit H
        (fun w' => farWordProduct k q ell ell' w w' (s, 2 * x + 1)) []) [] -
      Binary.expect appendBit H (fun w => Binary.expect appendBit H
        (fun w' => farWordProduct k q ell' ell w w' (s, 2 * x + 1)) []) [] ∂haar) = _ at hs
  rw [hs]
  simp only [Pi.sub_apply]
  have hs' := integral_sub hiP hiA
  change (∫ x, finiteEpochReward (cappedBias k) H ell (s, 2 * x + 1) *
    finiteEpochReward (cappedBias k) H ell' (s, 2 * x + 1) -
      Binary.expect appendBit H (fun w => Binary.expect appendBit H
        (fun w' => farWordProduct k q ell ell' w w' (s, 2 * x + 1)) []) [] ∂haar) = _ at hs'
  rw [hs', farWordProduct_Haar_odd_zero k q H ell ell' s hp,
    farWordProduct_Haar_odd_zero k q H ell' ell s hp]
  simp only [sub_zero]

end
end Collatz.N04ReplicaProductDecomposition
