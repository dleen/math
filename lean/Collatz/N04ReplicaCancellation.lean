import Collatz.N04LaggedBiasControl

/-!+# Joint unread-tail cancellation for the literal censored epoch scanner

The two replica prefixes retain one common initial offset tail. The later
replica's conditional reward is the actual finite physical-horizon observer,
including its zero value on nonarrival and its endpoint section test.
-/

namespace Collatz.N04ReplicaCancellation

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockTypicality
open Collatz.N04HaarCesaroBias Collatz.N04LaggedBiasControl
open scoped BigOperators ENNReal Classical

local instance replicaMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance replicaBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

theorem continuous_epochReward_offset (k H ell : ℕ) (s : Z2) :
    Continuous (fun D : Z2 => finiteEpochReward (cappedBias k) H ell (s, D)) :=
  ((finiteEpochReward_precision (by omega : 1 ≤ k + 1)
    (cappedBias_precision k) H ell).continuous).comp (continuous_const.prodMk continuous_id)

theorem coset_parity (q : ℕ) (c x : Z2) (hq : 0 < q) :
    parityP (c + (2 : Z2) ^ q * x) = parityP c := by
  apply parityP_eq_of_two_dvd_sub
  have hpow : (2 : Z2) ∣ (2 : Z2) ^ q := dvd_pow_self _ hq.ne'
  have hdiff : c + (2 : Z2) ^ q * x - c = (2 : Z2) ^ q * x := by ring
  rw [hdiff]
  exact dvd_mul_of_dvd_left hpow x

theorem coset_epoch (q : ℕ) (s c x : Z2) (hq : 0 < q) :
    isEpoch (s, c + (2 : Z2) ^ q * x) ↔ isEpoch (s, c) := by
  simp only [isEpoch, coset_parity q c x hq]

/-- A unit change of the one original Haar tail preserves the coset average. -/
theorem integral_coset_unit (q : ℕ) (c : Z2) (u : Z2ˣ) {f : Z2 → ℝ}
    (hf : Continuous f) :
    (∫ x, f (c + (2 : Z2) ^ q * (u : Z2) * x) ∂haar) =
      ∫ x, f (c + (2 : Z2) ^ q * x) ∂haar := by
  have hc : Continuous (fun x : Z2 => f (c + (2 : Z2) ^ q * x)) := hf.comp (by fun_prop)
  have h := integral_affine_eq hc u 0
  simpa only [add_zero, mul_assoc] using h

/-- Exact cancellation from a depth-q coset whenever the remaining target
lag is at least q. The physical cap is arbitrary; no later-arrival event is
conditioned on. The last flushing endpoint's parity test is retained. -/
theorem finiteEpochReward_delayed_coset_zero (k q H ell : ℕ) (s c : Z2)
    (hq : q ≤ ell) :
    (∫ x, finiteEpochReward (cappedBias k) H ell (s, c + (2 : Z2) ^ q * x) ∂haar) = 0 := by
  induction q generalizing H ell s c with
  | zero =>
    have h := integral_affine_eq (continuous_epochReward_offset k H ell s) 1 c
    simp only [pow_zero, one_mul, Units.val_one, add_comm] at h ⊢
    exact h.trans (finiteEpochReward_Haar_zero k H ell s)
  | succ q ih =>
    have hell : ell ≠ 0 := by omega
    cases H with
    | zero => simp only [finiteEpochReward, hell, ite_false]; simp
    | succ H =>
      have hcont (t d : Z2) (u : Z2ˣ) :
          (∫ x, scanContinuation k H ell (t, d + (2 : Z2) ^ q * (u : Z2) * x) ∂haar) = 0 := by
        cases q with
        | zero =>
          have hc : Continuous (fun D : Z2 => scanContinuation k H ell (t, D)) :=
            (continuous_scanContinuation k H ell).comp (continuous_const.prodMk continuous_id)
          have h := integral_affine_eq hc u d
          simp only [pow_zero, one_mul, add_comm] at h ⊢
          exact h.trans (scanContinuation_Haar_zero k H ell t)
        | succ q =>
          have hE (x : Z2) : isEpoch (t, d + (2 : Z2) ^ (q + 1) * (u : Z2) * x) ↔
              isEpoch (t, d) := by
            simpa only [mul_assoc] using coset_epoch (q + 1) t d ((u : Z2) * x) (by omega)
          by_cases he : isEpoch (t, d)
          · have hh (x : Z2) : isEpoch (t, d + (2 : Z2) ^ (q + 1) * (u : Z2) * x) :=
              (hE x).mpr he
            simp only [scanContinuation, hh, ite_true]
            rw [integral_coset_unit _ _ _ (continuous_epochReward_offset k H (ell - 1) t)]
            exact ih H (ell - 1) t d (by omega)
          · have hh (x : Z2) : ¬isEpoch (t, d + (2 : Z2) ^ (q + 1) * (u : Z2) * x) :=
              fun hx => he ((hE x).mp hx)
            simp only [scanContinuation, hh, ite_false]
            rw [integral_coset_unit _ _ _ (continuous_epochReward_offset k H ell t)]
            exact ih H ell t d (by omega)
      have hrow (b : Bool) :
          (∫ x, scanContinuation k H ell
            (rawStep b (s, c + (2 : Z2) ^ (q + 1) * x)) ∂haar) = 0 := by
        simp only [rawStep_coset_affine]
        have h := hcont (rawStep b (s, c)).1 (rawStep b (s, c)).2
          (rawMultiplierUnit (parityP c) b)
        simpa only [coe_rawMultiplierUnit] using h
      have hc0 : Continuous (fun x : Z2 => scanContinuation k H ell
          (raw0 (s, c + (2 : Z2) ^ (q + 1) * x))) :=
        (continuous_scanContinuation k H ell).comp (continuous_raw0.comp (by fun_prop))
      have hc1 : Continuous (fun x : Z2 => scanContinuation k H ell
          (raw1 (s, c + (2 : Z2) ^ (q + 1) * x))) :=
        (continuous_scanContinuation k H ell).comp (continuous_raw1.comp (by fun_prop))
      have hi0 : Integrable (fun x : Z2 => scanContinuation k H ell
          (raw0 (s, c + (2 : Z2) ^ (q + 1) * x))) haar :=
        hc0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi1 : Integrable (fun x : Z2 => scanContinuation k H ell
          (raw1 (s, c + (2 : Z2) ^ (q + 1) * x))) haar :=
        hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hrec (z : RawState) : finiteEpochReward (cappedBias k) (H + 1) ell z =
          (scanContinuation k H ell (raw0 z) + scanContinuation k H ell (raw1 z)) / 2 := by
        simp only [finiteEpochReward, hell, ite_false, scanContinuation]
      simp only [hrec]
      rw [integral_div]
      have hsum := integral_add hi0 hi1
      change (∫ x, scanContinuation k H ell (raw0 (s, c + (2 : Z2) ^ (q + 1) * x)) +
        scanContinuation k H ell (raw1 (s, c + (2 : Z2) ^ (q + 1) * x)) ∂haar) = _ at hsum
      rw [hsum]
      have h0 := hrow false
      have h1 := hrow true
      simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at h0 h1
      rw [h0, h1]
      norm_num

theorem finiteEpochReward_delayed_unit_coset_zero (k q H ell : ℕ) (s c : Z2) (u : Z2ˣ)
    (hq : q ≤ ell) :
    (∫ x, finiteEpochReward (cappedBias k) H ell
      (s, c + (2 : Z2) ^ q * (u : Z2) * x) ∂haar) = 0 := by
  rw [integral_coset_unit _ _ _ (continuous_epochReward_offset k H ell s)]
  exact finiteEpochReward_delayed_coset_zero k q H ell s c hq

/-- Once the earlier reward's input digits have been exposed, that literal
reward is constant on every unread-tail coset of sufficient depth. -/
theorem cappedBias_coset_const (k q : ℕ) (s c x : Z2) (hq : k + 1 ≤ q) :
    cappedBias k (s, c + (2 : Z2) ^ q * x) = cappedBias k (s, c) := by
  apply cappedBias_precision k
  apply Prod.ext
  · rfl
  · change dyadicResidue (k + 1) (c + (2 : Z2) ^ q * x) = dyadicResidue (k + 1) c
    apply dyadicResidue_eq_of_dvd
    have hd : c + (2 : Z2) ^ q * x - c = (2 : Z2) ^ q * x := by ring
    rw [hd]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : Z2) hq) x

/-- Joint cancellation on one actual two-prefix cell. Both replicas use
the SAME initial Haar tail; their fixed words can be entirely different.
The later reward is the censored conditional future expectation. -/
theorem two_prefix_coset_cancellation (k q H ell : ℕ) (s c : Z2)
    (w w' : List Bool) (hlen : w.length = w'.length)
    (hprecision : k + 1 ≤ q) (hdelay : q ≤ ell) :
    (∫ x, cappedBias k (rawWord w (s, c + (2 : Z2) ^ (w.length + q) * x)) *
      finiteEpochReward (cappedBias k) H ell
        (rawWord w' (s, c + (2 : Z2) ^ (w.length + q) * x)) ∂haar) = 0 := by
  obtain ⟨u, hu⟩ := rawWord_coset_affine w q s c
  obtain ⟨u', hu'⟩ := rawWord_coset_affine w' q s c
  have hfirst (x : Z2) : cappedBias k
      (rawWord w (s, c + (2 : Z2) ^ (w.length + q) * x)) =
      cappedBias k (rawWord w (s, c)) := by
    rw [hu x]
    simpa only [mul_assoc] using cappedBias_coset_const k q
      (rawWord w (s, c)).1 (rawWord w (s, c)).2 ((u : Z2) * x) hprecision
  have hsecond (x : Z2) : rawWord w' (s, c + (2 : Z2) ^ (w.length + q) * x) =
      ((rawWord w' (s, c)).1, (rawWord w' (s, c)).2 + (2 : Z2) ^ q * (u' : Z2) * x) := by
    simpa only [hlen] using hu' x
  simp only [hfirst, hsecond]
  rw [integral_const_mul,
    finiteEpochReward_delayed_unit_coset_zero k q H ell _ _ u' hdelay, mul_zero]

/-- Integrating all depth-N cosets recovers Haar; this implication is proved
by the exact even/odd Haar split, without a conditional-law assumption. -/
theorem integral_zero_of_all_cosets {f : Z2 → ℝ} (hf : Continuous f) (N : ℕ)
    (hzero : ∀ c : Z2, (∫ x, f (c + (2 : Z2) ^ N * x) ∂haar) = 0) :
    (∫ x, f x ∂haar) = 0 := by
  induction N generalizing f with
  | zero => simpa only [pow_zero, one_mul, zero_add] using hzero 0
  | succ N ih =>
    have h0 : (∫ x, f (2 * x) ∂haar) = 0 := by
      apply ih (hf.comp (by fun_prop))
      intro c
      have heq (x : Z2) : 2 * (c + (2 : Z2) ^ N * x) =
          2 * c + (2 : Z2) ^ (N + 1) * x := by rw [pow_succ]; ring
      simpa only [Function.comp_apply, heq] using hzero (2 * c)
    have h1 : (∫ x, f (2 * x + 1) ∂haar) = 0 := by
      apply ih (hf.comp (by fun_prop))
      intro c
      have heq (x : Z2) : 2 * (c + (2 : Z2) ^ N * x) + 1 =
          (2 * c + 1) + (2 : Z2) ^ (N + 1) * x := by rw [pow_succ]; ring
      simpa only [Function.comp_apply, heq] using hzero (2 * c + 1)
    rw [integral_parity_split hf, h0, h1]
    norm_num

theorem integral_odd_zero_of_all_cosets {f : Z2 → ℝ} (hf : Continuous f) (N : ℕ)
    (hzero : ∀ c : Z2, (∫ x, f (c + (2 : Z2) ^ (N + 1) * x) ∂haar) = 0) :
    (∫ x, f (2 * x + 1) ∂haar) = 0 := by
  apply integral_zero_of_all_cosets (hf.comp (by fun_prop)) N
  intro c
  have heq (x : Z2) : 2 * (c + (2 : Z2) ^ N * x) + 1 =
      (2 * c + 1) + (2 : Z2) ^ (N + 1) * x := by rw [pow_succ]; ring
  simpa only [Function.comp_apply, heq] using hzero (2 * c + 1)

def epochFlag (z : RawState) : ℕ := if isEpoch z then 1 else 0

theorem continuous_epochFlag : Continuous epochFlag := by
  apply Continuous.if _ continuous_const continuous_const
  intro z hz
  change z ∈ frontier Collatz.N04EpochOccupation.epochSection at hz
  rw [Collatz.N04EpochOccupation.clopen_epochSection.frontier_eq] at hz
  exact False.elim hz

theorem continuous_rawWord (w : List Bool) : Continuous (rawWord w) := by
  induction w with
  | nil => exact continuous_id
  | cons b w ih =>
    have hb : Continuous (rawStep b) := by
      cases b
      · exact continuous_raw0
      · exact continuous_raw1
    exact ih.comp hb

/-- Literal chronological epoch count through a word, excluding the initial
epoch and including the final endpoint. -/
def wordEpochCount (w : List Bool) (z : RawState) : ℕ :=
  ∑ i ∈ Finset.range w.length, epochFlag (rawWord (w.take (i + 1)) z)

theorem continuous_wordEpochCount (w : List Bool) : Continuous (wordEpochCount w) :=
  continuous_finsetSum _ (fun i _ => continuous_epochFlag.comp (continuous_rawWord (w.take (i + 1))))

theorem wordEpochCount_le (w : List Bool) (z : RawState) : wordEpochCount w z ≤ w.length := by
  unfold wordEpochCount
  calc
    _ ≤ ∑ _i ∈ Finset.range w.length, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      unfold epochFlag
      split_ifs <;> omega
    _ = w.length := by simp

/-- Every path transition and epoch count before the exposed cut is constant
on its initial-offset coset. The final parity needs one remaining digit. -/
theorem wordEpochCount_coset_const (w : List Bool) (q : ℕ) (s c x : Z2) (hq : 0 < q) :
    wordEpochCount w (s, c + (2 : Z2) ^ (w.length + q) * x) = wordEpochCount w (s, c) := by
  unfold wordEpochCount
  apply Finset.sum_congr rfl
  intro i hi
  have hlen : (w.take (i + 1)).length ≤ w.length := List.length_take_le' _ _
  have hd : (2 : Z2) ^ ((w.take (i + 1)).length + 1) ∣
      (c + (2 : Z2) ^ (w.length + q) * x) - c := by
    have heq : c + (2 : Z2) ^ (w.length + q) * x - c =
        (2 : Z2) ^ (w.length + q) * x := by ring
    rw [heq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : Z2) (by omega)) x
  have hpar := rawWord_same_parity (w.take (i + 1)) 0 (s, c)
    (s, c + (2 : Z2) ^ (w.length + q) * x) 0 (by simp) (by simpa using hd) (by simp)
  have hlev := (rawWord_dyadic_transport (w.take (i + 1)) 1 (s, c)
    (s, c + (2 : Z2) ^ (w.length + q) * x) 0 (by simp) hd (by simp)).1
  simp only [add_zero] at hlev
  simp only [epochFlag, isEpoch, hlev, hpar]
  rfl

/-- The actual first arrival at the word's final endpoint. Empty words do
not manufacture a positive arrival, and arrival is tested before censorship. -/
def wordFirstArrival (w : List Bool) (ell : ℕ) (z : RawState) : Prop :=
  0 < ell ∧ wordEpochCount w z = ell ∧ wordEpochCount w.dropLast z < ell

instance wordFirstArrivalDecidable (w : List Bool) (ell : ℕ) (z : RawState) :
    Decidable (wordFirstArrival w ell z) := by unfold wordFirstArrival; infer_instance

theorem wordFirstArrival_coset_const (w : List Bool) (q : ℕ) (s c x : Z2) {ell : ℕ} (hq : 0 < q) :
    wordFirstArrival w ell (s, c + (2 : Z2) ^ (w.length + q) * x) ↔
      wordFirstArrival w ell (s, c) := by
  have hshort : w.dropLast.length ≤ w.length := by simp
  have hd := wordEpochCount_coset_const w.dropLast
    (w.length + q - w.dropLast.length) s c x (by omega)
  have he : w.dropLast.length + (w.length + q - w.dropLast.length) = w.length + q := by omega
  rw [he] at hd
  simp only [wordFirstArrival, wordEpochCount_coset_const w q s c x hq, hd]

/-- One actual earlier-arrival cell and the later replica's observed count.
The later future is not restricted to arriving before its physical cap. -/
def stoppedPrefixProduct (k q H ell ell' h : ℕ) (w w' : List Bool) (s D : Z2) : ℝ :=
  if wordFirstArrival w ell (s, D) ∧ wordEpochCount w' (s, D) = h ∧ q ≤ ell' - h then
    cappedBias k (rawWord w (s, D)) *
      finiteEpochReward (cappedBias k) H (ell' - h) (rawWord w' (s, D))
  else 0

theorem continuous_stoppedPrefixProduct (k q H ell ell' h : ℕ) (w w' : List Bool) (s : Z2) :
    Continuous (stoppedPrefixProduct k q H ell ell' h w w' s) := by
  let C : Z2 → ℕ × (ℕ × ℕ) := fun D =>
    (wordEpochCount w (s, D), wordEpochCount w.dropLast (s, D), wordEpochCount w' (s, D))
  have hC : Continuous C := by
    exact ((continuous_wordEpochCount w).comp (continuous_const.prodMk continuous_id)).prodMk
      (((continuous_wordEpochCount w.dropLast).comp (continuous_const.prodMk continuous_id)).prodMk
        ((continuous_wordEpochCount w').comp (continuous_const.prodMk continuous_id)))
  let G : ℕ × (ℕ × ℕ) → ℝ := fun a =>
    if 0 < ell ∧ a.1 = ell ∧ a.2.1 < ell ∧ a.2.2 = h ∧ q ≤ ell' - h then 1 else 0
  have hG : Continuous G := continuous_of_discreteTopology
  have hF : Continuous (fun D : Z2 => cappedBias k (rawWord w (s, D)) *
      finiteEpochReward (cappedBias k) H (ell' - h) (rawWord w' (s, D))) :=
    (((cappedBias_precision k).continuous.comp (continuous_rawWord w)).comp
      (continuous_const.prodMk continuous_id)).mul
      (((finiteEpochReward_precision (by omega : 1 ≤ k + 1) (cappedBias_precision k)
        H (ell' - h)).continuous.comp (continuous_rawWord w')).comp
          (continuous_const.prodMk continuous_id))
  have heq : stoppedPrefixProduct k q H ell ell' h w w' s =
      fun D => G (C D) * (cappedBias k (rawWord w (s, D)) *
        finiteEpochReward (cappedBias k) H (ell' - h) (rawWord w' (s, D))) := by
    funext D
    simp only [stoppedPrefixProduct, wordFirstArrival, C, G, and_assoc]
    split_ifs <;> simp_all
  rw [heq]
  exact (hG.comp hC).mul hF

/-- Actual first-arrival/delay cell cancellation after integrating the
original Haar-odd offset. Both observed prefixes have the same physical
length; censorship of the later target remains inside its scanner reward. -/
theorem stoppedPrefixProduct_Haar_odd_zero (k q H ell ell' h : ℕ)
    (w w' : List Bool) (s : Z2) (hlen : w.length = w'.length)
    (hprecision : k + 1 ≤ q) :
    (∫ x, stoppedPrefixProduct k q H ell ell' h w w' s (2 * x + 1) ∂haar) = 0 := by
  have hq : 0 < q := by omega
  have hz (c : Z2) : (∫ x, stoppedPrefixProduct k q H ell ell' h w w' s
      (c + (2 : Z2) ^ (w.length + q) * x) ∂haar) = 0 := by
    have hA (x : Z2) := wordFirstArrival_coset_const w q s c x (ell := ell) hq
    have hB (x : Z2) : wordEpochCount w'
        (s, c + (2 : Z2) ^ (w.length + q) * x) = wordEpochCount w' (s, c) := by
      simpa only [hlen] using wordEpochCount_coset_const w' q s c x hq
    simp only [stoppedPrefixProduct, hA, hB]
    by_cases he : wordFirstArrival w ell (s, c) ∧ wordEpochCount w' (s, c) = h ∧ q ≤ ell' - h
    · simp only [he]
      exact two_prefix_coset_cancellation k q H (ell' - h) s c w w' hlen hprecision he.2.2
    · simp only [he, ite_false]
      simp
  have hc := continuous_stoppedPrefixProduct k q H ell ell' h w w' s
  have he : w.length + q = (w.length + q - 1) + 1 := by omega
  apply integral_odd_zero_of_all_cosets hc (w.length + q - 1)
  intro c
  simpa only [← he] using hz c

end
end Collatz.N04ReplicaCancellation
