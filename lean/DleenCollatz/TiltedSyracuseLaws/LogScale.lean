import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# P12: LogScale

Adapted from the author's `N03LogScale` as an independent analytic component.
The finite entropy-row hypothesis is explicit. This module proves no
stationary-law entropy row, and assumes no density or decay theorem.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Collatz.TiltedSyracuseLaws.LogScale

/-- The logarithmic scale difference at two real translations. -/
def translationDifference (F : ℝ → ℝ) (a b : ℝ) (s : ℝ) : ℝ :=
  F (s + a) - F (s + b)

theorem translationDifference_nonneg {F : ℝ → ℝ} (hF : Monotone F)
    {a b : ℝ} (hba : b ≤ a) (s : ℝ) :
    0 ≤ translationDifference F a b s := by
  exact sub_nonneg.mpr (hF (by linarith))

theorem translationDifference_intervalIntegrable {F : ℝ → ℝ} (hF : Monotone F)
    (s₀ S a b : ℝ) :
    IntervalIntegrable (translationDifference F a b) volume s₀ S := by
  have ha : Monotone (fun s : ℝ => F (s + a)) :=
    fun _ _ h => hF (by linarith)
  have hb : Monotone (fun s : ℝ => F (s + b)) :=
    fun _ _ h => hF (by linarith)
  exact ha.intervalIntegrable.sub hb.intervalIntegrable

/-- Literal change of variables leaves only the two boundary intervals.
No ordering of the four endpoints and no continuity of `F` is needed. -/
theorem translation_telescope {F : ℝ → ℝ} (hF : Monotone F)
    (s₀ S a b : ℝ) :
    (∫ s in s₀..S, translationDifference F a b s) =
      (∫ v in S + b..S + a, F v) - (∫ v in s₀ + b..s₀ + a, F v) := by
  have ha : Monotone (fun s : ℝ => F (s + a)) :=
    fun _ _ h => hF (by linarith)
  have hb : Monotone (fun s : ℝ => F (s + b)) :=
    fun _ _ h => hF (by linarith)
  change (∫ s in s₀..S, F (s + a) - F (s + b)) = _
  rw [intervalIntegral.integral_sub
    ha.intervalIntegrable hb.intervalIntegrable,
    intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_add_right]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) (a := s₀ + b) (b := S + b))
    (hF.intervalIntegrable (μ := volume) (a := S + b) (b := S + a))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) (a := s₀ + b) (b := s₀ + a))
    (hF.intervalIntegrable (μ := volume) (a := s₀ + a) (b := S + a))
  linarith

/-- E6.11: a monotone nonnegative function pays for every interior jump
using only its upper endpoint. -/
theorem translation_integral_le {F : ℝ → ℝ} (hF : Monotone F)
    (hF₀ : ∀ s, 0 ≤ F s) (s₀ S : ℝ) {a b : ℝ} (hba : b ≤ a) :
    (∫ s in s₀..S, translationDifference F a b s) ≤ (a - b) * F (S + a) := by
  rw [translation_telescope hF]
  have hlow : 0 ≤ ∫ v in s₀ + b..s₀ + a, F v :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) hF₀
  have hupp : (∫ v in S + b..S + a, F v) ≤ (a - b) * F (S + a) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (show S + b ≤ S + a by linarith)
      hF.intervalIntegrable intervalIntegrable_const
      (fun v hv => hF hv.2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul,
      add_sub_add_left_eq_sub] using h
  linarith

/-- Jensen for a real interval, stated with its exact analytic hypotheses.
The two integrability assumptions avoid any implicit regularity premise. -/
theorem concave_interval_average_le {g f : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Ici 0) g) (hgc : ContinuousOn g (Ici 0))
    {s₀ S : ℝ} (hs : s₀ < S) (hf₀ : ∀ s, 0 ≤ f s)
    (hfi : IntervalIntegrable f volume s₀ S)
    (hgi : IntervalIntegrable (fun s => g (f s)) volume s₀ S) :
    (∫ s in s₀..S, g (f s)) / (S - s₀) ≤
      g ((∫ s in s₀..S, f s) / (S - s₀)) := by
  have h₀ : volume (Ioc s₀ S) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs))
  have ht : volume (Ioc s₀ S) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hfmem : ∀ᵐ s ∂volume.restrict (Ioc s₀ S), f s ∈ Ici (0 : ℝ) :=
    Filter.Eventually.of_forall hf₀
  have h := hg.le_map_set_average hgc isClosed_Ici h₀ ht hfmem hfi.1 hgi.1
  simpa only [MeasureTheory.setAverage_eq, Real.volume_real_Ioc_of_le hs.le,
    smul_eq_mul, ← div_eq_inv_mul, ← intervalIntegral.integral_of_le hs.le,
    Function.comp_apply] using h

/-- Continuous increasing envelopes of the translation difference are
integrable on every bounded interval. This discharges the technical
composition premise of interval Jensen without asking `F` to be continuous. -/
theorem envelope_translation_intervalIntegrable {F g : ℝ → ℝ}
    (hF : Monotone F) (hF₀ : ∀ s, 0 ≤ F s)
    (hgc : ContinuousOn g (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    {s₀ S a b : ℝ} (hs : s₀ ≤ S) (hba : b ≤ a) :
    IntervalIntegrable (fun s => g (translationDifference F a b s)) volume s₀ S := by
  have hd₀ := translationDifference_nonneg hF hba
  have hc : Continuous (fun x : ℝ => g (max 0 x)) :=
    hgc.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hm : AEStronglyMeasurable
      (fun s => g (translationDifference F a b s)) (volume.restrict (uIoc s₀ S)) := by
    have h := hc.comp_aestronglyMeasurable
      (translationDifference_intervalIntegrable hF s₀ S a b).aestronglyMeasurable_restrict_uIoc
    have heq : (fun s => g (max 0 (translationDifference F a b s))) =
        (fun s => g (translationDifference F a b s)) := by
      funext s
      rw [max_eq_right (hd₀ s)]
    simpa only [Function.comp_apply, heq] using h
  have hbound : (fun s => ‖g (translationDifference F a b s)‖) ≤ᵐ[
      volume.restrict (uIoc s₀ S)] fun _ => |g 0| + |g (F (S + a))| := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hmem
    rw [uIoc_of_le hs] at hmem
    have hdle : translationDifference F a b s ≤ F (S + a) := by
      have hh : F (s + a) ≤ F (S + a) := hF (by linarith [hmem.2])
      have hh₀ := hF₀ (s + b)
      dsimp [translationDifference]
      linarith
    have hlow := hgm (by simp) (hd₀ s) (hd₀ s)
    have hupp := hgm (hd₀ s) (hF₀ _) hdle
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (g 0), abs_nonneg (g (F (S + a)))]
    · linarith [le_abs_self (g (F (S + a))), abs_nonneg (g 0)]
  exact (intervalIntegrable_const (c := |g 0| + |g (F (S + a))|)).mono_fun' hm hbound

/-- The normalized translation estimate after Jensen. This is the decisive
finite-endpoint consumer in E6c, with concavity and monotonicity of the
entropy envelope left as named premises. -/
theorem concave_average_translation_le {F g : ℝ → ℝ}
    (hF : Monotone F) (hF₀ : ∀ s, 0 ≤ F s)
    (hg : ConcaveOn ℝ (Ici 0) g) (hgc : ContinuousOn g (Ici 0))
    (hgm : MonotoneOn g (Ici 0)) {s₀ S a b : ℝ}
    (hs : s₀ < S) (hba : b ≤ a) :
    (∫ s in s₀..S, g (translationDifference F a b s)) / (S - s₀) ≤
      g ((a - b) * F (S + a) / (S - s₀)) := by
  have hd₀ : ∀ s, 0 ≤ translationDifference F a b s :=
    translationDifference_nonneg hF hba
  have hmean₀ : 0 ≤ (∫ s in s₀..S, translationDifference F a b s) / (S - s₀) :=
    div_nonneg (intervalIntegral.integral_nonneg_of_forall hs.le hd₀)
      (sub_nonneg.mpr hs.le)
  have hupper₀ : 0 ≤ (a - b) * F (S + a) / (S - s₀) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hba) (hF₀ _))
      (sub_nonneg.mpr hs.le)
  exact (concave_interval_average_le hg hgc hs hd₀
    (translationDifference_intervalIntegrable hF s₀ S a b)
    (envelope_translation_intervalIntegrable hF hF₀ hgc hgm hs.le hba)).trans
    (hgm hmean₀ hupper₀
      (div_le_div_of_nonneg_right (translation_integral_le hF hF₀ s₀ S hba)
        (sub_nonneg.mpr hs.le)))

/-- The same Jensen estimate at any common upper shift `C ≥ a`.
This is the endpoint that a subsequence argument needs uniformly in `t`. -/
theorem concave_average_translation_le_endpoint {F g : ℝ → ℝ}
    (hF : Monotone F) (hF₀ : ∀ s, 0 ≤ F s)
    (hg : ConcaveOn ℝ (Ici 0) g) (hgc : ContinuousOn g (Ici 0))
    (hgm : MonotoneOn g (Ici 0)) {s₀ S a b C : ℝ}
    (hs : s₀ < S) (hba : b ≤ a) (haC : a ≤ C) :
    (∫ s in s₀..S, g (translationDifference F a b s)) / (S - s₀) ≤
      g ((a - b) * (F (S + C) / (S - s₀))) := by
  have hleft₀ : 0 ≤ (a - b) * F (S + a) / (S - s₀) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hba) (hF₀ _)) (sub_nonneg.mpr hs.le)
  have hright₀ : 0 ≤ (a - b) * (F (S + C) / (S - s₀)) :=
    mul_nonneg (sub_nonneg.mpr hba) (div_nonneg (hF₀ _) (sub_nonneg.mpr hs.le))
  have hle : (a - b) * F (S + a) / (S - s₀) ≤
      (a - b) * (F (S + C) / (S - s₀)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF (by linarith)) (sub_nonneg.mpr hba))
      (sub_nonneg.mpr hs.le)
  exact (concave_average_translation_le hF hF₀ hg hgc hgm hs hba).trans
    (hgm hleft₀ hright₀ hle)

/-- Integrate the finite-endpoint comparison over any parameter interval.
The two named outer integrability premises are technical measure-theory
obligations; no scale-decay or row lower bound is assumed. -/
theorem integrated_translation_average_le {F g a b : ℝ → ℝ}
    (hF : Monotone F) (hF₀ : ∀ s, 0 ≤ F s)
    (hg : ConcaveOn ℝ (Ici 0) g) (hgc : ContinuousOn g (Ici 0))
    (hgm : MonotoneOn g (Ici 0)) {s₀ S l u C : ℝ}
    (hs : s₀ < S) (hlu : l ≤ u)
    (hba : ∀ t ∈ Icc l u, b t ≤ a t) (haC : ∀ t ∈ Icc l u, a t ≤ C)
    (hleft : IntervalIntegrable
      (fun t => (∫ s in s₀..S, g (translationDifference F (a t) (b t) s)) / (S - s₀))
      volume l u)
    (hright : IntervalIntegrable
      (fun t => g ((a t - b t) * (F (S + C) / (S - s₀)))) volume l u) :
    (∫ t in l..u,
      (∫ s in s₀..S, g (translationDifference F (a t) (b t) s)) / (S - s₀)) ≤
      ∫ t in l..u, g ((a t - b t) * (F (S + C) / (S - s₀))) := by
  exact intervalIntegral.integral_mono_on hlu hleft hright fun t ht =>
    concave_average_translation_le_endpoint hF hF₀ hg hgc hgm hs (hba t ht) (haC t ht)

/-- The exact constant extension below index one in E6c. -/
def logSample (J : ℕ → ℝ) (x : ℝ) : ℝ :=
  -Real.log (J (max 1 ⌊x⌋₊))

/-- Pass from the physical scale to logarithmic scale. -/
def logProfile (J : ℕ → ℝ) (s : ℝ) : ℝ :=
  logSample J (Real.exp s)

theorem logSample_nat (J : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    logSample J n = -Real.log (J n) := by
  simp [logSample, max_eq_right hn]

theorem logSample_nonneg {J : ℕ → ℝ}
    (hJ : AntitoneOn J (Ici 1))
    (hpos : ∀ n, 1 ≤ n → 0 < J n) (hone : J 1 ≤ 1) (x : ℝ) :
    0 ≤ logSample J x := by
  have hn : 1 ≤ max 1 ⌊x⌋₊ := le_max_left _ _
  have hle : J (max 1 ⌊x⌋₊) ≤ 1 :=
    (hJ (by simp) hn hn).trans hone
  exact neg_nonneg.mpr (Real.log_nonpos (hpos _ hn).le hle)

theorem logSample_monotone {J : ℕ → ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n) :
    Monotone (logSample J) := by
  intro x y hxy
  have hx : 1 ≤ max 1 ⌊x⌋₊ := le_max_left _ _
  have hy : 1 ≤ max 1 ⌊y⌋₊ := le_max_left _ _
  have hidx : max 1 ⌊x⌋₊ ≤ max 1 ⌊y⌋₊ := max_le_max le_rfl (Nat.floor_mono hxy)
  exact neg_le_neg (Real.log_le_log (hpos _ hy) (hJ hx hy hidx))

theorem logProfile_nonneg {J : ℕ → ℝ}
    (hJ : AntitoneOn J (Ici 1))
    (hpos : ∀ n, 1 ≤ n → 0 < J n) (hone : J 1 ≤ 1) (s : ℝ) :
    0 ≤ logProfile J s :=
  logSample_nonneg hJ hpos hone _

theorem logProfile_monotone {J : ℕ → ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n) :
    Monotone (logProfile J) := by
  intro s t hst
  exact logSample_monotone hJ hpos (Real.exp_le_exp.mpr hst)

/-- The subtraction of log samples is exactly the log ratio used by the
prefix entropy row. Both indices are positive; no division by zero is hidden. -/
theorem logSample_sub_nat {J : ℕ → ℝ}
    (hpos : ∀ n, 1 ≤ n → 0 < J n) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    logSample J n - logSample J m = Real.log (J m / J n) := by
  rw [logSample_nat J hn, logSample_nat J hm,
    Real.log_div (ne_of_gt (hpos _ hm)) (ne_of_gt (hpos _ hn))]
  ring

/-- A general monotone rounding adapter. Its two arithmetic premises are
proved separately for the ceil/floor indices; they are not a scale-decay premise. -/
theorem sample_difference_le_translation {j : ℝ → ℝ} (hj : Monotone j)
    {s A B n m : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn : n ≤ A * Real.exp s) (hm : B * Real.exp s ≤ m) :
    j n - j m ≤ j (Real.exp (s + Real.log A)) - j (Real.exp (s + Real.log B)) := by
  have hna := hj hn
  have hmb := hj hm
  rw [Real.exp_add, Real.exp_log hA, Real.exp_add, Real.exp_log hB]
  rw [mul_comm (Real.exp s) A, mul_comm (Real.exp s) B]
  nlinarith

/-- The upper rounding inequality in E6.10. Its only scale threshold is
`η x ≥ 1`, which dominates the ceil error. -/
theorem ceil_floor_upper {x t η : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hmargin : 1 ≤ η * x) :
    (⌈t * (⌊x⌋₊ : ℝ)⌉₊ : ℝ) ≤ (t + η) * x := by
  have hr₀ : 0 ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
  have hr : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg ht hr₀)).le
  nlinarith [mul_le_mul_of_nonneg_left hr ht]

/-- The lower rounding inequality in E6.10. On a fixed compact range of
`t`, the threshold `η x ≥ t - 1` is uniform. -/
theorem ceil_floor_lower {x t η : ℝ} (ht : 1 ≤ t)
    (hmargin : t - 1 ≤ η * x) :
    (t - 1 - η) * x ≤ (⌈t * (⌊x⌋₊ : ℝ)⌉₊ : ℝ) - (⌊x⌋₊ : ℝ) := by
  have hfloor := (Nat.lt_floor_add_one x).le
  have hceil := Nat.le_ceil (t * (⌊x⌋₊ : ℝ))
  have hmul := mul_le_mul_of_nonneg_left hfloor (sub_nonneg.mpr ht)
  nlinarith

/-- Away from `t = 1`, the subtraction of natural-number indices agrees
with real subtraction and leaves an index at least one. -/
theorem ceil_floor_index_pos {x t : ℝ} (hx : 1 ≤ x) (ht : 1 < t) :
    1 ≤ ⌈t * (⌊x⌋₊ : ℝ)⌉₊ - ⌊x⌋₊ := by
  have hr : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hr₀ : 0 < (⌊x⌋₊ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hlt : (⌊x⌋₊ : ℝ) < t * (⌊x⌋₊ : ℝ) := by nlinarith
  have hidx : ⌊x⌋₊ + 1 ≤ ⌈t * (⌊x⌋₊ : ℝ)⌉₊ := Nat.add_one_le_ceil_iff.mpr hlt
  omega

/-- The literal ceil/floor version of E6.10 for the exact log sample. -/
theorem logSample_ceil_floor_le {J : ℕ → ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    {s t η : ℝ} (hx : 1 ≤ Real.exp s) (ht : 1 < t)
    (hA : 0 < t + η) (hB : 0 < t - 1 - η)
    (hmargin₁ : 1 ≤ η * Real.exp s)
    (hmargin₂ : t - 1 ≤ η * Real.exp s) :
    Real.log (J (⌈t * (⌊Real.exp s⌋₊ : ℝ)⌉₊ - ⌊Real.exp s⌋₊) /
      J ⌈t * (⌊Real.exp s⌋₊ : ℝ)⌉₊) ≤
      translationDifference (logProfile J) (Real.log (t + η))
        (Real.log (t - 1 - η)) s := by
  have hm := ceil_floor_index_pos hx ht
  have hn : 1 ≤ ⌈t * (⌊Real.exp s⌋₊ : ℝ)⌉₊ := by omega
  have hle : ⌊Real.exp s⌋₊ ≤ ⌈t * (⌊Real.exp s⌋₊ : ℝ)⌉₊ := by omega
  have hupper := ceil_floor_upper (Real.exp_pos s).le (by linarith : 0 ≤ t) hmargin₁
  have hlower := ceil_floor_lower ht.le hmargin₂
  rw [← Nat.cast_sub hle] at hlower
  simpa only [translationDifference, logProfile, logSample_sub_nat hpos hm hn] using
    sample_difference_le_translation (logSample_monotone hJ hpos) hA hB hupper hlower

/-- On `t ∈ [1 + ε,c]`, one common threshold dominates both rounding errors.
The real lower endpoint remains positive because `η < ε`. -/
theorem uniform_rounding_margins {c ε η s t : ℝ} (hc : 1 ≤ c)
    (hε : 0 < ε) (hη : 0 < η) (hηε : η < ε)
    (ht : t ∈ Icc (1 + ε) c)
    (hscale : c / η ≤ Real.exp s) :
    1 ≤ Real.exp s ∧ 1 < t ∧ 0 < t + η ∧ 0 < t - 1 - η ∧
      1 ≤ η * Real.exp s ∧ t - 1 ≤ η * Real.exp s := by
  have hmargin : c ≤ η * Real.exp s := by
    have h := (div_le_iff₀ hη).mp hscale
    nlinarith
  have hx : 1 ≤ Real.exp s := by
    have hce : ε < c := by linarith [ht.1, ht.2]
    have hless : η < c := hηε.trans hce
    have hdiv : 1 ≤ c / η := by rw [le_div_iff₀ hη]; linarith
    exact hdiv.trans hscale
  constructor
  · exact hx
  constructor
  · exact (lt_add_of_pos_right (1 : ℝ) hε).trans_le ht.1
  constructor
  · linarith [ht.1]
  constructor
  · linarith [ht.1]
  constructor
  · exact hc.trans hmargin
  · linarith [ht.2]

/-- Concavity and `g 0 = 0` give the dilation bound used in the quantitative
corollary. This is valid for every real dilation `κ ≥ 1`. -/
theorem concave_dilation_le {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g)
    (hg₀ : g 0 = 0) {κ T : ℝ} (hκ : 1 ≤ κ) (hT : 0 ≤ T) :
    g (κ * T) ≤ κ * g T := by
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hinv₀ : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκpos.le
  have hinv₁ : κ⁻¹ ≤ 1 := (inv_le_one₀ hκpos).mpr hκ
  have h := hg.2 (show κ * T ∈ Ici (0 : ℝ) from mul_nonneg hκpos.le hT)
    (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp)
    hinv₀ (sub_nonneg.mpr hinv₁) (by ring : κ⁻¹ + (1 - κ⁻¹) = 1)
  simp only [smul_eq_mul, hg₀, mul_zero, add_zero] at h
  rw [← mul_assoc, inv_mul_cancel₀ hκpos.ne', one_mul] at h
  have hmul := mul_le_mul_of_nonneg_left h hκpos.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hκpos.ne', one_mul] using hmul

/-- The dilation inequality also holds with a nonnegative value at zero.
This accommodates a concave majorant that is positive at the origin. -/
theorem concave_dilation_le_of_nonneg_zero {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Ici 0) g) (hg₀ : 0 ≤ g 0)
    {κ T : ℝ} (hκ : 1 ≤ κ) (hT : 0 ≤ T) :
    g (κ * T) ≤ κ * g T := by
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hinv₀ : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκpos.le
  have hinv₁ : κ⁻¹ ≤ 1 := (inv_le_one₀ hκpos).mpr hκ
  have h := hg.2 (show κ * T ∈ Ici (0 : ℝ) from mul_nonneg hκpos.le hT)
    (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp)
    hinv₀ (sub_nonneg.mpr hinv₁) (by ring : κ⁻¹ + (1 - κ⁻¹) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  rw [← mul_assoc, inv_mul_cancel₀ hκpos.ne', one_mul] at h
  have hterm : 0 ≤ (1 - κ⁻¹) * g 0 := mul_nonneg (sub_nonneg.mpr hinv₁) hg₀
  have hle : κ⁻¹ * g (κ * T) ≤ g T := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle hκpos.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hκpos.ne', one_mul] using hmul

/-- A bounded continuous envelope makes the two-variable translation
function integrable on every finite rectangle. -/
theorem bounded_translation_rectangle_integrable {F g a b : ℝ → ℝ}
    (hF : Monotone F) (hgc : ContinuousOn g (Ici 0))
    (ha : Measurable a) (hb : Measurable b) {s₀ S l u M : ℝ}
    (hba : ∀ t ∈ uIoc l u, b t ≤ a t)
    (hgbound : ∀ T, 0 ≤ T → |g T| ≤ M) :
    IntegrableOn
      (fun z : ℝ × ℝ => g (translationDifference F (a z.2) (b z.2) z.1))
      (uIoc s₀ S ×ˢ uIoc l u) volume := by
  let D : ℝ × ℝ → ℝ := fun z => translationDifference F (a z.2) (b z.2) z.1
  have hD : Measurable D :=
    (hF.measurable.comp (measurable_fst.add (ha.comp measurable_snd))).sub
      (hF.measurable.comp (measurable_fst.add (hb.comp measurable_snd)))
  have hc : Continuous (fun x : ℝ => g (max 0 x)) :=
    hgc.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hm : AEStronglyMeasurable (fun z => g (max 0 (D z)))
      (volume.restrict (uIoc s₀ S ×ˢ uIoc l u)) :=
    (hc.measurable.comp hD).aestronglyMeasurable.restrict
  have hsub : uIoc s₀ S ×ˢ uIoc l u ⊆ uIcc s₀ S ×ˢ uIcc l u := by
    intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩
  have hfinite : volume (uIoc s₀ S ×ˢ uIoc l u) < ⊤ :=
    (measure_mono hsub).trans_lt (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
  have hi : IntegrableOn (fun z => g (max 0 (D z)))
      (uIoc s₀ S ×ˢ uIoc l u) volume :=
    IntegrableOn.of_bound hfinite hm M
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact hgbound _ (le_max_left 0 _))
  apply hi.congr_fun _ (measurableSet_uIoc.prod measurableSet_uIoc)
  intro z hz
  change g (max 0 (translationDifference F (a z.2) (b z.2) z.1)) =
    g (translationDifference F (a z.2) (b z.2) z.1)
  rw [max_eq_right (translationDifference_nonneg hF (hba z.2 hz.2) z.1)]

/-- The averaged parameter integral is bounded by the common endpoint.
Fubini and the outer integrability are consequences of boundedness. -/
theorem averaged_row_integral_le {F g a b : ℝ → ℝ}
    (hF : Monotone F) (hF₀ : ∀ s, 0 ≤ F s)
    (hg : ConcaveOn ℝ (Ici 0) g) (hgc : ContinuousOn g (Ici 0))
    (hgm : MonotoneOn g (Ici 0)) (ha : Measurable a) (hb : Measurable b)
    {s₀ S l u C M : ℝ} (hs : s₀ < S) (hlu : l ≤ u)
    (hba : ∀ t ∈ Icc l u, b t ≤ a t) (haC : ∀ t ∈ Icc l u, a t ≤ C)
    (hgbound : ∀ T, 0 ≤ T → |g T| ≤ M)
    (hright : IntervalIntegrable
      (fun t => g ((a t - b t) * (F (S + C) / (S - s₀)))) volume l u) :
    (∫ s in s₀..S, ∫ t in l..u, g (translationDifference F (a t) (b t) s)) /
      (S - s₀) ≤ ∫ t in l..u, g ((a t - b t) * (F (S + C) / (S - s₀))) := by
  have hrect := bounded_translation_rectangle_integrable hF hgc ha hb
    (s₀ := s₀) (S := S) (l := l) (u := u)
    (by
      intro t ht
      rw [uIoc_of_le hlu] at ht
      exact hba t ⟨ht.1.le, ht.2⟩) hgbound
  have hprod : Integrable
      (fun z : ℝ × ℝ => g (translationDifference F (a z.2) (b z.2) z.1))
      ((volume.restrict (Ioc s₀ S)).prod (volume.restrict (Ioc l u))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    simpa only [uIoc_of_le hs.le, uIoc_of_le hlu, IntegrableOn] using hrect
  have hleft : IntervalIntegrable
      (fun t => (∫ s in s₀..S, g (translationDifference F (a t) (b t) s)) / (S - s₀))
      volume l u := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu).mpr
    simpa only [intervalIntegral.integral_of_le hs.le, IntegrableOn] using
      hprod.integral_prod_right.div_const (S - s₀)
  have hrect' : IntegrableOn
      (Function.uncurry (fun s t => g (translationDifference F (a t) (b t) s)))
      (uIoc s₀ S ×ˢ uIoc l u) volume := by
    exact hrect.congr_fun (fun z _ => rfl) (measurableSet_uIoc.prod measurableSet_uIoc)
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun s t => g (translationDifference F (a t) (b t) s)) hrect'
  rw [hswap, ← intervalIntegral.integral_div]
  exact integrated_translation_average_le hF hF₀ hg hgc hgm hs hlu hba haC hleft hright

/-- A ceil-sampled function is constant on each open cell of width `1/r`.
The boundary singleton does not affect its interval integral. -/
theorem ceil_cell_eq {r h : ℕ} (hr : 0 < r) (t : ℝ)
    (ht : t ∈ Ioo ((h : ℝ) / r) ((h + 1 : ℕ) / (r : ℝ))) :
    ⌈t * (r : ℝ)⌉₊ = h + 1 := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  apply (Nat.ceil_eq_iff (Nat.succ_ne_zero h)).mpr
  constructor
  · simpa using (div_lt_iff₀ hrR).mp ht.1
  · exact (le_div_iff₀ hrR).mp ht.2.le

theorem ceil_cell_integrable (φ : ℕ → ℝ) {r h : ℕ} (hr : 0 < r) :
    IntervalIntegrable (fun t => φ ⌈t * (r : ℝ)⌉₊) volume
      ((h : ℝ) / r) ((h + 1 : ℕ) / (r : ℝ)) := by
  have hab : (h : ℝ) / r ≤ (h + 1 : ℕ) / (r : ℝ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ h) (Nat.cast_nonneg r)
  apply (intervalIntegrable_const (c := φ (h + 1))).congr_uIoo
  intro t ht
  rw [uIoo_of_le hab] at ht
  change φ (h + 1) = φ ⌈t * (r : ℝ)⌉₊
  rw [ceil_cell_eq hr t ht]

theorem ceil_cell_integral (φ : ℕ → ℝ) {r h : ℕ} (hr : 0 < r) :
    (∫ t in (h : ℝ) / r..(h + 1 : ℕ) / (r : ℝ), φ ⌈t * (r : ℝ)⌉₊) =
      φ (h + 1) / (r : ℝ) := by
  have hab : (h : ℝ) / r ≤ (h + 1 : ℕ) / (r : ℝ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ h) (Nat.cast_nonneg r)
  calc
    _ = ∫ _ in (h : ℝ) / r..(h + 1 : ℕ) / (r : ℝ), φ (h + 1) :=
      intervalIntegral.integral_congr_Ioo_of_le hab fun t ht => by rw [ceil_cell_eq hr t ht]
    _ = φ (h + 1) / (r : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      push_cast
      ring

/-- Exact finite row/sampling identity before the floor endpoint is
extended. This version keeps the harmless `h+1` reindexing explicit. -/
theorem ceil_step_integral (φ : ℕ → ℝ) {r N : ℕ} (hr : 0 < r) (hrN : r ≤ N) :
    (∫ t in (1 : ℝ)..(N : ℝ) / r, φ ⌈t * (r : ℝ)⌉₊) =
      (∑ h ∈ Finset.Ico r N, φ (h + 1)) / (r : ℝ) := by
  have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (f := fun t => φ ⌈t * (r : ℝ)⌉₊) (a := fun h : ℕ => (h : ℝ) / r)
    hrN (fun h _ => ceil_cell_integrable φ hr)
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [div_self hrR] at h
  rw [← h]
  simp_rw [ceil_cell_integral φ hr]
  rw [Finset.sum_div]

/-- Reindex the exact sampling identity using the source's row indices. -/
theorem ceil_step_integral_Icc (φ : ℕ → ℝ) {r N : ℕ} (hr : 0 < r) (hrN : r ≤ N) :
    (∫ t in (1 : ℝ)..(N : ℝ) / r, φ ⌈t * (r : ℝ)⌉₊) =
      (∑ h ∈ Finset.Icc (r + 1) N, φ h) / (r : ℝ) := by
  rw [ceil_step_integral φ hr hrN]
  congr 1
  apply Finset.sum_bij (fun h _ => h + 1)
  · intro h hh
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hh ⊢
    omega
  · intro h hh k hk heq
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨k - 1, ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      omega
    · omega
  · intro h hh
    rfl

/-- Integrability of a bounded ceil-sampled function on any bounded interval. -/
theorem bounded_ceil_step_intervalIntegrable (φ : ℕ → ℝ) {r : ℕ} {M : ℝ}
    (hbound : ∀ n, |φ n| ≤ M) (l u : ℝ) :
    IntervalIntegrable (fun t => φ ⌈t * (r : ℝ)⌉₊) volume l u := by
  have hm : Measurable (fun t : ℝ => φ ⌈t * (r : ℝ)⌉₊) :=
    (measurable_of_countable φ).comp
      (Nat.ceil_mono.measurable.comp (measurable_id.mul_const (r : ℝ)))
  exact (intervalIntegrable_const (c := M)).mono_fun'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
      change ‖φ ⌈t * (r : ℝ)⌉₊‖ ≤ M
      rw [Real.norm_eq_abs]
      exact hbound _)

/-- Extend a nonnegative sampled row to `c` and discard its first interval.
Positivity means that extending the floor endpoint costs no error term. -/
theorem finite_row_le_cutoff (φ : ℕ → ℝ) {r N : ℕ} {c ε M : ℝ}
    (hr : 0 < r) (hrN : r ≤ N) (hNc : (N : ℝ) / r ≤ c)
    (hε : 0 ≤ ε)
    (hφ₀ : ∀ n, 0 ≤ φ n) (hφM : ∀ n, φ n ≤ M) :
    (∑ h ∈ Finset.Icc (r + 1) N, φ h) / (r : ℝ) ≤
      ε * M + ∫ t in 1 + ε..c, φ ⌈t * (r : ℝ)⌉₊ := by
  have hbound : ∀ n, |φ n| ≤ M := fun n => by rw [abs_of_nonneg (hφ₀ n)]; exact hφM n
  have hi := bounded_ceil_step_intervalIntegrable φ (r := r) hbound
  have h1N : (1 : ℝ) ≤ (N : ℝ) / r := by
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    rw [le_div_iff₀ hrR, one_mul]
    exact_mod_cast hrN
  have hext : (∫ t in (1 : ℝ)..(N : ℝ) / r, φ ⌈t * (r : ℝ)⌉₊) ≤
      ∫ t in (1 : ℝ)..c, φ ⌈t * (r : ℝ)⌉₊ :=
    intervalIntegral.integral_mono_interval le_rfl h1N hNc
      (Filter.Eventually.of_forall fun _ => hφ₀ _) (hi 1 c)
  have hsmall : (∫ t in (1 : ℝ)..1 + ε, φ ⌈t * (r : ℝ)⌉₊) ≤ ε * M := by
    have h := intervalIntegral.integral_mono_on (μ := volume)
      (show (1 : ℝ) ≤ 1 + ε by linarith) (hi 1 (1 + ε)) intervalIntegrable_const
      (fun _ _ => hφM _)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] using h
  rw [ceil_step_integral_Icc φ hr hrN] at hext
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hi 1 (1 + ε)) (hi (1 + ε) c)
  linarith

/-- The exact row summand, using the constant extension at zero only outside
the row's positive index range. -/
def rowSummand (J : ℕ → ℝ) (g : ℝ → ℝ) (r h : ℕ) : ℝ :=
  g (logSample J h - logSample J (h - r : ℕ))

theorem rowSummand_input_nonneg {J : ℕ → ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n) (r h : ℕ) :
    0 ≤ logSample J h - logSample J (h - r : ℕ) := by
  apply sub_nonneg.mpr
  apply logSample_monotone hJ hpos
  exact_mod_cast Nat.sub_le h r

theorem rowSummand_eq_log_ratio {J : ℕ → ℝ} {g : ℝ → ℝ}
    (hpos : ∀ n, 1 ≤ n → 0 < J n) {r h : ℕ} (hrh : r < h) :
    rowSummand J g r h = g (Real.log (J (h - r) / J h)) := by
  rw [rowSummand, logSample_sub_nat hpos (by omega) (by omega)]

theorem rowSummand_sum_eq {J : ℕ → ℝ} {g : ℝ → ℝ}
    (hpos : ∀ n, 1 ≤ n → 0 < J n) (r N : ℕ) :
    (∑ h ∈ Finset.Icc (r + 1) N, rowSummand J g r h) =
      ∑ h ∈ Finset.Icc (r + 1) N, g (Real.log (J (h - r) / J h)) := by
  apply Finset.sum_congr rfl
  intro h hh
  exact rowSummand_eq_log_ratio hpos (by have := (Finset.mem_Icc.mp hh).1; omega)

/-- Bounded continuous envelopes of measurable nonnegative inputs are
interval integrable; the inputs need be nonnegative only on the interval. -/
theorem bounded_envelope_intervalIntegrable {g f : ℝ → ℝ}
    (hgc : ContinuousOn g (Ici 0)) (hf : Measurable f) {l u M : ℝ}
    (hf₀ : ∀ t ∈ uIoc l u, 0 ≤ f t)
    (hgbound : ∀ T, 0 ≤ T → |g T| ≤ M) :
    IntervalIntegrable (fun t => g (f t)) volume l u := by
  have hc : Continuous (fun x : ℝ => g (max 0 x)) :=
    hgc.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hm : AEStronglyMeasurable (fun t => g (f t)) (volume.restrict (uIoc l u)) := by
    apply ((hc.measurable.comp hf).aestronglyMeasurable
      (μ := volume.restrict (uIoc l u))).congr
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    change g (max 0 (f t)) = g (f t)
    rw [max_eq_right (hf₀ t ht)]
  apply (intervalIntegrable_const (c := M)).mono_fun' hm
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_eq_abs]
  exact hgbound _ (hf₀ t ht)

/-- Compare the cutoff integral of the actual finite row with the translated
profile. This is uniform in `t` at the explicit single rounding threshold. -/
theorem cutoff_row_integral_le {J : ℕ → ℝ} {g : ℝ → ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hgc : ContinuousOn g (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    {c ε η s M : ℝ} (hc : 1 ≤ c) (hε : 0 < ε) (hεc : 1 + ε ≤ c)
    (hη : 0 < η) (hηε : η < ε) (hscale : c / η ≤ Real.exp s)
    (hgbound : ∀ T, 0 ≤ T → |g T| ≤ M) :
    (∫ t in 1 + ε..c, rowSummand J g ⌊Real.exp s⌋₊
      ⌈t * (⌊Real.exp s⌋₊ : ℝ)⌉₊) ≤
      ∫ t in 1 + ε..c,
        g (translationDifference (logProfile J) (Real.log (t + η))
          (Real.log (t - 1 - η)) s) := by
  have hF := logProfile_monotone hJ hpos
  have hDmeas : Measurable (fun t =>
      translationDifference (logProfile J) (Real.log (t + η))
        (Real.log (t - 1 - η)) s) :=
    (hF.measurable.comp (measurable_const.add
      (Real.measurable_log.comp (measurable_id.add measurable_const)))).sub
      (hF.measurable.comp (measurable_const.add
        (Real.measurable_log.comp ((measurable_id.sub measurable_const).sub measurable_const))))
  have hD₀ : ∀ t ∈ Icc (1 + ε) c,
      0 ≤ translationDifference (logProfile J) (Real.log (t + η))
        (Real.log (t - 1 - η)) s := by
    intro t ht
    have hm := uniform_rounding_margins hc hε hη hηε ht hscale
    exact translationDifference_nonneg hF
      (Real.log_le_log hm.2.2.2.1 (by linarith)) s
  have hright := bounded_envelope_intervalIntegrable hgc hDmeas
    (by
      intro t ht
      rw [uIoc_of_le hεc] at ht
      exact hD₀ t ⟨ht.1.le, ht.2⟩) hgbound
  have hbound : ∀ h, |rowSummand J g ⌊Real.exp s⌋₊ h| ≤ M := fun h =>
    hgbound _ (rowSummand_input_nonneg hJ hpos _ h)
  apply intervalIntegral.integral_mono_on hεc
    (bounded_ceil_step_intervalIntegrable _ hbound _ _) hright
  intro t ht
  have hm := uniform_rounding_margins hc hε hη hηε ht hscale
  have hidx := ceil_floor_index_pos hm.1 hm.2.1
  have hidx' : ⌊Real.exp s⌋₊ < ⌈t * (⌊Real.exp s⌋₊ : ℝ)⌉₊ := by omega
  rw [rowSummand_eq_log_ratio hpos hidx']
  have hinput₀ := rowSummand_input_nonneg hJ hpos ⌊Real.exp s⌋₊
    ⌈t * (⌊Real.exp s⌋₊ : ℝ)⌉₊
  rw [logSample_sub_nat hpos (by omega) (by omega)] at hinput₀
  exact hgm hinput₀ (hD₀ t ht)
    (logSample_ceil_floor_le hJ hpos hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1
      hm.2.2.2.2.1 hm.2.2.2.2.2)

/-- Exact asymptotic lower bound from the prefix entropy producer.
This assumption is weaker bookkeeping than any final scale comparison:
it concerns only one finite conductor row at each sufficiently large r. -/
def RawRowLowerBound (J : ℕ → ℝ) (g : ℝ → ℝ) (c Δ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r → 0 < r →
    Δ ≤ δ + (∑ h ∈ Finset.Icc (r + 1) ⌊c * (r : ℝ)⌋₊,
      g (Real.log (J (h - r) / J h))) / (r : ℝ)

theorem conductor_floor_bounds {c : ℝ} {r : ℕ} (hc : 1 ≤ c) (hr : 0 < r) :
    r ≤ ⌊c * (r : ℝ)⌋₊ ∧ (⌊c * (r : ℝ)⌋₊ : ℝ) / r ≤ c := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  constructor
  · apply Nat.le_floor
    nlinarith
  · rw [div_le_iff₀ hrR]
    exact Nat.floor_le (mul_nonneg (by linarith) hrR.le)

/-- A raw finite row lower bound produces the pointwise rounded integral
lower bound with arbitrary fixed slack. -/
theorem raw_row_le_translated_integral {J : ℕ → ℝ} {g : ℝ → ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hgc : ContinuousOn g (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    {c ε η s M Δ δ : ℝ} {R : ℕ}
    (hc : 1 ≤ c) (hε : 0 < ε) (hεc : 1 + ε ≤ c)
    (hη : 0 < η) (hηε : η < ε)
    (hscale : c / η ≤ Real.exp s) (hR : R ≤ ⌊Real.exp s⌋₊)
    (hrow : ∀ r, R ≤ r → 0 < r →
      Δ ≤ δ + (∑ h ∈ Finset.Icc (r + 1) ⌊c * (r : ℝ)⌋₊,
        g (Real.log (J (h - r) / J h))) / (r : ℝ))
    (hg₀ : ∀ T, 0 ≤ T → 0 ≤ g T) (hgM : ∀ T, 0 ≤ T → g T ≤ M) :
    Δ ≤ δ + ε * M + ∫ t in 1 + ε..c,
      g (translationDifference (logProfile J) (Real.log (t + η))
        (Real.log (t - 1 - η)) s) := by
  have hm := uniform_rounding_margins hc hε hη hηε
    (t := 1 + ε) (by exact ⟨le_rfl, hεc⟩) hscale
  have hr : 0 < ⌊Real.exp s⌋₊ := by
    have h : 1 ≤ ⌊Real.exp s⌋₊ := Nat.le_floor (by simpa using hm.1)
    omega
  have hrow' := hrow _ hR hr
  rw [← rowSummand_sum_eq hpos] at hrow'
  have hN := conductor_floor_bounds hc hr
  have hcut := finite_row_le_cutoff (rowSummand J g ⌊Real.exp s⌋₊)
    hr hN.1 hN.2 hε.le
    (fun h => hg₀ _ (rowSummand_input_nonneg hJ hpos _ h))
    (fun h => hgM _ (rowSummand_input_nonneg hJ hpos _ h))
  have hgbound : ∀ T, 0 ≤ T → |g T| ≤ M := fun T hT => by
    rw [abs_of_nonneg (hg₀ T hT)]
    exact hgM T hT
  have hcomp := cutoff_row_integral_le hJ hpos hgc hgm hc hε hεc hη hηε hscale hgbound
  linarith

/-- Average a pointwise row lower bound; fixed small slack remains fixed.
This avoids a separate Cesàro theorem for a vanishing row-error function. -/
theorem pointwise_row_average_le {F g a b : ℝ → ℝ}
    (hF : Monotone F) (hF₀ : ∀ s, 0 ≤ F s)
    (hg : ConcaveOn ℝ (Ici 0) g) (hgc : ContinuousOn g (Ici 0))
    (hgm : MonotoneOn g (Ici 0)) (ha : Measurable a) (hb : Measurable b)
    {s₀ S l u C M Δ δ ε : ℝ} (hs : s₀ < S) (hlu : l ≤ u)
    (hba : ∀ t ∈ Icc l u, b t ≤ a t) (haC : ∀ t ∈ Icc l u, a t ≤ C)
    (hgbound : ∀ T, 0 ≤ T → |g T| ≤ M)
    (hright : IntervalIntegrable
      (fun t => g ((a t - b t) * (F (S + C) / (S - s₀)))) volume l u)
    (hrow : ∀ s ∈ Icc s₀ S,
      Δ ≤ δ + ε * M + ∫ t in l..u, g (translationDifference F (a t) (b t) s)) :
    Δ ≤ δ + ε * M + ∫ t in l..u,
      g ((a t - b t) * (F (S + C) / (S - s₀))) := by
  have hrect := bounded_translation_rectangle_integrable hF hgc ha hb
    (s₀ := s₀) (S := S) (l := l) (u := u)
    (by
      intro t ht
      rw [uIoc_of_le hlu] at ht
      exact hba t ⟨ht.1.le, ht.2⟩) hgbound
  have hprod : Integrable
      (fun z : ℝ × ℝ => g (translationDifference F (a z.2) (b z.2) z.1))
      ((volume.restrict (Ioc s₀ S)).prod (volume.restrict (Ioc l u))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    simpa only [uIoc_of_le hs.le, uIoc_of_le hlu, IntegrableOn] using hrect
  have hi : IntervalIntegrable
      (fun s => ∫ t in l..u, g (translationDifference F (a t) (b t) s)) volume s₀ S := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr
    simpa only [intervalIntegral.integral_of_le hlu, IntegrableOn] using
      hprod.integral_prod_left
  have havg := averaged_row_integral_le hF hF₀ hg hgc hgm ha hb hs hlu hba haC hgbound hright
  have hlow := intervalIntegral.integral_mono_on (μ := volume) hs.le
    (intervalIntegrable_const (c := Δ - δ - ε * M)) hi
    (fun s hmem => by have hh := hrow s hmem; linarith)
  have hlow' : Δ - δ - ε * M ≤
      (∫ s in s₀..S, ∫ t in l..u, g (translationDifference F (a t) (b t) s)) /
        (S - s₀) := by
    apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hlow
  linarith

/-- Produce the actual averaged scale inequality from raw finite rows.
The only law-specific premise is `RawRowLowerBound`; it does not include
the endpoint integral comparison or the conclusion of scale decay. -/
theorem raw_rows_produce_averaged_scale {J : ℕ → ℝ} {g : ℝ → ℝ}
    (hJ : AntitoneOn J (Ici 1)) (hpos : ∀ n, 1 ≤ n → 0 < J n)
    (hone : J 1 ≤ 1) (hg : ConcaveOn ℝ (Ici 0) g)
    (hgc : ContinuousOn g (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    {c Δ M : ℝ} (hc : 1 < c)
    (hg₀ : ∀ T, 0 ≤ T → 0 ≤ g T) (hgM : ∀ T, 0 ≤ T → g T ≤ M)
    (hrow : RawRowLowerBound J g c Δ) :
    ∀ ε η δ : ℝ, 0 < ε → ε < c - 1 → ε < 1 →
      0 < η → η < ε / 2 → 0 < δ → ∃ s₀ : ℝ, ∀ S : ℝ, s₀ < S →
        Δ ≤ δ + ε * M + ∫ t in 1 + ε..c,
          g ((Real.log (t + η) - Real.log (t - 1 - η)) *
            (logProfile J (S + Real.log (c + 1)) / (S - s₀))) := by
  intro ε η δ hε hεc hε1 hη hηε hδ
  obtain ⟨R, hRrow⟩ := hrow δ hδ
  let K : ℝ := max (c / η) ((R : ℝ) + 1)
  have hK : 0 < K := by
    have hR₀ : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
    exact lt_of_lt_of_le (by linarith : 0 < (R : ℝ) + 1) (le_max_right _ _)
  refine ⟨Real.log K, ?_⟩
  intro S hS
  have hεc' : 1 + ε ≤ c := by linarith
  have hηε' : η < ε := by linarith
  have hη1 : η ≤ 1 := by linarith
  have hscale : ∀ s, Real.log K ≤ s → c / η ≤ Real.exp s := by
    intro s hs
    have hh := Real.exp_le_exp.mpr hs
    rw [Real.exp_log hK] at hh
    exact (le_max_left _ _).trans hh
  have hR : ∀ s, Real.log K ≤ s → R ≤ ⌊Real.exp s⌋₊ := by
    intro s hs
    have hh := Real.exp_le_exp.mpr hs
    rw [Real.exp_log hK] at hh
    apply Nat.le_floor
    exact (by linarith : (R : ℝ) ≤ (R : ℝ) + 1).trans ((le_max_right _ _).trans hh)
  let a : ℝ → ℝ := fun t => Real.log (t + η)
  let b : ℝ → ℝ := fun t => Real.log (t - 1 - η)
  have hA : ∀ t ∈ Icc (1 + ε) c, 0 < t + η := by
    intro t ht
    linarith [ht.1]
  have hB : ∀ t ∈ Icc (1 + ε) c, 0 < t - 1 - η := by
    intro t ht
    linarith [ht.1]
  have hba : ∀ t ∈ Icc (1 + ε) c, b t ≤ a t := by
    intro t ht
    exact Real.log_le_log (hB t ht) (by linarith)
  have haC : ∀ t ∈ Icc (1 + ε) c, a t ≤ Real.log (c + 1) := by
    intro t ht
    exact Real.log_le_log (hA t ht) (by linarith [ht.2])
  have ha : Measurable a := Real.measurable_log.comp (measurable_id.add measurable_const)
  have hb : Measurable b :=
    Real.measurable_log.comp ((measurable_id.sub measurable_const).sub measurable_const)
  have hac : ContinuousOn a (Icc (1 + ε) c) := by
    apply Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
    intro t ht
    exact (hA t ht).ne'
  have hbc : ContinuousOn b (Icc (1 + ε) c) := by
    apply Real.continuousOn_log.comp ((continuous_id.sub continuous_const).sub continuous_const).continuousOn
    intro t ht
    exact (hB t ht).ne'
  have hF := logProfile_monotone hJ hpos
  have hF₀ := logProfile_nonneg hJ hpos hone
  have hendpoint₀ : 0 ≤ logProfile J (S + Real.log (c + 1)) / (S - Real.log K) :=
    div_nonneg (hF₀ _) (sub_nonneg.mpr hS.le)
  have hright : IntervalIntegrable
      (fun t => g ((a t - b t) *
        (logProfile J (S + Real.log (c + 1)) / (S - Real.log K))))
      volume (1 + ε) c := by
    apply ContinuousOn.intervalIntegrable_of_Icc hεc'
    exact hgc.comp ((hac.sub hbc).mul_const _) fun t ht =>
      mul_nonneg (sub_nonneg.mpr (hba t ht)) hendpoint₀
  have hgbound : ∀ T, 0 ≤ T → |g T| ≤ M := fun T hT => by
    rw [abs_of_nonneg (hg₀ T hT)]
    exact hgM T hT
  exact pointwise_row_average_le hF hF₀ hg hgc hgm ha hb hS hεc' hba haC hgbound hright
    (fun s hs => raw_row_le_translated_integral hJ hpos hgc hgm hc.le hε hεc'
      hη hηε' (hscale s hs.1) (hR s hs.1) hRrow hg₀ hgM)

end Collatz.TiltedSyracuseLaws.LogScale
