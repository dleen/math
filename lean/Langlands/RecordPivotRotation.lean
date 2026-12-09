import Langlands.RecordPivotPath
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A uniform linear supply of adjacent records on a clock-one prefix

The sampled phase interval is the open interval in §4 of
`results/cubic-fields-at-collatz-records.md`. For a lower bound one can avoid
equidistribution. Every 200 odd steps move the phase backwards by
`117 - 200 * log₂(3/2)` modulo one. This defect lies between `1/200` and the
length of the interval. Rounding down the ratio of the current phase to the
defect produces a hit after at most 200 such moves, independently of the seed.
-/

namespace Langlands.RecordPivotRotation

open RecordPivotPath

noncomputable section

open scoped Classical

/-- The gain in base-two log height per odd step on the prefix. -/
def slope : ℝ := Real.logb 2 (3 / 2)

/-- The strict adjacent-record window for the departure at index `i`. -/
def RecordPhase (phase : ℝ) (i : ℕ) : Prop :=
  2 - 2 * slope < Int.fract (phase + (i : ℝ) * slope) ∧
    Int.fract (phase + (i : ℝ) * slope) < 1

private def defect : ℝ := 117 - 200 * slope

private theorem slope_lt_one : slope < 1 := by
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  simpa only [slope, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h

set_option exponentiation.threshold 512 in
private theorem pivot_pow_ineq_1 : (200 : ℕ) * 3 ^ 200 < 199 * 2 ^ 317 := by norm_num

set_option exponentiation.threshold 512 in
private theorem pivot_pow_ineq_2 : (2 : ℕ) ^ 320 < 3 ^ 202 := by norm_num

private theorem defect_bounds_aux (m a b c d : ℕ)
    (hab : m + a = b) (h1 : 200 * 3 ^ m < 199 * 2 ^ b) (h2 : 2 ^ (c + d) < 3 ^ d) :
    (1 / 200 : ℝ) < (a : ℝ) - (m : ℝ) * slope ∧
    (c : ℝ) < (d : ℝ) * slope := by
  let r : ℝ := (2 : ℝ) ^ a / (3 / 2 : ℝ) ^ m
  have hr : 0 < r := by dsimp [r]; positivity
  have hinv : r⁻¹ < (199 / 200 : ℝ) := by
    dsimp [r]
    rw [inv_div, div_pow, div_div, ← pow_add, hab,
      div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 200),
      mul_comm ((3 : ℝ) ^ m) (200 : ℝ)]
    have h1r : ((200 * 3 ^ m : ℕ) : ℝ) < ((199 * 2 ^ b : ℕ) : ℝ) := Nat.cast_lt.mpr h1
    simpa [Nat.cast_mul, Nat.cast_pow] using h1r
  have hlogr := Real.one_sub_inv_le_log_of_pos hr
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hdef : (a : ℝ) - (m : ℝ) * slope = Real.log r / Real.log 2 := by
    change (a : ℝ) - (m : ℝ) * slope = Real.logb 2 ((2 : ℝ) ^ a / (3 / 2 : ℝ) ^ m)
    rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    simp [slope]
  constructor
  · rw [hdef, lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith
  · have h2r : (2 : ℝ) ^ c < (3 / 2 : ℝ) ^ d := by
      rw [div_pow, lt_div_iff₀ (by positivity), ← pow_add]
      have h2' : ((2 ^ (c + d) : ℕ) : ℝ) < ((3 ^ d : ℕ) : ℝ) := Nat.cast_lt.mpr h2
      simpa [Nat.cast_pow] using h2'
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h2r
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    simpa [slope] using h

/-- The two numerical inputs are comparisons of literal rational powers. -/
private theorem defect_bounds : (1 / 200 : ℝ) < defect ∧ defect < 2 * slope - 1 := by
  have h := defect_bounds_aux 200 117 317 118 202 (by norm_num) pivot_pow_ineq_1 pivot_pow_ineq_2
  unfold defect
  norm_num at h
  exact ⟨h.1, by linarith [h.2]⟩

private theorem exists_hit (x : ℝ) : ∃ k : ℕ, 0 < k ∧ k ≤ 200 ∧ RecordPhase x (200 * k) := by
  let t := Int.fract x
  let k := ⌊t / defect⌋₊ + 1
  let r : ℝ := 1 + t - (k : ℝ) * defect
  have hd : 0 < defect := lt_trans (by norm_num) defect_bounds.1
  have ht : 0 ≤ t := Int.fract_nonneg x
  have ht' : t < 1 := Int.fract_lt_one x
  have hq : 0 ≤ t / defect := div_nonneg ht hd.le
  have hk : (k : ℝ) = (⌊t / defect⌋₊ : ℝ) + 1 := by simp [k]
  have hfloor : (⌊t / defect⌋₊ : ℝ) * defect ≤ t :=
    (le_div_iff₀ hd).mp (Nat.floor_le hq)
  have hrle : 1 - defect ≤ r := by
    dsimp only [r]
    rw [hk, add_mul, one_mul]
    linarith only [hfloor]
  have hrlt : r < 1 := by
    have hmul : t < (k : ℝ) * defect := (div_lt_iff₀ hd).mp (by
      rw [hk]
      exact Nat.lt_floor_add_one (t / defect))
    dsimp only [r]
    linarith only [hmul]
  have hkrange : k ≤ 200 := by
    have h200 : t / defect < (200 : ℝ) := (div_lt_iff₀ hd).mpr (by
      linarith only [ht', defect_bounds.1])
    have hf : ⌊t / defect⌋₊ < 200 := (Nat.floor_lt hq).mpr h200
    dsimp only [k]
    omega
  have hfract : Int.fract (x + ((200 * k : ℕ) : ℝ) * slope) = r := by
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith only [hrle, defect_bounds.2, slope_lt_one], hrlt,
      ⌊x⌋ + 117 * (k : ℤ) - 1, ?_⟩
    push_cast
    dsimp only [r, t, defect, Int.fract]
    ring
  refine ⟨k, by dsimp only [k]; omega, hkrange, ?_⟩
  unfold RecordPhase
  rw [hfract]
  exact ⟨by linarith only [hrle, defect_bounds.2], hrlt⟩

private theorem block_hit (phase : ℝ) (b : ℕ) :
    ∃ i : ℕ, 40000 * b < i ∧ i ≤ 40000 * (b + 1) ∧ 50 ∣ i ∧ RecordPhase phase i := by
  let base := 40000 * b
  obtain ⟨k, hkpos, hk, hphase⟩ := exists_hit (phase + (base : ℝ) * slope)
  refine ⟨base + 200 * k, ?_, ?_, ⟨800 * b + 4 * k, ?_⟩, ?_⟩
  · dsimp only [base]
    omega
  · dsimp only [base]
    omega
  · dsimp only [base]
    omega
  · have he : phase + ((base + 200 * k : ℕ) : ℝ) * slope =
        (phase + (base : ℝ) * slope) + ((200 * k : ℕ) : ℝ) * slope := by
      push_cast
      ring
    simpa only [RecordPhase, he] using hphase

/-- The indices of strict phase hits in the manuscript's time and stride window. -/
def phaseIndices (phase : ℝ) (h : ℕ) : Finset ℕ :=
  (Finset.Icc 4 (h - 5)).filter fun i => 50 ∣ i ∧ RecordPhase phase i

theorem mem_phaseIndices {phase : ℝ} {h i : ℕ} : i ∈ phaseIndices phase h ↔
    4 ≤ i ∧ i ≤ h - 5 ∧ 50 ∣ i ∧ RecordPhase phase i := by
  simp only [phaseIndices, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- An explicit linear lower bound, uniform in the real seed phase. -/
theorem recordPhase_count (phase : ℝ) (h : ℕ) : (h - 5) / 40000 ≤ (phaseIndices phase h).card := by
  choose pick hpick using block_hit phase
  rw [← Finset.card_range ((h - 5) / 40000)]
  apply Finset.card_le_card_of_injOn pick
  · intro b hb
    have hb' := Finset.mem_range.mp hb
    obtain ⟨hl, hu, hdvd, hphase⟩ := hpick b
    have hdiv : 40000 * ((h - 5) / 40000) ≤ h - 5 := by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self (h - 5) 40000
    have hfour : 4 ≤ pick b := by
      obtain ⟨c, hc⟩ := hdvd
      omega
    exact mem_phaseIndices.mpr ⟨hfour, by omega, hdvd, hphase⟩
  · intro b _ c _ hbc
    obtain ⟨hbl, hbu, _, _⟩ := hpick b
    obtain ⟨hcl, hcu, _, _⟩ := hpick c
    omega

/-- The log height at the actual seed, using the affine coordinate `x+1`. -/
def seedPhase (h u : ℕ) : ℝ := Real.logb 2 ((seed h u : ℝ) + 1)

/-- The first crossed level is `2^firstLevel`. -/
def firstLevel (phase : ℝ) (i : ℕ) : ℕ := ⌊phase + (i : ℝ) * slope⌋₊ + 1

private theorem log_gain_twice : Real.logb 2 (9 / 8) = 2 * slope - 1 := by
  rw [show (9 / 8 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℕ) / 2 by norm_num,
    Real.logb_div (by positivity) (by norm_num), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num [slope]

/-- Every counted hit gives two consecutive first exits on the actual path. -/
theorem isDyadicPair_of_mem_phaseIndices {h u i : ℕ} (hu : 0 < u)
    (hi : i ∈ phaseIndices (seedPhase h u) h) :
    IsDyadicPair h u i (firstLevel (seedPhase h u) i) := by
  obtain ⟨hil, hiu, hidvd, hphase⟩ := mem_phaseIndices.mp hi
  let z := seedPhase h u + (i : ℝ) * slope
  let x : ℝ := (state h u i : ℝ) + 1
  let j := firstLevel (seedPhase h u) i
  have hx : 0 < x := by dsimp [x]; positivity
  have hslope : 0 ≤ slope := by
    unfold slope
    exact Real.logb_nonneg (by norm_num) (by norm_num)
  have hz : 0 ≤ z := by
    change 0 ≤ seedPhase h u + (i : ℝ) * slope
    refine add_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) hslope)
    unfold seedPhase
    exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by
      linarith only [Nat.cast_nonneg (α := ℝ) (seed h u)])
  have hlog : Real.logb 2 x = z := by
    change Real.logb 2 ((state h u i : ℝ) + 1) = z
    rw [state_add_one_eq_ratio_pow hu (show i ≤ h by omega),
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
    dsimp only [z, seedPhase, slope]
    ring
  have hj : (j : ℝ) = (⌊z⌋ : ℝ) + 1 := by
    change ((⌊z⌋₊ + 1 : ℕ) : ℝ) = _
    rw [Nat.cast_add, natCast_floor_eq_intCast_floor hz, Nat.cast_one]
  have hupper : Real.logb 2 x ≤ (j : ℝ) := by
    rw [hlog, hj]
    exact (Int.lt_floor_add_one z).le
  have hlower : (j : ℝ) < Real.logb 2 ((9 / 8 : ℝ) * x) := by
    rw [hj, Real.logb_mul (by norm_num) hx.ne', log_gain_twice, hlog]
    have hgt : 2 - 2 * slope < Int.fract z := hphase.1
    rw [Int.fract] at hgt
    linarith only [hgt]
  have hlo := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2)
    (mul_pos (by norm_num : (0 : ℝ) < 9 / 8) hx)).mp hlower
  have hhi := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx).mp hupper
  rw [Real.rpow_natCast] at hlo hhi
  change (2 : ℝ) ^ j < (9 / 8 : ℝ) * ((state h u i : ℝ) + 1) at hlo
  exact isDyadicPair_of_window hu hil (by omega) hidvd (by linarith only [hlo]) hhi

/-- These hits are separated in height as well as in odd time. -/
theorem phaseIndices_levels_separated {h u i k : ℕ} (hu : 0 < u)
    (hi : i ∈ phaseIndices (seedPhase h u) h) (hk : k ∈ phaseIndices (seedPhase h u) h)
    (hik : i < k) : firstLevel (seedPhase h u) i + 1 < firstLevel (seedPhase h u) k :=
  dyadicPair_disjoint (isDyadicPair_of_mem_phaseIndices hu hi)
    (isDyadicPair_of_mem_phaseIndices hu hk) hik

end

end Langlands.RecordPivotRotation
