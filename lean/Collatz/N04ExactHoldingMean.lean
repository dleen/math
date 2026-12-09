import Collatz.N04ValuationTailProfile
import Collatz.N04RelativeClockAssembly

/-!
# Full actual holding mean and its finite valuation cap

The integer valuation potential is an exact harmonic reward for the
horizontal kernel. Its finite-horizon remainder vanishes before the next
odd offset. Thus the full remaining mean is identified with the literal
valuation formula, rather than assumed as a law supplier.
-/

namespace Collatz.N04ExactHoldingMean

noncomputable section

open Set Filter MeasureTheory
open Collatz.ShortcutPair Collatz.ShortcutPair.Valuation
open Collatz.N04RawCompact Collatz.N04ClockControl Collatz.N04ClockTypicality
open Collatz.N04EvenClockControl Collatz.N04OddHolding
open Collatz.N04EpochClockControl
open Collatz.N04HoldingContinuityTransfer Collatz.N04IntegerHoldingTransfer
open Collatz.N04StoppedClockMartingale Collatz.N04RelativeClockAssembly
open Collatz.N04ValuationTailProfile
open scoped Classical Topology

/-- Equal two-adic integer valuations gain one valuation on addition. The
zero sum is included through literal divisibility, not v₂(0). -/
theorem pow_succ_dvd_add_of_equal {x y : ℤ} {e : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hvx : v x = e) (hvy : v y = e) :
    (2 : ℤ) ^ (e + 1) ∣ x + y := by
  obtain ⟨u, hu⟩ := (pow_dvd_iff e x).2 (Or.inr (by omega))
  obtain ⟨w, hw⟩ := (pow_dvd_iff e y).2 (Or.inr (by omega))
  have huOdd : Odd u := by
    apply Int.not_even_iff_odd.mp
    rintro ⟨t, ht⟩
    apply pow_succ_v_not_dvd hx
    rw [hvx]
    refine ⟨t, ?_⟩
    rw [hu, ht, pow_succ]
    ring
  have hwOdd : Odd w := by
    apply Int.not_even_iff_odd.mp
    rintro ⟨t, ht⟩
    apply pow_succ_v_not_dvd hy
    rw [hvy]
    refine ⟨t, ?_⟩
    rw [hw, ht, pow_succ]
    ring
  have heven : Even (u + w) := by
    apply Int.even_iff.mpr
    have h0 := Int.odd_iff.mp huOdd
    have h1 := Int.odd_iff.mp hwOdd
    omega
  obtain ⟨t, ht⟩ := heven
  refine ⟨t, ?_⟩
  rw [hu, hw, pow_succ]
  calc
    2 ^ e * u + 2 ^ e * w = 2 ^ e * (u + w) := by ring
    _ = (2 ^ e * 2) * t := by rw [ht]; ring

theorem pow_dvd_half {z : ℤ} {e : ℕ} (hz : (2 : ℤ) ^ (e + 1) ∣ z) :
    (2 : ℤ) ^ e ∣ z / 2 := by
  obtain ⟨t, ht⟩ := hz
  refine ⟨t, ?_⟩
  have heq : z = 2 * (2 ^ e * t) := by rw [ht, pow_succ]; ring
  rw [heq]
  simp

/-- Strengthening the existing one-sided valuation inequality to equality.
In the high branch the previously bounded partner is itself high. -/
theorem holdingBound_exact_step {e : ℕ} (he : 0 < e) {A D : ℤ}
    (hA : A ≠ 0) (hvA : v A = e) (hD : Even D) :
    holdingBound e (D / 2) + holdingBound e ((3 * D + A) / 2) + 2 =
      2 * holdingBound e D := by
  have heA : Even A := by
    apply even_iff_two_dvd.mpr
    have hd : (2 : ℤ) ^ 1 ∣ A := (pow_dvd_iff 1 A).2 (Or.inr (by omega))
    simpa using hd
  have heB : Even (3 * D + A) := (hD.mul_left 3).add heA
  by_cases hhigh : D = 0 ∨ e ≤ v D
  · rw [holdingBound_of_high hhigh]
    by_cases heq : D ≠ 0 ∧ v D = e
    · have hvhalf := v_half heq.1 hD
      have hnext : (2 : ℤ) ^ (e + 1) ∣ 3 * D + A :=
        pow_succ_dvd_add_of_equal (mul_ne_zero (by norm_num) heq.1) hA
          (by rw [v_three_mul]; exact heq.2) hvA
      have hpartner : (3 * D + A) / 2 = 0 ∨ e ≤ v ((3 * D + A) / 2) :=
        (pow_dvd_iff e _).1 (pow_dvd_half hnext)
      rw [holdingBound_of_low (half_ne_zero heq.1 hD) (by omega),
        holdingBound_of_high hpartner]
      omega
    · have hnext : (2 : ℤ) ^ (e + 1) ∣ D := by
        apply (pow_dvd_iff _ _).2
        rcases hhigh with hz | hv
        · exact Or.inl hz
        · right
          by_cases hz : D = 0
          · simp [hz, v] at hv
            omega
          · omega
      have hfirst : D / 2 = 0 ∨ e ≤ v (D / 2) :=
        (pow_dvd_iff e _).1 (pow_dvd_half hnext)
      have hnext3 : (2 : ℤ) ^ (v A + 1) ∣ 3 * D := by
        rw [hvA]
        exact dvd_mul_of_dvd_right hnext 3
      have hB : 3 * D + A ≠ 0 := by
        simpa [add_comm] using add_ne_zero_of_dvd hA hnext3
      have hvB : v (3 * D + A) = e := by
        simpa [add_comm, hvA] using v_add_eq_of_dvd hA hnext3
      have hvhalf := v_half hB heB
      rw [holdingBound_of_high hfirst,
        holdingBound_of_low (half_ne_zero hB heB) (by omega)]
      omega
  · have hnD : D ≠ 0 := by tauto
    have hvD : v D < e := by omega
    have hdvd : (2 : ℤ) ^ (v (3 * D) + 1) ∣ A := by
      apply (pow_dvd_iff _ _).2
      right
      rw [v_three_mul, hvA]
      omega
    have hn3 : 3 * D ≠ 0 := mul_ne_zero (by norm_num) hnD
    have hB := add_ne_zero_of_dvd hn3 hdvd
    have hvB : v (3 * D + A) = v D := by
      simpa [v_three_mul] using v_add_eq_of_dvd hn3 hdvd
    have hh0 := v_half hnD hD
    have hh1 := v_half hB heB
    rw [holdingBound_of_low hnD hvD,
      holdingBound_of_low (half_ne_zero hnD hD) (by omega),
      holdingBound_of_low (half_ne_zero hB heB) (by omega)]
    omega

def eta (p : State) : ℝ := (holdingBound (levelExponent p.level) p.offset : ℝ) - 1

theorem eta_nonneg (p : State) (hp : 0 < p.level) : 0 ≤ eta p := by
  have he : 0 < levelExponent p.level := lt_of_lt_of_le Nat.zero_lt_one (levelExponent_pos hp)
  have hb : (1 : ℝ) ≤ holdingBound (levelExponent p.level) p.offset := by
    exact_mod_cast holdingBound_pos he p.offset
  unfold eta
  linarith

theorem eta_le (p : State) : eta p ≤ (levelExponent p.level : ℝ) + 1 := by
  have hb : (holdingBound (levelExponent p.level) p.offset : ℝ) ≤
      (levelExponent p.level : ℝ) + 2 := by exact_mod_cast holdingBound_le _ _
  unfold eta
  linarith

theorem eta_odd (p : State) (hp : 0 < p.level) (hd : p.offset % 2 ≠ 0) : eta p = 0 := by
  have he : 0 < levelExponent p.level := lt_of_lt_of_le Nat.zero_lt_one (levelExponent_pos hp)
  have ho : Odd p.offset := Int.odd_iff.mpr (by omega)
  simp [eta, holdingBound_of_odd he ho]

theorem eta_horizontal_step (p : State) (hp : 0 < p.level) (hd : p.offset % 2 = 0) :
    eta p = 1 + (eta (advance p false) + eta (advance p true)) / 2 := by
  have he : 0 < levelExponent p.level := lt_of_lt_of_le Nat.zero_lt_one (levelExponent_pos hp)
  have heven : Even p.offset := Int.even_iff.mpr hd
  have hr := holdingBound_exact_step he (levelCoefficient_ne_zero hp) (v_levelCoefficient hp) heven
  have hrR : (holdingBound (levelExponent p.level) (p.offset / 2) : ℝ) +
      (holdingBound (levelExponent p.level) ((3 * p.offset + (1 - (3 : ℤ) ^ p.level)) / 2) : ℝ) + 2 =
        2 * (holdingBound (levelExponent p.level) p.offset : ℝ) := by exact_mod_cast hr
  rcases p with ⟨s, D⟩
  rw [advance_even_false s D hd, advance_even_true s D hd]
  simp only [eta]
  dsimp only at hrR
  have hnum : 3 * D + 1 - (3 : ℤ) ^ s = 3 * D + (1 - (3 : ℤ) ^ s) := by ring
  rw [hnum]
  linarith

def oddStop (p : State) : Prop := p.offset % 2 ≠ 0

/-- Surviving without an odd offset is a subset of raw nonabsorption.
The positive level is preserved on every horizontal child. -/
theorem holding_survival_le_absorption (n : ℕ) (p : State) (hp : 0 < p.level) :
    Binary.survival advance oddStop n p ≤ Binary.survival advance (fun q => q = absorbed) n p := by
  induction n generalizing p with
  | zero =>
    have hne : p ≠ absorbed := by intro h; rw [h] at hp; simp [absorbed] at hp
    by_cases hd : oddStop p <;> simp [Binary.survival, hd, hne]
  | succ n ih =>
    by_cases hd : oddStop p
    · simp only [Binary.survival, hd, ite_true]
      exact (Binary.survival_nonneg_le_one advance (fun q : State => q = absorbed)
        (n + 1) p).1
    · have he : p.offset % 2 = 0 := by unfold oddStop at hd; omega
      have hne : p ≠ absorbed := by intro h; rw [h] at hp; simp [absorbed] at hp
      have h0 := ih (advance p false) (by rw [Holding.advance_level_even he false]; exact hp)
      have h1 := ih (advance p true) (by rw [Holding.advance_level_even he true]; exact hp)
      simp only [Binary.survival, hd, hne, ite_false, Binary.avg]
      linarith

theorem holding_survival_tendsto_zero (p : State) (hp : 0 < p.level) :
    Tendsto (fun n => Binary.survival advance oddStop n p) atTop (𝓝 0) :=
  squeeze_zero (fun n => (Binary.survival_nonneg_le_one _ _ n p).1)
    (fun n => holding_survival_le_absorption n p hp) (ShortcutPair.survival_tendsto_zero p)

/-- Finite-horizon exact potential remainder, paid by literal holding
survival. No mean formula is a premise of the passage to completion. -/
theorem eta_finite_remainder (n : ℕ) (p : State) (hp : 0 < p.level) :
    0 ≤ eta p - positiveHoldingMean n p ∧
      eta p - positiveHoldingMean n p ≤
        ((levelExponent p.level : ℝ) + 1) * Binary.survival advance oddStop n p := by
  constructor
  · have hlo : positiveHoldingMean n p ≤ eta p := by
      simpa only [positiveHoldingMean, ne_of_gt hp, ite_false, rawEmbed, eta] using
        holdingCost_integer_le n p.level p.offset hp
    exact sub_nonneg.mpr hlo
  · induction n generalizing p with
    | zero =>
      by_cases hd : oddStop p
      · have hh := eta_odd p hp hd
        simp [positiveHoldingMean, holdingCost, Binary.survival, hd, hh]
      · simp only [positiveHoldingMean, ne_of_gt hp, ite_false, holdingCost,
          Binary.survival, hd, sub_zero, mul_one]
        exact eta_le p
    | succ n ih =>
      by_cases hd : oddStop p
      · have hpar : parityP (p.offset : Z2) = true := by rw [parityP_intCast]; exact parityZ_eq_true hd
        simp [positiveHoldingMean, ne_of_gt hp, holdingCost, rawEmbed, hpar, eta_odd p hp hd,
          Binary.survival, hd]
      · have he : p.offset % 2 = 0 := by unfold oddStop at hd; omega
        have hl0 := Holding.advance_level_even he false
        have hl1 := Holding.advance_level_even he true
        have h0 := ih (advance p false) (by omega)
        have h1 := ih (advance p true) (by omega)
        rw [hl0] at h0
        rw [hl1] at h1
        rw [positive_horizontal_mean_step n p hp he, eta_horizontal_step p hp he]
        simp only [Binary.survival, hd, ite_false, Binary.avg]
        linarith

/-- Exact full actual holding formula, with zero offset treated as high
valuation through holdingBound rather than the library v₂(0)=0 convention. -/
theorem remainingMean_formula (p : State) (hp : 0 < p.level) : remainingMean p = eta p := by
  have hrem : Tendsto (fun n => eta p - positiveHoldingMean n p) atTop (𝓝 0) :=
    squeeze_zero (fun n => (eta_finite_remainder n p hp).1)
      (fun n => (eta_finite_remainder n p hp).2)
      (by simpa only [mul_zero] using
        ((holding_survival_tendsto_zero p hp).const_mul ((levelExponent p.level : ℝ) + 1)))
  have hmean : Tendsto (fun n => positiveHoldingMean n p) atTop (𝓝 (eta p)) := by
    have h : Tendsto (fun n => eta p - (eta p - positiveHoldingMean n p))
        atTop (𝓝 (eta p - 0)) := tendsto_const_nhds.sub hrem
    simpa only [sub_sub_cancel, sub_zero] using h
  exact tendsto_nhds_unique (positiveMean_tendsto p) hmean

def etaAt (e : ℕ) (D : ℤ) : ℝ := (holdingBound e D : ℝ) - 1

/-- Exact capped offset formula, including the exceptional integer D=0. -/
theorem cappedOffset_formula (e : ℕ) (D : ℤ) :
    (cappedValuation e (D : Z2) : ℝ) +
      (if dyadicResidue e (D : Z2) = 0 then 1 else 0) = etaAt e D := by
  have hdiv : dyadicResidue e (D : Z2) = 0 ↔ D = 0 ∨ e ≤ v D := by
    rw [dyadicResidue_intCast_eq_zero, pow_dvd_iff]
  by_cases hz : D = 0
  · subst D
    simp [etaAt, holdingBound, cappedValuation_zero]
    ring
  · rw [cappedValuation_intCast _ _ hz]
    by_cases hv : e ≤ v D
    · rw [min_eq_right hv, ite_eq_left (hdiv.2 (Or.inr hv)), etaAt,
        holdingBound_of_high (Or.inr hv)]
      push_cast
      ring
    · rw [min_eq_left (le_of_lt (Nat.lt_of_not_ge hv)),
        ite_eq_right (fun h => hv ((hdiv.1 h).resolve_left hz)), etaAt,
        holdingBound_of_low hz (Nat.lt_of_not_ge hv)]
      push_cast
      ring

theorem cappedHoldingMean_formula (k : ℕ) (p : State) (hp : 0 < p.level) :
    cappedHoldingMean k (rawEmbed p) = etaAt (min (levelExponent p.level) k) p.offset := by
  dsimp only [cappedHoldingMean, rawEmbed]
  rw [cappedLevelExponent_intCast k p.level hp]
  exact cappedOffset_formula _ _

/-- Whenever the literal level valuation lies below the cap, the cap agrees
with the full actual holding mean exactly. -/
theorem remainingMean_eq_cap (k : ℕ) (p : State) (hp : 0 < p.level)
    (hk : levelExponent p.level ≤ k) : remainingMean p = cappedHoldingMean k (rawEmbed p) := by
  rw [remainingMean_formula p hp, cappedHoldingMean_formula k p hp, min_eq_left hk]
  rfl

theorem etaAt_cap_error (e k : ℕ) (D : ℤ) :
    |etaAt e D - etaAt (min e k) D| ≤ if e ≤ k then 0 else (e : ℝ) := by
  by_cases hek : e ≤ k
  · simp [hek]
  · rw [min_eq_right (by omega : k ≤ e), ite_eq_right hek]
    have he : (1 : ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hke : (k : ℝ) ≤ e := by exact_mod_cast (show k ≤ e by omega)
    by_cases hh : D = 0 ∨ e ≤ v D
    · have hhK : D = 0 ∨ k ≤ v D := by
        rcases hh with hz | hv
        · exact Or.inl hz
        · exact Or.inr (by omega)
      rw [etaAt, etaAt, holdingBound_of_high hh, holdingBound_of_high hhK]
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · have hD : D ≠ 0 := by tauto
      have hv : v D < e := by omega
      have hvR : (v D : ℝ) + 1 ≤ e := by exact_mod_cast (show v D + 1 ≤ e by omega)
      rw [etaAt, holdingBound_of_low hD hv]
      by_cases hvk : k ≤ v D
      · have hvkR : (k : ℝ) ≤ v D := by exact_mod_cast hvk
        rw [etaAt, holdingBound_of_high (Or.inr hvk)]
        push_cast
        rw [abs_le]
        constructor <;> linarith
      · rw [etaAt, holdingBound_of_low hD (by omega : v D < k)]
        simp

/-- Pointwise cap-tail error of the full actual holding mean. -/
theorem remainingMean_cap_error (k : ℕ) (p : State) (hp : 0 < p.level) :
    |remainingMean p - cappedHoldingMean k (rawEmbed p)| ≤
      if levelExponent p.level ≤ k then 0 else (levelExponent p.level : ℝ) := by
  rw [remainingMean_formula p hp, cappedHoldingMean_formula k p hp]
  exact etaAt_cap_error _ _ _

theorem even_levelExponent_bound (j : ℕ) (hj : 0 < j) :
    levelExponent (2 * j) ≤ 3 + padicValNat 2 j := by
  have h := levelExponent_le (show 0 < 2 * j by omega)
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num : (2 : ℕ) ≠ 0) (by omega : j ≠ 0),
    Nat.multiplicity_self (by decide)] at h
  rw [Nat.padicValNat_def]
  omega

theorem cap_difference_identity (k : ℕ) (p : State)
    (hs : p.level % 2 = 1) (hd : p.offset % 2 ≠ 0) :
    evenPredictable p - 1 - cappedBias k (rawEmbed p) =
      ((remainingMean (advance p false) - cappedHoldingMean k (rawEmbed (advance p false))) +
        (remainingMean (advance p true) - cappedHoldingMean k (rawEmbed (advance p true)))) / 2 := by
  have hp : 0 < p.level := by omega
  have he : evenEntry p := ⟨hs, hd⟩
  have hl0 : (advance p false).level % 2 = 0 := by
    rw [Holding.advance_level_odd_false hd]
    omega
  have hl1 : (advance p true).level % 2 = 0 := by
    rw [Holding.advance_level_odd_true hp hd]
    omega
  have h0 := rawStep_rawEmbed p false hp
  have h1 := rawStep_rawEmbed p true hp
  simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at h0 h1
  rw [evenPredictable, ite_eq_left he, evenRemaining_of_even _ hl0, evenRemaining_of_even _ hl1,
    cappedBias, h0, h1]
  ring

theorem cap_error_interior (k J : ℕ) (D : ℤ) (hJ : 0 < J) (hD : D % 2 ≠ 0) :
    |actualCapError k (⟨2 * J + 1, D⟩ : State)| ≤ tailProfile k J := by
  let p : State := ⟨2 * J + 1, D⟩
  have hp : 0 < p.level := by dsimp [p]; omega
  have hs : p.level % 2 = 1 := by dsimp [p]; omega
  have hd : p.offset % 2 ≠ 0 := hD
  have hl0 : (advance p false).level = 2 * (J + 1) := by
    rw [Holding.advance_level_odd_false hd]
    dsimp [p]
    omega
  have hl1 : (advance p true).level = 2 * J := by
    rw [Holding.advance_level_odd_true hp hd]
    dsimp [p]
  have hp0 : 0 < (advance p false).level := by omega
  have hp1 : 0 < (advance p true).level := by omega
  let E := 3 + adjacentValuation J
  have hE0 : levelExponent (advance p false).level ≤ E := by
    rw [hl0]
    have h := even_levelExponent_bound (J + 1) (by omega)
    dsimp [E, adjacentValuation]
    omega
  have hE1 : levelExponent (advance p true).level ≤ E := by
    rw [hl1]
    have h := even_levelExponent_bound J hJ
    dsimp [E, adjacentValuation]
    omega
  have hid : actualCapError k p =
      ((remainingMean (advance p false) - cappedHoldingMean k (rawEmbed (advance p false))) +
        (remainingMean (advance p true) - cappedHoldingMean k (rawEmbed (advance p true)))) / 2 := by
    rw [actualCapError, actualCapReward, ite_eq_right (by dsimp [p]; omega : p.level ≠ 1)]
    exact cap_difference_identity k p hs hd
  change |actualCapError k p| ≤ _
  rw [hid]
  have h0 := remainingMean_cap_error k (advance p false) hp0
  have h1 := remainingMean_cap_error k (advance p true) hp1
  by_cases hEk : E ≤ k
  · have he0 : levelExponent (advance p false).level ≤ k := hE0.trans hEk
    have he1 : levelExponent (advance p true).level ≤ k := hE1.trans hEk
    rw [ite_eq_left he0] at h0
    rw [ite_eq_left he1] at h1
    have hz0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
    have hz1 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    rw [hz0, hz1]
    simpa only [add_zero, zero_div, abs_zero] using tailProfile_nonneg k J
  · have hbound0 : |remainingMean (advance p false) -
        cappedHoldingMean k (rawEmbed (advance p false))| ≤ (E : ℝ) := by
      split_ifs at h0
      · exact h0.trans (Nat.cast_nonneg E)
      · exact h0.trans (by exact_mod_cast hE0)
    have hbound1 : |remainingMean (advance p true) -
        cappedHoldingMean k (rawEmbed (advance p true))| ≤ (E : ℝ) := by
      split_ifs at h1
      · exact h1.trans (Nat.cast_nonneg E)
      · exact h1.trans (by exact_mod_cast hE1)
    have ht : tailProfile k J = (E : ℝ) := by
      rw [tailProfile, ite_eq_right (by omega : J ≠ 0), ite_eq_left (by dsimp [E] at hEk; omega)]
    rw [ht, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    linarith [abs_add_le
      (remainingMean (advance p false) - cappedHoldingMean k (rawEmbed (advance p false)))
      (remainingMean (advance p true) - cappedHoldingMean k (rawEmbed (advance p true)))]

theorem levelExponent_two : levelExponent 2 = 3 := by
  change padicValNat 2 (2 ^ 3) = 3
  rw [Nat.padicValNat_def]
  exact Nat.multiplicity_prime_pow (p := 2) 3

/-- The ordinary level-one error costs only one visit, for every cap. -/
theorem cap_error_boundary (k : ℕ) (D : ℤ) (hD : D % 2 ≠ 0) :
    |actualCapError k (⟨1, D⟩ : State)| ≤ 1 := by
  let p : State := ⟨1, D⟩
  have hs : p.level % 2 = 1 := by norm_num [p]
  have hd : p.offset % 2 ≠ 0 := hD
  have hp : 0 < p.level := by norm_num [p]
  have he : evenEntry p := ⟨hs, hd⟩
  have hl0 : (advance p false).level = 2 := by
    rw [Holding.advance_level_odd_false hd]
  have hl1 : (advance p true).level = 0 := by
    rw [Holding.advance_level_odd_true hp hd]
    rfl
  have hmean0 : remainingMean (advance p false) ≤ 4 := by
    rw [remainingMean_formula _ (by omega)]
    have h := eta_le (advance p false)
    rw [hl0, levelExponent_two] at h
    norm_num at h
    exact h
  have hmean1 := remainingMean_boundary (advance p true) hl1
  have hpred : evenPredictable p = remainingMean (advance p false) / 2 := by
    rw [evenPredictable, ite_eq_left he,
      evenRemaining_of_even _ (by rw [hl0]),
      evenRemaining_of_even _ (by rw [hl1]), hmean1, add_zero]
  change |actualCapError k p| ≤ 1
  simp only [actualCapError, actualCapReward, show p.level = 1 from rfl, ite_true, sub_zero]
  rw [hpred, abs_le]
  constructor <;> linarith [remainingMean_nonneg (advance p false)]

/-- The actual cap error is dominated by the high valuation profile plus
the ordinary level-one visit. The same raw first-return rewards therefore
consume the profile concentration and low-level Green payments. -/
theorem actual_epoch_cap_error (k : ℕ) (p : State) (hp : Collatz.N04ExcursionProcess.integerEpoch p) :
    |actualCapError k p| ≤ tailProfile k ((p.level - 1) / 2) +
      Collatz.N04KilledEpochOccupation.canonicalVisitReward 1 p := by
  obtain ⟨hs, hd⟩ := (Collatz.N04EpochExtraction.integerEpoch_iff p).1 hp
  let J := (p.level - 1) / 2
  have hlevel : p.level = 2 * J + 1 := by dsimp [J]; omega
  have hform : p = ⟨2 * J + 1, p.offset⟩ := by
    cases p
    simp only [State.mk.injEq]
    exact ⟨hlevel, trivial⟩
  change |actualCapError k p| ≤ tailProfile k J + _
  by_cases hJ : J = 0
  · have hlev : p.level = 1 := by omega
    have hpform : p = ⟨1, p.offset⟩ := by
      cases p
      simp only [State.mk.injEq]
      exact ⟨hlev, trivial⟩
    have hh : |actualCapError k p| ≤ 1 := by
      rw [hpform]
      exact cap_error_boundary k p.offset hd
    have hvisit : Collatz.N04KilledEpochOccupation.canonicalVisitReward 1 p = 1 := by
      exact ite_eq_left ⟨hlev, hd⟩
    rw [hJ, tailProfile_zero, hvisit, zero_add]
    exact hh
  · have hpos : 0 < J := by omega
    have hh := cap_error_interior k J p.offset hpos hd
    rw [← hform] at hh
    have hne : p.level ≠ 1 := by omega
    simp only [Collatz.N04KilledEpochOccupation.canonicalVisitReward, hne, false_and,
      ite_false, add_zero]
    exact hh

end
end Collatz.N04ExactHoldingMean
