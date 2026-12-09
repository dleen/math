import Langlands.CrossingThreeReceivers

/-!
# Local arithmetic at adjacent clock-one records

The row `(2,2)` specializes the existing receiver ratio to
`(3*p+1)*(9*p+5)/((2*p-1)*(4*p-5))`. This file computes the exact
factor valuations used in the local comparison in §3 of
`results/cubic-fields-at-collatz-records.md`.

The valuation switch is the arithmetic input to the cubic inertia and
Steinberg root-number formulas. Those formulas, the product of local root
numbers, and Studnia's central vanishing implication are external to this file.
-/

namespace Langlands.RecordPivotSign

open Langlands.Collision Langlands.CrossingThreeReceivers

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The calibrated parameter for the row `(2,2)` at an integer departure. -/
abbrev f (p : ℤ) : ℚ := Row.twoTwo.ratio (p : ℚ)

theorem ratio_eq_factors (p : ℤ) :
    f p = ((3 * p + 1 : ℤ) : ℚ) * ((9 * p + 5 : ℤ) : ℚ) /
      (((2 * p - 1 : ℤ) : ℚ) * ((4 * p - 5 : ℤ) : ℚ)) := by
  change Row.twoTwo.ratio (p : ℚ) = _
  simp only [Row.ratio, Row.d, Row.e, Nat.cast_ofNat, Int.cast_mul, Int.cast_add,
    Int.cast_sub, Int.cast_ofNat, Int.cast_one]
  rw [show (2 : ℚ) / 2 = 1 by norm_num, one_mul,
    show (2 : ℚ) * 2 * (p : ℚ) - 2 - 3 = 4 * (p : ℚ) - 5 by ring]

private theorem valuation_of_residues {q k : ℕ} {a : ℤ} (hq : q ≠ 1)
    (h₀ : a % ((q : ℤ) ^ k) = 0) (h₁ : a % ((q : ℤ) ^ (k + 1)) ≠ 0) :
    padicValInt q a = k := by
  have ha : a ≠ 0 := by
    intro hz
    exact h₁ (by simp [hz])
  have hle := ((padicValInt_dvd_iff_of_ne_one hq k a).mp
    (Int.dvd_iff_emod_eq_zero.mpr h₀)).resolve_left ha
  have hnot : ¬ k + 1 ≤ padicValInt q a := fun h =>
    h₁ (Int.dvd_iff_emod_eq_zero.mp
      ((padicValInt_dvd_iff_of_ne_one hq (k + 1) a).mpr (Or.inr h)))
  omega

theorem ratio_valuation (q : ℕ) [Fact q.Prime] (p : ℤ) :
    padicValRat q (f p) =
      (padicValInt q (3 * p + 1) : ℤ) + (padicValInt q (9 * p + 5) : ℤ) -
        ((padicValInt q (2 * p - 1) : ℤ) + (padicValInt q (4 * p - 5) : ℤ)) := by
  have h₀ : (3 * p + 1 : ℤ) ≠ 0 := by omega
  have h₁ : (9 * p + 5 : ℤ) ≠ 0 := by omega
  have h₂ : (2 * p - 1 : ℤ) ≠ 0 := by omega
  have h₃ : (4 * p - 5 : ℤ) ≠ 0 := by omega
  have h₀' : ((3 * p + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₀
  have h₁' : ((9 * p + 5 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have h₂' : ((2 * p - 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have h₃' : ((4 * p - 5 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  rw [ratio_eq_factors, padicValRat.div (mul_ne_zero h₀' h₁') (mul_ne_zero h₂' h₃'),
    padicValRat.mul h₀' h₁', padicValRat.mul h₂' h₃']
  simp only [padicValRat.of_int]

/-- Exact valuations in the order of the two numerator and two denominator
factors. The residue `83` is the unique lift of `8` at which the first
factor has valuation greater than two. -/
theorem five_factors_first {p : ℤ} (hp : p ≡ 8 [ZMOD 25])
    (h83 : ¬ p ≡ 83 [ZMOD 125]) :
    padicValInt 5 (3 * p + 1) = 2 ∧ padicValInt 5 (9 * p + 5) = 0 ∧
    padicValInt 5 (2 * p - 1) = 1 ∧ padicValInt 5 (4 * p - 5) = 0 := by
  change p % 25 = 8 at hp
  change p % 125 ≠ 83 at h83
  refine ⟨valuation_of_residues (by decide) ?_ ?_, valuation_of_residues (by decide) ?_ ?_,
    valuation_of_residues (by decide) ?_ ?_, valuation_of_residues (by decide) ?_ ?_⟩ <;>
    norm_num <;> omega

/-- At the second departure both nonunit factors have valuation exactly one. -/
theorem five_factors_second {p : ℤ} (hp : p ≡ 0 [ZMOD 25]) :
    padicValInt 5 (3 * p + 1) = 0 ∧ padicValInt 5 (9 * p + 5) = 1 ∧
    padicValInt 5 (2 * p - 1) = 0 ∧ padicValInt 5 (4 * p - 5) = 1 := by
  change p % 25 = 0 at hp
  refine ⟨valuation_of_residues (by decide) ?_ ?_, valuation_of_residues (by decide) ?_ ?_,
    valuation_of_residues (by decide) ?_ ?_, valuation_of_residues (by decide) ?_ ?_⟩ <;>
    norm_num <;> omega

theorem successor_mod_five_cube {p p' : ℤ} (he : 2 * p' = 3 * p + 1)
    (hp : p ≡ 108 [ZMOD 125]) : p' ≡ 100 [ZMOD 125] := by
  change p % 125 = 108 at hp
  change p' % 125 = 100
  omega

/-- A clock-one arrow loses at most one factor of two of the precision
around the fixed point `-1`. This also covers odd factors of the modulus. -/
theorem successor_minus_one_of_mod_double {m p p' : ℤ} (he : 2 * p' = 3 * p + 1)
    (hp : p ≡ -1 [ZMOD 2 * m]) : p' ≡ -1 [ZMOD m] := by
  apply Int.ModEq.mul_left_cancel' (by decide : (2 : ℤ) ≠ 0)
  rw [he, show (2 : ℤ) * (-1) = 3 * (-1) + 1 by decide]
  exact (hp.mul_left 3).add_right 1

/-- The first valuation is nonzero modulo three and the second is zero.
Only the clock-one edge and the indicated five-adic precision are needed. -/
theorem five_switch_of_residue25 {p p' : ℤ} (he : 2 * p' = 3 * p + 1)
    (hp : p ≡ 8 [ZMOD 25]) (h83 : ¬ p ≡ 83 [ZMOD 125]) :
    padicValRat 5 (f p) = 1 ∧ padicValRat 5 (f p') = 0 := by
  have hp' : p' ≡ 0 [ZMOD 25] := by
    change p % 25 = 8 at hp
    change p' % 25 = 0
    omega
  obtain ⟨h₀, h₁, h₂, h₃⟩ := five_factors_first hp h83
  obtain ⟨h₀', h₁', h₂', h₃'⟩ := five_factors_second hp'
  constructor
  · rw [ratio_valuation, h₀, h₁, h₂, h₃]
    norm_num
  · rw [ratio_valuation, h₀', h₁', h₂', h₃']
    norm_num

theorem five_switch {p p' : ℤ} (he : 2 * p' = 3 * p + 1)
    (hp : p ≡ 108 [ZMOD 125]) :
    padicValRat 5 (f p) = 1 ∧ padicValRat 5 (f p') = 0 := by
  apply five_switch_of_residue25 he
  · exact (hp.of_dvd (by decide : (25 : ℤ) ∣ 125)).trans (by decide)
  · intro h
    exact (by decide : ¬ (108 : ℤ) ≡ 83 [ZMOD 125]) (hp.symm.trans h)

/-- The same switch for actual Syracuse states. The clock-one hypothesis
supplies the exact edge, rather than an assumed approximation to it. -/
theorem actual_five_switch (n i : ℕ) (hc : oddClock n i = 1)
    (hp : (oddState n i : ℤ) ≡ 108 [ZMOD 125]) :
    padicValRat 5 (f (oddState n i : ℤ)) = 1 ∧
    padicValRat 5 (f (oddState n (i + 1) : ℤ)) = 0 := by
  have he : (2 : ℕ) * oddState n (i + 1) = 3 * oddState n i + 1 := by
    simpa [hc] using odd_edge n i
  exact five_switch (p := (oddState n i : ℤ)) (p' := (oddState n (i + 1) : ℤ))
    (by exact_mod_cast he) hp

/-- Modulo eight is sufficient to force the two numerator valuations `1,2`
and both denominator valuations `0`. -/
theorem two_valuation {p : ℤ} (hp : p ≡ -1 [ZMOD 8]) : padicValRat 2 (f p) = 3 := by
  change p % 8 = 7 at hp
  have h₀ : padicValInt 2 (3 * p + 1) = 1 :=
    valuation_of_residues (by decide) (by norm_num; omega) (by norm_num; omega)
  have h₁ : padicValInt 2 (9 * p + 5) = 2 :=
    valuation_of_residues (by decide) (by norm_num; omega) (by norm_num; omega)
  have h₂ : padicValInt 2 (2 * p - 1) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    rw [Int.dvd_iff_emod_eq_zero]
    omega
  have h₃ : padicValInt 2 (4 * p - 5) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    rw [Int.dvd_iff_emod_eq_zero]
    omega
  rw [ratio_valuation, h₀, h₁, h₂, h₃]
  norm_num

/-- Both three-adic classes considered in the manuscript are units after
removing the common denominator cube. -/
theorem three_valuation {p : ℤ} (hp : p ≡ 26 [ZMOD 27]) : padicValRat 3 (f p) = -3 := by
  change p % 27 = 26 at hp
  have h₀ : padicValInt 3 (3 * p + 1) = 0 :=
    valuation_of_residues (by decide) (by norm_num) (by norm_num)
  have h₁ : padicValInt 3 (9 * p + 5) = 0 :=
    valuation_of_residues (by decide) (by norm_num) (by norm_num; omega)
  have h₂ : padicValInt 3 (2 * p - 1) = 1 :=
    valuation_of_residues (by decide) (by norm_num; omega) (by norm_num; omega)
  have h₃ : padicValInt 3 (4 * p - 5) = 2 :=
    valuation_of_residues (by decide) (by norm_num; omega) (by norm_num; omega)
  rw [ratio_valuation, h₀, h₁, h₂, h₃]
  norm_num

/-- Numerator and denominator of the representative `27/8 * f(p)` on the
common three-adic congruence class. -/
def threeNumerator (p : ℤ) : ℤ := (3 * p + 1) * (9 * p + 5)

def threeDenominator (p : ℤ) : ℤ := 8 * ((4 * p - 5) / 9) * ((2 * p - 1) / 3)

theorem three_normalization {p : ℤ} (hp : p ≡ 8 [ZMOD 9]) :
    (27 / 8 : ℚ) * f p = (threeNumerator p : ℚ) / (threeDenominator p : ℚ) := by
  change p % 9 = 8 at hp
  have ha : 9 * ((4 * p - 5) / 9) = 4 * p - 5 := by omega
  have hb : 3 * ((2 * p - 1) / 3) = 2 * p - 1 := by omega
  have ha' : ((4 * p - 5 : ℤ) : ℚ) = 9 * (((4 * p - 5) / 9 : ℤ) : ℚ) := by
    exact_mod_cast ha.symm
  have hb' : ((2 * p - 1 : ℤ) : ℚ) = 3 * (((2 * p - 1) / 3 : ℤ) : ℚ) := by
    exact_mod_cast hb.symm
  have ha₀ : (((4 * p - 5) / 9 : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (show ((4 * p - 5) / 9 : ℤ) ≠ 0 by omega)
  have hb₀ : (((2 * p - 1) / 3 : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (show ((2 * p - 1) / 3 : ℤ) ≠ 0 by omega)
  rw [ratio_eq_factors, ha', hb']
  simp only [threeNumerator, threeDenominator, Int.cast_mul, Int.cast_ofNat]
  field_simp [ha₀, hb₀]
  ring

private theorem three_numerator_mod_nine {p : ℤ} (hp : p ≡ 8 [ZMOD 9]) :
    threeNumerator p ≡ 8 [ZMOD 9] := by
  exact (((hp.mul_left 3).add_right 1).mul ((hp.mul_left 9).add_right 5)).trans (by decide)

/-- The normalized fraction in the long clock-one family reduces to `1`
modulo nine. -/
theorem three_minus_one_data {p : ℤ} (hp : p ≡ -1 [ZMOD 81]) :
    (27 / 8 : ℚ) * f p = (threeNumerator p : ℚ) / (threeDenominator p : ℚ) ∧
      threeNumerator p ≡ 8 [ZMOD 9] ∧ threeDenominator p ≡ 8 [ZMOD 9] := by
  have hp₉ := (hp.of_dvd (by decide : (9 : ℤ) ∣ 81)).trans
    (by decide : (-1 : ℤ) ≡ 8 [ZMOD 9])
  refine ⟨three_normalization hp₉, three_numerator_mod_nine hp₉, ?_⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hp.symm
  have ha : (4 * p - 5) / 9 ≡ 8 [ZMOD 9] := by
    change ((4 * p - 5) / 9) % 9 = 8
    omega
  have hb : (2 * p - 1) / 3 ≡ 8 [ZMOD 9] := by
    change ((2 * p - 1) / 3) % 9 = 8
    omega
  exact ((ha.mul_left 8).mul hb).trans (by decide)

/-- The normalized fraction on the prime panel reduces to `4` modulo nine.
The factor residues are on the same quotient as `three_minus_one_data`. -/
theorem three_panel_data {p : ℤ} (hp : p ≡ 26 [ZMOD 81]) :
    (27 / 8 : ℚ) * f p = (threeNumerator p : ℚ) / (threeDenominator p : ℚ) ∧
      threeNumerator p ≡ 8 [ZMOD 9] ∧ threeDenominator p ≡ 2 [ZMOD 9] := by
  have hp₉ := (hp.of_dvd (by decide : (9 : ℤ) ∣ 81)).trans
    (by decide : (26 : ℤ) ≡ 8 [ZMOD 9])
  refine ⟨three_normalization hp₉, three_numerator_mod_nine hp₉, ?_⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hp.symm
  have ha : (4 * p - 5) / 9 ≡ 2 [ZMOD 9] := by
    change ((4 * p - 5) / 9) % 9 = 2
    omega
  have hb : (2 * p - 1) / 3 ≡ 8 [ZMOD 9] := by
    change ((2 * p - 1) / 3) % 9 = 8
    omega
  exact ((ha.mul_left 8).mul hb).trans (by decide)

private theorem prime_three_unit_of_mod_nine {a b : ℤ} (h : a ≡ b [ZMOD 9])
    (hb : ¬ (3 : ℤ) ∣ b) : ¬ (3 : ℤ) ∣ a :=
  fun ha => hb ((h.of_dvd (by decide : (3 : ℤ) ∣ 9)).dvd_iff.mp ha)

private theorem three_noncube_of_residues {n d : ℤ} (hn : n ≡ 8 [ZMOD 9])
    (hd : d ≡ 2 [ZMOD 9]) : ¬ ∃ a : ℚ_[3], a ^ 3 = (n : ℚ_[3]) / (d : ℚ_[3]) := by
  rintro ⟨a, ha⟩
  have hn₃ := prime_three_unit_of_mod_nine hn (by decide)
  have hd₃ := prime_three_unit_of_mod_nine hd (by decide)
  have hn₀ : (n : ℚ_[3]) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 from fun h => hn₃ (h ▸ dvd_zero _))
  have hd₀ : (d : ℚ_[3]) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 from fun h => hd₃ (h ▸ dvd_zero _))
  have he : (d : ℚ_[3]) * a ^ 3 = (n : ℚ_[3]) := by
    rw [mul_comm, ha, div_mul_cancel₀ _ hd₀]
  have ha₀ : a ^ 3 ≠ 0 := fun hz => hn₀ (by simpa only [hz, mul_zero] using he.symm)
  have hva := congrArg (Padic.valuation : ℚ_[3] → ℤ) he
  rw [Padic.valuation_mul hd₀ ha₀, Padic.valuation_pow, Padic.valuation_intCast,
    Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hn₃,
    padicValInt.eq_zero_of_not_dvd hd₃] at hva
  let aInt : ℤ_[3] := ⟨a, (Padic.norm_le_one_iff_val_nonneg a).mpr (by omega)⟩
  have heInt : (d : ℤ_[3]) * aInt ^ 3 = (n : ℤ_[3]) := by
    apply PadicInt.ext
    exact he
  have hred := congrArg (PadicInt.toZModPow (p := 3) 2) heInt
  have hred' : (d : ZMod 9) * (PadicInt.toZModPow (p := 3) 2 aInt) ^ 3 = (n : ZMod 9) := by
    simpa only [map_mul, map_pow, map_intCast] using hred
  have hnZ : (n : ZMod 9) = 8 := (ZMod.intCast_eq_intCast_iff n 8 9).mpr hn
  have hdZ : (d : ZMod 9) = 2 := (ZMod.intCast_eq_intCast_iff d 2 9).mpr hd
  rw [hnZ, hdZ] at hred'
  exact (by decide : ∀ z : ZMod 9, 2 * z ^ 3 ≠ 8) _ hred'

/-- The panel residue gives an actual noncube in `ℚ_[3]`, although its
cube-normalized parameter is a three-adic unit. -/
theorem three_panel_noncube {p : ℤ} (hp : p ≡ 26 [ZMOD 81]) :
    ¬ ∃ a : ℚ_[3], a ^ 3 = (f p : ℚ_[3]) := by
  obtain ⟨hnorm, hn, hd⟩ := three_panel_data hp
  rintro ⟨a, ha⟩
  apply three_noncube_of_residues hn hd
  refine ⟨(3 / 2 : ℚ_[3]) * a, ?_⟩
  calc
    ((3 / 2 : ℚ_[3]) * a) ^ 3 = (27 / 8 : ℚ_[3]) * (f p : ℚ_[3]) := by
      rw [mul_pow, ha]
      norm_num
    _ = (threeNumerator p : ℚ_[3]) / (threeDenominator p : ℚ_[3]) := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast]
        using congrArg (fun z : ℚ => (z : ℚ_[3])) hnorm

private def witnessState : ℕ → ℕ
  | 0 => 424255103
  | 1 => 636382655
  | 2 => 954573983
  | 3 => 1431860975
  | 4 => 2147791463
  | 5 => 3221687195
  | _ => 0

private theorem syracuse_of_clock_one {a b : ℕ} (hb : Odd b) (he : 3 * a + 1 = 2 ^ 1 * b) :
    Collatz.TargetPredecessorSeed.syracuse a = b := by
  rw [Collatz.TargetPredecessorSeed.syracuse_eq_oddPart_of_edge he]
  simp only [Collatz.TargetPredecessorSeed.oddPart, Nat.divMaxPow,
    Nat.maxPowDvdDiv_of_not_dvd hb.not_two_dvd_nat]

private theorem oddState_witness (i : ℕ) (hi : i ≤ 5) :
    oddState 424255103 i = witnessState i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < 5 := by omega
    rw [oddState_succ, ih (by omega)]
    interval_cases i <;> apply syracuse_of_clock_one <;> decide

/-- Both departures in the switch can be genuine adjacent dyadic records
of one positive odd seed. This witness has all the clock and congruence
precision used in the written sign calculation. -/
theorem witness_first_exit_five_switch :
    ∃ n : ℕ, Odd n ∧ FirstExit n ((2 : ℝ) ^ 30) 3 ∧ FirstExit n ((2 : ℝ) ^ 31) 4 ∧
      (∀ i < 5, oddClock n i = 1) ∧
      ((oddState n 2 : ℤ) ≡ -1 [ZMOD 32 * 81 * 13 * 19]) ∧
      ((oddState n 2 : ℤ) ≡ 108 [ZMOD 125]) ∧
      padicValRat 5 (f (oddState n 2 : ℤ)) = 1 ∧
      padicValRat 5 (f (oddState n 3 : ℤ)) = 0 := by
  have hn : Odd (424255103 : ℕ) := by decide
  have h₃ : FirstExit 424255103 ((2 : ℝ) ^ 30) 3 := by
    constructor
    · rw [oddState_witness 3 (by decide)]
      norm_num [witnessState]
    · intro i hi
      rw [oddState_witness i (by omega)]
      interval_cases i <;> norm_num [witnessState]
  have h₄ : FirstExit 424255103 ((2 : ℝ) ^ 31) 4 := by
    constructor
    · rw [oddState_witness 4 (by decide)]
      norm_num [witnessState]
    · intro i hi
      rw [oddState_witness i (by omega)]
      interval_cases i <;> norm_num [witnessState]
  have hclock (i : ℕ) (hi : i < 5) : oddClock 424255103 i = 1 := by
    have hlt : (oddState 424255103 i : ℝ) < (oddState 424255103 (i + 1) : ℝ) := by
      rw [oddState_witness i hi.le, oddState_witness (i + 1) (by omega)]
      interval_cases i <;> norm_num [witnessState]
    exact rising_clock (oddClock_pos hn i) (odd_edge 424255103 i) le_rfl hlt
  have hp : (oddState 424255103 2 : ℤ) ≡ 108 [ZMOD 125] := by
    rw [oddState_witness 2 (by decide)]
    decide
  refine ⟨424255103, hn, h₃, h₄, hclock, ?_, hp,
    actual_five_switch _ 2 (hclock 2 (by decide)) hp⟩
  rw [oddState_witness 2 (by decide)]
  decide

end Langlands.RecordPivotSign
