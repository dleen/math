import DleenCollatz.FlatCycles.NormalizedProfile
import DleenCollatz.FlatCycles.ActualPrefixes
import DleenCollatz.FlatCycles.SalikhovTransfer
import DleenCollatz.FlatCycles.CompressedSpacing

/-! # Paper 20: canonical amplitude data and actual-cycle arithmetic packets -/

namespace Collatz.FlatCycles.OddCycle

open scoped BigOperators
open Tails

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 0

variable {R : ℕ} [NeZero R]

private theorem exists_minimum (C : OddCycle R) : ∃ i, ∀ j, C.state i ≤ C.state j := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image C.state (by simp)
  exact ⟨i, fun j => hi j (by simp)⟩

private theorem exists_maximum (C : OddCycle R) : ∃ i, ∀ j, C.state j ≤ C.state i := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image C.state (by simp)
  exact ⟨i, fun j => hi j (by simp)⟩

def minIndex (C : OddCycle R) : ZMod R := Classical.choose C.exists_minimum

def maxIndex (C : OddCycle R) : ZMod R := Classical.choose C.exists_maximum

def minState (C : OddCycle R) : ℕ := C.state C.minIndex

def maxState (C : OddCycle R) : ℕ := C.state C.maxIndex

def amplitude (C : OddCycle R) : ℝ := (C.maxState : ℝ)/C.minState

theorem minState_le (C : OddCycle R) (i : ZMod R) : C.minState ≤ C.state i :=
  Classical.choose_spec C.exists_minimum i

theorem le_maxState (C : OddCycle R) (i : ZMod R) : C.state i ≤ C.maxState :=
  Classical.choose_spec C.exists_maximum i

theorem minState_pos (C : OddCycle R) : 0 < C.minState := C.positive _

theorem amplitude_ge_one (C : OddCycle R) : 1 ≤ C.amplitude := by
  apply (one_le_div (Nat.cast_pos.mpr C.minState_pos)).mpr
  exact_mod_cast C.minState_le C.maxIndex

theorem pairwise_amplitude (C : OddCycle R) {A : ℝ} (hA : 0 ≤ A) (hamp : C.amplitude ≤ A) :
    ∀ i j, (C.state i : ℝ) ≤ A*C.state j := by
  have hm := (div_le_iff₀ (Nat.cast_pos.mpr C.minState_pos)).mp hamp
  intro i j
  have hi : (C.state i : ℝ) ≤ C.maxState := by exact_mod_cast C.le_maxState i
  have hj : (C.minState : ℝ) ≤ C.state j := by exact_mod_cast C.minState_le j
  exact hi.trans (hm.trans (mul_le_mul_of_nonneg_left hj hA))

/-- The two short odd periods are removed using the internal descent verification. -/
theorem nontrivial_period_ge_three (C : OddCycle R) (hR : R ≠ 1) : 3 ≤ R := by
  by_contra h
  have hpos := NeZero.pos R
  have htwo : R = 2 := by omega
  subst R
  have hKmax := C.period_le_twice
  have hgap := C.three_pow_lt_two_pow
  have hK : C.period = 4 := by
    by_contra hne
    have hh : C.period ≤ 3 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh
    norm_num at hKmax hgap hp
    omega
  have hh := C.log_defect_min_bound (lo := 399328) (by decide)
    (fun i => by have := C.state_gt_checked hR i; omega)
  rw [hK] at hh
  norm_num only [Nat.cast_ofNat] at hh
  nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

theorem log_amplitude_constant : logTwo (243/100) < 1+281/1000 := by
  have hp : (243 : ℝ)^1000 < 200^1000*2^281 := by
    exact_mod_cast Certificates.amplitude_log_certificate
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (243 : ℝ)^1000) hp
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h200 : Real.log (200 : ℝ) = Real.log (100 : ℝ)+Real.log 2 := by
    rw [show (200 : ℝ) = 100*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h200] at hlog
  unfold logTwo
  rw [Real.log_div (by norm_num) (by norm_num)]
  apply (div_lt_iff₀ hL).mpr
  norm_num only [Nat.cast_ofNat] at hlog
  nlinarith

/-- The amplitude hypothesis forces a canonical height-one profile at every odd period. -/
theorem narrow_amplitude_profile (C : OddCycle R) (hR : R ≠ 1)
    (hamp : C.amplitude ≤ 243/100) :
    ∃ i : ZMod R, ∃ P : C.FloorProfile i, (∀ t, P.defect t ≤ 1) ∧
      (∀ t, P.defect t = 1 →
        Int.fract ((t : ℝ)*(C.period : ℝ)/R) < logTwo ((243/100)/2)+C.normalizedDefect) := by
  have hR3 := C.nontrivial_period_ge_three hR
  have hmin := C.minState_pos
  have hmem : ∀ j, C.minState ≤ C.state j ∧ C.state j ≤ C.maxState :=
    fun j => ⟨C.minState_le j, C.le_maxState j⟩
  have hwidth : (C.maxState : ℝ) ≤ (243/100)*C.minState :=
    (div_le_iff₀ (Nat.cast_pos.mpr hmin)).mp hamp
  have hb := (C.packing_bounds hR3 hmin hmem hwidth).1
  have hRr : (3 : ℝ) ≤ R := by exact_mod_cast hR3
  have hL : (69/100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hD := C.normalizedDefect_pos
  have hR2 : 0 < (R : ℝ)-2 := by linarith
  have he : C.normalizedDefect < (143/207 : ℝ) := by
    have hcleared := (lt_div_iff₀ (show 0 < 9*((R : ℝ)-2)*Real.log 2 by positivity)).mp hb
    have hlower := mul_pos hD (show 0 < (Real.log 2-69/100)*9*((R : ℝ)-2) by positivity)
    have hratio : (R : ℝ) ≤ 3*((R : ℝ)-2) := by linarith
    nlinarith
  have hheight : logTwo (243/100)+C.normalizedDefect < 2 := by
    linarith [log_amplitude_constant, show (1+281/1000+143/207 : ℝ) < 2 by norm_num]
  obtain ⟨i, ⟨P⟩⟩ := C.exists_FloorProfile
  have hpair := C.pairwise_amplitude (by norm_num : (0 : ℝ) ≤ 243/100) hamp
  exact ⟨i, P, P.height_one (by norm_num) hpair hheight,
    fun t ht => P.phase_localization (by norm_num) hpair ht⟩

/-- The small-period part of the global amplitude theorem, with no arithmetic hypothesis. -/
theorem amplitude_small_period (C : OddCycle R) (hR : R ≠ 1) (hsmall : R ≤ 306) :
    (243/100 : ℝ) < C.amplitude := by
  by_contra h
  obtain ⟨i, P, hd, _⟩ := C.narrow_amplitude_profile hR (le_of_not_gt h)
  exact hR (C.small_height_one_trivial hsmall i (P.toHeightOneProfile hd))

/-- An arithmetic key-budget certificate now excludes an actual narrow cycle. -/
theorem exclude_amplitude_packet (C : OddCycle R) (hR : R ≠ 1)
    (hamp : C.amplitude ≤ 243/100) {n M S : ℕ}
    (hM : (n+1)*R ≤ M*C.period)
    (hS : (R : ℝ)*(logTwo ((243/100)/2)+C.normalizedDefect) ≤ S)
    (hspan : C.maxState-C.minState < 2^n)
    (hbudget : PhaseEncoding.budget C.period R M S < R) : False := by
  obtain ⟨i, P, hd, hphase⟩ := C.narrow_amplitude_profile hR hamp
  have hp := C.phase_prefix_bound i hd P.equation
    (fun t ht => P.phase_residue hphase hS ht) hM
    (fun j => ⟨C.minState_le j, C.le_maxState j⟩) hspan
  omega

/-- A Salikhov hypothesis gives the exact state-size power bound for the canonical profile. -/
theorem canonical_salikhov_size (C : OddCycle R) (H : EffectiveSalikhovInput)
    {i : ZMod R} (P : C.FloorProfile i) (hd : ∀ t, P.defect t ≤ 1) :
    (3*C.state i)^7 < 2^(57*7)*R^39 := by
  apply C.salikhov_height_one_size H i
  intro j hj
  rw [C.clock_full]
  exact clock_bound_of_height_one (a := 0) (d₀ := P.defect 0) (dⱼ := P.defect j)
    (NeZero.pos R) (hd 0)
    (by simpa only [Nat.zero_mul, Nat.zero_div, Nat.zero_add, Nat.add_zero, P.zero] using P.equation j)

end
end Collatz.FlatCycles.OddCycle
