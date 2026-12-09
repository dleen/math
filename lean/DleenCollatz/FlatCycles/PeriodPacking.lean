import DleenCollatz.FlatCycles.Clocks

/-!
# Paper 20: critical period bills and pooled summation

The elementary cycle bills are unconditional. Summation across all cycles uses
an explicitly displayed summability hypothesis on *all* positive periodic odd
vertices. This pooled hypothesis is independent of the Salikhov arithmetic input.
-/

namespace Collatz.FlatCycles.PeriodPacking

open scoped BigOperators

noncomputable section

set_option maxHeartbeats 400000

/-- The fixed logarithmic coefficient in the critical bill. -/
def coefficient : ℝ := 1/(3*Real.log 2)

theorem coefficient_pos : 0 < coefficient := by
  unfold coefficient
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- Subadditivity for a finite sum at every exponent in `[0,1]`. -/
theorem sum_rpow_le {α : Type*} (S : Finset α) (f : α → ℝ) {ρ : ℝ}
    (hf : ∀ a ∈ S, 0 ≤ f a) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρpos : 0 < ρ) :
    (∑ a ∈ S, f a)^ρ ≤ ∑ a ∈ S, (f a)^ρ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Real.zero_rpow hρpos.ne']
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (by simp))
      (Finset.sum_nonneg (fun i hi => hf i (by simp [hi]))) hρ hρ1).trans
      (by have hh := ih (fun i hi => hf i (by simp [hi])); linarith)

end
end Collatz.FlatCycles.PeriodPacking

namespace Collatz.FlatCycles.OddCycle

open scoped BigOperators
open PeriodPacking

noncomputable section

set_option maxHeartbeats 400000

variable {R : ℕ} [NeZero R]

theorem normalizedDefect_eq_sum (C : OddCycle R) :
    C.normalizedDefect = ∑ i, C.correction i := by
  have hL : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have he : C.normalizedDefect*Real.log 2 = (C.period : ℝ)*Real.log 2-R*Real.log 3 := by
    unfold normalizedDefect
    field_simp
  calc
    _ = ((C.period : ℝ)*Real.log 2-R*Real.log 3)/Real.log 2 := (eq_div_iff hL).mpr he
    _ = _ := by rw [C.log_product, Finset.sum_div]; rfl

theorem correction_le_reciprocal (C : OddCycle R) (i : ZMod R) :
    C.correction i ≤ coefficient*(C.state i : ℝ)⁻¹ := by
  have hx : (0 : ℝ) < C.state i := Nat.cast_pos.mpr (C.positive i)
  have hh := Real.log_le_sub_one_of_pos (show 0 < 1+1/(3*(C.state i : ℝ)) by positivity)
  unfold correction coefficient
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  have he : (1/(3*Real.log 2)*(C.state i : ℝ)⁻¹)*Real.log 2 = 1/(3*(C.state i : ℝ)) := by field_simp
  rw [he]
  linarith

/-- Proposition `prop:period-packing` (1), the unconditional bill for one primitive cycle. -/
theorem critical_bill (C : OddCycle R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    C.normalizedDefect^ρ ≤ coefficient^ρ*∑ i, (C.state i : ℝ)^(-ρ) := by
  rw [C.normalizedDefect_eq_sum]
  have hs := sum_rpow_le Finset.univ C.correction
    (fun i _ => (C.correction_pos i).le) hρ.le hρ1 hρ
  apply hs.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hx : (0 : ℝ) ≤ C.state i := Nat.cast_nonneg _
  have hh := Real.rpow_le_rpow (C.correction_pos i).le (C.correction_le_reciprocal i) hρ.le
  simpa only [Real.mul_rpow coefficient_pos.le (inv_nonneg.mpr hx), Real.inv_rpow hx,
    Real.rpow_neg hx] using hh

/-- The sharper bounded-amplitude bill of Proposition `prop:period-packing` (3). -/
theorem weighted_critical_bill (C : OddCycle R) {ρ W : ℝ} {lo : ℕ}
    (hρ : 0 < ρ) (_hρ1 : ρ ≤ 1) (hW : 1 ≤ W) (hlo : 0 < lo)
    (hmem : ∀ i, lo ≤ C.state i ∧ (C.state i : ℝ) ≤ W*lo) :
    (R : ℝ)^(1-ρ)*C.normalizedDefect^ρ ≤
      (W*coefficient)^ρ*∑ i, (C.state i : ℝ)^(-ρ) := by
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have hlop : (0 : ℝ) < lo := Nat.cast_pos.mpr hlo
  have hWp : 0 < W := by linarith
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hd := C.normalizedDefect_pos
  have hmin := C.log_defect_min_bound hlo (fun i => (hmem i).1)
  have heD : C.normalizedDefect*Real.log 2 = (C.period : ℝ)*Real.log 2-R*Real.log 3 := by
    unfold normalizedDefect
    field_simp
  rw [← heD] at hmin
  have hbound : C.normalizedDefect ≤ (R : ℝ)*coefficient/lo := by
    unfold coefficient
    apply (le_div_iff₀ hlop).mpr
    have he : (R : ℝ)*(1/(3*Real.log 2)) = (R : ℝ)/(3*Real.log 2) := by ring
    rw [he]
    apply (le_div_iff₀ (show 0 < 3*Real.log 2 by positivity)).mpr
    nlinarith
  have hb := Real.rpow_le_rpow hd.le hbound hρ.le
  have hr : (R : ℝ)^(1-ρ)*(R : ℝ)^ρ = R := by
    rw [← Real.rpow_add hRp]
    norm_num
  have hupper : (R : ℝ)^(1-ρ)*C.normalizedDefect^ρ ≤
      (R : ℝ)*(coefficient/(lo : ℝ))^ρ := by
    have hh := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hRp.le (1-ρ))
    rw [show (R : ℝ)*coefficient/lo = (R : ℝ)*(coefficient/lo) by ring,
      Real.mul_rpow hRp.le (div_nonneg coefficient_pos.le hlop.le), ← mul_assoc, hr] at hh
    exact hh
  have hmass : (R : ℝ)*((W*lo)^(-ρ)) ≤ ∑ i, (C.state i : ℝ)^(-ρ) := by
    calc
      _ = ∑ _i : ZMod R, (W*(lo : ℝ))^(-ρ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (Nat.cast_nonneg _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (C.positive i)) ρ)
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (hmem i).2 hρ.le)
  have hscale := mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg (mul_nonneg hWp.le coefficient_pos.le) ρ)
  have he : (W*coefficient)^ρ*((R : ℝ)*(W*lo)^(-ρ)) =
      (R : ℝ)*(coefficient/(lo : ℝ))^ρ := by
    rw [Real.mul_rpow hWp.le coefficient_pos.le, Real.mul_rpow hWp.le hlop.le,
      Real.div_rpow coefficient_pos.le hlop.le, Real.rpow_neg hWp.le, Real.rpow_neg hlop.le]
    have hwne : W^ρ ≠ 0 := (Real.rpow_pos_of_pos hWp ρ).ne'
    field_simp
  rw [he] at hscale
  exact hupper.trans hscale

/-- The positive ceiling gap for a realized odd period is at most its cycle defect. -/
theorem ceiling_gap_le (C : OddCycle R) :
    0 ≤ (⌈(R : ℝ)*(Real.log 3/Real.log 2)⌉ : ℝ)-(R : ℝ)*(Real.log 3/Real.log 2) ∧
    (⌈(R : ℝ)*(Real.log 3/Real.log 2)⌉ : ℝ)-(R : ℝ)*(Real.log 3/Real.log 2) ≤ C.normalizedDefect := by
  have hpos := C.normalizedDefect_pos
  have hc : ⌈(R : ℝ)*(Real.log 3/Real.log 2)⌉ ≤ (C.period : ℤ) :=
    Int.ceil_le.mpr (by unfold normalizedDefect at hpos; exact_mod_cast (show (R : ℝ)*(Real.log 3/Real.log 2) ≤ C.period by linarith))
  have hcR : (⌈(R : ℝ)*(Real.log 3/Real.log 2)⌉ : ℝ) ≤ C.period := by exact_mod_cast hc
  constructor
  · exact sub_nonneg.mpr (Int.le_ceil _)
  · unfold normalizedDefect
    linarith

end
end Collatz.FlatCycles.OddCycle

namespace Collatz.FlatCycles.PeriodPacking

open scoped BigOperators

noncomputable section

set_option maxHeartbeats 400000

/-- Positive periodic odd vertices, pooled across all primitive cycles. -/
abbrev PeriodicOdd := {n : ℕ // 0 < n ∧ Odd n ∧ ∃ K > 0, Collatz.shortcutStep^[K] n = n}

/-- The separate pooled-summability supplier used by the period-packing proposition. -/
abbrev PooledSummability (ρ : ℝ) : Prop := Summable (fun x : PeriodicOdd => (x.val : ℝ)^(-ρ))

/-- A family of primitive cycles, with each periodic vertex included at most once. -/
structure CycleFamily (ι : Type*) where
  oddCount : ι → ℕ
  nonzero : ∀ i, NeZero (oddCount i)
  cycle : ∀ i, @OddCycle (oddCount i) (nonzero i)
  distinct : Function.Injective (fun z : (i : ι) × ZMod (oddCount i) => (cycle z.1).state z.2)

namespace CycleFamily

variable {ι : Type*} (F : CycleFamily ι)

local instance cycle_nonzero (i : ι) : NeZero (F.oddCount i) := F.nonzero i

def defect (i : ι) : ℝ := (F.cycle i).normalizedDefect

def vertex (z : (i : ι) × ZMod (F.oddCount i)) : PeriodicOdd :=
  ⟨(F.cycle z.1).state z.2, (F.cycle z.1).positive z.2, (F.cycle z.1).odd z.2,
    (F.cycle z.1).periodic_state z.2⟩

theorem vertex_injective : Function.Injective F.vertex := by
  intro a b h
  exact F.distinct (congrArg Subtype.val h)

theorem state_mass_summable {ρ : ℝ} (H : PooledSummability ρ) :
    Summable (fun z : (i : ι) × ZMod (F.oddCount i) => ((F.cycle z.1).state z.2 : ℝ)^(-ρ)) :=
  by
    have hs := (show Summable (fun x : PeriodicOdd => (x.val : ℝ)^(-ρ)) from H).comp_injective
      (i := F.vertex) F.vertex_injective
    exact hs

/-- Proposition (1): sum the per-cycle bills against the pooled periodic mass. -/
theorem defect_summable {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (H : PooledSummability ρ) :
    Summable (fun i => F.defect i^ρ) := by
  have hm := (F.state_mass_summable H).sigma
  simp only [tsum_fintype] at hm
  have hs := hm.mul_left (coefficient^ρ)
  apply Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (F.cycle i).normalizedDefect_pos.le ρ) ?_ hs
  intro i
  exact (F.cycle i).critical_bill hρ hρ1

/-- The exact pooled inequality, retaining the constant in the manuscript. -/
theorem sum_defect_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (H : PooledSummability ρ) :
    (∑' i, F.defect i^ρ) ≤ coefficient^ρ*∑' x : PeriodicOdd, (x.val : ℝ)^(-ρ) := by
  have hmass := F.state_mass_summable H
  have hm := hmass.sigma
  simp only [tsum_fintype] at hm
  have hs := (F.defect_summable hρ hρ1 H).tsum_le_tsum
    (fun i => (F.cycle i).critical_bill hρ hρ1) (hm.mul_left (coefficient^ρ))
  rw [tsum_mul_left] at hs
  have hv : (∑' i, ∑ j, ((F.cycle i).state j : ℝ)^(-ρ)) ≤
      ∑' x : PeriodicOdd, (x.val : ℝ)^(-ρ) := by
    have hsig : (∑' z : (i : ι) × ZMod (F.oddCount i), ((F.cycle z.1).state z.2 : ℝ)^(-ρ)) =
        ∑' i, ∑ j, ((F.cycle i).state j : ℝ)^(-ρ) := by
      simpa only [tsum_fintype] using hmass.tsum_sigma
    rw [← hsig]
    have hcomp := tsum_comp_le_tsum_of_inj (i := F.vertex)
      (f := fun x : PeriodicOdd => (x.val : ℝ)^(-ρ)) H
      (fun x : PeriodicOdd => Real.rpow_nonneg (Nat.cast_nonneg x.val) _) F.vertex_injective
    exact hcomp
  exact hs.trans (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg coefficient_pos.le ρ))

/-- Proposition (3): weighted convergence for a family of bounded odd amplitude. -/
theorem weighted_defect_summable {ρ W : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (H : PooledSummability ρ) (hW : 1 ≤ W) (lo : ι → ℕ) (hlo : ∀ i, 0 < lo i)
    (hmem : ∀ i j, lo i ≤ (F.cycle i).state j ∧ ((F.cycle i).state j : ℝ) ≤ W*lo i) :
    Summable (fun i => (F.oddCount i : ℝ)^(1-ρ)*F.defect i^ρ) := by
  have hm := (F.state_mass_summable H).sigma
  simp only [tsum_fintype] at hm
  have hs := hm.mul_left ((W*coefficient)^ρ)
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (F.cycle i).normalizedDefect_pos.le _)) ?_ hs
  intro i
  exact (F.cycle i).weighted_critical_bill hρ hρ1 hW (hlo i) (hmem i)

end CycleFamily
end
end Collatz.FlatCycles.PeriodPacking
