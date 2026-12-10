import Langlands.SyracuseMeasureBook.Law
import DleenCollatz.TiltedSyracuseLaws.PadicLaw
import DleenCollatz.TiltedSyracuseLaws.RootLaw
import TaoCollatz.Sec7.Decay
import TaoCollatz.Sec6.MixingFromDecay

/-!
# The geometric Syracuse law at parameter one half

Paper 11 uses outermost-first gap words, as does Tao's reversed sum (1.26).
P12's word pushforward puts the same composition order on its positive gaps.
The two Borel laws therefore agree, with Tao's PMFs as their finite marginals.
-/

noncomputable section

namespace Collatz.SyracuseMeasureBridge

open MeasureTheory
open scoped ENNReal
open Langlands.SyracuseMeasureBook
open TiltedSyracuseLaws TiltedSyracuseLaws.Arithmetic

/-- Paper 11's Borel probability for the fair geometric gap law. -/
abbrev bookLaw : Measure (PadicInt 3) := syracuseMeasure (1/2) (by norm_num) (by norm_num)

/-- P12's projective Borel probability for the fair geometric gap law. -/
abbrev padicLaw : Measure (PadicInt 3) := PadicLaw.law RootLaw.fair

private theorem two_isUnit (m : ℕ) : IsUnit (2 : Residue m) := by
  simpa using (ZMod.isUnit_iff_coprime 2 (3^m)).2
    ((by decide : Nat.Coprime 2 3).pow_right m)

private theorem phi_reduce (m e : ℕ) (x : PadicInt 3) :
    PadicInt.toZModPow m (phi e x) =
      (2 : Residue m)⁻¹ ^ e * (1 + 3 * PadicInt.toZModPow m x) := by
  apply ((two_isUnit m).pow e).mul_right_inj.mp
  have h := congrArg (PadicInt.toZModPow m) (phi_spec e x)
  simp only [map_mul, map_pow, map_ofNat, map_add, map_one] at h
  rw [h, ← mul_assoc, ← mul_pow, ZMod.mul_inv_of_unit _ (two_isUnit m), one_pow, one_mul]

private theorem book_tuple (m n : ℕ) (a : Fin n → ℕ) :
    PadicInt.toZModPow m (applySyracuseSim (List.ofFn a) 0) =
      ∑ j ∈ Finset.range n, (3 : Residue m)^j * (2 : Residue m)⁻¹ ^ TaoCollatz.pre a (j+1) := by
  induction n with
  | zero => simp [applySyracuseSim]
  | succ n ih =>
    obtain ⟨⟨a, w⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).surjective a
    change _ = ∑ j ∈ Finset.range (n+1),
      (3 : Residue m)^j * (2 : Residue m)⁻¹ ^ TaoCollatz.pre (Fin.cons a w) (j+1)
    change PadicInt.toZModPow m (applySyracuseSim (List.ofFn (Fin.cons a w)) 0) = _
    rw [List.ofFn_cons]
    change PadicInt.toZModPow m (phi a (applySyracuseSim (List.ofFn w) 0)) = _
    rw [phi_reduce, ih, Finset.sum_range_succ', TaoCollatz.pre_cons]
    have hzero : TaoCollatz.pre w 0 = 0 := by simp [TaoCollatz.pre]
    simp only [hzero, add_zero, pow_zero, one_mul]
    rw [mul_add, mul_one, add_comm, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [TaoCollatz.pre_cons, pow_succ (3 : Residue m), pow_add]
    ring

private theorem wordValue_reduce_book (m : ℕ) (w : List ℕ+) :
    wordValue m w = PadicInt.toZModPow m (applySyracuseSim (w.map (↑)) 0) := by
  induction w with
  | nil => simp [wordValue, applySyracuseSim]
  | cons a w ih =>
    apply ((two_isUnit m).pow (a : ℕ)).mul_right_inj.mp
    rw [wordValue, affine_clear, ih]
    have h := congrArg (PadicInt.toZModPow m)
      (phi_spec (a : ℕ) (applySyracuseSim (w.map (↑)) 0))
    simpa only [List.map_cons, applySyracuseSim, List.foldr_cons, map_mul, map_pow,
      map_ofNat, map_add, map_one, add_comm] using h.symm

private theorem wordLaw_iid (p : PMF ℕ+) (n : ℕ) :
    CylinderLaw.wordLaw p n = (p.iid n).map List.ofFn := by
  induction n with
  | zero => simp [CylinderLaw.wordLaw, PMF.iid, PMF.pure_map]
  | succ n ih =>
    rw [CylinderLaw.wordLaw, PMF.iid, PMF.map_bind, ih]
    congr 1
    funext a
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext w
    exact (List.ofFn_cons a w).symm

private theorem geomHalf_weight (a : ℕ) :
    (TaoCollatz.geomHalf a).toReal = gapWeight (1/2) a := by
  rw [TaoCollatz.geomHalf_toReal]
  cases a with
  | zero => simp [gapWeight]
  | succ a =>
    simp only [gapWeight, Nat.succ_ne_zero, ite_false, pow_succ, one_div]
    rw [show (1 - (2 : ℝ)⁻¹) = 2⁻¹ by norm_num, mul_comm]

private theorem fair_map_nat : RootLaw.fair.map (fun a : ℕ+ => (a : ℕ)) = TaoCollatz.geomHalf := by
  ext a
  classical
  cases a with
  | zero =>
    rw [TaoCollatz.geomHalf_apply, ite_eq_left rfl, PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun b => ite_eq_right (PNat.ne_zero b).symm
  | succ n =>
    rw [PMF.map_apply, tsum_eq_single (Nat.succPNat n)]
    · rw [ite_eq_left (show n + 1 = (Nat.succPNat n : ℕ+) from rfl)]
      apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      rw [geomHalf_weight]
      change (Geometric.gap (1/2) _ _ (Nat.succPNat n)).toReal = _
      rw [Geometric.gap_toReal, Nat.natPred_succPNat, gapWeight]
      norm_num
    · intro b hb
      exact ite_eq_right (fun h => hb (Subtype.ext h.symm))

private theorem iid_map {α β : Type*} (p : PMF α) (f : α → β) (n : ℕ) :
    (p.iid n).map (fun a => f ∘ a) = (p.map f).iid n := by
  induction n with
  | zero => simp [PMF.iid, PMF.pure_map, Subsingleton.elim (f ∘ fun i : Fin 0 => i.elim0)
      (fun i : Fin 0 => i.elim0)]
  | succ n ih =>
    rw [PMF.iid, PMF.iid, PMF.map_bind, PMF.bind_map]
    congr 1
    funext a
    simp only [Function.comp_apply]
    rw [PMF.map_comp, ← ih, PMF.map_comp]
    congr 1
    funext w i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

/-- P12's actual cylinder PMF is exactly Tao's finite random-variable law. -/
theorem cylinderLaw_eq_syracZ (n : ℕ) :
    CylinderLaw.law RootLaw.fair n = TaoCollatz.syracZ n := by
  rw [CylinderLaw.law_eq_wordLaw, wordLaw_iid, PMF.map_comp, TaoCollatz.syracZ,
    ← fair_map_nat, ← iid_map, PMF.map_comp]
  congr 1
  funext a
  rw [Function.comp_apply, wordValue_reduce_book, ← List.ofFn_comp', book_tuple]
  rfl

/-- The residue marginal of P12's Borel law. -/
theorem padicLaw_marginal (n : ℕ) :
    padicLaw.map (PadicInt.toZModPow n) = (TaoCollatz.syracZ n).toMeasure := by
  rw [PadicLaw.law_marginal, cylinderLaw_eq_syracZ]

/-- The residue marginal of Paper 11's Borel law. -/
theorem bookLaw_marginal (n : ℕ) :
    bookLaw.map (PadicInt.toZModPow n) = (TaoCollatz.syracZ n).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro u
  let x : PadicInt 3 := u.val
  have hx : PadicInt.toZModPow n x = u := by
    simp [x]
  rw [Measure.map_apply (PadicLaw.continuous_toZModPow n).measurable
      (measurableSet_singleton u), ← hx]
  change bookLaw (ternaryCylinder n x) = (TaoCollatz.syracZ n).toMeasure {PadicInt.toZModPow n x}
  rw [syracuseMeasure_cylinder, cylMass_eq_wordProb (by norm_num) (by norm_num),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), TaoCollatz.syracZ, PMF.map_apply]
  unfold wordProb
  rw [ENNReal.ofReal_tsum_of_nonneg]
  · apply tsum_congr
    intro a
    have hcompat : wordCompat n (List.ofFn a) x ↔
        PadicInt.toZModPow n x =
          ∑ j ∈ Finset.range n, (3 : Residue n)^j * (2 : Residue n)⁻¹ ^ TaoCollatz.pre a (j+1) := by
      rw [← book_tuple]
      have hlen : (List.ofFn a).length = n := List.length_ofFn
      generalize List.ofFn a = w at hlen ⊢
      rw [← hlen]
      exact wordCompat_iff_residue w x 0
    simp only [hcompat, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
    congr 1
    rw [tupleWeight, ENNReal.ofReal_prod_of_nonneg (fun _ _ => gapWeight_nonneg (by norm_num)
      (by norm_num) _), PMF.iid_apply_eq_prod]
    simp only [← geomHalf_weight, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  · intro a
    split_ifs
    · exact tupleWeight_nonneg (by norm_num) (by norm_num) _
    · exact le_rfl
  · exact wordProb_summable (by norm_num) (by norm_num) _

/-- Agreement on every finite residue marginal identifies the two Borel probabilities. -/
theorem bookLaw_eq_padicLaw : bookLaw = padicLaw :=
  PadicLaw.eq_law_of_marginals RootLaw.fair bookLaw fun n => by
    rw [bookLaw_marginal, cylinderLaw_eq_syracZ]

/-- Joint cylinder observations at any finite set of depths are reductions
of the Tao law at the largest depth. -/
theorem bookLaw_joint_marginal (J : Finset ℕ) :
    bookLaw.map (J.restrict ∘ PadicLaw.encode) =
      ((TaoCollatz.syracZ (J.sup id)).map (InfiniteLaw.observe J)).toMeasure := by
  rw [PadicLaw.restrict_encode, ← Measure.map_map (by fun_prop)
    (PadicLaw.continuous_toZModPow _).measurable, bookLaw_marginal]
  exact PMF.toMeasure_map (InfiniteLaw.observe J) _ (by fun_prop)

/-- Joint cylinder observations for P12, with the same finite Tao law. -/
theorem padicLaw_joint_marginal (J : Finset ℕ) :
    padicLaw.map (J.restrict ∘ PadicLaw.encode) =
      ((TaoCollatz.syracZ (J.sup id)).map (InfiniteLaw.observe J)).toMeasure := by
  rw [← bookLaw_eq_padicLaw, bookLaw_joint_marginal]

/-- Real point mass of a ternary cylinder, indexed by its residue. -/
def residueMass (μ : Measure (PadicInt 3)) (n : ℕ) (y : Residue n) : ℝ :=
  ((μ.map (PadicInt.toZModPow n)) {y}).toReal

private theorem residueMass_syracZ {μ : Measure (PadicInt 3)}
    (hμ : ∀ n, μ.map (PadicInt.toZModPow n) = (TaoCollatz.syracZ n).toMeasure)
    (n : ℕ) (y : Residue n) : residueMass μ n y = (TaoCollatz.syracZ n y).toReal := by
  rw [residueMass, hμ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- The character sum of a Borel law at finite ternary conductor. -/
def charFn (μ : Measure (PadicInt 3)) (n : ℕ) (ξ : Residue n) : ℂ :=
  ∑ y : Residue n, (residueMass μ n y : ℂ) * TaoCollatz.eC (-(ξ.val * y.val : ℚ) / 3^n)

/-- Tao's Proposition 1.17 for Paper 11's Borel probability. -/
theorem bookLaw_charFn_decay (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ ξ : Residue n, ¬ (3 ∣ ξ.val) →
      ‖charFn bookLaw n ξ‖ ≤ C * (n : ℝ) ^ (-A) := by
  simpa only [charFn, residueMass_syracZ bookLaw_marginal, PMF.cexpect, tsum_fintype]
    using TaoCollatz.charFn_decay A hA

/-- Tao's Proposition 1.17 for P12's Borel probability. -/
theorem padicLaw_charFn_decay (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ ξ : Residue n, ¬ (3 ∣ ξ.val) →
      ‖charFn padicLaw n ξ‖ ≤ C * (n : ℝ) ^ (-A) := by
  rw [← bookLaw_eq_padicLaw]
  exact bookLaw_charFn_decay A hA

/-- Tao's Proposition 1.14 for Paper 11's Borel probability. -/
theorem bookLaw_fine_scale_mixing (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ n m : ℕ, ∀ hmn : m ≤ n, 1 ≤ m →
      TaoCollatz.osc m n hmn (residueMass bookLaw n) ≤ C * (m : ℝ) ^ (-A) := by
  obtain ⟨C, hC, hmix⟩ := TaoCollatz.fine_scale_mixing A hA
  refine ⟨C, hC, fun n m hmn hm => ?_⟩
  rw [show residueMass bookLaw n = _ from funext (residueMass_syracZ bookLaw_marginal n)]
  exact hmix n m hmn hm

/-- Tao's Proposition 1.14 for P12's Borel probability. -/
theorem padicLaw_fine_scale_mixing (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ n m : ℕ, ∀ hmn : m ≤ n, 1 ≤ m →
      TaoCollatz.osc m n hmn (residueMass padicLaw n) ≤ C * (m : ℝ) ^ (-A) := by
  rw [← bookLaw_eq_padicLaw]
  exact bookLaw_fine_scale_mixing A hA

/-- Paper 19's reference mark: two thirds of the density relative to
uniform probability on the full residue space. -/
def unitReferenceMark (μ : Measure (PadicInt 3)) (n : ℕ) (y : Residue n) : ℝ :=
  (2/3 : ℝ) * (3 : ℝ)^n * residueMass μ n y

/-- The uniform mean in Paper 19's `eq:l1` is exactly two thirds of Tao's
oscillation. Choosing `A = 1` in fine-scale mixing gives the stated rate. -/
theorem unitReferenceMark_l1_eq (m n : ℕ) (hmn : m ≤ n) :
    (∑ y : Residue n, |unitReferenceMark bookLaw n y -
        unitReferenceMark bookLaw m (ZMod.castHom (pow_dvd_pow 3 hmn) (Residue m) y)|) /
        (3 : ℝ)^n = (2/3 : ℝ) * TaoCollatz.osc m n hmn (residueMass bookLaw n) := by
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hscale : (3 : ℝ)^n * (3 : ℝ)^((m : ℤ) - (n : ℤ)) = (3 : ℝ)^m := by
    rw [← zpow_natCast, ← zpow_add₀ h3, show (n : ℤ) + ((m : ℤ) - (n : ℤ)) = m by omega,
      zpow_natCast]
  rw [show residueMass bookLaw n = _ from funext (residueMass_syracZ bookLaw_marginal n),
    TaoCollatz.osc_syracZ_eq_l1_lift]
  have hterm (y : Residue n) :
      |unitReferenceMark bookLaw n y -
        unitReferenceMark bookLaw m (ZMod.castHom (pow_dvd_pow 3 hmn) (Residue m) y)| =
      ((2/3 : ℝ) * (3 : ℝ)^n) * |(TaoCollatz.syracZ n y).toReal - TaoCollatz.syracLift m n hmn y| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (2/3 : ℝ) * (3 : ℝ)^n), ← abs_mul]
    congr 1
    simp only [unitReferenceMark, residueMass_syracZ bookLaw_marginal, TaoCollatz.syracLift]
    rw [← hscale]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  field_simp

/-- Paper 19's `eq:l1` with a uniform polynomial rate at every positive
coarse conductor, for the common Paper 11 and P12 Borel law. -/
theorem unitReferenceMark_l1_decay (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ n m : ℕ, ∀ hmn : m ≤ n, 1 ≤ m →
      (∑ y : Residue n, |unitReferenceMark bookLaw n y -
        unitReferenceMark bookLaw m (ZMod.castHom (pow_dvd_pow 3 hmn) (Residue m) y)|) /
        (3 : ℝ)^n ≤ C * (m : ℝ) ^ (-A) := by
  obtain ⟨C, hC, hmix⟩ := bookLaw_fine_scale_mixing A hA
  refine ⟨(2/3) * C, by positivity, fun n m hmn hm => ?_⟩
  rw [unitReferenceMark_l1_eq m n hmn, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hmix n m hmn hm) (by norm_num)

end Collatz.SyracuseMeasureBridge
