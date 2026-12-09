import Collatz.N04CompactHolding

/-!
# Uniform odd-level holding cost from the shear cocycle

Modulo two, the continuous shear is the level itself. Consequently the
two even-offset children have complementary parity at every odd level.
The literal finite-horizon holding recursion is uniformly bounded by two.
-/

namespace Collatz.N04OddHolding

noncomputable section

open Set Filter Topology MeasureTheory Collatz.ShortcutPair Collatz.N04RawCompact

theorem shear_zero : shear 0 = 0 := by
  apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
  rw [two_mul_shear, threePow_zero]
  ring

theorem shear_one : shear 1 = -1 := by
  apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
  rw [two_mul_shear, threePow_one]
  ring

theorem shear_add (s t : Z2) : shear (s + t) = shear s + threePow s * shear t := by
  apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
  calc
    (2 : Z2) * shear (s + t) = 1 - threePow (s + t) := two_mul_shear _
    _ = 1 - threePow s * threePow t := by rw [threePow_add]
    _ = (1 - threePow s) + threePow s * (1 - threePow t) := by ring
    _ = 2 * shear s + threePow s * (2 * shear t) := by rw [two_mul_shear, two_mul_shear]
    _ = 2 * (shear s + threePow s * shear t) := by ring

def shearParityHom : Z2 →+ ZMod 2 where
  toFun s := parityHom (shear s)
  map_zero' := by rw [shear_zero, map_zero]
  map_add' s t := by
    rw [shear_add, map_add, map_mul, parityHom_threePow, one_mul]

theorem residue_one_eq_parity : dyadicResidue 1 = parityHom := by
  apply ZMod.ringHom_eq_of_ker_eq
  rw [PadicInt.ker_toZModPow, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  simp

theorem continuous_parityHom : Continuous parityHom := by
  rw [← residue_one_eq_parity]
  exact continuous_toZModPow 1

theorem parityHom_shear (s : Z2) : parityHom (shear s) = parityHom s := by
  have h1 : shearParityHom 1 = 1 := by
    change parityHom (shear 1) = 1
    rw [shear_one, map_neg, map_one]
    exact (by decide : (-1 : ZMod 2) = 1)
  have hn (n : ℕ) : shearParityHom (n : Z2) = (n : ZMod 2) := by
    induction n with
    | zero => simp only [Nat.cast_zero, map_zero]
    | succ n ih => simp only [Nat.cast_succ, map_add, ih, h1]
  have heq := PadicInt.denseRange_natCast.equalizer
    (continuous_parityHom.comp continuous_shear) continuous_parityHom
    (funext fun n => by
      change shearParityHom (n : Z2) = parityHom (n : Z2)
      rw [hn, map_natCast])
  exact congrFun heq s

theorem even_children_parity_sum (s D : Z2) (hD : parityP D = false) :
    parityHom (raw0 (s, D)).2 + parityHom (raw1 (s, D)).2 = parityHom s := by
  rw [← two_mul_halfP (even_numerator_zero hD), raw0_even_chart, raw1_even_chart]
  simp only [map_add, map_mul, map_ofNat, parityHom_shear]
  rw [show (3 : ZMod 2) = 1 by decide, one_mul, ← add_assoc, ← two_mul,
    show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]

theorem odd_level_children_split (s D : Z2) (hs : parityP s = true)
    (hD : parityP D = false) :
    (parityP (raw0 (s, D)).2 = false ∧ parityP (raw1 (s, D)).2 = true) ∨
      (parityP (raw0 (s, D)).2 = true ∧ parityP (raw1 (s, D)).2 = false) := by
  have hsum := even_children_parity_sum s D hD
  rw [(parityP_true_iff s).mp hs] at hsum
  cases h0 : parityP (raw0 (s, D)).2
  · have hp0 := (parityP_false_iff _).mp h0
    have hp1 : parityHom (raw1 (s, D)).2 = 1 := by simpa only [hp0, zero_add] using hsum
    exact Or.inl ⟨rfl, (parityP_true_iff _).mpr hp1⟩
  · have hp0 := (parityP_true_iff _).mp h0
    have hp1 : parityHom (raw1 (s, D)).2 = 0 := by
      apply add_left_cancel (a := (1 : ZMod 2))
      simpa only [hp0, add_zero] using hsum
    exact Or.inr ⟨rfl, (parityP_false_iff _).mpr hp1⟩

/-- The literal stopped holding cost over a finite number of fair raw steps. -/
def holdingCost : ℕ → RawState → ℝ
  | 0, _ => 0
  | n + 1, z => if parityP z.2 then 0 else
      1 + (holdingCost n (raw0 z) + holdingCost n (raw1 z)) / 2

theorem holdingCost_of_odd (n : ℕ) (z : RawState) (hz : parityP z.2 = true) :
    holdingCost n z = 0 := by
  cases n <;> simp [holdingCost, hz]

theorem holdingCost_odd_level_le_two (n : ℕ) (s D : Z2) (hs : parityP s = true) :
    holdingCost n (s, D) ≤ 2 := by
  induction n generalizing s D with
  | zero => norm_num [holdingCost]
  | succ n ih =>
    cases hD : parityP D
    · have h0 : holdingCost n (raw0 (s, D)) ≤ 2 := by
        rw [raw0_even s D hD]
        exact ih _ _ hs
      have h1 : holdingCost n (raw1 (s, D)) ≤ 2 := by
        rw [raw1_even s D hD]
        exact ih _ _ hs
      rcases odd_level_children_split s D hs hD with ⟨_, hodd⟩ | ⟨hodd, _⟩
      · simp only [holdingCost, hD, Bool.false_eq_true, ite_false]
        rw [holdingCost_of_odd n _ hodd]
        linarith
      · simp only [holdingCost, hD, Bool.false_eq_true, ite_false]
        rw [holdingCost_of_odd n _ hodd]
        linarith
    · rw [holdingCost_of_odd (n + 1) _ hD]
      norm_num

theorem continuous_holdingCost (n : ℕ) : Continuous (holdingCost n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_raw_if continuous_const
      (continuous_const.add (((ih.comp continuous_raw0).add
        (ih.comp continuous_raw1)).div_const 2))

end
end Collatz.N04OddHolding
