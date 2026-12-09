import Collatz.N04ClockTypicality

/-!
# Integer agreement and fixed-cylinder transport for the finite clock

The boundary exclusion is explicit: initial ordinary level greater than the
physical horizon. Fixed-cylinder comparison always uses the source's own
level marginal. Neither a survival-conditioned law nor a product-Haar start
is substituted for that law.
-/

namespace Collatz.N04ClockControl

noncomputable section

open Set Filter Topology MeasureTheory
open Collatz.ShortcutPair Collatz.N04RawCompact
open Collatz.N04ClockTypicality Collatz.N04CompactHolding
open scoped BigOperators

local instance clockControlMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance clockControlBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

def rawEmbed (p : State) : RawState := ((p.level : Z2), (p.offset : Z2))

theorem halfP_intCast_of_two_mul (x y : ℤ) (h : 2 * y = x) :
    halfP (x : Z2) = (y : Z2) := by
  have hd : (2 : Z2) ∣ (x : Z2) := by
    refine ⟨(y : Z2), ?_⟩
    exact_mod_cast h.symm
  apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
  rw [two_mul_halfP hd]
  exact_mod_cast h.symm

/-- Literal agreement for all four positive-level rows. The zero-level swap
has deliberately not been identified with the compact down row. -/
theorem rawStep_rawEmbed (p : State) (b : Bool) (hp : 0 < p.level) :
    rawStep b (rawEmbed p) = rawEmbed (advance p b) := by
  rcases p with ⟨s, D⟩
  change 0 < s at hp
  by_cases hd : D % 2 = 0
  · have hpar : parityP (D : Z2) = false := by
      rw [parityP_intCast]
      exact parityZ_eq_false hd
    cases b
    · have hm : (2 : ℤ) * (D / 2) = D := by omega
      simp only [rawStep, Bool.false_eq_true, ite_false, rawEmbed,
        raw0_even _ _ hpar, advance_even_false _ _ hd]
      rw [halfP_intCast_of_two_mul D (D / 2) hm]
    · have hn : 3 * (D : Z2) + 1 - threePow (s : Z2) =
          ((3 * D + 1 - (3 : ℤ) ^ s : ℤ) : Z2) := by
        rw [threePow_natCast]
        push_cast
        rfl
      simp only [rawStep, ite_true, rawEmbed, raw1_even _ _ hpar,
        advance_even_true _ _ hd]
      rw [hn, halfP_intCast_of_two_mul _ _ (even_true_offset_exact s D hd)]
  · have hpar : parityP (D : Z2) = true := by
      rw [parityP_intCast]
      exact parityZ_eq_true hd
    cases b
    · have hn : 3 * (D : Z2) + 1 = ((3 * D + 1 : ℤ) : Z2) := by
        push_cast
        rfl
      simp only [rawStep, Bool.false_eq_true, ite_false, rawEmbed,
        raw0_odd _ _ hpar, advance_odd_false _ _ hd]
      rw [hn, halfP_intCast_of_two_mul _ _ (odd_false_offset_exact D hd)]
      simp only [Nat.cast_add, Nat.cast_one]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hn : (D : Z2) - threePow (((t + 1 : ℕ) : Z2) - (1 : Z2)) =
          ((D - (3 : ℤ) ^ t : ℤ) : Z2) := by
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, threePow_natCast]
        push_cast
        rfl
      simp only [rawStep, ite_true, rawEmbed, raw1_odd _ _ hpar,
        advance_odd_true_succ _ _ hd]
      rw [hn, halfP_intCast_of_two_mul _ _ (odd_true_succ_offset_exact t D hd)]
      simp

theorem advance_level_drop_le_one (p : State) (b : Bool) :
    p.level ≤ (advance p b).level + 1 := by
  rcases p with ⟨s, D⟩
  by_cases hd : D % 2 = 0
  · cases b <;> simp [advance, hd]
  · cases b
    · simp [advance, hd]; omega
    · cases s <;> simp [advance, hd]

/-- The same finite observer, now using the canonical integer kernel with
its actual zero-level swap. The epoch predicate reads the embedded parities. -/
def integerFiniteEpochReward (f : State → ℝ) : ℕ → ℕ → State → ℝ
  | 0, ell, p => if ell = 0 then f p else 0
  | H + 1, ell, p => if ell = 0 then f p else
      ((if isEpoch (rawEmbed (advance p false)) then
          integerFiniteEpochReward f H (ell - 1) (advance p false)
        else integerFiniteEpochReward f H ell (advance p false)) +
       (if isEpoch (rawEmbed (advance p true)) then
          integerFiniteEpochReward f H (ell - 1) (advance p true)
        else integerFiniteEpochReward f H ell (advance p true))) / 2

/-- Agreement of the entire finite observation, including all epoch tests,
provided all observed raw steps remain above the ordinary boundary. -/
theorem finiteEpochReward_integer_agreement (f : RawState → ℝ) (H ell : ℕ)
    (p : State) (hp : H < p.level) :
    finiteEpochReward f H ell (rawEmbed p) =
      integerFiniteEpochReward (f ∘ rawEmbed) H ell p := by
  induction H generalizing ell p with
  | zero => simp only [finiteEpochReward, integerFiniteEpochReward, Function.comp_apply]
  | succ H ih =>
    have h0 : H < (advance p false).level := by
      have := advance_level_drop_le_one p false
      omega
    have h1 : H < (advance p true).level := by
      have := advance_level_drop_le_one p true
      omega
    have hr0 := rawStep_rawEmbed p false (by omega)
    have hr1 := rawStep_rawEmbed p true (by omega)
    simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at hr0 hr1
    simp only [finiteEpochReward, integerFiniteEpochReward, Function.comp_apply,
      hr0, hr1, ih _ _ h0, ih _ _ h1]

def integerTruncatedBias (k L H : ℕ) (p : State) : ℝ :=
  (∑ i ∈ Finset.range (L + 1),
    integerFiniteEpochReward (cappedBias k ∘ rawEmbed) H (L + i) p) / (L + 1 : ℕ)

theorem truncatedBias_integer_agreement (k L H : ℕ) (p : State)
    (hp : H < p.level) :
    truncatedCesaroBias k L H (rawEmbed p) = integerTruncatedBias k L H p := by
  unfold truncatedCesaroBias integerTruncatedBias
  congr 1
  exact Finset.sum_congr rfl (fun i _ =>
    finiteEpochReward_integer_agreement (cappedBias k) H (L + i) p hp)

/-- Joint finite-cylinder agreement between two literal integer observers.
This is an observation identity, not a finite-state Markov quotient. -/
theorem integerTruncatedBias_joint_cylinder (k L H : ℕ) (p p' : State)
    (hp : H < p.level) (hp' : H < p'.level)
    (h : jointResidue (H + k + 3) (rawEmbed p) =
      jointResidue (H + k + 3) (rawEmbed p')) :
    integerTruncatedBias k L H p = integerTruncatedBias k L H p' := by
  rw [← truncatedBias_integer_agreement k L H p hp,
    ← truncatedBias_integer_agreement k L H p' hp']
  exact truncatedCesaroBias_source_precision k L H _ _ h

section FixedCylinder

variable {U W : Type*} [uFintype : Fintype U] [Fintype W] [Nonempty W]

/-- The actual source level marginal, obtained from the same joint weights. -/
def levelMass (p : U → W → ℝ) (u : U) : ℝ := ∑ w, p u w

def fixedCylinderError (p : U → W → ℝ) : ℝ :=
  ∑ u, ∑ w, |p u w - levelMass p u / Fintype.card W|

/-- Center by the uniform offset law at each fixed level residue. -/
def centeredGrid (f : U → W → ℝ) (u : U) (w : W) : ℝ :=
  |f u w| - (∑ v, |f u v|) / Fintype.card W

omit uFintype in
theorem centeredGrid_sum (f : U → W → ℝ) (u : U) :
    ∑ w, centeredGrid f u w = 0 := by
  have hc : (Fintype.card W : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [centeredGrid, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

omit uFintype in
theorem centeredGrid_abs_le {f : U → W → ℝ} {B : ℝ}
    (_hB : 0 ≤ B) (hf : ∀ u w, |f u w| ≤ B) (u : U) (w : W) :
    |centeredGrid f u w| ≤ B := by
  have hc : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have ha : 0 ≤ (∑ v, |f u v|) / Fintype.card W := by positivity
  have hb : (∑ v, |f u v|) / Fintype.card W ≤ B := by
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ ∑ _v : W, B := Finset.sum_le_sum (fun v _ => hf u v)
      _ = _ := by simp [mul_comm]
  rw [centeredGrid, abs_le]
  constructor <;> linarith [hf u w, abs_nonneg (f u w)]

/-- Fixed-cylinder contraction against the source's own level marginal.
No independence or separate marginal convergence is used. -/
theorem fixedCylinder_centered_bound (p f : U → W → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ u w, |f u w| ≤ B) :
    |∑ u, ∑ w, p u w * centeredGrid f u w| ≤ B * fixedCylinderError p := by
  have heq (u : U) : (∑ w, p u w * centeredGrid f u w) =
      ∑ w, (p u w - levelMass p u / Fintype.card W) * centeredGrid f u w := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      centeredGrid_sum, mul_zero, sub_zero]
  simp only [heq]
  calc
    _ ≤ ∑ u, |∑ w,
        (p u w - levelMass p u / Fintype.card W) * centeredGrid f u w| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u, ∑ w,
        |p u w - levelMass p u / Fintype.card W| * B := by
      apply Finset.sum_le_sum
      intro u _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro w _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (centeredGrid_abs_le hB hf u w) (abs_nonneg _)
    _ = B * fixedCylinderError p := by
      simp only [fixedCylinderError, ← Finset.sum_mul]
      rw [mul_comm]

theorem fixedCylinder_centered_tendsto_zero (p : ℕ → U → W → ℝ)
    (f : U → W → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ u w, |f u w| ≤ B)
    (hFC : Tendsto (fun m => fixedCylinderError (p m)) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ u, ∑ w, p m u w * centeredGrid f u w) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun m => by
    simpa only [Real.norm_eq_abs] using fixedCylinder_centered_bound (p m) f hB hf)
  simpa only [mul_zero] using tendsto_const_nhds.mul hFC

end FixedCylinder

/-- Odd offset residue chart: uniform `w mod 2^q` means uniform odd offsets
modulo `2^(q+1)`, exactly a fixed FC comparison. -/
def oddGridBias (k L H q : ℕ) (u w : ZMod (2 ^ q)) : ℝ :=
  sourceTruncatedBias k L H ((u.val : Z2), 2 * (w.val : Z2) + 1)

theorem oddGridBias_abs_le (k L H q : ℕ) (u w : ZMod (2 ^ q)) :
    |oddGridBias k L H q u w| ≤ (k : ℝ) + 1 :=
  truncatedCesaroBias_abs_le k L H _

/-- FC supplies centered typicality of the actual finite-clock observer,
with cap, lag window and physical horizon fixed before the source limit. -/
theorem truncated_clock_FC_transport (k L H : ℕ)
    (p : ℕ → ZMod (2 ^ (H + k + 3)) → ZMod (2 ^ (H + k + 3)) → ℝ)
    (hFC : Tendsto (fun m => fixedCylinderError (p m)) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ u, ∑ w,
      p m u w * centeredGrid (oddGridBias k L H (H + k + 3)) u w) atTop (𝓝 0) :=
  fixedCylinder_centered_tendsto_zero p _ (by positivity) (oddGridBias_abs_le k L H _) hFC

theorem chartTruncatedBias_eq_grid (k L H : ℕ) (z : RawState) :
    chartTruncatedBias k L H z =
      oddGridBias k L H (H + k + 3)
        (dyadicResidue (H + k + 3) z.1) (dyadicResidue (H + k + 3) z.2) := by
  exact (realGridValues_jointResidue (chartTruncatedBias_precision k L H) z).symm

/-- Exact one-coordinate Haar integration on the offset chart. -/
theorem integral_offsetGrid (q : ℕ) (F : ZMod (2 ^ q) → ℝ) :
    (∫ x : Z2, F (dyadicResidue q x) ∂haar) = (∑ w, F w) / Fintype.card (ZMod (2 ^ q)) := by
  let μ := Measure.map (dyadicResidue q) haar
  let : IsProbabilityMeasure μ :=
    inferInstance
  have hF : Continuous F := continuous_of_discreteTopology
  have hi : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  rw [← integral_map_of_stronglyMeasurable (continuous_toZModPow q).measurable
    hF.stronglyMeasurable, integral_fintype hi]
  have hm (w : ZMod (2 ^ q)) : μ.real {w} = ((2 : ℝ) ^ q)⁻¹ := by
    rw [measureReal_def, Measure.map_apply (continuous_toZModPow q).measurable
      (measurableSet_singleton w)]
    change (haar (cylinder q w)).toReal = _
    rw [haar_cylinder]
    simp
  simp only [hm, smul_eq_mul, ← Finset.mul_sum, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_mul_inv]
  ring

/-- Haar centering of the literal finite-clock reward equals grid centering
at every initial level, rather than being an extra analytic hypothesis. -/
theorem centered_grid_eq_Haar_center (k L H : ℕ) (J x : Z2) :
    centeredGrid (oddGridBias k L H (H + k + 3))
      (dyadicResidue (H + k + 3) J) (dyadicResidue (H + k + 3) x) =
      |chartTruncatedBias k L H (J, x)| -
        (∫ y : Z2, |chartTruncatedBias k L H (J, y)| ∂haar) := by
  have heq : (fun y : Z2 => |chartTruncatedBias k L H (J, y)|) =
      fun y => |oddGridBias k L H (H + k + 3)
        (dyadicResidue (H + k + 3) J) (dyadicResidue (H + k + 3) y)| := by
    funext y
    rw [chartTruncatedBias_eq_grid]
  have hint := integral_offsetGrid (H + k + 3)
    (fun w => |oddGridBias k L H (H + k + 3) (dyadicResidue (H + k + 3) J) w|)
  rw [centeredGrid, heq, hint, chartTruncatedBias_eq_grid]

/-- The actual grid masses of any finite source law in the odd chart. -/
def chartCellMass (α : Measure RawState) (q : ℕ) (u w : ZMod (2 ^ q)) : ℝ :=
  (Measure.map (jointResidue q) α).real {(u, w)}

theorem integral_centeredGrid (α : Measure RawState) [IsFiniteMeasure α] (q : ℕ)
    (f : ZMod (2 ^ q) → ZMod (2 ^ q) → ℝ) :
    (∫ z, centeredGrid f (dyadicResidue q z.1) (dyadicResidue q z.2) ∂α) =
      ∑ u, ∑ w, chartCellMass α q u w * centeredGrid f u w := by
  let μ := Measure.map (jointResidue q) α
  let : IsFiniteMeasure μ := α.isFiniteMeasure_map (jointResidue q)
  let F : ResiduePair q → ℝ := fun a => centeredGrid f a.1 a.2
  have hF : Continuous F := continuous_of_discreteTopology
  have hi : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  change (∫ z, F (jointResidue q z) ∂α) = _
  rw [← integral_map_of_stronglyMeasurable (continuous_jointResidue q).measurable
    hF.stronglyMeasurable, integral_fintype hi, Fintype.sum_prod_type]
  rfl

/-- The fixed-clock TYP conclusion for actual finite source measures in the
odd chart. `α m` may be the normalized killed-excursion occupation; FC still
compares its joint cell mass with its own actual level marginal. -/
theorem truncated_clock_FC_transport_measure (k L H : ℕ)
    (α : ℕ → Measure RawState) [∀ m, IsFiniteMeasure (α m)]
    (hFC : Tendsto (fun m => fixedCylinderError (chartCellMass (α m) (H + k + 3)))
      atTop (𝓝 0)) :
    Tendsto (fun m => ∫ z,
      |chartTruncatedBias k L H z| -
        (∫ y : Z2, |chartTruncatedBias k L H (z.1, y)| ∂haar) ∂α m) atTop (𝓝 0) := by
  have h := truncated_clock_FC_transport k L H
    (fun m => chartCellMass (α m) (H + k + 3)) hFC
  have heq (m : ℕ) : (∫ z,
      |chartTruncatedBias k L H z| -
        (∫ y : Z2, |chartTruncatedBias k L H (z.1, y)| ∂haar) ∂α m) =
      ∑ u, ∑ w, chartCellMass (α m) (H + k + 3) u w *
        centeredGrid (oddGridBias k L H (H + k + 3)) u w := by
    rw [← integral_centeredGrid]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z =>
      (centered_grid_eq_Haar_center k L H z.1 z.2).symm)
  simp only [heq]
  exact h

end
end Collatz.N04ClockControl
