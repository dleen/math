import Collatz.N04AffineCurveStationary

/-!
# Literal raw words, parity-history endpoints and almost-sure free trees

The parity history below is computed from the actual raw trajectory. Its
finite coefficients give the endpoint identity, and every collision between
distinct equal-length words lies on one affine curve or one level fiber.
The stationary curve-null theorem therefore supplies free trees almost
everywhere under the actual stationarity and atomless-level hypotheses.
-/

namespace Collatz.N04RawWordTrees

noncomputable section

attribute [local instance] Classical.propDecidable

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04WordSignature
open Collatz.N04AffineCurveStationary
open FirstReturn (ones cocycle)

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

abbrev History := List (Bool × Bool)

def rawStep (b : Bool) : RawState → RawState := if b then raw1 else raw0

/-- Chronological literal Boolean-word evaluation. -/
def rawWord : List Bool → RawState → RawState
  | [], z => z
  | b :: w, z => rawWord w (rawStep b z)

/-- Each pair records the actual offset parity followed by the chosen bit. -/
def rawHistory : List Bool → RawState → History
  | [], _ => []
  | b :: w, z => (parityP z.2, b) :: rawHistory w (rawStep b z)

theorem rawHistory_length (w : List Bool) (z : RawState) :
    (rawHistory w z).length = w.length := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih => simp only [rawHistory, List.length_cons, ih]

theorem rawHistory_bits (w : List Bool) (z : RawState) :
    (rawHistory w z).map Prod.snd = w := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih => simp only [rawHistory, List.map_cons, ih]

theorem rawWord_append (u v : List Bool) (z : RawState) :
    rawWord (u ++ v) z = rawWord v (rawWord u z) := by
  induction u generalizing z with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, rawWord, ih]

def exponentValue (z : RawState) : Padic 2 := (threePow z.1 : Padic 2)

theorem exponentValue_ne_zero (z : RawState) : exponentValue z ≠ 0 := by
  intro h
  apply threePow_ne_zero z.1
  exact PadicInt.ext h

def stepRatio (p b : Bool) : Padic 2 :=
  if p then if b then (3 : Padic 2)⁻¹ else 3 else 1

def historyRatio : History → Padic 2
  | [] => 1
  | pb :: h => historyRatio h * stepRatio pb.1 pb.2

theorem stepRatio_ne_zero (p b : Bool) : stepRatio p b ≠ 0 := by
  cases p <;> cases b <;> norm_num [stepRatio]

theorem historyRatio_ne_zero (h : History) : historyRatio h ≠ 0 := by
  induction h with
  | nil => exact one_ne_zero
  | cons pb h ih => exact mul_ne_zero ih (stepRatio_ne_zero pb.1 pb.2)

def stepDisplacement (p b : Bool) : ℤ :=
  if p then if b then -1 else 1 else 0

def historyDisplacement : History → ℤ
  | [] => 0
  | pb :: h => stepDisplacement pb.1 pb.2 + historyDisplacement h

theorem stepRatio_eq_zpow (p b : Bool) :
    stepRatio p b = (3 : Padic 2) ^ stepDisplacement p b := by
  cases p <;> cases b <;> simp [stepRatio, stepDisplacement]

/-- Negative ordinary level displacements are interpreted using field powers. -/
theorem historyRatio_eq_zpow (h : History) :
    historyRatio h = (3 : Padic 2) ^ historyDisplacement h := by
  induction h with
  | nil => simp [historyRatio, historyDisplacement]
  | cons pb h ih =>
      rw [historyRatio, ih, stepRatio_eq_zpow, historyDisplacement,
        zpow_add₀ (by norm_num : (3 : Padic 2) ≠ 0)]
      exact mul_comm _ _

theorem rawStep_level (b : Bool) (z : RawState) :
    (rawStep b z).1 = z.1 + (stepDisplacement (parityP z.2) b : Z2) := by
  rcases z with ⟨s, D⟩
  cases b <;> cases hp : parityP D <;>
    simp [rawStep, raw0, raw1, stepDisplacement, hp, sub_eq_add_neg]

theorem rawWord_level (w : List Bool) (z : RawState) :
    (rawWord w z).1 = z.1 + (historyDisplacement (rawHistory w z) : Z2) := by
  induction w generalizing z with
  | nil => simp [rawWord, rawHistory, historyDisplacement]
  | cons b w ih =>
      simp only [rawWord, rawHistory, historyDisplacement, ih, rawStep_level,
        Int.cast_add]
      exact add_assoc _ _ _

theorem historyDisplacement_bounds (h : History) :
    -(h.length : ℤ) ≤ historyDisplacement h ∧
      historyDisplacement h ≤ (h.length : ℤ) := by
  induction h with
  | nil => simp [historyDisplacement]
  | cons pb h ih =>
      rcases pb with ⟨p, b⟩
      cases p <;> cases b <;>
        simp only [historyDisplacement, stepDisplacement, Bool.false_eq_true,
          ite_false, ite_true, List.length_cons, Nat.cast_add, Nat.cast_one] <;> omega

def historyThreeCount : History → ℕ
  | [] => 0
  | pb :: h => (if pb.1.xor pb.2 then 1 else 0) + historyThreeCount h

/-- The number of multiplier-three rows is exactly `q + ell`. -/
theorem historyThreeCount_eq (h : History) :
    (historyThreeCount h : ℤ) =
      (ones (h.map Prod.snd) : ℤ) + historyDisplacement h := by
  induction h with
  | nil => simp [historyThreeCount, historyDisplacement]
  | cons pb h ih =>
      rcases pb with ⟨p, b⟩
      cases p <;> cases b <;>
        simp [historyThreeCount, historyDisplacement, stepDisplacement] at * <;> omega

theorem rawHistoryThreeCount_eq (w : List Bool) (z : RawState) :
    (historyThreeCount (rawHistory w z) : ℤ) =
      (ones w : ℤ) + historyDisplacement (rawHistory w z) := by
  simpa only [rawHistory_bits] using historyThreeCount_eq (rawHistory w z)

theorem rawStep_exponent (b : Bool) (z : RawState) :
    exponentValue (rawStep b z) =
      stepRatio (parityP z.2) b * exponentValue z := by
  rcases z with ⟨s, D⟩
  cases b <;> cases hp : parityP D
  · simp [rawStep, raw0_even s D hp, exponentValue, stepRatio]
  · simp only [rawStep, Bool.false_eq_true, ite_false, raw0_odd s D hp,
      exponentValue, stepRatio, ite_true, ite_false]
    exact coe_threePow_add_one s
  · simp [rawStep, raw1_even s D hp, exponentValue, stepRatio]
  · simp only [rawStep, ite_true, raw1_odd s D hp, exponentValue,
      stepRatio, ite_true]
    have hs := coe_threePow_sub_one s
    simpa only [← mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : Padic 2) ≠ 0),
      one_mul] using congrArg (fun x : Padic 2 => (3 : Padic 2)⁻¹ * x) hs

theorem rawWord_exponent (w : List Bool) (z : RawState) :
    exponentValue (rawWord w z) =
      historyRatio (rawHistory w z) * exponentValue z := by
  induction w generalizing z with
  | nil => simp [rawWord, rawHistory, historyRatio]
  | cons b w ih =>
      simp only [rawWord, rawHistory, historyRatio, ih, rawStep_exponent]
      ring

def interceptWord : History → Padic 2 → Padic 2
  | [], A => A
  | pb :: h, A => interceptWord h (curveIntercept pb.1 pb.2 A)

def interceptScale : History → Padic 2
  | [] => 1
  | pb :: h => interceptScale h * (if pb.1.xor pb.2 then 3 / 2 else 1 / 2)

def interceptConstant (h : History) : Padic 2 := interceptWord h 0

theorem interceptWord_affine (h : History) (A : Padic 2) :
    interceptWord h A = interceptScale h * A + interceptConstant h := by
  induction h generalizing A with
  | nil => simp [interceptWord, interceptScale, interceptConstant]
  | cons pb h ih =>
      rw [interceptWord, ih]
      have hc : interceptConstant (pb :: h) =
          interceptScale h * curveIntercept pb.1 pb.2 0 + interceptConstant h := by
        exact ih (curveIntercept pb.1 pb.2 0)
      rw [hc, interceptScale]
      cases hx : pb.1.xor pb.2 <;> simp [curveIntercept, hx] <;> ring

theorem rawWord_affine_curve (w : List Bool) (z : RawState)
    (A B : Padic 2) (hz : OnAffineCurve A B z) :
    OnAffineCurve (interceptWord (rawHistory w z) A)
      (affineMinusWord w B) (rawWord w z) := by
  induction w generalizing z A B with
  | nil => exact hz
  | cons b w ih =>
      cases b
      · exact ih (raw0 z) (curveIntercept (parityP z.2) false A)
          (affineMinusStep false B) (raw0_affine_curve A B z hz)
      · exact ih (raw1 z) (curveIntercept (parityP z.2) true A)
          (affineMinusStep true B) (raw1_affine_curve A B z hz)

/-- Cleared-denominator endpoint formula before replacing its scale. -/
theorem rawWord_offset_scale (w : List Bool) (z : RawState) :
    (2 : Padic 2) ^ w.length * (rawWord w z).2 =
      (2 : Padic 2) ^ w.length * interceptScale (rawHistory w z) * z.2 +
      (2 : Padic 2) ^ w.length * interceptConstant (rawHistory w z) -
      (cocycle w : Padic 2) * exponentValue (rawWord w z) := by
  have hz : OnAffineCurve (z.2 : Padic 2) 0 z := by simp [OnAffineCurve]
  have h := rawWord_affine_curve w z (z.2 : Padic 2) 0 hz
  change ((rawWord w z).2 : Padic 2) = interceptWord (rawHistory w z) z.2 +
    affineMinusWord w (0 : Padic 2) * exponentValue (rawWord w z) at h
  rw [interceptWord_affine] at h
  have hs := affineMinusWord_identity w (0 : Padic 2)
  simp only [mul_zero, zero_sub] at hs
  linear_combination (2 : Padic 2) ^ w.length * h +
    exponentValue (rawWord w z) * hs

/-- The transport of two different source slopes identifies the scale. -/
theorem rawWord_scale (w : List Bool) (z : RawState) :
    (2 : Padic 2) ^ w.length * interceptScale (rawHistory w z) =
      historyRatio (rawHistory w z) * (3 : Padic 2) ^ ones w := by
  have hz₀ : OnAffineCurve (z.2 : Padic 2) 0 z := by simp [OnAffineCurve]
  have hz₁ : OnAffineCurve ((z.2 : Padic 2) - exponentValue z) 1 z := by
    simp [OnAffineCurve, exponentValue]
  have h₀ := rawWord_affine_curve w z (z.2 : Padic 2) 0 hz₀
  have h₁ := rawWord_affine_curve w z ((z.2 : Padic 2) - exponentValue z) 1 hz₁
  change ((rawWord w z).2 : Padic 2) = interceptWord (rawHistory w z) z.2 +
    affineMinusWord w (0 : Padic 2) * exponentValue (rawWord w z) at h₀
  change ((rawWord w z).2 : Padic 2) =
    interceptWord (rawHistory w z) ((z.2 : Padic 2) - exponentValue z) +
    affineMinusWord w (1 : Padic 2) * exponentValue (rawWord w z) at h₁
  rw [interceptWord_affine] at h₀ h₁
  have hs₀ := affineMinusWord_identity w (0 : Padic 2)
  have hs₁ := affineMinusWord_identity w (1 : Padic 2)
  simp only [mul_zero, zero_sub] at hs₀
  simp only [mul_one] at hs₁
  apply mul_right_cancel₀ (exponentValue_ne_zero z)
  have hx := rawWord_exponent w z
  linear_combination (2 : Padic 2) ^ w.length * (h₁ - h₀) +
    exponentValue (rawWord w z) * (hs₁ - hs₀) +
    (3 : Padic 2) ^ ones w * hx

def historyError (n : ℕ) (h : History) : Padic 2 :=
  (2 : Padic 2) ^ n * interceptConstant h

/-- U4 with `historyRatio` representing the exact `3^ell` multiplier. -/
theorem rawWord_endpoint (w : List Bool) (z : RawState) :
    (2 : Padic 2) ^ w.length * (rawWord w z).2 =
      historyRatio (rawHistory w z) *
        ((3 : Padic 2) ^ ones w * z.2 - (cocycle w : Padic 2) * exponentValue z) +
      historyError w.length (rawHistory w z) := by
  rw [rawWord_offset_scale, rawWord_scale, rawWord_exponent, historyError]
  ring

/-- The literal U4 endpoint identity, with the ordinary integer `ell` explicit. -/
theorem rawWord_endpoint_displacement (w : List Bool) (z : RawState) :
    (2 : Padic 2) ^ w.length * (rawWord w z).2 =
      (3 : Padic 2) ^ ((ones w : ℤ) + historyDisplacement (rawHistory w z)) * z.2 -
      (3 : Padic 2) ^ historyDisplacement (rawHistory w z) *
        (cocycle w : Padic 2) * exponentValue z +
      historyError w.length (rawHistory w z) := by
  rw [rawWord_endpoint, historyRatio_eq_zpow,
    zpow_add₀ (by norm_num : (3 : Padic 2) ≠ 0), zpow_natCast]
  ring

/-- The nonnegative multiplier-count rendering of the same literal endpoint. -/
theorem rawWord_endpoint_threeCount (w : List Bool) (z : RawState) :
    (2 : Padic 2) ^ w.length * (rawWord w z).2 =
      (3 : Padic 2) ^ historyThreeCount (rawHistory w z) * z.2 -
      (3 : Padic 2) ^ historyDisplacement (rawHistory w z) *
        (cocycle w : Padic 2) * exponentValue z +
      historyError w.length (rawHistory w z) := by
  rw [rawWord_endpoint_displacement, ← rawHistoryThreeCount_eq, zpow_natCast]

theorem rawWord_endpoint_eq (w : List Bool) (z : RawState) :
    ((rawWord w z).2 : Padic 2) =
      ((3 : Padic 2) ^ ((ones w : ℤ) + historyDisplacement (rawHistory w z)) * z.2 -
        (3 : Padic 2) ^ historyDisplacement (rawHistory w z) *
          (cocycle w : Padic 2) * exponentValue z +
        historyError w.length (rawHistory w z)) / (2 : Padic 2) ^ w.length := by
  apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2 : Padic 2) ≠ 0))).mpr
  simpa only [mul_comm] using rawWord_endpoint_displacement w z

/-- Same raw endpoints give equal parity-history exponent ratios. -/
theorem collision_ratio {u v : List Bool} (z : RawState)
    (he : rawWord u z = rawWord v z) :
    historyRatio (rawHistory u z) = historyRatio (rawHistory v z) := by
  apply mul_right_cancel₀ (exponentValue_ne_zero z)
  rw [← rawWord_exponent, ← rawWord_exponent, he]

/-- The exact affine equation of every same-length raw collision. -/
theorem collision_equation {u v : List Bool} (hlen : u.length = v.length)
    (z : RawState) (he : rawWord u z = rawWord v z) :
    historyRatio (rawHistory u z) *
      (((3 : Padic 2) ^ ones u - (3 : Padic 2) ^ ones v) * z.2 -
        ((cocycle u : Padic 2) - (cocycle v : Padic 2)) * exponentValue z) =
      historyError u.length (rawHistory v z) -
        historyError u.length (rawHistory u z) := by
  have hu := rawWord_endpoint u z
  have hv := rawWord_endpoint v z
  have hr := collision_ratio z he
  rw [← hlen, ← hr, ← he] at hv
  linear_combination hv - hu

theorem three_nat_pow_injective : Function.Injective (fun n : ℕ => (3 : Padic 2) ^ n) := by
  intro m n h
  change (3 : Padic 2) ^ m = (3 : Padic 2) ^ n at h
  have hn : (3 : ℕ) ^ m = (3 : ℕ) ^ n := by exact_mod_cast h
  exact (pow_right_injective₀ (by norm_num : (0 : ℕ) < 3)
    (by norm_num : (3 : ℕ) ≠ 1)) hn

def CollisionLocus (u v : List Bool) (h k : History) : Set RawState :=
  {z | rawHistory u z = h ∧ rawHistory v z = k ∧ rawWord u z = rawWord v z}

/-! The exceptional curve and level depend only on the fixed finite histories. -/

/-- Every distinct equal-length collision with fixed histories lies on one
affine curve or one level fiber; neither exceptional set depends on the source. -/
theorem collision_locus_subset (u v : List Bool) (h k : History)
    (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ A B : Padic 2, ∃ s : Z2,
      CollisionLocus u v h k ⊆ {z | OnAffineCurve A B z} ∪ {z | z.1 = s} := by
  let r := historyRatio h
  let c : Padic 2 := (cocycle u : Padic 2) - (cocycle v : Padic 2)
  let e := historyError u.length k - historyError u.length h
  have hr : r ≠ 0 := historyRatio_ne_zero h
  by_cases hq : ones u = ones v
  · have hc : c ≠ 0 := by
      intro hc
      have hcast : (cocycle u : Padic 2) = (cocycle v : Padic 2) := sub_eq_zero.mp hc
      have hnat : cocycle u = cocycle v := by exact_mod_cast hcast
      exact hne (word_eq_of_signature hlen hq hnat)
    by_cases hs : ∃ s : Z2, -(r * c) * (threePow s : Padic 2) = e
    · obtain ⟨s, hs⟩ := hs
      refine ⟨0, 0, s, ?_⟩
      intro z hz
      rcases hz with ⟨hzu, hzv, he⟩
      have heq := collision_equation hlen z he
      rw [hzu, hzv, hq, sub_self, zero_mul, zero_sub] at heq
      have hx : -(r * c) * exponentValue z = e := by
        change r * -(c * exponentValue z) = e at heq
        linear_combination heq
      apply Or.inr
      apply threePow_injective
      apply PadicInt.ext
      change exponentValue z = (threePow s : Padic 2)
      exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hr hc)) (hx.trans hs.symm)
    · refine ⟨0, 0, 0, ?_⟩
      intro z hz
      rcases hz with ⟨hzu, hzv, he⟩
      have heq := collision_equation hlen z he
      rw [hzu, hzv, hq, sub_self, zero_mul, zero_sub] at heq
      have hx : -(r * c) * (threePow z.1 : Padic 2) = e := by
        change r * -(c * exponentValue z) = e at heq
        change -(r * c) * exponentValue z = e
        linear_combination heq
      exact False.elim (hs ⟨z.1, hx⟩)
  · let a := r * ((3 : Padic 2) ^ ones u - (3 : Padic 2) ^ ones v)
    have ha : a ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr (fun heq => hq
      (three_nat_pow_injective heq)))
    refine ⟨e / a, r * c / a, 0, ?_⟩
    intro z hz
    rcases hz with ⟨hzu, hzv, he⟩
    have heq := collision_equation hlen z he
    rw [hzu, hzv] at heq
    apply Or.inl
    change (z.2 : Padic 2) = e / a + (r * c / a) * exponentValue z
    field_simp [ha]
    change r * (((3 : Padic 2) ^ ones u - (3 : Padic 2) ^ ones v) *
      (z.2 : Padic 2) - c * exponentValue z) = e at heq
    dsimp [a]
    linear_combination heq

theorem stationary_affine_curve_null (A B : Padic 2)
    (μ : Measure RawState) [IsProbabilityMeasure μ] (hμ : RawStationary μ)
    (hlevel : ∀ s : Z2, μ {z | z.1 = s} = 0) :
    μ {z | OnAffineCurve A B z} = 0 := by
  have h := stationary_countable_affine_curves_null (fun _ : ℕ => (A, B)) μ hμ hlevel
  simpa only [curveUnion, Set.iUnion_const, affineCurve] using h

theorem collision_locus_null (u v : List Bool) (h k : History)
    (hlen : u.length = v.length) (hne : u ≠ v)
    (μ : Measure RawState) [IsProbabilityMeasure μ] (hμ : RawStationary μ)
    (hlevel : ∀ s : Z2, μ {z | z.1 = s} = 0) :
    μ (CollisionLocus u v h k) = 0 := by
  obtain ⟨A, B, s, hsub⟩ := collision_locus_subset u v h k hlen hne
  exact measure_mono_null hsub (measure_union_null
    (stationary_affine_curve_null A B μ hμ hlevel) (hlevel s))

/-- All literal words are separated at every common finite length almost
everywhere, under the actual fair raw stationarity and null level fibers. -/
theorem ae_rawWord_injective_of_null_levels
    (μ : Measure RawState) [IsProbabilityMeasure μ] (hμ : RawStationary μ)
    (hlevel : ∀ s : Z2, μ {z | z.1 = s} = 0) :
    ∀ᵐ z ∂μ, ∀ u v : List Bool, u.length = v.length →
      rawWord u z = rawWord v z → u = v := by
  have hpair : ∀ u v : List Bool, ∀ᵐ z ∂μ, u.length = v.length →
      rawWord u z = rawWord v z → u = v := by
    intro u v
    by_cases hlen : u.length = v.length
    · by_cases heq : u = v
      · exact Filter.Eventually.of_forall (fun _ _ _ => heq)
      · have hh : ∀ᵐ z ∂μ, ∀ h k : History, z ∉ CollisionLocus u v h k := by
          apply ae_all_iff.mpr
          intro h
          apply ae_all_iff.mpr
          intro k
          exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using
            collision_locus_null u v h k hlen heq μ hμ hlevel)
        filter_upwards [hh] with z hz
        intro _ hend
        exact False.elim (hz (rawHistory u z) (rawHistory v z) ⟨rfl, rfl, hend⟩)
    · exact Filter.Eventually.of_forall (fun _ hl _ => False.elim (hlen hl))
  exact ae_all_iff.mpr (fun u => ae_all_iff.mpr (hpair u))

/-- Literal fixed-length endpoint maps are injective simultaneously for every
length, under stationary probability and an atomless projected level. -/
theorem ae_rawWord_injective_of_atomless_level
    (μ : Measure RawState) [IsProbabilityMeasure μ]
    [NullSingletonClass (Measure.map (Prod.fst : RawState → Z2) μ)]
    (hμ : RawStationary μ) :
    ∀ᵐ z ∂μ, ∀ n : ℕ,
      Function.Injective (fun w : {w : List Bool // w.length = n} => rawWord w.1 z) := by
  filter_upwards [ae_rawWord_injective_of_null_levels μ hμ
    (level_fibers_null_of_noAtoms μ)] with z hz
  intro n u v he
  apply Subtype.ext
  exact hz u.1 v.1 (u.2.trans v.2.symm) he

/-- The absorbing point is a real exceptional source, excluded by null levels. -/
theorem rawWord_origin (w : List Bool) : rawWord w (0, 0) = (0, 0) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      cases b <;> simpa only [rawWord, rawStep, Bool.false_eq_true, ite_false,
        ite_true, raw0_origin, raw1_origin] using ih

end
end Collatz.N04RawWordTrees
