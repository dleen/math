import Mathlib
import DleenCollatz.TiltedSyracuseLaws.Ternary
import DleenCollatz.TiltedSyracuseLaws.Scalar

/-!
# P12: Envelope

Adapted from the author's `N03EntropyEnvelope` development, with local dependencies
and namespace. This module proves the finite/scalar statements independently of
the construction of the stationary 3-adic law. Checked on Lean/Mathlib 4.36.0.
-/

noncomputable section

namespace Collatz.TiltedSyracuseLaws.Envelope

open Set Filter
open scoped Topology

/-- A ternary probability vector, in coordinates. -/
def IsProbability (p : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Natural Shannon entropy, including zero coordinates. -/
def entropy (p : Fin 3 → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)

/-- Half the chi-square distance to the uniform ternary probability vector. -/
def collision (p : Fin 3 → ℝ) : ℝ := (3 * (∑ i, (p i) ^ 2) - 1) / 2

def heavy (u : ℝ) : ℝ := (1 + 2 * u) / 3

def light (u : ℝ) : ℝ := (1 - u) / 3

/-- The one-heavy, two-equal entropy as a function of the square-root parameter. -/
def rootEntropy (u : ℝ) : ℝ :=
  Real.negMulLog (heavy u) + 2 * Real.negMulLog (light u)

/-- Exact finite-simplex maximum proposed in E6a. -/
def f (k : ℝ) : ℝ := rootEntropy (Real.sqrt k)

def envelopeSlope : ℝ := (4 / 3 : ℝ) * Real.log 2

def line (k : ℝ) : ℝ := Real.log 3 - envelopeSlope * k

/-- The proposed concave majorant, with the lower branch selected at the splice. -/
def barf (k : ℝ) : ℝ := if k ≤ 1 / 4 then line k else f k

/-- Logarithmic-scale potential. Its consumer domain is `0 ≤ T`. -/
def g (T : ℝ) : ℝ := barf (Real.exp (-T))

/-- The exact universal entropy-maximizer statement. -/
def SimplexMaximum : Prop :=
  ∀ p : Fin 3 → ℝ, IsProbability p → entropy p ≤ f (collision p)

/-- The second scalar obligation, separate from the universal simplex maximum. -/
def LowCollisionMajorant : Prop :=
  ∀ k ∈ Icc (0 : ℝ) (1 / 4), f k ≤ line k

private theorem sum_three (v : Fin 3 → ℝ) :
    (∑ i, v i) = v 0 + v 1 + v 2 := by
  simp [Fin.sum_univ_succ]
  ring

theorem probability_coordinate_le_one {p : Fin 3 → ℝ} (hp : IsProbability p)
    (i : Fin 3) : p i ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

theorem collision_mem_unit {p : Fin 3 → ℝ} (hp : IsProbability p) :
    collision p ∈ Icc (0 : ℝ) 1 := by
  have hmass : p 0 + p 1 + p 2 = 1 := by rw [← sum_three]; exact hp.2
  have hmassSq : (p 0 + p 1 + p 2) ^ 2 = 1 := by rw [hmass]; norm_num
  have h0 := hp.1 0
  have h1 := hp.1 1
  have h2 := hp.1 2
  have hu0 := probability_coordinate_le_one hp 0
  have hu1 := probability_coordinate_le_one hp 1
  have hu2 := probability_coordinate_le_one hp 2
  have hsq0 : (p 0) ^ 2 ≤ p 0 := by nlinarith
  have hsq1 : (p 1) ^ 2 ≤ p 1 := by nlinarith
  have hsq2 : (p 2) ^ 2 ≤ p 2 := by nlinarith
  have hd01 : 0 ≤ (p 0 - p 1) ^ 2 := sq_nonneg _
  have hd02 : 0 ≤ (p 0 - p 2) ^ 2 := sq_nonneg _
  have hd12 : 0 ≤ (p 1 - p 2) ^ 2 := sq_nonneg _
  unfold collision
  rw [sum_three]
  constructor <;> nlinarith

theorem heavy_light_mass (u : ℝ) : heavy u + 2 * light u = 1 := by
  unfold heavy light
  ring

/-- Explicit bridge to the centered chi-square normalization used by the finite channel. -/
theorem collision_eq_centered {p : Fin 3 → ℝ} (hp : IsProbability p) :
    collision p = (3 / 2 : ℝ) * ∑ i, (p i - 1 / 3) ^ 2 := by
  have hmass : p 0 + p 1 + p 2 = 1 := by rw [← sum_three]; exact hp.2
  unfold collision
  rw [sum_three, sum_three]
  linear_combination hmass

theorem heavy_light_collision (u : ℝ) :
    (3 * (heavy u ^ 2 + 2 * light u ^ 2) - 1) / 2 = u ^ 2 := by
  unfold heavy light
  ring

theorem continuous_rootEntropy : Continuous rootEntropy := by
  unfold rootEntropy heavy light
  fun_prop

theorem continuous_f : Continuous f := by
  exact continuous_rootEntropy.comp Real.continuous_sqrt

/-- The log ratio, written as a difference to avoid quotient conventions. -/
def logRatio (u : ℝ) : ℝ := Real.log (1 + 2 * u) - Real.log (1 - u)

theorem hasDerivAt_logRatio {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt logRatio (2 / (1 + 2 * u) + 1 / (1 - u)) u := by
  have ha : 1 + 2 * u ≠ 0 := by positivity
  have hb : 1 - u ≠ 0 := by linarith
  convert (((hasDerivAt_id u).const_mul 2).const_add 1).log ha |>.sub
    (((hasDerivAt_id u).const_sub 1).log hb) using 1 <;>
    first | rfl | (dsimp only [id]; ring)

theorem logRatio_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ logRatio u := by
  unfold logRatio
  apply sub_nonneg.mpr
  apply Real.log_le_log (by linarith)
  linarith

def ratioDeriv (u : ℝ) : ℝ := 2 / (1 + 2 * u) + 1 / (1 - u)

def ratioSecond (u : ℝ) : ℝ := -4 / (1 + 2 * u) ^ 2 + 1 / (1 - u) ^ 2

theorem hasDerivAt_ratioDeriv {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt ratioDeriv (ratioSecond u) u := by
  have ha : 1 + 2 * u ≠ 0 := by positivity
  have hb : 1 - u ≠ 0 := by linarith
  convert ((hasDerivAt_const u 2).div
    (((hasDerivAt_id u).const_mul 2).const_add 1) ha).add
      ((hasDerivAt_const u 1).div ((hasDerivAt_id u).const_sub 1) hb) using 1 <;>
    first | rfl | (dsimp only [ratioSecond, id]; ring)

theorem ratioSecond_nonpos {u : ℝ} (hu0 : 0 ≤ u) (huq : u ≤ 1 / 4) :
    ratioSecond u ≤ 0 := by
  have ha : 0 < 1 + 2 * u := by positivity
  have hb : 0 < 1 - u := by linarith
  have hden : (1 + 2 * u) ^ 2 ≤ 4 * (1 - u) ^ 2 := by nlinarith
  unfold ratioSecond
  have h : 1 / (1 - u) ^ 2 ≤ 4 / (1 + 2 * u) ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hb) (sq_pos_of_pos ha)).mpr
    nlinarith
  rw [neg_div]
  linarith

theorem ratioSecond_nonneg {u : ℝ} (huq : 1 / 4 ≤ u) (hu1 : u < 1) :
    0 ≤ ratioSecond u := by
  have ha : 0 < 1 + 2 * u := by linarith
  have hb : 0 < 1 - u := by linarith
  have hden : 4 * (1 - u) ^ 2 ≤ (1 + 2 * u) ^ 2 := by nlinarith
  have h : 4 / (1 + 2 * u) ^ 2 ≤ 1 / (1 - u) ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos ha) (sq_pos_of_pos hb)).mpr
    nlinarith
  unfold ratioSecond
  rw [neg_div]
  linarith

/-- The derivative-discriminator used for the low-collision tangent line. -/
def tangentDiscriminator (u : ℝ) : ℝ := logRatio u - 4 * u * Real.log 2

theorem hasDerivAt_tangentDiscriminator {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt tangentDiscriminator (ratioDeriv u - 4 * Real.log 2) u := by
  convert (hasDerivAt_logRatio hu0 hu1).sub
    (((hasDerivAt_id u).const_mul 4).mul_const (Real.log 2)) using 1 <;>
    first | rfl | (unfold ratioDeriv; ring)

theorem tangentDiscriminator_zero : tangentDiscriminator 0 = 0 := by
  simp [tangentDiscriminator, logRatio]

theorem tangentDiscriminator_quarter : tangentDiscriminator (1 / 4) = 0 := by
  have hlog : Real.log (3 / 2 : ℝ) - Real.log (3 / 4 : ℝ) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  norm_num [tangentDiscriminator, logRatio]
  linarith

theorem tangentDiscriminator_reflection (u : ℝ) (hu0 : 0 ≤ u) (huh : u ≤ 1 / 2) :
    tangentDiscriminator (1 / 2 - u) = -tangentDiscriminator u := by
  have ha : 1 + 2 * u ≠ 0 := by positivity
  have hb : 1 - u ≠ 0 := by linarith
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hA : 1 + 2 * (1 / 2 - u) = 2 * (1 - u) := by ring
  have hB : 1 - (1 / 2 - u) = (1 + 2 * u) / 2 := by ring
  unfold tangentDiscriminator logRatio
  rw [hA, hB, Real.log_mul htwo hb, Real.log_div ha htwo]
  ring

theorem tangentDiscriminator_concave :
    ConcaveOn ℝ (Icc (0 : ℝ) (1 / 4)) tangentDiscriminator := by
  have hcont : ContinuousOn tangentDiscriminator (Icc (0 : ℝ) (1 / 4)) := by
    intro u hu
    exact (hasDerivAt_tangentDiscriminator hu.1 (by linarith [hu.2])).continuousAt.continuousWithinAt
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 (1 / 4)) hcont
    (f' := fun u => ratioDeriv u - 4 * Real.log 2) (f'' := ratioSecond)
  · intro u hu
    rw [interior_Icc] at hu
    exact (hasDerivAt_tangentDiscriminator hu.1.le (by linarith [hu.2])).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact ((hasDerivAt_ratioDeriv hu.1.le (by linarith [hu.2])).sub_const
      (4 * Real.log 2)).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact ratioSecond_nonpos hu.1.le hu.2.le

theorem tangentDiscriminator_nonneg {u : ℝ} (hu0 : 0 ≤ u) (huq : u ≤ 1 / 4) :
    0 ≤ tangentDiscriminator u := by
  have h := tangentDiscriminator_concave.2
    (show (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) by constructor <;> norm_num)
    (show (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) by constructor <;> norm_num)
    (show 0 ≤ 1 - 4 * u by linarith) (show 0 ≤ 4 * u by positivity)
    (show (1 - 4 * u) + 4 * u = 1 by ring)
  have hm : (1 - 4 * u) • (0 : ℝ) + (4 * u) • (1 / 4 : ℝ) = u := by
    simp only [smul_eq_mul]
    ring
  rw [hm, tangentDiscriminator_zero, tangentDiscriminator_quarter] at h
  simpa only [smul_zero, zero_add] using h

theorem tangentDiscriminator_nonpos {u : ℝ} (huq : 1 / 4 ≤ u) (huh : u ≤ 1 / 2) :
    tangentDiscriminator u ≤ 0 := by
  have h := tangentDiscriminator_nonneg (u := 1 / 2 - u) (by linarith) (by linarith)
  rw [tangentDiscriminator_reflection u (by linarith) huh] at h
  linarith

theorem hasDerivAt_rootEntropy {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt rootEntropy (-(2 / 3 : ℝ) * logRatio u) u := by
  have ha : heavy u ≠ 0 := by unfold heavy; positivity
  have hb : light u ≠ 0 := ne_of_gt (by unfold light; linarith)
  have hd :
      HasDerivAt rootEntropy
        ((-Real.log (heavy u) - 1) * (2 / 3) +
          2 * ((-Real.log (light u) - 1) * (-1 / 3))) u := by
    convert ((Real.hasDerivAt_negMulLog ha).comp u
      ((((hasDerivAt_id u).const_mul 2).const_add 1).div_const 3)).add
      (((Real.hasDerivAt_negMulLog hb).comp u
        (((hasDerivAt_id u).const_sub 1).div_const 3)).const_mul 2) using 1 <;>
      first | rfl | ring
  have hlh : Real.log (heavy u) = Real.log (1 + 2 * u) - Real.log 3 := by
    rw [heavy, Real.log_div (by positivity) (by norm_num)]
  have hll : Real.log (light u) = Real.log (1 - u) - Real.log 3 := by
    rw [light, Real.log_div (by linarith) (by norm_num)]
  convert hd using 1
  rw [hlh, hll, logRatio]
  ring

theorem rootEntropy_antitone : AntitoneOn rootEntropy (Icc (0 : ℝ) 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    continuous_rootEntropy.continuousOn
    (f' := fun u => -(2 / 3 : ℝ) * logRatio u)
  · intro u hu
    rw [interior_Icc] at hu
    exact (hasDerivAt_rootEntropy hu.1.le hu.2).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    have := logRatio_nonneg hu.1.le hu.2
    nlinarith

theorem f_antitone : AntitoneOn f (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  apply rootEntropy_antitone
  · exact ⟨Real.sqrt_nonneg x, (Real.sqrt_le_one).mpr hx.2⟩
  · exact ⟨Real.sqrt_nonneg y, (Real.sqrt_le_one).mpr hy.2⟩
  · exact Real.sqrt_le_sqrt hxy

theorem hasDerivAt_f {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasDerivAt f (-logRatio (Real.sqrt k) / (3 * Real.sqrt k)) k := by
  have hu0 := (Real.sqrt_pos.mpr hk0)
  have hu1 : Real.sqrt k < 1 :=
    (Real.sqrt_lt' (by norm_num : 0 < (1 : ℝ))).mpr (by simpa using hk1)
  convert (hasDerivAt_rootEntropy hu0.le hu1).comp k
    (Real.hasDerivAt_sqrt hk0.ne') using 1 <;> first | rfl | ring

theorem f_one : f 1 = 0 := by
  norm_num [f, rootEntropy, heavy, light, Real.negMulLog]

theorem rootEntropy_zero : rootEntropy 0 = Real.log 3 := by
  have hlog : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  norm_num [rootEntropy, heavy, light, Real.negMulLog]
  rw [hlog]
  ring

theorem rootEntropy_half : rootEntropy (1 / 2) =
    Real.log 3 - (1 / 3 : ℝ) * Real.log 2 := by
  have hlogh : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlogl : Real.log (1 / 6 : ℝ) = -Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      convert Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0) using 1
      norm_num
    rw [h6]
    ring
  norm_num [rootEntropy, heavy, light, Real.negMulLog]
  rw [hlogh, hlogl]
  ring

theorem f_quarter : f (1 / 4) = line (1 / 4) := by
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
    norm_num
  rw [f, hs, rootEntropy_half]
  unfold line envelopeSlope
  ring

theorem logRatio_half : logRatio (1 / 2) = 2 * Real.log 2 := by
  have hl : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  norm_num [logRatio]
  rw [hl]
  ring

theorem hasDerivAt_f_quarter : HasDerivAt f (-envelopeSlope) (1 / 4) := by
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
    norm_num
  convert hasDerivAt_f (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) using 1
  rw [hs, logRatio_half]
  unfold envelopeSlope
  ring

def curvatureNumerator (u : ℝ) : ℝ := u * ratioDeriv u - logRatio u

theorem hasDerivAt_curvatureNumerator {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt curvatureNumerator (u * ratioSecond u) u := by
  convert ((hasDerivAt_id u).mul (hasDerivAt_ratioDeriv hu0 hu1)).sub
    (hasDerivAt_logRatio hu0 hu1) using 1 <;>
    first | rfl | (dsimp only [curvatureNumerator, ratioDeriv, id]; ring)

theorem curvatureNumerator_half_pos : 0 < curvatureNumerator (1 / 2) := by
  have hlog : Real.log 2 < (3 / 4 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  unfold curvatureNumerator
  rw [logRatio_half]
  norm_num [ratioDeriv]
  linarith

theorem curvatureNumerator_nonneg {u : ℝ} (huh : 1 / 2 ≤ u) (hu1 : u < 1) :
    0 ≤ curvatureNumerator u := by
  have hm : MonotoneOn curvatureNumerator (Icc (1 / 2 : ℝ) u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (1 / 2) u)
      (f' := fun v => v * ratioSecond v)
    · intro v hv
      exact (hasDerivAt_curvatureNumerator (by linarith [hv.1])
        (by linarith [hv.2])).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      exact (hasDerivAt_curvatureNumerator (by linarith [hv.1])
        (by linarith [hv.2])).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      exact mul_nonneg (by linarith [hv.1])
        (ratioSecond_nonneg (by linarith [hv.1]) (by linarith [hv.2]))
  exact curvatureNumerator_half_pos.le.trans
    (hm ⟨le_rfl, huh⟩ ⟨huh, le_rfl⟩ huh)

def rootSlope (u : ℝ) : ℝ := -logRatio u / (3 * u)

theorem hasDerivAt_rootSlope {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt rootSlope (-curvatureNumerator u / (3 * u ^ 2)) u := by
  have ha : 1 + 2 * u ≠ 0 := by positivity
  have hb : 1 - u ≠ 0 := by linarith
  convert ((hasDerivAt_logRatio hu0.le hu1).neg).div
    ((hasDerivAt_id u).const_mul 3)
      (by simpa only [id] using mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hu0.ne') using 1 <;>
    first | rfl |
      (dsimp only [rootSlope, curvatureNumerator, ratioDeriv, id, Pi.neg_apply]
       field_simp [hu0.ne', ha, hb]; ring)

theorem rootSlope_antitone : AntitoneOn rootSlope (Ico (1 / 2 : ℝ) 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico (1 / 2) 1)
    (f' := fun u => -curvatureNumerator u / (3 * u ^ 2))
  · intro u hu
    exact (hasDerivAt_rootSlope (by linarith [hu.1]) hu.2).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ico] at hu
    exact (hasDerivAt_rootSlope (by linarith [hu.1]) hu.2).hasDerivWithinAt
  · intro u hu
    rw [interior_Ico] at hu
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (curvatureNumerator_nonneg hu.1.le hu.2)) (by positivity)

theorem rootSlope_half : rootSlope (1 / 2) = -envelopeSlope := by
  rw [rootSlope, logRatio_half]
  unfold envelopeSlope
  ring

def barfSlope (k : ℝ) : ℝ :=
  if k ≤ 1 / 4 then -envelopeSlope else rootSlope (Real.sqrt k)

theorem barfSlope_antitone : AntitoneOn barfSlope (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  by_cases hyq : y ≤ 1 / 4
  · rw [barfSlope, ite_eq_left hyq, barfSlope, ite_eq_left (hxy.trans hyq)]
  · have hsyh : 1 / 2 ≤ Real.sqrt y := by
      apply (Real.le_sqrt' (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      nlinarith
    have hsy1 : Real.sqrt y < 1 := by
      apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
      simpa using hy.2
    rw [barfSlope, ite_eq_right hyq]
    by_cases hxq : x ≤ 1 / 4
    · rw [barfSlope, ite_eq_left hxq]
      simpa only [rootSlope_half] using
        rootSlope_antitone (by constructor <;> norm_num) ⟨hsyh, hsy1⟩ hsyh
    · have hsxh : 1 / 2 ≤ Real.sqrt x := by
        apply (Real.le_sqrt' (by norm_num : (0 : ℝ) < 1 / 2)).mpr
        nlinarith
      have hsx1 : Real.sqrt x < 1 := by
        apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
        simpa using hx.2
      rw [barfSlope, ite_eq_right hxq]
      exact rootSlope_antitone ⟨hsxh, hsx1⟩ ⟨hsyh, hsy1⟩ (Real.sqrt_le_sqrt hxy)

theorem hasDerivAt_line (k : ℝ) : HasDerivAt line (-envelopeSlope) k := by
  convert ((hasDerivAt_id k).const_mul envelopeSlope).const_sub (Real.log 3) using 1 <;>
    first | rfl | ring

theorem continuous_barf : Continuous barf := by
  have hline : Continuous line := by unfold line; fun_prop
  exact hline.if_le continuous_f continuous_id continuous_const (fun k hk => by
    change k = 1 / 4 at hk
    rw [hk]
    exact f_quarter.symm)

theorem line_antitone : Antitone line := by
  intro x y hxy
  unfold line
  have hc : 0 ≤ envelopeSlope := by
    unfold envelopeSlope
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  nlinarith

def tangentGap (u : ℝ) : ℝ :=
  Real.log 3 - rootEntropy u - envelopeSlope * u ^ 2

theorem hasDerivAt_tangentGap {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt tangentGap ((2 / 3 : ℝ) * tangentDiscriminator u) u := by
  convert ((hasDerivAt_rootEntropy hu0 hu1).const_sub (Real.log 3)).sub
    ((hasDerivAt_pow 2 u).const_mul envelopeSlope) using 1
  all_goals first | rfl | (unfold tangentDiscriminator envelopeSlope; ring)

theorem tangentGap_zero : tangentGap 0 = 0 := by
  simp [tangentGap, rootEntropy_zero]

theorem tangentGap_half : tangentGap (1 / 2) = 0 := by
  rw [tangentGap, rootEntropy_half]
  unfold envelopeSlope
  ring

theorem tangentGap_nonneg {u : ℝ} (hu0 : 0 ≤ u) (huh : u ≤ 1 / 2) :
    0 ≤ tangentGap u := by
  by_cases huq : u ≤ 1 / 4
  · have hm : MonotoneOn tangentGap (Icc (0 : ℝ) (1 / 4)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 4))
        (f' := fun u => (2 / 3 : ℝ) * tangentDiscriminator u)
      · intro v hv
        exact (hasDerivAt_tangentGap hv.1 (by linarith [hv.2])).continuousAt.continuousWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        exact (hasDerivAt_tangentGap hv.1.le (by linarith [hv.2])).hasDerivWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        exact mul_nonneg (by norm_num) (tangentDiscriminator_nonneg hv.1.le hv.2.le)
    have h := hm (by constructor <;> norm_num) ⟨hu0, huq⟩ hu0
    rw [tangentGap_zero] at h
    exact h
  · have hm : AntitoneOn tangentGap (Icc (1 / 4 : ℝ) (1 / 2)) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (1 / 4) (1 / 2))
        (f' := fun u => (2 / 3 : ℝ) * tangentDiscriminator u)
      · intro v hv
        exact (hasDerivAt_tangentGap (by linarith [hv.1])
          (by linarith [hv.2])).continuousAt.continuousWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        exact (hasDerivAt_tangentGap (by linarith [hv.1])
          (by linarith [hv.2])).hasDerivWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (tangentDiscriminator_nonpos hv.1.le hv.2.le)
    have h := hm ⟨(lt_of_not_ge huq).le, huh⟩ (by constructor <;> norm_num) huh
    rw [tangentGap_half] at h
    exact h

/-- The low-collision majorant is proved from the explicit scalar functions. -/
theorem lowCollisionMajorant : LowCollisionMajorant := by
  intro k hk
  have hu : Real.sqrt k ≤ 1 / 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    nlinarith [hk.2]
  have hg := tangentGap_nonneg (Real.sqrt_nonneg k) hu
  rw [tangentGap, Real.sq_sqrt hk.1] at hg
  unfold f line
  linarith

theorem barf_low {k : ℝ} (hk : k ≤ 1 / 4) : barf k = line k := by
  exact ite_eq_left hk

theorem barf_high {k : ℝ} (hk : 1 / 4 < k) : barf k = f k := by
  exact ite_eq_right hk.not_ge

theorem barf_one : barf 1 = 0 := by
  rw [barf_high (by norm_num), f_one]

theorem barf_antitone : AntitoneOn barf (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  by_cases hyq : y ≤ 1 / 4
  · rw [barf_low hyq, barf_low (hxy.trans hyq)]
    exact line_antitone hxy
  · have hyq' : 1 / 4 < y := lt_of_not_ge hyq
    rw [barf_high hyq']
    by_cases hxq : x ≤ 1 / 4
    · rw [barf_low hxq]
      exact (f_antitone (by constructor <;> norm_num) hy hyq'.le).trans
        (f_quarter.trans_le (line_antitone hxq))
    · rw [barf_high (lt_of_not_ge hxq)]
      exact f_antitone hx hy hxy

theorem barf_zero : barf 0 = Real.log 3 := by
  rw [barf_low (by norm_num)]
  simp [line]

theorem barf_mem_entropy_range {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    barf k ∈ Icc (0 : ℝ) (Real.log 3) := by
  constructor
  · simpa [barf_one] using barf_antitone hk (by constructor <;> norm_num) hk.2
  · simpa [barf_zero] using barf_antitone (by constructor <;> norm_num) hk hk.1

theorem hasDerivAt_barf_quarter : HasDerivAt barf (-envelopeSlope) (1 / 4) := by
  have hl : HasDerivWithinAt barf (-envelopeSlope) (Iic (1 / 4)) (1 / 4) := by
    apply (hasDerivAt_line (1 / 4)).hasDerivWithinAt.congr
    · intro k hk
      exact barf_low hk
    · exact barf_low le_rfl
  have hr : HasDerivWithinAt barf (-envelopeSlope) (Ici (1 / 4)) (1 / 4) := by
    apply hasDerivAt_f_quarter.hasDerivWithinAt.congr
    · intro k hk
      change 1 / 4 ≤ k at hk
      rcases eq_or_lt_of_le hk with hkeq | hkl
      · rw [← hkeq, barf_low le_rfl, f_quarter]
      · exact barf_high hkl
    · rw [barf_low le_rfl, f_quarter]
  have h := hl.union hr
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using h

theorem hasDerivAt_barf {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasDerivAt barf (barfSlope k) k := by
  by_cases hkq : k ≤ 1 / 4
  · rw [barfSlope, ite_eq_left hkq]
    rcases eq_or_lt_of_le hkq with hkeq | hkl
    · rw [hkeq]
      exact hasDerivAt_barf_quarter
    · apply (hasDerivAt_line k).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hkl] with v hv
      exact barf_low hv.le
  · rw [barfSlope, ite_eq_right hkq]
    apply (hasDerivAt_f hk0 hk1).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (lt_of_not_ge hkq)] with v hv
    exact barf_high hv

theorem barf_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) barf := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) continuous_barf.continuousOn
  · intro k hk
    rw [interior_Icc] at hk
    exact (hasDerivAt_barf hk.1 hk.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_barf hx.1 hx.2).deriv, (hasDerivAt_barf hy.1 hy.2).deriv]
    exact barfSlope_antitone hx hy hxy

theorem g_zero : g 0 = 0 := by
  simp [g, barf_one]

theorem exp_neg_mem_unit {T : ℝ} (hT : 0 ≤ T) :
    Real.exp (-T) ∈ Icc (0 : ℝ) 1 := by
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT)⟩

/-- Structural logarithmic concavity. The exact envelope properties are premises. -/
theorem g_concave_of_barf
    (hc : ConcaveOn ℝ (Icc (0 : ℝ) 1) barf)
    (ha : AntitoneOn barf (Icc (0 : ℝ) 1)) : ConcaveOn ℝ (Ici (0 : ℝ)) g := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha' hb' hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hmix : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha' hx) (mul_nonneg hb' hy)
  have he : Real.exp (-(a * x + b * y)) ≤
      a * Real.exp (-x) + b * Real.exp (-y) := by
    simpa only [neg_add, mul_neg, smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha' hb' hab
  have hsum : a * Real.exp (-x) + b * Real.exp (-y) ∈ Icc (0 : ℝ) 1 := by
    have hex := exp_neg_mem_unit hx
    have hey := exp_neg_mem_unit hy
    constructor
    · positivity
    · nlinarith [mul_nonneg ha' (sub_nonneg.mpr hex.2),
        mul_nonneg hb' (sub_nonneg.mpr hey.2)]
  exact (hc.2 (exp_neg_mem_unit hx) (exp_neg_mem_unit hy) ha' hb' hab).trans
    (ha (exp_neg_mem_unit hmix) hsum he)

/-- Structural logarithmic monotonicity, with the exact envelope premise exposed. -/
theorem g_monotone_of_barf (ha : AntitoneOn barf (Icc (0 : ℝ) 1)) :
    MonotoneOn g (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  apply ha (exp_neg_mem_unit hy) (exp_neg_mem_unit hx)
  exact Real.exp_le_exp.mpr (neg_le_neg hxy)

theorem g_monotone : MonotoneOn g (Ici (0 : ℝ)) :=
  g_monotone_of_barf barf_antitone

theorem g_concave : ConcaveOn ℝ (Ici (0 : ℝ)) g :=
  g_concave_of_barf barf_concave barf_antitone

theorem continuous_g : Continuous g :=
  continuous_barf.comp (Real.continuous_exp.comp continuous_neg)

theorem g_mem_entropy_range {T : ℝ} (hT : 0 ≤ T) :
    g T ∈ Icc (0 : ℝ) (Real.log 3) :=
  barf_mem_entropy_range (exp_neg_mem_unit hT)

theorem g_tendsto_atTop : Tendsto g atTop (𝓝 (Real.log 3)) := by
  have h := (continuous_barf.continuousAt (x := 0)).tendsto.comp
    Real.tendsto_exp_neg_atTop_nhds_zero
  change Tendsto (fun x : ℝ => barf (Real.exp (-x))) atTop (𝓝 (Real.log 3))
  simpa only [Function.comp_def, barf_zero] using h

theorem f_le_barf {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) : f k ≤ barf k := by
  by_cases hkq : k ≤ 1 / 4
  · rw [barf_low hkq]
    exact lowCollisionMajorant k ⟨hk.1, hkq⟩
  · rw [barf_high (lt_of_not_ge hkq)]

/-- Conditional finite-simplex adapter; the exact maximum is proved below. -/
theorem entropy_le_barf_of_simplexMaximum (hmax : SimplexMaximum)
    {p : Fin 3 → ℝ} (hp : IsProbability p) : entropy p ≤ barf (collision p) :=
  (hmax p hp).trans (f_le_barf (collision_mem_unit hp))


def oneHeavy (u : ℝ) : Fin 3 → ℝ := ![heavy u, light u, light u]

theorem oneHeavy_isProbability {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsProbability (oneHeavy u) := by
  constructor
  · intro i
    fin_cases i <;> simp [oneHeavy, heavy, light] <;> linarith
  · rw [sum_three]
    change heavy u + light u + light u = 1
    have := heavy_light_mass u
    linarith

theorem collision_oneHeavy (u : ℝ) : collision (oneHeavy u) = u ^ 2 := by
  unfold collision
  rw [sum_three]
  change (3 * (heavy u ^ 2 + light u ^ 2 + light u ^ 2) - 1) / 2 = u ^ 2
  convert heavy_light_collision u using 1
  ring

theorem entropy_oneHeavy (u : ℝ) : entropy (oneHeavy u) = rootEntropy u := by
  unfold entropy
  rw [sum_three]
  change Real.negMulLog (heavy u) + Real.negMulLog (light u) + Real.negMulLog (light u) = _
  unfold rootEntropy
  ring

private theorem three_zeros_and_tangent
    {R R' R'' R''' : ℝ → ℝ} {l b r : ℝ}
    (hlb : l < b) (hbr : b < r)
    (h0 : R l = 0) (h1 : R b = 0) (h2 : R r = 0)
    (ht : R' b = 0)
    (hd : ∀ z ∈ Icc l r, HasDerivAt R (R' z) z)
    (hd' : ∀ z ∈ Icc l r, HasDerivAt R' (R'' z) z)
    (hd'' : ∀ z ∈ Icc l r, HasDerivAt R'' (R''' z) z) :
    ∃ z ∈ Ioo l r, R''' z = 0 := by
  have hcont : ContinuousOn R (Icc l r) :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn R' (Icc l r) :=
    fun z hz => (hd' z hz).continuousAt.continuousWithinAt
  have hcont'' : ContinuousOn R'' (Icc l r) :=
    fun z hz => (hd'' z hz).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero hlb
    (hcont.mono (Icc_subset_Icc_right hbr.le)) (h0.trans h1.symm)
    (fun z hz => hd z ⟨hz.1.le, (hz.2.trans hbr).le⟩)
  obtain ⟨y, hy, hy0⟩ := exists_hasDerivAt_eq_zero hbr
    (hcont.mono (Icc_subset_Icc_left hlb.le)) (h1.trans h2.symm)
    (fun z hz => hd z ⟨(hlb.trans hz.1).le, hz.2.le⟩)
  obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero hx.2
    (hcont'.mono (Icc_subset_Icc hx.1.le hbr.le)) (hx0.trans ht.symm)
    (fun z hz => hd' z ⟨(hx.1.trans hz.1).le, (hz.2.trans hbr).le⟩)
  obtain ⟨t, ht', ht0⟩ := exists_hasDerivAt_eq_zero hy.1
    (hcont'.mono (Icc_subset_Icc hlb.le hy.2.le)) (ht.trans hy0.symm)
    (fun z hz => hd' z ⟨(hlb.trans hz.1).le, (hz.2.trans hy.2).le⟩)
  obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero (hs.2.trans ht'.1)
    (hcont''.mono (Icc_subset_Icc (hx.1.trans hs.1).le (ht'.2.trans hy.2).le))
    (hs0.trans ht0.symm)
    (fun z hz => hd'' z ⟨(hx.1.trans (hs.1.trans hz.1)).le,
      (hz.2.trans (ht'.2.trans hy.2)).le⟩)
  exact ⟨z, ⟨hx.1.trans (hs.1.trans hz.1), hz.2.trans (ht'.2.trans hy.2)⟩, hz0⟩

private theorem three_zeros_and_left_tangent
    {R R' R'' R''' : ℝ → ℝ} {l b r : ℝ}
    (hlb : l < b) (hbr : b < r)
    (h0 : R l = 0) (h1 : R b = 0) (h2 : R r = 0)
    (ht : R' l = 0)
    (hd : ∀ z ∈ Icc l r, HasDerivAt R (R' z) z)
    (hd' : ∀ z ∈ Icc l r, HasDerivAt R' (R'' z) z)
    (hd'' : ∀ z ∈ Icc l r, HasDerivAt R'' (R''' z) z) :
    ∃ z ∈ Ioo l r, R''' z = 0 := by
  have hcont : ContinuousOn R (Icc l r) :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn R' (Icc l r) :=
    fun z hz => (hd' z hz).continuousAt.continuousWithinAt
  have hcont'' : ContinuousOn R'' (Icc l r) :=
    fun z hz => (hd'' z hz).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero hlb
    (hcont.mono (Icc_subset_Icc_right hbr.le)) (h0.trans h1.symm)
    (fun z hz => hd z ⟨hz.1.le, (hz.2.trans hbr).le⟩)
  obtain ⟨y, hy, hy0⟩ := exists_hasDerivAt_eq_zero hbr
    (hcont.mono (Icc_subset_Icc_left hlb.le)) (h1.trans h2.symm)
    (fun z hz => hd z ⟨(hlb.trans hz.1).le, hz.2.le⟩)
  obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero hx.1
    (hcont'.mono (Icc_subset_Icc le_rfl (hx.2.trans hbr).le)) (ht.trans hx0.symm)
    (fun z hz => hd' z ⟨hz.1.le, (hz.2.trans (hx.2.trans hbr)).le⟩)
  obtain ⟨t, ht', ht0⟩ := exists_hasDerivAt_eq_zero (hx.2.trans hy.1)
    (hcont'.mono (Icc_subset_Icc hx.1.le hy.2.le)) (hx0.trans hy0.symm)
    (fun z hz => hd' z ⟨(hx.1.trans hz.1).le, (hz.2.trans hy.2).le⟩)
  obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero (hs.2.trans ht'.1)
    (hcont''.mono (Icc_subset_Icc hs.1.le (ht'.2.trans hy.2).le))
    (hs0.trans ht0.symm)
    (fun z hz => hd'' z ⟨(hs.1.trans hz.1).le,
      (hz.2.trans (ht'.2.trans hy.2)).le⟩)
  exact ⟨z, ⟨hs.1.trans hz.1, hz.2.trans (ht'.2.trans hy.2)⟩, hz0⟩

def quadratic (A B C x : ℝ) : ℝ := A * x ^ 2 + B * x + C

def hermiteResidual (A B C c a b x : ℝ) : ℝ :=
  Real.negMulLog x - quadratic A B C x - c * ((x - b) ^ 2 * (x - a))

def hermiteResidual₁ (A B c a b x : ℝ) : ℝ :=
  (-Real.log x - 1) - (2 * A * x + B) -
    c * (2 * (x - b) * (x - a) + (x - b) ^ 2)

def hermiteResidual₂ (A c a b x : ℝ) : ℝ :=
  -1 / x - 2 * A - c * (6 * x - 2 * a - 4 * b)

def hermiteResidual₃ (c x : ℝ) : ℝ := 1 / x ^ 2 - 6 * c

theorem hasDerivAt_hermiteResidual (A B C c a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (hermiteResidual A B C c a b)
      (hermiteResidual₁ A B c a b x) x := by
  have hq := (((hasDerivAt_pow 2 x).const_mul A).add
    ((hasDerivAt_id x).const_mul B)).add_const C
  have hp := ((((hasDerivAt_id x).sub_const b).pow 2).mul
    ((hasDerivAt_id x).sub_const a)).const_mul c
  convert ((Real.hasDerivAt_negMulLog hx.ne').sub hq).sub hp using 1 <;>
    first | rfl |
      (dsimp only [hermiteResidual, hermiteResidual₁, quadratic, id, Pi.pow_apply]; ring)

theorem hasDerivAt_hermiteResidual₁ (A B c a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (hermiteResidual₁ A B c a b)
      (hermiteResidual₂ A c a b x) x := by
  have hh := (Real.hasDerivAt_log hx.ne').neg.sub_const 1
  have hq := ((hasDerivAt_id x).const_mul (2 * A)).add_const B
  have hp := (((((hasDerivAt_id x).sub_const b).const_mul 2).mul
    ((hasDerivAt_id x).sub_const a)).add
    (((hasDerivAt_id x).sub_const b).pow 2)).const_mul c
  convert (hh.sub hq).sub hp using 1 <;>
    first | rfl | (dsimp only [hermiteResidual₁, hermiteResidual₂, id, Pi.neg_apply]; ring)

theorem hasDerivAt_hermiteResidual₂ (A c a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (hermiteResidual₂ A c a b) (hermiteResidual₃ c x) x := by
  have hh := ((hasDerivAt_inv hx.ne').neg).sub_const (2 * A)
  have hp := ((((hasDerivAt_id x).const_mul 6).sub_const (2 * a)).sub_const
    (4 * b)).const_mul c
  convert hh.sub hp using 1 <;>
    first |
      (funext v; dsimp only [hermiteResidual₂, Pi.sub_apply, Pi.neg_apply, id]; ring) |
      (simp only [hermiteResidual₃, one_div]; ring)

theorem negMulLog_le_quadratic_positive
    {A B C a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hqa : quadratic A B C a = Real.negMulLog a)
    (hqb : quadratic A B C b = Real.negMulLog b)
    (hqt : 2 * A * b + B = -Real.log b - 1)
    (hx : 0 < x) (hxa : x ≤ a) :
    Real.negMulLog x ≤ quadratic A B C x := by
  by_cases hxb : x = b
  · rw [hxb, hqb]
  by_cases hxa' : x = a
  · rw [hxa', hqa]
  have hxa'' : x < a := lt_of_le_of_ne hxa hxa'
  let c : ℝ := (Real.negMulLog x - quadratic A B C x) /
    ((x - b) ^ 2 * (x - a))
  have hxnode : hermiteResidual A B C c a b x = 0 := by
    unfold hermiteResidual c
    field_simp [sub_ne_zero.mpr hxb, sub_ne_zero.mpr hxa']
    ring
  have hbnode : hermiteResidual A B C c a b b = 0 := by
    simp [hermiteResidual, hqb]
  have hanode : hermiteResidual A B C c a b a = 0 := by
    simp [hermiteResidual, hqa]
  have hbtan : hermiteResidual₁ A B c a b b = 0 := by
    simp [hermiteResidual₁, hqt]
  have hzero : ∃ z ∈ Ioo (min x b) a, hermiteResidual₃ c z = 0 := by
    rcases lt_or_gt_of_ne hxb with hxb' | hbx'
    · rw [min_eq_left hxb'.le]
      exact three_zeros_and_tangent hxb' hba hxnode hbnode hanode hbtan
        (fun z hz => hasDerivAt_hermiteResidual A B C c a b z (hx.trans_le hz.1))
        (fun z hz => hasDerivAt_hermiteResidual₁ A B c a b z (hx.trans_le hz.1))
        (fun z hz => hasDerivAt_hermiteResidual₂ A c a b z (hx.trans_le hz.1))
    · rw [min_eq_right hbx'.le]
      exact three_zeros_and_left_tangent hbx' hxa'' hbnode hxnode hanode hbtan
        (fun z hz => hasDerivAt_hermiteResidual A B C c a b z (hb.trans_le hz.1))
        (fun z hz => hasDerivAt_hermiteResidual₁ A B c a b z (hb.trans_le hz.1))
        (fun z hz => hasDerivAt_hermiteResidual₂ A c a b z (hb.trans_le hz.1))
  obtain ⟨z, hz, hz0⟩ := hzero
  have hzpos : 0 < z := (lt_min hx hb).trans hz.1
  have hcpos : 0 < c := by
    unfold hermiteResidual₃ at hz0
    have h : 0 < 1 / z ^ 2 := div_pos zero_lt_one (sq_pos_of_pos hzpos)
    linarith
  have hprod : (x - b) ^ 2 * (x - a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hxa)
  have hcle := mul_nonpos_of_nonneg_of_nonpos hcpos.le hprod
  unfold hermiteResidual at hxnode
  linarith

theorem negMulLog_le_quadratic
    {A B C a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hqa : quadratic A B C a = Real.negMulLog a)
    (hqb : quadratic A B C b = Real.negMulLog b)
    (hqt : 2 * A * b + B = -Real.log b - 1)
    (hx : 0 ≤ x) (hxa : x ≤ a) :
    Real.negMulLog x ≤ quadratic A B C x := by
  have ha : 0 < a := hb.trans hba
  have hxcl : x ∈ closure (Ioc (0 : ℝ) a) := by
    rw [closure_Ioc ha.ne]
    exact ⟨hx, hxa⟩
  exact le_on_closure
    (fun t (ht : t ∈ Ioc (0 : ℝ) a) => negMulLog_le_quadratic_positive hb hba hqa hqb hqt ht.1 ht.2)
    Real.continuous_negMulLog.continuousOn
    (show Continuous (quadratic A B C) by unfold quadratic; fun_prop).continuousOn hxcl

def hermiteA (a b : ℝ) : ℝ :=
  (Real.negMulLog a - Real.negMulLog b - (-Real.log b - 1) * (a - b)) /
    (a - b) ^ 2

def hermiteB (a b : ℝ) : ℝ := -Real.log b - 1 - 2 * hermiteA a b * b

def hermiteC (a b : ℝ) : ℝ :=
  Real.negMulLog b - hermiteA a b * b ^ 2 - hermiteB a b * b

theorem hermite_at_light (a b : ℝ) :
    quadratic (hermiteA a b) (hermiteB a b) (hermiteC a b) b = Real.negMulLog b := by
  unfold quadratic hermiteC
  ring

theorem hermite_tangent (a b : ℝ) :
    2 * hermiteA a b * b + hermiteB a b = -Real.log b - 1 := by
  unfold hermiteB
  ring

theorem hermite_at_heavy {a b : ℝ} (hba : b < a) :
    quadratic (hermiteA a b) (hermiteB a b) (hermiteC a b) a = Real.negMulLog a := by
  unfold quadratic hermiteC hermiteB hermiteA
  field_simp [sub_ne_zero.mpr hba.ne']
  ring

theorem probability_coordinate_le_heavy {p : Fin 3 → ℝ} (hp : IsProbability p)
    (i : Fin 3) : p i ≤ heavy (Real.sqrt (collision p)) := by
  have hk := collision_mem_unit hp
  have hs := Real.sq_sqrt hk.1
  have hmass := hp.2
  rw [sum_three] at hmass
  have hcol : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = (1 + 2 * collision p) / 3 := by
    unfold collision
    rw [sum_three]
    ring
  have hpall : ∀ t x y : ℝ, t + x + y = 1 →
      t ^ 2 + x ^ 2 + y ^ 2 = (1 + 2 * collision p) / 3 →
      t ≤ heavy (Real.sqrt (collision p)) := by
    intro t x y hm hc
    have hmSq : (t + x + y) ^ 2 = 1 := by rw [hm]; norm_num
    have hid : (3 * t - 1) ^ 2 + 3 * (x - y) ^ 2 = 4 * collision p := by
      nlinarith
    have hu := Real.sqrt_nonneg (collision p)
    unfold heavy
    by_contra hcontra
    have hlt : 2 * Real.sqrt (collision p) < 3 * t - 1 := by linarith
    have hprod : 0 < (3 * t - 1 - 2 * Real.sqrt (collision p)) *
        (3 * t - 1 + 2 * Real.sqrt (collision p)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (x - y)]
  fin_cases i
  · exact hpall (p 0) (p 1) (p 2) hmass hcol
  · apply hpall (p 1) (p 0) (p 2) <;> linarith
  · apply hpall (p 2) (p 0) (p 1) <;> linarith

theorem simplexMaximum_interior {p : Fin 3 → ℝ} (hp : IsProbability p)
    (hk0 : 0 < collision p) (hk1 : collision p < 1) :
    entropy p ≤ f (collision p) := by
  let u : ℝ := Real.sqrt (collision p)
  let a : ℝ := heavy u
  let b : ℝ := light u
  have hu0 : 0 < u := Real.sqrt_pos.mpr hk0
  have hu1 : u < 1 := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
    simpa using hk1
  have hb : 0 < b := by unfold b light; linarith
  have hba : b < a := by unfold b a heavy light; linarith
  let A : ℝ := hermiteA a b
  let B : ℝ := hermiteB a b
  let C : ℝ := hermiteC a b
  have hpoint : ∀ i, Real.negMulLog (p i) ≤ quadratic A B C (p i) := by
    intro i
    exact negMulLog_le_quadratic hb hba (hermite_at_heavy hba)
      (hermite_at_light a b) (hermite_tangent a b) (hp.1 i)
      (probability_coordinate_le_heavy hp i)
  have hsum : entropy p ≤ ∑ i, quadratic A B C (p i) :=
    Finset.sum_le_sum (fun i _ => hpoint i)
  have hmass : p 0 + p 1 + p 2 = a + 2 * b := by
    rw [← sum_three, hp.2]
    exact (heavy_light_mass u).symm
  have hmoment : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = a ^ 2 + 2 * b ^ 2 := by
    have hs := Real.sq_sqrt hk0.le
    have hcol := heavy_light_collision u
    change u ^ 2 = collision p at hs
    change (3 * (a ^ 2 + 2 * b ^ 2) - 1) / 2 = u ^ 2 at hcol
    unfold collision at hs
    rw [sum_three] at hs
    nlinarith
  have hquadratic : (∑ i, quadratic A B C (p i)) =
      quadratic A B C a + 2 * quadratic A B C b := by
    rw [sum_three]
    unfold quadratic
    nlinarith [congrArg (fun t => A * t) hmoment, congrArg (fun t => B * t) hmass]
  rw [hquadratic, hermite_at_heavy hba, hermite_at_light] at hsum
  exact hsum

theorem entropy_eq_log_three_of_collision_zero {p : Fin 3 → ℝ}
    (hp : IsProbability p) (hk : collision p = 0) : entropy p = Real.log 3 := by
  have hmass := hp.2
  rw [sum_three] at hmass
  have hcoords : ∀ i, p i ≤ 1 / 3 := by
    intro i
    simpa only [hk, Real.sqrt_zero, heavy, mul_zero, add_zero] using
      probability_coordinate_le_heavy hp i
  have hp0 : p 0 = 1 / 3 := by linarith [hcoords 0, hcoords 1, hcoords 2]
  have hp1 : p 1 = 1 / 3 := by linarith [hcoords 1, hcoords 2]
  have hp2 : p 2 = 1 / 3 := by linarith
  unfold entropy
  rw [sum_three, hp0, hp1, hp2]
  have h := rootEntropy_zero
  norm_num [rootEntropy, heavy, light] at h
  linarith

theorem entropy_eq_zero_of_collision_one {p : Fin 3 → ℝ}
    (hp : IsProbability p) (hk : collision p = 1) : entropy p = 0 := by
  have hmass := hp.2
  rw [sum_three] at hmass
  have hcol : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    unfold collision at hk
    rw [sum_three] at hk
    linarith
  have hcoords : ∀ i : Fin 3, p i = 0 ∨ p i = 1 := by
    intro i
    have hl : p i ≤ 1 := probability_coordinate_le_one hp i
    have hg := hp.1 i
    have hsq0 : p 0 ^ 2 ≤ p 0 := by nlinarith [hp.1 0, probability_coordinate_le_one hp 0]
    have hsq1 : p 1 ^ 2 ≤ p 1 := by nlinarith [hp.1 1, probability_coordinate_le_one hp 1]
    have hsq2 : p 2 ^ 2 ≤ p 2 := by nlinarith [hp.1 2, probability_coordinate_le_one hp 2]
    have hid : p i * (p i - 1) = 0 := by
      fin_cases i
      · change p 0 * (p 0 - 1) = 0
        nlinarith
      · change p 1 * (p 1 - 1) = 0
        nlinarith
      · change p 2 * (p 2 - 1) = 0
        nlinarith
    rcases mul_eq_zero.mp hid with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr (by linarith)
  apply Finset.sum_eq_zero
  intro i _
  rcases hcoords i with hi | hi <;> simp [hi]

theorem simplexMaximum : SimplexMaximum := by
  intro p hp
  have hk := collision_mem_unit hp
  rcases eq_or_lt_of_le hk.1 with hk0 | hk0
  · rw [← hk0, f]
    simp only [Real.sqrt_zero, rootEntropy_zero]
    exact (entropy_eq_log_three_of_collision_zero hp hk0.symm).le
  · rcases eq_or_lt_of_le hk.2 with hk1 | hk1
    · rw [hk1, f_one]
      exact (entropy_eq_zero_of_collision_one hp hk1).le
    · exact simplexMaximum_interior hp hk0 hk1

theorem oneHeavy_attains {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    IsProbability (oneHeavy (Real.sqrt k)) ∧
      collision (oneHeavy (Real.sqrt k)) = k ∧
      entropy (oneHeavy (Real.sqrt k)) = f k := by
  exact ⟨oneHeavy_isProbability (Real.sqrt_nonneg k) (Real.sqrt_le_one.mpr hk.2),
    (collision_oneHeavy _).trans (Real.sq_sqrt hk.1), entropy_oneHeavy _⟩

theorem barf_le_line {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) : barf k ≤ line k := by
  by_cases hkq : k ≤ 1 / 4
  · exact (barf_low hkq).le
  · have hqk : (1 / 4 : ℝ) < k := lt_of_not_ge hkq
    have hs := barf_concave.slope_le_of_hasDerivAt
      (show (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
      hk hqk hasDerivAt_barf_quarter
    rw [slope_def_field, barf_low le_rfl] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr hqk)).mp hs
    unfold line at hm ⊢
    nlinarith

theorem entropy_le_barf {p : Fin 3 → ℝ} (hp : IsProbability p) :
    entropy p ≤ barf (collision p) :=
  entropy_le_barf_of_simplexMaximum simplexMaximum hp

theorem entropy_le_line {p : Fin 3 → ℝ} (hp : IsProbability p) :
    entropy p ≤ line (collision p) :=
  (entropy_le_barf hp).trans (barf_le_line (collision_mem_unit hp))

theorem weighted_entropy_le_barf {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i, IsProbability (p i)) :
    (∑ i, w i * entropy (p i)) ≤ barf (∑ i, w i * collision (p i)) := by
  have hmajorant : (∑ i, w i * entropy (p i)) ≤ ∑ i, w i * barf (collision (p i)) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (entropy_le_barf (hp i)) (hw i))
  have hjensen := barf_concave.le_map_sum
    (t := Finset.univ) (w := w) (p := fun i => collision (p i))
    (fun i _ => hw i) hws (fun i _ => collision_mem_unit (hp i))
  exact hmajorant.trans (by simpa only [smul_eq_mul] using hjensen)

/-- Null conditioning atoms may carry arbitrary vectors; only positive weights need normalization. -/
theorem weighted_entropy_le_barf_of_positive {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i, 0 < w i → IsProbability (p i)) :
    (∑ i, w i * entropy (p i)) ≤ barf (∑ i, w i * collision (p i)) := by
  classical
  let q : ι → Fin 3 → ℝ := fun i => if 0 < w i then p i else oneHeavy 0
  have hq : ∀ i, IsProbability (q i) := by
    intro i
    by_cases hi : 0 < w i
    · simpa only [q, ite_eq_left hi] using hp i hi
    · simpa only [q, ite_eq_right hi] using
        oneHeavy_isProbability (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
  have he : (∑ i, w i * entropy (q i)) = ∑ i, w i * entropy (p i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < w i
    · simp only [q, ite_eq_left hi]
    · have hw0 : w i = 0 := le_antisymm (le_of_not_gt hi) (hw i)
      simp only [hw0, zero_mul]
  have hc : (∑ i, w i * collision (q i)) = ∑ i, w i * collision (p i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < w i
    · simp only [q, ite_eq_left hi]
    · have hw0 : w i = 0 := le_antisymm (le_of_not_gt hi) (hw i)
      simp only [hw0, zero_mul]
  have h := weighted_entropy_le_barf w q hw hws hq
  rw [he, hc] at h
  exact h

/-- Global linear entropy majorant under actual finite conditional weights. -/
theorem weighted_entropy_le_line_of_positive {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i, 0 < w i → IsProbability (p i)) :
    (∑ i, w i * entropy (p i)) ≤ line (∑ i, w i * collision (p i)) := by
  have hmajorant : (∑ i, w i * entropy (p i)) ≤ ∑ i, w i * line (collision (p i)) := by
    apply Finset.sum_le_sum
    intro i _
    rcases eq_or_lt_of_le (hw i) with hi | hi
    · rw [← hi, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (entropy_le_line (hp i hi)) (hw i)
  have hline : (∑ i, w i * line (collision (p i))) = line (∑ i, w i * collision (p i)) := by
    simp only [line, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hws, one_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact hmajorant.trans_eq hline

theorem weighted_collision_mem_unit_of_positive {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i, 0 < w i → IsProbability (p i)) :
    (∑ i, w i * collision (p i)) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    rcases eq_or_lt_of_le (hw i) with hi | hi
    · rw [← hi, zero_mul]
    · exact mul_nonneg (hw i) (collision_mem_unit (hp i hi)).1
  · rw [← hws]
    apply Finset.sum_le_sum
    intro i _
    rcases eq_or_lt_of_le (hw i) with hi | hi
    · rw [← hi, zero_mul]
    · have h := mul_le_mul_of_nonneg_left (collision_mem_unit (hp i hi)).2 (hw i)
      simpa only [mul_one] using h

/-- Finite E6.2 consumer with its actual-law collision comparison stated precisely. -/
theorem weighted_entropy_le_g {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i, 0 < w i → IsProbability (p i))
    {T : ℝ} (hT : 0 ≤ T)
    (hratio : Real.exp (-T) ≤ ∑ i, w i * collision (p i)) :
    (∑ i, w i * entropy (p i)) ≤ g T :=
  (weighted_entropy_le_barf_of_positive w p hw hws hp).trans
    (barf_antitone (exp_neg_mem_unit hT)
      (weighted_collision_mem_unit_of_positive w p hw hws hp) hratio)

theorem collision_eq_half_chiSquare {p : Fin 3 → ℝ} (hp : IsProbability p) :
    collision p = DigitChiSquare.chiSquare p / 2 := by
  rw [collision_eq_centered hp]
  unfold DigitChiSquare.chiSquare
  ring

theorem entropy_le_scalar_linearEnvelope {p : Fin 3 → ℝ}
    (hp : DigitChiSquare.IsProbability p) :
    entropy p ≤ Scalar.linearEnvelope
      (DigitChiSquare.chiSquare p / 2) := by
  have h := entropy_le_line (p := p) hp
  rw [collision_eq_half_chiSquare hp] at h
  exact h

/-- Global linear row inequality for the finite-channel chi-square convention. -/
theorem weighted_entropy_le_scalar_linearEnvelope {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i, 0 < w i → DigitChiSquare.IsProbability (p i)) :
    (∑ i, w i * entropy (p i)) ≤ Scalar.linearEnvelope
      ((∑ i, w i * DigitChiSquare.chiSquare (p i)) / 2) := by
  have h := weighted_entropy_le_line_of_positive w p hw hws hp
  have hc : (∑ i, w i * collision (p i)) =
      (∑ i, w i * DigitChiSquare.chiSquare (p i)) / 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rcases eq_or_lt_of_le (hw i) with hi | hi
    · rw [← hi, zero_mul, zero_mul, zero_div]
    · rw [collision_eq_half_chiSquare (hp i hi)]
      ring
  rw [hc] at h
  exact h

/-- Quotient-free next-digit entropy is exactly mass times normalized-vector entropy.
Zero parent mass forces all children to be zero, and zero child masses contribute zero. -/
theorem mass_mul_entropy_div (a : Fin 3 → ℝ) {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hM : ∑ i, a i = M) :
    M * entropy (fun i => a i / M) =
      ∑ i, a i * (Real.log M - Real.log (a i)) := by
  unfold entropy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hM0 : M = 0
  · have hai : a i ≤ M := by
      rw [← hM]
      exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
    have hai0 : a i = 0 := le_antisymm (by simpa only [hM0] using hai) (ha i)
    simp only [hM0, hai0, zero_mul]
  · by_cases hai0 : a i = 0
    · simp only [hai0, zero_div, Real.negMulLog_zero, mul_zero, zero_mul]
    · rw [Real.negMulLog, Real.log_div hai0 hM0]
      field_simp [hM0]
      ring

/-- A positive-mass ternary row produces a genuine normalized conditional vector. -/
theorem div_row_isProbability (a : Fin 3 → ℝ) {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hM : ∑ i, a i = M) (hMpos : 0 < M) :
    IsProbability (fun i => a i / M) := by
  constructor
  · intro i
    exact div_nonneg (ha i) hMpos.le
  · rw [← Finset.sum_div, hM, div_self hMpos.ne']

/-- Direct entropy bound for the quotient-free row observable used by the actual prefix law. -/
theorem quotientFree_row_entropy_le (a : Fin 3 → ℝ) {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hM : ∑ i, a i = M) :
    (∑ i, a i * (Real.log M - Real.log (a i))) ≤
      M * Scalar.linearEnvelope
        (DigitChiSquare.chiSquare (fun i => a i / M) / 2) := by
  have hMnonneg : 0 ≤ M := by rw [← hM]; exact Finset.sum_nonneg (fun i _ => ha i)
  rw [← mass_mul_entropy_div a ha hM]
  rcases eq_or_lt_of_le hMnonneg with hMzero | hMpos
  · rw [← hMzero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (entropy_le_scalar_linearEnvelope (div_row_isProbability a ha hM hMpos)) hMnonneg

end Collatz.TiltedSyracuseLaws.Envelope
