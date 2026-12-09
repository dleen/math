import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

/-!
# Arithmetic checks for source-selected CM twist trajectories

Source: `results/cm-twist-trajectory.md`. These are actual rational points on
the displayed twists, label/ratio identities, authentic finite prefixes and
terminating controls. Root-number formulae, nontorsion, Coates--Wiles,
the density argument and the all-pattern theorem retain their written or
literature assurance. They are not assumed as new axioms in this module.
-/

noncomputable section

namespace Langlands.CMTwistTrajectory

open WeierstrassCurve.Affine
open scoped Classical

def twistCurve (a : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, a ^ 2⟩

theorem twist_discriminant (a : ℚ) : (twistCurve a).Δ = -432 * a ^ 4 := by
  simp only [twistCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem twist_isElliptic (a : ℚ) (ha : a ≠ 0) : (twistCurve a).IsElliptic where
  isUnit := by
    rw [isUnit_iff_ne_zero, twist_discriminant]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 ha)

theorem twist_equation (a u v : ℚ) :
    (twistCurve a).toAffine.Equation u v ↔ v ^ 2 = u ^ 3 + a ^ 2 := by
  simp [WeierstrassCurve.Affine.equation_iff, twistCurve]

def rationalPoint (a u v : ℚ) (ha : a ≠ 0) (h : v ^ 2 = u ^ 3 + a ^ 2) :
    (twistCurve a).toAffine.Point := by
  letI := twist_isElliptic a ha
  exact Point.mk ((twist_equation a u v).mpr h)

def firstLabel {R : Type*} [CommRing R] (s : R) : R := 3 * s * (2 * s + 3)

def secondLabel {R : Type*} [CommRing R] (s g : R) : R := 9 * s * g

theorem first_section {R : Type*} [CommRing R] (s : R) :
    (-s * (2 * s + 3) * (4 * s + 3)) ^ 2 =
      (2 * s * (2 * s + 3)) ^ 3 + firstLabel s ^ 2 := by
  unfold firstLabel
  ring

theorem second_section {R : Type*} [CommRing R] (s g : R)
    (hg : 2 * g = 9 * s - 1) :
    (-9 * s * g * (18 * s - 1)) ^ 2 = (18 * s * g) ^ 3 + secondLabel s g ^ 2 := by
  unfold secondLabel
  linear_combination -2916 * s ^ 3 * g ^ 2 * hg

def firstPoint (s : ℚ) (hs : 0 < s) : (twistCurve (firstLabel s)).toAffine.Point :=
  rationalPoint _ (2 * s * (2 * s + 3)) (-s * (2 * s + 3) * (4 * s + 3))
    (by unfold firstLabel; positivity) (first_section s)

def secondPoint (s g : ℚ) (hs : 0 < s) (hgpos : 0 < g) (hg : 2 * g = 9 * s - 1) :
    (twistCurve (secondLabel s g)).toAffine.Point :=
  rationalPoint _ (18 * s * g) (-9 * s * g * (18 * s - 1))
    (by unfold secondLabel; positivity) (second_section s g hg)

theorem first_actual_label (s : ℚ) :
    8 * (3 * s) * (3 * (2 * s + 3)) / 81 = firstLabel s * (2 / 3) ^ 3 := by
  unfold firstLabel
  ring

theorem second_actual_label (s g : ℚ) :
    12 * (3 * s) * (2 * g) = 8 * secondLabel s g := by
  unfold secondLabel
  ring

theorem relative_label_ratio (s g : ℚ) (hs : s ≠ 0) :
    (8 * secondLabel s g) / (firstLabel s * (2 / 3) ^ 3) =
      27 * (3 * g / (2 * s + 3)) := by
  unfold firstLabel secondLabel
  field_simp [hs]
  ring

def block (n : ℚ) : ℚ := (9 * n + 5) / 8

theorem block_shift (n : ℚ) : block n + 5 = (9 / 8) * (n + 5) := by
  unfold block
  ring

theorem ratio_block_source (s g : ℚ) :
    3 * g / (2 * s + 3) = 6 * g / ((4 * s - 1) + 7) := by
  rw [show (4 * s - 1) + 7 = 2 * (2 * s + 3) by ring]
  by_cases hc : 2 * s + 3 = 0
  · simp [hc]
  · field_simp [hc]
    ring

def shortcut (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def offsetShortcut (d n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + d) / 2

/-- This one-parameter family has the actual word 110110. -/
theorem two_seam_prefix (u : ℕ) :
    shortcut (699 + 768 * u) = 1049 + 1152 * u ∧
    shortcut (1049 + 1152 * u) = 1574 + 1728 * u ∧
    shortcut (1574 + 1728 * u) = 787 + 864 * u ∧
    shortcut (787 + 864 * u) = 1181 + 1296 * u ∧
    shortcut (1181 + 1296 * u) = 1772 + 1944 * u ∧
    shortcut (1772 + 1944 * u) = 886 + 972 * u := by
  norm_num [shortcut, Nat.add_mod, Nat.mul_mod]
  omega

theorem adjacent_middle_parameters (u : ℚ) :
    8 * (197 + 216 * u) = 9 * (175 + 192 * u) + 1 := by ring

theorem explicit_first_label (u : ℚ) :
    firstLabel (175 + 192 * u) = 3 * (175 + 192 * u) * (353 + 384 * u) := by
  unfold firstLabel
  ring

theorem explicit_second_label (u : ℚ) :
    secondLabel (175 + 192 * u) (787 + 864 * u) =
      9 * (175 + 192 * u) * (787 + 864 * u) := rfl

theorem control_labels :
    3 * 435839 * 871681 = (1139737726077 : ℕ) ∧
    9 * 435839 * (5 ^ 2 * 19 * 4129) = (7693201212525 : ℕ) ∧
    3 * (41 * 11959) * 980641 = (1442480743437 : ℕ) ∧
    9 * (41 * 11959) * (5 * 7 * 11 ^ 2 * 521) = (9736713024885 : ℕ) := by norm_num

theorem control_prime_factors :
    Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 19 ∧ Nat.Prime 41 ∧
      Nat.Prime 521 ∧ Nat.Prime 4129 ∧ Nat.Prime 11959 ∧ Nat.Prime 435839 ∧
      Nat.Prime 871681 ∧ Nat.Prime 980641 := by norm_num

theorem control_110110 :
    shortcut 1743355 = 2615033 ∧ shortcut 2615033 = 3922550 ∧
    shortcut 3922550 = 1961275 ∧ shortcut 1961275 = 2941913 ∧
    shortcut 2941913 = 4412870 ∧ shortcut 4412870 = 2206435 := by decide

set_option maxRecDepth 30000 in
theorem terminating_control : (shortcut^[70]) 1743355 = 1 := by decide

theorem ordinary_control : (shortcut^[5]) 3 = 1 := by decide

theorem primitive_offset_control : ((offsetShortcut 13)^[8]) 31 = 44 := by decide

theorem ordinary_control_points :
    (-35 : ℚ) ^ 2 = 10 ^ 3 + 15 ^ 2 ∧ (-612 : ℚ) ^ 2 = 72 ^ 3 + 36 ^ 2 := by norm_num

theorem primitive_offset_points :
    (-55693 : ℚ) ^ 2 = 1342 ^ 3 + 26169 ^ 2 ∧
      (-787545 : ℚ) ^ 2 = 8514 ^ 3 + 55341 ^ 2 := by norm_num

end Langlands.CMTwistTrajectory
