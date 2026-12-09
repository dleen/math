import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The source cell on the actual elliptic curve `Y² = X³ + 1`

This file formalizes the coordinate constructions in
`results/source-cell-transport.md` §§1, 3, 5 and
`results/numen-fiber-arithmetic.md` §3.  Points are Mathlib's nonsingular
Weierstrass points, with its proved group law.  The elementary coordinate
identities do not assume a torsion inventory, a Kummer theorem, a height
comparison, a Prym construction, or a chronological division supplier.
-/

noncomputable section

namespace Langlands.Cell

open WeierstrassCurve.Affine
open scoped Classical

universe u

/-- The fixed elliptic curve of the source-cell construction. -/
def E6 (F : Type u) [CommRing F] : WeierstrassCurve F :=
  ⟨0, 0, 0, 0, 1⟩

@[simp]
theorem discriminant_E6 (F : Type u) [CommRing F] : (E6 F).Δ = -432 := by
  norm_num [E6, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance (F : Type u) [Field F] [CharZero F] : (E6 F).IsElliptic where
  isUnit := by rw [discriminant_E6]; exact isUnit_iff_ne_zero.mpr (by norm_num)

@[simp]
theorem equation_E6_iff {F : Type u} [CommRing F] (X Y : F) :
    (E6 F).toAffine.Equation X Y ↔ Y ^ 2 = X ^ 3 + 1 := by
  simp [WeierstrassCurve.Affine.equation_iff, E6]

@[simp]
theorem negY_E6 {F : Type u} [CommRing F] (X Y : F) :
    (E6 F).toAffine.negY X Y = -Y := by
  simp [WeierstrassCurve.Affine.negY, E6]

/-- A genuine point on `E6`, built from its affine equation. -/
def point {F : Type u} [Field F] [CharZero F] (X Y : F)
    (h : Y ^ 2 = X ^ 3 + 1) : (E6 F).toAffine.Point :=
  Point.mk ((equation_E6_iff X Y).mpr h)

/-- The affine coordinates, with zero used only as a convention at infinity. -/
def xCoord {F : Type u} [Field F] : (E6 F).toAffine.Point → F
  | .zero => 0
  | .some X _ _ => X

def yCoord {F : Type u} [Field F] : (E6 F).toAffine.Point → F
  | .zero => 0
  | .some _ Y _ => Y

@[simp]
theorem xCoord_point {F : Type u} [Field F] [CharZero F] (X Y : F)
    (h : Y ^ 2 = X ^ 3 + 1) : xCoord (point X Y h) = X := rfl

@[simp]
theorem yCoord_point {F : Type u} [Field F] [CharZero F] (X Y : F)
    (h : Y ^ 2 = X ^ 3 + 1) : yCoord (point X Y h) = Y := rfl

theorem point_ne_zero {F : Type u} [Field F] [CharZero F] (X Y : F)
    (h : Y ^ 2 = X ^ 3 + 1) : point X Y h ≠ 0 :=
  Point.some_ne_zero _

/-- The compact source-cell coordinates satisfy the elliptic equation. -/
theorem compact_equation {F : Type u} [CommRing F] (x X : F)
    (hX : X ^ 3 = 4 * x * (x + 1)) : (2 * x + 1) ^ 2 = X ^ 3 + 1 := by
  rw [hX]
  ring

/-- The compact mark `N_x`; the chosen cube root is explicit input. -/
def compactPoint {F : Type u} [Field F] [CharZero F] (x X : F)
    (hX : X ^ 3 = 4 * x * (x + 1)) : (E6 F).toAffine.Point :=
  point X (2 * x + 1) (compact_equation x X hX)

/-- The rational readout of an affine point with `Y`-coordinate `Y`.
Its intended uses below prove the displayed denominators nonzero. -/
def readout {F : Type u} [Field F] (Y : F) : F := (Y - 1) / (Y + 1)

theorem compact_readout {F : Type u} [Field F] [CharZero F] (x : F)
    (hx : x + 1 ≠ 0) : readout (2 * x + 1) = x / (x + 1) := by
  change (2 * x + 1 - 1) / (2 * x + 1 + 1) = x / (x + 1)
  rw [show 2 * x + 1 - 1 = 2 * x by ring,
    show 2 * x + 1 + 1 = 2 * (x + 1) by ring]
  field_simp [hx]

/-- The positive real cube root on the nonnegative reals. -/
def positiveCubeRoot (x : ℝ) : ℝ := x ^ (3 : ℝ)⁻¹

theorem positiveCubeRoot_cube {x : ℝ} (hx : 0 ≤ x) : positiveCubeRoot x ^ 3 = x :=
  Real.rpow_inv_natCast_pow hx (by decide : (3 : ℕ) ≠ 0)

theorem positiveCubeRoot_pos {x : ℝ} (hx : 0 < x) : 0 < positiveCubeRoot x :=
  Real.rpow_pos_of_pos hx _

/-- The physical real branch of the compact source mark for every positive `x`. -/
def realCell (x : ℝ) (hx : 0 < x) : (E6 ℝ).toAffine.Point :=
  compactPoint x (positiveCubeRoot (4 * x * (x + 1)))
    (positiveCubeRoot_cube (by positivity))

@[simp]
theorem realCell_y (x : ℝ) (hx : 0 < x) : yCoord (realCell x hx) = 2 * x + 1 := rfl

theorem realCell_readout (x : ℝ) (hx : 0 < x) :
    readout (yCoord (realCell x hx)) = x / (x + 1) :=
  compact_readout x (by positivity)

theorem realCell_log (x : ℝ) (hx : 0 < x) :
    -Real.log (readout (yCoord (realCell x hx))) = Real.log ((x + 1) / x) := by
  rw [realCell_readout, Real.log_div hx.ne' (by positivity),
    Real.log_div (by positivity) hx.ne']
  ring

/-- The homogeneous Fermat-to-Weierstrass identity behind `Phi`. -/
theorem fermat_homogeneous {F : Type u} [CommRing F] (c J a b : F)
    (hc : c ^ 3 = 4) (hJ : J ^ 2 = -3) (hab : a ^ 3 + b ^ 3 = 1) :
    (J * (a - b)) ^ 2 * (a + b) = (-c) ^ 3 + (a + b) ^ 3 := by
  linear_combination (a - b) ^ 2 * (a + b) * hJ + hc - 4 * hab

/-- The affine chart of `Phi(a,b)=[-∛4:J(a-b):a+b]`. -/
def phiX {F : Type u} [Field F] (c a b : F) : F := -c / (a + b)

def phiY {F : Type u} [Field F] (J a b : F) : F := J * (a - b) / (a + b)

theorem phi_equation {F : Type u} [Field F] (c J a b : F)
    (hc : c ^ 3 = 4) (hJ : J ^ 2 = -3) (hab : a ^ 3 + b ^ 3 = 1)
    (hab0 : a + b ≠ 0) : (phiY J a b) ^ 2 = (phiX c a b) ^ 3 + 1 := by
  unfold phiX phiY
  field_simp [hab0]
  convert fermat_homogeneous c J a b hc hJ hab using 1 <;> ring

/-- The Fermat map lands in the actual nonsingular elliptic point type. -/
def phi {F : Type u} [Field F] [CharZero F] (c J a b : F)
    (hc : c ^ 3 = 4) (hJ : J ^ 2 = -3) (hab : a ^ 3 + b ^ 3 = 1)
    (hab0 : a + b ≠ 0) : (E6 F).toAffine.Point :=
  point (phiX c a b) (phiY J a b) (phi_equation c J a b hc hJ hab hab0)

/-- `t³-y³=1` automatically keeps the source cell in this affine chart. -/
theorem source_denominator_ne_zero {F : Type u} [Field F] (t y : F)
    (hty : t ^ 3 - y ^ 3 = 1) : t - y ≠ 0 := by
  intro h
  have : t = y := sub_eq_zero.mp h
  subst t
  simp at hty

/-- The literal source mark `q_x` in Fermat coordinates. -/
def sourcePoint {F : Type u} [Field F] [CharZero F] (c J t y : F)
    (hc : c ^ 3 = 4) (hJ : J ^ 2 = -3) (hty : t ^ 3 - y ^ 3 = 1) :
    (E6 F).toAffine.Point :=
  phi c J t (-y) hc hJ (by convert hty using 1; ring)
    (by simpa only [sub_eq_add_neg] using source_denominator_ne_zero t y hty)

theorem zeta_cube {F : Type u} [CommRing F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  linear_combination (ζ - 1) * hζ

theorem eisenstein_square {F : Type u} [CommRing F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : (1 + 2 * ζ) ^ 2 = -3 := by
  linear_combination 4 * hζ

theorem zeta_ne_one {F : Type u} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ≠ 1 := by
  intro h
  rw [h] at hζ
  norm_num at hζ

theorem zeta_ne_sq {F : Type u} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ≠ ζ ^ 2 := by
  have hz0 : ζ ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  intro h
  apply zeta_ne_one ζ hζ
  apply mul_left_cancel₀ hz0
  simpa only [pow_two, mul_one] using h.symm

/-- The CM rotation on actual points. -/
def rho {F : Type u} [Field F] [CharZero F] (ζ : F) (hζ : ζ ^ 3 = 1) :
    (E6 F).toAffine.Point → (E6 F).toAffine.Point
  | .zero => 0
  | .some X Y h => point (ζ * X) Y (by
      rw [mul_pow, hζ, one_mul]
      exact (equation_E6_iff X Y).mp h.1)

@[simp]
theorem rho_point {F : Type u} [Field F] [CharZero F] (ζ : F) (hζ : ζ ^ 3 = 1)
    (X Y : F) (h : Y ^ 2 = X ^ 3 + 1) :
    rho ζ hζ (point X Y h) =
      point (ζ * X) Y (by simpa only [mul_pow, hζ, one_mul] using h) := rfl

theorem zeta_sq_cube {F : Type u} [CommRing F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : (ζ ^ 2) ^ 3 = 1 := by
  calc
    (ζ ^ 2) ^ 3 = (ζ ^ 3) ^ 2 := by ring
    _ = 1 := by rw [zeta_cube ζ hζ]; ring

/-- The horizontal-line relation `rho(P)+rho²(P)=-P` on the nonzero-X chart. -/
theorem rho_pair {F : Type u} [Field F] [CharZero F] (ζ X Y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (h : Y ^ 2 = X ^ 3 + 1) (hX : X ≠ 0) :
    rho ζ (zeta_cube ζ hζ) (point X Y h) +
      rho (ζ ^ 2) (zeta_sq_cube ζ hζ) (point X Y h) = -point X Y h := by
  have hdiff : ζ * X ≠ ζ ^ 2 * X := fun he =>
    zeta_ne_sq ζ hζ (mul_right_cancel₀ hX he)
  simp only [point, Point.mk, rho]
  rw [Point.add_of_X_ne hdiff, Point.neg_some]
  simp only [Point.some.injEq]
  rw [WeierstrassCurve.Affine.slope_of_X_ne hdiff]
  simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, E6]
  linear_combination -X * hζ

/-- The actual point operation denoted by `J=1+2rho` in the source. -/
def cmJ {F : Type u} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (P : (E6 F).toAffine.Point) : (E6 F).toAffine.Point :=
  P + rho ζ (zeta_cube ζ hζ) P + rho ζ (zeta_cube ζ hζ) P

theorem cmJ_eq_difference {F : Type u} [Field F] [CharZero F] (ζ X Y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (h : Y ^ 2 = X ^ 3 + 1) (hX : X ≠ 0) :
    cmJ ζ hζ (point X Y h) = rho ζ (zeta_cube ζ hζ) (point X Y h) -
      rho (ζ ^ 2) (zeta_sq_cube ζ hζ) (point X Y h) := by
  have hp := rho_pair ζ X Y hζ h hX
  have hs : point X Y h + rho ζ (zeta_cube ζ hζ) (point X Y h) +
      rho (ζ ^ 2) (zeta_sq_cube ζ hζ) (point X Y h) = 0 := by
    rw [add_assoc, hp, add_neg_cancel]
  have hn : -(rho (ζ ^ 2) (zeta_sq_cube ζ hζ) (point X Y h)) =
      point X Y h + rho ζ (zeta_cube ζ hζ) (point X Y h) := by
    calc
      _ = (point X Y h + rho ζ (zeta_cube ζ hζ) (point X Y h) +
          rho (ζ ^ 2) (zeta_sq_cube ζ hζ) (point X Y h)) -
          rho (ζ ^ 2) (zeta_sq_cube ζ hζ) (point X Y h) := by rw [hs, zero_sub]
      _ = _ := add_sub_cancel_right _ _
  rw [cmJ, sub_eq_add_neg, hn]
  ac_rfl

/-- The rational coordinate formula for the norm-three CM map. -/
def jX {F : Type u} [Field F] (X : F) : F := -(X ^ 3 + 4) / (3 * X ^ 2)

def jY {F : Type u} [Field F] (J X Y : F) : F :=
  Y * (8 - X ^ 3) / (3 * J * X ^ 3)

theorem eisenstein_ne_zero {F : Type u} [Field F] [CharZero F] (J : F)
    (hJ : J ^ 2 = -3) : J ≠ 0 := by
  intro hz
  rw [hz] at hJ
  norm_num at hJ

theorem j_equation {F : Type u} [Field F] [CharZero F] (J X Y : F)
    (hJ : J ^ 2 = -3) (h : Y ^ 2 = X ^ 3 + 1) (hX : X ≠ 0) :
    (jY J X Y) ^ 2 = (jX X) ^ 3 + 1 := by
  have hJ0 := eisenstein_ne_zero J hJ
  unfold jX jY
  field_simp [hX, hJ0]
  rw [hJ, h]
  ring

def jPoint {F : Type u} [Field F] [CharZero F] (J X Y : F)
    (hJ : J ^ 2 = -3) (h : Y ^ 2 = X ^ 3 + 1) (hX : X ≠ 0) :
    (E6 F).toAffine.Point :=
  point (jX X) (jY J X Y) (j_equation J X Y hJ h hX)

theorem jX_slope {F : Type u} [Field F] [CharZero F] (J X Y : F)
    (hJ : J ^ 2 = -3) (h : Y ^ 2 = X ^ 3 + 1) (hX : X ≠ 0) :
    (2 * Y / (J * X)) ^ 2 + X = jX X := by
  have hJ0 := eisenstein_ne_zero J hJ
  unfold jX
  field_simp [hX, hJ0]
  rw [hJ, h]
  ring

/-- The rational formula is proved to be the actual point-group operation `1+2rho`. -/
theorem cmJ_point {F : Type u} [Field F] [CharZero F] (ζ X Y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (h : Y ^ 2 = X ^ 3 + 1) (hX : X ≠ 0) :
    cmJ ζ hζ (point X Y h) = jPoint (1 + 2 * ζ) X Y (eisenstein_square ζ hζ) h hX := by
  have hdiff : ζ * X ≠ ζ ^ 2 * X := fun he =>
    zeta_ne_sq ζ hζ (mul_right_cancel₀ hX he)
  have hden : ζ * X - ζ ^ 2 * X = (1 + 2 * ζ) * X := by
    linear_combination -X * hζ
  have hslope : (E6 F).toAffine.slope (ζ * X) (ζ ^ 2 * X) Y (-Y) =
      2 * Y / ((1 + 2 * ζ) * X) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hdiff, hden]
    congr 1
    ring
  have hxj : (E6 F).toAffine.addX (ζ * X) (ζ ^ 2 * X)
      (2 * Y / ((1 + 2 * ζ) * X)) = jX X := by
    calc
      _ = (2 * Y / ((1 + 2 * ζ) * X)) ^ 2 + X := by
        simp only [WeierstrassCurve.Affine.addX, E6]
        linear_combination -X * hζ
      _ = _ := jX_slope _ X Y (eisenstein_square ζ hζ) h hX
  rw [cmJ_eq_difference ζ X Y hζ h hX, sub_eq_add_neg]
  simp only [rho, jPoint, point, Point.mk]
  rw [Point.neg_some]
  simp only [negY_E6]
  rw [Point.add_of_X_ne hdiff]
  simp only [Point.some.injEq]
  rw [hslope]
  refine ⟨hxj, ?_⟩
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hxj]
  simp only [negY_E6]
  unfold jX jY
  have hJ0 := eisenstein_ne_zero (1 + 2 * ζ) (eisenstein_square ζ hζ)
  field_simp [hX, hJ0]
  ring

theorem fermat_norm_equation {F : Type u} [CommRing F] (c a b : F)
    (hc : c ^ 3 = 4) (hab : a ^ 3 + b ^ 3 = 1) :
    (a ^ 3 - b ^ 3) ^ 2 = (-c * a * b) ^ 3 + 1 := by
  linear_combination (a ^ 3 + b ^ 3 + 1) * hab + a ^ 3 * b ^ 3 * hc

/-- The norm-three image in Fermat coordinates, with no inverse to `J` assumed. -/
def fermatNormPoint {F : Type u} [Field F] [CharZero F] (c a b : F)
    (hc : c ^ 3 = 4) (hab : a ^ 3 + b ^ 3 = 1) : (E6 F).toAffine.Point :=
  point (-c * a * b) (a ^ 3 - b ^ 3) (fermat_norm_equation c a b hc hab)

/-- S1's actual point-map identity, on the affine Fermat chart. -/
theorem neg_cmJ_phi {F : Type u} [Field F] [CharZero F] (ζ c a b : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hc : c ^ 3 = 4)
    (hab : a ^ 3 + b ^ 3 = 1) (hab0 : a + b ≠ 0) :
    -cmJ ζ hζ (phi c (1 + 2 * ζ) a b hc (eisenstein_square ζ hζ) hab hab0) =
      fermatNormPoint c a b hc hab := by
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz] at hc
    norm_num at hc
  have hX : phiX c a b ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc0) hab0
  unfold phi
  rw [cmJ_point ζ _ _ hζ _ hX]
  simp only [jPoint, fermatNormPoint, point, Point.mk]
  rw [Point.neg_some]
  simp only [Point.some.injEq, negY_E6]
  constructor
  · unfold jX phiX
    field_simp [hc0, hab0]
    linear_combination (1 + 3 * a * b * (a + b)) * hc - 4 * hab
  · unfold jY phiX phiY
    have hJ0 := eisenstein_ne_zero (1 + 2 * ζ) (eisenstein_square ζ hζ)
    field_simp [hc0, hab0, hJ0]
    linear_combination ((a - b) - 3 * (a + b) * (a ^ 3 - b ^ 3)) * hc -
      4 * (a - b) * hab

theorem source_compact_cube {F : Type u} [CommRing F] (c t y : F)
    (hc : c ^ 3 = 4) (hty : t ^ 3 - y ^ 3 = 1) :
    (c * t * y) ^ 3 = 4 * y ^ 3 * (y ^ 3 + 1) := by
  linear_combination t ^ 3 * y ^ 3 * hc + 4 * y ^ 3 * hty

/-- The literal compact mark is the image of the literal source point. -/
theorem neg_cmJ_sourcePoint {F : Type u} [Field F] [CharZero F] (ζ c t y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hc : c ^ 3 = 4) (hty : t ^ 3 - y ^ 3 = 1) :
    -cmJ ζ hζ (sourcePoint c (1 + 2 * ζ) t y hc (eisenstein_square ζ hζ) hty) =
      compactPoint (y ^ 3) (c * t * y) (source_compact_cube c t y hc hty) := by
  unfold sourcePoint
  rw [neg_cmJ_phi]
  simp only [fermatNormPoint, compactPoint, point, Point.mk, Point.some.injEq]
  constructor
  · ring
  · linear_combination hty

/-- Applying a field automorphism to the coordinates of the actual elliptic curve. -/
def conjugate {F : Type u} [Field F] [CharZero F] (σ : F ≃+* F) :
    (E6 F).toAffine.Point → (E6 F).toAffine.Point
  | .zero => 0
  | .some X Y h => point (σ X) (σ Y) (by
      have he := congrArg σ ((equation_E6_iff X Y).mp h.1)
      simpa only [map_pow, map_add, map_one] using he)

/-- The source cell is anti-real under the precise coordinate action from S1. -/
theorem conjugate_sourcePoint {F : Type u} [Field F] [CharZero F]
    (σ : F ≃+* F) (c J t y : F)
    (hc : c ^ 3 = 4) (hJ : J ^ 2 = -3) (hty : t ^ 3 - y ^ 3 = 1)
    (hσc : σ c = c) (hσJ : σ J = -J) (hσt : σ t = t) (hσy : σ y = y) :
    conjugate σ (sourcePoint c J t y hc hJ hty) = -sourcePoint c J t y hc hJ hty := by
  simp only [conjugate, sourcePoint, phi, point, Point.mk, Point.neg_some,
    Point.some.injEq, phiX, phiY]
  simp [map_div₀, map_neg, map_add, map_mul, hσc, hσJ, hσt, hσy,
    WeierstrassCurve.Affine.negY, E6, neg_div]

/-- The affine point relation used by the chronological numen calibration.
The two displayed recurrences are retained as hypotheses. -/
theorem numen_equation {F : Type u} [Field F] (d e x y z X : F)
    (hxy : d * y = 3 * x + 1) (hyz : e * z = 3 * y + 1)
    (hX : X ^ 3 = -12 * e * x * z / ((d + 3) ^ 2 * y ^ 2))
    (hden : (d + 3) * y ≠ 0) :
    ((2 + (3 - d) * y) / ((d + 3) * y)) ^ 2 = X ^ 3 + 1 := by
  have hd : d + 3 ≠ 0 := left_ne_zero_of_mul hden
  have hy : y ≠ 0 := right_ne_zero_of_mul hden
  rw [hX]
  field_simp [hd, hy]
  linear_combination (-4 - 12 * y) * hxy + 12 * x * hyz

/-- The calibrated numen coordinates as an actual elliptic point. -/
def numenPoint {F : Type u} [Field F] [CharZero F] (d e x y z X : F)
    (hxy : d * y = 3 * x + 1) (hyz : e * z = 3 * y + 1)
    (hX : X ^ 3 = -12 * e * x * z / ((d + 3) ^ 2 * y ^ 2))
    (hden : (d + 3) * y ≠ 0) : (E6 F).toAffine.Point :=
  point X ((2 + (3 - d) * y) / ((d + 3) * y))
    (numen_equation d e x y z X hxy hyz hX hden)

theorem numen_y_strip (d x y : ℝ) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hxy : d * y = 3 * x + 1) :
    -1 < (2 + (3 - d) * y) / ((d + 3) * y) ∧
      (2 + (3 - d) * y) / ((d + 3) * y) < 1 := by
  have hden : 0 < (d + 3) * y := by positivity
  constructor
  · apply (lt_div_iff₀ hden).mpr
    nlinarith
  · apply (div_lt_iff₀ hden).mpr
    nlinarith

/-- The source's unit calibration `(2,3)` as an actual elliptic point. -/
def unitPoint (F : Type u) [Field F] [CharZero F] : (E6 F).toAffine.Point :=
  point 2 3 (by norm_num)

/-- The rational real point in the order-three CM kernel. -/
def kernelPoint (F : Type u) [Field F] [CharZero F] : (E6 F).toAffine.Point :=
  point 0 1 (by norm_num)

theorem double_unitPoint (F : Type u) [Field F] [CharZero F] :
    unitPoint F + unitPoint F = kernelPoint F := by
  have hY : (3 : F) ≠ (E6 F).toAffine.negY 2 3 := by norm_num [E6]
  simp only [unitPoint, kernelPoint, point, Point.mk]
  rw [Point.add_self_of_Y_ne hY]
  norm_num [WeierstrassCurve.Affine.slope, E6,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]

theorem double_kernelPoint (F : Type u) [Field F] [CharZero F] :
    kernelPoint F + kernelPoint F = -kernelPoint F := by
  have hY : (1 : F) ≠ (E6 F).toAffine.negY 0 1 := by norm_num [E6]
  simp only [kernelPoint, point, Point.mk]
  rw [Point.add_self_of_Y_ne hY, Point.neg_some]
  simp [WeierstrassCurve.Affine.slope, E6,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]

theorem three_nsmul_kernelPoint (F : Type u) [Field F] [CharZero F] :
    (3 : ℕ) • kernelPoint F = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, two_nsmul,
    double_kernelPoint, neg_add_cancel]

/-- S2's torsion control requires no imported classification of all torsion. -/
theorem six_nsmul_unitPoint (F : Type u) [Field F] [CharZero F] :
    (6 : ℕ) • unitPoint F = 0 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, mul_nsmul, two_nsmul, double_unitPoint,
    three_nsmul_kernelPoint]

/-- The three source gaps multiply to one, before taking any cubeclass quotient. -/
theorem source_gap_product {F : Type u} [CommRing F] (ζ t y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hty : t ^ 3 - y ^ 3 = 1) :
    (t - y) * (t - ζ * y) * (t - ζ ^ 2 * y) = 1 := by
  linear_combination hty + (-t ^ 2 * y + t * y ^ 2) * hζ +
    (t * y ^ 2 - y ^ 3) * zeta_cube ζ hζ

/-- The Hilbert-90 packet `R_j=1+delta_j+delta_j*delta_(j+1)`. -/
def packet {F : Type u} [CommRing F] (u v : F) : F := 1 + u + u * v

theorem packet_coboundary {F : Type u} [CommRing F] (u v w : F)
    (h : u * v * w = 1) : u * packet v w = packet u v := by
  unfold packet
  linear_combination h

/-- The first source-selected coboundary identity, on its literal gap values. -/
theorem source_packet_coboundary {F : Type u} [CommRing F] (ζ t y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hty : t ^ 3 - y ^ 3 = 1) :
    (t - y) * packet (t - ζ * y) (t - ζ ^ 2 * y) = packet (t - y) (t - ζ * y) :=
  packet_coboundary _ _ _ (source_gap_product ζ t y hζ hty)

/-- The scalar in the shifted-root field, retaining its phase normalization. -/
def shiftedScalar {F : Type u} [CommRing F] (ζ t : F) : F :=
  (t - ζ) ^ 2 * (t - ζ ^ 2)

/-- The literal polynomial norm identity S13, valid even in split raw extensions. -/
theorem source_packet_product {F : Type u} [CommRing F] (ζ t y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hty : t ^ 3 - y ^ 3 = 1) :
    packet (t - y) (t - ζ * y) * packet (t - ζ * y) (t - ζ ^ 2 * y) *
      packet (t - ζ ^ 2 * y) (t - y) = 3 * (2 + ζ) * shiftedScalar ζ t := by
  have hz2 : ζ ^ 2 = -ζ - 1 := by linear_combination hζ
  have hz3 := zeta_cube ζ hζ
  have hz4 : ζ ^ 4 = ζ := by linear_combination ζ * hz3
  have hz5 : ζ ^ 5 = ζ ^ 2 := by linear_combination ζ ^ 2 * hz3
  have hz6 : ζ ^ 6 = 1 := by linear_combination (ζ ^ 3 + 1) * hz3
  have hy3 : y ^ 3 = t ^ 3 - 1 := by linear_combination -hty
  have hy4 : y ^ 4 = y * (t ^ 3 - 1) := by linear_combination -y * hty
  have hy5 : y ^ 5 = y ^ 2 * (t ^ 3 - 1) := by linear_combination -y ^ 2 * hty
  have hy6 : y ^ 6 = (t ^ 3 - 1) ^ 2 := by
    linear_combination -(y ^ 3 + t ^ 3 - 1) * hty
  unfold packet shiftedScalar
  ring_nf
  simp only [hz6, hz5, hz4, hz3, hz2, hy6, hy5, hy4, hy3]
  ring

theorem packet_cube {F : Type u} [CommRing F] (u v w : F)
    (h : u * v * w = 1) :
    packet v w ^ 3 = packet u v * packet v w * packet w u * v ^ 2 * w := by
  have huv := packet_coboundary u v w h
  have hvw := packet_coboundary v w u (by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h)
  calc
    packet v w ^ 3 = (u * v * w) * packet v w ^ 2 * (v * packet w u) := by
      rw [h, hvw]
      ring
    _ = (u * packet v w) * packet v w * packet w u * v ^ 2 * w := by ring
    _ = _ := by rw [huv]

theorem source_packet_cube {F : Type u} [CommRing F] (ζ t y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hty : t ^ 3 - y ^ 3 = 1) :
    packet (t - ζ * y) (t - ζ ^ 2 * y) ^ 3 =
      3 * (2 + ζ) * shiftedScalar ζ t * (t - ζ * y) ^ 2 * (t - ζ ^ 2 * y) := by
  rw [packet_cube _ _ _ (source_gap_product ζ t y hζ hty), source_packet_product ζ t y hζ hty]

theorem packet_phase_normalization {F : Type u} [CommRing F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : -ζ ^ 2 * 3 * (2 + ζ) = (2 + ζ) ^ 3 := by
  linear_combination -4 * (ζ + 2) * hζ

/-- The first equality of S14, with its denominator requirement explicit. -/
theorem source_readout_gap {F : Type u} [Field F] [CharZero F] (ζ t y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hty : t ^ 3 - y ^ 3 = 1) :
    readout (phiY (1 + 2 * ζ) t (-y)) = -ζ ^ 2 * (t - ζ * y) / (t - ζ ^ 2 * y) := by
  have hprod := source_gap_product ζ t y hζ hty
  have hδ0 : t - y ≠ 0 := source_denominator_ne_zero t y hty
  have hδ2 : t - ζ ^ 2 * y ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at hprod
    exact zero_ne_one hprod
  have hphase : 1 + ζ ≠ 0 := by
    intro hh
    have hz : ζ = -1 := by linear_combination hh
    rw [hz] at hζ
    norm_num at hζ
  have hn : (1 + 2 * ζ) * (t + y) - (t - y) = 2 * ζ * (t - ζ * y) := by
    linear_combination 2 * y * hζ
  have hd : (1 + 2 * ζ) * (t + y) + (t - y) =
      2 * (1 + ζ) * (t - ζ ^ 2 * y) := by
    linear_combination 2 * ζ * y * hζ
  simp only [readout, phiY, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [div_sub_one hδ0, div_add_one hδ0, div_div_div_cancel_right₀ hδ0, hn, hd]
  field_simp [hδ2, hphase]
  linear_combination ζ * (t - ζ * y) * hζ

theorem source_packet_ne_zero {F : Type u} [Field F] [CharZero F] (ζ t y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hty : t ^ 3 - y ^ 3 = 1)
    (hC : shiftedScalar ζ t ≠ 0) : packet (t - ζ * y) (t - ζ ^ 2 * y) ≠ 0 := by
  have hphase : 2 + ζ ≠ 0 := by
    intro hh
    have hz : ζ = -2 := by linear_combination hh
    rw [hz] at hζ
    norm_num at hζ
  have hp := source_packet_product ζ t y hζ hty
  intro hh
  rw [hh, mul_zero, zero_mul] at hp
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hphase) hC) hp.symm

/-- The exact normalized next-`J` scalar, rather than a shape-matched auxiliary value. -/
theorem source_readout_normalized {F : Type u} [Field F] [CharZero F] (ζ t y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hty : t ^ 3 - y ^ 3 = 1)
    (hC : shiftedScalar ζ t ≠ 0) :
    readout (phiY (1 + 2 * ζ) t (-y)) =
      ((2 + ζ) * (t - ζ * y) / packet (t - ζ * y) (t - ζ ^ 2 * y)) ^ 3 *
        shiftedScalar ζ t := by
  have hprod := source_gap_product ζ t y hζ hty
  have hδ2 : t - ζ ^ 2 * y ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at hprod
    exact zero_ne_one hprod
  have hR := source_packet_ne_zero ζ t y hζ hty hC
  rw [source_readout_gap ζ t y hζ hty]
  field_simp [hδ2, hR]
  rw [source_packet_cube ζ t y hζ hty, ← packet_phase_normalization ζ hζ]
  ring

/-- A scalar has a cube root in this exact coefficient field. -/
def HasCubeRoot {F : Type u} [CommRing F] (a : F) : Prop := ∃ b : F, b ^ 3 = a

theorem hasCubeRoot_mul_cube_iff {F : Type u} [Field F] (a u : F) (hu : u ≠ 0) :
    HasCubeRoot (u ^ 3 * a) ↔ HasCubeRoot a := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b / u, ?_⟩
    rw [div_pow, hb, mul_div_cancel_left₀ _ (pow_ne_zero 3 hu)]
  · rintro ⟨b, hb⟩
    refine ⟨u * b, ?_⟩
    rw [mul_pow, hb]

/-- The cube-root test of S14 stays in the same field; no field-return theorem is assumed. -/
theorem source_readout_hasCubeRoot_iff {F : Type u} [Field F] [CharZero F] (ζ t y : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hty : t ^ 3 - y ^ 3 = 1)
    (hC : shiftedScalar ζ t ≠ 0) :
    HasCubeRoot (readout (phiY (1 + 2 * ζ) t (-y))) ↔ HasCubeRoot (shiftedScalar ζ t) := by
  rw [source_readout_normalized ζ t y hζ hty hC]
  apply hasCubeRoot_mul_cube_iff
  apply div_ne_zero
  · apply mul_ne_zero
    · intro hh
      have hz : ζ = -2 := by linear_combination hh
      rw [hz] at hζ
      norm_num at hζ
    · intro hh
      have hp := source_gap_product ζ t y hζ hty
      rw [hh, mul_zero, zero_mul] at hp
      exact zero_ne_one hp
  · exact source_packet_ne_zero ζ t y hζ hty hC

theorem shiftedScalar_ne_zero_of_cube_ne_one {F : Type u} [Field F]
    (ζ t : F) (hζ : ζ ^ 2 + ζ + 1 = 0) (ht : t ^ 3 ≠ 1) :
    shiftedScalar ζ t ≠ 0 := by
  unfold shiftedScalar
  apply mul_ne_zero
  · apply pow_ne_zero
    intro he
    apply ht
    rw [sub_eq_zero.mp he, zeta_cube ζ hζ]
  · intro he
    apply ht
    rw [sub_eq_zero.mp he, zeta_sq_cube ζ hζ]

/-- The exact norm identity used by the anti-invariant cubeclass-return step.
The return itself remains a separate field-theoretic obligation. -/
theorem shiftedScalar_norm {F : Type u} [Field F] (σ : F ≃+* F) (ζ t : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hσζ : σ ζ = ζ ^ 2) (hσt : σ t = t) :
    shiftedScalar ζ t * σ (shiftedScalar ζ t) = (t ^ 2 + t + 1) ^ 3 := by
  have hz4 : (ζ ^ 2) ^ 2 = ζ := by linear_combination ζ * zeta_cube ζ hζ
  have hp : (t - ζ) * (t - ζ ^ 2) = t ^ 2 + t + 1 := by
    linear_combination -t * hζ + zeta_cube ζ hζ
  unfold shiftedScalar
  simp only [map_mul, map_pow, map_sub, hσζ, hσt, hz4]
  calc
    _ = ((t - ζ) * (t - ζ ^ 2)) ^ 3 := by ring
    _ = _ := by rw [hp]

/-! ## The positive real branches embedded in `ℂ` -/

/-- The chosen square root of `-3`, with positive imaginary part. -/
def complexJ : ℂ := Complex.I * (Real.sqrt 3 : ℂ)

theorem complexJ_square : complexJ ^ 2 = -3 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  rw [complexJ, mul_pow, Complex.I_sq, hs]
  ring

/-- The compatible primitive cubic phase `(sqrt(-3)-1)/2`. -/
def complexZeta : ℂ := (complexJ - 1) / 2

theorem complexZeta_relation : complexZeta ^ 2 + complexZeta + 1 = 0 := by
  unfold complexZeta
  linear_combination (1 / 4 : ℂ) * complexJ_square

theorem complexJ_from_zeta : 1 + 2 * complexZeta = complexJ := by
  unfold complexZeta
  ring

theorem conj_complexJ : (starRingEnd ℂ) complexJ = -complexJ := by
  simp [complexJ]

theorem conj_complexZeta : (starRingEnd ℂ) complexZeta = complexZeta ^ 2 := by
  calc
    _ = (-complexJ - 1) / 2 := by
      rw [complexZeta, map_div₀, map_sub, conj_complexJ, map_one]
      rw [map_ofNat]
    _ = -complexZeta - 1 := by unfold complexZeta; ring
    _ = _ := by linear_combination -complexZeta_relation

theorem complex_root_four_cube : (positiveCubeRoot 4 : ℂ) ^ 3 = 4 := by
  exact_mod_cast positiveCubeRoot_cube (by norm_num : 0 ≤ (4 : ℝ))

theorem real_source_difference (x : ℝ) (hx : 0 < x) :
    positiveCubeRoot (x + 1) ^ 3 - positiveCubeRoot x ^ 3 = 1 := by
  rw [positiveCubeRoot_cube (by positivity), positiveCubeRoot_cube hx.le]
  ring

theorem positiveCubeRoot_product (x : ℝ) (hx : 0 < x) :
    positiveCubeRoot 4 * positiveCubeRoot (x + 1) * positiveCubeRoot x =
      positiveCubeRoot (4 * x * (x + 1)) := by
  unfold positiveCubeRoot
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * x) (by positivity : 0 ≤ x + 1),
    Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hx.le]
  ring

/-- The literal source cell `q_x` using the positive real radical branches. -/
def complexSourceCell (x : ℝ) (hx : 0 < x) : (E6 ℂ).toAffine.Point :=
  sourcePoint (positiveCubeRoot 4 : ℂ) complexJ
    (positiveCubeRoot (x + 1) : ℂ) (positiveCubeRoot x : ℂ)
    complex_root_four_cube complexJ_square
    (by exact_mod_cast real_source_difference x hx)

/-- The physical compact mark `N_x` on the same complex elliptic curve. -/
def complexCell (x : ℝ) (hx : 0 < x) : (E6 ℂ).toAffine.Point :=
  compactPoint (x : ℂ) (positiveCubeRoot (4 * x * (x + 1)) : ℂ)
    (by exact_mod_cast positiveCubeRoot_cube (by positivity : 0 ≤ 4 * x * (x + 1)))

/-- S1 with concrete phases, physical real branches, and the actual elliptic group law. -/
theorem neg_cmJ_complexSourceCell (x : ℝ) (hx : 0 < x) :
    -cmJ complexZeta complexZeta_relation (complexSourceCell x hx) = complexCell x hx := by
  have hm := neg_cmJ_sourcePoint complexZeta (positiveCubeRoot 4 : ℂ)
    (positiveCubeRoot (x + 1) : ℂ) (positiveCubeRoot x : ℂ)
    complexZeta_relation complex_root_four_cube
    (by exact_mod_cast real_source_difference x hx)
  simp only [complexJ_from_zeta] at hm
  change -cmJ complexZeta complexZeta_relation (complexSourceCell x hx) = _ at hm
  rw [hm]
  simp only [complexCell, compactPoint, point, Point.mk, Point.some.injEq]
  constructor
  · exact_mod_cast positiveCubeRoot_product x hx
  · have hh : (positiveCubeRoot x : ℂ) ^ 3 = (x : ℂ) := by
      exact_mod_cast positiveCubeRoot_cube hx.le
    rw [hh]

/-- Ordinary complex conjugation sends the physical source mark to its group inverse. -/
theorem conjugate_complexSourceCell (x : ℝ) (hx : 0 < x) :
    conjugate Complex.conjAe.toRingEquiv (complexSourceCell x hx) = -complexSourceCell x hx := by
  unfold complexSourceCell
  apply conjugate_sourcePoint
  · exact Complex.conj_ofReal _
  · exact conj_complexJ
  · exact Complex.conj_ofReal _
  · exact Complex.conj_ofReal _

theorem realCell_one : realCell 1 (by norm_num) = unitPoint ℝ := by
  have hh : positiveCubeRoot 8 = 2 := by
    unfold positiveCubeRoot
    rw [← show (2 : ℝ) ^ 3 = 8 by norm_num]
    simpa only [Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast (by norm_num : 0 ≤ (2 : ℝ)) (by decide : (3 : ℕ) ≠ 0)
  simp only [realCell, compactPoint, unitPoint, point, Point.mk, Point.some.injEq]
  norm_num
  exact hh

theorem six_nsmul_realCell_one : (6 : ℕ) • realCell 1 (by norm_num) = 0 := by
  rw [realCell_one, six_nsmul_unitPoint]

/-! ## The actual CM additive endomorphisms -/

theorem rho_slope {F : Type u} [Field F] [CharZero F] (ζ x₁ x₂ y₁ y₂ : F)
    (hζ : ζ ^ 3 = 1) :
    (E6 F).toAffine.slope (ζ * x₁) (ζ * x₂) y₁ y₂ =
      ζ ^ 2 * (E6 F).toAffine.slope x₁ x₂ y₁ y₂ := by
  have hz0 : ζ ≠ 0 := by
    intro hh
    rw [hh] at hζ
    norm_num at hζ
  by_cases hx : x₁ = x₂
  · subst x₂
    by_cases hy : y₁ = -y₂
    · simp [WeierstrassCurve.Affine.slope, E6, hy]
    · simp [WeierstrassCurve.Affine.slope, E6, hy]
      ring
  · have hx' : ζ * x₁ ≠ ζ * x₂ := fun he => hx (mul_left_cancel₀ hz0 he)
    have hinv : ζ⁻¹ = ζ ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination hζ
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx',
      WeierstrassCurve.Affine.slope_of_X_ne hx,
      show ζ * x₁ - ζ * x₂ = ζ * (x₁ - x₂) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev, hinv]
    ring

theorem rho_addX {F : Type u} [Field F] (ζ x₁ x₂ ℓ : F) (hζ : ζ ^ 3 = 1) :
    (E6 F).toAffine.addX (ζ * x₁) (ζ * x₂) (ζ ^ 2 * ℓ) =
      ζ * (E6 F).toAffine.addX x₁ x₂ ℓ := by
  have hz4 : (ζ ^ 2) ^ 2 = ζ := by linear_combination ζ * hζ
  simp only [WeierstrassCurve.Affine.addX, E6, mul_pow, hz4]
  ring

theorem rho_addY {F : Type u} [Field F] (ζ x₁ x₂ y₁ ℓ : F) (hζ : ζ ^ 3 = 1) :
    (E6 F).toAffine.addY (ζ * x₁) (ζ * x₂) y₁ (ζ ^ 2 * ℓ) =
      (E6 F).toAffine.addY x₁ x₂ y₁ ℓ := by
  simp only [WeierstrassCurve.Affine.addY, negY_E6, WeierstrassCurve.Affine.negAddY]
  rw [rho_addX ζ x₁ x₂ ℓ hζ]
  calc
    _ = -(ζ ^ 3 * ℓ * ((E6 F).toAffine.addX x₁ x₂ ℓ - x₁) + y₁) := by ring
    _ = _ := by rw [hζ]; ring

theorem rho_add {F : Type u} [Field F] [CharZero F] (ζ : F) (hζ : ζ ^ 3 = 1)
    (P Q : (E6 F).toAffine.Point) : rho ζ hζ (P + Q) = rho ζ hζ P + rho ζ hζ Q := by
  have hz0 : ζ ≠ 0 := by
    intro hh
    rw [hh] at hζ
    norm_num at hζ
  cases P with
  | zero =>
    change rho ζ hζ (0 + Q) = (0 : (E6 F).toAffine.Point) + rho ζ hζ Q
    rw [zero_add, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change rho ζ hζ (Point.some x₁ y₁ h₁ + 0) = rho ζ hζ (Point.some x₁ y₁ h₁) + 0
      rw [add_zero, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = (E6 F).toAffine.negY x₂ y₂
      · have hs : ζ * x₁ = ζ * x₂ ∧ y₁ = (E6 F).toAffine.negY (ζ * x₂) y₂ :=
          ⟨congrArg (ζ * ·) hxy.1, by simpa only [negY_E6] using hxy.2⟩
        rw [Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [rho, point, Point.mk]
        rw [Point.add_of_Y_eq hs.1 hs.2]
      · have hs : ¬(ζ * x₁ = ζ * x₂ ∧ y₁ = (E6 F).toAffine.negY (ζ * x₂) y₂) := by
          rintro ⟨hx, hy⟩
          exact hxy ⟨mul_left_cancel₀ hz0 hx, by simpa only [negY_E6] using hy⟩
        rw [Point.add_some hxy]
        simp only [rho, point, Point.mk]
        rw [Point.add_some hs]
        simp only [Point.some.injEq]
        rw [rho_slope ζ x₁ x₂ y₁ y₂ hζ]
        exact ⟨(rho_addX ζ x₁ x₂ _ hζ).symm, (rho_addY ζ x₁ x₂ y₁ _ hζ).symm⟩

/-- The actual CM rotation as an additive endomorphism of the elliptic group. -/
def rhoHom {F : Type u} [Field F] [CharZero F] (ζ : F) (hζ : ζ ^ 3 = 1) :
    (E6 F).toAffine.Point →+ (E6 F).toAffine.Point where
  toFun := rho ζ hζ
  map_zero' := rfl
  map_add' := rho_add ζ hζ

/-- The genuine additive endomorphism `J=1+2rho`. -/
def cmJHom {F : Type u} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : (E6 F).toAffine.Point →+ (E6 F).toAffine.Point :=
  AddMonoidHom.id _ + rhoHom ζ (zeta_cube ζ hζ) + rhoHom ζ (zeta_cube ζ hζ)

@[simp]
theorem cmJHom_apply {F : Type u} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (P : (E6 F).toAffine.Point) :
    cmJHom ζ hζ P = cmJ ζ hζ P := rfl

theorem rho_rho {F : Type u} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (P : (E6 F).toAffine.Point) :
    rho ζ (zeta_cube ζ hζ) (rho ζ (zeta_cube ζ hζ) P) =
      rho (ζ ^ 2) (zeta_sq_cube ζ hζ) P := by
  cases P with
  | zero => rfl
  | some X Y h =>
    simp only [rho, point, Point.mk, Point.some.injEq]
    exact ⟨by ring, trivial⟩

theorem rho_pair_all {F : Type u} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (P : (E6 F).toAffine.Point) :
    rho ζ (zeta_cube ζ hζ) P + rho (ζ ^ 2) (zeta_sq_cube ζ hζ) P = -P := by
  cases P with
  | zero =>
    change (0 : (E6 F).toAffine.Point) + 0 = -0
    simp
  | some X Y h =>
    have he := (equation_E6_iff X Y).mp h.1
    change rho ζ (zeta_cube ζ hζ) (point X Y he) +
      rho (ζ ^ 2) (zeta_sq_cube ζ hζ) (point X Y he) = -point X Y he
    by_cases hx : X = 0
    · subst X
      have hy0 : Y ≠ 0 := by
        intro hh
        rw [hh] at he
        norm_num at he
      have hy : Y ≠ (E6 F).toAffine.negY 0 Y := by
        simp only [negY_E6]
        intro hh
        apply hy0
        linear_combination (1 / 2 : F) * hh
      simp only [rho, point, Point.mk, mul_zero]
      rw [Point.add_self_of_Y_ne hy, Point.neg_some]
      simp [WeierstrassCurve.Affine.slope, E6,
        WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]
    · exact rho_pair ζ _ _ hζ he hx

theorem cmJ_cmJ {F : Type u} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (P : (E6 F).toAffine.Point) :
    cmJ ζ hζ (cmJ ζ hζ P) = -((3 : ℕ) • P) := by
  calc
    _ = P + (4 : ℕ) • (rho ζ (zeta_cube ζ hζ) P + rho (ζ ^ 2) (zeta_sq_cube ζ hζ) P) := by
      simp only [cmJ, rho_add, rho_rho ζ hζ]
      abel
    _ = P + (4 : ℕ) • (-P) := by rw [rho_pair_all ζ hζ P]
    _ = _ := by abel

/-- The source's relation `J²=[-3]` for the actual elliptic additive endomorphism. -/
theorem cmJHom_squared {F : Type u} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (P : (E6 F).toAffine.Point) :
    cmJHom ζ hζ (cmJHom ζ hζ P) = (-3 : ℤ) • P := by
  calc
    _ = -((3 : ℕ) • P) := by simpa only [cmJHom_apply] using cmJ_cmJ ζ hζ P
    _ = _ := by simp only [neg_zsmul, ofNat_zsmul]

theorem cmJHom_kernelPoint (F : Type u) [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : cmJHom ζ hζ (kernelPoint F) = 0 := by
  change cmJ ζ hζ (kernelPoint F) = 0
  unfold cmJ
  simp only [kernelPoint, point, Point.mk, rho, mul_zero]
  change kernelPoint F + kernelPoint F + kernelPoint F = 0
  rw [double_kernelPoint, neg_add_cancel]

/-- The exact order-three kernel of the actual CM endomorphism. -/
theorem cmJHom_kernel_iff {F : Type u} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (P : (E6 F).toAffine.Point) :
    cmJHom ζ hζ P = 0 ↔ P = 0 ∨ P = kernelPoint F ∨ P = -kernelPoint F := by
  constructor
  · intro hp
    cases P with
    | zero => exact Or.inl rfl
    | some X Y h =>
      have he := (equation_E6_iff X Y).mp h.1
      by_cases hx : X = 0
      · subst X
        have hy : Y ^ 2 = 1 := by simpa using he
        rcases sq_eq_one_iff.mp hy with hy | hy
        · subst Y
          exact Or.inr (Or.inl rfl)
        · subst Y
          apply Or.inr ∘ Or.inr
          simp only [kernelPoint, point, Point.mk]
          rw [Point.neg_some]
          simp only [negY_E6]
      · change cmJHom ζ hζ (point X Y he) = 0 at hp
        rw [cmJHom_apply, cmJ_point ζ X Y hζ he hx] at hp
        exact (point_ne_zero _ _ _ hp).elim
  · rintro (rfl | rfl | rfl)
    · exact map_zero _
    · exact cmJHom_kernelPoint F ζ hζ
    · rw [map_neg, cmJHom_kernelPoint, neg_zero]

/-- Paying the literal cube root of four supplies the kernel-in-image hypothesis
used by the literal division-return theorem. No algebraic-closure hypothesis is used. -/
theorem cmJHom_ker_le_range {F : Type u} [Field F] [CharZero F] (ζ c : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hc : c ^ 3 = 4) :
    (cmJHom ζ hζ).ker ≤ (cmJHom ζ hζ).range := by
  let T := phi c (1 + 2 * ζ) 1 0 hc (eisenstein_square ζ hζ)
    (by norm_num) (by norm_num)
  have hT : -(cmJHom ζ hζ T) = kernelPoint F := by
    change -cmJ ζ hζ T = kernelPoint F
    dsimp only [T]
    rw [neg_cmJ_phi]
    simp [fermatNormPoint, kernelPoint, point, Point.mk]
  intro P hp
  rcases (cmJHom_kernel_iff ζ hζ P).mp hp with rfl | rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨-T, by rw [map_neg]; exact hT⟩
  · refine ⟨T, ?_⟩
    simpa using congrArg Neg.neg hT

@[simp]
theorem E6_map {F : Type u} [CommRing F] (f : F →+* F) : (E6 F).map f = E6 F := by
  ext <;> simp [E6, WeierstrassCurve.map]

/-- Coordinate conjugation is an additive automorphism on the actual elliptic group. -/
theorem conjugate_add {F : Type u} [Field F] [CharZero F] (σ : F ≃+* F)
    (P Q : (E6 F).toAffine.Point) : conjugate σ (P + Q) = conjugate σ P + conjugate σ Q := by
  cases P with
  | zero =>
    change conjugate σ (0 + Q) = (0 : (E6 F).toAffine.Point) + conjugate σ Q
    rw [zero_add, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change conjugate σ (Point.some x₁ y₁ h₁ + 0) = conjugate σ (Point.some x₁ y₁ h₁) + 0
      rw [add_zero, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = (E6 F).toAffine.negY x₂ y₂
      · have hs : σ x₁ = σ x₂ ∧ σ y₁ = (E6 F).toAffine.negY (σ x₂) (σ y₂) :=
          ⟨congrArg σ hxy.1, by
            simpa only [negY_E6, map_neg] using congrArg σ hxy.2⟩
        rw [Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [conjugate, point, Point.mk]
        rw [Point.add_of_Y_eq hs.1 hs.2]
      · have hs : ¬(σ x₁ = σ x₂ ∧ σ y₁ = (E6 F).toAffine.negY (σ x₂) (σ y₂)) := by
          rintro ⟨hx, hy⟩
          apply hxy
          refine ⟨σ.injective hx, ?_⟩
          apply σ.injective
          simpa only [negY_E6, map_neg] using hy
        rw [Point.add_some hxy]
        simp only [conjugate, point, Point.mk]
        rw [Point.add_some hs]
        simp only [Point.some.injEq]
        have hsl : (E6 F).toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) =
            σ ((E6 F).toAffine.slope x₁ x₂ y₁ y₂) := by
          simpa only [E6_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using
            WeierstrassCurve.Affine.map_slope (W := E6 F) σ.toRingHom x₁ x₂ y₁ y₂
        rw [hsl]
        constructor
        · symm
          simpa only [E6_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using
            WeierstrassCurve.Affine.map_addX (W' := E6 F) σ.toRingHom x₁ x₂
              ((E6 F).toAffine.slope x₁ x₂ y₁ y₂)
        · symm
          simpa only [E6_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using
            WeierstrassCurve.Affine.map_addY (W' := E6 F) σ.toRingHom x₁ y₁ x₂
              ((E6 F).toAffine.slope x₁ x₂ y₁ y₂)

def conjugateHom {F : Type u} [Field F] [CharZero F] (σ : F ≃+* F) :
    (E6 F).toAffine.Point →+ (E6 F).toAffine.Point where
  toFun := conjugate σ
  map_zero' := rfl
  map_add' := conjugate_add σ

theorem conjugate_rho {F : Type u} [Field F] [CharZero F] (σ : F ≃+* F)
    (ζ : F) (hζ : ζ ^ 3 = 1) (P : (E6 F).toAffine.Point) :
    conjugate σ (rho ζ hζ P) =
      rho (σ ζ) (by simpa only [map_pow, map_one] using congrArg σ hζ) (conjugate σ P) := by
  cases P with
  | zero => rfl
  | some X Y h => simp only [conjugate, rho, point, Point.mk, map_mul]

/-- R2's anti-commutation holds in any admitted field with the stated phase action. -/
theorem conjugate_cmJ {F : Type u} [Field F] [CharZero F] (σ : F ≃+* F)
    (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) (hσζ : σ ζ = ζ ^ 2)
    (P : (E6 F).toAffine.Point) :
    conjugate σ (cmJHom ζ hζ P) = -cmJHom ζ hζ (conjugate σ P) := by
  have hr (Q : (E6 F).toAffine.Point) :
      conjugate σ (rho ζ (zeta_cube ζ hζ) Q) =
        rho (ζ ^ 2) (zeta_sq_cube ζ hζ) (conjugate σ Q) := by
    simpa only [hσζ] using conjugate_rho σ ζ (zeta_cube ζ hζ) Q
  simp only [cmJHom_apply, cmJ, conjugate_add, hr]
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = (2 : ℕ) • (conjugate σ P +
        (rho ζ (zeta_cube ζ hζ) (conjugate σ P) +
          rho (ζ ^ 2) (zeta_sq_cube ζ hζ) (conjugate σ P))) := by abel
    _ = 0 := by rw [rho_pair_all ζ hζ]; simp

/-- Every field automorphism fixes the rational CM kernel points. -/
theorem conjugate_kernelPoint {F : Type u} [Field F] [CharZero F] (σ : F ≃+* F) :
    conjugate σ (kernelPoint F) = kernelPoint F := by
  simp only [conjugate, kernelPoint, point, Point.mk, map_zero, map_one]

theorem complex_conjugate_rho (P : (E6 ℂ).toAffine.Point) :
    conjugate Complex.conjAe.toRingEquiv (rho complexZeta (zeta_cube _ complexZeta_relation) P) =
      rho (complexZeta ^ 2) (zeta_sq_cube _ complexZeta_relation)
        (conjugate Complex.conjAe.toRingEquiv P) := by
  have hσζ : Complex.conjAe.toRingEquiv complexZeta = complexZeta ^ 2 := conj_complexZeta
  simpa only [hσζ] using conjugate_rho Complex.conjAe.toRingEquiv
    complexZeta (zeta_cube _ complexZeta_relation) P

/-- R2's anti-commutation law for ordinary conjugation and the actual CM endomorphism. -/
theorem complex_conjugate_cmJ (P : (E6 ℂ).toAffine.Point) :
    conjugate Complex.conjAe.toRingEquiv (cmJHom complexZeta complexZeta_relation P) =
      -cmJHom complexZeta complexZeta_relation (conjugate Complex.conjAe.toRingEquiv P) := by
  simp only [cmJHom_apply, cmJ, conjugate_add, complex_conjugate_rho]
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = (2 : ℕ) • (conjugate Complex.conjAe.toRingEquiv P +
        (rho complexZeta (zeta_cube _ complexZeta_relation)
          (conjugate Complex.conjAe.toRingEquiv P) +
        rho (complexZeta ^ 2) (zeta_sq_cube _ complexZeta_relation)
          (conjugate Complex.conjAe.toRingEquiv P))) := by abel
    _ = 0 := by rw [rho_pair_all complexZeta complexZeta_relation]; simp

end Langlands.Cell
