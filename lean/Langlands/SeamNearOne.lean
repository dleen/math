import Langlands.BrauerSpectrumSupport

/-!
# The original seam factor near the elliptic identity

The local coordinates are `t = X/Y`, `v = 1/Y`, with `(0,0)` at infinity.
The chord identities below use the actual cubic `Y² = X³ + 1`; repeated
intersections are allowed.  The intended consumer is the all-phase limit of
the four physical marks and hence of their original readout.  An elliptic
logarithm and a quantitative `O(1/x)` estimate are unnecessary for this limit.
-/

noncomputable section

open scoped BigOperators Topology Classical

namespace Langlands.SeamNearOne

open Filter Langlands.BrauerSpectrumSupport

section ChordAlgebra

variable {F : Type*} [CommRing F]

/-- The product of the three abscissae, allowing a repeated root. -/
theorem third_root_product (x u l b : F)
    (hc : (l * x + b) ^ 2 = x ^ 3 + 1)
    (hs : x ^ 2 + x * u + u ^ 2 = l ^ 2 * (x + u) + 2 * l * b) :
    x * u * (l ^ 2 - x - u) = b ^ 2 - 1 := by
  linear_combination -x * hs - hc

/-- The three ordinate product supplies the regular chart denominator.
No distinction between secant and tangent intersections is needed. -/
theorem chord_ordinate_product (x u l b : F)
    (hc : (l * x + b) ^ 2 = x ^ 3 + 1)
    (hs : x ^ 2 + x * u + u ^ 2 = l ^ 2 * (x + u) + 2 * l * b) :
    (l * x + b) * (l * u + b) * (l * (l ^ 2 - x - u) + b) = b ^ 3 - l ^ 3 := by
  have hr := third_root_product x u l b hc hs
  linear_combination l ^ 3 * hr - l ^ 2 * b * hs

/-- The symmetric numerator of the local-parameter sum, with multiplicity. -/
theorem chord_parameter_numerator (x u l b : F)
    (hc : (l * x + b) ^ 2 = x ^ 3 + 1)
    (hs : x ^ 2 + x * u + u ^ 2 = l ^ 2 * (x + u) + 2 * l * b) :
    x * (l * u + b) * (-(l * (l ^ 2 - x - u) + b)) +
      u * (l * x + b) * (-(l * (l ^ 2 - x - u) + b)) -
      (l ^ 2 - x - u) * (l * x + b) * (l * u + b) = 3 * l ^ 2 := by
  have hr := third_root_product x u l b hc hs
  linear_combination -3 * l ^ 2 * hr + 2 * l * b * hs

end ChordAlgebra

section ActualSlope

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

omit [CharZero F] in
/-- On a nonvertical actual chord, the second ordinate lies on the same
line.  The tangent case is included. -/
theorem slope_line (x y u w : F) (hP : y ^ 2 = x ^ 3 + 1)
    (hQ : w ^ 2 = u ^ 3 + 1) (hn : ¬(x = u ∧ y = -w)) :
    w = (Cell.E6 F).toAffine.slope x u y w * (u - x) + y := by
  by_cases hx : x = u
  · have hy : y = w := WeierstrassCurve.Affine.Y_eq_of_Y_ne
      ((Cell.equation_E6_iff x y).mpr hP) ((Cell.equation_E6_iff u w).mpr hQ)
      hx (by simpa only [Cell.negY_E6] using fun h => hn ⟨hx, h⟩)
    rw [hx, sub_self, mul_zero, zero_add, hy]
  · rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    field_simp [sub_ne_zero.mpr hx]
    ring

/-- The secant relation becomes the derivative relation at a tangent. -/
theorem slope_pair_relation (x y u w : F) (hP : y ^ 2 = x ^ 3 + 1)
    (hQ : w ^ 2 = u ^ 3 + 1) (hn : ¬(x = u ∧ y = -w)) :
    x ^ 2 + x * u + u ^ 2 = (Cell.E6 F).toAffine.slope x u y w * (y + w) := by
  by_cases hx : x = u
  · have hy : y = w := WeierstrassCurve.Affine.Y_eq_of_Y_ne
      ((Cell.equation_E6_iff x y).mpr hP) ((Cell.equation_E6_iff u w).mpr hQ)
      hx (by simpa only [Cell.negY_E6] using fun h => hn ⟨hx, h⟩)
    have hy0 : y ≠ 0 := by
      intro h
      exact hn ⟨hx, by rw [← hy, h, neg_zero]⟩
    rw [WeierstrassCurve.Affine.slope_of_Y_ne hx
      (by simpa only [Cell.negY_E6] using fun h => hn ⟨hx, h⟩)]
    simp only [Cell.negY_E6]
    simp only [Cell.E6, ← hy, ← hx, zero_mul, add_zero, sub_zero]
    rw [show y + y = 2 * y by ring]
    field_simp [hy0]
    ring
  · rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
    linear_combination -hP + hQ

end ActualSlope

section ChartAlgebra

variable {F : Type*} [Field F]

def chartD (v w : F) : F := 1 - v ^ 2 - v * w - w ^ 2

def chartM (t u v w : F) : F := (t ^ 2 + t * u + u ^ 2) / chartD v w

def chartN (t u v w : F) : F := v - chartM t u v w * t

def chartAddT (t u v w : F) : F :=
  t + u + 3 * chartM t u v w ^ 2 * chartN t u v w / (1 + chartM t u v w ^ 3)

def chartAddV (t u v w : F) : F :=
  chartM t u v w * chartAddT t u v w - chartN t u v w

theorem chart_line (t u v w : F) (ht : v = t ^ 3 + v ^ 3)
    (hu : w = u ^ 3 + w ^ 3) (hd : chartD v w ≠ 0) :
    chartM t u v w * t + chartN t u v w = v ∧
      chartM t u v w * u + chartN t u v w = w := by
  constructor
  · unfold chartN
    ring
  · unfold chartN chartM
    field_simp [hd]
    unfold chartD
    linear_combination ht - hu

theorem chart_zero_left (u w : F) (hc : w = u ^ 3 + w ^ 3)
    (hd : chartD 0 w ≠ 0) :
    chartAddT 0 u 0 w = u ∧ chartAddV 0 u 0 w = w := by
  have hmu : chartM 0 u 0 w * u = w := by
    unfold chartM
    field_simp [hd]
    unfold chartD
    linear_combination -hc
  have hn : chartN 0 u 0 w = 0 := by simp [chartN]
  have ht : chartAddT 0 u 0 w = u := by simp [chartAddT, hn]
  exact ⟨ht, by rw [chartAddV, ht, hn, sub_zero, hmu]⟩

theorem chart_zero_right (t v : F) (hc : v = t ^ 3 + v ^ 3)
    (hd : chartD v 0 ≠ 0) :
    chartAddT t 0 v 0 = t ∧ chartAddV t 0 v 0 = v := by
  have hmt : chartM t 0 v 0 * t = v := by
    unfold chartM
    field_simp [hd]
    unfold chartD
    linear_combination -hc
  have hn : chartN t 0 v 0 = 0 := by rw [chartN, hmt, sub_self]
  have ht : chartAddT t 0 v 0 = t := by simp [chartAddT, hn]
  exact ⟨ht, by rw [chartAddV, ht, hn, sub_zero, hmt]⟩

theorem chart_opposite (t v : F) (hc : v = t ^ 3 + v ^ 3)
    (hd : chartD v (-v) ≠ 0) :
    chartAddT t (-t) v (-v) = 0 ∧ chartAddV t (-t) v (-v) = 0 := by
  have hmt : chartM t (-t) v (-v) * t = v := by
    unfold chartM
    field_simp [hd]
    unfold chartD
    linear_combination -hc
  have hn : chartN t (-t) v (-v) = 0 := by rw [chartN, hmt, sub_self]
  have ht : chartAddT t (-t) v (-v) = 0 := by simp [chartAddT, hn]
  exact ⟨ht, by rw [chartAddV, ht, hn, mul_zero, sub_self]⟩

theorem chart_tangent_slope_relation [CharZero F] (t v : F)
    (hc : v = t ^ 3 + v ^ 3) (hv : v ≠ 0) (hd : chartD v v ≠ 0) :
    chartM t t v v + chartN t t v v * (3 * t ^ 2 / (2 * v)) = 0 := by
  unfold chartN chartM
  field_simp [hd, hv]
  unfold chartD
  linear_combination 9 * t ^ 2 * hc

end ChartAlgebra

section PointChart

variable {F : Type*} [Field F]

def localT : (Cell.E6 F).toAffine.Point → F
  | .zero => 0
  | .some x y _ => x / y

def localV : (Cell.E6 F).toAffine.Point → F
  | .zero => 0
  | .some _ y _ => 1 / y

def InChart : (Cell.E6 F).toAffine.Point → Prop
  | .zero => True
  | .some _ y _ => y ≠ 0

theorem local_curve (P : (Cell.E6 F).toAffine.Point) (hP : InChart P) :
    localV P = localT P ^ 3 + localV P ^ 3 := by
  cases P with
  | zero => simp [localT, localV]
  | some x y h =>
      have hy : y ≠ 0 := hP
      have hc := (Cell.equation_E6_iff x y).mp h.1
      simp only [localT, localV]
      field_simp [hy]
      linear_combination hc

theorem localT_neg (P : (Cell.E6 F).toAffine.Point) : localT (-P) = -localT P := by
  change localT (WeierstrassCurve.Affine.Point.neg P) = -localT P
  cases P <;> simp [localT, WeierstrassCurve.Affine.Point.neg, Cell.E6]
  exact div_neg _

theorem localV_neg (P : (Cell.E6 F).toAffine.Point) : localV (-P) = -localV P := by
  change localV (WeierstrassCurve.Affine.Point.neg P) = -localV P
  cases P <;> simp [localV, WeierstrassCurve.Affine.Point.neg, Cell.E6]

theorem inChart_neg (P : (Cell.E6 F).toAffine.Point) : InChart (-P) ↔ InChart P := by
  change InChart (WeierstrassCurve.Affine.Point.neg P) ↔ InChart P
  cases P <;> simp [InChart, WeierstrassCurve.Affine.Point.neg, Cell.E6]

theorem localT_rho [CharZero F] (ζ : F) (hζ : ζ ^ 3 = 1)
    (P : (Cell.E6 F).toAffine.Point) : localT (Cell.rho ζ hζ P) = ζ * localT P := by
  cases P <;> simp [Cell.rho, Cell.point, WeierstrassCurve.Affine.Point.mk, localT, mul_div_assoc]

theorem localV_rho [CharZero F] (ζ : F) (hζ : ζ ^ 3 = 1)
    (P : (Cell.E6 F).toAffine.Point) : localV (Cell.rho ζ hζ P) = localV P := by
  cases P <;> rfl

theorem inChart_rho [CharZero F] (ζ : F) (hζ : ζ ^ 3 = 1)
    (P : (Cell.E6 F).toAffine.Point) : InChart (Cell.rho ζ hζ P) ↔ InChart P := by
  cases P <;> rfl

theorem localT_conjugate [CharZero F] (σ : F ≃+* F)
    (P : (Cell.E6 F).toAffine.Point) : localT (Cell.conjugateHom σ P) = σ (localT P) := by
  change localT (Cell.conjugate σ P) = σ (localT P)
  cases P <;> simp [Cell.conjugate, Cell.point, WeierstrassCurve.Affine.Point.mk, localT]

theorem localV_conjugate [CharZero F] (σ : F ≃+* F)
    (P : (Cell.E6 F).toAffine.Point) : localV (Cell.conjugateHom σ P) = σ (localV P) := by
  change localV (Cell.conjugate σ P) = σ (localV P)
  cases P <;> simp [Cell.conjugate, Cell.point, WeierstrassCurve.Affine.Point.mk, localV]

theorem inChart_conjugate [CharZero F] (σ : F ≃+* F)
    (P : (Cell.E6 F).toAffine.Point) : InChart (Cell.conjugateHom σ P) ↔ InChart P := by
  change InChart (Cell.conjugate σ P) ↔ InChart P
  cases P <;> simp [Cell.conjugate, Cell.point, WeierstrassCurve.Affine.Point.mk, InChart]

/-- The original rational function, with its regular value at infinity. -/
def curveReadout : (Cell.E6 F).toAffine.Point → F
  | .zero => 1
  | .some _ y _ => Cell.readout y

theorem curveReadout_chart (P : (Cell.E6 F).toAffine.Point) (hP : InChart P) :
    curveReadout P = (1 - localV P) / (1 + localV P) := by
  cases P with
  | zero => simp [curveReadout, localV]
  | some x y h =>
      have hy : y ≠ 0 := hP
      change (y - 1) / (y + 1) = (1 - 1 / y) / (1 + 1 / y)
      have h₁ : 1 - 1 / y = (y - 1) / y := by field_simp [hy]
      have h₂ : 1 + 1 / y = (y + 1) / y := by field_simp [hy]
      rw [h₁, h₂]
      simp [div_div_div_cancel_right₀, hy]

end PointChart

section RegularChord

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

/-- The actual Mathlib point sum has the regular local formula whenever
the line is nonvertical and `1 + m³` is a unit.  Tangencies and repeated
third intersections are included, and the sum's chart membership is proved. -/
theorem affine_add_regular (x y u w m n : F) (hP : y ^ 2 = x ^ 3 + 1)
    (hQ : w ^ 2 = u ^ 3 + 1) (hy : y ≠ 0) (hw : w ≠ 0)
    (hn : ¬(x = u ∧ y = -w)) (hline : m * x + n * y = 1)
    (hslope : m + n * (Cell.E6 F).toAffine.slope x u y w = 0)
    (hunit : 1 + m ^ 3 ≠ 0) :
    InChart (Cell.point x y hP + Cell.point u w hQ) ∧
      localT (Cell.point x y hP + Cell.point u w hQ) =
        x / y + u / w + 3 * m ^ 2 * n / (1 + m ^ 3) ∧
      localV (Cell.point x y hP + Cell.point u w hQ) =
        m * localT (Cell.point x y hP + Cell.point u w hQ) - n := by
  let l := (Cell.E6 F).toAffine.slope x u y w
  let b := y - l * x
  let R := l ^ 2 - x - u
  let Y := -(l * R + b)
  have hyline : l * x + b = y := by dsimp [b]; ring
  have hwline : w = l * u + b := by
    have hh := slope_line x y u w hP hQ hn
    dsimp [b]
    change w = l * u + (y - l * x)
    change w = l * (u - x) + y at hh
    linear_combination hh
  have hc : (l * x + b) ^ 2 = x ^ 3 + 1 := by rw [hyline]; exact hP
  have hs : x ^ 2 + x * u + u ^ 2 = l ^ 2 * (x + u) + 2 * l * b := by
    have hh := slope_pair_relation x y u w hP hQ hn
    change x ^ 2 + x * u + u ^ 2 = l * (y + w) at hh
    rw [hwline] at hh
    dsimp [b] at hh ⊢
    linear_combination hh
  have hprod : y * w * Y = l ^ 3 - b ^ 3 := by
    have hh := chord_ordinate_product x u l b hc hs
    rw [hyline, ← hwline] at hh
    dsimp [Y, R]
    linear_combination -hh
  have hnum : x * w * Y + u * y * Y - R * y * w = 3 * l ^ 2 := by
    have hh := chord_parameter_numerator x u l b hc hs
    rw [hyline, ← hwline] at hh
    exact hh
  have hnl : n * l = -m := by change m + n * l = 0 at hslope; linear_combination hslope
  have hnb : n * b = 1 := by
    dsimp [b]
    change m + n * l = 0 at hslope
    linear_combination hline - x * hslope
  have hunitprod : n ^ 3 * (y * w * Y) = -(1 + m ^ 3) := by
    rw [hprod]
    calc
      n ^ 3 * (l ^ 3 - b ^ 3) = (n * l) ^ 3 - (n * b) ^ 3 := by ring
      _ = -(1 + m ^ 3) := by rw [hnl, hnb]; ring
  have hY : Y ≠ 0 := by
    intro hz
    have hh : -(1 + m ^ 3) = 0 := by simpa only [hz, mul_zero] using hunitprod.symm
    exact hunit (neg_eq_zero.mp hh)
  have hlsq : n ^ 2 * l ^ 2 = m ^ 2 := by
    calc
      n ^ 2 * l ^ 2 = (n * l) ^ 2 := by ring
      _ = m ^ 2 := by rw [hnl]; ring
  have hden : y * w * Y ≠ 0 := mul_ne_zero (mul_ne_zero hy hw) hY
  have hratio : 3 * l ^ 2 / (y * w * Y) = -(3 * m ^ 2 * n / (1 + m ^ 3)) := by
    rw [← neg_div]
    apply (div_eq_div_iff hden hunit).mpr
    linear_combination 3 * l ^ 2 * hunitprod - 3 * n * (y * w * Y) * hlsq
  have hts : x / y + u / w - R / Y = 3 * l ^ 2 / (y * w * Y) := by
    field_simp [hy, hw, hY]
    linear_combination hnum
  have hT : R / Y = x / y + u / w + 3 * m ^ 2 * n / (1 + m ^ 3) := by
    rw [hratio] at hts
    linear_combination -hts
  have hline3 : m * R - n * Y = 1 := by
    dsimp [Y]
    change m + n * l = 0 at hslope
    linear_combination R * hslope + hnb
  have hV : 1 / Y = m * (R / Y) - n := by
    apply (div_eq_iff hY).mpr
    field_simp [hY]
    linear_combination -hline3
  have hxsum : (Cell.E6 F).toAffine.addX x u l = R := by
    simp [WeierstrassCurve.Affine.addX, Cell.E6, R]
  have hysum : (Cell.E6 F).toAffine.addY x u y l = Y := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, Cell.negY_E6]
    rw [hxsum]
    dsimp [Y, b]
    ring
  have hn' : ¬(x = u ∧ y = (Cell.E6 F).toAffine.negY u w) := by
    simpa only [Cell.negY_E6] using hn
  simp only [Cell.point, WeierstrassCurve.Affine.Point.mk]
  rw [WeierstrassCurve.Affine.Point.add_some hn']
  change (Cell.E6 F).toAffine.addY x u y l ≠ 0 ∧
    (Cell.E6 F).toAffine.addX x u l / (Cell.E6 F).toAffine.addY x u y l = _ ∧
      1 / (Cell.E6 F).toAffine.addY x u y l =
        m * ((Cell.E6 F).toAffine.addX x u l / (Cell.E6 F).toAffine.addY x u y l) - n
  rw [hxsum, hysum]
  exact ⟨hY, hT, hV⟩

end RegularChord

section LocalAddition

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

omit [DecidableEq F] in
theorem chart_affine_line (x y u w : F) (hP : y ^ 2 = x ^ 3 + 1)
    (hQ : w ^ 2 = u ^ 3 + 1) (hy : y ≠ 0) (hw : w ≠ 0)
    (hd : chartD (1 / y) (1 / w) ≠ 0) :
    chartM (x / y) (u / w) (1 / y) (1 / w) * x +
      chartN (x / y) (u / w) (1 / y) (1 / w) * y = 1 ∧
    chartM (x / y) (u / w) (1 / y) (1 / w) * u +
      chartN (x / y) (u / w) (1 / y) (1 / w) * w = 1 := by
  have ht := local_curve (Cell.point x y hP) hy
  have hu := local_curve (Cell.point u w hQ) hw
  obtain ⟨h₁, h₂⟩ := chart_line (x / y) (u / w) (1 / y) (1 / w) ht hu hd
  let m := chartM (x / y) (u / w) (1 / y) (1 / w)
  let n := chartN (x / y) (u / w) (1 / y) (1 / w)
  change m * (x / y) + n = 1 / y at h₁
  change m * (u / w) + n = 1 / w at h₂
  change m * x + n * y = 1 ∧ m * u + n * w = 1
  constructor
  · field_simp [hy] at h₁
    linear_combination h₁
  · field_simp [hw] at h₂
    linear_combination h₂

theorem chart_affine_slope (x y u w : F) (hP : y ^ 2 = x ^ 3 + 1)
    (hQ : w ^ 2 = u ^ 3 + 1) (hy : y ≠ 0) (hw : w ≠ 0)
    (hn : ¬(x = u ∧ y = -w)) (hd : chartD (1 / y) (1 / w) ≠ 0) :
    chartM (x / y) (u / w) (1 / y) (1 / w) +
      chartN (x / y) (u / w) (1 / y) (1 / w) *
        (Cell.E6 F).toAffine.slope x u y w = 0 := by
  by_cases hx : x = u
  · have he : y = w := WeierstrassCurve.Affine.Y_eq_of_Y_ne
      ((Cell.equation_E6_iff x y).mpr hP) ((Cell.equation_E6_iff u w).mpr hQ)
      hx (by simpa only [Cell.negY_E6] using fun h => hn ⟨hx, h⟩)
    have hyy : y ≠ (Cell.E6 F).toAffine.negY x y := by
      simp only [Cell.negY_E6]
      intro h
      exact hn ⟨hx, by simpa only [← he] using h⟩
    have hl : (Cell.E6 F).toAffine.slope x x y y = 3 * (x / y) ^ 2 / (2 * (1 / y)) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyy]
      simp only [Cell.negY_E6]
      simp only [Cell.E6, zero_mul, add_zero, sub_zero]
      field_simp [hy]
      ring
    rw [← hx, ← he, hl]
    apply chart_tangent_slope_relation (x / y) (1 / y) (local_curve (Cell.point x y hP) hy)
      (one_div_ne_zero hy)
    simpa only [← he] using hd
  · obtain ⟨h₁, h₂⟩ := chart_affine_line x y u w hP hQ hy hw hd
    let m := chartM (x / y) (u / w) (1 / y) (1 / w)
    let n := chartN (x / y) (u / w) (1 / y) (1 / w)
    change m * x + n * y = 1 at h₁
    change m * u + n * w = 1 at h₂
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    change m + n * ((y - w) / (x - u)) = 0
    field_simp [sub_ne_zero.mpr hx]
    linear_combination h₁ - h₂

/-- A regular addition law on the actual elliptic group, including zero,
opposite and tangent inputs.  Its two denominators both equal one at the
identity.  In particular, it supplies continuity there without imposing a
topology on a replacement group. -/
theorem add_local_coordinates (P Q : (Cell.E6 F).toAffine.Point)
    (hP : InChart P) (hQ : InChart Q)
    (hd : chartD (localV P) (localV Q) ≠ 0)
    (hm : 1 + chartM (localT P) (localT Q) (localV P) (localV Q) ^ 3 ≠ 0) :
    InChart (P + Q) ∧
      localT (P + Q) = chartAddT (localT P) (localT Q) (localV P) (localV Q) ∧
      localV (P + Q) = chartAddV (localT P) (localT Q) (localV P) (localV Q) := by
  cases P with
  | zero =>
      change InChart Q ∧ localT Q = chartAddT 0 (localT Q) 0 (localV Q) ∧
        localV Q = chartAddV 0 (localT Q) 0 (localV Q)
      obtain ⟨ht, hv⟩ := chart_zero_left (localT Q) (localV Q) (local_curve Q hQ) hd
      exact ⟨hQ, ht.symm, hv.symm⟩
  | some x y hxy =>
      cases Q with
      | zero =>
          change InChart (.some x y hxy) ∧
            localT (.some x y hxy) = chartAddT (x / y) 0 (1 / y) 0 ∧
            localV (.some x y hxy) = chartAddV (x / y) 0 (1 / y) 0
          obtain ⟨ht, hv⟩ := chart_zero_right (localT (.some x y hxy))
            (localV (.some x y hxy)) (local_curve _ hP) hd
          exact ⟨hP, ht.symm, hv.symm⟩
      | some u w huw =>
          have hy : y ≠ 0 := hP
          have hw : w ≠ 0 := hQ
          have hcP := (Cell.equation_E6_iff x y).mp hxy.1
          have hcQ := (Cell.equation_E6_iff u w).mp huw.1
          by_cases hn : x = u ∧ y = -w
          · have hwneg : w = -y := by linear_combination hn.2
            have htQ : u / w = -(x / y) := by rw [← hn.1, hwneg, div_neg]
            have hvQ : 1 / w = -(1 / y) := by rw [hwneg, div_neg]
            have hsum : (.some x y hxy : (Cell.E6 F).toAffine.Point) + .some u w huw = 0 :=
              WeierstrassCurve.Affine.Point.add_of_Y_eq hn.1 (by
                simpa only [Cell.negY_E6] using hn.2)
            have hd' : chartD (1 / y) (-(1 / y)) ≠ 0 := by
              simpa only [localV, hvQ] using hd
            obtain ⟨ht, hv⟩ := chart_opposite (x / y) (1 / y) (local_curve _ hP) hd'
            rw [hsum]
            simp only [InChart, localT, localV, htQ, hvQ]
            exact ⟨trivial, ht.symm, hv.symm⟩
          · have hl := (chart_affine_line x y u w hcP hcQ hy hw hd).1
            have hs := chart_affine_slope x y u w hcP hcQ hy hw hn hd
            obtain ⟨hchart, ht, hv⟩ := affine_add_regular x y u w
              (chartM (x / y) (u / w) (1 / y) (1 / w))
              (chartN (x / y) (u / w) (1 / y) (1 / w)) hcP hcQ hy hw hn hl hs hm
            refine ⟨hchart, ht, ?_⟩
            change localV (Cell.point x y hcP + Cell.point u w hcQ) =
              chartAddV (x / y) (u / w) (1 / y) (1 / w)
            rw [hv, ht]
            rfl

end LocalAddition

section Limits

variable {F A : Type*} [NormedField F] [CharZero F] [DecidableEq F]

/-- Convergence to the actual elliptic identity, expressed in its regular
chart.  No topology on an auxiliary or replacement elliptic group is assumed. -/
structure TendsToIdentity (P : A → (Cell.E6 F).toAffine.Point) (l : Filter A) : Prop where
  chart : ∀ᶠ a in l, InChart (P a)
  t : Tendsto (fun a => localT (P a)) l (𝓝 0)
  v : Tendsto (fun a => localV (P a)) l (𝓝 0)

theorem TendsToIdentity.add {P Q : A → (Cell.E6 F).toAffine.Point} {l : Filter A}
    (hP : TendsToIdentity P l) (hQ : TendsToIdentity Q l) :
    TendsToIdentity (fun a => P a + Q a) l := by
  have hD : Tendsto (fun a => chartD (localV (P a)) (localV (Q a))) l (𝓝 1) := by
    simpa [chartD] using
      ((((tendsto_const_nhds (x := (1 : F))).sub (hP.v.pow 2)).sub
        (hP.v.mul hQ.v)).sub (hQ.v.pow 2))
  have hM : Tendsto (fun a => chartM (localT (P a)) (localT (Q a))
      (localV (P a)) (localV (Q a))) l (𝓝 0) := by
    simpa [chartM, div_eq_mul_inv] using
      ((((hP.t.pow 2).add (hP.t.mul hQ.t)).add (hQ.t.pow 2)).mul (hD.inv₀ one_ne_zero))
  have hN : Tendsto (fun a => chartN (localT (P a)) (localT (Q a))
      (localV (P a)) (localV (Q a))) l (𝓝 0) := by
    simpa [chartN] using hP.v.sub (hM.mul hP.t)
  have hDen : Tendsto (fun a => 1 + chartM (localT (P a)) (localT (Q a))
      (localV (P a)) (localV (Q a)) ^ 3) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : F))).add (hM.pow 3)
  have hT : Tendsto (fun a => chartAddT (localT (P a)) (localT (Q a))
      (localV (P a)) (localV (Q a))) l (𝓝 0) := by
    simpa [chartAddT] using
      (hP.t.add hQ.t).add
        (((((tendsto_const_nhds (x := (3 : F))).mul (hM.pow 2)).mul hN)).div hDen one_ne_zero)
  have hV : Tendsto (fun a => chartAddV (localT (P a)) (localT (Q a))
      (localV (P a)) (localV (Q a))) l (𝓝 0) := by
    simpa [chartAddV] using (hM.mul hT).sub hN
  have hc : ∀ᶠ a in l, InChart (P a + Q a) ∧
      localT (P a + Q a) = chartAddT (localT (P a)) (localT (Q a)) (localV (P a)) (localV (Q a)) ∧
      localV (P a + Q a) = chartAddV (localT (P a)) (localT (Q a)) (localV (P a)) (localV (Q a)) := by
    filter_upwards [hP.chart, hQ.chart, hD.eventually_ne one_ne_zero,
      hDen.eventually_ne one_ne_zero] with a hpa hqa hda hdena
    exact add_local_coordinates (P a) (Q a) hpa hqa hda hdena
  exact ⟨hc.mono (fun _ h => h.1), hT.congr' (hc.mono (fun _ h => h.2.1.symm)),
    hV.congr' (hc.mono (fun _ h => h.2.2.symm))⟩

omit [CharZero F] [DecidableEq F] in
theorem TendsToIdentity.neg {P : A → (Cell.E6 F).toAffine.Point} {l : Filter A}
    (hP : TendsToIdentity P l) : TendsToIdentity (fun a => -P a) l := by
  refine ⟨hP.chart.mono (fun a h => (inChart_neg (P a)).mpr h), ?_, ?_⟩
  · simpa only [localT_neg, neg_zero] using hP.t.neg
  · simpa only [localV_neg, neg_zero] using hP.v.neg

omit [CharZero F] [DecidableEq F] in
theorem TendsToIdentity.readout {P : A → (Cell.E6 F).toAffine.Point} {l : Filter A}
    (hP : TendsToIdentity P l) : Tendsto (fun a => curveReadout (P a)) l (𝓝 1) := by
  have hr : Tendsto (fun a => (1 - localV (P a)) / (1 + localV (P a))) l (𝓝 1) := by
    simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x := (1 : F))).sub hP.v).mul
      (((tendsto_const_nhds (x := (1 : F))).add hP.v).inv₀ (by simp))
  exact hr.congr' (hP.chart.mono fun a h => (curveReadout_chart (P a) h).symm)

end Limits

section PhysicalMarks

open Langlands.RadicalField

local instance : DecidableEq M3 := Classical.decEq M3

theorem markOrdinate_neg {x : ℚ} (hx : 5 ≤ x) (i : Fin 4) : markOrdinate x i < 0 := by
  fin_cases i <;> dsimp [markOrdinate] <;> linarith

theorem mark_inChart {x : ℚ} (hx : 5 ≤ x) (i : Fin 4) : InChart (mark x i) := by
  change (markOrdinate x i : M3) ≠ 0
  exact Rat.cast_ne_zero.mpr (markOrdinate_neg hx i).ne

theorem mark_cube_ratio_bound {x : ℚ} (hx : 5 ≤ x) (i : Fin 4) :
    (markCube x i : ℝ) / |(markOrdinate x i : ℝ)| ^ 3 ≤ 100 / (x : ℝ) := by
  have hxR : (5 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hy : (markOrdinate x i : ℝ) < 0 := by exact_mod_cast markOrdinate_neg hx i
  rw [abs_of_neg hy]
  apply (div_le_div_iff₀ (pow_pos (neg_pos.mpr hy) 3) hx0).mpr
  have hx3 : (0 : ℝ) ≤ (x : ℝ) ^ 3 := pow_nonneg hx0.le 3
  fin_cases i <;> norm_num [markCube, markOrdinate] <;>
    nlinarith [sq_nonneg (x : ℝ)]

theorem mark_inverse_ordinate_bound {x : ℚ} (hx : 5 ≤ x) (i : Fin 4) :
    1 / |(markOrdinate x i : ℝ)| ≤ 10 / (x : ℝ) := by
  have hxR : (5 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hy : (markOrdinate x i : ℝ) < 0 := by exact_mod_cast markOrdinate_neg hx i
  rw [abs_of_neg hy]
  apply (div_le_div_iff₀ (neg_pos.mpr hy) hx0).mpr
  fin_cases i <;> norm_num [markOrdinate] <;> linarith

theorem norm_rat (q : ℚ) : ‖(q : M3)‖ = |(q : ℝ)| := Complex.norm_ratCast q

theorem conjugate_mark_t_cube (σ : M3 ≃ₐ[K] M3) (x : ℚ) (i : Fin 4) :
    localT (Cell.conjugateHom σ.toRingEquiv (mark x i)) ^ 3 =
      ((markCube x i / markOrdinate x i ^ 3 : ℚ) : M3) := by
  rw [localT_conjugate, ← map_pow]
  change σ ((generator (markCube x i) / (markOrdinate x i : M3)) ^ 3) = _
  simp only [div_pow, generator_cube, map_div₀, map_ratCast,
    ← Rat.cast_pow, Rat.cast_div]

theorem norm_conjugate_mark_t_cube (σ : M3 ≃ₐ[K] M3) {x : ℚ} (hx : 5 ≤ x) (i : Fin 4) :
    ‖localT (Cell.conjugateHom σ.toRingEquiv (mark x i))‖ ^ 3 ≤ 100 / (x : ℝ) := by
  rw [← norm_pow, conjugate_mark_t_cube, norm_rat, Rat.cast_div, Rat.cast_pow, abs_div, abs_pow]
  rw [abs_of_pos (by exact_mod_cast markCube_pos hx i)]
  exact mark_cube_ratio_bound hx i

theorem norm_conjugate_mark_v (σ : M3 ≃ₐ[K] M3) {x : ℚ} (hx : 5 ≤ x) (i : Fin 4) :
    ‖localV (Cell.conjugateHom σ.toRingEquiv (mark x i))‖ ≤ 10 / (x : ℝ) := by
  rw [localV_conjugate]
  change ‖σ (1 / (markOrdinate x i : M3))‖ ≤ _
  simp only [map_div₀, map_one, map_ratCast, norm_div, norm_one, norm_rat]
  exact mark_inverse_ordinate_bound hx i

/-- Height tends to infinity while the second parameter remains arbitrary.
An eventual assertion for this filter is uniform over that whole parameter. -/
def uniformHeightFilter (B : Type*) : Filter (ℕ × B) := comap Prod.fst atTop

theorem eventually_uniformHeight_iff {B : Type*} (P : ℕ → B → Prop) :
    (∀ᶠ p in uniformHeightFilter B, P p.1 p.2) ↔
      ∃ H : ℕ, ∀ n ≥ H, ∀ b : B, P n b := by
  unfold uniformHeightFilter
  rw [eventually_comap]
  constructor
  · intro h
    have hh : ∀ᶠ n in (atTop : Filter ℕ), ∀ b : B, P n b :=
      h.mono (fun n hn b => hn (n, b) rfl)
    exact eventually_atTop.mp hh
  · rintro ⟨H, hH⟩
    have hh : ∀ᶠ n in (atTop : Filter ℕ), ∀ b : B, P n b :=
      eventually_atTop.mpr ⟨H, hH⟩
    exact hh.mono fun n hn p hp => by simpa only [hp] using hn p.2

abbrev EisensteinAut := M3 ≃ₐ[K] M3

def conjugateMarkFamily (i : Fin 4) (p : ℕ × EisensteinAut) : (Cell.E6 M3).toAffine.Point :=
  Cell.conjugateHom p.2.toRingEquiv (mark (p.1 : ℚ) i)

/-- Each actual mark tends to the actual identity uniformly over all
Eisenstein-fixing automorphisms. -/
theorem conjugate_mark_tends_to_identity (i : Fin 4) :
    TendsToIdentity (conjugateMarkFamily i) (uniformHeightFilter EisensteinAut) := by
  let l := uniformHeightFilter EisensteinAut
  have hnat : Tendsto (Prod.fst : ℕ × EisensteinAut → ℕ) l atTop := tendsto_comap
  have hreal : Tendsto (fun p : ℕ × EisensteinAut => (p.1 : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hnat
  have h5 : ∀ᶠ p in l, (5 : ℚ) ≤ (p.1 : ℚ) := by
    change ∀ᶠ p in uniformHeightFilter EisensteinAut, (5 : ℚ) ≤ (p.1 : ℚ)
    apply (eventually_uniformHeight_iff (B := EisensteinAut)
      (fun n _ => (5 : ℚ) ≤ (n : ℚ))).mpr
    exact ⟨5, fun n hn _ => by exact_mod_cast hn⟩
  have hcube : Tendsto (fun p => ‖localT (conjugateMarkFamily i p)‖ ^ 3) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) 3)
      (h5.mono fun p hp => ?_) (hreal.const_div_atTop 100)
    simpa only [conjugateMarkFamily, Rat.cast_natCast] using norm_conjugate_mark_t_cube p.2 hp i
  have ht : Tendsto (fun p => localT (conjugateMarkFamily i p)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh := (tendsto_order.mp hcube).2 (ε ^ 3) (pow_pos hε 3)
    filter_upwards [hh] with p hp
    have hlt : ‖localT (conjugateMarkFamily i p)‖ < ε :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by decide : 3 ≠ 0)).mp hp
    simpa only [Real.dist_eq, sub_zero, abs_norm] using hlt
  have hv : Tendsto (fun p => localV (conjugateMarkFamily i p)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (h5.mono fun p hp => ?_) (hreal.const_div_atTop 10)
    simpa only [conjugateMarkFamily, Rat.cast_natCast] using norm_conjugate_mark_v p.2 hp i
  refine ⟨?_, ht, hv⟩
  exact h5.mono fun p hp => (inChart_conjugate p.2.toRingEquiv _).mpr (mark_inChart hp i)

def conjugateSeamFamily (p : ℕ × EisensteinAut) : (Cell.E6 M3).toAffine.Point :=
  Cell.conjugateHom p.2.toRingEquiv (seamPoint (p.1 : ℚ))

theorem conjugate_seam_tends_to_identity :
    TendsToIdentity conjugateSeamFamily (uniformHeightFilter EisensteinAut) := by
  have h₀ := conjugate_mark_tends_to_identity 0
  have h₁ := conjugate_mark_tends_to_identity 1
  have h₂ := conjugate_mark_tends_to_identity 2
  have h₃ := conjugate_mark_tends_to_identity 3
  have he : conjugateSeamFamily = fun p =>
      (conjugateMarkFamily 0 p + conjugateMarkFamily 1 p) +
        -conjugateMarkFamily 2 p + -conjugateMarkFamily 3 p := by
    funext p
    simp only [conjugateSeamFamily, seamPoint, AddMonoidHom.map_add, AddMonoidHom.map_neg,
      conjugateMarkFamily, sub_eq_add_neg]
  rw [he]
  exact ((h₀.add h₁).add h₂.neg).add h₃.neg

theorem curveReadout_eq_pointReadout (P : (Cell.E6 M3).toAffine.Point) :
    curveReadout P = pointReadout P := by cases P <;> rfl

theorem conjugate_factor_tends_to_one :
    Tendsto (fun p : ℕ × EisensteinAut => p.2 (seamFactor (p.1 : ℚ)))
      (uniformHeightFilter EisensteinAut) (𝓝 1) := by
  have h := conjugate_seam_tends_to_identity.readout
  have he : (fun p => curveReadout (conjugateSeamFamily p)) =
      (fun p : ℕ × EisensteinAut => p.2 (seamFactor (p.1 : ℚ))) := by
    funext p
    unfold conjugateSeamFamily
    rw [curveReadout_eq_pointReadout]
    exact pointReadout_map p.2.toRingEquiv _
  rw [← he]
  exact h

/-- The original seam factor tends to one uniformly over every actual
embedding.  The assertion uses actual integral middles and the full group,
with no finite phase model and no assumed one-site error estimate. -/
theorem original_factor_uniform_near_one (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, 5 ≤ H ∧ ∀ x : ℕ, H ≤ x → ∀ σ : M3 ≃ₐ[K] M3,
      ‖(σ (seamFactor (x : ℚ)) : ℂ) - 1‖ < ε := by
  have hn : Tendsto (fun p : ℕ × EisensteinAut => ‖p.2 (seamFactor (p.1 : ℚ)) - 1‖)
      (uniformHeightFilter EisensteinAut) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      (conjugate_factor_tends_to_one.sub (tendsto_const_nhds (x := (1 : M3)))).norm
  have hh := (tendsto_order.mp hn).2 ε hε
  obtain ⟨N, hN⟩ := (eventually_uniformHeight_iff (B := EisensteinAut)
    (fun n σ => ‖σ (seamFactor (n : ℚ)) - 1‖ < ε)).mp hh
  refine ⟨max N 5, le_max_right _ _, ?_⟩
  intro x hx σ
  exact hN x ((le_max_left N 5).trans hx) σ

end PhysicalMarks

end Langlands.SeamNearOne
