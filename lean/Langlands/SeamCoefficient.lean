import Langlands.Seam
import Langlands.Cell
import Langlands.Amplitude
import Langlands.BrauerSpectrumSupport
import Langlands.SeamNearOne

/-!
# Local coordinates and leading constants for the seam spectrum

The four coefficients are built from the actual real marks in `Langlands.Seam`.
The identities in this file do not assume an elliptic logarithm, Kummer
independence, or that the coefficients of the complete seam product survive.
-/

noncomputable section

open scoped BigOperators Matrix Topology ComplexConjugate Classical

namespace Langlands.SeamCoefficient

open Filter Langlands.Seam Langlands.Amplitude Langlands.RadicalField

local instance : DecidableEq RadicalField.M3 := Classical.decEq RadicalField.M3

/-! ## Local coordinate at the identity of the actual elliptic curve -/

/-- In the chart `Y ≠ 0`, write `t = X / Y`, `v = 1 / Y`.  The exact
equation of `E6` becomes `v = t³ + v³`. -/
theorem local_chart_equation {F : Type*} [Field F] (X Y : F)
    (h : Y ^ 2 = X ^ 3 + 1) (hY : Y ≠ 0) :
    1 / Y = (X / Y) ^ 3 + (1 / Y) ^ 3 := by
  field_simp
  linear_combination h

/-- The source readout, expressed in the same regular chart. -/
theorem local_chart_readout {F : Type*} [Field F] (Y : F) (hY : Y ≠ 0)
    (hY1 : Y + 1 ≠ 0) :
    Cell.readout Y = (1 - 1 / Y) / (1 + 1 / Y) := by
  unfold Cell.readout
  field_simp

/-- The exact difference from the value `1` at the identity. -/
theorem local_chart_readout_sub_one {F : Type*} [Field F] (Y : F)
    (hY : Y ≠ 0) (hY1 : Y + 1 ≠ 0) :
    Cell.readout Y - 1 = -2 * (1 / Y) / (1 + 1 / Y) := by
  rw [local_chart_readout Y hY hY1]
  field_simp
  ring

/-- Division-free secant formula in the chart `v = t³ + v³`.  It remains
valid at coincident parameters, where the usual difference quotient would
have an artificial pole. -/
theorem local_chord_difference {F : Type*} [CommRing F] (t u v w : F)
    (ht : v = t ^ 3 + v ^ 3) (hu : w = u ^ 3 + w ^ 3) :
    (v - w) * (1 - v ^ 2 - v * w - w ^ 2) =
      (t - u) * (t ^ 2 + t * u + u ^ 2) := by
  linear_combination ht - hu

/-- A symmetric numerator for the same chord's intercept. -/
theorem local_chord_intercept_numerator {F : Type*} [CommRing F] (t u v w : F)
    (ht : v = t ^ 3 + v ^ 3) :
    v * (1 - v ^ 2 - v * w - w ^ 2) -
      t * (t ^ 2 + t * u + u ^ 2) =
        -(t * u * (t + u) + v * w * (v + w)) := by
  linear_combination ht

/-- The local chord slope is regular at a generic coincident input. -/
def localChordSlope {F : Type*} [Field F] (t u v w : F) : F :=
  (t ^ 2 + t * u + u ^ 2) / (1 - v ^ 2 - v * w - w ^ 2)

theorem local_chord_slope {F : Type*} [Field F] (t u v w : F)
    (ht : v = t ^ 3 + v ^ 3) (hu : w = u ^ 3 + w ^ 3)
    (hd : 1 - v ^ 2 - v * w - w ^ 2 ≠ 0) :
    v - w = localChordSlope t u v w * (t - u) := by
  unfold localChordSlope
  field_simp
  linear_combination local_chord_difference t u v w ht hu

/-- The Vieta identity for the intersection of a line `v = m t + n`
with the actual local cubic.  It is an identity even before imposing the
point equations or nonvanishing of a denominator. -/
theorem local_chord_vieta_identity {F : Type*} [CommRing F] (m n t u z : F) :
    (t - u) * (z ^ 3 + (m * z + n) ^ 3 - (m * z + n)) =
      (t - u) * (z - t) * (z - u) *
          ((1 + m ^ 3) * (z + t + u) + 3 * m ^ 2 * n) +
        (z - u) * (t ^ 3 + (m * t + n) ^ 3 - (m * t + n)) -
        (z - t) * (u ^ 3 + (m * u + n) ^ 3 - (m * u + n)) := by
  ring

/-- For three distinct line intersections, Vieta gives the local parameter
of the reflected third point.  The separate hypotheses make the scope of
this chart calculation explicit. -/
theorem local_chord_vieta {F : Type*} [Field F] (m n t u z : F)
    (ht : t ^ 3 + (m * t + n) ^ 3 - (m * t + n) = 0)
    (hu : u ^ 3 + (m * u + n) ^ 3 - (m * u + n) = 0)
    (hz : z ^ 3 + (m * z + n) ^ 3 - (m * z + n) = 0)
    (htu : t ≠ u) (hzt : z ≠ t) (hzu : z ≠ u) (hm : 1 + m ^ 3 ≠ 0) :
    -z = t + u + 3 * m ^ 2 * n / (1 + m ^ 3) := by
  have hp := local_chord_vieta_identity m n t u z
  rw [ht, hu, hz] at hp
  simp only [mul_zero, sub_zero, add_zero] at hp
  have hprod : (t - u) * (z - t) * (z - u) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr htu) (sub_ne_zero.mpr hzt))
      (sub_ne_zero.mpr hzu)
  have hq : (1 + m ^ 3) * (z + t + u) + 3 * m ^ 2 * n = 0 :=
    (mul_eq_zero.mp hp.symm).resolve_left hprod
  have he : -z - (t + u) = 3 * m ^ 2 * n / (1 + m ^ 3) := by
    apply (eq_div_iff hm).mpr
    linear_combination -hq
  linear_combination he

/-- The actual affine addition formula reflects the third point on the
line `m X + n Y = 1`. -/
theorem affine_sum_on_chord {F : Type*} [Field F] [DecidableEq F]
    (X₁ Y₁ X₂ Y₂ m n : F) (hx : X₁ ≠ X₂)
    (h₁ : m * X₁ + n * Y₁ = 1) (h₂ : m * X₂ + n * Y₂ = 1) :
    m * ((Cell.E6 F).toAffine.addX X₁ X₂
          ((Cell.E6 F).toAffine.slope X₁ X₂ Y₁ Y₂)) -
      n * ((Cell.E6 F).toAffine.addY X₁ X₂ Y₁
          ((Cell.E6 F).toAffine.slope X₁ X₂ Y₁ Y₂)) = 1 := by
  let l := (Y₁ - Y₂) / (X₁ - X₂)
  have hl : m + n * l = 0 := by
    dsimp [l]
    field_simp
    linear_combination h₁ - h₂
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  change m * ((Cell.E6 F).toAffine.addX X₁ X₂ l) -
    n * ((Cell.E6 F).toAffine.addY X₁ X₂ Y₁ l) = 1
  have hy : (Cell.E6 F).toAffine.addY X₁ X₂ Y₁ l =
      -(l * ((Cell.E6 F).toAffine.addX X₁ X₂ l - X₁) + Y₁) := by
    simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, Cell.E6]
  rw [hy]
  linear_combination ((Cell.E6 F).toAffine.addX X₁ X₂ l - X₁) * hl + h₁

/-- The chord identity above applies to Mathlib's actual elliptic-curve
point sum, not merely to a separately defined coordinate model. -/
theorem point_sum_on_chord {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (X₁ Y₁ X₂ Y₂ m n : F) (hP : Y₁ ^ 2 = X₁ ^ 3 + 1)
    (hQ : Y₂ ^ 2 = X₂ ^ 3 + 1) (hx : X₁ ≠ X₂)
    (h₁ : m * X₁ + n * Y₁ = 1) (h₂ : m * X₂ + n * Y₂ = 1) :
    match Cell.point X₁ Y₁ hP + Cell.point X₂ Y₂ hQ with
    | .zero => False
    | .some X Y _ => m * X - n * Y = 1 := by
  simp only [Cell.point, WeierstrassCurve.Affine.Point.mk]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  exact affine_sum_on_chord X₁ Y₁ X₂ Y₂ m n hx h₁ h₂

def sumX {F : Type*} [Field F] [DecidableEq F] (X₁ Y₁ X₂ Y₂ : F) : F :=
  (Cell.E6 F).toAffine.addX X₁ X₂ ((Cell.E6 F).toAffine.slope X₁ X₂ Y₁ Y₂)

def sumY {F : Type*} [Field F] [DecidableEq F] (X₁ Y₁ X₂ Y₂ : F) : F :=
  (Cell.E6 F).toAffine.addY X₁ X₂ Y₁ ((Cell.E6 F).toAffine.slope X₁ X₂ Y₁ Y₂)

def chordM {F : Type*} [Field F] (X₁ Y₁ X₂ Y₂ : F) : F :=
  localChordSlope (X₁ / Y₁) (X₂ / Y₂) (1 / Y₁) (1 / Y₂)

def chordN {F : Type*} [Field F] (X₁ Y₁ X₂ Y₂ : F) : F :=
  1 / Y₁ - chordM X₁ Y₁ X₂ Y₂ * (X₁ / Y₁)

theorem point_sum_coordinates {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (X₁ Y₁ X₂ Y₂ : F) (hP : Y₁ ^ 2 = X₁ ^ 3 + 1)
    (hQ : Y₂ ^ 2 = X₂ ^ 3 + 1) (hx : X₁ ≠ X₂) :
    Cell.xCoord (Cell.point X₁ Y₁ hP + Cell.point X₂ Y₂ hQ) = sumX X₁ Y₁ X₂ Y₂ ∧
      Cell.yCoord (Cell.point X₁ Y₁ hP + Cell.point X₂ Y₂ hQ) = sumY X₁ Y₁ X₂ Y₂ := by
  simp only [Cell.point, WeierstrassCurve.Affine.Point.mk]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  exact ⟨rfl, rfl⟩

/-- Exact local addition law for an actual Mathlib point sum in a generic
affine chord chart.  All possible chart and repeated-intersection failures
are explicit; no high-altitude assertion is used. -/
theorem point_sum_local_parameter {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (X₁ Y₁ X₂ Y₂ : F) (hP : Y₁ ^ 2 = X₁ ^ 3 + 1)
    (hQ : Y₂ ^ 2 = X₂ ^ 3 + 1) (hx : X₁ ≠ X₂) (hy₁ : Y₁ ≠ 0) (hy₂ : Y₂ ≠ 0)
    (hd : 1 - (1 / Y₁) ^ 2 - (1 / Y₁) * (1 / Y₂) - (1 / Y₂) ^ 2 ≠ 0)
    (hy₃ : sumY X₁ Y₁ X₂ Y₂ ≠ 0) (htu : X₁ / Y₁ ≠ X₂ / Y₂)
    (hzt : -(sumX X₁ Y₁ X₂ Y₂ / sumY X₁ Y₁ X₂ Y₂) ≠ X₁ / Y₁)
    (hzu : -(sumX X₁ Y₁ X₂ Y₂ / sumY X₁ Y₁ X₂ Y₂) ≠ X₂ / Y₂)
    (hm : 1 + chordM X₁ Y₁ X₂ Y₂ ^ 3 ≠ 0) :
    Cell.xCoord (Cell.point X₁ Y₁ hP + Cell.point X₂ Y₂ hQ) /
      Cell.yCoord (Cell.point X₁ Y₁ hP + Cell.point X₂ Y₂ hQ) =
      X₁ / Y₁ + X₂ / Y₂ + 3 * chordM X₁ Y₁ X₂ Y₂ ^ 2 *
        chordN X₁ Y₁ X₂ Y₂ / (1 + chordM X₁ Y₁ X₂ Y₂ ^ 3) := by
  let t := X₁ / Y₁
  let u := X₂ / Y₂
  let v := 1 / Y₁
  let w := 1 / Y₂
  let m := chordM X₁ Y₁ X₂ Y₂
  let n := chordN X₁ Y₁ X₂ Y₂
  let X₃ := sumX X₁ Y₁ X₂ Y₂
  let Y₃ := sumY X₁ Y₁ X₂ Y₂
  let z := -(X₃ / Y₃)
  have hc₁ : v = t ^ 3 + v ^ 3 := local_chart_equation X₁ Y₁ hP hy₁
  have hc₂ : w = u ^ 3 + w ^ 3 := local_chart_equation X₂ Y₂ hQ hy₂
  have hs : v - w = m * (t - u) := local_chord_slope t u v w hc₁ hc₂ hd
  have hl₁ : m * t + n = v := by dsimp [n, chordN, t, v, m]; ring
  have hl₂ : m * u + n = w := by
    dsimp [n, chordN, t, v, m] at *
    linear_combination hs
  have hline₁ : m * X₁ + n * Y₁ = 1 := by
    have h := hl₁
    dsimp [t, v] at h
    field_simp at h
    simpa only [mul_comm Y₁ n] using h
  have hline₂ : m * X₂ + n * Y₂ = 1 := by
    have h := hl₂
    dsimp [u, w] at h
    field_simp at h
    simpa only [mul_comm Y₂ n] using h
  have hsumline : m * X₃ - n * Y₃ = 1 :=
    affine_sum_on_chord X₁ Y₁ X₂ Y₂ m n hx hline₁ hline₂
  have hsumcurve : Y₃ ^ 2 = X₃ ^ 3 + 1 := by
    apply (Cell.equation_E6_iff X₃ Y₃).mp
    exact WeierstrassCurve.Affine.equation_add
      ((Cell.equation_E6_iff X₁ Y₁).mpr hP)
      ((Cell.equation_E6_iff X₂ Y₂).mpr hQ) (fun h => hx h.1)
  have hc₃ := local_chart_equation X₃ Y₃ hsumcurve hy₃
  have hY₃ : Y₃ ≠ 0 := hy₃
  have hl₃ : m * z + n = -(1 / Y₃) := by
    dsimp [z]
    field_simp [hY₃]
    linear_combination -hsumline
  have hr₁ : t ^ 3 + (m * t + n) ^ 3 - (m * t + n) = 0 := by
    rw [hl₁]
    linear_combination -hc₁
  have hr₂ : u ^ 3 + (m * u + n) ^ 3 - (m * u + n) = 0 := by
    rw [hl₂]
    linear_combination -hc₂
  have hr₃ : z ^ 3 + (m * z + n) ^ 3 - (m * z + n) = 0 := by
    rw [hl₃]
    dsimp [z]
    rw [show (-(X₃ / Y₃)) ^ 3 = -((X₃ / Y₃) ^ 3) by ring,
      show (-(1 / Y₃)) ^ 3 = -((1 / Y₃) ^ 3) by ring]
    linear_combination hc₃
  have hv := local_chord_vieta m n t u z hr₁ hr₂ hr₃ htu hzt hzu hm
  obtain ⟨hx₃, hy₃'⟩ := point_sum_coordinates X₁ Y₁ X₂ Y₂ hP hQ hx
  rw [hx₃, hy₃']
  change X₃ / Y₃ = t + u + 3 * m ^ 2 * n / (1 + m ^ 3)
  simpa only [z, neg_neg] using hv

/-- The regular local-chord expression for the parameter of a sum. -/
def localChordSum {F : Type*} [Field F] (t u v w : F) : F :=
  let m := localChordSlope t u v w
  let n := v - m * t
  t + u + 3 * m ^ 2 * n / (1 + m ^ 3)

theorem tendsto_field_div_apply {α F : Type*} [NormedField F] (L : Filter α)
    {f g : α → F} {a b : F} (hf : Tendsto f L (𝓝 a)) (hg : Tendsto g L (𝓝 b))
    (hb : b ≠ 0) : Tendsto (fun x => f x / g x) L (𝓝 (a / b)) := by
  have h := hf.div hg hb
  refine h.congr fun x => ?_
  simp only [Pi.div_apply]

/-- The local chord law is additive to first order under arbitrary scaling.
This uses ordinary limits and remains valid if the leading sum vanishes. -/
theorem localChordSum_first_order {α F : Type*} [NormedField F] (L : Filter α)
    (s t u v w : α → F) (a b : F)
    (ht : Tendsto t L (𝓝 0)) (hu : Tendsto u L (𝓝 0))
    (hv : Tendsto v L (𝓝 0)) (hw : Tendsto w L (𝓝 0))
    (ha : Tendsto (fun x => s x * t x) L (𝓝 a))
    (hb : Tendsto (fun x => s x * u x) L (𝓝 b)) :
    Tendsto (fun x => s x * localChordSum (t x) (u x) (v x) (w x)) L (𝓝 (a + b)) := by
  have hone : Tendsto (fun _ : α => (1 : F)) L (𝓝 1) := tendsto_const_nhds
  have hd : Tendsto (fun x => 1 - v x ^ 2 - v x * w x - w x ^ 2) L (𝓝 1) := by
    simpa using (((hone.sub (hv.pow 2)).sub (hv.mul hw)).sub (hw.pow 2))
  have hnum : Tendsto (fun x => t x ^ 2 + t x * u x + u x ^ 2) L (𝓝 0) := by
    simpa using ((ht.pow 2).add (ht.mul hu)).add (hu.pow 2)
  have hm : Tendsto (fun x => localChordSlope (t x) (u x) (v x) (w x)) L (𝓝 0) := by
    simpa only [localChordSlope, zero_div] using
      tendsto_field_div_apply L hnum hd (by norm_num : (1 : F) ≠ 0)
  have hscaledNum : Tendsto
      (fun x => (s x * t x) * t x + (s x * t x) * u x + (s x * u x) * u x)
      L (𝓝 0) := by
    simpa using ((ha.mul ht).add (ha.mul hu)).add (hb.mul hu)
  have hscaled : Tendsto
      (fun x => s x * localChordSlope (t x) (u x) (v x) (w x)) L (𝓝 0) := by
    have h := tendsto_field_div_apply L hscaledNum hd (by norm_num : (1 : F) ≠ 0)
    convert h using 1
    · funext x
      simp only [localChordSlope, div_eq_mul_inv]
      ring
    · norm_num
  have hn : Tendsto
      (fun x => v x - localChordSlope (t x) (u x) (v x) (w x) * t x) L (𝓝 0) := by
    simpa using hv.sub (hm.mul ht)
  have hd' : Tendsto
      (fun x => 1 + localChordSlope (t x) (u x) (v x) (w x) ^ 3) L (𝓝 1) := by
    simpa using hone.add (hm.pow 3)
  have herrAux : Tendsto
      (fun x => 3 * (((s x * localChordSlope (t x) (u x) (v x) (w x)) *
        localChordSlope (t x) (u x) (v x) (w x)) *
        (v x - localChordSlope (t x) (u x) (v x) (w x) * t x)) /
          (1 + localChordSlope (t x) (u x) (v x) (w x) ^ 3)) L (𝓝 0) := by
    have h := tendsto_field_div_apply L (((hscaled.mul hm).mul hn).const_mul (3 : F)) hd'
      (by norm_num : (1 : F) ≠ 0)
    simpa using h
  have herr : Tendsto
      (fun x => s x * (3 * localChordSlope (t x) (u x) (v x) (w x) ^ 2 *
        (v x - localChordSlope (t x) (u x) (v x) (w x) * t x) /
          (1 + localChordSlope (t x) (u x) (v x) (w x) ^ 3))) L (𝓝 0) := by
    convert herrAux using 1
    · funext x
      simp only [div_eq_mul_inv]
      ring
  have h := (ha.add hb).add herr
  convert h using 1
  · funext x
    dsimp [localChordSum]
    ring
  · simp

/-- Scaled first-order parameters add for actual Mathlib elliptic points.
The regular chart law includes cancellation, tangency, and the identity. -/
theorem point_scaled_parameter_add {α F : Type*} [NormedField F] [CharZero F]
    [DecidableEq F] (L : Filter α) (s : α → F)
    (P Q : α → (Cell.E6 F).toAffine.Point) (a b : F)
    (hP : SeamNearOne.TendsToIdentity P L) (hQ : SeamNearOne.TendsToIdentity Q L)
    (ha : Tendsto (fun x => s x * SeamNearOne.localT (P x)) L (𝓝 a))
    (hb : Tendsto (fun x => s x * SeamNearOne.localT (Q x)) L (𝓝 b)) :
    Tendsto (fun x => s x * SeamNearOne.localT (P x + Q x)) L (𝓝 (a + b)) := by
  have hd : Tendsto (fun x => SeamNearOne.chartD
      (SeamNearOne.localV (P x)) (SeamNearOne.localV (Q x))) L (𝓝 1) := by
    simpa [SeamNearOne.chartD] using
      ((((tendsto_const_nhds (x := (1 : F))).sub (hP.v.pow 2)).sub
        (hP.v.mul hQ.v)).sub (hQ.v.pow 2))
  have hm : Tendsto (fun x => SeamNearOne.chartM (SeamNearOne.localT (P x))
      (SeamNearOne.localT (Q x)) (SeamNearOne.localV (P x))
      (SeamNearOne.localV (Q x))) L (𝓝 0) := by
    have hnum := ((hP.t.pow 2).add (hP.t.mul hQ.t)).add (hQ.t.pow 2)
    have h := tendsto_field_div_apply L hnum hd (by norm_num : (1 : F) ≠ 0)
    simpa [SeamNearOne.chartM] using h
  have hden : Tendsto (fun x => 1 + SeamNearOne.chartM (SeamNearOne.localT (P x))
      (SeamNearOne.localT (Q x)) (SeamNearOne.localV (P x))
      (SeamNearOne.localV (Q x)) ^ 3) L (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : F))).add (hm.pow 3)
  have hvalid : ∀ᶠ x in L, SeamNearOne.localT (P x + Q x) =
      localChordSum (SeamNearOne.localT (P x)) (SeamNearOne.localT (Q x))
        (SeamNearOne.localV (P x)) (SeamNearOne.localV (Q x)) := by
    filter_upwards [hP.chart, hQ.chart, hd.eventually_ne one_ne_zero,
      hden.eventually_ne one_ne_zero] with x hp hq hd' hden'
    have h := (SeamNearOne.add_local_coordinates (P x) (Q x) hp hq hd' hden').2.1
    change SeamNearOne.localT (P x + Q x) = localChordSum
      (SeamNearOne.localT (P x)) (SeamNearOne.localT (Q x))
      (SeamNearOne.localV (P x)) (SeamNearOne.localV (Q x)) at h
    exact h
  have h := localChordSum_first_order L s
    (fun x => SeamNearOne.localT (P x)) (fun x => SeamNearOne.localT (Q x))
    (fun x => SeamNearOne.localV (P x)) (fun x => SeamNearOne.localV (Q x))
    a b hP.t hQ.t hP.v hQ.v ha hb
  refine h.congr' ?_
  filter_upwards [hvalid] with x hx
  rw [hx]

/-- Iterating the regular point law preserves all four leading source
parameters, without assuming that any partial leading sum is nonzero. -/
theorem four_point_scaled_parameter {α F : Type*} [NormedField F] [CharZero F]
    [DecidableEq F] (L : Filter α) (s : α → F)
    (P : Fin 4 → α → (Cell.E6 F).toAffine.Point) (c : Fin 4 → F)
    (hP : ∀ i, SeamNearOne.TendsToIdentity (P i) L)
    (hc : ∀ i, Tendsto (fun x => s x * SeamNearOne.localT (P i x)) L (𝓝 (c i))) :
    Tendsto (fun x => s x * SeamNearOne.localT
      (P 0 x + P 1 x + P 2 x + P 3 x)) L (𝓝 (c 0 + c 1 + c 2 + c 3)) := by
  have h₀₁ := point_scaled_parameter_add L s (P 0) (P 1) (c 0) (c 1)
    (hP 0) (hP 1) (hc 0) (hc 1)
  have h₀₁₂ := point_scaled_parameter_add L s (fun x => P 0 x + P 1 x) (P 2)
    (c 0 + c 1) (c 2) ((hP 0).add (hP 1)) (hP 2) h₀₁ (hc 2)
  exact point_scaled_parameter_add L s (fun x => P 0 x + P 1 x + P 2 x) (P 3)
    (c 0 + c 1 + c 2) (c 3) (((hP 0).add (hP 1)).add (hP 2)) (hP 3) h₀₁₂ (hc 3)

/-! ## The four nonzero constants -/

/-- Signed leading local parameters in the source's order
`P₁ + P₂ - P₃ - P₄`. -/
def leading (i : Fin 4) : ℝ :=
  ![-Cell.positiveCubeRoot (9 / 2), -Cell.positiveCubeRoot (1 / 3),
    Cell.positiveCubeRoot (5 / 2), Cell.positiveCubeRoot (7 / 3)] i

/-- Cubes identify these constants exactly, with no numerical approximation. -/
theorem leading_cube (i : Fin 4) :
    leading i ^ 3 = (![-9 / 2, -1 / 3, 5 / 2, 7 / 3] : Fin 4 → ℝ) i := by
  have h₀ := Cell.positiveCubeRoot_cube (x := (9 : ℝ) / 2) (by norm_num)
  have h₁ := Cell.positiveCubeRoot_cube (x := (1 : ℝ) / 3) (by norm_num)
  have h₂ := Cell.positiveCubeRoot_cube (x := (5 : ℝ) / 2) (by norm_num)
  have h₃ := Cell.positiveCubeRoot_cube (x := (7 : ℝ) / 3) (by norm_num)
  fin_cases i
  · change (-Cell.positiveCubeRoot ((9 : ℝ) / 2)) ^ 3 = (-9) / 2
    rw [show (-Cell.positiveCubeRoot ((9 : ℝ) / 2)) ^ 3 =
      -(Cell.positiveCubeRoot ((9 : ℝ) / 2) ^ 3) by ring, h₀]
    ring
  · change (-Cell.positiveCubeRoot ((1 : ℝ) / 3)) ^ 3 = (-1) / 3
    rw [show (-Cell.positiveCubeRoot ((1 : ℝ) / 3)) ^ 3 =
      -(Cell.positiveCubeRoot ((1 : ℝ) / 3) ^ 3) by ring, h₁]
    ring
  · exact h₂
  · exact h₃

theorem leading_ne_zero (i : Fin 4) : leading i ≠ 0 := by
  intro hi
  have h := leading_cube i
  rw [hi] at h
  fin_cases i <;> norm_num at h

theorem leading_add_ne_zero (i j : Fin 4) (hij : i ≠ j) :
    leading i + leading j ≠ 0 := by
  intro h
  have hsum : leading i ^ 3 + leading j ^ 3 = 0 := by
    have hi : leading i = -leading j := eq_neg_of_add_eq_zero_left h
    rw [hi]
    ring
  rw [leading_cube i, leading_cube j] at hsum
  fin_cases i <;> fin_cases j
  all_goals norm_num at *

/-- The coefficient predicted for a ratio of distinct mark characters. -/
def leadingCoefficient (i j : Fin 4) : ℝ :=
  -3 * leading i * leading j * (leading i + leading j)

theorem leadingCoefficient_ne_zero (i j : Fin 4) (hij : i ≠ j) :
    leadingCoefficient i j ≠ 0 := by
  unfold leadingCoefficient
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (leading_ne_zero i))
    (leading_ne_zero j)) (leading_add_ne_zero i j hij)

/-! ## The leading constants come from the physical mark coordinates -/

/-- The rational radicand in the actual product is the real radicand used
for the source mark. -/
theorem actual_mark_radicand (x : ℚ) (i : Fin 4) :
    (BrauerSpectrumSupport.markCube x i : ℝ) =
      markRadicand (seamU (x : ℝ) i) (seamV (x : ℝ) i) := by
  have hgap : seamV (x : ℝ) i - seamU (x : ℝ) i =
      -(![9, 1, 5, 7] : Fin 4 → ℝ) i := by
    have h := seam_gap (x : ℝ) i
    linarith
  rw [markRadicand, hgap]
  fin_cases i <;>
    norm_num [BrauerSpectrumSupport.markCube, seamU, seamV, B, C, D, Z] <;> ring

/-- The rational ordinate in the actual product is the ordinate of the
same physical real mark. -/
theorem actual_mark_ordinate (x : ℚ) (i : Fin 4) :
    (BrauerSpectrumSupport.markOrdinate x i : ℝ) =
      markY (seamU (x : ℝ) i) (seamV (x : ℝ) i) := by
  have hgap : seamV (x : ℝ) i - seamU (x : ℝ) i =
      -(![9, 1, 5, 7] : Fin 4 → ℝ) i := by
    have h := seam_gap (x : ℝ) i
    linarith
  rw [markY, hgap]
  fin_cases i <;>
    norm_num [BrauerSpectrumSupport.markOrdinate, seamU, seamV, B, C, D, Z] <;> ring

/-- The distinguished radical used by the actual seam product is exactly
the positive real abscissa of the corresponding physical mark. -/
theorem actual_mark_abscissa (x : ℚ) (hx : 5 ≤ x) (i : Fin 4) :
    ((RadicalField.generator (BrauerSpectrumSupport.markCube x i) : RadicalField.M3) : ℂ) =
      (markX (seamU (x : ℝ) i) (seamV (x : ℝ) i) : ℂ) := by
  have hq : (0 : ℝ) ≤ (BrauerSpectrumSupport.markCube x i : ℝ) := by
    exact_mod_cast (BrauerSpectrumSupport.markCube_pos hx i).le
  change RadicalField.rationalRadical (BrauerSpectrumSupport.markCube x i) = _
  unfold RadicalField.rationalRadical RadicalField.realRationalCubeRoot
  rw [if_pos hq]
  change (Cell.positiveCubeRoot (BrauerSpectrumSupport.markCube x i : ℝ) : ℂ) =
    (Seam.cubeRoot (markRadicand (seamU (x : ℝ) i) (seamV (x : ℝ) i)) : ℂ)
  rw [actual_mark_radicand]
  rfl

/-- `X/Y` for each physical mark, with the signs of the complete difference. -/
def signedLocalParameter (x : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 ∨ i = 1 then
    markX (seamU x i) (seamV x i) / markY (seamU x i) (seamV x i)
  else - (markX (seamU x i) (seamV x i) / markY (seamU x i) (seamV x i))

/-- A rational expression for the cube of the signed parameter; it uses
the original physical `markX` and `markY`, not an independent model. -/
theorem signedLocalParameter_cube (x : ℝ) (hx : 5 ≤ x) (i : Fin 4) :
    signedLocalParameter x i ^ 3 =
      (if i = 0 ∨ i = 1 then 1 else -1) *
        (markRadicand (seamU x i) (seamV x i) /
          markY (seamU x i) (seamV x i) ^ 3) := by
  obtain ⟨hu, hv, hne⟩ := seam_inputs x hx i
  have hc := markX_cubed hu hv hne
  unfold signedLocalParameter
  split_ifs
  · simp only [div_pow, hc, one_mul]
  · rw [show (-(markX (seamU x i) (seamV x i) /
        markY (seamU x i) (seamV x i))) ^ 3 =
        -((markX (seamU x i) (seamV x i) /
          markY (seamU x i) (seamV x i)) ^ 3) by ring, div_pow, hc]
    ring

/-- The four exact scaled-cube expressions in the variable `u = 1/x`. -/
def scaledCube (u : ℝ) : Fin 4 → ℝ :=
  ![-36 * (1 + u) * (1 + 10 * u) / (2 + 11 * u) ^ 3,
    -3 * (1 + u) * (3 + u) / (3 + 2 * u) ^ 3,
    20 * (1 + 10 * u) * (1 + 5 * u) / (2 + 15 * u) ^ 3,
    21 * (1 + 5 * u) * (3 + u) / (3 + 8 * u) ^ 3]

theorem scaledCube_zero (i : Fin 4) : scaledCube 0 i = leading i ^ 3 := by
  rw [leading_cube]
  fin_cases i <;> norm_num [scaledCube]

/-- This is an identity for the literal source marks, valid for every real
middle at least `5`; the four coordinates require no analytic logarithm. -/
theorem scaled_parameter_cube (x : ℝ) (hx : 5 ≤ x) (i : Fin 4) :
    x * signedLocalParameter x i ^ 3 = scaledCube (1 / x) i := by
  have hxp : 0 < x := by linarith
  have hx0 : x ≠ 0 := by linarith
  have h₀ : 2 * x + 11 ≠ 0 := by linarith
  have h₁ : 3 * x + 2 ≠ 0 := by linarith
  have h₂ : 2 * x + 15 ≠ 0 := by linarith
  have h₃ : 3 * x + 8 ≠ 0 := by linarith
  have h₀' : 2 + 11 / x ≠ 0 := by positivity
  have h₁' : 3 + 2 / x ≠ 0 := by positivity
  have h₂' : 2 + 15 / x ≠ 0 := by positivity
  have h₃' : 3 + 8 / x ≠ 0 := by positivity
  rw [signedLocalParameter_cube x hx i]
  fin_cases i <;> norm_num [scaledCube, markRadicand, markY, seamU, seamV, B, C, D, Z]
  all_goals (field_simp [hx0, h₀, h₁, h₂, h₃, h₀', h₁', h₂', h₃']; ring)

set_option maxHeartbeats 800000 in
/-- The actual signed parameter cubes have exactly the four displayed
leading constants. -/
theorem signed_parameter_cube_limit (i : Fin 4) :
    Tendsto (fun x : ℝ => x * signedLocalParameter x i ^ 3) atTop (𝓝 (leading i ^ 3)) := by
  have hcontinuous : ContinuousAt (fun u : ℝ => scaledCube u i) 0 := by
    fin_cases i <;> simp only [scaledCube] <;> fun_prop (disch := norm_num)
  have hlim : Tendsto (fun x : ℝ => scaledCube (1 / x) i) atTop
      (𝓝 (leading i ^ 3)) := by
    rw [← scaledCube_zero]
    apply hcontinuous.tendsto.comp
    change Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0)
    have he : (fun x : ℝ => 1 / x) = fun x : ℝ => x⁻¹ := by
      funext x
      exact one_div x
    rw [he]
    exact tendsto_inv_atTop_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx
  exact (scaled_parameter_cube x hx i).symm

/-- The real cube is a topological embedding; this recovers the sign of a
local parameter from its cubed limit without a separate logarithm. -/
theorem real_cube_embedding : Topology.IsEmbedding (fun y : ℝ => y ^ 3) := by
  have hsurj : Function.Surjective (fun y : ℝ => y ^ 3) := by
    intro y
    by_cases hy : 0 ≤ y
    · exact ⟨Cell.positiveCubeRoot y, Cell.positiveCubeRoot_cube hy⟩
    · have hneg : 0 ≤ -y := by linarith
      refine ⟨-Cell.positiveCubeRoot (-y), ?_⟩
      change (-Cell.positiveCubeRoot (-y)) ^ 3 = y
      rw [show (-Cell.positiveCubeRoot (-y)) ^ 3 =
        -(Cell.positiveCubeRoot (-y) ^ 3) by ring, Cell.positiveCubeRoot_cube hneg]
      ring
  have hrange : Set.range (fun y : ℝ => y ^ 3) = Set.univ := Set.range_eq_univ.mpr hsurj
  apply (show Odd 3 by decide).strictMono_pow.isEmbedding_of_ordConnected
  rw [hrange]
  exact Set.ordConnected_univ

/-- The signed physical mark parameters themselves have the exact
`x^(-1/3)` leading constants used in the six-ratio cubic. -/
theorem signed_parameter_limit (i : Fin 4) :
    Tendsto (fun x : ℝ => Cell.positiveCubeRoot x * signedLocalParameter x i)
      atTop (𝓝 (leading i)) := by
  apply real_cube_embedding.tendsto_nhds_iff.mpr
  refine (signed_parameter_cube_limit i).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, mul_pow, Cell.positiveCubeRoot_cube hx]

/-! ## The readout logarithm needs only a first derivative -/

/-- A scaled first derivative, valid even when the argument repeatedly
equals the base point.  The continuous extended divided difference avoids
dividing by the argument. -/
theorem scaled_derivative_limit {α : Type*} (L : Filter α) (f : ℂ → ℂ)
    (d c : ℂ) (hf : HasDerivAt f d 0) (s v : α → ℂ)
    (hv : Tendsto v L (𝓝 0)) (hsv : Tendsto (fun x => s x * v x) L (𝓝 c)) :
    Tendsto (fun x => s x * (f (v x) - f 0)) L (𝓝 (c * d)) := by
  have hd : Tendsto (dslope f 0) (𝓝 0) (𝓝 d) := by
    have h := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto
    simpa only [dslope_same, hf.deriv] using h
  have he (x : α) : s x * (f (v x) - f 0) =
      (s x * v x) * dslope f 0 (v x) := by
    have h := sub_smul_dslope f 0 (v x)
    simp only [sub_zero, smul_eq_mul] at h
    rw [← h]
    ring
  have h := hsv.mul (hd.comp hv)
  refine h.congr fun x => ?_
  exact (he x).symm

/-- The analytic logarithm of the source readout in the local chart. -/
def chartLog (v : ℂ) : ℂ := Complex.log ((1 - v) / (1 + v))

theorem chartLog_derivative : HasDerivAt chartLog (-2) 0 := by
  have hnum : HasDerivAt (fun v : ℂ => 1 - v) (0 - 1) 0 :=
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))
  have hden : HasDerivAt (fun v : ℂ => 1 + v) (0 + 1) 0 :=
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).add (hasDerivAt_id (0 : ℂ))
  have hmap : HasDerivAt (fun v : ℂ => (1 - v) / (1 + v)) (-2) 0 := by
    have hdiv := hnum.div hden (by norm_num : (1 : ℂ) + 0 ≠ 0)
    have hval : ((0 - 1 : ℂ) * (1 + 0) - (1 - 0) * (0 + 1)) / (1 + 0) ^ 2 = -2 := by norm_num
    rwa [hval] at hdiv
  have hlog : HasDerivAt Complex.log 1 ((1 - (0 : ℂ)) / (1 + 0)) := by
    have h1 : (1 - (0 : ℂ)) / (1 + 0) = 1 := by norm_num
    rw [h1]
    simpa using Complex.hasDerivAt_log Complex.one_mem_slitPlane
  have hcomp : HasDerivAt chartLog (1 * -2) 0 := HasDerivAt.comp (0 : ℂ) hlog hmap
  rwa [one_mul] at hcomp

/-- The scaled logarithmic modulus of the literal readout depends only on
the scaled local ordinate. -/
theorem scaled_readout_log_limit {α : Type*} (L : Filter α) (s : α → ℝ)
    (v : α → ℂ) (c : ℂ) (hv : Tendsto v L (𝓝 0))
    (hsv : Tendsto (fun x => (s x : ℂ) * v x) L (𝓝 c)) :
    Tendsto (fun x => s x * Real.log ‖(1 - v x) / (1 + v x)‖) L
      (𝓝 (-2 * c.re)) := by
  have hc := scaled_derivative_limit L chartLog (-2) c chartLog_derivative
    (fun x => (s x : ℂ)) v hv hsv
  have hc' : Tendsto (fun x => (s x : ℂ) * chartLog (v x)) L (𝓝 (c * (-2))) := by
    simpa [chartLog] using hc
  have hr := (Complex.continuous_re.tendsto (c * (-2))).comp hc'
  convert hr using 1
  · funext x
    change s x * Real.log ‖(1 - v x) / (1 + v x)‖ = ((s x : ℂ) * chartLog (v x)).re
    simp [chartLog, Complex.log_re]
  all_goals (simp [Complex.mul_re]; ring)

/-- The cubic curve equation converts a scaled parameter limit into the
scaled inverse-ordinate limit. -/
theorem scaled_chart_ordinate_limit {α : Type*} (L : Filter α)
    (r t v : α → ℂ) (c : ℂ) (hv : Tendsto v L (𝓝 0))
    (hrt : Tendsto (fun x => r x * t x) L (𝓝 c))
    (hc : ∀ᶠ x in L, v x = t x ^ 3 + v x ^ 3) :
    Tendsto (fun x => r x ^ 3 * v x) L (𝓝 (c ^ 3)) := by
  have hone : Tendsto (fun _ : α => (1 : ℂ)) L (𝓝 1) := tendsto_const_nhds
  have hd : Tendsto (fun x => 1 - v x ^ 2) L (𝓝 1) := by
    simpa using hone.sub (hv.pow 2)
  have hlim : Tendsto (fun x => (r x * t x) ^ 3 / (1 - v x ^ 2)) L (𝓝 (c ^ 3)) := by
    simpa only [Pi.pow_apply, div_one] using
      tendsto_field_div_apply L (hrt.pow 3) hd (by norm_num : (1 : ℂ) ≠ 0)
  refine hlim.congr' ?_
  filter_upwards [hc, hd.eventually (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0))]
    with x hx hdx
  have ht : t x ^ 3 = v x * (1 - v x ^ 2) := by linear_combination -hx
  rw [mul_pow, ht]
  field_simp [hdx]

/-- A first-order limit for the sum's local parameter already gives the
exact leading coefficient of its original logarithmic readout. -/
theorem scaled_readout_log_of_parameter_limit {α : Type*} (L : Filter α)
    (s : α → ℝ) (r t v : α → ℂ) (c : ℂ)
    (hv : Tendsto v L (𝓝 0)) (hrt : Tendsto (fun x => r x * t x) L (𝓝 c))
    (hc : ∀ᶠ x in L, v x = t x ^ 3 + v x ^ 3)
    (hs : ∀ᶠ x in L, (s x : ℂ) = r x ^ 3) :
    Tendsto (fun x => s x * Real.log ‖(1 - v x) / (1 + v x)‖) L
      (𝓝 (-2 * (c ^ 3).re)) := by
  have h := scaled_chart_ordinate_limit L r t v c hv hrt hc
  have hvscaled : Tendsto (fun x => (s x : ℂ) * v x) L (𝓝 (c ^ 3)) := by
    refine h.congr' ?_
    filter_upwards [hs] with x hx
    rw [hx]
  exact scaled_readout_log_limit L s v (c ^ 3) hv hvscaled

/-! ## Normalize the actual Kummer phases by a common CM rotation -/

section PhaseNormalization

variable {G : Type*} [AddCommGroup G]

/-- One of the three actual CM phases in the rational-cubic field. -/
def phaseRoot (e : ZMod 3) : RadicalField.M3 := RadicalField.zeta ^ e.val

theorem phaseRoot_cube (e : ZMod 3) : phaseRoot e ^ 3 = 1 := by
  unfold phaseRoot
  calc
    (RadicalField.zeta ^ e.val) ^ 3 = (RadicalField.zeta ^ 3) ^ e.val := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = 1 := by rw [RadicalField.zeta_primitive.pow_eq_one, one_pow]

theorem phaseRoot_surjective (z : RadicalField.M3) (hz : z ^ 3 = 1) :
    ∃ e : ZMod 3, phaseRoot e = z := by
  obtain ⟨k, hk, he⟩ := RadicalField.zeta_primitive.eq_pow_of_pow_eq_one hz
  refine ⟨(k : ZMod 3), ?_⟩
  simpa only [phaseRoot, ZMod.val_natCast_of_lt hk] using he

def phaseMark (x : ℚ) (i : Fin 4) (e : ZMod 3) :
    (Cell.E6 RadicalField.M3).toAffine.Point :=
  Cell.rho (phaseRoot e) (phaseRoot_cube e) (BrauerSpectrumSupport.mark x i)

def phaseSeamPoint (x : ℚ) (p : Fin 4 → ZMod 3) :
    (Cell.E6 RadicalField.M3).toAffine.Point :=
  phaseMark x 0 (p 0) + phaseMark x 1 (p 1) -
    phaseMark x 2 (p 2) - phaseMark x 3 (p 3)

theorem conjugate_sub {F : Type*} [Field F] [CharZero F]
    (σ : F ≃+* F) (P Q : (Cell.E6 F).toAffine.Point) :
    Cell.conjugate σ (P - Q) = Cell.conjugate σ P - Cell.conjugate σ Q := by
  have hn : Cell.conjugate σ (-Q) = -Cell.conjugate σ Q := by
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      Cell.conjugate σ (-Q) + Cell.conjugate σ Q = Cell.conjugate σ (-Q + Q) :=
        (Cell.conjugate_add σ (-Q) Q).symm
      _ = 0 := by rw [neg_add_cancel]; rfl
  rw [sub_eq_add_neg, Cell.conjugate_add, hn, sub_eq_add_neg]


/-- Every actual conjugate of a literal source factor is one of the
`3⁴` explicitly rotated physical point sums. -/
theorem factorProfile_phase_coverage (ρ : BrauerSpectrumSupport.KummerAction G)
    (x : ℚ) (hx : 5 ≤ x) (g : G) :
    ∃ p : Fin 4 → ZMod 3,
      (∀ i, phaseRoot (p i) =
        BrauerSpectrumSupport.radicalPhase ρ (BrauerSpectrumSupport.markCube x i) g) ∧
      BrauerSpectrumSupport.factorProfile ρ x g =
        (BrauerSpectrumSupport.pointReadout (phaseSeamPoint x p) : ℂ) := by
  classical
  let σ := ρ (Multiplicative.ofAdd g)
  have hexists (i : Fin 4) : ∃ e : ZMod 3, phaseRoot e =
      BrauerSpectrumSupport.radicalPhase ρ (BrauerSpectrumSupport.markCube x i) g :=
    phaseRoot_surjective _ (BrauerSpectrumSupport.radicalPhase_cube ρ _
      (BrauerSpectrumSupport.markCube_pos hx i).ne' g)
  choose p hp using hexists
  have hmark (i : Fin 4) : Cell.conjugate σ.toRingEquiv (BrauerSpectrumSupport.mark x i) =
      phaseMark x i (p i) := by
    change Cell.conjugateHom σ.toRingEquiv (BrauerSpectrumSupport.mark x i) = _
    rw [BrauerSpectrumSupport.mark_phase_action ρ x hx i g]
    simp only [phaseMark, hp i]
  have hpoint : Cell.conjugate σ.toRingEquiv (BrauerSpectrumSupport.seamPoint x) =
      phaseSeamPoint x p := by
    unfold BrauerSpectrumSupport.seamPoint phaseSeamPoint
    rw [conjugate_sub, conjugate_sub, Cell.conjugate_add, hmark 0, hmark 1, hmark 2, hmark 3]
  refine ⟨p, hp, ?_⟩
  have he := congrArg BrauerSpectrumSupport.pointReadout hpoint
  change BrauerSpectrumSupport.pointReadout
      (Cell.conjugateHom σ.toRingEquiv (BrauerSpectrumSupport.seamPoint x)) = _ at he
  rw [BrauerSpectrumSupport.pointReadout_map] at he
  change (σ (BrauerSpectrumSupport.pointReadout (BrauerSpectrumSupport.seamPoint x)) : ℂ) = _
  exact congrArg (fun z : RadicalField.M3 => (z : ℂ)) he

theorem readout_rho (ζ : RadicalField.M3) (hζ : ζ ^ 3 = 1)
    (P : (Cell.E6 RadicalField.M3).toAffine.Point) :
    BrauerSpectrumSupport.pointReadout (Cell.rho ζ hζ P) =
      BrauerSpectrumSupport.pointReadout P := by
  cases P <;> rfl

theorem rho_comp {F : Type*} [Field F] [CharZero F]
    (a b : F) (ha : a ^ 3 = 1) (hb : b ^ 3 = 1)
    (P : (Cell.E6 F).toAffine.Point) :
    Cell.rho a ha (Cell.rho b hb P) =
      Cell.rho (a * b) (by rw [mul_pow, ha, hb, one_mul]) P := by
  cases P with
  | zero => rfl
  | some X Y h =>
      simp only [Cell.rho, Cell.point, WeierstrassCurve.Affine.Point.mk,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨by ring, trivial⟩

theorem rho_sub {F : Type*} [Field F] [CharZero F]
    (a : F) (ha : a ^ 3 = 1) (P Q : (Cell.E6 F).toAffine.Point) :
    Cell.rho a ha (P - Q) = Cell.rho a ha P - Cell.rho a ha Q := by
  have hn : Cell.rho a ha (-Q) = -Cell.rho a ha Q := by
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      Cell.rho a ha (-Q) + Cell.rho a ha Q = Cell.rho a ha (-Q + Q) :=
        (Cell.rho_add a ha (-Q) Q).symm
      _ = 0 := by rw [neg_add_cancel]; rfl
  rw [sub_eq_add_neg, Cell.rho_add, hn, sub_eq_add_neg]


def normalizedPhase (ρ : BrauerSpectrumSupport.KummerAction G)
    (x : ℚ) (i : Fin 4) (g : G) : RadicalField.M3 :=
  BrauerSpectrumSupport.radicalPhase ρ (BrauerSpectrumSupport.markCube x i) g /
    BrauerSpectrumSupport.radicalPhase ρ (BrauerSpectrumSupport.markCube x 0) g

theorem normalizedPhase_cube (ρ : BrauerSpectrumSupport.KummerAction G)
    (x : ℚ) (hx : 5 ≤ x) (i : Fin 4) (g : G) :
    normalizedPhase ρ x i g ^ 3 = 1 := by
  unfold normalizedPhase
  rw [div_pow, BrauerSpectrumSupport.radicalPhase_cube ρ _
    (BrauerSpectrumSupport.markCube_pos hx i).ne' g,
    BrauerSpectrumSupport.radicalPhase_cube ρ _
      (BrauerSpectrumSupport.markCube_pos hx 0).ne' g]
  norm_num

def normalizedMark (ρ : BrauerSpectrumSupport.KummerAction G)
    (x : ℚ) (hx : 5 ≤ x) (i : Fin 4) (g : G) :
    (Cell.E6 RadicalField.M3).toAffine.Point :=
  Cell.rho (normalizedPhase ρ x i g) (normalizedPhase_cube ρ x hx i g)
    (BrauerSpectrumSupport.mark x i)

def normalizedSeamPoint (ρ : BrauerSpectrumSupport.KummerAction G)
    (x : ℚ) (hx : 5 ≤ x) (g : G) : (Cell.E6 RadicalField.M3).toAffine.Point :=
  normalizedMark ρ x hx 0 g + normalizedMark ρ x hx 1 g -
    normalizedMark ρ x hx 2 g - normalizedMark ρ x hx 3 g

/-- Dividing every mark phase by the first phase leaves the literal seam
factor unchanged, because the readout is CM-rotation invariant. -/
theorem factorProfile_normalized (ρ : BrauerSpectrumSupport.KummerAction G)
    (x : ℚ) (hx : 5 ≤ x) (g : G) :
    BrauerSpectrumSupport.factorProfile ρ x g =
      (BrauerSpectrumSupport.pointReadout (normalizedSeamPoint ρ x hx g) : ℂ) := by
  let σ := ρ (Multiplicative.ofAdd g)
  let q := BrauerSpectrumSupport.radicalPhase ρ (BrauerSpectrumSupport.markCube x 0) g
  have hq : q ^ 3 = 1 := BrauerSpectrumSupport.radicalPhase_cube ρ _
    (BrauerSpectrumSupport.markCube_pos hx 0).ne' g
  let a := q⁻¹
  have ha : a ^ 3 = 1 := by dsimp [a]; rw [inv_pow, hq, inv_one]
  have hmark (i : Fin 4) :
      Cell.rho a ha (Cell.conjugateHom σ.toRingEquiv (BrauerSpectrumSupport.mark x i)) =
        normalizedMark ρ x hx i g := by
    rw [BrauerSpectrumSupport.mark_phase_action ρ x hx i g]
    rw [rho_comp]
    unfold normalizedMark normalizedPhase
    congr 1
    dsimp [a, q]
    ring
  have hpoint : Cell.rho a ha
      (Cell.conjugateHom σ.toRingEquiv (BrauerSpectrumSupport.seamPoint x)) =
      normalizedSeamPoint ρ x hx g := by
    unfold BrauerSpectrumSupport.seamPoint
    change Cell.rho a ha (Cell.conjugate σ.toRingEquiv
      (BrauerSpectrumSupport.mark x 0 + BrauerSpectrumSupport.mark x 1 -
        BrauerSpectrumSupport.mark x 2 - BrauerSpectrumSupport.mark x 3)) = _
    rw [conjugate_sub, conjugate_sub, Cell.conjugate_add, rho_sub, rho_sub, Cell.rho_add]
    change Cell.rho a ha (Cell.conjugateHom σ.toRingEquiv (BrauerSpectrumSupport.mark x 0)) +
      Cell.rho a ha (Cell.conjugateHom σ.toRingEquiv (BrauerSpectrumSupport.mark x 1)) -
      Cell.rho a ha (Cell.conjugateHom σ.toRingEquiv (BrauerSpectrumSupport.mark x 2)) -
      Cell.rho a ha (Cell.conjugateHom σ.toRingEquiv (BrauerSpectrumSupport.mark x 3)) = _
    unfold normalizedSeamPoint
    rw [hmark 0, hmark 1, hmark 2, hmark 3]
  have heval := congrArg BrauerSpectrumSupport.pointReadout hpoint
  rw [readout_rho, BrauerSpectrumSupport.pointReadout_map] at heval
  change (σ (BrauerSpectrumSupport.pointReadout (BrauerSpectrumSupport.seamPoint x)) : ℂ) = _
  exact congrArg (fun z : RadicalField.M3 => (z : ℂ)) heval

end PhaseNormalization

/-! ## Cubic Fourier projection on the full projective phase space -/

abbrev PhaseSpace := Fin 3 → ZMod 3

/-- The four vertices after dividing all mark characters by the first one.
The three nonzero vertices are an independent basis. -/
def vertices : Fin 4 → PhaseSpace :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The real cubic term, written as the sum of its positive and negative
character monomials.  `ψ` embeds the full projective cubic phase space into
the characters of the finite group on which the seam is observed. -/
def cubicExpanded (ψ : PhaseSpace →+ AddChar G ℂ) (c : Fin 4 → ℝ) : G → ℂ :=
  -∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
    ((c i : ℂ) * (c j : ℂ) * (c k : ℂ)) •
      ((ψ (vertices i + vertices j + vertices k) : G → ℂ) +
       (ψ (-(vertices i + vertices j + vertices k)) : G → ℂ))

/-- The weighted sum of the four projective mark phases. -/
def phaseSum (ψ : PhaseSpace →+ AddChar G ℂ) (c : Fin 4 → ℝ) (g : G) : ℂ :=
  ∑ i : Fin 4, (c i : ℂ) * ψ (vertices i) g

/-- This is exactly `-2 Re((∑ cᵢχᵢ)³)` as a complex-valued function. -/
def cubicModel (ψ : PhaseSpace →+ AddChar G ℂ) (c : Fin 4 → ℝ) (g : G) : ℂ :=
  -(phaseSum ψ c g ^ 3 + conj (phaseSum ψ c g ^ 3))

/-- The exact leading logarithmic value for one of the 81 physical phase
vectors, before choosing a finite Galois action. -/
def phaseLeading (p : Fin 4 → ZMod 3) : ℂ :=
  let z := ∑ i : Fin 4, (leading i : ℂ) * (phaseRoot (p i) : ℂ)
  show ℂ from -(z ^ 3 + conj (z ^ 3))

/-- The scaled logarithmic modulus of one of the 81 literal phase sums. -/
def phaseScaledLog (n : ℕ) (p : Fin 4 → ZMod 3) : ℂ :=
  (n : ℂ) * (Real.log ‖(BrauerSpectrumSupport.pointReadout
    (phaseSeamPoint (n : ℚ) p) : ℂ)‖ : ℂ)

omit [Fintype G] in
/-- Projective mark characters remove a common cubic CM phase from the
leading term.  This identifies the literal 81-phase model with the cubic
character model for any action having the stated relative coordinates. -/
theorem phaseLeading_eq_cubicModel (ρ : BrauerSpectrumSupport.KummerAction G)
    (x : ℚ) (hx : 5 ≤ x) (ψ : PhaseSpace →+ AddChar G ℂ)
    (hmarks : ∀ i : Fin 4,
      BrauerSpectrumSupport.markRatioCharacter ρ x hx i 0 = ψ (vertices i))
    (g : G) (p : Fin 4 → ZMod 3)
    (hp : ∀ i, phaseRoot (p i) =
      BrauerSpectrumSupport.radicalPhase ρ (BrauerSpectrumSupport.markCube x i) g) :
    phaseLeading p = cubicModel ψ leading g := by
  let z : ℂ := (BrauerSpectrumSupport.radicalPhase ρ
    (BrauerSpectrumSupport.markCube x 0) g : ℂ)
  have hz : z ≠ 0 := by
    change BrauerSpectrumSupport.markCharacter ρ x hx 0 g ≠ 0
    exact ((BrauerSpectrumSupport.markCharacter ρ x hx 0).val_isUnit g).ne_zero
  have hz3 : z ^ 3 = 1 := by
    dsimp [z]
    exact_mod_cast BrauerSpectrumSupport.radicalPhase_cube ρ _
      (BrauerSpectrumSupport.markCube_pos hx 0).ne' g
  have hroot (i : Fin 4) : (phaseRoot (p i) : ℂ) = z * ψ (vertices i) g := by
    rw [hp i]
    have hr := congrArg (fun χ : AddChar G ℂ => χ g) (hmarks i)
    rw [BrauerSpectrumSupport.markRatioCharacter_apply] at hr
    change (BrauerSpectrumSupport.radicalPhase ρ (BrauerSpectrumSupport.markCube x i) g : ℂ) /
      z = ψ (vertices i) g at hr
    have h := (div_eq_iff hz).mp hr
    simpa only [mul_comm] using h
  have hsum : (∑ i : Fin 4, (leading i : ℂ) * (phaseRoot (p i) : ℂ)) =
      z * phaseSum ψ leading g := by
    unfold phaseSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hroot i]
    ring
  unfold phaseLeading cubicModel
  simp only [hsum, mul_pow, hz3, one_mul]

theorem character_conjugate (ψ : PhaseSpace →+ AddChar G ℂ) (v : PhaseSpace) (g : G) :
    conj (ψ v g) = ψ (-v) g := by
  rw [map_neg, AddChar.neg_apply']
  exact (Complex.inv_eq_conj ((ψ v).norm_apply g)).symm

omit [Fintype G] in
theorem phaseSum_cube_expansion (ψ : PhaseSpace →+ AddChar G ℂ) (c : Fin 4 → ℝ) :
    (fun g => phaseSum ψ c g ^ 3) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        ((c i : ℂ) * (c j : ℂ) * (c k : ℂ)) •
          (ψ (vertices i + vertices j + vertices k) : G → ℂ) := by
  funext g
  simp only [phaseSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_add, AddChar.add_apply]
  calc
    (∑ i : Fin 4, (c i : ℂ) * ψ (vertices i) g) ^ 3 =
        (∑ i : Fin 4, (c i : ℂ) * ψ (vertices i) g) *
        (∑ j : Fin 4, (c j : ℂ) * ψ (vertices j) g) *
        (∑ k : Fin 4, (c k : ℂ) * ψ (vertices k) g) := by ring
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem cubicExpanded_eq_model (ψ : PhaseSpace →+ AddChar G ℂ) (c : Fin 4 → ℝ) :
    cubicExpanded ψ c = cubicModel ψ c := by
  have hp := phaseSum_cube_expansion ψ c
  have hn : (fun g => conj (phaseSum ψ c g ^ 3)) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        ((c i : ℂ) * (c j : ℂ) * (c k : ℂ)) •
          (ψ (-(vertices i + vertices j + vertices k)) : G → ℂ) := by
    funext g
    rw [congrFun hp g]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      Complex.conj_ofReal, character_conjugate]
  funext g
  simp only [cubicExpanded, cubicModel, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [congrFun hn g, congrFun hp g]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Fourier orthogonality reduces the cubic term to an exact finite sum
of monomials. -/
theorem cubicExpanded_coefficient (ψ : PhaseSpace →+ AddChar G ℂ)
    (c : Fin 4 → ℝ) (χ : AddChar G ℂ) :
    fourierCoeff χ (cubicExpanded ψ c) =
      -∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        ((c i : ℂ) * (c j : ℂ) * (c k : ℂ)) *
          ((if ψ (vertices i + vertices j + vertices k) = χ then 1 else 0) +
           (if ψ (-(vertices i + vertices j + vertices k)) = χ then 1 else 0)) := by
  classical
  change (fourierCoeffLinear χ) (-∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
    ((c i : ℂ) * (c j : ℂ) * (c k : ℂ)) •
      ((ψ (vertices i + vertices j + vertices k) : G → ℂ) +
       (ψ (-(vertices i + vertices j + vertices k)) : G → ℂ))) = _
  simp only [map_neg, map_sum, map_smul, map_add, fourierCoeffLinear_apply,
    smul_eq_mul, fourierCoeff_character]

/-- The `a`th barycentric coordinate, modulo the common projective phase. -/
def vertexDetector (a : Fin 4) : PhaseSpace →+ ZMod 3 where
  toFun v := ![-(v 0 + v 1 + v 2), v 0, v 1, v 2] a
  map_zero' := by fin_cases a <;> simp
  map_add' := by
    intro v w
    fin_cases a
    all_goals simp [Pi.add_apply]
    all_goals ring

theorem vertexDetector_vertex (a i : Fin 4) :
    vertexDetector a (vertices i) =
      (if i = a then 1 else 0) - (if a = 0 then 1 else 0) := by
  fin_cases a <;> fin_cases i <;>
    norm_num [vertexDetector, vertices, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail]

theorem vertex_triangle (a b : Fin 4) :
    vertices a + vertices a + vertices b = vertices b - vertices a := by
  have h3 : vertices a + vertices a + vertices a = 0 := by
    funext i
    change vertices a i + vertices a i + vertices a i = 0
    calc
      _ = 3 * vertices a i := by ring
      _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
  have h2 : vertices a + vertices a = -vertices a :=
    eq_neg_iff_add_eq_zero.mpr h3
  rw [h2]
  abel

/-- The finite projective character arithmetic has precisely the three
permutations of `a,a,b` at the ratio `b-a`.  Coordinate detectors count the
occurrences of `a` and `b` modulo three. -/
theorem cubic_vertex_eq_iff (i j k a b : Fin 4) (hab : a ≠ b) :
    vertices i + vertices j + vertices k = vertices b - vertices a ↔
      (i = a ∧ j = a ∧ k = b) ∨ (i = a ∧ j = b ∧ k = a) ∨
        (i = b ∧ j = a ∧ k = a) := by
  classical
  constructor
  · intro heq
    have hthree : (3 : ZMod 3) = 0 := by decide
    have haCount : (if i = a then (1 : ZMod 3) else 0) +
        (if j = a then 1 else 0) + (if k = a then 1 else 0) = 2 := by
      have h := congrArg (vertexDetector a) heq
      simp only [map_add, map_sub, vertexDetector_vertex] at h
      by_cases ha0 : a = 0
      · simp only [if_pos ha0, if_neg hab.symm, if_true] at h
        linear_combination h
      · simp only [if_neg ha0, if_neg hab.symm, if_true] at h
        linear_combination h - hthree
    have hbCount : (if i = b then (1 : ZMod 3) else 0) +
        (if j = b then 1 else 0) + (if k = b then 1 else 0) = 1 := by
      have h := congrArg (vertexDetector b) heq
      simp only [map_add, map_sub, vertexDetector_vertex] at h
      by_cases hb0 : b = 0
      · simp only [if_pos hb0, if_neg hab, if_true] at h
        linear_combination h + hthree
      · simp only [if_neg hb0, if_neg hab, if_true] at h
        linear_combination h
    have hnotb {z : Fin 4} (hz : z = a) : z ≠ b := by
      intro hzb
      exact hab (hz.symm.trans hzb)
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    by_cases hi : i = a
    · by_cases hj : j = a
      · have hk : k = b := by
          by_contra hk
          have h := hbCount
          simp [hnotb hi, hnotb hj, hk] at h
        exact Or.inl ⟨hi, hj, hk⟩
      · by_cases hk : k = a
        · have hjb : j = b := by
            by_contra hjb
            have h := hbCount
            simp [hnotb hi, hjb, hnotb hk] at h
          exact Or.inr (Or.inl ⟨hi, hjb, hk⟩)
        · have h : (1 : ZMod 3) = 2 := by simpa [hi, hj, hk] using haCount
          exact False.elim (h12 h)
    · by_cases hj : j = a
      · by_cases hk : k = a
        · have hib : i = b := by
            by_contra hib
            have h := hbCount
            simp [hib, hnotb hj, hnotb hk] at h
          exact Or.inr (Or.inr ⟨hib, hj, hk⟩)
        · have h : (1 : ZMod 3) = 2 := by simpa [hi, hj, hk] using haCount
          exact False.elim (h12 h)
      · by_cases hk : k = a
        · have h : (1 : ZMod 3) = 2 := by simpa [hi, hj, hk] using haCount
          exact False.elim (h12 h)
        · have h : (0 : ZMod 3) = 2 := by simpa [hi, hj, hk] using haCount
          exact False.elim (h02 h)
  · intro h
    rcases h with h | h | h
    · obtain ⟨hi, hj, hk⟩ := h
      rw [hi, hj, hk]
      exact vertex_triangle a b
    · obtain ⟨hi, hj, hk⟩ := h
      rw [hi, hj, hk]
      calc
        vertices a + vertices b + vertices a = vertices a + vertices a + vertices b := by abel
        _ = _ := vertex_triangle a b
    · obtain ⟨hi, hj, hk⟩ := h
      rw [hi, hj, hk]
      calc
        vertices b + vertices a + vertices a = vertices a + vertices a + vertices b := by abel
        _ = _ := vertex_triangle a b

theorem triple_selector_sum (c : Fin 4 → ℝ) (a b d : Fin 4) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      if i = a ∧ j = b ∧ k = d then
        (c i : ℂ) * (c j : ℂ) * (c k : ℂ) else 0) =
      (c a : ℂ) * (c b : ℂ) * (c d : ℂ) := by
  classical
  have h (i j k : Fin 4) : (i = a ∧ j = b ∧ k = d) ↔
      (k = d ∧ j = b ∧ i = a) := by tauto
  simp_rw [h, ite_and]
  simp

/-- Each ordered pair of distinct vertices occurs exactly three times as
`2eᵢ + eⱼ`, and its inverse exactly three times as `eᵢ + 2eⱼ`. -/
theorem cubic_vertex_count (c : Fin 4 → ℝ) (a b : Fin 4) (hab : a ≠ b) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      ((c i : ℂ) * (c j : ℂ) * (c k : ℂ)) *
        ((if vertices i + vertices j + vertices k = vertices b - vertices a then 1 else 0) +
         (if -(vertices i + vertices j + vertices k) = vertices b - vertices a then 1 else 0))) =
      3 * (c a : ℂ) * (c b : ℂ) * ((c a : ℂ) + (c b : ℂ)) := by
  classical
  have hindicator (i j k : Fin 4) :
      (if vertices i + vertices j + vertices k = vertices b - vertices a then (1 : ℂ) else 0) =
        (if i = a ∧ j = a ∧ k = b then 1 else 0) +
        (if i = a ∧ j = b ∧ k = a then 1 else 0) +
        (if i = b ∧ j = a ∧ k = a then 1 else 0) := by
    simp only [cubic_vertex_eq_iff i j k a b hab]
    by_cases hi : i = a
    · subst i
      by_cases hj : j = a
      · subst j
        simp [hab]
      · by_cases hk : k = a
        · subst k
          simp [hab, hj]
        · simp [hab, hj, hk]
    · by_cases hb : i = b
      · subst i
        simp [hi]
      · simp [hi, hb]
  have hneg (i j k : Fin 4) :
      (if -(vertices i + vertices j + vertices k) = vertices b - vertices a then (1 : ℂ) else 0) =
        (if i = b ∧ j = b ∧ k = a then 1 else 0) +
        (if i = b ∧ j = a ∧ k = b then 1 else 0) +
        (if i = a ∧ j = b ∧ k = b then 1 else 0) := by
    have h := cubic_vertex_eq_iff i j k b a hab.symm
    have heq : (-(vertices i + vertices j + vertices k) = vertices b - vertices a) ↔
        (vertices i + vertices j + vertices k = vertices a - vertices b) := by
      simp only [neg_eq_iff_eq_neg, neg_sub]
    simp only [heq, h]
    by_cases hi : i = b
    · subst i
      by_cases hj : j = b
      · subst j
        simp [hab.symm]
      · by_cases hk : k = b
        · subst k
          simp [hj]
        · simp [hj, hk]
    · by_cases ha : i = a
      · subst i
        simp [hi]
      · simp [hi, ha]
  simp_rw [hindicator, hneg, mul_add, Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, triple_selector_sum]
  ring

/-- The six inverse-paired mark ratios have precisely the coefficient
`-3 cₐ cᵦ(cₐ+cᵦ)` in the real cubic term. -/
theorem cubicExpanded_ratio_coefficient (ψ : PhaseSpace →+ AddChar G ℂ)
    (hψ : Function.Injective ψ) (c : Fin 4 → ℝ) (a b : Fin 4) (hab : a ≠ b) :
    fourierCoeff (ψ (vertices b - vertices a)) (cubicExpanded ψ c) =
      -3 * (c a : ℂ) * (c b : ℂ) * ((c a : ℂ) + (c b : ℂ)) := by
  rw [cubicExpanded_coefficient]
  simp only [hψ.eq_iff]
  rw [cubic_vertex_count c a b hab]
  ring

theorem cubicModel_ratio_coefficient (ψ : PhaseSpace →+ AddChar G ℂ)
    (hψ : Function.Injective ψ) (c : Fin 4 → ℝ) (a b : Fin 4) (hab : a ≠ b) :
    fourierCoeff (ψ (vertices b - vertices a)) (cubicModel ψ c) =
      -3 * (c a : ℂ) * (c b : ℂ) * ((c a : ℂ) + (c b : ℂ)) := by
  rw [← cubicExpanded_eq_model]
  exact cubicExpanded_ratio_coefficient ψ hψ c a b hab

/-- All six inverse pairs survive in the leading cubic model with the
specific constants of the actual four source marks. -/
theorem cubicModel_leading_ratio_ne_zero (ψ : PhaseSpace →+ AddChar G ℂ)
    (hψ : Function.Injective ψ) (a b : Fin 4) (hab : a ≠ b) :
    fourierCoeff (ψ (vertices b - vertices a)) (cubicModel ψ leading) ≠ 0 := by
  rw [cubicModel_ratio_coefficient ψ hψ leading a b hab]
  have h : (leadingCoefficient a b : ℂ) ≠ 0 := by
    exact_mod_cast leadingCoefficient_ne_zero a b hab
  simpa only [leadingCoefficient, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_ofNat] using h

/-- A pointwise leading limit passes through the probability-normalized
finite character projector. -/
theorem fourierCoeff_scaled_tendsto (χ : AddChar G ℂ) (f : ℝ → G → ℂ) (q : G → ℂ)
    (h : ∀ g, Tendsto (fun x : ℝ => (x : ℂ) * f x g) atTop (𝓝 (q g))) :
    Tendsto (fun x : ℝ => (x : ℂ) * fourierCoeff χ (f x)) atTop
      (𝓝 (fourierCoeff χ q)) := by
  have hs : Tendsto (fun x : ℝ => ∑ g : G, ((x : ℂ) * f x g) / χ g) atTop
      (𝓝 (∑ g : G, q g / χ g)) := by
    apply tendsto_finsetSum
    intro g _
    exact (h g).div_const (χ g)
  have hscaled : Tendsto
      (fun x : ℝ => (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, ((x : ℂ) * f x g) / χ g) atTop
      (𝓝 ((Fintype.card G : ℂ)⁻¹ * ∑ g : G, q g / χ g)) :=
    tendsto_const_nhds.mul hs
  convert hscaled using 1
  · funext x
    simp only [Langlands.Amplitude.fourierCoeff, mul_div_assoc, ← Finset.mul_sum]
    ring
  · rfl

/-- A nonzero leading coefficient implies actual nonvanishing eventually.
The hypothesis is the explicit remaining local expansion of `f`; it is
not asserted here for the physical seam readout. -/
theorem ratio_survives_of_cubic_limit (ψ : PhaseSpace →+ AddChar G ℂ)
    (hψ : Function.Injective ψ) (f : ℝ → G → ℂ) (a b : Fin 4) (hab : a ≠ b)
    (h : ∀ g, Tendsto (fun x : ℝ => (x : ℂ) * f x g) atTop
      (𝓝 (cubicModel ψ leading g))) :
    ∀ᶠ x : ℝ in atTop, fourierCoeff (ψ (vertices b - vertices a)) (f x) ≠ 0 := by
  have hlim := fourierCoeff_scaled_tendsto (ψ (vertices b - vertices a)) f
    (cubicModel ψ leading) h
  have hn := cubicModel_leading_ratio_ne_zero ψ hψ a b hab
  filter_upwards [hlim.eventually (eventually_ne_nhds hn)] with x hx
  intro hz
  exact hx (by rw [hz, mul_zero])



/-! ## The 81 actual fixed-phase limits -/

theorem generator_coe_nonneg (q : ℚ) (hq : 0 ≤ q) :
    ((generator q : M3) : ℂ) = (Cell.positiveCubeRoot (q : ℝ) : ℂ) := by
  have hqr : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  change rationalRadical q = _
  unfold rationalRadical realRationalCubeRoot
  rw [if_pos hqr]

theorem generator_nat_coe (n : ℕ) :
    ((generator (n : ℚ) : M3) : ℂ) = (Cell.positiveCubeRoot (n : ℝ) : ℂ) := by
  simpa only [Rat.cast_natCast] using generator_coe_nonneg (n : ℚ) (by positivity)

def leadingField : Fin 4 → M3 :=
  ![-generator (9 / 2), -generator (1 / 3), generator (5 / 2), generator (7 / 3)]

theorem leadingField_coe (i : Fin 4) : (leadingField i : ℂ) = (leading i : ℂ) := by
  have h₀ := generator_coe_nonneg ((9 : ℚ) / 2) (by norm_num)
  have h₁ := generator_coe_nonneg ((1 : ℚ) / 3) (by norm_num)
  have h₂ := generator_coe_nonneg ((5 : ℚ) / 2) (by norm_num)
  have h₃ := generator_coe_nonneg ((7 : ℚ) / 3) (by norm_num)
  fin_cases i
  · simpa [leadingField, leading] using congrArg Neg.neg h₀
  · simpa [leadingField, leading] using congrArg Neg.neg h₁
  · simpa [leadingField, leading] using h₂
  · simpa [leadingField, leading] using h₃

def signedPhaseMark (p : Fin 4 → ZMod 3) (i : Fin 4) (n : ℕ) :
    (Cell.E6 M3).toAffine.Point :=
  if i = 0 ∨ i = 1 then phaseMark (n : ℚ) i (p i)
  else -phaseMark (n : ℚ) i (p i)

theorem phaseSeamPoint_eq_signed_sum (n : ℕ) (p : Fin 4 → ZMod 3) :
    phaseSeamPoint (n : ℚ) p =
      signedPhaseMark p 0 n + signedPhaseMark p 1 n +
        signedPhaseMark p 2 n + signedPhaseMark p 3 n := by
  simp [phaseSeamPoint, signedPhaseMark, sub_eq_add_neg]

theorem mark_tends_to_identity (i : Fin 4) :
    SeamNearOne.TendsToIdentity (fun n : ℕ => BrauerSpectrumSupport.mark (n : ℚ) i) atTop := by
  let e : SeamNearOne.EisensteinAut := 1
  have hf : Tendsto (fun n : ℕ => (n, e)) atTop
      (SeamNearOne.uniformHeightFilter SeamNearOne.EisensteinAut) := by
    rw [SeamNearOne.uniformHeightFilter, Filter.tendsto_comap_iff]
    change Tendsto (fun n : ℕ => n) atTop atTop
    exact tendsto_id
  have h := SeamNearOne.conjugate_mark_tends_to_identity i
  have hp : SeamNearOne.TendsToIdentity
      (fun n : ℕ => SeamNearOne.conjugateMarkFamily i (n, e)) atTop :=
    ⟨hf.eventually h.chart, h.t.comp hf, h.v.comp hf⟩
  have he : (fun n : ℕ => SeamNearOne.conjugateMarkFamily i (n, e)) =
      (fun n : ℕ => BrauerSpectrumSupport.mark (n : ℚ) i) := by
    funext n
    change Cell.conjugate ((1 : SeamNearOne.EisensteinAut).toRingEquiv)
      (BrauerSpectrumSupport.mark (n : ℚ) i) = _
    simp [BrauerSpectrumSupport.mark, Cell.conjugate, Cell.point,
      WeierstrassCurve.Affine.Point.mk]
  rwa [he] at hp

theorem signedPhaseMark_tends_to_identity (p : Fin 4 → ZMod 3) (i : Fin 4) :
    SeamNearOne.TendsToIdentity (signedPhaseMark p i) atTop := by
  have hp := mark_tends_to_identity i
  have hr : SeamNearOne.TendsToIdentity (fun n : ℕ => phaseMark (n : ℚ) i (p i)) atTop := by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hp.chart] with n hn
      exact (SeamNearOne.inChart_rho (phaseRoot (p i)) (phaseRoot_cube (p i)) _).mpr hn
    · simpa only [phaseMark, SeamNearOne.localT_rho, mul_zero] using
        hp.t.const_mul (phaseRoot (p i))
    · simpa only [phaseMark, SeamNearOne.localV_rho] using hp.v
  by_cases hi : i = 0 ∨ i = 1
  · have he : signedPhaseMark p i = fun n : ℕ => phaseMark (n : ℚ) i (p i) := by
      funext n
      simp only [signedPhaseMark, if_pos hi]
    rw [he]
    exact hr
  · have he : signedPhaseMark p i = fun n : ℕ => -phaseMark (n : ℚ) i (p i) := by
      funext n
      simp only [signedPhaseMark, if_neg hi]
    rw [he]
    exact hr.neg

theorem mark_localT_coe (n : ℕ) (hn : 5 ≤ n) (i : Fin 4) :
    ((SeamNearOne.localT (BrauerSpectrumSupport.mark (n : ℚ) i) : M3) : ℂ) =
      ((markX (seamU (n : ℝ) i) (seamV (n : ℝ) i) /
        markY (seamU (n : ℝ) i) (seamV (n : ℝ) i) : ℝ) : ℂ) := by
  have hx : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hX := actual_mark_abscissa (n : ℚ) hx i
  have hY := actual_mark_ordinate (n : ℚ) i
  have hYc : ((BrauerSpectrumSupport.markOrdinate (n : ℚ) i : M3) : ℂ) =
      (markY (seamU (n : ℝ) i) (seamV (n : ℝ) i) : ℂ) := by
    have hh := congrArg Complex.ofReal hY
    simpa using hh
  change ((generator (BrauerSpectrumSupport.markCube (n : ℚ) i) /
    (BrauerSpectrumSupport.markOrdinate (n : ℚ) i : M3) : M3) : ℂ) = _
  rw [show ((generator (BrauerSpectrumSupport.markCube (n : ℚ) i) /
    (BrauerSpectrumSupport.markOrdinate (n : ℚ) i : M3) : M3) : ℂ) =
      ((generator (BrauerSpectrumSupport.markCube (n : ℚ) i) : M3) : ℂ) /
        ((BrauerSpectrumSupport.markOrdinate (n : ℚ) i : M3) : ℂ) from
      map_div₀ (algebraMap M3 ℂ) _ _, hX, hYc]
  norm_cast

theorem signedPhaseMark_localT_coe (n : ℕ) (hn : 5 ≤ n)
    (p : Fin 4 → ZMod 3) (i : Fin 4) :
    ((SeamNearOne.localT (signedPhaseMark p i n) : M3) : ℂ) =
      (phaseRoot (p i) : ℂ) * (signedLocalParameter (n : ℝ) i : ℂ) := by
  have hmark := mark_localT_coe n hn i
  by_cases hi : i = 0 ∨ i = 1
  · simp only [signedPhaseMark, if_pos hi, phaseMark, SeamNearOne.localT_rho]
    change (algebraMap M3 ℂ) (phaseRoot (p i) *
      SeamNearOne.localT (BrauerSpectrumSupport.mark (n : ℚ) i)) = _
    rw [map_mul]
    change (phaseRoot (p i) : ℂ) *
      ((SeamNearOne.localT (BrauerSpectrumSupport.mark (n : ℚ) i) : M3) : ℂ) = _
    rw [hmark]
    simp [signedLocalParameter, hi]
  · simp only [signedPhaseMark, if_neg hi, SeamNearOne.localT_neg, phaseMark,
      SeamNearOne.localT_rho]
    change (algebraMap M3 ℂ) (-(phaseRoot (p i) *
      SeamNearOne.localT (BrauerSpectrumSupport.mark (n : ℚ) i))) = _
    rw [map_neg, map_mul]
    change -((phaseRoot (p i) : ℂ) *
      ((SeamNearOne.localT (BrauerSpectrumSupport.mark (n : ℚ) i) : M3) : ℂ)) = _
    rw [hmark]
    simp [signedLocalParameter, hi]

theorem signedPhaseMark_scaled_limit (p : Fin 4 → ZMod 3) (i : Fin 4) :
    Tendsto (fun n : ℕ => generator (n : ℚ) * SeamNearOne.localT (signedPhaseMark p i n))
      atTop (𝓝 (phaseRoot (p i) * leadingField i)) := by
  have he : Topology.IsEmbedding (fun z : M3 => (z : ℂ)) := .subtypeVal
  apply he.tendsto_nhds_iff.mpr
  change Tendsto (fun n : ℕ =>
    ((generator (n : ℚ) * SeamNearOne.localT (signedPhaseMark p i n) : M3) : ℂ)) atTop
      (𝓝 (((phaseRoot (p i) * leadingField i : M3) : ℂ)))
  have htarget : ((phaseRoot (p i) * leadingField i : M3) : ℂ) =
      (phaseRoot (p i) : ℂ) * (leading i : ℂ) := by
    change (algebraMap M3 ℂ) (_ * _) = _
    rw [map_mul]
    change (phaseRoot (p i) : ℂ) * (leadingField i : ℂ) = _
    rw [leadingField_coe]
  rw [htarget]
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hr := (signed_parameter_limit i).comp hnat
  have hc := (Complex.continuous_ofReal.tendsto (leading i)).comp hr
  have h := hc.const_mul (phaseRoot (p i) : ℂ)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
  symm
  change (algebraMap M3 ℂ) (generator (n : ℚ) *
    SeamNearOne.localT (signedPhaseMark p i n)) = _
  rw [map_mul]
  change (generator (n : ℚ) : ℂ) *
    ((SeamNearOne.localT (signedPhaseMark p i n) : M3) : ℂ) = _
  rw [generator_nat_coe, signedPhaseMark_localT_coe n hn]
  simp only [Function.comp_apply, Complex.ofReal_mul]
  ring

def phaseLeadField (p : Fin 4 → ZMod 3) : M3 :=
  ∑ i : Fin 4, phaseRoot (p i) * leadingField i

theorem phaseLeadField_coe (p : Fin 4 → ZMod 3) :
    (phaseLeadField p : ℂ) = ∑ i : Fin 4, (leading i : ℂ) * (phaseRoot (p i) : ℂ) := by
  unfold phaseLeadField
  change (algebraMap M3 ℂ) (∑ i : Fin 4, phaseRoot (p i) * leadingField i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  change (phaseRoot (p i) : ℂ) * (leadingField i : ℂ) = _
  rw [leadingField_coe]
  ring

theorem phaseLeading_eq_real (p : Fin 4 → ZMod 3) :
    phaseLeading p = ((-2 * ((phaseLeadField p : ℂ) ^ 3).re : ℝ) : ℂ) := by
  unfold phaseLeading
  simp_rw [← phaseLeadField_coe p]
  let z : ℂ := (phaseLeadField p : ℂ) ^ 3
  change -(z + conj z) = ((-2 * z.re : ℝ) : ℂ)
  apply Complex.ext
  · simp only [Complex.neg_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re]
    ring
  · simp only [Complex.neg_im, Complex.add_im, Complex.conj_im, Complex.ofReal_im]
    ring

theorem phaseSeamPoint_tends_to_identity (p : Fin 4 → ZMod 3) :
    SeamNearOne.TendsToIdentity (fun n : ℕ => phaseSeamPoint (n : ℚ) p) atTop := by
  have h₀ := signedPhaseMark_tends_to_identity p 0
  have h₁ := signedPhaseMark_tends_to_identity p 1
  have h₂ := signedPhaseMark_tends_to_identity p 2
  have h₃ := signedPhaseMark_tends_to_identity p 3
  have h := ((h₀.add h₁).add h₂).add h₃
  have he : (fun n : ℕ => phaseSeamPoint (n : ℚ) p) = fun n =>
      signedPhaseMark p 0 n + signedPhaseMark p 1 n +
        signedPhaseMark p 2 n + signedPhaseMark p 3 n := by
    funext n
    exact phaseSeamPoint_eq_signed_sum n p
  rw [he]
  exact h

theorem phaseSeamPoint_scaled_limit (p : Fin 4 → ZMod 3) :
    Tendsto (fun n : ℕ => generator (n : ℚ) *
      SeamNearOne.localT (phaseSeamPoint (n : ℚ) p)) atTop (𝓝 (phaseLeadField p)) := by
  have h := four_point_scaled_parameter atTop (fun n : ℕ => generator (n : ℚ))
    (signedPhaseMark p) (fun i => phaseRoot (p i) * leadingField i)
    (signedPhaseMark_tends_to_identity p) (signedPhaseMark_scaled_limit p)
  have hsum : phaseLeadField p =
      phaseRoot (p 0) * leadingField 0 + phaseRoot (p 1) * leadingField 1 +
        phaseRoot (p 2) * leadingField 2 + phaseRoot (p 3) * leadingField 3 := by
    simp [phaseLeadField, Fin.sum_univ_succ]
    ring
  rw [hsum]
  convert h using 1
  funext n
  rw [phaseSeamPoint_eq_signed_sum]

/-- The literal 81 phase sums have the exact cubic leading logarithm. -/
theorem phaseScaledLog_limit (p : Fin 4 → ZMod 3) :
    Tendsto (fun n : ℕ => phaseScaledLog n p) atTop (𝓝 (phaseLeading p)) := by
  let Q : ℕ → (Cell.E6 M3).toAffine.Point := fun n => phaseSeamPoint (n : ℚ) p
  let r : ℕ → ℂ := fun n => (generator (n : ℚ) : ℂ)
  let t : ℕ → ℂ := fun n => (SeamNearOne.localT (Q n) : M3)
  let v : ℕ → ℂ := fun n => (SeamNearOne.localV (Q n) : M3)
  have hI : SeamNearOne.TendsToIdentity Q atTop := phaseSeamPoint_tends_to_identity p
  have hT := phaseSeamPoint_scaled_limit p
  have hv : Tendsto v atTop (𝓝 0) := by
    have h := (continuous_subtype_val.tendsto (0 : M3)).comp hI.v
    have he : (Subtype.val ∘ fun n : ℕ => SeamNearOne.localV (Q n)) = v := by
      funext n
      rfl
    rw [he] at h
    simpa using h
  have hscaled : Tendsto (fun n => r n * t n) atTop (𝓝 (phaseLeadField p : ℂ)) := by
    have h := (continuous_subtype_val.tendsto (phaseLeadField p)).comp hT
    have he : (fun n : ℕ => r n * t n) = fun n : ℕ =>
        ((generator (n : ℚ) * SeamNearOne.localT (Q n) : M3) : ℂ) := by
      funext n
      rfl
    rw [he]
    have hh : (Subtype.val ∘ fun n : ℕ => generator (n : ℚ) *
        SeamNearOne.localT (phaseSeamPoint (n : ℚ) p)) = fun n : ℕ =>
          ((generator (n : ℚ) * SeamNearOne.localT (Q n) : M3) : ℂ) := by
      funext n
      rfl
    rw [hh] at h
    exact h
  have hcurve : ∀ᶠ n in (atTop : Filter ℕ), v n = t n ^ 3 + v n ^ 3 := by
    filter_upwards [hI.chart] with n hn
    have h := SeamNearOne.local_curve (Q n) hn
    change (algebraMap M3 ℂ) (SeamNearOne.localV (Q n)) =
      (algebraMap M3 ℂ) (SeamNearOne.localT (Q n)) ^ 3 +
        (algebraMap M3 ℂ) (SeamNearOne.localV (Q n)) ^ 3
    simpa only [map_pow, map_add] using congrArg (algebraMap M3 ℂ) h
  have hscale : ∀ᶠ (n : ℕ) in atTop, ((n : ℝ) : ℂ) = r n ^ 3 := by
    apply Filter.Eventually.of_forall
    intro n
    have h := congrArg (algebraMap M3 ℂ) (generator_cube (n : ℚ))
    simp only [map_pow, map_ratCast] at h
    change ((n : ℝ) : ℂ) = (algebraMap M3 ℂ) (generator (n : ℚ)) ^ 3
    have hnQ : ((n : ℚ) : ℂ) = (n : ℂ) := by norm_cast
    have hnR : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_cast
    rw [hnQ] at h
    rw [hnR]
    exact h.symm
  have hlog := scaled_readout_log_of_parameter_limit atTop (fun n : ℕ => (n : ℝ))
    r t v (phaseLeadField p : ℂ) hv hscaled hcurve hscale
  have hlogC := (Complex.continuous_ofReal.tendsto
    (-2 * ((phaseLeadField p : ℂ) ^ 3).re)).comp hlog
  rw [phaseLeading_eq_real]
  refine hlogC.congr' ?_
  filter_upwards [hI.chart] with n hn
  have hread := SeamNearOne.curveReadout_chart (Q n) hn
  rw [SeamNearOne.curveReadout_eq_pointReadout] at hread
  have hreadC : (BrauerSpectrumSupport.pointReadout (Q n) : ℂ) =
      (1 - v n) / (1 + v n) := by
    change (algebraMap M3 ℂ) (BrauerSpectrumSupport.pointReadout (Q n)) =
      (1 - (algebraMap M3 ℂ) (SeamNearOne.localV (Q n))) /
        (1 + (algebraMap M3 ℂ) (SeamNearOne.localV (Q n)))
    simpa only [map_div₀, map_sub, map_add, map_one] using
      congrArg (algebraMap M3 ℂ) hread
  change (((n : ℝ) * Real.log ‖(1 - v n) / (1 + v n)‖ : ℝ) : ℂ) = phaseScaledLog n p
  unfold phaseScaledLog
  change (((n : ℝ) * Real.log ‖(1 - v n) / (1 + v n)‖ : ℝ) : ℂ) =
    (n : ℂ) * (Real.log ‖(BrauerSpectrumSupport.pointReadout (Q n) : ℂ)‖ : ℂ)
  rw [hreadC]
  push_cast
  rfl

end Langlands.SeamCoefficient

end
