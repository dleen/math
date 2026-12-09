import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive rational cubeclasses and same-clock spacing

The label is the intrinsic quotient by multiplication by a positive rational
cube.  The charge is the actual `V(k,x)`, and the spacing conclusion uses the
same clock on both sides.  No assertion about elliptic marks or a collision
frequency is made here.
-/

namespace Langlands.Collision

/-- A positive rational, retaining positivity in the domain of the quotient. -/
abbrev PositiveRational := {q : ℚ // 0 < q}

/-- Two positive rationals differ by a positive rational cube. -/
def CubeRelated (p q : PositiveRational) : Prop :=
  ∃ t : ℚ, 0 < t ∧ p.val = q.val * t ^ 3

/-- The intrinsic positive rational cubeclass equivalence relation. -/
def positiveCubeSetoid : Setoid PositiveRational where
  r := CubeRelated
  iseqv := by
    constructor
    · intro p
      exact ⟨1, by norm_num, by simp⟩
    · intro p q h
      obtain ⟨t, ht, he⟩ := h
      refine ⟨t⁻¹, inv_pos.mpr ht, ?_⟩
      rw [he, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, mul_one]
    · intro p q r hpq hqr
      obtain ⟨s, hs, he⟩ := hpq
      obtain ⟨t, ht, hf⟩ := hqr
      refine ⟨t * s, mul_pos ht hs, ?_⟩
      rw [he, hf, mul_pow]
      ring

/-- The positive rational cubeclasses, available as literal counting labels. -/
abbrev CubeClass := Quotient positiveCubeSetoid

/-- Shared equality decision for every finite cubeclass count. -/
noncomputable abbrev cubeClassDecEq : DecidableEq CubeClass := Classical.decEq _

def cubeClass (p : PositiveRational) : CubeClass := Quotient.mk positiveCubeSetoid p

@[simp] theorem cubeClass_eq_iff (p q : PositiveRational) :
    cubeClass p = cubeClass q ↔ CubeRelated p q := Quotient.eq

/-- The literal charge `(3*x+1)/((2^k+3)*x)` in positive rational form. -/
def chargeValue (k x : ℕ) : ℚ :=
  ((3 * (x : ℚ) + 1) / (x : ℚ)) / ((2 : ℚ) ^ k + 3)

theorem chargeValue_formula (k x : ℕ) :
    chargeValue k x = (3 * (x : ℚ) + 1) / (((2 : ℚ) ^ k + 3) * x) := by
  simp [chargeValue, div_div, mul_comm]

def charge (k x : ℕ) (hx : 0 < x) : PositiveRational :=
  ⟨chargeValue k x, by
    unfold chargeValue
    positivity⟩

def chargeClass (k x : ℕ) (hx : 0 < x) : CubeClass := cubeClass (charge k x hx)

/-- The symmetric gap for two integer cubes with a common positive factor.
The coefficient `27` is asymptotically sharp among abstract cubes: take
`g = 1`, `a = b + 1`, and let `b` grow.  This makes no sharpness claim for
Collatz charges. -/
theorem symmetric_gap_of_integral_cubes {U V a b g : ℕ}
    (hVU : V < U) (hg : 0 < g)
    (hV : V = g * b ^ 3) (hU : U = g * a ^ 3) :
    27 * U * V < (U - V) ^ 3 := by
  have hroot : b < a := by
    by_contra hn
    have hp := Nat.pow_le_pow_left (Nat.le_of_not_gt hn) 3
    have hm := Nat.mul_le_mul_left g hp
    nlinarith only [hV, hU, hm, hVU]
  let d := a - b
  have hd : 0 < d := Nat.sub_pos_of_lt hroot
  have hsum : b + d = a := by
    simpa [d, Nat.add_comm] using Nat.sub_add_cancel (Nat.le_of_lt hroot)
  have hd2 : 0 < d ^ 2 := pow_pos hd 2
  have hquad : 3 * a * b < a ^ 2 + a * b + b ^ 2 := by
    rw [← hsum]
    nlinarith only [hd2]
  have hfactor : a ^ 3 = b ^ 3 + d * (a ^ 2 + a * b + b ^ 2) := by
    rw [← hsum]
    ring
  have hdiff : U - V = g * (d * (a ^ 2 + a * b + b ^ 2)) := by
    apply Nat.sub_eq_of_eq_add
    rw [hU, hV, hfactor]
    ring
  have hgquad := Nat.mul_lt_mul_of_pos_left hquad hg
  have hd1 : 1 ≤ d := hd
  have hdquad := Nat.mul_le_mul_right (a ^ 2 + a * b + b ^ 2) hd1
  have hgdquad := Nat.mul_le_mul_left g hdquad
  have hgap : 3 * g * a * b < U - V := by
    rw [hdiff]
    nlinarith only [hgquad, hgdquad]
  have hcube := Nat.pow_lt_pow_left hgap (by decide : 3 ≠ 0)
  have hg1 : 1 ≤ g := hg
  have hgmul := Nat.mul_le_mul_left (g ^ 2) hg1
  have hcomparison : 27 * U * V ≤ (3 * g * a * b) ^ 3 := by
    have hm := Nat.mul_le_mul_right (27 * a ^ 3 * b ^ 3) hgmul
    rw [hU, hV]
    nlinarith only [hm]
  exact lt_of_le_of_lt hcomparison hcube

/-- A rational-cube ratio of positive integer cross-products has the
symmetric cubic gap.  The reduced numerator and denominator give a common
factor; the original integers need not individually be cubes. -/
theorem symmetric_gap_of_rational_cube {U V : ℕ}
    (hVpos : 0 < V) (hVU : V < U) {t : ℚ} (ht : 0 < t)
    (hcross : (U : ℚ) = (V : ℚ) * t ^ 3) :
    27 * U * V < (U - V) ^ 3 := by
  let a := t.num.natAbs
  let b := t.den
  have haInt : (a : ℤ) = t.num := by
    simp only [a, Int.natCast_natAbs, abs_of_pos (Rat.num_pos.mpr ht)]
  have haQ : (t.num : ℚ) = (a : ℚ) := by exact_mod_cast haInt.symm
  have htdef : t = (a : ℚ) / b := by
    calc
      t = (t.num : ℚ) / t.den := t.num_div_den.symm
      _ = _ := by rw [haQ]
  have hb : 0 < b := t.den_pos
  rw [htdef, div_pow] at hcross
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hcrossQ : (U : ℚ) * (b : ℚ) ^ 3 = (V : ℚ) * (a : ℚ) ^ 3 := by
    field_simp [hbQ] at hcross
    nlinarith only [hcross]
  have hcrossN : U * b ^ 3 = V * a ^ 3 := by
    exact_mod_cast hcrossQ
  have hcop : Nat.Coprime (b ^ 3) (a ^ 3) :=
    Nat.Coprime.pow 3 3 t.reduced.symm
  have hdvd : b ^ 3 ∣ V := by
    apply hcop.dvd_of_dvd_mul_right
    exact ⟨U, by nlinarith only [hcrossN]⟩
  obtain ⟨g, hgden⟩ := hdvd
  have hden : V = g * b ^ 3 := by nlinarith only [hgden]
  have hg : 0 < g := by
    rw [hden] at hVpos
    exact Nat.pos_of_mul_pos_right hVpos
  have hnum : U = g * a ^ 3 := by
    have hbc : 0 < b ^ 3 := pow_pos hb 3
    have he : U * b ^ 3 = (g * a ^ 3) * b ^ 3 := by
      rw [hden] at hcrossN
      nlinarith only [hcrossN]
    exact Nat.eq_of_mul_eq_mul_right hbc he
  exact symmetric_gap_of_integral_cubes hVU hg hden hnum

/-- The symmetric cross-product inequality implies a quadratic gap for the
reciprocal-affine increment `A + 1/x`, for any nonnegative integer `A`. -/
theorem affine_quadratic_gap_of_symmetric {A x y : ℕ}
    (hx : 0 < x) (hxy : x < y)
    (hsym : 27 * (y * (A * x + 1)) * (x * (A * y + 1)) <
      (y * (A * x + 1) - x * (A * y + 1)) ^ 3) :
    27 * A ^ 2 * x ^ 2 < y := by
  have hsub := Nat.sub_add_cancel (Nat.le_of_lt hxy)
  have hdiff : y * (A * x + 1) - x * (A * y + 1) = y - x := by
    apply Nat.sub_eq_of_eq_add
    nlinarith only [hsub]
  rw [hdiff] at hsym
  have hloU : A * x * y ≤ y * (A * x + 1) := by nlinarith
  have hloV : A * x * y < x * (A * y + 1) := by nlinarith only [hx]
  have hprod := Nat.mul_le_mul hloU (Nat.le_of_lt hloV)
  have hlower : 27 * A ^ 2 * x ^ 2 * y ^ 2 ≤
      27 * (y * (A * x + 1)) * (x * (A * y + 1)) := by
    nlinarith only [hprod]
  have hdelta := Nat.pow_le_pow_left (Nat.sub_le y x) 3
  have hlarge : 27 * A ^ 2 * x ^ 2 * y ^ 2 < y ^ 3 := by
    exact lt_of_lt_of_le (lt_of_le_of_lt hlower hsym) hdelta
  have hcancel : (27 * A ^ 2 * x ^ 2) * y ^ 2 < y * y ^ 2 := by
    nlinarith only [hlarge]
  exact Nat.lt_of_mul_lt_mul_right hcancel

/-- The reciprocal-affine quadratic gap for a positive rational cube witness. -/
theorem affine_quadratic_gap_of_rational_cube {A x y : ℕ}
    (hx : 0 < x) (hxy : x < y) {t : ℚ} (ht : 0 < t)
    (hcross : (y : ℚ) * ((A : ℚ) * (x : ℚ) + 1) =
      (x : ℚ) * ((A : ℚ) * (y : ℚ) + 1) * t ^ 3) :
    27 * A ^ 2 * x ^ 2 < y := by
  have hVpos : 0 < x * (A * y + 1) := by positivity
  have hVU : x * (A * y + 1) < y * (A * x + 1) := by nlinarith only [hxy]
  have hcross' : ((y * (A * x + 1) : ℕ) : ℚ) =
      ((x * (A * y + 1) : ℕ) : ℚ) * t ^ 3 := by
    exact_mod_cast hcross
  exact affine_quadratic_gap_of_symmetric hx hxy
    (symmetric_gap_of_rational_cube hVpos hVU ht hcross')

/-- An elementary integral core of the spacing argument. -/
theorem quadratic_gap_of_integral_cubes {x y a b g : ℕ}
    (hx : 0 < x) (hxy : x < y) (hg : 0 < g)
    (hden : x * (3 * y + 1) = g * b ^ 3)
    (hnum : y * (3 * x + 1) = g * a ^ 3) :
    243 * x ^ 2 < y := by
  have hVU : x * (3 * y + 1) < y * (3 * x + 1) := by nlinarith only [hxy]
  have h := affine_quadratic_gap_of_symmetric (A := 3) hx hxy
    (symmetric_gap_of_integral_cubes hVU hg hden hnum)
  norm_num at h ⊢
  exact h

/-- A positive rational cube witness gives the original same-clock gap. -/
theorem quadratic_gap_of_rational_cube {x y : ℕ}
    (hx : 0 < x) (hxy : x < y) {t : ℚ} (ht : 0 < t)
    (hcross : (y : ℚ) * (3 * (x : ℚ) + 1) =
      (x : ℚ) * (3 * (y : ℚ) + 1) * t ^ 3) :
    243 * x ^ 2 < y := by
  have h := affine_quadratic_gap_of_rational_cube (A := 3) hx hxy ht hcross
  norm_num at h ⊢
  exact h

/-- Equal actual cubeclasses at a common clock force a quadratic separation
between two distinct positive integer states.  No parity or three-free
hypothesis is needed. -/
theorem same_clock_quadratic_gap {k x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hclass : chargeClass k x hx = chargeClass k y (lt_trans hx hxy)) :
    243 * x ^ 2 < y := by
  have hr := (cubeClass_eq_iff _ _).mp hclass
  obtain ⟨t, ht, he⟩ := hr
  have hxQ : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy : 0 < y := lt_trans hx hxy
  have hyQ : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hc : (2 : ℚ) ^ k + 3 ≠ 0 := by positivity
  have hinc : (3 * (x : ℚ) + 1) / x =
      ((3 * (y : ℚ) + 1) / y) * t ^ 3 := by
    calc
      _ = chargeValue k x * ((2 : ℚ) ^ k + 3) := by
        simp [chargeValue, hc]
      _ = chargeValue k y * t ^ 3 * ((2 : ℚ) ^ k + 3) := by
        change chargeValue k x = chargeValue k y * t ^ 3 at he
        rw [he]
      _ = _ := by
        unfold chargeValue
        field_simp [hc]
  have hcross : (y : ℚ) * (3 * (x : ℚ) + 1) =
      (x : ℚ) * (3 * (y : ℚ) + 1) * t ^ 3 := by
    field_simp [hxQ, hyQ] at hinc
    nlinarith only [hinc]
  exact quadratic_gap_of_rational_cube hx hxy ht hcross

end Langlands.Collision
