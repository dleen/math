import DleenMath.NegativeHaarDrift.Coding

/-! # Polynomial/completion compatibility and exact local expansion -/
namespace DleenMath.NegativeHaarDrift.Completion
open PowerSeries
open scoped Classical
variable {k : Type*} [Field k]

@[simp] theorem tail_polynomial (b : ℕ) (f : Polynomial k) :
    tail b (f : PowerSeries k) = (GeneralExact.drop b f : PowerSeries k) := by
  ext n
  simp [GeneralExact.drop, coeff_divX_iterate]

theorem low_head_polynomial (b : ℕ) (f : Polynomial k) :
    low (head b (f : PowerSeries k)) = (GeneralExact.residue b f : PowerSeries k) := by
  have he := join_head_tail b (f : PowerSeries k)
  rw [join, tail_polynomial] at he
  simp only [GeneralExact.residue, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X]
  linear_combination he

@[simp] theorem low_oneResidue {b : ℕ} (hb : 0 < b) :
    low (oneResidue b : Fin b → k) = 1 := by
  have he := join_head_tail b (1 : PowerSeries k)
  have ht : tail b (1 : PowerSeries k) = 0 := by
    ext n
    simp only [coeff_tail, map_zero, coeff_one]
    rw [ite_eq_right (by omega : n + b ≠ 0)]
  simpa [join, ht, oneResidue] using he

theorem branch_condition_polynomial {b : ℕ} (hb : 0 < b) (f : Polynomial k) :
    (head b (f : PowerSeries k) = 0 ∨ head b (f : PowerSeries k) = oneResidue b) ↔
      (GeneralExact.residue b f = 0 ∨ GeneralExact.residue b f = 1) := by
  have hlowinj : Function.Injective (low (k := k) (b := b)) := by
    intro r s he
    have hh := congrArg (head b) he
    simpa using hh
  have hl0 : low (0 : Fin b → k) = 0 := by ext n; simp [coeff_low]
  constructor
  · rintro (he | he)
    · left
      apply Polynomial.coe_injective k
      rw [← low_head_polynomial, he, hl0, Polynomial.coe_zero]
    · right
      apply Polynomial.coe_injective k
      rw [← low_head_polynomial, he, low_oneResidue hb, Polynomial.coe_one]
  · rintro (he | he)
    · left
      apply hlowinj
      rw [low_head_polynomial, he, Polynomial.coe_zero, hl0]
    · right
      apply hlowinj
      rw [low_head_polynomial, he, Polynomial.coe_one, low_oneResidue hb]

/-- The completed map restricts to the exact same polynomial map. -/
theorem U_polynomial {b : ℕ} (hb : 0 < b) (p : ℕ) (f : Polynomial k) :
    U b p (f : PowerSeries k) = (GeneralExact.U b p f : PowerSeries k) := by
  let M : Polynomial k := if GeneralExact.residue b f = 0 ∨ GeneralExact.residue b f = 1
    then 1 + Polynomial.X ^ (b * p) else 1
  have hM : multiplier b p (head b (f : PowerSeries k)) = (M : PowerSeries k) := by
    simp only [multiplier, branch_condition_polynomial hb]
    dsimp [M]
    split_ifs <;> simp
  rw [U, hM, ← Polynomial.coe_mul, tail_polynomial]
  rfl

/-- The valuation form of equation `expansion`, including zero differences
using the extended natural-valued order. -/
theorem same_residue_order {b p : ℕ} (hb : 0 < b) (hp : 0 < p)
    {f g : PowerSeries k} (hh : head b f = head b g) :
    (f - g).order = b + (U b p f - U b p g).order := by
  rw [same_head_difference hh, order_mul, order_X_pow, same_head_U_difference hh,
    order_mul, order_zero_of_isUnit (multiplier_isUnit hb hp _), zero_add]

/-- The `q`-based `X`-adic absolute value used in the manuscript. -/
noncomputable def xNorm (q : ℕ) (f : PowerSeries k) : ℝ :=
  if f = 0 then 0 else (q : ℝ) ^ (-(f.order.toNat : ℤ))

/-- Equation `expansion`, for distinct inputs in one complete residue class. -/
theorem same_residue_expansion {b p q : ℕ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    {f g : PowerSeries k} (hne : f ≠ g) (hh : head b f = head b g) :
    xNorm q (U b p f - U b p g) = (q : ℝ) ^ b * xNorm q (f - g) := by
  have hfg : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hU : U b p f - U b p g ≠ 0 := by
    intro hz
    have he := same_head_U_difference (p := p) hh
    rw [hz] at he
    have hu := (multiplier_isUnit hb hp (head b f)).ne_zero
    have ht : tail b f - tail b g = 0 := (mul_eq_zero.mp he.symm).resolve_left hu
    apply hfg
    rw [same_head_difference hh, ht, mul_zero]
  have hord := same_residue_order hb hp hh
  have hoU : (U b p f - U b p g).order ≠ ⊤ := order_eq_top.not.mpr hU
  have hnat : (f - g).order.toNat = b + (U b p f - U b p g).order.toNat := by
    rw [hord, ENat.toNat_add (by simp) hoU, ENat.toNat_natCast]
  rw [xNorm, xNorm, ite_eq_right hU, ite_eq_right hfg, hnat]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Nat.cast_add, neg_add, zpow_add₀ hq0, ← zpow_natCast, ← mul_assoc,
    ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, one_mul]

end DleenMath.NegativeHaarDrift.Completion
