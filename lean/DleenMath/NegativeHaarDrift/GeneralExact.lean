import DleenMath.NegativeHaarDrift.ExactRaw

/-! # The general-field exact-rate orbit of Theorem 1 -/
namespace DleenMath.NegativeHaarDrift.GeneralExact
open Polynomial
open scoped Classical
variable {k : Type*} [Field k]

noncomputable def drop (b : ℕ) (f : k[X]) : k[X] := divX^[b] f
noncomputable def residue (b : ℕ) (f : k[X]) : k[X] := f - X ^ b * drop b f
noncomputable def U (b p : ℕ) (f : k[X]) : k[X] :=
  drop b ((if residue b f = 0 ∨ residue b f = 1 then 1 + X ^ (b * p) else 1) * f)

theorem drop_add (b : ℕ) (f g : k[X]) : drop b (f + g) = drop b f + drop b g := by
  ext j
  simp [drop, coeff_divX_iterate]

theorem drop_X_pow (b : ℕ) (f : k[X]) : drop b (X ^ b * f) = f := by
  induction b generalizing f with
  | zero => simp [drop]
  | succ b ih =>
    change divX^[b] (divX (X ^ (b + 1) * f)) = f
    rw [show X ^ (b + 1) * f = X * (X ^ b * f) by ring, divX_X_mul]
    exact ih f

theorem drop_C {b : ℕ} (hb : 0 < b) (c : k) : drop b (C c) = 0 := by
  ext j
  simp only [drop, coeff_divX_iterate, coeff_zero]
  rw [coeff_C, ite_eq_right (by omega : j + b ≠ 0)]

theorem drop_expand {b : ℕ} (hb : 0 < b) (g : k[X]) :
    drop b (expand k b g) = expand k b (divX g) := by
  have h := congrArg (expand k b) (X_mul_divX_add g)
  simp only [map_add, map_mul, expand_X, expand_C] at h
  rw [← h, drop_add, drop_X_pow, drop_C hb, add_zero]

theorem residue_expand {b : ℕ} (hb : 0 < b) (g : k[X]) :
    residue b (expand k b g) = C (g.coeff 0) := by
  rw [residue, drop_expand hb]
  have h := congrArg (expand k b) (X_mul_divX_add g)
  simp only [map_add, map_mul, expand_X, expand_C] at h
  linear_combination -h

theorem residue_coeff_eq_zero (b : ℕ) (f : k[X]) (j : ℕ) (hj : b ≤ j) :
    (residue b f).coeff j = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [residue, coeff_sub, show b + j = j + b by omega, coeff_X_pow_mul]
  simp only [drop, coeff_divX_iterate, sub_self]

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

/-- The branch condition is derived from the explicit raw digits, not assumed
for the orbit. This single-step lemma records the condition needed at a state. -/
theorem U_expand {b : ℕ} (hb : 0 < b) (g : k[X]) (hg : g.coeff 0 = 0 ∨ g.coeff 0 = 1) :
    U b p (expand k b g) = expand k b (ExactRaw.auxiliary p g) := by
  have hr : residue b (expand k b g) = 0 ∨ residue b (expand k b g) = 1 := by
    rw [residue_expand hb]
    rcases hg with hg | hg <;> simp [hg]
  rw [U, ite_eq_left hr, add_mul, one_mul, drop_add, drop_expand hb]
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have he : b * p = b + b * (p - 1) := by
    calc
      b * p = b * ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp]
      _ = b + b * (p - 1) := by ring
  have hx : X ^ (b * p) * expand k b g = X ^ b * (X ^ (b * (p - 1)) * expand k b g) := by
    rw [he, pow_add]
    ring
  rw [hx, drop_X_pow]
  simp only [ExactRaw.auxiliary, map_add, map_mul, map_pow, expand_X]
  rw [← pow_mul]

/-- The actual exceptional-residue map follows the auxiliary orbit. -/
theorem orbit {b : ℕ} (hb : 0 < b) (n : ℕ) :
    (U b p)^[n] (1 : k[X]) = expand k b ((ExactRaw.auxiliary p)^[n] 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, U_expand p hb]
    · rw [Function.iterate_succ_apply']
    · rw [ExactRaw.auxiliary_orbit_digit p]
      exact ExactRaw.digit_zero_or_one p n

/-- Equation `exact-degree`, over every field of characteristic `p`. -/
theorem exact_degree {b : ℕ} (hb : 0 < b) (n : ℕ) :
    ((U b p)^[n] (1 : k[X])).natDegree = b * (p - 1) * n := by
  rw [orbit p hb, natDegree_expand, (ExactRaw.auxiliary_iterate_degree p n).1]
  ring

/-- Equation `raw-digits`, for the complete residue representative modulo `X^b`. -/
theorem raw_residue {b : ℕ} (hb : 0 < b) (n : ℕ) :
    residue b ((U b p)^[n] (1 : k[X])) = C (ExactRaw.digit p n) := by
  rw [orbit p hb, residue_expand hb, ExactRaw.auxiliary_orbit_digit p]

theorem auxiliary_map {K : Type*} [Field K] (f : K →+* k) (g : K[X]) :
    map f (ExactRaw.auxiliary p g) = ExactRaw.auxiliary p (map f g) := by
  have hd : map f (divX g) = divX (map f g) := by ext n; simp [coeff_divX]
  simp [ExactRaw.auxiliary, hd]

/-- Membership in the prime-field polynomial subring `F_p[x^b]`, with an
explicit coefficient-map witness. -/
theorem orbit_prime_field {b : ℕ} (hb : 0 < b) (n : ℕ) :
    ∃ g : (ZMod p)[X], (U b p)^[n] (1 : k[X]) =
      expand k b (map (ZMod.castHom dvd_rfl k) g) := by
  refine ⟨(ExactRaw.auxiliary p)^[n] 1, ?_⟩
  rw [orbit p hb]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', auxiliary_map p, ← ih]

end DleenMath.NegativeHaarDrift.GeneralExact
