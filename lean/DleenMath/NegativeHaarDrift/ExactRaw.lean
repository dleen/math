import DleenMath.NegativeHaarDrift.Dynamics
import Mathlib.RingTheory.PowerSeries.Expand

/-! # The sparse raw series and the exact-rate auxiliary orbit

The coefficient identity is proved by polynomial evaluation at `t E(t)`:
`E · g(t E) = g(0) + t · E · V(g)(t E)`. This identifies the
explicit sparse series with the actual orbit digits without assuming any branches.
-/
namespace DleenMath.NegativeHaarDrift.ExactRaw
open Polynomial

/-- Positions of the ones: `0, p, p+p², ...`. -/
def position (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => p * (position p j + 1)

@[simp] theorem position_zero (p : ℕ) : position p 0 = 0 := rfl
@[simp] theorem position_succ (p j : ℕ) : position p (j + 1) = p * (position p j + 1) := rfl

theorem position_strictMono {p : ℕ} (hp : 2 ≤ p) : StrictMono (position p) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [position_succ]
  nlinarith

theorem position_gap (p j : ℕ) : position p (j + 1) = position p j + p ^ (j + 1) := by
  induction j with
  | zero => simp [position]
  | succ j ih =>
    calc
      position p (j + 1 + 1) = p * (position p (j + 1) + 1) := rfl
      _ = p * (position p j + 1) + p * p ^ (j + 1) := by rw [ih]; ring
      _ = position p (j + 1) + p ^ (j + 1 + 1) := by rw [position_succ, pow_succ]; ring

theorem position_ge_index {p : ℕ} (hp : 2 ≤ p) (j : ℕ) : j ≤ position p j :=
  (position_strictMono hp).id_le j

theorem position_bound {p : ℕ} (hp : 2 ≤ p) (j : ℕ) : position p j + 2 ≤ 2 * p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [position_gap, pow_succ]
    nlinarith [Nat.pow_pos (n := j) (by omega : 0 < p)]

variable {k : Type*} [Field k]
open scoped Classical

noncomputable def digit (p n : ℕ) : k := if ∃ j, n = position p j then 1 else 0
noncomputable def series (p : ℕ) : PowerSeries k := PowerSeries.mk (digit p)

@[simp] theorem coeff_series (p n : ℕ) : PowerSeries.coeff n (series p : PowerSeries k) = digit p n := by
  simp [series]

@[simp] theorem digit_zero (p : ℕ) : digit p 0 = (1 : k) := by
  exact ite_eq_left ⟨0, rfl⟩

@[simp] theorem digit_position (p j : ℕ) : digit p (position p j) = (1 : k) := by
  simp [digit]

theorem digit_zero_or_one (p n : ℕ) : digit p n = (0 : k) ∨ digit p n = (1 : k) := by
  unfold digit
  split_ifs <;> simp

theorem digit_mul_succ {p : ℕ} (hp : 0 < p) (n : ℕ) :
    digit p (p * (n + 1)) = (digit p n : k) := by
  have he : (∃ j, p * (n + 1) = position p j) ↔ ∃ j, n = position p j := by
    constructor
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp at hj; omega
      | succ j =>
        rw [position_succ] at hj
        have hh := Nat.eq_of_mul_eq_mul_left hp hj
        exact ⟨j, by omega⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j + 1, rfl⟩
  simp only [digit, he]

theorem digit_eq_zero_of_not_dvd {p n : ℕ} (hn : ¬ p ∣ n) : digit p n = (0 : k) := by
  unfold digit
  apply ite_eq_right
  rintro ⟨j, rfl⟩
  cases j with
  | zero => exact hn (dvd_zero p)
  | succ j => exact hn ⟨position p j + 1, rfl⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem coeff_pow_char (f : PowerSeries k) (n : ℕ) :
    PowerSeries.coeff n (f ^ p) =
      if p ∣ n then (PowerSeries.coeff (n / p) f) ^ p else 0 := by
  rw [← PowerSeries.map_frobenius_expand p (Fact.out : Nat.Prime p).ne_zero]
  simp only [PowerSeries.coeff_map, frobenius_def, PowerSeries.coeff_expand]
  split_ifs <;> simp_all [(Fact.out : Nat.Prime p).ne_zero]

/-- Equation `raw-algebraic`, with the explicitly stated sparse coefficients. -/
theorem series_equation : (series p : PowerSeries k) = 1 + PowerSeries.X ^ p * series p ^ p := by
  have hp := (Fact.out : Nat.Prime p).pos
  ext n
  by_cases hn : n = 0
  · subst n
    simp [PowerSeries.coeff_X_pow_mul', hp.ne']
  · by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hn (by rw [h, Nat.mul_zero]))
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [coeff_series, digit_mul_succ hp]
      simp only [map_add, PowerSeries.coeff_one, show p * (m + 1) ≠ 0 from Nat.mul_ne_zero hp.ne' (Nat.succ_ne_zero _), ite_false,
        zero_add, PowerSeries.coeff_X_pow_mul']
      rw [ite_eq_left (Nat.le_mul_of_pos_right p (Nat.succ_pos _)),
        show p * (m + 1) - p = p * m by rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel],
        coeff_pow_char p, ite_eq_left (dvd_mul_right p m), Nat.mul_div_cancel_left m hp, coeff_series]
      rcases digit_zero_or_one (k := k) p m with h | h <;> simp [h, hp.ne']
    · rw [coeff_series, digit_eq_zero_of_not_dvd hd]
      simp only [map_add, PowerSeries.coeff_one, hn, ite_false, zero_add,
        PowerSeries.coeff_X_pow_mul']
      split_ifs with hpn
      · rw [coeff_pow_char p, ite_eq_right]
        intro h
        apply hd
        have hh : p ∣ (n - p) + p := dvd_add h (dvd_refl p)
        simpa [Nat.sub_add_cancel hpn] using hh
      · rfl

/-- The auxiliary polynomial map from the proof of Theorem `exact`. -/
noncomputable def auxiliary (p : ℕ) (g : k[X]) : k[X] := divX g + X ^ (p - 1) * g

/-- Its numerator is exactly the manuscript's numerator. -/
theorem auxiliary_identity (g : k[X]) :
    (1 + X ^ p) * g = C (g.coeff 0) + X * auxiliary p g := by
  have hp := (Fact.out : Nat.Prime p).pos
  have hg := X_mul_divX_add g
  have hpow : (X : k[X]) ^ p = X * X ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
  rw [hpow]
  unfold auxiliary
  linear_combination -hg

noncomputable def stateSeries (g : k[X]) : PowerSeries k :=
  series p * Polynomial.eval₂ PowerSeries.C (PowerSeries.X * series p) g

/-- The exact state-series recursion identifying the raw digits. -/
theorem stateSeries_recursion (g : k[X]) :
    stateSeries p g = PowerSeries.C (g.coeff 0) + PowerSeries.X * stateSeries p (auxiliary p g) := by
  have he := congrArg (Polynomial.eval₂ PowerSeries.C (PowerSeries.X * series p))
    (auxiliary_identity p g)
  simp only [eval₂_mul, eval₂_add, eval₂_one, eval₂_pow, eval₂_X, eval₂_C] at he
  have hm : (1 + (PowerSeries.X * series p) ^ p : PowerSeries k) = series p := by
    rw [mul_pow, ← series_equation p]
  rw [hm] at he
  simpa only [stateSeries, mul_assoc] using he

@[simp] theorem stateSeries_constant (g : k[X]) :
    PowerSeries.coeff 0 (stateSeries p g) = g.coeff 0 := by
  rw [stateSeries_recursion p g]
  simp

/-- Every coefficient is the corresponding actual auxiliary-orbit digit. -/
theorem stateSeries_coeff (g : k[X]) (n : ℕ) :
    PowerSeries.coeff n (stateSeries p g) = ((auxiliary p)^[n] g).coeff 0 := by
  induction n generalizing g with
  | zero => exact stateSeries_constant p g
  | succ n ih =>
    rw [stateSeries_recursion p g, map_add, PowerSeries.coeff_C, ite_eq_right (by omega),
      zero_add, PowerSeries.coeff_succ_X_mul, ih, Function.iterate_succ_apply]

/-- Equation `raw-digits`, for the actual auxiliary polynomial orbit. -/
theorem auxiliary_orbit_digit (n : ℕ) :
    ((auxiliary p)^[n] (1 : k[X])).coeff 0 = digit p n := by
  have h := stateSeries_coeff p (1 : k[X]) n
  simpa [stateSeries] using h.symm

theorem auxiliary_natDegree {g : k[X]} (hg : g ≠ 0) :
    (auxiliary p g).natDegree = g.natDegree + (p - 1) := by
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hx : (X ^ (p - 1) * g).natDegree = (p - 1) + g.natDegree := by
    rw [natDegree_mul (by simp) hg, natDegree_X_pow]
  rw [auxiliary, natDegree_add_eq_right_of_natDegree_lt (by
    have hd := natDegree_divX_le (p := g)
    omega), hx]
  omega

theorem auxiliary_iterate_degree (n : ℕ) :
    ((auxiliary p)^[n] (1 : k[X])).natDegree = (p - 1) * n ∧
      (auxiliary p)^[n] (1 : k[X]) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hd := auxiliary_natDegree p ih.2
    have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
    refine ⟨by rw [Nat.mul_succ]; omega, ?_⟩
    intro hz
    rw [hz, natDegree_zero] at hd
    omega

end DleenMath.NegativeHaarDrift.ExactRaw
