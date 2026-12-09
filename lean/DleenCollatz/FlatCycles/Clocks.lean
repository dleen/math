import DleenCollatz.FlatCycles.Assembly
import DleenCollatz.FlatCycles.Profiles
import DleenCollatz.FlatCycles.Packing

/-! # Paper 20: global cyclic clocks and the minimum-discrepancy origin -/

namespace Collatz.FlatCycles.OddCycle

open scoped BigOperators

noncomputable section

variable {R : ℕ} [NeZero R]

theorem clock_eq_sum (C : OddCycle R) (i : ZMod R) (t : ℕ) :
    C.clock i t = ∑ j ∈ Finset.range t, C.gap (i+j) := by
  induction t with
  | zero => simp [clock]
  | succ t ih => rw [clock, Finset.sum_range_succ, ih, Nat.add_comm]

/-- Every odd origin has the same total shortcut period. -/
theorem clock_full (C : OddCycle R) (i : ZMod R) : C.clock i R = C.period := by
  rw [clock_eq_sum, ← Fin.sum_univ_eq_sum_range]
  have hfin : (∑ j : Fin R, C.gap (i+(j.val : ZMod R))) = ∑ j : ZMod R, C.gap (i+j) := by
    let e : Fin R ≃ ZMod R := {
      toFun := fun j => (j.val : ZMod R)
      invFun := fun j => ⟨j.val, j.val_lt⟩
      left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      right_inv := fun j => ZMod.natCast_zmod_val j }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hfin]
  exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)

/-- Additivity of the actual shortcut clock, retaining the shifted odd origin. -/
theorem clock_add (C : OddCycle R) (i : ZMod R) (s t : ℕ) :
    C.clock i (s+t) = C.clock i s+C.clock (i+s) t := by
  induction t with
  | zero => simp [clock]
  | succ t ih =>
    rw [show s+(t+1) = (s+t)+1 by omega, clock, ih, clock]
    have he : i+((s+t : ℕ) : ZMod R) = (i+s)+t := by push_cast; abel
    rw [he]
    omega

theorem clock_add_period (C : OddCycle R) (i : ZMod R) (t : ℕ) :
    C.clock i (t+R) = C.clock i t+C.period := by rw [clock_add, clock_full]

theorem clock_add_period_mul (C : OddCycle R) (i : ZMod R) (t q : ℕ) :
    C.clock i (t+q*R) = C.clock i t+q*C.period := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show t+(q+1)*R = (t+q*R)+R by ring, clock_add_period, ih]
    ring

theorem clock_div_mod (C : OddCycle R) (i : ZMod R) (t : ℕ) :
    C.clock i t = C.clock i (t%R)+(t/R)*C.period := by
  have hh := C.clock_add_period_mul i (t%R) (t/R)
  have he : t%R+(t/R)*R = t := by nlinarith [Nat.mod_add_div t R]
  rw [he] at hh
  exact hh

theorem clock_strictMono (C : OddCycle R) (i : ZMod R) : StrictMono (C.clock i) := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [clock]
  exact Nat.lt_add_of_pos_left (C.gap_pos _)

theorem period_pos (C : OddCycle R) : 0 < C.period := by
  rw [← C.clock_full 0]
  exact C.clock_pos 0 (NeZero.pos R)

theorem clockDefect_eq_normalizedDefect (C : OddCycle R) (i : ZMod R) :
    C.clockDefect i = C.normalizedDefect := by simp only [clockDefect, normalizedDefect, clock_full]

/-- A nontrivial primitive cycle has every odd state above the checked descent range. -/
theorem state_gt_checked (C : OddCycle R) (hR : R ≠ 1) (i : ZMod R) : 399327 < C.state i := by
  by_contra h
  exact hR (C.small_state_trivial i (by omega))

/-- The elementary upper clock bound holds before any normalization. -/
theorem period_le_twice (C : OddCycle R) : C.period ≤ 2*R := by
  have hprod : (∏ i, (3*C.state i+1)) ≤ ∏ i, 4*C.state i :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => by have := C.positive i; omega)
  have he : (∏ i, 4*C.state i) = 2^(2*R)*(∏ i, C.state i) := by
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, ZMod.card]
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul]
  rw [← C.product_identity, he] at hprod
  have hp : 0 < ∏ i, C.state i := Finset.prod_pos (fun i _ => C.positive i)
  have hpow : 2^C.period ≤ 2^(2*R) := Nat.le_of_mul_le_mul_right hprod hp
  exact (Nat.pow_le_pow_iff_right (by decide)).mp hpow

/-- Equality at slope two forces the trivial cycle; nontrivial cycles have `α<2`. -/
theorem period_lt_twice (C : OddCycle R) (hR : R ≠ 1) : C.period < 2*R := by
  have hprod : (∏ i, (3*C.state i+1)) < ∏ i, 4*C.state i :=
    Finset.prod_lt_prod_of_nonempty₀
      (f := fun i : ZMod R => 3*C.state i+1) (g := fun i => 4*C.state i)
      (fun i _ => by positivity)
      (fun i _ => by have := C.state_gt_checked hR i; omega) (by simp)
  have he : (∏ i, 4*C.state i) = 2^(2*R)*(∏ i, C.state i) := by
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, ZMod.card]
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul]
  rw [← C.product_identity, he] at hprod
  have hpow : 2^C.period < 2^(2*R) := Nat.lt_of_mul_lt_mul_right hprod
  by_contra h
  have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2*R ≤ C.period by omega)
  omega

/-- Discrepancy, viewed as a periodic function of the odd index. -/
def discrepancy (C : OddCycle R) (i a : ZMod R) : ℝ :=
  (a.val : ℝ)*(C.period : ℝ)/R-(C.clock i a.val : ℝ)

theorem discrepancy_natCast (C : OddCycle R) (i : ZMod R) (a : ℕ) :
    C.discrepancy i a = (a : ℝ)*(C.period : ℝ)/R-(C.clock i a : ℝ) := by
  unfold discrepancy
  rw [ZMod.val_natCast, C.clock_div_mod i a]
  have hR : (R : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne R
  have hh : ((a%R : ℕ) : ℝ)+(a/R : ℕ)*(R : ℝ) = a := by
    exact_mod_cast (show a%R+(a/R)*R = a by nlinarith [Nat.mod_add_div a R])
  push_cast
  field_simp
  nlinarith

/-- The difference of two discrepancies is exactly the recentered clock error. -/
theorem discrepancy_add (C : OddCycle R) (i : ZMod R) (a t : ℕ) :
    C.discrepancy i (a+t : ℕ)-C.discrepancy i a =
      (t : ℝ)*(C.period : ℝ)/R-(C.clock (i+a) t : ℝ) := by
  rw [discrepancy_natCast, discrepancy_natCast, C.clock_add]
  push_cast
  ring

/-- Moving to a minimum discrepancy makes every recentered discrepancy nonnegative. -/
theorem exists_normalized_origin (C : OddCycle R) :
    ∃ i : ZMod R, ∀ t : ℕ, 0 ≤ (t : ℝ)*(C.period : ℝ)/R-(C.clock i t : ℝ) := by
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (C.discrepancy 0) (by simp)
  refine ⟨a, fun t => ?_⟩
  have hmin := ha ((a.val+t : ℕ) : ZMod R) (by simp)
  have hd := C.discrepancy_add 0 a.val t
  simp only [ZMod.natCast_zmod_val, zero_add] at hd
  linarith

/-- Every actual positive cycle admits the manuscript's floor normalization. -/
theorem exists_floor_profile (C : OddCycle R) :
    ∃ i : ZMod R, ∃ d : ℕ → ℕ, d 0 = 0 ∧
      (∀ t, C.clock i t+d t = t*C.period/R) ∧ (∀ t, d (t+R) = d t) := by
  obtain ⟨i, hi⟩ := C.exists_normalized_origin
  have hfloor (t : ℕ) : C.clock i t ≤ t*C.period/R := by
    have hh : (C.clock i t : ℝ) ≤ ((t*C.period : ℕ) : ℝ)/R := by push_cast; linarith [hi t]
    have hf := Nat.le_floor hh
    rw [Nat.floor_div_eq_div] at hf
    exact hf
  let d : ℕ → ℕ := fun t => t*C.period/R-C.clock i t
  refine ⟨i, d, ?_, ?_, ?_⟩
  · simp [d, clock]
  · intro t
    exact Nat.add_sub_of_le (hfloor t)
  · intro t
    have hc := C.clock_add_period i t
    have he : (t+R)*C.period/R = t*C.period/R+C.period := by
      rw [add_mul, Nat.add_mul_div_left _ _ (NeZero.pos R)]
    dsimp [d]
    rw [he, hc]
    omega

end
end Collatz.FlatCycles.OddCycle
