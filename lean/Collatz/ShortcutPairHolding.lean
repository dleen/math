import Collatz.ShortcutPairKernel
import Collatz.ShortcutPairGreen
import Collatz.ShortcutPairValuation

/-!
# A physical-step exit potential for the actual shortcut-pair kernel

The Green potential pays changes of level; the valuation potential pays even-offset
holding steps. All estimates are deterministic inequalities for `advance` itself.
-/

namespace Collatz.ShortcutPair.Holding

open scoped BigOperators

/-- The weight assigned to each positive level. -/
noncomputable def levelWeight (s : ℕ) : ℝ := (Valuation.levelExponent s : ℝ) + 2

/-- The valuation potential at the current signed offset. -/
noncomputable def holdingPotential (p : State) : ℝ :=
  (Valuation.holdingBound (Valuation.levelExponent p.level) p.offset : ℝ)

/-- The potential is stopped on leaving the open interval of levels `(0,H)`. -/
noncomputable def exitPotential (H : ℕ) (p : State) : ℝ :=
  if p.level = 0 ∨ H ≤ p.level then 0
  else Green.potential H levelWeight p.level + holdingPotential p - levelWeight p.level

lemma levelWeight_nonneg (s : ℕ) : 0 ≤ levelWeight s := by
  unfold levelWeight
  positivity

lemma holdingPotential_nonneg (p : State) : 0 ≤ holdingPotential p := by
  unfold holdingPotential
  positivity

lemma holdingPotential_le (p : State) : holdingPotential p ≤ levelWeight p.level := by
  have hv := Valuation.holdingBound_le (Valuation.levelExponent p.level) p.offset
  unfold holdingPotential levelWeight
  exact_mod_cast hv

lemma holdingPotential_of_odd {p : State} (hp : 0 < p.level) (hD : p.offset % 2 ≠ 0) :
    holdingPotential p = 1 := by
  have he : 0 < Valuation.levelExponent p.level := by
    have := Valuation.levelExponent_pos hp
    omega
  have ho : Odd p.offset := Int.odd_iff.mpr (by omega)
  simp [holdingPotential, Valuation.holdingBound_of_odd he ho]

lemma sum_levelWeight {H : ℕ} (hH : 0 < H) :
    ∑ j ∈ Finset.Icc 1 (H - 1), levelWeight j ≤ 5 * (H : ℝ) := by
  unfold levelWeight
  exact_mod_cast Valuation.sum_levelExponent H (by omega)

lemma exitPotential_of_boundary {H : ℕ} {p : State} (hp : p.level = 0 ∨ H ≤ p.level) :
    exitPotential H p = 0 := by simp [exitPotential, hp]

lemma exitPotential_of_interior {H : ℕ} {p : State}
    (hp0 : 0 < p.level) (hpH : p.level < H) :
    exitPotential H p =
      Green.potential H levelWeight p.level + holdingPotential p - levelWeight p.level := by
  unfold exitPotential
  rw [ite_eq_right (by omega : ¬(p.level = 0 ∨ H ≤ p.level))]

/-- Nonnegativity holds even for states outside the interval, where the potential is zero. -/
theorem exitPotential_nonneg (H : ℕ) (p : State) : 0 ≤ exitPotential H p := by
  by_cases hb : p.level = 0 ∨ H ≤ p.level
  · rw [exitPotential_of_boundary hb]
  · have hp0 : 0 < p.level := by omega
    have hpH : p.level < H := by omega
    rw [exitPotential_of_interior hp0 hpH]
    have hg := Green.weight_le_potential hp0 hpH
      (fun j _ => levelWeight_nonneg j)
    have hh := holdingPotential_nonneg p
    linarith

lemma exitPotential_le_green {H : ℕ} {p : State} (hp : p.level ≤ H) :
    exitPotential H p ≤ Green.potential H levelWeight p.level := by
  by_cases hb : p.level = 0 ∨ H ≤ p.level
  · rw [exitPotential_of_boundary hb]
    exact Green.potential_nonneg hp (fun j _ => levelWeight_nonneg j)
  · rw [exitPotential_of_interior (by omega) (by omega)]
    have hh := holdingPotential_le p
    linarith

/-- The initial physical-step exit potential has a uniform linear bound in the barrier. -/
theorem exitPotential_le {H : ℕ} (hH : 0 < H) {p : State} (hp : p.level ≤ H) :
    exitPotential H p ≤ 10 * (p.level : ℝ) * (H : ℝ) := by
  have hg := Green.potential_le_twice_level_sum hp
    (fun j _ => levelWeight_nonneg j)
  have hs := sum_levelWeight hH
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * p.level)
  have he := exitPotential_le_green hp
  nlinarith

lemma advance_level_even {p : State} (hD : p.offset % 2 = 0) (a : Bool) :
    (advance p a).level = p.level := by
  rcases p with ⟨s, D⟩
  cases a <;> simp_all [advance]

lemma advance_level_odd_false {p : State} (hD : p.offset % 2 ≠ 0) :
    (advance p false).level = p.level + 1 := by
  rcases p with ⟨s, D⟩
  simp_all [advance]

lemma advance_level_odd_true {p : State} (hp : 0 < p.level) (hD : p.offset % 2 ≠ 0) :
    (advance p true).level = p.level - 1 := by
  rcases p with ⟨s, D⟩
  cases s <;> simp_all [advance]

/-- Each actual transition increases level by at most one. -/
theorem advance_level_le_succ (p : State) (a : Bool) :
    (advance p a).level ≤ p.level + 1 := by
  rcases p with ⟨s, D⟩
  cases s <;> cases a <;> by_cases hD : D % 2 = 0 <;> simp [advance, hD]
  omega

/-- Each actual transition decreases level by at most one. -/
theorem level_le_advance_level_succ (p : State) (a : Bool) :
    p.level ≤ (advance p a).level + 1 := by
  rcases p with ⟨s, D⟩
  cases s <;> cases a <;> by_cases hD : D % 2 = 0 <;> simp [advance, hD]

/-- At a positive level the mean of the two actual successor levels is unchanged. -/
theorem advance_level_mean {p : State} (hp : 0 < p.level) :
    (((advance p false).level : ℝ) + ((advance p true).level : ℝ)) / 2 = (p.level : ℝ) := by
  by_cases hD : p.offset % 2 = 0
  · rw [advance_level_even hD false, advance_level_even hD true]
    ring
  · rw [advance_level_odd_false hD, advance_level_odd_true hp hD]
    rw [Nat.cast_sub (by omega : 1 ≤ p.level)]
    push_cast
    ring

/-- The quadratic level estimate also includes the actual reflection from level zero. -/
theorem advance_level_sq_mean_le (p : State) :
    ((((advance p false).level : ℝ) ^ 2 + ((advance p true).level : ℝ) ^ 2) / 2) ≤
      (p.level : ℝ) ^ 2 + 1 := by
  rcases p with ⟨s, D⟩
  cases s <;> by_cases hD : D % 2 = 0 <;> simp [advance, hD]
  nlinarith

/-- The valuation inequality specializes to one even-offset row of the actual kernel. -/
theorem holdingPotential_even {p : State} (hp : 0 < p.level) (hD : p.offset % 2 = 0) :
    1 + (holdingPotential (advance p false) + holdingPotential (advance p true)) / 2 ≤
      holdingPotential p := by
  rcases p with ⟨s, D⟩
  change 0 < s at hp
  change D % 2 = 0 at hD
  have he : 0 < Valuation.levelExponent s := by
    have := Valuation.levelExponent_pos hp
    omega
  have hEven : Even D := even_iff_two_dvd.mpr (Int.dvd_iff_emod_eq_zero.mpr hD)
  have hv := Valuation.holding_inequality he (Valuation.levelCoefficient_ne_zero hp)
    (Valuation.v_levelCoefficient hp) hEven
  have heq : 3 * D + (1 - (3 : ℤ) ^ s) = 3 * D + 1 - (3 : ℤ) ^ s := by ring
  rw [heq] at hv
  have hvR :
      (Valuation.holdingBound (Valuation.levelExponent s) (D / 2) : ℝ) +
      (Valuation.holdingBound (Valuation.levelExponent s) ((3 * D + 1 - (3 : ℤ) ^ s) / 2) : ℝ) + 2 ≤
        2 * (Valuation.holdingBound (Valuation.levelExponent s) D : ℝ) := by
    exact_mod_cast hv
  simp only [advance_even_false s D hD, advance_even_true s D hD, holdingPotential]
  linarith

/-- Every physical step within the level interval is paid by the exit potential. -/
theorem exitPotential_drift {H : ℕ} {p : State}
    (hp0 : 0 < p.level) (hpH : p.level < H) :
    1 + (exitPotential H (advance p false) + exitPotential H (advance p true)) / 2 ≤
      exitPotential H p := by
  by_cases hD : p.offset % 2 = 0
  · have hf := advance_level_even hD false
    have ht := advance_level_even hD true
    rw [exitPotential_of_interior (by omega : 0 < (advance p false).level)
        (by omega : (advance p false).level < H),
      exitPotential_of_interior (by omega : 0 < (advance p true).level)
        (by omega : (advance p true).level < H),
      exitPotential_of_interior hp0 hpH, hf, ht]
    have hh := holdingPotential_even hp0 hD
    linarith
  · have hf := advance_level_odd_false hD
    have ht := advance_level_odd_true hp0 hD
    have hfH : (advance p false).level ≤ H := by omega
    have htH : (advance p true).level ≤ H := by omega
    have hgf := exitPotential_le_green hfH
    have hgt := exitPotential_le_green htH
    rw [hf] at hgf
    rw [ht] at hgt
    have hg := Green.potential_laplacian levelWeight hp0 hpH
    rw [exitPotential_of_interior hp0 hpH, holdingPotential_of_odd hp0 hD]
    linarith

#print axioms exitPotential_nonneg
#print axioms exitPotential_le
#print axioms holdingPotential_even
#print axioms exitPotential_drift
#print axioms advance_level_mean
#print axioms advance_level_le_succ
#print axioms level_le_advance_level_succ
#print axioms advance_level_sq_mean_le

end Collatz.ShortcutPair.Holding
