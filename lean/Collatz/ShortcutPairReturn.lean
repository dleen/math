import Collatz.ShortcutPairHolding

/-!
# A discounted return barrier for the actual shortcut-pair kernel

A clipped finite-interval potential gives a global pointwise supersolution.
Choosing an interval of order the inverse square root of the discount cost
bounds it by `21 * level * sqrt cost`. No stopping-time or recurrence premise
is assumed in this module.
-/

namespace Collatz.ShortcutPair.Return

/-- The untruncated finite-interval barrier. -/
noncomputable def rawBarrier (H : ℕ) (cost : ℝ) (p : State) : ℝ :=
  (p.level : ℝ) / (H : ℝ) + cost * Holding.exitPotential H p

/-- Clipping at one extends the barrier to all levels. -/
noncomputable def intervalBarrier (H : ℕ) (cost : ℝ) (p : State) : ℝ :=
  min 1 (rawBarrier H cost p)

lemma rawBarrier_nonneg {cost : ℝ} (hc : 0 ≤ cost) (H : ℕ) (p : State) :
    0 ≤ rawBarrier H cost p := by
  have hp := Holding.exitPotential_nonneg H p
  unfold rawBarrier
  positivity

lemma level_div_le_rawBarrier {cost : ℝ} (hc : 0 ≤ cost) (H : ℕ) (p : State) :
    (p.level : ℝ) / (H : ℝ) ≤ rawBarrier H cost p := by
  have hp := mul_nonneg hc (Holding.exitPotential_nonneg H p)
  unfold rawBarrier
  linarith

theorem intervalBarrier_nonneg {cost : ℝ} (hc : 0 ≤ cost) (H : ℕ) (p : State) :
    0 ≤ intervalBarrier H cost p := by
  exact le_min (by norm_num) (rawBarrier_nonneg hc H p)

theorem intervalBarrier_le_one (H : ℕ) (cost : ℝ) (p : State) :
    intervalBarrier H cost p ≤ 1 := min_le_left _ _

lemma intervalBarrier_le_raw (H : ℕ) (cost : ℝ) (p : State) :
    intervalBarrier H cost p ≤ rawBarrier H cost p := min_le_right _ _

lemma intervalBarrier_eq_one {H : ℕ} {cost : ℝ} {p : State}
    (hp : 1 ≤ rawBarrier H cost p) : intervalBarrier H cost p = 1 := min_eq_left hp

lemma intervalBarrier_eq_raw {H : ℕ} {cost : ℝ} {p : State}
    (hp : rawBarrier H cost p ≤ 1) : intervalBarrier H cost p = rawBarrier H cost p :=
  min_eq_right hp

theorem intervalBarrier_zero {H : ℕ} {cost : ℝ} {p : State} (hp : p.level = 0) :
    intervalBarrier H cost p = 0 := by
  have he := Holding.exitPotential_of_boundary (H := H) (Or.inl hp)
  simp [intervalBarrier, rawBarrier, hp, he]

lemma rawBarrier_lt_one_level_lt {H : ℕ} (hH : 0 < H) {cost : ℝ}
    (hc : 0 ≤ cost) {p : State} (hp : rawBarrier H cost p < 1) : p.level < H := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hraw := level_div_le_rawBarrier hc H p
  have hdiv : (p.level : ℝ) / (H : ℝ) < 1 := lt_of_le_of_lt hraw hp
  have hlevel : (p.level : ℝ) < H := by
    have := (div_lt_iff₀ hHr).mp hdiv
    linarith
  exact_mod_cast hlevel

/-- Before clipping, the potential pays the undiscounted cost at an interior state. -/
lemma rawBarrier_drift {H : ℕ} {cost : ℝ} (hc : 0 ≤ cost) {p : State}
    (hp0 : 0 < p.level) (hpH : p.level < H) :
    cost + (rawBarrier H cost (advance p false) + rawBarrier H cost (advance p true)) / 2 ≤
      rawBarrier H cost p := by
  have hd := mul_le_mul_of_nonneg_left (Holding.exitPotential_drift hp0 hpH) hc
  have hm := Holding.advance_level_mean hp0
  unfold rawBarrier
  calc
    cost +
        ((↑(advance p false).level / (H : ℝ) + cost * Holding.exitPotential H (advance p false)) +
        (↑(advance p true).level / (H : ℝ) + cost * Holding.exitPotential H (advance p true))) / 2
        = (((advance p false).level : ℝ) + ((advance p true).level : ℝ)) / 2 / (H : ℝ) +
          cost * (1 + (Holding.exitPotential H (advance p false) +
            Holding.exitPotential H (advance p true)) / 2) := by ring
    _ ≤ (p.level : ℝ) / (H : ℝ) + cost * Holding.exitPotential H p := by
      rw [hm]
      linarith

/-- The clipped barrier is a global discounted supersolution for every positive level. -/
theorem intervalBarrier_supersolution {H : ℕ} (hH : 0 < H) {cost : ℝ}
    (hc0 : 0 ≤ cost) (hc1 : cost ≤ 1) {p : State} (hp : 0 < p.level) :
    cost + (1 - cost) *
      (intervalBarrier H cost (advance p false) + intervalBarrier H cost (advance p true)) / 2 ≤
        intervalBarrier H cost p := by
  by_cases hraw : 1 ≤ rawBarrier H cost p
  · rw [intervalBarrier_eq_one hraw]
    have hf := intervalBarrier_le_one H cost (advance p false)
    have ht := intervalBarrier_le_one H cost (advance p true)
    have hd := mul_le_mul_of_nonneg_left (show
        intervalBarrier H cost (advance p false) + intervalBarrier H cost (advance p true) ≤ 2
        by linarith) (by linarith : 0 ≤ 1 - cost)
    nlinarith
  · have hpH := rawBarrier_lt_one_level_lt hH hc0 (by linarith : rawBarrier H cost p < 1)
    have hd := rawBarrier_drift hc0 hp hpH
    have hf := intervalBarrier_le_raw H cost (advance p false)
    have ht := intervalBarrier_le_raw H cost (advance p true)
    have hfn := intervalBarrier_nonneg hc0 H (advance p false)
    have htn := intervalBarrier_nonneg hc0 H (advance p true)
    have hm := mul_nonneg hc0 (show 0 ≤
      intervalBarrier H cost (advance p false) + intervalBarrier H cost (advance p true)
      by linarith)
    rw [intervalBarrier_eq_raw (by linarith : rawBarrier H cost p ≤ 1)]
    nlinarith

/-- An explicit bound valid at every level, including levels beyond the chosen interval. -/
theorem intervalBarrier_le {H : ℕ} (hH : 0 < H) {cost : ℝ}
    (hc : 0 ≤ cost) (p : State) :
    intervalBarrier H cost p ≤
      (p.level : ℝ) / (H : ℝ) + 10 * cost * (p.level : ℝ) * (H : ℝ) := by
  by_cases hp : p.level ≤ H
  · have hv := mul_le_mul_of_nonneg_left (Holding.exitPotential_le hH hp) hc
    have hr := intervalBarrier_le_raw H cost p
    unfold rawBarrier at hr
    nlinarith
  · have hHr : (0 : ℝ) < H := by exact_mod_cast hH
    have hlevel : (H : ℝ) ≤ p.level := by exact_mod_cast (by omega : H ≤ p.level)
    have hdiv := (one_le_div hHr).mpr hlevel
    have hb := intervalBarrier_le_one H cost p
    have hm : (0 : ℝ) ≤ 10 * cost * (p.level : ℝ) * (H : ℝ) := by positivity
    linarith

/-- The canonical interval length for a positive discount cost. -/
noncomputable def barrierHeight (cost : ℝ) : ℕ := Nat.ceil (1 / Real.sqrt cost)

lemma barrierHeight_pos {cost : ℝ} (hc : 0 < cost) : 0 < barrierHeight cost := by
  exact Nat.ceil_pos.mpr (one_div_pos.mpr (Real.sqrt_pos.mpr hc))

lemma barrierHeight_reciprocal_le {cost : ℝ} (hc : 0 < cost) :
    1 / (barrierHeight cost : ℝ) ≤ Real.sqrt cost := by
  have hh : (0 : ℝ) < barrierHeight cost := by exact_mod_cast barrierHeight_pos hc
  apply (one_div_le hh (Real.sqrt_pos.mpr hc)).mpr
  exact Nat.le_ceil _

lemma barrierHeight_le {cost : ℝ} (hc0 : 0 < cost) (hc1 : cost ≤ 1) :
    (barrierHeight cost : ℝ) ≤ 2 / Real.sqrt cost := by
  have hs : 0 < Real.sqrt cost := Real.sqrt_pos.mpr hc0
  have hs1 : Real.sqrt cost ≤ 1 := Real.sqrt_le_one.mpr hc1
  have hinv : 1 ≤ 1 / Real.sqrt cost := (one_le_div hs).mpr hs1
  have hceil : (barrierHeight cost : ℝ) < 1 / Real.sqrt cost + 1 :=
    Nat.ceil_lt_add_one (le_of_lt (one_div_pos.mpr hs))
  calc
    (barrierHeight cost : ℝ) ≤ 1 / Real.sqrt cost + 1 := le_of_lt hceil
    _ ≤ 1 / Real.sqrt cost + 1 / Real.sqrt cost := by linarith
    _ = 2 / Real.sqrt cost := by ring

lemma cost_mul_barrierHeight_le {cost : ℝ} (hc0 : 0 < cost) (hc1 : cost ≤ 1) :
    cost * (barrierHeight cost : ℝ) ≤ 2 * Real.sqrt cost := by
  have hs : 0 < Real.sqrt cost := Real.sqrt_pos.mpr hc0
  have hsq := Real.sq_sqrt (le_of_lt hc0)
  calc
    cost * (barrierHeight cost : ℝ) ≤ cost * (2 / Real.sqrt cost) :=
      mul_le_mul_of_nonneg_left (barrierHeight_le hc0 hc1) (le_of_lt hc0)
    _ = 2 * Real.sqrt cost := by
      field_simp [ne_of_gt hs]
      nlinarith

/-- The canonical global discounted return barrier. -/
noncomputable def returnBarrier (cost : ℝ) (p : State) : ℝ :=
  intervalBarrier (barrierHeight cost) cost p

theorem returnBarrier_nonneg {cost : ℝ} (hc : 0 ≤ cost) (p : State) :
    0 ≤ returnBarrier cost p := intervalBarrier_nonneg hc _ p

theorem returnBarrier_le_one (cost : ℝ) (p : State) : returnBarrier cost p ≤ 1 :=
  intervalBarrier_le_one _ cost p

theorem returnBarrier_zero {cost : ℝ} {p : State} (hp : p.level = 0) :
    returnBarrier cost p = 0 := intervalBarrier_zero hp

/-- The explicit square-root estimate for the global barrier. -/
theorem returnBarrier_le {cost : ℝ} (hc0 : 0 < cost) (hc1 : cost ≤ 1) (p : State) :
    returnBarrier cost p ≤ 21 * (p.level : ℝ) * Real.sqrt cost := by
  have hb := intervalBarrier_le (barrierHeight_pos hc0) (le_of_lt hc0) p
  have hr := mul_le_mul_of_nonneg_left (barrierHeight_reciprocal_le hc0)
    (by positivity : (0 : ℝ) ≤ p.level)
  have hc := mul_le_mul_of_nonneg_left (cost_mul_barrierHeight_le hc0 hc1)
    (by positivity : (0 : ℝ) ≤ 10 * p.level)
  have hfirst : (p.level : ℝ) / (barrierHeight cost : ℝ) ≤
      (p.level : ℝ) * Real.sqrt cost := by simpa [div_eq_mul_inv] using hr
  unfold returnBarrier
  nlinarith

theorem returnBarrier_supersolution {cost : ℝ} (hc0 : 0 < cost) (hc1 : cost ≤ 1)
    {p : State} (hp : 0 < p.level) :
    cost + (1 - cost) * (returnBarrier cost (advance p false) +
      returnBarrier cost (advance p true)) / 2 ≤ returnBarrier cost p :=
  intervalBarrier_supersolution (barrierHeight_pos hc0) (le_of_lt hc0) hc1 hp

#print axioms intervalBarrier_nonneg
#print axioms intervalBarrier_le_one
#print axioms intervalBarrier_zero
#print axioms intervalBarrier_supersolution
#print axioms intervalBarrier_le
#print axioms barrierHeight_pos
#print axioms barrierHeight_reciprocal_le
#print axioms barrierHeight_le
#print axioms returnBarrier_nonneg
#print axioms returnBarrier_le_one
#print axioms returnBarrier_zero
#print axioms returnBarrier_le
#print axioms returnBarrier_supersolution

end Collatz.ShortcutPair.Return
