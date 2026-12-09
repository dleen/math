import DleenMath.IntervalEndpoints.Core

/-!
# Canonical ceiling starts and finite gap histories (Paper 18)

The integer definition works for negative starts as well. The carry is proved
to be the canonical residue, and the real ceiling identity is derived from it.
-/
namespace DleenMath.IntervalEndpoints
open scoped BigOperators

/-- Integer implementation of `ceil(P*z/q)`. -/
def ceilingStep (P q z : ℤ) : ℤ := -((-P * z) / q)

/-- Canonical digit of a ceiling step. -/
def ceilingDigit (P q z : ℤ) : ℤ := (-P * z) % q

/-- Exact ceiling recurrence, before any size or sign assumptions. -/
theorem ceilingStep_equation (P q z : ℤ) :
    q * ceilingStep P q z = P * z + ceilingDigit P q z := by
  have h := Int.emod_add_mul_ediv (-P * z) q
  dsimp [ceilingStep, ceilingDigit]
  nlinarith

/-- The digit alphabet in `sec:canonical-shift-errors` and `thm:sft-horizon`. -/
theorem ceilingDigit_bounds (P q z : ℤ) (hq : 0 < q) :
    0 ≤ ceilingDigit P q z ∧ ceilingDigit P q z ≤ q - 1 := by
  have h1 := Int.emod_nonneg (-P * z) (ne_of_gt hq)
  have h2 := Int.emod_lt_of_pos (-P * z) hq
  exact ⟨h1, by dsimp [ceilingDigit]; omega⟩

/-- The integer implementation is the actual real ceiling map. -/
theorem ceilingStep_eq_ceil (P q z : ℤ) (hq : 0 < q) :
    ceilingStep P q z = ⌈(P : ℝ) * z / q⌉ := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have he : (q : ℝ) * ceilingStep P q z = (P : ℝ) * z + ceilingDigit P q z := by
    exact_mod_cast ceilingStep_equation P q z
  have hb := ceilingDigit_bounds P q z hq
  have h0 : (0 : ℝ) ≤ ceilingDigit P q z := by exact_mod_cast hb.1
  have h1 : (ceilingDigit P q z : ℝ) ≤ (q : ℝ) - 1 := by exact_mod_cast hb.2
  symm
  apply Int.ceil_eq_iff.mpr
  constructor
  · apply (lt_div_iff₀ hqr).mpr
    nlinarith
  · apply (div_le_iff₀ hqr).mpr
    nlinarith

/-- The full canonical orbit, including time zero. -/
def ceilingOrbit (P q z : ℤ) : ℕ → ℤ
  | 0 => z
  | n + 1 => ceilingStep P q (ceilingOrbit P q z n)

@[simp] theorem ceilingOrbit_zero (P q z : ℤ) : ceilingOrbit P q z 0 = z := rfl

@[simp] theorem ceilingOrbit_succ (P q z : ℤ) (n : ℕ) :
    ceilingOrbit P q z (n + 1) = ceilingStep P q (ceilingOrbit P q z n) := rfl

/-- The canonical orbit satisfies the manuscript's integer lift. -/
theorem ceilingOrbit_equation (P q z : ℤ) (n : ℕ) :
    q * ceilingOrbit P q z (n + 1) =
      P * ceilingOrbit P q z n + ceilingDigit P q (ceilingOrbit P q z n) :=
  ceilingStep_equation _ _ _

@[simp] theorem carry_ceilingOrbit (P q z : ℤ) (n : ℕ) :
    carry P q (ceilingOrbit P q z) n = ceilingDigit P q (ceilingOrbit P q z n) := by
  unfold carry
  rw [ceilingOrbit_equation]
  ring

/-- Positive states strictly increase in every base `P/q>1`. -/
theorem ceilingStep_gt (P q z : ℤ) (hq : 0 < q) (hP : q < P) (hz : 0 < z) :
    z < ceilingStep P q z := by
  have he := ceilingStep_equation P q z
  have hb := (ceilingDigit_bounds P q z hq).1
  nlinarith

/-- Positive canonical ceiling orbits are strictly increasing. -/
theorem ceilingOrbit_strictMono (P q z : ℤ) (hq : 0 < q) (hP : q < P) (hz : 0 < z) :
    StrictMono (ceilingOrbit P q z) := by
  have hpos (n : ℕ) : 0 < ceilingOrbit P q z n := by
    induction n with
    | zero => exact hz
    | succ n ih => exact lt_trans ih (ceilingStep_gt P q _ hq hP ih)
  exact strictMono_nat_of_lt_succ (fun n => ceilingStep_gt P q _ hq hP (hpos n))

/-- The exact canonical geometric bounds in `sec:canonical-shift-errors`.
The upper estimate also retains the useful subtraction of `B`. -/
theorem ceilingOrbit_growth (P q z : ℤ) (hq : 0 < q) (hP : q < P) (_hz : 0 < z)
    (n : ℕ) :
    (z : ℝ) * (P / q : ℝ) ^ n ≤ ceilingOrbit P q z n ∧
    (ceilingOrbit P q z n : ℝ) + (q - 1 : ℝ) / (P - q) ≤
      ((z : ℝ) + (q - 1 : ℝ) / (P - q)) * (P / q : ℝ) ^ n := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpr : (q : ℝ) < P := by exact_mod_cast hP
  let B : ℝ := (q - 1 : ℝ) / (P - q)
  have hB : (P - q : ℝ) * B = q - 1 := by
    dsimp [B]
    field_simp
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (q : ℝ) * ceilingOrbit P q z (n + 1) =
        (P : ℝ) * ceilingOrbit P q z n + ceilingDigit P q (ceilingOrbit P q z n) := by
      exact_mod_cast ceilingOrbit_equation P q z n
    have hb := ceilingDigit_bounds P q (ceilingOrbit P q z n) hq
    have he0 : (0 : ℝ) ≤ ceilingDigit P q (ceilingOrbit P q z n) := by exact_mod_cast hb.1
    have he1 : (ceilingDigit P q (ceilingOrbit P q z n) : ℝ) ≤ (q : ℝ) - 1 := by
      exact_mod_cast hb.2
    have hpr0 : (0 : ℝ) ≤ P := by linarith
    have hil := mul_le_mul_of_nonneg_left ih.1 hpr0
    have hiu := mul_le_mul_of_nonneg_left ih.2 hpr0
    change (P : ℝ) * ((ceilingOrbit P q z n : ℝ) + B) ≤
      (P : ℝ) * (((z : ℝ) + B) * (P / q : ℝ) ^ n) at hiu
    have hc (v : ℝ) : (q : ℝ) * (v * (P / q : ℝ)) = P * v := by field_simp
    rw [pow_succ]
    constructor
    · apply (mul_le_mul_iff_right₀ hqr).mp
      rw [show (q : ℝ) * ((z : ℝ) * ((P / q : ℝ) ^ n * (P / q : ℝ))) =
          P * ((z : ℝ) * (P / q : ℝ) ^ n) by simpa only [mul_assoc] using hc ((z : ℝ) * (P / q : ℝ) ^ n)]
      linarith
    · change (ceilingOrbit P q z (n + 1) : ℝ) + B ≤ ((z : ℝ) + B) * _
      apply (mul_le_mul_iff_right₀ hqr).mp
      rw [show (q : ℝ) * (((z : ℝ) + B) * ((P / q : ℝ) ^ n * (P / q : ℝ))) =
          P * (((z : ℝ) + B) * (P / q : ℝ) ^ n) by simpa only [mul_assoc] using hc (((z : ℝ) + B) * (P / q : ℝ) ^ n)]
      nlinarith

/-- Binary carries are parities for every odd multiplier (`sec:gaps`). -/
theorem ceilingDigit_two (P z : ℤ) (hP : P % 2 = 1) : ceilingDigit P 2 z = z % 2 := by
  have hn : (-P) % 2 = 1 := by omega
  change (-P * z) % 2 = z % 2
  rw [Int.mul_emod, hn]
  simp

/-- Nonzero negative starts strictly decrease for odd multipliers at least five.
Together with positive strict increase this justifies distinctness of states
in `thm:gaps-sturmian`. -/
theorem ceilingStep_lt_of_negative (P z : ℤ) (hP : 5 ≤ P) (hz : z < 0) :
    ceilingStep P 2 z < z := by
  have he := ceilingStep_equation P 2 z
  have hb := ceilingDigit_bounds P 2 z (by norm_num)
  nlinarith

/-- A clean prefix has no additive term. -/
theorem wordCode_eq_zero (P q : ℤ) (c : ℕ → ℤ) (m : ℕ) (hc : ∀ j < m, c j = 0) :
    wordCode P q c m = 0 := by
  rw [wordCode_eq_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hc j (Finset.mem_range.mp hj), mul_zero]

/-- Iteration across one prescribed gap, the recurrence behind
`eq:gaps-ap-recurrence`: exactly the initial carry is one. -/
theorem prescribed_gap (P q : ℤ) (x c : ℕ → ℤ) (a h : ℕ) (hh : 1 ≤ h)
    (hrec : ∀ j < h, q * x (a + j + 1) = P * x (a + j) + c j)
    (hfirst : c 0 = 1) (hzero : ∀ j, 0 < j → j < h → c j = 0) :
    q ^ h * x (a + h) = P ^ h * x a + P ^ (h - 1) := by
  rw [finite_iteration P q x c a h hrec, wordCode_eq_sum]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [hfirst]
  · intro j hj hj0
    rw [hzero j (by omega) (Finset.mem_range.mp hj), mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

/-- Closed form for the calendar times of arithmetic-progression gaps,
`eq:gaps-ap-recurrence`, with an integral, division-free version of `choose j 2`. -/
theorem arithmetic_gap_times (N : ℕ → ℕ) (a b : ℕ)
    (h0 : N 0 = 0) (hstep : ∀ j, N (j + 1) = N j + b + a * j) (j : ℕ) :
    2 * N j = 2 * b * j + a * j * (j - 1) := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    rw [hstep]
    cases j with
    | zero => simp_all
    | succ j => simp only [Nat.add_sub_cancel] at *; nlinarith

end DleenMath.IntervalEndpoints
