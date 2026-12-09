import DleenCollatz.FibreEquidistribution.Words
import DleenCollatz.FibreEquidistribution.Constants

/-!
# Paper 24: removing a dyadic prefix without losing an intercept period

The strict intercept bound is proved using the negative integer lift. This is
only an arithmetic device for the positive map; it transports no basin density
between the positive and negative Collatz maps.
-/

namespace Collatz.FibreEquidistribution

open FirstReturn Function

/-- The positive shortcut map extended to all integers. -/
def integerShortcut (x : ℤ) : ℤ := if Even x then x/2 else (3*x+1)/2

theorem integerShortcut_neg {x : ℤ} (hx : x < 0) : integerShortcut x < 0 := by
  unfold integerShortcut
  split_ifs <;> omega

theorem integerShortcut_iterate_neg {x : ℤ} (hx : x < 0) (k : ℕ) :
    integerShortcut^[k] x < 0 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [iterate_succ_apply']; exact integerShortcut_neg ih

private theorem integer_two_mul (x : ℤ) :
    2*integerShortcut x = if Even x then x else 3*x+1 := by
  by_cases he : Even x
  · simp only [integerShortcut, ite_eq_left he]
    obtain ⟨t,ht⟩ := he
    omega
  · have ho : x % 2 = 1 := by
      have : ¬ x % 2 = 0 := by simpa only [Int.even_iff] using he
      omega
    simp only [integerShortcut, ite_eq_right he]
    omega

/-- The affine identity follows from the divisibility cylinder over Z too. -/
theorem integer_affine_of_dvd (w : List Bool) (x : ℤ)
    (h : (2:ℤ)^w.length ∣ 3^J w*x + C w) :
    (2:ℤ)^w.length * integerShortcut^[w.length] x = 3^J w*x + C w := by
  induction w generalizing x with
  | nil => simp [J,C]
  | cons b w ih =>
    have hdiv2 : (2:ℤ) ∣ 3^J (b::w)*x + C (b::w) := dvd_trans
      (dvd_pow_self _ (by simp : (b::w).length ≠ 0)) h
    have hm := Int.emod_eq_zero_of_dvd hdiv2
    have hs := integer_two_mul x
    have hpow (j : ℕ) : (3:ℤ)^j % 2 = 1 := by
      have hh := (show (3:ℤ) ≡ 1 [ZMOD 2] by decide).pow j
      simpa only [Int.ModEq, one_pow, show (1:ℤ)%2 = 1 by decide] using hh
    cases b
    · have he : Even x := by
        rw [Int.even_iff]
        simpa [J,C, Int.add_emod, Int.mul_emod, hpow] using hm
      rw [ite_eq_left he] at hs
      have heq : (3:ℤ)^J (false::w)*x + C (false::w) =
          2*((3:ℤ)^J w*integerShortcut x + C w) := by
        simp only [J,C,ones_cons_false,cocycle_cons_false, Nat.cast_mul, Nat.cast_ofNat]
        linear_combination -(3:ℤ)^ones w * hs
      rw [heq, List.length_cons, pow_succ] at h
      have ht : (2:ℤ)^w.length ∣ (3:ℤ)^J w*integerShortcut x + C w := by
        apply (mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)).mp
        simpa [mul_comm] using h
      have hi := ih (integerShortcut x) ht
      rw [List.length_cons, iterate_succ_apply]
      rw [show (3:ℤ)^J (false::w)*x + C (false::w) =
        2*((3:ℤ)^J w*integerShortcut x + C w) from heq]
      rw [← hi, pow_succ]
      ring
    · have hne : ¬ Even x := by
        have hh : (x%2+1)%2 = 0 := by
          simpa [J,C, Int.add_emod, Int.mul_emod, hpow] using hm
        rw [Int.even_iff]
        omega
      rw [ite_eq_right hne] at hs
      have heq : (3:ℤ)^J (true::w)*x + C (true::w) =
          2*((3:ℤ)^J w*integerShortcut x + C w) := by
        simp only [J,C,ones_cons_true,cocycle_cons_true, Nat.cast_add, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_one]
        linear_combination -(3:ℤ)^ones w * hs
      rw [heq, List.length_cons, pow_succ] at h
      have ht : (2:ℤ)^w.length ∣ (3:ℤ)^J w*integerShortcut x + C w := by
        apply (mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)).mp
        simpa [mul_comm] using h
      have hi := ih (integerShortcut x) ht
      rw [List.length_cons, iterate_succ_apply]
      rw [show (3:ℤ)^J (true::w)*x + C (true::w) =
        2*((3:ℤ)^J w*integerShortcut x + C w) from heq]
      rw [← hi, pow_succ]
      ring

/-- The image intercept already lies in its first odd period. -/
theorem dyadic_intercept_lt {r d : ℕ} (hr : r < 2^d) :
    shortcutStep^[d] r < 3^J (parityWord r d) := by
  let w := parityWord r d
  have hn := actual_affine r d
  have hdiv : (2:ℕ)^d ∣ 3^J w*r + C w := by
    exact ⟨shortcutStep^[d] r, by simpa [w,mul_comm] using hn.symm⟩
  have hdivZ : (2:ℤ)^d ∣ 3^J w*(r:ℤ) + C w := by exact_mod_cast hdiv
  have hxdiv : (2:ℤ)^d ∣ 3^J w*((r:ℤ)-2^d) + C w := by
    have hh : (2:ℤ)^d ∣ 3^J w*(2:ℤ)^d := dvd_mul_left _ _
    convert dvd_sub hdivZ hh using 1; ring
  have ha := integer_affine_of_dvd w ((r:ℤ)-2^d) (by simpa [w] using hxdiv)
  have hrZ : (r:ℤ) < (2:ℤ)^d := by exact_mod_cast hr
  have hneg := integerShortcut_iterate_neg
    (show (r:ℤ)-(2:ℤ)^d < 0 by linarith) d
  have hnZ : (2:ℤ)^d*(shortcutStep^[d] r:ℤ) = 3^J w*(r:ℤ)+C w := by exact_mod_cast hn
  simp only [w, parityWord_length] at ha
  have hp : (0:ℤ) < 2^d := by positivity
  have heq : (shortcutStep^[d] r:ℤ) = integerShortcut^[d] ((r:ℤ)-2^d) + 3^J w := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination hnZ - ha
  have hlt : (shortcutStep^[d] r:ℤ) < 3^J w := by rw [heq]; omega
  exact_mod_cast hlt

/-- The actual affine action of a prescribed dyadic prefix on every lift. -/
theorem dyadic_prefix_lift (r d m : ℕ) :
    shortcutStep^[d] (2^d*m+r) =
      3^J (parityWord r d)*m + shortcutStep^[d] r := by
  let w := parityWord r d
  have hc : InCylinder w r := by simp [w,InCylinder]
  have hc' : InCylinder w (2^d*m+r) := by
    rw [inCylinder_iff, show w.length = d by simp [w]]
    rw [show 3^ones w*(2^d*m+r)+cocycle w =
      2^d*(3^ones w*m)+(3^ones w*r+cocycle w) by ring]
    exact dvd_add (dvd_mul_right _ _) (by simpa [w] using (inCylinder_iff w r).mp hc)
  have ha := affine w _ hc'
  have hb := affine w r hc
  simp only [w,parityWord_length] at ha hb
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^d)
  nlinarith only [ha,hb]

/-- The complete even-to-odd modulus reduction, with the sharpened intercept. -/
theorem progression_prefix_reduction {r d A₀ b : ℕ}
    (hr : r < 2^d) (hb : b < A₀) (j : ℕ) :
    let power := 3^J (parityWord r d)
    let A' := power*A₀
    let b' := power*b + shortcutStep^[d] r
    b' < A' ∧ shortcutStep^[d] ((2^d*A₀)*j+(2^d*b+r)) = A'*j+b' := by
  dsimp
  constructor
  · have hp : 0 < 3^J (parityWord r d) := by positivity
    nlinarith [dyadic_intercept_lt hr]
  · rw [show (2^d*A₀)*j+(2^d*b+r) = 2^d*(A₀*j+b)+r by ring,
      dyadic_prefix_lift]
    ring

/-- A word has at most one odd step per position. -/
theorem oddCount_le_length (w : List Bool) : J w ≤ w.length := by
  induction w with
  | nil => simp [J]
  | cons b w ih => cases b <;> simp_all [J] <;> omega

/-- The base-change identity behind the modulus exponent log_2(3). -/
theorem two_rpow_L₃ : (2:ℝ)^L₃ = 3 := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have he : Real.log 2 * L₃ = Real.log 3 := by
    unfold L₃
    field_simp
  rw [he, Real.exp_log (by norm_num : (0:ℝ) < 3)]

/-- The reduced odd modulus is bounded by A^(log_2 3), with no extra
intercept period. This is the modulus bound in Corollary (polynomial). -/
theorem reduced_modulus_bound {r d A₀ : ℕ} (hA₀ : 0 < A₀) :
    ((3^J (parityWord r d)*A₀ : ℕ) : ℝ) ≤ ((2^d*A₀ : ℕ) : ℝ)^L₃ := by
  have hJ : J (parityWord r d) ≤ d := by simpa using oddCount_le_length (parityWord r d)
  have hpow : (3:ℝ)^J (parityWord r d) ≤ 3^d :=
    pow_le_pow_right₀ (by norm_num) hJ
  have hA : (A₀:ℝ) ≤ (A₀:ℝ)^L₃ := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hA₀ : (1:ℝ) ≤ A₀)
      L₃_gt_one.le
  have he : ((2:ℝ)^d)^L₃ = (3:ℝ)^d := by
    rw [← Real.rpow_pow_comm (by norm_num), two_rpow_L₃]
  push_cast
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg A₀), he]
  exact mul_le_mul hpow hA (Nat.cast_nonneg A₀) (by positivity)

end Collatz.FibreEquidistribution
