import DleenCollatz.FlatCycles.SalikhovRowValues

/-!
# Paper 20, Appendix A: geometric bound and integrated recurrence

No Lebesgue integral is needed: the explicit antiderivative `Gfull` and the mean
value theorem give both the geometric bound `|I| ≤ (1/120)·50·η^n` and, through
the telescoping primitive `Hf`, the four-term recurrence of the real rows.
-/

namespace Collatz.FlatCycles.SalikhovEffective

open Polynomial Finset

noncomputable section

/-! ### Pointwise bound on the integrand -/

theorem qr_abs_le {y : ℝ} (h1 : 1/50 ≤ y) (h2 : y ≤ 1/48) : |qr y| ≤ 159/20000 * y^2 := by
  rcases le_total y (1/49) with h | h
  · have hq : qr y ≤ 0 := by
      have h0 : 0 ≤ (1-48*y)*(1-49*y) := mul_nonneg (by linarith) (by linarith)
      unfold qr; nlinarith [mul_nonneg h0 (show 0 ≤ 50*y-1 by linarith)]
    have hb : y ≤ (153606344847713/7350000000000000 : ℝ) := by linarith
    have hsq := mul_nonneg (sq_nonneg (y - 2017137088621/100000000000000)) (sub_nonneg.2 hb)
    rw [abs_le]
    constructor
    · unfold qr at *; nlinarith [hsq]
    · nlinarith [sq_nonneg y]
  · have hq : 0 ≤ qr y := by
      have h0 : 0 ≤ (1-48*y)*(49*y-1) := mul_nonneg (by linarith) (by linarith)
      unfold qr; nlinarith [mul_nonneg h0 (show 0 ≤ 50*y-1 by linarith)]
    have hb : (18316650656539/918750000000000 : ℝ) ≤ y := by linarith
    have hsq := mul_nonneg (sq_nonneg (y - 129077932769/6250000000000)) (sub_nonneg.2 hb)
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg y]
    · unfold qr at *; nlinarith [hsq]

theorem omr_bounds {t : ℝ} (h1 : 1/30 ≤ t) (h2 : t ≤ 1/24) :
    1/50 ≤ omr t ∧ omr t ≤ 1/48 := by
  unfold omr
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 1 - 12*(t+1/30) by linarith)]
  · nlinarith [sq_nonneg (t - 1/24)]

theorem fI_abs_le (n : ℕ) {t : ℝ} (h1 : 1/30 ≤ t) (h2 : t ≤ 1/24) :
    |fI n t| ≤ 50 * (159/20000)^n := by
  obtain ⟨hw1, hw2⟩ := omr_bounds h1 h2
  have hw0 : 0 < omr t := by linarith
  have hq := qr_abs_le hw1 hw2
  unfold fI
  rw [abs_div, abs_pow, abs_of_pos (pow_pos hw0 _), div_le_iff₀ (pow_pos hw0 _)]
  have hp : 0 ≤ (159/20000 : ℝ)^n * omr t^(2*n) := by positivity
  calc |qr (omr t)|^n ≤ (159/20000 * omr t^2)^n := pow_le_pow_left₀ (abs_nonneg _) hq n
    _ = (159/20000)^n * omr t^(2*n) := by rw [mul_pow, pow_mul]
    _ ≤ 50 * (159/20000)^n * omr t^(2*n+1) := by
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 50*omr t by linarith) hp]

theorem Gfull_diff_le (n : ℕ) {t0 : ℝ} (h1 : 1/30 ≤ t0) (h2 : t0 < 1/24) :
    |Gfull n (1/24) - Gfull n t0| ≤ (1/24 - t0) * (50 * (159/20000)^n) := by
  have hd : ∀ x ∈ Set.Icc t0 (1/24), HasDerivAt (Gfull n) (fI n x) x := fun x hx =>
    hasDerivAt_Gfull n (by linarith [hx.1]) (by linarith [hx.2])
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (Gfull n) (fI n) h2
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  have hb := fI_abs_le n (show 1/30 ≤ c by linarith [hc.1]) hc.2.le
  rw [hcd, abs_div, abs_of_pos (by linarith : (0:ℝ) < 1/24 - t0),
    div_le_iff₀ (by linarith)] at hb
  linarith

/-! ### The telescoping primitive -/

def Hf (n : ℕ) (t : ℝ) : ℝ := (1 - 24*t) * aeval (omr t) (V n * q^n) / omr t ^ (2*n+6)

theorem hasDerivAt_omr (t : ℝ) : HasDerivAt omr (1 - 24*t) t := by
  have h : HasDerivAt (fun t : ℝ => t - 12*t^2) (1 - 12*(((2:ℕ):ℝ)*t^(2-1))) t :=
    (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).const_mul 12)
  show HasDerivAt (fun t : ℝ => t - 12*t^2) _ t
  convert h using 1
  push_cast
  ring

theorem aeval_D (M : ℕ) (g : ℤ[X]) (y : ℝ) :
    aeval y (D M g) = (1 - 48*y) * (y * aeval y (derivative g) - M * aeval y g) -
      24*y*aeval y g := by
  simp only [D, map_sub, map_mul, map_one, aeval_X, map_natCast, map_ofNat]

theorem hasDerivAt_Hf (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (hω : omr t ≠ 0) :
    HasDerivAt (Hf n) ((cpZ0 n : ℝ) * fI n t + (cpZ1 n : ℝ) * fI (n+1) t +
      (cpZ2 n : ℝ) * fI (n+2) t + (cpZ3 n : ℝ) * fI (n+3) t) t := by
  have hω' := hasDerivAt_omr t
  have hG : HasDerivAt (fun t => aeval (omr t) (V n * q^n))
      (aeval (omr t) (derivative (V n * q^n)) * (1 - 24*t)) t :=
    (Polynomial.hasDerivAt_aeval (V n * q^n) (omr t)).comp t hω'
  have hP := hω'.pow (2*n+6)
  have hL : HasDerivAt (fun t : ℝ => 1 - 24*t) (-24) t := by
    simpa using ((hasDerivAt_id t).const_mul 24).const_sub 1
  have h := (hL.mul hG).div hP (pow_ne_zero _ hω)
  refine h.congr_deriv ?_
  have hid := congrArg (aeval (omr t)) (telescope_identity n hn)
  rw [aeval_D] at hid
  have hr : ∀ (c : ℤ) (j k : ℕ), aeval (omr t) (C c * q^j * X^k) = (c:ℝ) * qr (omr t)^j * omr t^k := by
    intro c j k
    simp only [map_mul, map_pow, aeval_X, aeval_q, aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  have hr3 : aeval (omr t) (C (cpZ3 n) * q^(n+3)) = (cpZ3 n : ℝ) * qr (omr t)^(n+3) := by
    simp only [map_mul, map_pow, aeval_q, aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  rw [map_add, map_add, map_add, hr, hr, hr, hr3] at hid
  have hu2 : (1 - 24*t)^2 = 1 - 48*omr t := by unfold omr; ring
  simp only [Pi.mul_apply, Pi.pow_apply]
  unfold fI
  generalize aeval (omr t) (V n * q^n) = G at hid ⊢
  generalize aeval (omr t) (derivative (V n * q^n)) = G' at hid ⊢
  generalize omr t = w at hid hu2 hω ⊢
  rw [show 2*n+6-1 = 2*n+5 by omega]
  push_cast at hid ⊢
  have e1 : ((-24) * G + (1 - 24*t) * (G' * (1 - 24*t))) * w^(2*n+6) -
      (1 - 24*t) * G * ((2*(n:ℝ)+6) * w^(2*n+5) * (1 - 24*t)) =
      ((1 - 48*w) * (w*G' - (2*(n:ℝ)+6)*G) - 24*w*G) * w^(2*n+5) := by
    rw [← hu2]; ring
  rw [e1, hid]
  field_simp
  ring

end
end Collatz.FlatCycles.SalikhovEffective
