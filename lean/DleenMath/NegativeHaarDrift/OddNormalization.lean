import DleenMath.NegativeHaarDrift.BlockReturn

/-! # Multiplier normalization preserves every original-time degree -/
namespace DleenMath.NegativeHaarDrift
open Polynomial
open scoped Classical
variable {k : Type*} [Field k]

noncomputable def rescale (μ : k) (e : k[X]) : k[X] := e.comp (C μ * X)

@[simp] theorem rescale_coeff (μ : k) (e : k[X]) (n : ℕ) :
    (rescale μ e).coeff n = e.coeff n * μ ^ n := by simp [rescale]

@[simp] theorem rescale_natDegree {μ : k} (hμ : μ ≠ 0) (e : k[X]) :
    (rescale μ e).natDegree = e.natDegree := by
  simp [rescale, natDegree_comp, natDegree_C_mul_X μ hμ]

theorem rescale_divX (μ : k) (e : k[X]) :
    divX (rescale μ e) = C μ * rescale μ (divX e) := by
  ext n
  simp [coeff_divX, pow_succ]
  ring

theorem W_rescale (μ : k) (e : k[X]) :
    W μ (rescale μ e) = C μ * rescale μ (W 1 e) := by
  simp only [W, rescale_coeff, pow_zero, mul_one, rescale_divX]
  unfold rescale
  split_ifs <;> simp [multiplier, add_comp, mul_comp, pow_comp] <;> ring

theorem W_iterate_rescale {μ : k} (hμ : μ ≠ 0) (e : k[X]) (n : ℕ) :
    (W μ)^[n] (rescale μ e) = C (μ ^ n) * rescale μ ((W 1)^[n] e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, W_C_mul μ _ (pow_ne_zero _ hμ), W_rescale,
      Function.iterate_succ_apply']
    simp only [pow_succ, map_mul]
    ring

theorem normalized_degree {μ : k} (hμ : μ ≠ 0) (n : ℕ) :
    ((W μ)^[n] (X : k[X])).natDegree = ((W (1 : k))^[n] X).natDegree := by
  have he := W_iterate_rescale hμ (X : k[X]) n
  have hx : rescale μ (X : k[X]) = C μ * X := by simp [rescale]
  rw [hx, W_iterate_C_mul μ μ hμ] at he
  have hd := congrArg natDegree he
  rw [natDegree_C_mul hμ, natDegree_C_mul (pow_ne_zero n hμ), rescale_natDegree hμ] at hd
  exact hd

theorem normalized_zero_test {μ : k} (hμ : μ ≠ 0) (n : ℕ) :
    (((W μ)^[n] (X : k[X])).coeff 0 = 0) ↔ (((W (1 : k))^[n] X).coeff 0 = 0) := by
  have he := W_iterate_rescale hμ (X : k[X]) n
  rw [show rescale μ (X : k[X]) = C μ * X by simp [rescale], W_iterate_C_mul μ μ hμ] at he
  have hc := congrArg (fun e : k[X] => e.coeff 0) he
  simp only [mul_coeff_zero, coeff_C_zero, rescale_coeff, pow_zero, mul_one] at hc
  have heq : (μ * ((W μ)^[n] (X : k[X])).coeff 0 = 0) ↔
      (μ ^ n * ((W (1 : k))^[n] X).coeff 0 = 0) := by rw [hc]
  simpa only [mul_eq_zero, hμ, pow_ne_zero n hμ, false_or] using heq

theorem center_natDegree (a : k) {v : k[X]} (hv : v ≠ 0) :
    (center a v).natDegree = v.natDegree + 1 := by
  have hn : (1 - X : k[X]) ≠ 0 := by
    intro h
    have hh := congrArg (fun f : k[X] => f.coeff 0) h
    simp at hh
  have hd : (1 - X : k[X]).natDegree = 1 := by compute_degree!
  have hp : ((1 - X) * v).natDegree = v.natDegree + 1 := by
    rw [natDegree_mul hn hv, hd]
    omega
  rw [center, natDegree_add_eq_right_of_natDegree_lt (by simp [hp]), hp]

/-- The exact degree at an odd original time, including both branch types. -/
theorem T_embed_odd_degree (a : k) {μ : k} (hμ : μ ≠ 0) {e : k[X]} (he : 0 < e.natDegree) :
    (T a μ (embed a e)).natDegree = 2 * e.natDegree + if e.coeff 0 = 0 then 2 else 0 := by
  have hd : divX e ≠ 0 := by
    intro h
    have hh := congrArg natDegree (divX_eq_zero_iff.mp h)
    simp at hh
    omega
  rw [embed, T_center, centeredStep_expand_two]
  have hm : (if e.coeff 0 = 0 then multiplier μ else 1 : k[X]) ≠ 0 := by split_ifs <;> simp
  have hprod := mul_ne_zero hm hd
  have hexpand : expand k 2 ((if e.coeff 0 = 0 then multiplier μ else 1) * divX e) ≠ 0 :=
    (expand_injective (R := k) (by decide : 0 < 2)).ne hprod
  rw [center_natDegree a (mul_ne_zero X_ne_zero hexpand),
    natDegree_mul X_ne_zero hexpand, natDegree_X, natDegree_expand,
    natDegree_mul hm hd, natDegree_divX_eq_natDegree_tsub_one]
  split_ifs <;> simp [multiplier_natDegree hμ] <;> omega

/-- Degree equality for the seed at every original time, over arbitrary fields
and every nonzero multiplier coefficient. -/
theorem normalized_T_degree (a : k) {μ : k} (hμ : μ ≠ 0) (n : ℕ) :
    ((T a μ)^[n] (C a + (1 - X) * X ^ 2)).natDegree =
      ((T a 1)^[n] (C a + (1 - X) * X ^ 2)).natDegree := by
  have hseed : embed a (X : k[X]) = C a + (1 - X) * X ^ 2 := by simp [embed, center]
  rw [← hseed]
  have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hcases with hn | hn
  · have he : n = 2 * (n / 2) := by omega
    rw [he, T_even_embed, T_even_embed]
    rw [embed_natDegree a (by
      intro h; have hh := W_iterate_positive hμ (by simp : 0 < (X : k[X]).natDegree) (n / 2)
      simp [h] at hh), embed_natDegree a (by
      intro h; have hh := W_iterate_positive (μ := (1 : k)) (by simp) (by simp : 0 < (X : k[X]).natDegree) (n / 2)
      simp [h] at hh), normalized_degree hμ]
  · have he : n = 2 * (n / 2) + 1 := by omega
    rw [he, Function.iterate_succ_apply', Function.iterate_succ_apply', T_even_embed, T_even_embed]
    rw [T_embed_odd_degree a hμ (W_iterate_positive hμ (by simp) _),
      T_embed_odd_degree a (μ := (1 : k)) (by simp) (W_iterate_positive (by simp) (by simp) _),
      normalized_degree hμ]
    simp only [normalized_zero_test hμ]

end DleenMath.NegativeHaarDrift
