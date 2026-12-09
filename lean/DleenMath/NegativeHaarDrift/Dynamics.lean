import DleenMath.NegativeHaarDrift.Linear

/-! # The two-step polynomial induction (Paper 22, Proposition `extension`) -/
namespace DleenMath.NegativeHaarDrift
open Polynomial
open scoped Classical
variable {k : Type*} [Field k]

/-- The fixed-divisor map with exceptional residue `a`. -/
noncomputable def T (a μ : k) (f : k[X]) : k[X] :=
  C (f.coeff 0) + (if f.coeff 0 = a then 1 + C μ * X ^ 2 else 1) * divX f

/-- Centering the exceptional residue at zero. -/
noncomputable def center (a : k) (v : k[X]) : k[X] := C a + (1 - X) * v

noncomputable def centeredStep (μ : k) (v : k[X]) : k[X] :=
  (if v.coeff 0 = 0 then 1 + C μ * X ^ 2 else 1) * divX v

noncomputable def W (μ : k) (e : k[X]) : k[X] :=
  (if e.coeff 0 = 0 then multiplier μ ^ 2 else multiplier μ) * divX e

noncomputable def embed (a : k) (e : k[X]) : k[X] := center a (expand k 2 e)

@[simp] theorem divX_X_mul (f : k[X]) : divX (X * f) = f := by
  ext n
  simp [coeff_divX]

@[simp] theorem coeff_center (a : k) (v : k[X]) : (center a v).coeff 0 = a + v.coeff 0 := by
  simp [center, mul_coeff_zero]

theorem divX_center (a : k) (v : k[X]) :
    divX (center a v) = (1 - X) * divX v - C (v.coeff 0) := by
  have hv := X_mul_divX_add v
  rw [center, sub_mul, one_mul, divX_add, divX_C, zero_add,
    show divX (v - X * v) = divX v - v by
      ext n
      simp [coeff_divX]]
  linear_combination hv

theorem T_center (a μ : k) (v : k[X]) :
    T a μ (center a v) = center a (centeredStep μ v) := by
  rw [T, coeff_center, divX_center]
  by_cases h : v.coeff 0 = 0
  · simp only [h, add_zero, C_0, sub_zero, center, centeredStep]
    ring
  · have h' : a + v.coeff 0 ≠ a := by simpa using h
    simp only [h', ite_false, one_mul, map_add, center, centeredStep, h]
    ring

theorem divX_expand_two (e : k[X]) : divX (expand k 2 e) = X * expand k 2 (divX e) := by
  have h := congrArg (expand k 2) (X_mul_divX_add e)
  simp only [map_add, map_mul, expand_X, expand_C] at h
  rw [← h, divX_add, divX_C, add_zero,
    show X ^ 2 * expand k 2 (divX e) = X * (X * expand k 2 (divX e)) by ring,
    divX_X_mul]

@[simp] theorem expand_multiplier (μ : k) :
    expand k 2 (multiplier μ) = 1 + C μ * X ^ 2 := by simp [multiplier]

/-- The first of the two steps, including its branch test. -/
@[simp] theorem coeff_expand_two_zero (e : k[X]) : (expand k 2 e).coeff 0 = e.coeff 0 := by
  simpa using (coeff_expand_mul (by decide : 0 < 2) e 0)

theorem centeredStep_expand_two (μ : k) (e : k[X]) :
    centeredStep μ (expand k 2 e) =
      X * expand k 2 ((if e.coeff 0 = 0 then multiplier μ else 1) * divX e) := by
  rw [centeredStep, divX_expand_two]
  simp only [coeff_expand_two_zero, map_mul]
  split_ifs
  · rw [expand_multiplier]
    ring
  · simp

/-- The exact two-step return, equation `two-step`. -/
theorem centeredStep_two (μ : k) (e : k[X]) :
    (centeredStep μ)^[2] (expand k 2 e) = expand k 2 (W μ e) := by
  change centeredStep μ (centeredStep μ (expand k 2 e)) = _
  rw [centeredStep_expand_two, centeredStep, coeff_X_mul_zero, ite_eq_left rfl,
    divX_X_mul]
  simp only [W, map_mul]
  split_ifs
  · simp only [map_pow, expand_multiplier]
    ring
  · simp [expand_multiplier]

/-- Proposition `extension`, the polynomial identity used in its proof. -/
theorem T_two_embed (a μ : k) (e : k[X]) :
    (T a μ)^[2] (embed a e) = embed a (W μ e) := by
  change T a μ (T a μ (center a (expand k 2 e))) = _
  rw [T_center, T_center]
  exact congrArg (center a) (centeredStep_two μ e)

theorem T_even_embed (a μ : k) (e : k[X]) (n : ℕ) :
    (T a μ)^[2 * n] (embed a e) = embed a ((W μ)^[n] e) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega,
      Function.iterate_add_apply, T_two_embed, ih, Function.iterate_succ_apply]

theorem W_eq_K {μ : k} {e : k[X]} (h : e.coeff 0 ≠ 0) : W μ e = K μ e := by
  simp [W, K, h]

theorem W_natDegree {μ : k} (hμ : μ ≠ 0) {e : k[X]} (he : 0 < e.natDegree) :
    (W μ e).natDegree = e.natDegree + if e.coeff 0 = 0 then 1 else 0 := by
  have hd : divX e ≠ 0 := by
    intro h
    have hc := divX_eq_zero_iff.mp h
    have := congrArg natDegree hc
    simp at this
    omega
  unfold W
  split_ifs <;> rw [natDegree_mul (by simp) hd] <;>
    simp [natDegree_pow, multiplier_natDegree hμ, natDegree_divX_eq_natDegree_tsub_one] <;> omega

theorem embed_natDegree (a : k) {e : k[X]} (he : e ≠ 0) :
    (embed a e).natDegree = 2 * e.natDegree + 1 := by
  have hv : expand k 2 e ≠ 0 := (expand_injective (R := k) (by decide : 0 < 2)).ne he
  have hd : (1 - X : k[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp
  have hprod : ((1 - X) * expand k 2 e).natDegree = 2 * e.natDegree + 1 := by
    rw [natDegree_mul (by intro h; have := congrArg (fun p : k[X] => p.coeff 0) h; simp at this) hv,
      hd, natDegree_expand]
    omega
  rw [embed, center, natDegree_add_eq_right_of_natDegree_lt]
  · exact hprod
  · simp [hprod]

/-- A single step can lower degree by at most one, including the low-degree cases. -/
theorem T_degree_lower (a μ : k) (f : k[X]) :
    f.natDegree ≤ (T a μ f).natDegree + 1 := by
  by_cases hf : f.natDegree ≤ 1
  · omega
  · have hd : divX f ≠ 0 := by
      intro h
      have hc := congrArg natDegree (divX_eq_zero_iff.mp h)
      simp at hc
      omega
    let m : k[X] := if f.coeff 0 = a then 1 + C μ * X ^ 2 else 1
    have hm : m ≠ 0 := by
      have hc : m.coeff 0 = 1 := by dsimp [m]; split_ifs <;> simp [mul_coeff_zero]
      intro h
      simp [h] at hc
    have hp : 0 < (m * divX f).natDegree := by
      rw [natDegree_mul hm hd, natDegree_divX_eq_natDegree_tsub_one]
      omega
    have ht : (T a μ f).natDegree = m.natDegree + (f.natDegree - 1) := by
      change (C (f.coeff 0) + m * divX f).natDegree = _
      rw [natDegree_add_eq_right_of_natDegree_lt (by simpa only [natDegree_C] using hp)]
      exact (natDegree_mul hm hd).trans (by rw [natDegree_divX_eq_natDegree_tsub_one])
    omega

end DleenMath.NegativeHaarDrift
