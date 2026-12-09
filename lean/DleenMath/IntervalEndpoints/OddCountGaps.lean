import DleenMath.IntervalEndpoints.Core

/-!
# Two support gaps and quadratic substitution (Paper 18)

The order bound is stated for `A * G^2 + B * G + C`, the unique
coefficient representation of a polynomial of degree at most two in its
second variable. All support gaps and degree bounds are explicit.
-/
namespace DleenMath.IntervalEndpoints
open Polynomial
open scoped BigOperators

/-- A support gap immediately before the nonzero coefficient at `h`. -/
def HasSupportGap (G : ℚ[X]) (D h : ℕ) : Prop :=
  G.coeff h ≠ 0 ∧ ∀ n, h - D ≤ n → n < h → G.coeff n = 0

/-- Multiplication cannot cancel the coefficient just after a sufficiently
long support gap when the other factor has no coefficients below `b`. -/
theorem gap_product_coefficient (U G : ℚ[X]) (D h b : ℕ)
    (hU : U.natDegree ≤ D) (_hb : b ≤ D) (hh : D < h)
    (hlow : ∀ k < b, U.coeff k = 0) (hgap : HasSupportGap G D h) :
    (U * G).coeff (h + b) = U.coeff b * G.coeff h := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (b, h)
  · intro ij hij hne
    obtain ⟨i, j⟩ := ij
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : i < b
    · rw [hlow i hi, zero_mul]
    by_cases hiD : D < i
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hU hiD), zero_mul]
    · have hj : h - D ≤ j ∧ j < h := by
        have : i ≠ b := by
          intro heq
          apply hne
          simp only [Prod.mk.injEq]
          constructor <;> omega
        omega
      rw [hgap.2 j hj.1 hj.2, mul_zero]
  · intro hnot
    exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim

/-- The linear case of `lem:oddcount-two-gaps`, with only one gap needed. -/
theorem oddcount_linear_gap (U V G : ℚ[X]) (d h : ℕ)
    (hU : U.natDegree ≤ d) (hV : V.natDegree ≤ d) (hUne : U ≠ 0)
    (hh : d < h) (hgap : HasSupportGap G d h) :
    U * G + V ≠ 0 ∧ (U * G + V).natTrailingDegree ≤ h + d := by
  let b := U.natTrailingDegree
  have hb : b ≤ d := (natTrailingDegree_le_natDegree U).trans hU
  have hc : (U * G + V).coeff (h + b) ≠ 0 := by
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < h + b),
      add_zero, gap_product_coefficient U G d h b hU hb hh]
    · exact mul_ne_zero (coeff_natTrailingDegree_ne_zero.mpr hUne) hgap.1
    · exact fun k hk => coeff_eq_zero_of_lt_natTrailingDegree hk
    · exact hgap
  exact ⟨fun hz => by simp [hz] at hc,
    (natTrailingDegree_le_of_ne_zero hc).trans (by omega)⟩

/-- Multiplication by `X` turns formal differentiation into the diagonal
operator with coefficient `n * G.coeff n`. -/
theorem coeff_euler_derivative (G : ℚ[X]) (n : ℕ) :
    (X * G.derivative).coeff n = (n : ℚ) * G.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- Two separated support terms detect every nonzero first-order operator.
The extra `X` keeps all coefficient indices natural. -/
theorem oddcount_differential_two_gaps (U V W G : ℚ[X]) (D h₁ h₂ : ℕ)
    (hU : U.natDegree ≤ D) (hV : V.natDegree ≤ D + 1)
    (hW : W.natDegree ≤ D + 1) (hUne : U ≠ 0)
    (hh₁ : D + 1 < h₁) (hh₂ : h₁ < h₂)
    (hg₁ : HasSupportGap G (D + 1) h₁)
    (hg₂ : HasSupportGap G (D + 1) h₂) :
    U * (X * G.derivative) + V * G + W ≠ 0 ∧
    (U * (X * G.derivative) + V * G + W).natTrailingDegree ≤ h₂ + D := by
  let b := if V = 0 then U.natTrailingDegree
    else min U.natTrailingDegree V.natTrailingDegree
  have hbU : b ≤ U.natTrailingDegree := by unfold b; split_ifs <;> omega
  have hb : b ≤ D := hbU.trans ((natTrailingDegree_le_natDegree U).trans hU)
  have lowU : ∀ k < b, U.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hk hbU)
  have lowV : ∀ k < b, V.coeff k = 0 := by
    intro k hk
    by_cases hv : V = 0
    · simp [hv]
    · apply coeff_eq_zero_of_lt_natTrailingDegree
      have : b ≤ V.natTrailingDegree := by simp only [b, ite_eq_right hv]; exact min_le_right _ _
      omega
  have nonzero : U.coeff b ≠ 0 ∨ V.coeff b ≠ 0 := by
    by_cases hv : V = 0
    · left
      simpa only [b, ite_eq_left hv] using (coeff_natTrailingDegree_ne_zero.mpr hUne)
    · by_cases hu : U.natTrailingDegree ≤ V.natTrailingDegree
      · left
        simpa only [b, ite_eq_right hv, min_eq_left hu] using
          (coeff_natTrailingDegree_ne_zero.mpr hUne)
      · right
        simpa only [b, ite_eq_right hv, min_eq_right (by omega : V.natTrailingDegree ≤ U.natTrailingDegree)]
          using (coeff_natTrailingDegree_ne_zero.mpr hv)
  have affine : (h₁ : ℚ) * U.coeff b + V.coeff b ≠ 0 ∨
      (h₂ : ℚ) * U.coeff b + V.coeff b ≠ 0 := by
    by_contra hn
    push Not at hn
    have hdiff : (h₁ : ℚ) ≠ h₂ := by exact_mod_cast (ne_of_lt hh₂)
    have hu : U.coeff b = 0 := by
      have : ((h₁ : ℚ) - h₂) * U.coeff b = 0 := by nlinarith [hn.1, hn.2]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hdiff)
    have hv : V.coeff b = 0 := by simpa [hu] using hn.1
    exact nonzero.elim (fun h => h hu) (fun h => h hv)
  have detect (h : ℕ) (hh : D + 1 < h) (hg : HasSupportGap G (D + 1) h)
      (ha : (h : ℚ) * U.coeff b + V.coeff b ≠ 0) :
      (U * (X * G.derivative) + V * G + W).coeff (h + b) ≠ 0 := by
    have hge : HasSupportGap (X * G.derivative) (D + 1) h := by
      refine ⟨?_, ?_⟩
      · rw [coeff_euler_derivative]
        exact mul_ne_zero (by exact_mod_cast (by omega : h ≠ 0)) hg.1
      · intro n hn hn'
        rw [coeff_euler_derivative, hg.2 n hn hn', mul_zero]
    rw [coeff_add, coeff_add,
      coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < h + b), add_zero,
      gap_product_coefficient U (X * G.derivative) (D + 1) h b (by omega)
        (by omega) hh lowU hge,
      gap_product_coefficient V G (D + 1) h b hV (by omega) hh lowV hg,
      coeff_euler_derivative]
    convert mul_ne_zero ha hg.1 using 1; ring
  obtain ha | ha := affine
  · have hc := detect h₁ hh₁ hg₁ ha
    exact ⟨fun hz => by simp [hz] at hc,
      (natTrailingDegree_le_of_ne_zero hc).trans (by omega)⟩
  · have hc := detect h₂ (by omega) hg₂ ha
    exact ⟨fun hz => by simp [hz] at hc,
      (natTrailingDegree_le_of_ne_zero hc).trans (by omega)⟩

/-- The discriminant eliminates the square without losing more than one
order of vanishing. -/
theorem quadratic_discriminant_identity (A B C G : ℚ[X]) :
    let Δ := B ^ 2 - 4 * A * C
    let H := 2 * A * G + B
    let F := H ^ 2 - Δ
    H * F.derivative - 2 * H.derivative * F =
      (4 * Δ * A) * G.derivative +
        (4 * Δ * A.derivative - 2 * Δ.derivative * A) * G +
        (2 * Δ * B.derivative - Δ.derivative * B) := by
  dsimp
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_sq,
    derivative_ofNat, zero_mul, zero_add, C_ofNat]
  ring

/-- A first-order differential combination, multiplied by `X`, preserves
any prescribed order of vanishing of `F`. -/
theorem order_le_euler_wronskian (H F : ℚ[X])
    (hne : X * (H * F.derivative - 2 * H.derivative * F) ≠ 0) :
    F.natTrailingDegree ≤
      (X * (H * F.derivative - 2 * H.derivative * F)).natTrailingDegree := by
  let k := F.natTrailingDegree
  have hd : (X : ℚ[X]) ^ k ∣ F := X_pow_dvd_iff.mpr
    (fun n hn => coeff_eq_zero_of_lt_natTrailingDegree hn)
  apply le_natTrailingDegree hne
  apply X_pow_dvd_iff.mp
  change (X : ℚ[X]) ^ k ∣ _
  cases hk : k with
  | zero => simp
  | succ n =>
    have hF : (X : ℚ[X]) ^ (n + 1) ∣ F := by rwa [hk] at hd
    have hF' : (X : ℚ[X]) ^ n ∣ F.derivative := by
      simpa using (pow_sub_one_dvd_derivative_of_pow_dvd hF)
    have hXF' : (X : ℚ[X]) ^ (n + 1) ∣ X * F.derivative := by
      simpa only [pow_succ', mul_comm, mul_left_comm, mul_assoc] using
        (mul_dvd_mul_left (X : ℚ[X]) hF')
    have heq : X * (H * F.derivative - 2 * H.derivative * F) =
        H * (X * F.derivative) - (X * 2 * H.derivative) * F := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right hXF' H) (dvd_mul_of_dvd_right hF _)

/-- `lem:oddcount-two-gaps`: full quadratic nonvanishing and order bound.
`A`, `B`, `C` are the coefficients of the polynomial in its second variable.
The statement also covers the linear and constant cases. -/
theorem oddcount_two_gaps (A B C G : ℚ[X]) (d h₁ h₂ : ℕ)
    (hd : 1 ≤ d) (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d)
    (hC : C.natDegree ≤ d) (hne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    (hh₁ : 3 * d + 1 < h₁) (hh₂ : h₁ < h₂)
    (hg₁ : HasSupportGap G (3 * d + 1) h₁)
    (hg₂ : HasSupportGap G (3 * d + 1) h₂) :
    A * G ^ 2 + B * G + C ≠ 0 ∧
    (A * G ^ 2 + B * G + C).natTrailingDegree ≤
      max (2 * (h₁ + d)) (h₂ + 3 * d + 1) := by
  have hgsmall : HasSupportGap G d h₁ :=
    ⟨hg₁.1, fun n hn hn' => hg₁.2 n (by omega) hn'⟩
  by_cases hAz : A = 0
  · by_cases hBz : B = 0
    · have hCn : C ≠ 0 := by
        rcases hne with ha | hb | hc
        · exact (ha hAz).elim
        · exact (hb hBz).elim
        · exact hc
      simp only [hAz, hBz, zero_mul, zero_add]
      exact ⟨hCn, (natTrailingDegree_le_natDegree C).trans (by omega)⟩
    · have hl := oddcount_linear_gap B C G d h₁ hB hC hBz (by omega) hgsmall
      simpa only [hAz, zero_mul, zero_add] using
        And.intro hl.1 (hl.2.trans (by omega))
  let Q := A * G ^ 2 + B * G + C
  let Δ := B ^ 2 - 4 * A * C
  let H := 2 * A * G + B
  let F := H ^ 2 - Δ
  have hF : F = 4 * A * Q := by dsimp [F, H, Δ, Q]; ring
  have hH := oddcount_linear_gap (2 * A) B G d h₁
    (by compute_degree; omega) hB (mul_ne_zero (by norm_num) hAz) (by omega) hgsmall
  by_cases hΔ : Δ = 0
  · have hFsq : F = H * H := by dsimp [F]; rw [hΔ]; ring
    have hFn : F ≠ 0 := by rw [hFsq]; exact mul_ne_zero hH.1 hH.1
    have hQn : Q ≠ 0 := by intro hz; rw [hF, hz, mul_zero] at hFn; exact hFn rfl
    have hFo : F.natTrailingDegree =
        (4 * A : ℚ[X]).natTrailingDegree + Q.natTrailingDegree := by
      rw [hF, natTrailingDegree_mul (mul_ne_zero (by norm_num) hAz) hQn]
    have hFbound : F.natTrailingDegree ≤ 2 * (h₁ + d) := by
      rw [hFsq, natTrailingDegree_mul hH.1 hH.1]
      omega
    exact ⟨hQn, by change Q.natTrailingDegree ≤ _; omega⟩
  · have hΔdeg : Δ.natDegree ≤ 2 * d := by
      dsimp [Δ]
      compute_degree
      omega
    have hAd : A.derivative.natDegree ≤ d :=
      (natDegree_derivative_le A).trans (by omega)
    have hBd : B.derivative.natDegree ≤ d :=
      (natDegree_derivative_le B).trans (by omega)
    have hΔd : Δ.derivative.natDegree ≤ 2 * d :=
      (natDegree_derivative_le Δ).trans (by omega)
    have hdet := oddcount_differential_two_gaps
      (4 * Δ * A) (X * (4 * Δ * A.derivative - 2 * Δ.derivative * A))
      (X * (2 * Δ * B.derivative - Δ.derivative * B)) G (3 * d) h₁ h₂
      (by compute_degree; omega) (by compute_degree; omega) (by compute_degree; omega)
      (mul_ne_zero (mul_ne_zero (by norm_num) hΔ) hAz) hh₁ hh₂ hg₁ hg₂
    have hid : 4 * Δ * A * (X * G.derivative) +
        X * (4 * Δ * A.derivative - 2 * Δ.derivative * A) * G +
        X * (2 * Δ * B.derivative - Δ.derivative * B) =
        X * (H * F.derivative - 2 * H.derivative * F) := by
      have he := quadratic_discriminant_identity A B C G
      change H * F.derivative - 2 * H.derivative * F = _ at he
      rw [he]
      ring
    rw [hid] at hdet
    have hFn : F ≠ 0 := by
      intro hz
      have : X * (H * F.derivative - 2 * H.derivative * F) = 0 := by simp [hz]
      exact hdet.1 this
    have hQn : Q ≠ 0 := by intro hz; rw [hF, hz, mul_zero] at hFn; exact hFn rfl
    have hFo : F.natTrailingDegree =
        (4 * A : ℚ[X]).natTrailingDegree + Q.natTrailingDegree := by
      rw [hF, natTrailingDegree_mul (mul_ne_zero (by norm_num) hAz) hQn]
    have horder := order_le_euler_wronskian H F hdet.1
    exact ⟨hQn, by change Q.natTrailingDegree ≤ _; omega⟩

/-- The manuscript formulation for an actual bivariate polynomial, represented
as a polynomial in `y` with coefficients in `ℚ[x]`. -/
theorem oddcount_two_gaps_polynomial (P : Polynomial ℚ[X]) (G : ℚ[X])
    (d h₁ h₂ : ℕ) (hd : 1 ≤ d) (hP : P ≠ 0) (hPy : P.natDegree ≤ 2)
    (hPx : ∀ i ≤ 2, (P.coeff i).natDegree ≤ d)
    (hh₁ : 3 * d + 1 < h₁) (hh₂ : h₁ < h₂)
    (hg₁ : HasSupportGap G (3 * d + 1) h₁)
    (hg₂ : HasSupportGap G (3 * d + 1) h₂) :
    P.eval G ≠ 0 ∧ (P.eval G).natTrailingDegree ≤
      max (2 * (h₁ + d)) (h₂ + 3 * d + 1) := by
  have hrep : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * X +
      Polynomial.C (P.coeff 2) * X ^ 2 := by
    simpa [Finset.sum_range_succ] using
      (P.as_sum_range_C_mul_X_pow' (by omega : P.natDegree < 3))
  have heval : P.eval G = P.coeff 2 * G ^ 2 + P.coeff 1 * G + P.coeff 0 := by
    conv_lhs => rw [hrep]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [heval]
  apply oddcount_two_gaps _ _ _ _ d h₁ h₂ hd (hPx 2 le_rfl)
    (hPx 1 (by omega)) (hPx 0 (by omega)) _ hh₁ hh₂ hg₁ hg₂
  by_contra hn
  push Not at hn
  apply hP
  rw [hrep, hn.1, hn.2.1, hn.2.2]
  simp

end DleenMath.IntervalEndpoints
