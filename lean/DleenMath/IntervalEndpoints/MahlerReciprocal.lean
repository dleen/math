import DleenMath.IntervalEndpoints.MorseProducts
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Irrational real Morse products at reciprocal integer points

This is an elementary positional-expansion argument. It concerns real values,
not the 2-adic values used in the finite certificate of Paper 18.
-/

namespace DleenMath.IntervalEndpoints

private theorem sign_series_rational_eventually_periodic
    (a : ℕ → ℤ) (ha : ∀ n, a n = 1 ∨ a n = -1)
    (q : ℕ) (hq : 3 ≤ q)
    (hv : ∃ v : ℚ, (∑' n : ℕ, (a n : ℝ) * (1 / (q : ℝ)) ^ n) = v) :
    ∃ N d : ℕ, 0 < d ∧ ∀ n ≥ N, a (n + d) = a n := by
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hr0 : (0 : ℝ) ≤ 1 / q := by positivity
  have hr1 : (1 / (q : ℝ)) < 1 := (div_lt_one hqpos).mpr (by linarith)
  let t (n : ℕ) : ℝ := ∑' j : ℕ, (a (n + j) : ℝ) * (1 / (q : ℝ)) ^ j
  have hnorm (n j : ℕ) : ‖(a (n + j) : ℝ) * (1 / (q : ℝ)) ^ j‖ =
      (1 / (q : ℝ)) ^ j := by
    rcases ha (n + j) with h | h <;> simp [h, norm_pow]
  have hsum (n : ℕ) : Summable (fun j : ℕ => (a (n + j) : ℝ) * (1 / (q : ℝ)) ^ j) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one hr0 hr1)
    intro j
    exact (hnorm n j).le
  have hbound (n : ℕ) : |t n| ≤ 3 / 2 := by
    have h := tsum_of_norm_bounded
      (hasSum_geometric_of_lt_one hr0 hr1) (fun j => (hnorm n j).le)
    have hgeo : (1 - 1 / (q : ℝ))⁻¹ ≤ 3 / 2 := by
      rw [inv_eq_one_div]
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < 1 - 1 / q)).mpr
      have hsmall : 1 / (q : ℝ) ≤ 1 / 3 := by gcongr
      linarith
    exact h.trans hgeo
  have hrec (n : ℕ) : t (n + 1) = (q : ℝ) * (t n - a n) := by
    have h := (hsum n).tsum_eq_zero_add
    have heq : (∑' j : ℕ, (a (n + (j + 1)) : ℝ) * (1 / (q : ℝ)) ^ (j + 1)) =
        (1 / (q : ℝ)) * t (n + 1) := by
      dsimp [t]
      rw [← tsum_mul_left]
      congr 1
      ext j
      simp only [pow_succ, Nat.add_left_comm, Nat.add_comm]
      ring
    change t n = _ at h
    rw [heq] at h
    simp only [Nat.add_zero, pow_zero, mul_one] at h
    field_simp at h
    nlinarith
  obtain ⟨v, hv⟩ := hv
  have ht0 : t 0 = (v : ℝ) := by simpa [t] using hv
  let D : ℤ := v.den
  have hD : 0 < D := by dsimp [D]; exact_mod_cast v.pos
  let u : ℕ → ℤ := Nat.rec v.num (fun n x => (q : ℤ) * (x - D * a n))
  have hu (n : ℕ) : (Int.cast (u n) : ℝ) = (D : ℝ) * t n := by
    induction n with
    | zero =>
      change (v.num : ℝ) = (D : ℝ) * t 0
      rw [ht0]
      have h := (eq_div_iff (by exact_mod_cast v.den_ne_zero : (v.den : ℝ) ≠ 0)).mp
        (Rat.cast_def v : (v : ℝ) = _)
      simpa [D, mul_comm] using h.symm
    | succ n ih =>
      change (((q : ℤ) * (u n - D * a n) : ℤ) : ℝ) = _
      push_cast
      rw [ih, hrec]
      ring
  have huBound (n : ℕ) : u n ∈ Set.Icc (-2 * D) (2 * D) := by
    have h := abs_le.mp (hbound n)
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have hl : (-2 : ℝ) * D ≤ (Int.cast (u n) : ℝ) := by rw [hu]; nlinarith [h.1]
    have hh : (Int.cast (u n) : ℝ) ≤ 2 * D := by rw [hu]; nlinarith [h.2]
    constructor
    · exact_mod_cast hl
    · exact_mod_cast hh
  let f : ℕ → Set.Icc (-2 * D) (2 * D) := fun n => ⟨u n, huBound n⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have htij : t i = t j := by
    have heq' := congrArg (fun x : Set.Icc (-2 * D) (2 * D) => (x.val : ℝ)) heq
    change (Int.cast (u i) : ℝ) = (Int.cast (u j) : ℝ) at heq'
    rw [hu, hu] at heq'
    exact mul_left_cancel₀ (by exact_mod_cast (ne_of_gt hD)) heq'
  have hdet (i j : ℕ) (h : t i = t j) : a i = a j ∧ t (i + 1) = t (j + 1) := by
    have hi := abs_le.mp (hbound (i + 1))
    have hj := abs_le.mp (hbound (j + 1))
    have hri := hrec i
    have hrj := hrec j
    have he : a i = a j := by
      rcases ha i with hi' | hi' <;> rcases ha j with hj' | hj' <;>
        simp only [hi', hj', Int.cast_one, Int.cast_neg] at * <;> nlinarith
    exact ⟨he, by rw [hri, hrj, h, he]⟩
  have htail (k : ℕ) : a (i + k) = a (j + k) := by
    have hstates (k : ℕ) : t (i + k) = t (j + k) := by
      induction k with
      | zero => simpa using htij
      | succ k ih => simpa [Nat.add_assoc] using (hdet _ _ ih).2
    exact (hdet _ _ (hstates k)).1
  rcases lt_or_gt_of_ne hij with hij | hij
  · refine ⟨i, j - i, by omega, ?_⟩
    intro n hn
    simpa only [show i + (n - i) = n by omega,
      show j + (n - i) = n + (j - i) by omega] using (htail (n - i)).symm
  · refine ⟨j, i - j, by omega, ?_⟩
    intro n hn
    simpa only [show j + (n - j) = n by omega,
      show i + (n - j) = n + (i - j) by omega] using htail (n - j)

/-- Every generalized Morse product with infinitely many minus signs has
an irrational real value at `1/q`, for integer `q ≥ 3`. -/
theorem morseProduct_reciprocal_irrational_of_three_le
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (hminus : ¬ ∃ K, ∀ k ≥ K, c k = 1) (q : ℕ) (hq : 3 ≤ q) :
    Irrational (morseProduct c (1 / (q : ℝ))) := by
  change ¬ ∃ v : ℚ, (v : ℝ) = morseProduct c (1 / (q : ℝ))
  rintro ⟨v, hv⟩
  symm at hv
  apply hminus
  have hx : ‖(1 / (q : ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < q))
  obtain ⟨N, d, hd, hper⟩ := sign_series_rational_eventually_periodic
    (morseSign c) (fun n => mul_self_eq_one_iff.mp (morseSign_sq c hc n)) q hq
    ⟨v, by rw [← morse_product_eq_series c hc _ hx]; exact hv⟩
  exact morseSign_eventually_plus_of_eventually_periodic c hc N d hd hper

/-- Splitting off the first factor shifts the signs and squares the argument. -/
theorem morseProduct_shift {F : Type*} [NormedField F] [CompleteSpace F]
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (x : F) (hx : ‖x‖ < 1) :
    morseProduct c x = (1 + (c 0 : F) * x) *
      morseProduct (fun k => c (k + 1)) (x ^ 2) := by
  have hx2 : ‖x ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by decide)
  have ht : Multipliable (fun k : ℕ => 1 + (c (k + 1) : F) * x ^ (2 ^ (k + 1))) := by
    convert morse_product_multipliable (fun k => c (k + 1))
      (fun k => hc (k + 1)) (x ^ 2) hx2 using 1
    funext k
    rw [← pow_mul, pow_succ, Nat.mul_comm (2 ^ k) 2]
  have h := tprod_eq_zero_mul'
    (f := fun k : ℕ => 1 + (c k : F) * x ^ (2 ^ k)) ht
  change morseProduct c x = _ at h
  refine h.trans ?_
  simp only [pow_zero, pow_one]
  congr 1
  apply tprod_congr
  intro k
  rw [← pow_mul, pow_succ, Nat.mul_comm (2 ^ k) 2]

/-- Irrationality at every reciprocal integer in the real unit interval.
The base-two case reduces to base four by splitting off one product factor. -/
theorem morseProduct_reciprocal_irrational
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (hminus : ¬ ∃ K, ∀ k ≥ K, c k = 1) (q : ℕ) (hq : 2 ≤ q) :
    Irrational (morseProduct c (1 / (q : ℝ))) := by
  by_cases hq3 : 3 ≤ q
  · exact morseProduct_reciprocal_irrational_of_three_le c hc hminus q hq3
  have hq2 : q = 2 := by omega
  subst q
  have htail : ¬ ∃ K, ∀ k ≥ K, c (k + 1) = 1 := by
    rintro ⟨K, hK⟩
    apply hminus
    refine ⟨K + 1, fun k hk => ?_⟩
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hK (k - 1) (by omega)
  have hi := morseProduct_reciprocal_irrational_of_three_le
    (fun k => c (k + 1)) (fun k => hc (k + 1)) htail 4 (by decide)
  rw [morseProduct_shift c hc _ (by norm_num)]
  norm_num only [Nat.cast_ofNat] at hi ⊢
  have hfactor : (1 : ℚ) + c 0 / 2 ≠ 0 := by
    rcases hc 0 with h | h <;> norm_num [h]
  convert hi.ratCast_mul hfactor using 1; push_cast; ring

/-- The paired-gap real value is irrational at reciprocal integers whenever
the sign stream has infinitely many minus signs and the gaps are distinct. -/
theorem pairedMorseValue_reciprocal_irrational
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (hminus : ¬ ∃ K, ∀ k ≥ K, c k = 1)
    (q g₀ g₁ : ℕ) (hq : 2 ≤ q) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    (hne : g₀ ≠ g₁) :
    Irrational (pairedMorseValue c (1 / (q : ℝ)) g₀ g₁) := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hz : (0 : ℚ) < 1 / q := by positivity
  have hz1 : (1 / (q : ℚ)) < 1 := (div_lt_one hqpos).mpr
    (by exact_mod_cast (by omega : 1 < q))
  have hpow : 2 ≤ q ^ (g₀ + g₁) := by
    exact hq.trans (Nat.le_pow (by omega))
  have hnorm : ‖((1 / (q : ℚ) : ℚ) : ℝ) ^ (g₀ + g₁)‖ < 1 := by
    push_cast
    rw [norm_pow, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact pow_lt_one₀ (by positivity)
      ((div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < q))) (by omega)
  have hi := morseProduct_reciprocal_irrational c hc hminus
    (q ^ (g₀ + g₁)) hpow
  change ¬ ∃ v : ℚ, (v : ℝ) = _
  rintro ⟨v, hv⟩
  have hr : ∃ v : ℚ, morseProduct c
      (((1 / (q : ℚ) : ℚ) : ℝ) ^ (g₀ + g₁)) = (v : ℝ) :=
    (paired_morse_value_rational_iff c hc (1 / q) hz hz1 g₀ g₁ hne hnorm).mp
      ⟨v, by simpa using hv.symm⟩
  obtain ⟨v, hv⟩ := hr
  apply hi
  refine ⟨v, ?_⟩
  push_cast at hv ⊢
  simpa [one_div_pow] using hv.symm

end DleenMath.IntervalEndpoints
