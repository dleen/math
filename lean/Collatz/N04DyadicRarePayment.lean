import Collatz.N04LaggedBiasControl

/-!
# Square-root payment for actual nonnegative predictable prefixes

The earlier dyadic cover is evaluated here at the critical square-root
normalizer. A coefficient can be made small after proving typicality; this
estimate preserves its order of limits and charges the same complete prefix.
-/

namespace Collatz.N04DyadicRarePayment

noncomputable section

open Set MeasureTheory Filter
open Collatz.N04LaggedBiasControl
open scoped ENNReal Topology

def sqrtDyadicRatio (n i : ℕ) : ℝ :=
  Real.sqrt ((2 ^ (i + 1) * n : ℕ) : ℝ) / ((2 ^ i * n : ℕ) : ℝ)

theorem sqrtDyadicRatio_zero (n : ℕ) :
    sqrtDyadicRatio n 0 = Real.sqrt 2 / Real.sqrt (n : ℝ) := by
  simp only [sqrtDyadicRatio, Nat.zero_add, pow_one, pow_zero, one_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_div_assoc, Real.sqrt_div_self, div_eq_mul_inv]

theorem sqrtDyadicRatio_succ (n i : ℕ) :
    sqrtDyadicRatio n (i + 1) = (Real.sqrt 2 / 2) * sqrtDyadicRatio n i := by
  have hn : ((2 ^ (i + 1 + 1) * n : ℕ) : ℝ) =
      2 * ((2 ^ (i + 1) * n : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    ring
  have hd : ((2 ^ (i + 1) * n : ℕ) : ℝ) =
      2 * ((2 ^ i * n : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    ring
  unfold sqrtDyadicRatio
  rw [hn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  conv_lhs => arg 2; rw [hd]
  ring

theorem sqrtDyadicRatio_geometric_le (n i : ℕ) :
    sqrtDyadicRatio n i ≤ (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (3 / 4 : ℝ) ^ i := by
  have hr : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hsmall : Real.sqrt 2 / 2 ≤ (3 / 4 : ℝ) := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnon := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  induction i with
  | zero => simpa only [pow_zero, mul_one] using (sqrtDyadicRatio_zero n).le
  | succ i ih =>
    rw [sqrtDyadicRatio_succ]
    have h0 := mul_le_mul_of_nonneg_left ih hr
    have h1 := mul_le_mul_of_nonneg_right hsmall
      (by positivity : 0 ≤ (Real.sqrt 2 / Real.sqrt (n : ℝ)) * (3 / 4 : ℝ) ^ i)
    rw [pow_succ]
    nlinarith

/-- The evaluated critical dyadic series. The constant is deliberately
loose; the coefficient, and then its limit, are what the consumer needs. -/
theorem dyadic_sqrt_series_le (n : ℕ) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hn : 0 < n) :
    (∑' i : ℕ, ENNReal.ofReal (C * Real.sqrt ((2 ^ (i + 1) * n : ℕ) : ℝ)) /
      ENNReal.ofReal (δ * ((2 ^ i * n : ℕ) : ℝ))) ≤
      ENNReal.ofReal (8 * C / (δ * Real.sqrt (n : ℝ))) := by
  let D : ℝ := (C / δ) * (Real.sqrt 2 / Real.sqrt (n : ℝ))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs : Summable (fun i : ℕ => D * (3 / 4 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left D
  have hterm (i : ℕ) :
      ENNReal.ofReal (C * Real.sqrt ((2 ^ (i + 1) * n : ℕ) : ℝ)) /
        ENNReal.ofReal (δ * ((2 ^ i * n : ℕ) : ℝ)) ≤
      ENNReal.ofReal (D * (3 / 4 : ℝ) ^ i) := by
    have hp : 0 < δ * ((2 ^ i * n : ℕ) : ℝ) := by
      have hpn := Nat.mul_pos (by positivity : 0 < 2 ^ i) hn
      exact mul_pos hδ (by exact_mod_cast hpn)
    rw [← ENNReal.ofReal_div_of_pos hp]
    apply ENNReal.ofReal_le_ofReal
    have hi := mul_le_mul_of_nonneg_left (sqrtDyadicRatio_geometric_le n i)
      (div_nonneg hC hδ.le)
    change (C * Real.sqrt ((2 ^ (i + 1) * n : ℕ) : ℝ)) /
      (δ * ((2 ^ i * n : ℕ) : ℝ)) ≤ _
    have heq : (C * Real.sqrt ((2 ^ (i + 1) * n : ℕ) : ℝ)) /
        (δ * ((2 ^ i * n : ℕ) : ℝ)) = (C / δ) * sqrtDyadicRatio n i := by
      unfold sqrtDyadicRatio
      ring
    rw [heq]
    simpa only [D, mul_assoc] using hi
  have hsum := tsum_le_tsum hterm
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs] at hsum
  have heq : (∑' i : ℕ, D * (3 / 4 : ℝ) ^ i) = 4 * D := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)]
    norm_num
    ring
  rw [heq] at hsum
  apply hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs2 : Real.sqrt 2 ≤ 2 := by
    have hsquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hh := mul_le_mul_of_nonneg_left hs2
    (by positivity : 0 ≤ 4 * C / (δ * Real.sqrt (n : ℝ)))
  calc
    4 * D = (4 * C / (δ * Real.sqrt (n : ℝ))) * Real.sqrt 2 := by dsimp only [D]; ring
    _ ≤ (4 * C / (δ * Real.sqrt (n : ℝ))) * 2 := hh
    _ = 8 * C / (δ * Real.sqrt (n : ℝ)) := by ring

/-- A literal nonnegative prefix with eventual square-root expectation
bound has the rare-event bound at every subsequent cutoff. -/
theorem predictable_prefix_sqrt_payment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V : Ω → ℕ) (S : ℕ → Ω → ℝ≥0∞)
    (hS : ∀ m, Measurable (S m)) (hmono : ∀ w, Monotone (fun m => S m w))
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (N n : ℕ) (hn : 0 < n) (hN : N ≤ n)
    (hb : ∀ m, N ≤ m → (∫⁻ w, S m w ∂μ) ≤ ENNReal.ofReal (C * Real.sqrt (m : ℝ))) :
    μ {w | n ≤ V w ∧ ENNReal.ofReal (δ * ((V w : ℝ) + 1)) < S (V w) w} ≤
      ENNReal.ofReal (8 * C / (δ * Real.sqrt (n : ℝ))) := by
  have hd := dyadic_nonnegative_prefix_payment μ V S hS hmono δ hδ n hn
  apply hd.trans
  apply le_trans (tsum_le_tsum (fun i => ?_))
    (dyadic_sqrt_series_le n hC hδ hn)
  apply ENNReal.div_le_div_right
  apply hb
  have hpos : 0 < 2 ^ (i + 1) := by positivity
  have hp : 1 ≤ 2 ^ (i + 1) := by omega
  have hm : n ≤ 2 ^ (i + 1) * n := by nlinarith
  exact hN.trans hm

/-- The same evaluated payment controls every large prefix simultaneously.
This lets the complete excursion choose its own count without postselecting
the distribution of the unconditioned future tape. -/
theorem universal_prefix_sqrt_payment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℝ≥0∞)
    (hS : ∀ m, Measurable (S m)) (hmono : ∀ w, Monotone (fun m => S m w))
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (N n : ℕ) (hn : 0 < n) (hN : N ≤ n)
    (hb : ∀ m, N ≤ m → (∫⁻ w, S m w ∂μ) ≤ ENNReal.ofReal (C * Real.sqrt (m : ℝ))) :
    μ {w | ∃ v : ℕ, n ≤ v ∧ ENNReal.ofReal (δ * ((v : ℝ) + 1)) < S v w} ≤
      ENNReal.ofReal (8 * C / (δ * Real.sqrt (n : ℝ))) := by
  let A (i : ℕ) : Set Ω := {w | ENNReal.ofReal (δ * ((2 ^ i * n : ℕ) : ℝ)) ≤
    S (2 ^ (i + 1) * n) w}
  have hsub : {w | ∃ v : ℕ, n ≤ v ∧ ENNReal.ofReal (δ * ((v : ℝ) + 1)) < S v w} ⊆
      ⋃ i, A i := by
    rintro w ⟨v, hv, hbad⟩
    obtain ⟨i, hlo, hup⟩ := exists_dyadic_bracket n v hn hv
    have hloR : ((2 ^ i * n : ℕ) : ℝ) ≤ v := by exact_mod_cast hlo
    have hd := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (show ((2 ^ i * n : ℕ) : ℝ) ≤ (v : ℝ) + 1 by linarith) hδ.le)
    exact Set.mem_iUnion.mpr ⟨i, hd.trans (hbad.le.trans (hmono w (Nat.le_of_lt hup)))⟩
  have hmark (i : ℕ) : μ (A i) ≤ (∫⁻ w, S (2 ^ (i + 1) * n) w ∂μ) /
      ENNReal.ofReal (δ * ((2 ^ i * n : ℕ) : ℝ)) := by
    have ht : 0 < δ * ((2 ^ i * n : ℕ) : ℝ) := by
      have hp : 0 < 2 ^ i * n := Nat.mul_pos (by positivity) hn
      exact mul_pos hδ (by exact_mod_cast hp)
    exact meas_ge_le_lintegral_div (μ := μ) (hS (2 ^ (i + 1) * n)).aemeasurable
      (ne_of_gt (ENNReal.ofReal_pos.mpr ht)) ENNReal.ofReal_ne_top
  apply (measure_mono hsub).trans ((measure_iUnion_le A).trans ?_)
  apply le_trans (tsum_le_tsum (fun i => (hmark i).trans ?_))
    (dyadic_sqrt_series_le n hC hδ hn)
  apply ENNReal.div_le_div_right
  apply hb
  have hpos : 0 < 2 ^ (i + 1) := by positivity
  have hm : n ≤ 2 ^ (i + 1) * n := by nlinarith
  exact hN.trans hm

end
end Collatz.N04DyadicRarePayment
