import DleenMath.IntervalEndpoints.MorseCertificate
import DleenMath.IntervalEndpoints.MorseProducts

/-!
# Cofactors and the local-to-real obstruction for the Mahler certificate
-/

namespace DleenMath.IntervalEndpoints

open Polynomial Filter
open scoped Topology

/-- Row `n` evaluates the degree-`n` coefficient of the columns
`X^j F^i`. The index equivalence specifies their order. -/
noncomputable def mahlerCoefficientMatrix {R : Type*} [CommRing R]
    {d m T : ℕ} (e : Fin (T + 1) ≃ Fin (m + 1) × Fin (d + 1))
    (F : R[X]) : Matrix (Fin (T + 1)) (Fin (T + 1)) R :=
  fun n k => (X ^ (e k).2.val * F ^ (e k).1.val).coeff n.val

/-- The last column of the adjugate supplies the cofactors of the last row.
This proves the required congruence even when the determinant vanishes. -/
theorem mahler_cofactor_identity {R : Type*} [CommRing R] {d m T : ℕ}
    (e : Fin (T + 1) ≃ Fin (m + 1) × Fin (d + 1)) (F : R[X]) :
    let A := mahlerCoefficientMatrix e F
    let Q := ∑ k : Fin (T + 1), C (A.adjugate k (Fin.last T)) * X ^ (e k).2.val * F ^ (e k).1.val
    X ^ (T + 1) ∣ Q - C A.det * X ^ T := by
  let A := mahlerCoefficientMatrix e F
  let Q := ∑ k : Fin (T + 1), C (A.adjugate k (Fin.last T)) * X ^ (e k).2.val * F ^ (e k).1.val
  change X ^ (T + 1) ∣ Q - C A.det * X ^ T
  apply X_pow_dvd_iff.mpr
  intro n hn
  let a : Fin (T + 1) := ⟨n, hn⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate A) a) (Fin.last T)
  have hdiag : (a = Fin.last T) ↔ n = T := by
    rw [Fin.ext_iff]
    rfl
  have hcoeff : Q.coeff n = (A * A.adjugate) a (Fin.last T) := by
    simp only [Q, finsetSum_coeff, mul_assoc, coeff_C_mul, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [A, mahlerCoefficientMatrix, a, mul_comm (A.adjugate k (Fin.last T))]
  rw [coeff_sub, hcoeff, h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    coeff_C_mul_X_pow]
  simp only [hdiag]
  split_ifs <;> simp

/-- The infinite Morse product agrees with the finite product modulo
`x^(2^k)` in the ring of two-adic integers. -/
theorem mahler_padic_product_prefix (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (x : ℤ_[2]) (hx : ‖(x : ℚ_[2])‖ < 1) (k : ℕ) :
    ∃ u : ℤ_[2], morseProduct c (x : ℚ_[2]) =
      (∏ h ∈ Finset.range k, (1 + (c h : ℚ_[2]) * (x : ℚ_[2]) ^ (2 ^ h))) +
      (x : ℚ_[2]) ^ (2 ^ k) * (u : ℚ_[2]) := by
  let f (j : ℕ) := (morseSign c j : ℚ_[2]) * (x : ℚ_[2]) ^ j
  let U := ∑' j : ℕ, (morseSign c (j + 2 ^ k) : ℚ_[2]) * (x : ℚ_[2]) ^ j
  have hU : ‖U‖ ≤ 1 := by
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro j
    rw [norm_mul, norm_pow]
    simpa using mul_le_mul (Padic.norm_int_le_one (p := 2) (morseSign c (j + 2 ^ k)))
      (pow_le_one₀ (norm_nonneg (x : ℚ_[2])) hx.le (n := j)) (by positivity) zero_le_one
  refine ⟨⟨U, hU⟩, ?_⟩
  rw [morse_product_eq_series c hc _ hx, morse_finite_product, ←
    (morse_series_summable c hc (x : ℚ_[2]) hx).sum_add_tsum_nat_add (2 ^ k)]
  change (∑ j ∈ Finset.range (2 ^ k), f j) + ∑' j : ℕ, f (j + 2 ^ k) =
    (∑ j ∈ Finset.range (2 ^ k), f j) + (x : ℚ_[2]) ^ (2 ^ k) * U
  congr 1
  dsimp only [U]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  dsimp [f]
  rw [pow_add]
  ring

/-- The formal cofactor identity survives substitution of a two-adic
integer that agrees with the finite window to order `T+1`. -/
theorem mahler_cofactor_padic_lift {d m T : ℕ}
    (e : Fin (T + 1) ≃ Fin (m + 1) × Fin (d + 1)) (F : ℤ[X]) (x y : ℤ_[2])
    (hwin : x ^ (T + 1) ∣ y - F.eval₂ (Int.castRingHom ℤ_[2]) x) :
    let A := mahlerCoefficientMatrix e F
    x ^ (T + 1) ∣
      (∑ k : Fin (T + 1), (A.adjugate k (Fin.last T) : ℤ_[2]) *
        x ^ (e k).2.val * y ^ (e k).1.val) - (A.det : ℤ_[2]) * x ^ T := by
  let A := mahlerCoefficientMatrix e F
  let f := Int.castRingHom ℤ_[2]
  let v := F.eval₂ f x
  let G (u : ℤ_[2]) (k : Fin (T + 1)) :=
    (A.adjugate k (Fin.last T) : ℤ_[2]) * x ^ (e k).2.val * u ^ (e k).1.val
  change x ^ (T + 1) ∣ (∑ k, G y k) - (A.det : ℤ_[2]) * x ^ T
  have hv : x ^ (T + 1) ∣ (∑ k, G v k) - (A.det : ℤ_[2]) * x ^ T := by
    have h := map_dvd (Polynomial.eval₂RingHom f x) (mahler_cofactor_identity e F)
    have hcast (k : ℤ) : f k = (k : ℤ_[2]) := rfl
    simpa only [G, v, A, map_sub, map_pow, map_mul, map_sum, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hcast] using h
  have hyv : x ^ (T + 1) ∣ (∑ k, G y k) - ∑ k, G v k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    dsimp only [G]
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (hwin.trans (sub_dvd_pow_sub_pow y v _)) _
  convert dvd_add hyv hv using 1
  ring

/-- In the two-adic field, a unit-bounded higher-order remainder cannot
cancel a leading coefficient with strictly larger norm. -/
theorem mahler_two_adic_leading_term (x D u : ℚ_[2]) (T : ℕ)
    (hx : x ≠ 0) (hsmall : ‖x‖ < ‖D‖) (hu : ‖u‖ ≤ 1) :
    ‖D * x ^ T + x ^ (T + 1) * u‖ = ‖D‖ * ‖x‖ ^ T := by
  have hlt : ‖x ^ (T + 1) * u‖ < ‖D * x ^ T‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ]
    calc
      ‖x‖ ^ T * ‖x‖ * ‖u‖ ≤ ‖x‖ ^ T * ‖x‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (by positivity)
      _ < ‖D‖ * ‖x‖ ^ T := by
        rw [mul_comm (‖x‖ ^ T)]
        exact mul_lt_mul_of_pos_right hsmall (pow_pos (norm_pos_iff.mpr hx) _)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
    norm_mul, norm_pow]

/-- A nonzero integral clearing factor preserves nonvanishing and
the required lower bound on the numerator's two-adic valuation. -/
theorem mahler_cleared_numerator_norm (x D u f : ℚ_[2]) (T M : ℕ) (I : ℤ)
    (hx : ‖x‖ = (1 / 2 : ℝ) ^ M) (hsmall : ‖x‖ < ‖D‖) (hD : ‖D‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) (hf : f ≠ 0) (hfnorm : ‖f‖ ≤ 1)
    (hI : (I : ℚ_[2]) = f * (D * x ^ T + x ^ (T + 1) * u)) :
    I ≠ 0 ∧ ‖(I : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(T * M : ℕ) : ℤ) := by
  have hxpos : 0 < ‖x‖ := by rw [hx]; positivity
  have hnorm : ‖(I : ℚ_[2])‖ = ‖f‖ * (‖D‖ * ‖x‖ ^ T) := by
    rw [hI, norm_mul, mahler_two_adic_leading_term x D u T (norm_pos_iff.mp hxpos) hsmall hu]
  constructor
  · have hpos : 0 < ‖(I : ℚ_[2])‖ := by
      rw [hnorm]
      exact mul_pos (norm_pos_iff.mpr hf) (mul_pos (hxpos.trans hsmall) (pow_pos hxpos _))
    exact_mod_cast norm_pos_iff.mp hpos
  · rw [hnorm, hx, ← pow_mul, Nat.mul_comm M T, zpow_neg, zpow_natCast, one_div, inv_pow]
    have hbase : 0 ≤ ((2 : ℝ) ^ (T * M))⁻¹ := by positivity
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hbase) hfnorm).trans
      (mul_le_of_le_one_left hbase hD)

/-- If the window path fails to be eventually zero, successful-window
positions are unbounded. This uses the certified final-row graph. -/
theorem mahler_good_windows_unbounded (w : ℕ → Fin 128) (b : ℕ → Bool)
    (hnext : ∀ n, w (n + 1) = mahlerWindowNext (w n) (b n))
    (hn : ¬ ∃ K, ∀ n ≥ K, w n = 0) :
    ∀ K, ∃ n ≥ K, ¬ mahlerBadWindow (w n) := by
  intro K
  by_contra! hbad
  obtain ⟨N, hN⟩ := mahler_bad_windows_eventually_zero (fun n => w (K + n))
    (fun n => b (K + n)) (fun n => hbad _ (by omega))
    (fun n => by simpa only [Nat.add_assoc] using hnext (K + n))
  apply hn
  refine ⟨K + N, fun n hn' => ?_⟩
  simpa only [Nat.add_sub_of_le (by omega : K ≤ n)] using hN (n - K) (by omega)

/-- The final contradiction in the multiplier certificate. A nonzero
cleared numerator with order at least `TM` must have ordinary size at least
`2^(TM)`, which eventually exceeds the real height bound. -/
theorem mahler_two_adic_height_obstruction (p d m T : ℕ) (hp : 0 < p)
    (hmargin : p ^ (d + m) < 2 ^ T) (C : ℝ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ I : ℤ, I ≠ 0 →
      ‖(I : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(T * M : ℕ) : ℤ) →
      |(I : ℝ)| > C * (p : ℝ) ^ ((d + m) * M) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hmarginR : (p : ℝ) ^ (d + m) < (2 : ℝ) ^ T := by exact_mod_cast hmargin
  let r := (2 : ℝ) ^ T / (p : ℝ) ^ (d + m)
  have hr : 1 < r := (one_lt_div (pow_pos hpR _)).mpr hmarginR
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt C hr
  refine ⟨M₀, fun M hM I hI hval => ?_⟩
  have hpow : C < r ^ M := hM₀.trans_le (pow_le_pow_right₀ hr.le hM)
  rw [div_pow, ← pow_mul, ← pow_mul] at hpow
  have hbound := (lt_div_iff₀ (pow_pos hpR _)).mp hpow
  have hdvd := (Padic.norm_int_le_pow_iff_dvd I (T * M)).mp hval
  have hsize : (2 : ℝ) ^ (T * M) ≤ |(I : ℝ)| := by
    exact_mod_cast Int.le_abs_of_dvd hI hdvd
  exact lt_of_lt_of_le hbound hsize

end DleenMath.IntervalEndpoints
