import Collatz.N04LazyEpochNormalizer

/-!
# Bounded Fourier tests of killed epoch occupation

The exact killed boundary contributes its finite Green payment. Nonconstant
sine and cosine modes consequently have bounded total expected occupation,
so their normalized occupation tends to zero. The chronological level-law
identification remains the distinct actual-source adapter.
-/

namespace Collatz.N04LazyEpochFourier

noncomputable section

open Filter Collatz.N04LazyEpochNormalizer
open scoped BigOperators Topology

def testPayment (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range m, levelExpect n f 0

theorem levelExpect_add (f g : ℕ → ℝ) (n j : ℕ) :
    levelExpect n (fun i => f i + g i) j = levelExpect n f j + levelExpect n g j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      cases j with
      | zero => simp only [levelExpect, levelRow, ih]; ring
      | succ j => simp only [levelExpect, levelRow, ih]; ring

theorem levelExpect_abs_le {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (n j : ℕ) : |levelExpect n f j| ≤ B := by
  induction n generalizing j with
  | zero => exact hf j
  | succ n ih =>
      cases j with
      | zero =>
          simp only [levelExpect, levelRow]
          calc
            _ ≤ |levelExpect n f 0 / 4| + |levelExpect n f 1 / 4| := abs_add_le _ _
            _ ≤ B := by
              rw [abs_div, abs_div]
              norm_num
              linarith [ih 0, ih 1]
      | succ j =>
          simp only [levelExpect, levelRow]
          calc
            _ ≤ |levelExpect n f j / 4 + levelExpect n f (j + 1) / 2| +
                |levelExpect n f (j + 2) / 4| := abs_add_le _ _
            _ ≤ |levelExpect n f j / 4| + |levelExpect n f (j + 1) / 2| +
                |levelExpect n f (j + 2) / 4| :=
              add_le_add (abs_add_le _ _) le_rfl
            _ ≤ B := by
              rw [abs_div, abs_div, abs_div]
              norm_num
              linarith [ih j, ih (j + 1), ih (j + 2)]

theorem eigen_test_payment_bound (f : ℕ → ℝ) (B lam c : ℝ) (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (hlam : lam ≠ 1)
    (hrow : ∀ j, levelRow f j = lam * f j + c * boundaryIndicator j) (m : ℕ) :
    |testPayment f m| ≤ (2 * B + 2 * |c|) / |lam - 1| := by
  have hd := level_drift_telescope f m 0
  have heq : (fun j => levelRow f j - f j) =
      (fun j => (lam - 1) * f j + c * boundaryIndicator j) := by
    funext j
    rw [hrow]
    ring
  rw [heq] at hd
  simp_rw [levelExpect_add, levelExpect_mul] at hd
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hd
  change (lam - 1) * testPayment f m + c * testPayment boundaryIndicator m =
    levelExpect m f 0 - f 0 at hd
  have hpay0 : 0 ≤ testPayment boundaryIndicator m := by
    apply Finset.sum_nonneg
    intro n _
    exact levelExpect_nonneg (fun j => by unfold boundaryIndicator; split_ifs <;> norm_num) n 0
  have hpay2 : testPayment boundaryIndicator m ≤ 2 := boundary_occupation_le_two m
  have hb := levelExpect_abs_le hB hf m 0
  have hbounded : |(lam - 1) * testPayment f m| ≤ 2 * B + 2 * |c| := by
    have hrewrite : (lam - 1) * testPayment f m =
        levelExpect m f 0 - f 0 - c * testPayment boundaryIndicator m := by linarith
    rw [hrewrite]
    calc
      _ ≤ |levelExpect m f 0 - f 0| + |c * testPayment boundaryIndicator m| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (levelExpect m f 0 - f 0) (-(c * testPayment boundaryIndicator m))
      _ ≤ |levelExpect m f 0| + |f 0| + |c| * testPayment boundaryIndicator m := by
        rw [abs_mul, abs_of_nonneg hpay0]
        apply add_le_add _ le_rfl
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (levelExpect m f 0) (-f 0)
      _ ≤ _ := by nlinarith [hf 0, abs_nonneg c]
  rw [abs_mul] at hbounded
  apply (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hlam))).mpr
  simpa only [mul_comm] using hbounded

theorem normalized_eigen_test_tendsto_zero (f : ℕ → ℝ) (B lam c : ℝ) (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (hlam : lam ≠ 1)
    (hrow : ∀ j, levelRow f j = lam * f j + c * boundaryIndicator j) :
    Tendsto (fun m => testPayment f m / levelNormalizer m) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hlimit : Tendsto (fun m => ((2 * B + 2 * |c|) / |lam - 1|) /
      levelNormalizer m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop levelNormalizer_tendsto_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ hlimit
  filter_upwards [levelNormalizer_tendsto_atTop.eventually_gt_atTop 0] with m hm
  rw [abs_div, abs_of_pos hm]
  exact div_le_div_of_nonneg_right (eigen_test_payment_bound f B lam c hB hf hlam hrow m) hm.le

def cosineTest (θ : ℝ) (j : ℕ) : ℝ := Real.cos ((j : ℝ) * θ)
def sineTest (θ : ℝ) (j : ℕ) : ℝ := Real.sin ((j : ℝ) * θ)
def modeEigenvalue (θ : ℝ) : ℝ := (1 + Real.cos θ) / 2

theorem cosine_row (θ : ℝ) (j : ℕ) :
    levelRow (cosineTest θ) j = modeEigenvalue θ * cosineTest θ j -
      ((1 + Real.cos θ) / 4) * boundaryIndicator j := by
  cases j with
  | zero => norm_num [levelRow, cosineTest, modeEigenvalue, boundaryIndicator]; ring
  | succ j =>
      have h0 : (j : ℝ) * θ = ((j : ℝ) + 1) * θ - θ := by ring
      have h2 : ((j : ℝ) + 2) * θ = ((j : ℝ) + 1) * θ + θ := by ring
      simp only [levelRow, cosineTest, modeEigenvalue, boundaryIndicator,
        Nat.succ_ne_zero, ite_false, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat]
      rw [h0, h2, Real.cos_sub, Real.cos_add]
      ring

theorem sine_row (θ : ℝ) (j : ℕ) :
    levelRow (sineTest θ) j = modeEigenvalue θ * sineTest θ j +
      (Real.sin θ / 4) * boundaryIndicator j := by
  cases j with
  | zero => norm_num [levelRow, sineTest, modeEigenvalue, boundaryIndicator]
  | succ j =>
      have h0 : (j : ℝ) * θ = ((j : ℝ) + 1) * θ - θ := by ring
      have h2 : ((j : ℝ) + 2) * θ = ((j : ℝ) + 1) * θ + θ := by ring
      simp only [levelRow, sineTest, modeEigenvalue, boundaryIndicator,
        Nat.succ_ne_zero, ite_false, mul_zero, add_zero, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat]
      rw [h0, h2, Real.sin_sub, Real.sin_add]
      ring

theorem normalized_cosine_tendsto_zero (θ : ℝ) (hθ : Real.cos θ ≠ 1) :
    Tendsto (fun m => testPayment (cosineTest θ) m / levelNormalizer m) atTop (𝓝 0) := by
  apply normalized_eigen_test_tendsto_zero (cosineTest θ) 1 (modeEigenvalue θ)
    (-((1 + Real.cos θ) / 4)) (by norm_num)
    (fun j => Real.abs_cos_le_one _) (by dsimp [modeEigenvalue]; intro h; apply hθ; linarith)
  intro j
  rw [cosine_row]
  ring

theorem normalized_sine_tendsto_zero (θ : ℝ) (hθ : Real.cos θ ≠ 1) :
    Tendsto (fun m => testPayment (sineTest θ) m / levelNormalizer m) atTop (𝓝 0) := by
  exact normalized_eigen_test_tendsto_zero (sineTest θ) 1 (modeEigenvalue θ)
    (Real.sin θ / 4) (by norm_num) (fun j => Real.abs_sin_le_one _)
    (by dsimp [modeEigenvalue]; intro h; apply hθ; linarith) (sine_row θ)

def dyadicAngle (q k : ℕ) : ℝ := 2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ q

theorem dyadicAngle_nonconstant (q k : ℕ) (hk : 0 < k) (hkq : k < 2 ^ q) :
    Real.cos (dyadicAngle q k) ≠ 1 := by
  have hkreal : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkqreal : (k : ℝ) < (2 : ℝ) ^ q := by exact_mod_cast hkq
  have hpositive : 0 < dyadicAngle q k := by unfold dyadicAngle; positivity
  have hupper : dyadicAngle q k < 2 * Real.pi := by
    unfold dyadicAngle
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ q)).mpr
    exact mul_lt_mul_of_pos_left hkqreal (by positivity)
  intro hcos
  have hz := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [Real.pi_pos] : -(2 * Real.pi) < dyadicAngle q k) hupper).mp hcos
  linarith

/-- Every nonzero dyadic cosine mode has zero normalized occupation limit. -/
theorem normalized_dyadic_cosine (q k : ℕ) (hk : 0 < k) (hkq : k < 2 ^ q) :
    Tendsto (fun m => testPayment (cosineTest (dyadicAngle q k)) m / levelNormalizer m)
      atTop (𝓝 0) :=
  normalized_cosine_tendsto_zero _ (dyadicAngle_nonconstant q k hk hkq)

theorem normalized_dyadic_sine (q k : ℕ) (hk : 0 < k) (hkq : k < 2 ^ q) :
    Tendsto (fun m => testPayment (sineTest (dyadicAngle q k)) m / levelNormalizer m)
      atTop (𝓝 0) :=
  normalized_sine_tendsto_zero _ (dyadicAngle_nonconstant q k hk hkq)

end
end Collatz.N04LazyEpochFourier
