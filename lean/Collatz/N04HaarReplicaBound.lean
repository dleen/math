import Collatz.N04ReplicaProductDecomposition

/-!+# Haar Cesaro L2 and L1 decay for the literal censored N04 observer

The bound is uniform in the fixed physical horizon. Its proof retains one
common initial Haar offset and two independent actual fair driver words.
-/

namespace Collatz.N04HaarReplicaBound

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockTypicality
open Collatz.N04HaarCesaroBias Collatz.N04LaggedBiasControl Collatz.N04ReplicaCancellation
open Collatz.N04ReplicaSecondMoment Collatz.N04ReplicaProductDecomposition
open scoped BigOperators ENNReal Classical

local instance haarReplicaMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance haarReplicaBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

theorem haar_lag_sum_square_le (k q H L : ℕ) (s : Z2) (hL : 0 < L) (hp : k + 1 ≤ q) :
    (∫ x, (∑ ell ∈ Finset.Icc L (2 * L),
      finiteEpochReward (cappedBias k) H ell (s, 2 * x + 1)) ^ 2 ∂haar) ≤
      (2 * q * (L + 1) : ℕ) * ((k : ℝ) + 1) ^ 2 := by
  let I := Finset.Icc L (2 * L)
  let X : Z2 → ℝ := fun x => ∑ ell ∈ I, ∑ ell' ∈ I,
    Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => closeWordProduct k q ell ell' w w' (s, 2 * x + 1)) []) []
  let C : ℝ := (2 * q * (L + 1) : ℕ) * ((k : ℝ) + 1) ^ 2
  have hq : 0 < q := by omega
  have hc (ell ell' : ℕ) : Continuous (fun x : Z2 => Binary.expect appendBit H
      (fun w => Binary.expect appendBit H
        (fun w' => closeWordProduct k q ell ell' w w' (s, 2 * x + 1)) []) []) :=
    (continuous_closeWordProduct_expect k q H ell ell' s hq).comp (by fun_prop)
  have hi (ell ell' : ℕ) : Integrable (fun x : Z2 => Binary.expect appendBit H
      (fun w => Binary.expect appendBit H
        (fun w' => closeWordProduct k q ell ell' w w' (s, 2 * x + 1)) []) []) haar :=
    (hc ell ell').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiX : Integrable X haar := integrable_finsetSum _ (fun ell _ =>
    integrable_finsetSum _ (fun ell' _ => hi ell ell'))
  have hbound (x : Z2) : X x ≤ C := by
    have hm : X x = Binary.expect appendBit H (fun w => Binary.expect appendBit H
        (fun w' => ∑ ell ∈ I, ∑ ell' ∈ I,
          closeWordProduct k q ell ell' w w' (s, 2 * x + 1)) []) [] := by
      simp only [X, expect_finite_sum]
    rw [hm]
    have hinner (w : List Bool) : Binary.expect appendBit H
        (fun w' => ∑ ell ∈ I, ∑ ell' ∈ I,
          closeWordProduct k q ell ell' w w' (s, 2 * x + 1)) [] ≤ C := by
      exact (Binary.expect_mono appendBit
        (fun w' => closeWordProduct_double_sum_le k L q w w' (s, 2 * x + 1) hL hq) H []).trans_eq
          (Binary.expect_const appendBit C H [])
    exact (Binary.expect_mono appendBit hinner H []).trans_eq (Binary.expect_const appendBit C H [])
  have hIX : (∫ x, X x ∂haar) ≤ C := by
    have h := integral_mono_ae hiX (integrable_const C) (Eventually.of_forall hbound)
    simpa using h
  have hP (x : Z2) : (∑ ell ∈ I, finiteEpochReward (cappedBias k) H ell (s, 2 * x + 1)) ^ 2 =
      ∑ ell ∈ I, ∑ ell' ∈ I, finiteEpochReward (cappedBias k) H ell (s, 2 * x + 1) *
        finiteEpochReward (cappedBias k) H ell' (s, 2 * x + 1) := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hiP (ell ell' : ℕ) : Integrable (fun x : Z2 =>
      finiteEpochReward (cappedBias k) H ell (s, 2 * x + 1) *
        finiteEpochReward (cappedBias k) H ell' (s, 2 * x + 1)) haar :=
    (((continuous_epochReward_offset k H ell s).mul (continuous_epochReward_offset k H ell' s)).comp
      (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : (∫ x, (∑ ell ∈ I, finiteEpochReward (cappedBias k) H ell (s, 2 * x + 1)) ^ 2 ∂haar) =
      ∫ x, X x ∂haar := by
    simp only [hP, X]
    rw [integral_finsetSum _ (fun ell _ => integrable_finsetSum _ (fun ell' _ => hiP ell ell')),
      integral_finsetSum _ (fun ell _ => integrable_finsetSum _ (fun ell' _ => hi ell ell'))]
    apply Finset.sum_congr rfl
    intro ell _
    rw [integral_finsetSum _ (fun ell' _ => hiP ell ell'),
      integral_finsetSum _ (fun ell' _ => hi ell ell')]
    apply Finset.sum_congr rfl
    intro ell' _
    exact (closeWordProduct_expect_integral k q H ell ell' s hp).symm
  rw [heq]
  exact hIX

theorem lag_interval_sum_eq_range (L : ℕ) (f : ℕ → ℝ) :
    (∑ ell ∈ Finset.Icc L (2 * L), f ell) = ∑ i ∈ Finset.range (L + 1), f (L + i) := by
  have hI : Finset.Icc L (2 * L) = Finset.Ico L (2 * L + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  rw [show 2 * L + 1 - L = L + 1 by omega]

/-- Actual censored Cesaro second-moment decay, with a safe digit-flushing
separation. This is uniform in compact level and physical cap H. -/
theorem truncatedCesaroBias_Haar_square_le (k q L H : ℕ) (s : Z2)
    (hL : 0 < L) (hp : k + 1 ≤ q) :
    (∫ x, truncatedCesaroBias k L H (s, 2 * x + 1) ^ 2 ∂haar) ≤
      2 * (q : ℝ) * ((k : ℝ) + 1) ^ 2 / (L + 1 : ℕ) := by
  have hD : (0 : ℝ) < (L + 1 : ℕ) := by positivity
  have heq (x : Z2) : truncatedCesaroBias k L H (s, 2 * x + 1) ^ 2 =
      (∑ ell ∈ Finset.Icc L (2 * L), finiteEpochReward (cappedBias k) H ell (s, 2 * x + 1)) ^ 2 /
        (L + 1 : ℕ) ^ 2 := by
    rw [lag_interval_sum_eq_range]
    simp only [truncatedCesaroBias, div_pow]
  simp only [heq]
  rw [integral_div]
  have h := div_le_div_of_nonneg_right (haar_lag_sum_square_le k q H L s hL hp)
    (sq_nonneg ((L + 1 : ℕ) : ℝ))
  apply h.trans_eq
  push_cast at hD ⊢
  field_simp [ne_of_gt hD]

theorem continuous_truncatedCesaroBias_offset (k L H : ℕ) (s : Z2) :
    Continuous (fun D : Z2 => truncatedCesaroBias k L H (s, D)) :=
  (truncatedCesaroBias_source_precision k L H).continuous.comp (continuous_const.prodMk continuous_id)

/-- Elementary integral variance proof of the Haar L1/L2 comparison. -/
theorem integral_abs_square_le_square_integral {f : Z2 → ℝ} (hf : Continuous f) :
    (∫ x, |f x| ∂haar) ^ 2 ≤ ∫ x, f x ^ 2 ∂haar := by
  let A : ℝ := ∫ x, |f x| ∂haar
  have hi : Integrable (fun x => |f x|) haar :=
    hf.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x => f x ^ 2) haar :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : 0 ≤ ∫ x, (|f x| - A) ^ 2 ∂haar := integral_nonneg (fun x => sq_nonneg _)
  have heq (x : Z2) : (|f x| - A) ^ 2 = f x ^ 2 - (2 * A) * |f x| + A ^ 2 := by
    nlinarith [sq_abs (f x)]
  simp only [heq] at hn
  have hsubI : Integrable (fun x => f x ^ 2 - (2 * A) * |f x|) haar :=
    hi2.sub (hi.const_mul (2 * A))
  rw [integral_add hsubI (integrable_const (A ^ 2)),
    integral_sub hi2 (hi.const_mul (2 * A)), integral_const_mul] at hn
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hn
  change A ^ 2 ≤ ∫ x, f x ^ 2 ∂haar
  change 0 ≤ (∫ x, f x ^ 2 ∂haar) - 2 * A * A + A ^ 2 at hn
  nlinarith

/-- The source Haar Cesaro L1 decay with the literal physical censoring.
For example q=k+2 gives an O_k(L^(-1/2)) bound uniform in H. -/
theorem truncatedCesaroBias_Haar_abs_le (k q L H : ℕ) (s : Z2)
    (hL : 0 < L) (hp : k + 1 ≤ q) :
    (∫ x, |truncatedCesaroBias k L H (s, 2 * x + 1)| ∂haar) ≤
      ((k : ℝ) + 1) * Real.sqrt (2 * (q : ℝ) / (L + 1 : ℕ)) := by
  have hc : Continuous (fun x : Z2 => truncatedCesaroBias k L H (s, 2 * x + 1)) :=
    (continuous_truncatedCesaroBias_offset k L H s).comp (by fun_prop)
  have hA := integral_abs_square_le_square_integral hc
  have h2 := truncatedCesaroBias_Haar_square_le k q L H s hL hp
  have hr : 0 ≤ 2 * (q : ℝ) / (L + 1 : ℕ) := by positivity
  have hs := Real.sq_sqrt hr
  have hB : 0 ≤ ((k : ℝ) + 1) * Real.sqrt (2 * (q : ℝ) / (L + 1 : ℕ)) := by positivity
  have hnon : 0 ≤ ∫ x, |truncatedCesaroBias k L H (s, 2 * x + 1)| ∂haar :=
    integral_nonneg (fun x => abs_nonneg _)
  have hR : (((k : ℝ) + 1) * Real.sqrt (2 * (q : ℝ) / (L + 1 : ℕ))) ^ 2 =
      2 * (q : ℝ) * ((k : ℝ) + 1) ^ 2 / (L + 1 : ℕ) := by rw [mul_pow, hs]; ring
  nlinarith

end
end Collatz.N04HaarReplicaBound
