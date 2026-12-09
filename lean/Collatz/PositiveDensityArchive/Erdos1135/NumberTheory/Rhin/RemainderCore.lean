/-
Ported from ProofAtlas positive-original snapshot 84c8dc7727b8.
Apache-2.0; see Collatz/PositiveDensityArchive/LICENSE.
Imports relocated; extraction details and original digests are in the port manifest.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Generic floor-loss bridge for Rhin remainder certificates

This module contains no literal Rhin data.  It turns exact rounded-exponent
cell inequalities into all-natural-index product bounds while retaining a
single explicit loss factor for maxima below one.
-/

namespace Erdos1135
namespace NumberTheory
namespace Rhin

noncomputable section

open scoped BigOperators

private theorem floorPowerBound_gen
    (K : ℕ) (M : ℝ) (m e n : ℕ)
    (hM : 0 < M)
    (hUpper : 1 ≤ M → K * m ≤ e * n)
    (hLower : M < 1 → e * n ≤ K * m + K) :
    (M ^ m) ^ K ≤
      (if M < 1 then M⁻¹ else 1) ^ K * (M ^ e) ^ n := by
  by_cases hSmall : M < 1
  · simp only [hSmall, ite_true]
    have hPowPos : 0 < M ^ K := pow_pos hM K
    have hRewrite :
        M⁻¹ ^ K * (M ^ e) ^ n = (M ^ e) ^ n / M ^ K := by
      rw [inv_pow, div_eq_mul_inv, mul_comm]
    rw [hRewrite]
    apply (le_div_iff₀ hPowPos).2
    calc
      (M ^ m) ^ K * M ^ K = M ^ (m * K) * M ^ K := by rw [pow_mul]
      _ = M ^ (m * K + K) := by rw [pow_add]
      _ = M ^ (K * m + K) := by rw [Nat.mul_comm]
      _ ≤ M ^ (e * n) := pow_le_pow_of_le_one hM.le hSmall.le (hLower hSmall)
      _ = (M ^ e) ^ n := by rw [pow_mul]
  · have hLarge : 1 ≤ M := le_of_not_gt hSmall
    simp only [hSmall, ite_false, one_pow, one_mul]
    rw [← pow_mul, ← pow_mul]
    apply pow_le_pow_right₀ hLarge
    simpa only [Nat.mul_comm] using hUpper hLarge

/-- One-factor floor loss at rounding scale `1000`.  The caller supplies the
upper or lower rounded exponent inequality according to whether the factor
maximum is at least one. -/
private theorem floorPowerBound
    (M : ℝ) (m e n : ℕ)
    (hM : 0 < M)
    (hUpper : 1 ≤ M → 1000 * m ≤ e * n)
    (hLower : M < 1 → e * n ≤ 1000 * m + 1000) :
    (M ^ m) ^ 1000 ≤
      (if M < 1 then M⁻¹ else 1) ^ 1000 * (M ^ e) ^ n :=
  floorPowerBound_gen 1000 M m e n hM hUpper hLower

/-- Product form of `floorPowerBound`, retaining one finite loss constant for
all factors whose cell maximum is below one. -/
private theorem finsetFloorPowerBound
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (M : ι → ℝ) (m e : ι → ℕ) (n : ℕ)
    (hM : ∀ i ∈ s, 0 < M i)
    (hUpper : ∀ i ∈ s, 1 ≤ M i → 1000 * m i ≤ e i * n)
    (hLower : ∀ i ∈ s, M i < 1 → e i * n ≤ 1000 * m i + 1000) :
    (∏ i ∈ s, M i ^ m i) ^ 1000 ≤
      (∏ i ∈ s, if M i < 1 then (M i)⁻¹ else 1) ^ 1000 *
        (∏ i ∈ s, M i ^ e i) ^ n := by
  calc
    (∏ i ∈ s, M i ^ m i) ^ 1000 =
        ∏ i ∈ s, (M i ^ m i) ^ 1000 := by
      simp only [Finset.prod_pow]
    _ ≤ ∏ i ∈ s,
        (if M i < 1 then (M i)⁻¹ else 1) ^ 1000 *
          (M i ^ e i) ^ n := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h1 : 0 ≤ (M a ^ m a) ^ 1000 :=
            pow_nonneg (pow_nonneg (hM a (Finset.mem_insert_self a s)).le _) _
          have h2 : 0 ≤ ∏ i ∈ s, (M i ^ m i) ^ 1000 :=
            Finset.prod_nonneg fun i hi =>
              pow_nonneg (pow_nonneg (hM i (Finset.mem_insert_of_mem hi)).le _) _
          have h3 : (M a ^ m a) ^ 1000 ≤
              (if M a < 1 then (M a)⁻¹ else 1) ^ 1000 * (M a ^ e a) ^ n :=
            floorPowerBound (M a) (m a) (e a) n (hM a (Finset.mem_insert_self a s))
              (hUpper a (Finset.mem_insert_self a s)) (hLower a (Finset.mem_insert_self a s))
          have h4 := ih (fun i hi => hM i (Finset.mem_insert_of_mem hi))
            (fun i hi => hUpper i (Finset.mem_insert_of_mem hi))
            (fun i hi => hLower i (Finset.mem_insert_of_mem hi))
          exact mul_le_mul h3 h4 h2 (h1.trans h3)
    _ = (∏ i ∈ s, if M i < 1 then (M i)⁻¹ else 1) ^ 1000 *
        (∏ i ∈ s, M i ^ e i) ^ n := by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow]

/-- A checked rounded-exponent cell inequality implies the all-`n` product
estimate, including every natural-floor loss. -/
theorem cellProductBound
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (M : ι → ℝ) (m e : ι → ℕ)
    (n : ℕ) (base left : ℝ)
    (hM : ∀ i ∈ s, 0 < M i)
    (hUpper : ∀ i ∈ s, 1 ≤ M i → 1000 * m i ≤ e i * n)
    (hLower : ∀ i ∈ s, M i < 1 → e i * n ≤ 1000 * m i + 1000)
    (hBase : 0 ≤ base) (hLeft : 0 ≤ left)
    (hCell : (∏ i ∈ s, M i ^ e i) ≤ (base * left) ^ 1000) :
    ∏ i ∈ s, M i ^ m i ≤
      (∏ i ∈ s, if M i < 1 then (M i)⁻¹ else 1) *
        (base * left) ^ n := by
  let C : ℝ := ∏ i ∈ s, if M i < 1 then (M i)⁻¹ else 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    apply Finset.prod_nonneg
    intro i hi
    split_ifs
    · exact (inv_pos.mpr (hM i hi)).le
    · norm_num
  have hQ : 0 ≤ ∏ i ∈ s, M i ^ e i := by
    apply Finset.prod_nonneg
    intro i hi
    exact pow_nonneg (hM i hi).le _
  have hP : 0 ≤ ∏ i ∈ s, M i ^ m i := by
    apply Finset.prod_nonneg
    intro i hi
    exact pow_nonneg (hM i hi).le _
  have hTarget : 0 ≤ C * (base * left) ^ n :=
    mul_nonneg hC (pow_nonneg (mul_nonneg hBase hLeft) _)
  have hRaw := finsetFloorPowerBound s M m e n hM hUpper hLower
  have hCellPow :
      (∏ i ∈ s, M i ^ e i) ^ n ≤ ((base * left) ^ 1000) ^ n :=
    pow_le_pow_left₀ hQ hCell n
  have hPowers :
      (∏ i ∈ s, M i ^ m i) ^ 1000 ≤
        (C * (base * left) ^ n) ^ 1000 := by
    calc
      (∏ i ∈ s, M i ^ m i) ^ 1000 ≤
          C ^ 1000 * (∏ i ∈ s, M i ^ e i) ^ n := by
        simpa only [C] using hRaw
      _ ≤ C ^ 1000 * ((base * left) ^ 1000) ^ n :=
        mul_le_mul_of_nonneg_left hCellPow (pow_nonneg hC _)
      _ = (C * (base * left) ^ n) ^ 1000 := by
        rw [mul_pow C ((base * left) ^ n) 1000, ← pow_mul, ← pow_mul, Nat.mul_comm]
  exact (pow_le_pow_iff_left₀ hP hTarget
    (by norm_num : (1000 : ℕ) ≠ 0)).mp hPowers

end

end Rhin
end NumberTheory
end Erdos1135
