import Collatz.GaoCoalescence

/-!
# Gao's dyadic density-one theorem with a quantitative rate

This module formalizes the residue-counting lemma, inequality (1), and the
square-root deficiency bound in `preprints/gao-density-one/gao-density-one.tex`.
The uniform real-horizon pair estimate is `ShortcutPair.square_root_tail`, and
almost-sure absorption of every initial state is `ShortcutPair.haar_absorption`.
The dyadic count retains the manuscript's strict upper endpoint `2^k - 1`.
-/

open Filter
open scoped Topology

namespace Collatz.GaoDensityOneQuantitative

open ShortcutPair GaoCoalescence Terras

noncomputable section

/-- The finite residue bound, for any finite collection of nonabsorbed seeds. -/
theorem nonabsorbed_count_le (Y h : ℕ) (D : ℤ) (S : Finset ℕ)
    (hY : ∀ n ∈ S, n ≤ Y)
    (hS : ∀ n ∈ S, integerStateAt 0 D (n : ℤ) h ≠ absorbed) :
    (S.card : ℝ) ≤ (Y : ℝ) *
      Binary.survival advance (fun q => q = absorbed) h ⟨0, D⟩ + (2 : ℝ) ^ h := by
  have hres : ∀ n ∈ S, (n : ZMod (2 ^ h)) ∈ countNonabsorbedResidues h D := by
    intro n hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have he := integerStateAt_congr 0 h D (n : ℤ)
      (((n : ZMod (2 ^ h)).val : ℕ) : ℤ) (by
        simpa only [Int.cast_natCast] using
          (ZMod.natCast_zmod_val (n : ZMod (2 ^ h))).symm)
    exact fun ha => hS n hn (he.trans ha)
  have hb := card_le_real_residue_bound (by positivity : 0 < 2 ^ h)
    S (countNonabsorbedResidues h D) hY hres (countNonabsorbedResidues_card_le h D)
  rw [count_survival_eq_residue_ratio]
  exact_mod_cast hb

/-- Manuscript Lemma 2.2 (also valid for zero horizons and empty intervals). -/
theorem residue_counting (Y h : ℕ) (D : ℤ) :
    (((Finset.Icc 1 Y).filter
      (fun n : ℕ => integerStateAt 0 D (n : ℤ) h ≠ absorbed)).card : ℝ) ≤
      (Y : ℝ) * Binary.survival advance (fun q => q = absorbed) h ⟨0, D⟩ +
        (2 : ℝ) ^ h := by
  apply nonabsorbed_count_le
  · intro n hn
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
  · intro n hn
    exact (Finset.mem_filter.mp hn).2

/-- Gao's dyadic proportion lies in the unit interval, including at `k = 0`. -/
theorem dyadicProportion_mem_unit (k : ℕ) :
    0 ≤ dyadicProportion k ∧ dyadicProportion k ≤ 1 := by
  have heq : dyadicProportion k =
      (natCount {n : ℕ | StrictBy n k} (2 ^ k - 1) : ℝ) / (2 : ℝ) ^ k := by
    simp [dyadicProportion, zpow_neg, div_eq_mul_inv, mul_comm]
  rw [heq]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast (natCount_le {n : ℕ | StrictBy n k} (2 ^ k - 1)).trans (Nat.sub_le _ _)

/-- Inequality (1): survival, the discarded prefix, residue discrepancy, and
the two endpoint corrections, with exactly the printed dyadic cutoff. -/
theorem deficiency_le_horizon (k h : ℕ) (hh : 2 * h ≤ k) :
    1 - dyadicProportion k ≤
      Binary.survival advance (fun q => q = absorbed) h ⟨0, 1⟩ +
        (2 : ℝ) ^ (2 * h) / (2 : ℝ) ^ k +
        (2 : ℝ) ^ h / (2 : ℝ) ^ k + 2 / (2 : ℝ) ^ k := by
  classical
  let G := (Finset.range (2 ^ k - 1)).filter (fun n => StrictBy n k)
  let S := (Finset.range (2 ^ k)).filter
    (fun n : ℕ => integerStateAt 0 1 (n : ℤ) h ≠ absorbed)
  have hcover : Finset.range (2 ^ k) ⊆
      G ∪ Finset.range (2 ^ (2 * h) + 1) ∪ S ∪ {2 ^ k - 1} := by
    intro n hn
    have hnN := Finset.mem_range.mp hn
    by_cases hsmall : n ≤ 2 ^ (2 * h)
    · simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
      exact Or.inl (Or.inl (Or.inr (by omega)))
    by_cases hlast : n = 2 ^ k - 1
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hlast)
    by_cases ha : integerStateAt 0 1 (n : ℤ) h = absorbed
    · have hnG : n ∈ G := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), strictBy_of_absorption n h k (by omega) hh ha⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hnG))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, ha⟩))
  have hcard : 2 ^ k ≤ G.card + (2 ^ (2 * h) + 1) + S.card + 1 := by
    calc
      2 ^ k = (Finset.range (2 ^ k)).card := (Finset.card_range _).symm
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ ((G ∪ Finset.range (2 ^ (2 * h) + 1)) ∪ S).card +
          ({2 ^ k - 1} : Finset ℕ).card := Finset.card_union_le _ _
      _ ≤ ((G ∪ Finset.range (2 ^ (2 * h) + 1)).card + S.card) + 1 := by
        simpa only [Finset.card_singleton] using
          Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ G.card + (2 ^ (2 * h) + 1) + S.card + 1 := by
        simpa only [Finset.card_range] using
          Nat.add_le_add_right (Nat.add_le_add_right
            (Finset.card_union_le G (Finset.range (2 ^ (2 * h) + 1))) S.card) 1
  have hS := nonabsorbed_count_le (2 ^ k) h 1 S
    (fun n hn => (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le)
    (fun n hn => (Finset.mem_filter.mp hn).2)
  have hG : G.card = natCount {n : ℕ | StrictBy n k} (2 ^ k - 1) := by
    simp only [G, natCount, Nat.count_eq_card_filter_range, Set.mem_ofPred_eq]
  have hcardR : (2 : ℝ) ^ k ≤
      (natCount {n : ℕ | StrictBy n k} (2 ^ k - 1) : ℝ) +
        (2 : ℝ) ^ (2 * h) + (S.card : ℝ) + 2 := by
    rw [hG] at hcard
    exact_mod_cast (show 2 ^ k ≤
      natCount {n : ℕ | StrictBy n k} (2 ^ k - 1) + 2 ^ (2 * h) + S.card + 2 by omega)
  have heq : dyadicProportion k =
      (natCount {n : ℕ | StrictBy n k} (2 ^ k - 1) : ℝ) / (2 : ℝ) ^ k := by
    simp [dyadicProportion, zpow_neg, div_eq_mul_inv, mul_comm]
  rw [heq]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ) ^ k)).mp
  field_simp
  push_cast at hS
  nlinarith

/-- An elementary bound for the exponentially small error terms. -/
theorem pow_ratio_le_inv_sqrt (k a : ℕ) (hk : 1 ≤ k) (ha : 2 * a ≤ k) :
    (2 : ℝ) ^ a / (2 : ℝ) ^ k ≤ 1 / Real.sqrt k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs : Real.sqrt k ≤ (2 : ℝ) ^ (k - a) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have hn : k ≤ 2 ^ (2 * (k - a)) :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hnR : (k : ℝ) ≤ (2 : ℝ) ^ (2 * (k - a)) := by exact_mod_cast hn
    simpa only [← pow_mul, Nat.mul_comm (k - a) 2] using hnR
  have hp : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - a) * (2 : ℝ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : a ≤ k)]
  rw [hp, div_mul_cancel_right₀ (by positivity : (2 : ℝ) ^ a ≠ 0)]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr hkR) hs

/-- The manuscript's choice `h = floor(k/4)` gives an explicit constant:
any uniform adjacent-pair constant `A` yields `(4*A + 4)/sqrt(k)`. -/
theorem deficiency_le_of_pair_bound (A : ℝ) (hA : 1 ≤ A)
    (hpair : ∀ h : ℕ, 1 ≤ h →
      Binary.survival advance (fun q => q = absorbed) h ⟨0, 1⟩ ≤
        A * Real.sqrt ((1 + Real.log 2) / h))
    (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ 1 - dyadicProportion k ∧
      1 - dyadicProportion k ≤ (4 * A + 4) / Real.sqrt k := by
  have hunit := dyadicProportion_mem_unit k
  refine ⟨by linarith, ?_⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hspos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkR
  by_cases hlarge : 8 ≤ k
  · let h := k / 4
    have hh : 1 ≤ h := by dsimp [h]; omega
    have hh4 : 4 * h ≤ k := by dsimp [h]; omega
    have hh8 : k ≤ 8 * h := by dsimp [h]; omega
    have hhR : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    have hh8R : (k : ℝ) ≤ 8 * (h : ℝ) := by exact_mod_cast hh8
    have hlog : Real.log 2 ≤ 1 := by
      have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hb
      exact hb
    have hratio : (1 + Real.log 2) / (h : ℝ) ≤ 16 / (k : ℝ) := by
      apply (div_le_div_iff₀ hhR hkR).mpr
      nlinarith
    have hroot : Real.sqrt ((1 + Real.log 2) / (h : ℝ)) ≤ 4 / Real.sqrt k := by
      calc
        _ ≤ Real.sqrt (16 / (k : ℝ)) := Real.sqrt_le_sqrt hratio
        _ = 4 / Real.sqrt k := by rw [Real.sqrt_div (by norm_num)]; norm_num
    have hsurv := (hpair h hh).trans (mul_le_mul_of_nonneg_left hroot (by linarith))
    have he1 := pow_ratio_le_inv_sqrt k (2 * h) hk (by omega)
    have he2 := pow_ratio_le_inv_sqrt k h hk (by omega)
    have he3 := pow_ratio_le_inv_sqrt k 1 hk (by omega)
    norm_num only [pow_one] at he3
    have hbound := deficiency_le_horizon k h (by omega)
    calc
      1 - dyadicProportion k ≤
          A * (4 / Real.sqrt k) + 1 / Real.sqrt k +
            1 / Real.sqrt k + 1 / Real.sqrt k := by linarith
      _ ≤ (4 * A + 4) / Real.sqrt k := by
        have : 0 ≤ 1 / Real.sqrt k := by positivity
        field_simp
        nlinarith
  · have hk7 : (k : ℝ) ≤ 7 := by exact_mod_cast (show k ≤ 7 by omega)
    have hs : Real.sqrt k ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hc : Real.sqrt k ≤ 4 * A + 4 := by linarith
    exact (show 1 - dyadicProportion k ≤ 1 by linarith).trans
      ((one_le_div hspos).mpr hc)

/-- Manuscript Theorem 3.1: a uniform square-root deficiency bound for every
positive dyadic exponent; no analytic hypothesis remains. -/
theorem deficiency_bound : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    0 ≤ 1 - dyadicProportion k ∧ 1 - dyadicProportion k ≤ C / Real.sqrt k := by
  obtain ⟨A, hA, hpair⟩ := square_root_binary_tail
  refine ⟨4 * A + 4, by linarith, ?_⟩
  apply deficiency_le_of_pair_bound A hA
  intro h hh
  convert hpair 1 h hh using 1; norm_num

/-- The `O(k^(-1/2))` conclusion in its standard Mathlib asymptotic form. -/
theorem deficiency_isBigO :
    Asymptotics.IsBigO atTop (fun k : ℕ => 1 - dyadicProportion k)
      (fun k : ℕ => (k : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C, hC, hb⟩ := deficiency_bound
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  obtain ⟨hl, hu⟩ := hb k hk
  rw [Real.norm_eq_abs, abs_of_nonneg hl, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
    Real.rpow_neg (Nat.cast_nonneg k), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  exact hu

/-- The density-one corollary also follows directly from the quantitative bound. -/
theorem dyadicProportion_tendsto_one : Tendsto dyadicProportion atTop (𝓝 1) := by
  obtain ⟨C, _, hb⟩ := deficiency_bound
  have hz : Tendsto (fun k : ℕ => C / Real.sqrt k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hd : Tendsto (fun k : ℕ => 1 - dyadicProportion k) atTop (𝓝 0) :=
    squeeze_zero' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      exact (hb k hk).1) (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      exact (hb k hk).2) hz
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hd

end
end Collatz.GaoDensityOneQuantitative
