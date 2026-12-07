import Langlands.FareyOpenDescent
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Pure-Integer Sorted-Height Envelope & Conditional `r ≤ 81` / `r ≤ 91` Open-Circuit & Cycle Exclusion

This module brings the elementary run-height envelope of `results/run-height-envelope.md`
into Lean 4 using **pure `ℕ` / `ℚ` algebra**, our in-tree Rhin bound
(`Collatz.RhinExplicit.linFormHyp_rhin10_unitLcm_all_positive`), and the 256-bit dyadic
power-of-3 certifier from `Langlands.FareyOpenDescent` — with **zero `Real.log`**,
**zero real convexity**, **zero Laurent import**, **zero Barina/Rozier–Terracol axioms**,
**zero `sorry`**, and **zero `native_decide`**:

1. **Pure-`ℕ` Cyclic-to-Sorted Growth Preservation (`sorted_cyclic_pow_growth`):**
   If `y : Fin r → ℕ` satisfies the cyclic growth bound `y((j+1) % r)^q ≤ y(j)^p` (`q ≤ p`),
   then its sorted order statistics `z = y ∘ Tuple.sort y` satisfy `z(i+1)^q ≤ z(i)^p` for all
   `i + 1 < r`.
2. **Pure-`ℕ` Order-Statistic Height Floor (`sorted_height_floor`):**
   Combining `2^R ≤ ∏ z_i` with `z(i+1)^200 ≤ z(i)^317` yields `2^t ≤ z_m` whenever
   `t * sortedWeight r_max m ≤ R * 200^(r_max - m - 1)` (monotone in `1 ≤ r ≤ r_max`).
3. **Pure-`ℚ` Two-Term Rational Mass Obstruction (`exclude_envelope_interval`):**
   Combines `open_circuit_refined_partial_arch`, the Bernoulli product bound
   `1 - ∑ 1/z_i ≤ ∏ (1 - 1/z_i)`, `farey_normalized_gap`, and the 256-bit dyadic
   certifier to exclude any `R ∈ [A, B]` from a single kernel-checked integer inequality.
4. **Headline Conditional Theorems (explicit verified-head hypothesis, zero axioms):**
   - `first_descent_le_81_above_floor` & `conditional_first_descent_le_81`: For EVERY odd
     `n > 28 * 10^18` (and hence for all odd `n > 1` under the explicit Rozier–Terracol
     finite-CST head hypothesis), strict partial-drop `FIRST` descent holds for ALL
     `1 ≤ r ≤ 81` (`R < 2^66` via in-tree Rhin, 4 Farey intervals).
   - `first_descent_le_91_above_floor`, `conditional_no_le_91_circuit_cycle_syracuse`,
     and `conditional_no_le_91_circuit_cycle_collatz`: For EVERY odd `n > 2^71` (and hence
     for all positive odd Syracuse cycles under an explicit Barina convergence hypothesis
     `≤ 2^71`), strict partial-drop `FIRST` descent and nonunit cycle exclusion hold for
     ALL `1 ≤ r ≤ 91` (`R < 2^72` via in-tree Rhin, 4 Farey intervals).
5. **Exact Sharpness Controls (`envelope_sharpness_82_control`, `envelope_sharpness_92_control`):**
   Certifies why the elementary relaxed height + Farey gap inequalities stop at `81`
   (for `X = 2.8 * 10^19`) and `91` (for `X = 2^71`).
-/

namespace Langlands
namespace ConditionalRunEnvelope

open Langlands.SyracuseClockExcess
open Langlands.TwoTorusCircuit
open Langlands.OpenCircuitDescent
open Langlands.FareyOpenDescent

/-! ## Section 1: Pure-`ℕ` Fast Tower Exponent, Cyclic-to-Sorted Growth, & Order-Statistic Floor -/

/-- `3^200 < 2^317` certified by `dyadicPow3Hi 20 200`. -/
private theorem dyadic_3_200_lt_2_317 :
    (dyadicPow3Hi 20 200).2 + 1 = 317 ∧ (dyadicPow3Hi 20 200).1 < 2 * dyadicOne := by
  decide

theorem pow_three_200_le_pow_two_317 : 3 ^ 200 ≤ 2 ^ 317 :=
  (pow3_lt_pow2_and_gap_of_dyadic (fuel := 20) (by norm_num) dyadic_3_200_lt_2_317).1.le

/-- Structurally recursive geometric tower sum equal to `towerExp p q r`, fast under kernel `decide`. -/
def towerExpFast (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => p ^ r + q * towerExpFast p q r

theorem towerExp_eq_fast (p q r : ℕ) : towerExp p q r = towerExpFast p q r := by
  induction r with
  | zero => simp [towerExp, towerExpFast]
  | succ r ih =>
    unfold towerExp at ih ⊢
    rw [Finset.sum_range_succ, towerExpFast, ← ih]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hmul :
        q * ∑ j ∈ Finset.range r, p ^ j * q ^ (r - 1 - j) =
        ∑ j ∈ Finset.range r, p ^ j * q ^ (r - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hexp : r - j = (r - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hmul, add_comm]

/-- Weight `W(r, m) = m * 200^(r - m - 1) + towerExpFast 317 200 (r - m)` for order statistic `m < r`. -/
def sortedWeight (r m : ℕ) : ℕ :=
  m * 200 ^ (r - m - 1) + towerExpFast 317 200 (r - m)

/-- **Pure-`ℕ` Cyclic-to-Sorted Growth Preservation:**
If `y : Fin r → ℕ` has `1 ≤ y j` and obeys `y((j+1) % r)^q ≤ y(j)^p` cyclically (`q ≤ p`),
then its sorted order statistics `z = y ∘ Tuple.sort y` obey `z(i+1)^q ≤ z(i)^p`. -/
theorem sorted_cyclic_pow_growth {r p q : ℕ} (hr : 1 ≤ r) (hqp : q ≤ p)
    (y : Fin r → ℕ) (hy1 : ∀ j, 1 ≤ y j)
    (hcyc : ∀ j : Fin r, (y ⟨(j.1 + 1) % r, Nat.mod_lt _ hr⟩) ^ q ≤ (y j) ^ p) :
    ∀ (i : Fin r) (hi : i.1 + 1 < r),
      (y (Tuple.sort y ⟨i.1 + 1, hi⟩)) ^ q ≤ (y (Tuple.sort y i)) ^ p := by
  intro i hi
  let z : Fin r → ℕ := y ∘ Tuple.sort y
  have hmono : Monotone z := Tuple.monotone_sort y
  change (z ⟨i.1 + 1, hi⟩) ^ q ≤ (z i) ^ p
  have hle_i : z i ≤ z ⟨i.1 + 1, hi⟩ := hmono (Fin.mk_le_mk.mpr (Nat.le_succ i.1))
  rcases Nat.eq_or_lt_of_le hle_i with heq | hlt
  · rw [← heq]
    exact Nat.pow_le_pow_right (hy1 _) hqp
  · let jLo : Fin r := Tuple.sort y i
    let jHi : Fin r := Tuple.sort y ⟨i.1 + 1, hi⟩
    let w : ℕ → Fin r := fun k => ⟨(jLo.1 + k) % r, Nat.mod_lt _ hr⟩
    have hw0 : y (w 0) ≤ z i := by
      have : w 0 = jLo := Fin.ext (by simp [w, Nat.mod_eq_of_lt jLo.2])
      rw [this]; exact le_rfl
    let steps : ℕ := (jHi.1 + r - jLo.1) % r
    have hwEnd : z i < y (w steps) := by
      have hend : w steps = jHi := by
        apply Fin.ext
        dsimp only [w, steps]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : jLo.1 + (jHi.1 + r - jLo.1) = jHi.1 + r := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt jHi.2]
      rw [hend]; exact hlt
    have hgen : ∀ k : ℕ, z i < y (w k) → ∃ t < k, y (w t) ≤ z i ∧ z i < y (w (t + 1)) := by
      intro k
      induction k with
      | zero => intro h0; omega
      | succ k ih =>
        intro hk
        by_cases hprev : y (w k) ≤ z i
        · exact ⟨k, Nat.lt_succ_self k, hprev, hk⟩
        · obtain ⟨t, ht, h1, h2⟩ := ih (by omega)
          exact ⟨t, Nat.lt_trans ht (Nat.lt_succ_self k), h1, h2⟩
    obtain ⟨t, _, hle_u, hgt_v⟩ := hgen steps hwEnd
    let u : Fin r := w t
    let v : Fin r := w (t + 1)
    have hv_eq : v = ⟨(u.1 + 1) % r, Nat.mod_lt _ hr⟩ := by
      apply Fin.ext
      dsimp only [u, v, w]
      rw [Nat.add_mod ((jLo.1 + t) % r) 1 r, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    let idx : Fin r := (Tuple.sort y).symm v
    have hz_idx : z idx = y v := by simp [z, idx]
    have hgt_yv : z i < y v := hgt_v
    have hidx_gt : i < idx := by
      by_contra hle
      have h1 : z idx ≤ z i := hmono (le_of_not_gt hle)
      rw [hz_idx] at h1
      omega
    have hidx_ge : (⟨i.1 + 1, hi⟩ : Fin r) ≤ idx := Fin.mk_le_mk.mpr hidx_gt
    have hc'_le_v : z ⟨i.1 + 1, hi⟩ ≤ y v := by
      rw [← hz_idx]; exact hmono hidx_ge
    calc
      (z ⟨i.1 + 1, hi⟩) ^ q
          ≤ (y v) ^ q := Nat.pow_le_pow_left hc'_le_v q
      _ = (y ⟨(u.1 + 1) % r, Nat.mod_lt _ hr⟩) ^ q := by rw [hv_eq]
      _ ≤ (y u) ^ p := hcyc u
      _ ≤ (z i) ^ p := Nat.pow_le_pow_left hle_u p

/-- Iterated growth along a sorted sequence: if `z(i+1)^q ≤ z(i)^p` for all `i + 1 < r`,
then `z(m + k)^(q^k) ≤ z(m)^(p^k)` whenever `m + k < r`. -/
theorem sorted_iter_pow_growth {r p q : ℕ} (z : Fin r → ℕ)
    (hstep : ∀ (i : Fin r) (hi : i.1 + 1 < r), (z ⟨i.1 + 1, hi⟩) ^ q ≤ (z i) ^ p) :
    ∀ (m k : ℕ) (hmk : m + k < r),
      (z ⟨m + k, hmk⟩) ^ (q ^ k) ≤ (z ⟨m, by omega⟩) ^ (p ^ k) := by
  intro m k
  induction k with
  | zero => intro hmk; simp
  | succ k ih =>
    intro hmk
    have hprev : m + k < r := by omega
    have hs := hstep ⟨m + k, hprev⟩ (by simpa [Nat.add_assoc] using hmk)
    have hfin : (⟨m + (k + 1), hmk⟩ : Fin r) = ⟨m + k + 1, by omega⟩ := Fin.ext (Nat.add_assoc m k 1).symm
    rw [pow_succ, pow_succ, hfin]
    calc
      (z ⟨m + k + 1, by omega⟩) ^ (q ^ k * q)
          = ((z ⟨m + k + 1, by omega⟩) ^ q) ^ (q ^ k) := by rw [mul_comm, pow_mul]
      _ ≤ ((z ⟨m + k, hprev⟩) ^ p) ^ (q ^ k) := Nat.pow_le_pow_left hs (q ^ k)
      _ = ((z ⟨m + k, hprev⟩) ^ (q ^ k)) ^ p := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ ((z ⟨m, by omega⟩) ^ (p ^ k)) ^ p := Nat.pow_le_pow_left (ih hprev) p
      _ = (z ⟨m, by omega⟩) ^ (p ^ k * p) := by rw [← pow_mul]

/-- Monotonicity of `towerExp p q r` scaled by `q^(r_max - r)`:
`towerExp p q r * q^(r_max - r) ≤ towerExp p q r_max`. -/
theorem towerExp_mul_pow_le {p q r r_max : ℕ} (_hr1 : 1 ≤ r) (hr : r ≤ r_max) :
    towerExp p q r * q ^ (r_max - r) ≤ towerExp p q r_max := by
  unfold towerExp
  rw [Finset.sum_mul]
  have hcongr :
      ∑ j ∈ Finset.range r, p ^ j * q ^ (r - 1 - j) * q ^ (r_max - r) =
      ∑ j ∈ Finset.range r, p ^ j * q ^ (r_max - 1 - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [mul_assoc, ← pow_add, show r - 1 - j + (r_max - r) = r_max - 1 - j by omega]
  rw [hcongr]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hr)

/-- Monotonicity of `sortedWeight r m` scaled by `200^(r_max - r)` when `m < r ≤ r_max`. -/
theorem sortedWeight_mul_pow_le {r r_max m : ℕ} (hm : m < r) (hr : r ≤ r_max) :
    sortedWeight r m * 200 ^ (r_max - r) ≤ sortedWeight r_max m := by
  unfold sortedWeight
  rw [← towerExp_eq_fast, ← towerExp_eq_fast, Nat.add_mul]
  have h1 : m * 200 ^ (r - m - 1) * 200 ^ (r_max - r) = m * 200 ^ (r_max - m - 1) := by
    rw [mul_assoc, ← pow_add, show r - m - 1 + (r_max - r) = r_max - m - 1 by omega]
  have h2 : towerExp 317 200 (r - m) * 200 ^ (r_max - r) ≤ towerExp 317 200 (r_max - m) := by
    have heq : (r_max - m) - (r - m) = r_max - r := by omega
    rw [← heq]
    exact towerExp_mul_pow_le (by omega) (by omega)
  omega

/-- **Pure-`ℕ` Order-Statistic Height Floor (`2^t ≤ z_m`):**
If `z : Fin r → ℕ` is monotone, satisfies `z(i+1)^200 ≤ z(i)^317`, and `2^R ≤ ∏ z_i`,
then for any `m < r ≤ r_max` and `t : ℕ` with `t * sortedWeight r_max m ≤ R * 200^(r_max - m - 1)`,
we have `2^t ≤ z m`. -/
theorem sorted_height_floor {r r_max m R t : ℕ} (hr : r ≤ r_max) (hm : m < r)
    (z : Fin r → ℕ) (hmono : Monotone z)
    (hstep : ∀ (i : Fin r) (hi : i.1 + 1 < r), (z ⟨i.1 + 1, hi⟩) ^ 200 ≤ (z i) ^ 317)
    (hprod : 2 ^ R ≤ ∏ i : Fin r, z i)
    (hcond : t * sortedWeight r_max m ≤ R * 200 ^ (r_max - m - 1)) :
    2 ^ t ≤ z ⟨m, hm⟩ := by
  set d := r - m - 1
  have hcond_r : t * sortedWeight r m ≤ R * 200 ^ d := by
    have hmul : (t * sortedWeight r m) * 200 ^ (r_max - r) ≤
        (R * 200 ^ d) * 200 ^ (r_max - r) := by
      calc (t * sortedWeight r m) * 200 ^ (r_max - r)
          = t * (sortedWeight r m * 200 ^ (r_max - r)) := by ring
        _ ≤ t * sortedWeight r_max m := Nat.mul_le_mul_left t (sortedWeight_mul_pow_le hm hr)
        _ ≤ R * 200 ^ (r_max - m - 1) := hcond
        _ = (R * 200 ^ d) * 200 ^ (r_max - r) := by
              rw [mul_assoc, ← pow_add, show d + (r_max - r) = r_max - m - 1 by omega]
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hprod_ub : (∏ i : Fin r, z i) ^ (200 ^ d) ≤ (z ⟨m, hm⟩) ^ sortedWeight r m := by
    rw [← Finset.prod_pow]
    let low : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => i.1 < m)
    let high : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => m ≤ i.1)
    have hunion : low ∪ high = Finset.univ := by
      ext i
      simp only [low, high, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge i.1 m)
    have hdisj : Disjoint low high := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [low, high, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [← hunion, Finset.prod_union hdisj]
    have hlow_card : low.card = m := by
      have hbij : low.card = (Finset.range m).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi; simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro a _ b _ hab; exact Fin.ext hab
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨⟨k, by omega⟩, by simp [low, hk], rfl⟩
      simpa using hbij
    have hlow_ub : ∏ i ∈ low, (z i) ^ (200 ^ d) ≤ (z ⟨m, hm⟩) ^ (m * 200 ^ d) := by
      calc ∏ i ∈ low, (z i) ^ (200 ^ d)
          ≤ ∏ _i ∈ low, (z ⟨m, hm⟩) ^ (200 ^ d) := by
              apply Finset.prod_le_prod'
              intro i hi
              simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Nat.pow_le_pow_left (hmono (Fin.mk_le_mk.mpr hi.le)) _
        _ = ((z ⟨m, hm⟩) ^ (200 ^ d)) ^ low.card := Finset.prod_const _
        _ = (z ⟨m, hm⟩) ^ (m * 200 ^ d) := by rw [hlow_card, ← pow_mul, mul_comm]
    have hhigh_ub : ∏ i ∈ high, (z i) ^ (200 ^ d) ≤ (z ⟨m, hm⟩) ^ towerExp 317 200 (r - m) := by
      have hsum_eq :
          ∏ i ∈ high, (z i) ^ (200 ^ d) =
          ∏ k : Fin (r - m), (z ⟨m + k.1, by have := k.2; omega⟩) ^ (200 ^ d) := by
        refine Finset.prod_bij (fun i hi => ⟨i.1 - m, by
          simp only [high, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have := i.2; omega⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro a ha b hb hab
          simp only [high, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hval : a.1 - m = b.1 - m := congrArg Fin.val hab
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨m + k.1, by have := k.2; omega⟩, ?_, Fin.ext (by simp)⟩
          simp only [high, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.le_add_right m k.1
        · intro i hi
          simp only [high, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          congr 2; exact Fin.ext (by simp; omega)
      rw [hsum_eq]
      have hsum_fin : towerExp 317 200 (r - m) =
          ∑ k : Fin (r - m), 317 ^ k.1 * 200 ^ (r - m - 1 - k.1) := by
        unfold towerExp
        rw [Fin.sum_univ_eq_sum_range (fun j => 317 ^ j * 200 ^ (r - m - 1 - j)) (r - m)]
      rw [hsum_fin, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod'
      intro k _
      have hk := k.2
      have hd_split : 200 ^ d = 200 ^ k.1 * 200 ^ (d - k.1) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hiter := sorted_iter_pow_growth z hstep m k.1 (by omega)
      calc (z ⟨m + k.1, by omega⟩) ^ (200 ^ d)
          = ((z ⟨m + k.1, by omega⟩) ^ (200 ^ k.1)) ^ (200 ^ (d - k.1)) := by rw [hd_split, pow_mul]
        _ ≤ ((z ⟨m, hm⟩) ^ (317 ^ k.1)) ^ (200 ^ (d - k.1)) := Nat.pow_le_pow_left hiter _
        _ = (z ⟨m, hm⟩) ^ (317 ^ k.1 * 200 ^ (r - m - 1 - k.1)) := by rw [← pow_mul]
    unfold sortedWeight
    rw [← towerExp_eq_fast, pow_add]
    exact Nat.mul_le_mul hlow_ub hhigh_ub
  have hW_pos : 0 < sortedWeight r m := by
    unfold sortedWeight
    rw [← towerExp_eq_fast]
    unfold towerExp
    have h0 : 0 ∈ Finset.range (r - m) := Finset.mem_range.mpr (by omega)
    have hterm : 0 < 317 ^ 0 * 200 ^ (r - m - 1 - 0) := by positivity
    have hle := Finset.single_le_sum (f := fun j => 317 ^ j * 200 ^ (r - m - 1 - j))
      (fun _ _ => Nat.zero_le _) h0
    omega
  have hpow_le : (2 ^ t) ^ sortedWeight r m ≤ (z ⟨m, hm⟩) ^ sortedWeight r m := by
    calc (2 ^ t) ^ sortedWeight r m
        = 2 ^ (t * sortedWeight r m) := by rw [← pow_mul]
      _ ≤ 2 ^ (R * 200 ^ d) := Nat.pow_le_pow_right (by norm_num) hcond_r
      _ = (2 ^ R) ^ (200 ^ d) := by rw [pow_mul]
      _ ≤ (∏ i : Fin r, z i) ^ (200 ^ d) := Nat.pow_le_pow_left hprod _
      _ ≤ (z ⟨m, hm⟩) ^ sortedWeight r m := hprod_ub
  by_contra hlt
  have hstrict : z ⟨m, hm⟩ < 2 ^ t := by omega
  have hpow_lt := Nat.pow_lt_pow_left hstrict hW_pos.ne'
  omega

/-! ## Section 2: Pure-`ℚ` Bernoulli Product Bound & Two-Term Interval Exclusion -/

/-- Pure-`ℚ` Bernoulli product inequality: for `0 ≤ f i ≤ 1`,
`1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i)`. -/
theorem bernoulli_prod_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs0
    have h1a : 0 ≤ 1 - f a := by linarith
    have hmul : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left hih h1a
    nlinarith

/-- From `open_circuit_refined_partial_arch` + `bernoulli_prod_sub`:
if `z = (fun j => circuitNext^[j] n + 1) ∘ sort`, and `X0 ≤ z_i` for all `i` and `X1 ≤ z_i`
for all `i ≥ m`, then `(2^S' - 3^R) * (X0 * X1) < 2^S' * (m * X1 + (r_max - m) * X0)`. -/
theorem open_circuit_two_term_mass_bound {n r r_max e m X0 X1 : ℕ}
    (hn : Odd n) (hr1 : 1 ≤ r) (hr : r ≤ r_max) (hm : m ≤ r_max)
    (he : e ≤ circuitDrop n r)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n)
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e))
    (hX0_pos : 0 < X0) (hX1_pos : 0 < X1)
    (hfloor0 : ∀ i : Fin r, X0 ≤ (fun j : Fin r => circuitNext^[j.1] n + 1)
        (Tuple.sort (fun j : Fin r => circuitNext^[j.1] n + 1) i))
    (hfloor1 : ∀ i : Fin r, m ≤ i.1 → X1 ≤ (fun j : Fin r => circuitNext^[j.1] n + 1)
        (Tuple.sort (fun j : Fin r => circuitNext^[j.1] n + 1) i)) :
    (2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r) * (X0 * X1) <
      2 ^ (circuitClock n r - e) * (m * X1 + (r_max - m) * X0) := by
  let y : Fin r → ℕ := fun j => circuitNext^[j.1] n + 1
  let σ := Tuple.sort y
  let z : Fin r → ℕ := y ∘ σ
  have href := open_circuit_refined_partial_arch hn hr1 he hend
  have hprod_y : (∏ j : Fin r, y j) = ∏ j ∈ Finset.range r, (circuitNext^[j] n + 1) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => circuitNext^[j] n + 1) r]
  have hprod_ym1 : (∏ j : Fin r, (y j - 1)) = ∏ j ∈ Finset.range r, circuitNext^[j] n := by
    have hfun : (fun j : Fin r => y j - 1) = fun j : Fin r => circuitNext^[j.1] n := by
      ext j; simp [y]
    rw [hfun, Fin.prod_univ_eq_prod_range (fun j => circuitNext^[j] n) r]
  have hprod_z : ∏ i : Fin r, z i = ∏ j : Fin r, y j := Equiv.prod_comp σ y
  have hprod_zm1 : ∏ i : Fin r, (z i - 1) = ∏ j : Fin r, (y j - 1) :=
    Equiv.prod_comp σ (fun j => y j - 1)
  have href_z : 2 ^ (circuitClock n r - e) * ∏ i : Fin r, (z i - 1) <
      3 ^ circuitRise n r * ∏ i : Fin r, z i := by
    rw [hprod_zm1, hprod_z, hprod_ym1, hprod_y]
    exact href
  have hz_ge2 : ∀ i : Fin r, 2 ≤ z i := by
    intro i
    have hodd := odd_circuitNext_iter hn (σ i).1
    have : 1 ≤ circuitNext^[(σ i).1] n := by obtain ⟨t, ht⟩ := hodd; omega
    change 2 ≤ circuitNext^[(σ i).1] n + 1
    omega
  have hprod_rat_lt :
      ∏ i : Fin r, (1 - (1 : ℚ) / (z i : ℚ)) <
      (3 ^ circuitRise n r : ℚ) / (2 ^ (circuitClock n r - e) : ℚ) := by
    have hterm : ∀ i : Fin r, 1 - (1 : ℚ) / (z i : ℚ) = ((z i - 1 : ℕ) : ℚ) / (z i : ℚ) := by
      intro i
      have hzi : (0 : ℚ) < (z i : ℚ) := by exact_mod_cast (show 0 < z i by have := hz_ge2 i; omega)
      have hsub : ((z i - 1 : ℕ) : ℚ) = (z i : ℚ) - 1 := by
        rw [Nat.cast_sub (by have := hz_ge2 i; omega)]; simp
      rw [hsub]
      field_simp [hzi.ne']
    simp_rw [hterm, Finset.prod_div_distrib]
    have hPz_pos : (0 : ℚ) < ∏ i : Fin r, (z i : ℚ) := by
      apply Finset.prod_pos
      intro i _
      exact_mod_cast (show 0 < z i by have := hz_ge2 i; omega)
    have h2S_pos : (0 : ℚ) < (2 ^ (circuitClock n r - e) : ℚ) := by positivity
    rw [div_lt_div_iff₀ hPz_pos h2S_pos]
    have hcast :
        (2 ^ (circuitClock n r - e) : ℚ) * (∏ i : Fin r, ((z i - 1 : ℕ) : ℚ)) <
        (3 ^ circuitRise n r : ℚ) * (∏ i : Fin r, (z i : ℚ)) := by
      rw [← Nat.cast_prod, ← Nat.cast_prod]
      exact_mod_cast href_z
    linarith
  have hbern : 1 - ∑ i : Fin r, (1 : ℚ) / (z i : ℚ) ≤ ∏ i : Fin r, (1 - (1 : ℚ) / (z i : ℚ)) := by
    apply bernoulli_prod_sub
    · intro i _; positivity
    · intro i _
      have h1 : (1 : ℚ) ≤ (z i : ℚ) := by exact_mod_cast (show 1 ≤ z i by have := hz_ge2 i; omega)
      exact div_le_one_of_le₀ h1 (by linarith)
  have hgap_lt_sum :
      ((2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r : ℕ) : ℚ) /
        (2 ^ (circuitClock n r - e) : ℚ) <
      ∑ i : Fin r, (1 : ℚ) / (z i : ℚ) := by
    have h2S_pos : (0 : ℚ) < (2 ^ (circuitClock n r - e) : ℚ) := by positivity
    have hlhs :
        ((2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r : ℕ) : ℚ) /
          (2 ^ (circuitClock n r - e) : ℚ) =
        1 - (3 ^ circuitRise n r : ℚ) / (2 ^ (circuitClock n r - e) : ℚ) := by
      rw [Nat.cast_sub hc.le]
      push_cast
      field_simp [h2S_pos.ne']
    rw [hlhs]
    linarith
  have hsum_ub :
      ∑ i : Fin r, (1 : ℚ) / (z i : ℚ) ≤
      (m : ℚ) / (X0 : ℚ) + ((r_max - m : ℕ) : ℚ) / (X1 : ℚ) := by
    let low : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => i.1 < m)
    let high : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => m ≤ i.1)
    have hunion : low ∪ high = Finset.univ := by
      ext i
      simp only [low, high, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge i.1 m)
    have hdisj : Disjoint low high := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [low, high, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [← hunion, Finset.sum_union hdisj]
    have hlow_card : low.card ≤ m := by
      have hinj : low.card ≤ (Finset.range m).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin r => i.1) ?_ ?_
        · intro i hi
          simp only [low, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi)
        · intro a _ b _ hab; exact Fin.ext hab
      simpa using hinj
    have hhigh_card : high.card ≤ r_max - m := by
      have hinj : high.card ≤ (Finset.range (r_max - m)).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin r => i.1 - m) ?_ ?_
        · intro i hi
          simp only [high, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; have := i.2; omega))
        · intro a ha b hb hab
          simp only [high, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          dsimp only at hab
          exact Fin.ext (by omega)
      simpa using hinj
    have hX0Q : (0 : ℚ) < (X0 : ℚ) := by exact_mod_cast hX0_pos
    have hX1Q : (0 : ℚ) < (X1 : ℚ) := by exact_mod_cast hX1_pos
    have hlow_sum : ∑ i ∈ low, (1 : ℚ) / (z i : ℚ) ≤ (m : ℚ) / (X0 : ℚ) := by
      calc ∑ i ∈ low, (1 : ℚ) / (z i : ℚ)
          ≤ ∑ _i ∈ low, (1 : ℚ) / (X0 : ℚ) := by
              apply Finset.sum_le_sum
              intro i _
              exact one_div_le_one_div_of_le hX0Q (by exact_mod_cast hfloor0 i)
        _ = (low.card : ℚ) * ((1 : ℚ) / (X0 : ℚ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℚ) * ((1 : ℚ) / (X0 : ℚ)) := by
              apply mul_le_mul_of_nonneg_right (by exact_mod_cast hlow_card) (by positivity)
        _ = (m : ℚ) / (X0 : ℚ) := by ring
    have hhigh_sum : ∑ i ∈ high, (1 : ℚ) / (z i : ℚ) ≤ ((r_max - m : ℕ) : ℚ) / (X1 : ℚ) := by
      calc ∑ i ∈ high, (1 : ℚ) / (z i : ℚ)
          ≤ ∑ _i ∈ high, (1 : ℚ) / (X1 : ℚ) := by
              apply Finset.sum_le_sum
              intro i hi
              simp only [high, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact one_div_le_one_div_of_le hX1Q (by exact_mod_cast hfloor1 i hi)
        _ = (high.card : ℚ) * ((1 : ℚ) / (X1 : ℚ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((r_max - m : ℕ) : ℚ) * ((1 : ℚ) / (X1 : ℚ)) := by
              apply mul_le_mul_of_nonneg_right (by exact_mod_cast hhigh_card) (by positivity)
        _ = ((r_max - m : ℕ) : ℚ) / (X1 : ℚ) := by ring
    linarith
  have hcomb :
      ((2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r : ℕ) : ℚ) /
        (2 ^ (circuitClock n r - e) : ℚ) <
      (m : ℚ) / (X0 : ℚ) + ((r_max - m : ℕ) : ℚ) / (X1 : ℚ) := lt_of_lt_of_le hgap_lt_sum hsum_ub
  have hX0Q : (0 : ℚ) < (X0 : ℚ) := by exact_mod_cast hX0_pos
  have hX1Q : (0 : ℚ) < (X1 : ℚ) := by exact_mod_cast hX1_pos
  have h2SQ : (0 : ℚ) < (2 ^ (circuitClock n r - e) : ℚ) := by positivity
  have hclear :
      ((2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r : ℕ) : ℚ) * ((X0 : ℚ) * (X1 : ℚ)) <
      (2 ^ (circuitClock n r - e) : ℚ) *
        ((m : ℚ) * (X1 : ℚ) + ((r_max - m : ℕ) : ℚ) * (X0 : ℚ)) := by
    have hmul := mul_lt_mul_of_pos_right hcomb (mul_pos h2SQ (mul_pos hX0Q hX1Q))
    have hlhs_eq :
        ((2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r : ℕ) : ℚ) /
          (2 ^ (circuitClock n r - e) : ℚ) *
          ((2 ^ (circuitClock n r - e) : ℚ) * ((X0 : ℚ) * (X1 : ℚ))) =
        ((2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r : ℕ) : ℚ) * ((X0 : ℚ) * (X1 : ℚ)) := by
      field_simp [h2SQ.ne']
    have hrhs_eq :
        ((m : ℚ) / (X0 : ℚ) + ((r_max - m : ℕ) : ℚ) / (X1 : ℚ)) *
          ((2 ^ (circuitClock n r - e) : ℚ) * ((X0 : ℚ) * (X1 : ℚ))) =
        (2 ^ (circuitClock n r - e) : ℚ) *
          ((m : ℚ) * (X1 : ℚ) + ((r_max - m : ℕ) : ℚ) * (X0 : ℚ)) := by
      field_simp [hX0Q.ne', hX1Q.ne']
    linarith
  exact_mod_cast hclear

set_option exponentiation.threshold 512 in
/-- **Master Pure-`ℕ` Envelope Interval Killer:**
Excludes ANY non-descending partial-drop `FIRST` failure with `1 ≤ r ≤ r_max`, `n > X`,
and `circuitRise n r ∈ [A, B]` from a single Farey bracket `(pL/qL, pU/qU)` and two-term
floor `(m, t0, t1)` verified by pure `ℕ` `decide`! -/
theorem exclude_envelope_interval {fuel n r r_max e X A B pL qL pU qU m t0 t1 : ℕ}
    (hn : Odd n) (hr1 : 1 ≤ r) (hr : r ≤ r_max) (hm : m ≤ r_max)
    (he : e ≤ circuitDrop n r)
    (hmid : ∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[j] n)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n)
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e))
    (hnX : X < n) (hX_pos : 0 < X)
    (hRA : A ≤ circuitRise n r) (hRB : circuitRise n r ≤ B)
    (hdet : pU * qL = pL * qU + 1)
    (hsum : B < qL + qU)
    (hqL : qL < 2 ^ fuel) (hqU : qU < 2 ^ fuel)
    (hLchk : pL ≤ (dyadicPow3Lo fuel qL).2 ∧ dyadicOne < (dyadicPow3Lo fuel qL).1)
    (hUchk : (dyadicPow3Hi fuel qU).2 + 1 = pU ∧ (dyadicPow3Hi fuel qU).1 < 2 * dyadicOne)
    (ht0 : t0 = 0 ∨ t0 * sortedWeight r_max 0 ≤ A * 200 ^ (r_max - 1))
    (ht1 : t1 = 0 ∨ m = r_max ∨ t1 * sortedWeight r_max m ≤ A * 200 ^ (r_max - m - 1))
    (hmass : (2 * dyadicOne) * (m * max X (2 ^ t1) + (r_max - m) * max X (2 ^ t0)) ≤
      (2 * dyadicOne - (dyadicPow3Hi fuel qU).1) * (max X (2 ^ t0) * max X (2 ^ t1))) :
    False := by
  let y : Fin r → ℕ := fun j => circuitNext^[j.1] n + 1
  let σ := Tuple.sort y
  let z : Fin r → ℕ := y ∘ σ
  have hmono : Monotone z := Tuple.monotone_sort y
  have hy_ge_X : ∀ j : Fin r, X ≤ y j := by
    intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have : y j = n + 1 := by simp [y, hj0]
      omega
    · have := hmid j.1 (Finset.mem_Icc.mpr ⟨hjpos, by omega⟩)
      dsimp only [y]; omega
  have hy_ge_y0 : ∀ j : Fin r, y ⟨0, hr1⟩ ≤ y j := by
    intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have : j = ⟨0, hr1⟩ := Fin.ext hj0; rw [this]
    · have := hmid j.1 (Finset.mem_Icc.mpr ⟨hjpos, by omega⟩)
      dsimp only [y]; simp; omega
  have hcyc : ∀ j : Fin r, (y ⟨(j.1 + 1) % r, Nat.mod_lt _ hr1⟩) ^ 200 ≤ (y j) ^ 317 := by
    intro j
    by_cases hlast : j.1 + 1 < r
    · have hmod : (j.1 + 1) % r = j.1 + 1 := Nat.mod_eq_of_lt hlast
      have hy_next : y ⟨(j.1 + 1) % r, Nat.mod_lt _ hr1⟩ = circuitNext (circuitNext^[j.1] n) + 1 := by
        dsimp only [y]; rw [hmod, Function.iterate_succ_apply']
      rw [hy_next]
      dsimp only [y]
      exact circuitNext_pow_le (odd_circuitNext_iter hn j.1) (by decide : 200 ≤ 317) pow_three_200_le_pow_two_317
    · have hmod : (j.1 + 1) % r = 0 := by
        have : j.1 + 1 = r := by omega
        rw [this, Nat.mod_self]
      have hy_wrap : y ⟨(j.1 + 1) % r, Nat.mod_lt _ hr1⟩ = y ⟨0, hr1⟩ := by
        congr 1; exact Fin.ext hmod
      rw [hy_wrap]
      have hyj1 : 1 ≤ y j := le_trans hX_pos (hy_ge_X j)
      have hsplit : (200 : ℕ) + 117 = 317 := rfl
      have h2 : (y j) ^ 200 ≤ (y j) ^ 317 := by
        rw [← hsplit, pow_add]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hyj1)
      exact Nat.le_trans (Nat.pow_le_pow_left (hy_ge_y0 j) 200) h2
  have hstep : ∀ (i : Fin r) (hi : i.1 + 1 < r), (z ⟨i.1 + 1, hi⟩) ^ 200 ≤ (z i) ^ 317 :=
    sorted_cyclic_pow_growth hr1 (by decide : 200 ≤ 317) y
    (fun j => le_trans hX_pos (hy_ge_X j)) hcyc
  have hprod_R : 2 ^ circuitRise n r ≤ ∏ i : Fin r, z i := by
    have h1 : ∏ i : Fin r, z i = ∏ j ∈ Finset.range r, (circuitNext^[j] n + 1) := by
      have hc1 : ∏ i : Fin r, z i = ∏ j : Fin r, y j := Equiv.prod_comp σ y
      rw [hc1, Fin.prod_univ_eq_prod_range (fun j => circuitNext^[j] n + 1) r]
    rw [h1]
    unfold circuitRise
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod'
    intro j _
    obtain ⟨_, ha, hbot⟩ := circuitParam_spec (odd_circuitNext_iter hn j)
    nlinarith
  have hfloor0 : ∀ i : Fin r, max X (2 ^ t0) ≤ z i := by
    intro i
    apply max_le (hy_ge_X (σ i))
    rcases ht0 with rfl | ht0_cond
    · have := hy_ge_X (σ i); simp; omega
    · have hz0 : 2 ^ t0 ≤ z ⟨0, hr1⟩ :=
        sorted_height_floor hr hr1 z hmono hstep hprod_R
          (ht0_cond.trans (Nat.mul_le_mul_right _ hRA))
      exact hz0.trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hfloor1 : ∀ i : Fin r, m ≤ i.1 → max X (2 ^ t1) ≤ z i := by
    intro i him
    apply max_le (hy_ge_X (σ i))
    rcases ht1 with rfl | rfl | ht1_cond
    · have := hy_ge_X (σ i); simp; omega
    · omega
    · have hm_lt : m < r := by omega
      have hzm : 2 ^ t1 ≤ z ⟨m, hm_lt⟩ :=
        sorted_height_floor hr hm_lt z hmono hstep hprod_R
          (ht1_cond.trans (Nat.mul_le_mul_right _ hRA))
      exact hzm.trans (hmono (Fin.mk_le_mk.mpr him))
  set X0 := max X (2 ^ t0)
  set X1 := max X (2 ^ t1)
  have hX0_pos : 0 < X0 := lt_of_lt_of_le hX_pos (le_max_left _ _)
  have hX1_pos : 0 < X1 := lt_of_lt_of_le hX_pos (le_max_left _ _)
  have hmass_lt := open_circuit_two_term_mass_bound hn hr1 hr hm he hend hc
    hX0_pos hX1_pos hfloor0 hfloor1
  have hL := pow2_lt_pow3_of_dyadic hqL hLchk
  obtain ⟨hU, hgap⟩ := pow3_lt_pow2_and_gap_of_dyadic hqU hUchk
  have hK1 : 1 ≤ circuitRise n r :=
    le_trans (circuitRiseStep_pos hn) (circuitRiseStep_le_circuitRise hr1)
  have hfarey := farey_normalized_gap hdet hL hU hK1 hRB hsum hc
  have hcontra :
      (2 * dyadicOne - (dyadicPow3Hi fuel qU).1) * (X0 * X1) *
        (2 ^ pU * 2 ^ (circuitClock n r - e)) <
      (2 * dyadicOne - (dyadicPow3Hi fuel qU).1) * (X0 * X1) *
        (2 ^ pU * 2 ^ (circuitClock n r - e)) := by
    calc
      (2 * dyadicOne - (dyadicPow3Hi fuel qU).1) * (X0 * X1) *
          (2 ^ pU * 2 ^ (circuitClock n r - e))
          = ((2 * dyadicOne - (dyadicPow3Hi fuel qU).1) * 2 ^ pU) *
              (2 ^ (circuitClock n r - e) * (X0 * X1)) := by ring
      _ ≤ ((2 * dyadicOne) * (2 ^ pU - 3 ^ qU)) *
              (2 ^ (circuitClock n r - e) * (X0 * X1)) :=
            Nat.mul_le_mul_right _ hgap
      _ = (2 * dyadicOne) * ((2 ^ pU - 3 ^ qU) * 2 ^ (circuitClock n r - e)) * (X0 * X1) := by ring
      _ ≤ (2 * dyadicOne) * (2 ^ pU * (2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r)) *
              (X0 * X1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfarey)
      _ = (2 * dyadicOne) * 2 ^ pU *
              ((2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r) * (X0 * X1)) := by ring
      _ < (2 * dyadicOne) * 2 ^ pU *
              (2 ^ (circuitClock n r - e) * (m * X1 + (r_max - m) * X0)) :=
            Nat.mul_lt_mul_of_pos_left hmass_lt (by unfold dyadicOne dyadicShift; positivity)
      _ = ((2 * dyadicOne) * (m * X1 + (r_max - m) * X0)) *
              (2 ^ pU * 2 ^ (circuitClock n r - e)) := by ring
      _ ≤ ((2 * dyadicOne - (dyadicPow3Hi fuel qU).1) * (X0 * X1)) *
              (2 ^ pU * 2 ^ (circuitClock n r - e)) :=
            Nat.mul_le_mul_right _ hmass
  exact lt_irrefl _ hcontra

/-! ## Section 3: Dyadic Rhin Cutoffs for `r ≤ 81` (`R < 2^66`) and `r ≤ 91` (`R < 2^72`) -/

/-- General dyadic Rhin cutoff for `1 ≤ r ≤ r_max ≤ 128` using `(317, 200)` tower. -/
theorem open_circuit_dyadic_rhin_cap {n r r_max e j0 : ℕ}
    (hn : Odd n) (hr1 : 1 ≤ r) (hr : r ≤ r_max) (hr128 : r_max ≤ 128)
    (he : e ≤ circuitDrop n r)
    (hmid : ∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[j] n)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n)
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e))
    (hbase : towerExpFast 317 200 r_max * (831 + 10 * (j0 + 1)) ≤ 200 ^ (r_max - 1) * 2 ^ j0)
    (hstep_dom : 10 * towerExpFast 317 200 r_max ≤ 200 ^ (r_max - 1) * 2 ^ j0) :
    circuitRise n r < 2 ^ j0 := by
  rw [← towerExp_eq_fast] at hbase hstep_dom
  have hind : ∀ j : ℕ, j0 ≤ j →
      towerExp 317 200 r_max * (831 + 10 * (j + 1)) ≤ 200 ^ (r_max - 1) * 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hbase
    | succ k hk ih =>
      have h2k : 2 ^ j0 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hdom_k : 10 * towerExp 317 200 r_max ≤ 200 ^ (r_max - 1) * 2 ^ k :=
        hstep_dom.trans (Nat.mul_le_mul_left _ h2k)
      rw [pow_succ']
      have hsplit : towerExp 317 200 r_max * (831 + 10 * (k + 1 + 1)) =
          towerExp 317 200 r_max * (831 + 10 * (k + 1)) + 10 * towerExp 317 200 r_max := by ring
      rw [hsplit]
      have hdouble : 200 ^ (r_max - 1) * (2 * 2 ^ k) =
          200 ^ (r_max - 1) * 2 ^ k + 200 ^ (r_max - 1) * 2 ^ k := by ring
      rw [hdouble]
      exact Nat.add_le_add ih hdom_k
  by_contra hge
  push Not at hge
  set K := circuitRise n r
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hge
  let j := Nat.log 2 K
  have hj_le : 2 ^ j ≤ K := Nat.pow_log_le_self 2 hKpos.ne'
  have hj_lt : K < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K
  have hj0 : j0 ≤ j := by
    by_contra hlt
    have hle : j + 1 ≤ j0 := by omega
    have hpow := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hle
    omega
  have hrhin := open_circuit_partial_drop_rhin_upper hn hr1 he hmid hend hc
  have hpow_eq : 2 ^ 7 * 2 ^ 824 * (2 ^ (j + 1)) ^ 10 = 2 ^ (831 + 10 * (j + 1)) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  have hr_le_27 : r ≤ 2 ^ 7 := le_trans (hr.trans hr128) (by decide)
  have hn_lt_pow : n + 1 < 2 ^ (831 + 10 * (j + 1)) := by
    calc n + 1 < r * 2 ^ 824 * K ^ 10 := hrhin
      _ ≤ 2 ^ 7 * 2 ^ 824 * K ^ 10 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr_le_27)
      _ ≤ 2 ^ 7 * 2 ^ 824 * (2 ^ (j + 1)) ^ 10 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj_lt.le 10)
      _ = 2 ^ (831 + 10 * (j + 1)) := hpow_eq
  have htower_r := open_circuit_general_tower hn hr1 (by decide : 200 ≤ 317)
    pow_three_200_le_pow_two_317
  have htower_rmax : 2 ^ (200 ^ (r_max - 1) * K) ≤ (n + 1) ^ towerExp 317 200 r_max := by
    have hq_split : 200 ^ (r_max - 1) = 200 ^ (r - 1) * 200 ^ (r_max - r) := by
      rw [← pow_add, show r - 1 + (r_max - r) = r_max - 1 by omega]
    have hE_le := towerExp_mul_pow_le (p := 317) (q := 200) hr1 hr
    calc 2 ^ (200 ^ (r_max - 1) * K)
        = (2 ^ (200 ^ (r - 1) * K)) ^ (200 ^ (r_max - r)) := by
            rw [← pow_mul, mul_right_comm, ← hq_split]
      _ ≤ ((n + 1) ^ towerExp 317 200 r) ^ (200 ^ (r_max - r)) := Nat.pow_le_pow_left htower_r _
      _ = (n + 1) ^ (towerExp 317 200 r * 200 ^ (r_max - r)) := by rw [← pow_mul]
      _ ≤ (n + 1) ^ towerExp 317 200 r_max := Nat.pow_le_pow_right (Nat.succ_pos n) hE_le
  have hE_pos : 0 < towerExp 317 200 r_max := by
    unfold towerExp
    have h0 : 0 ∈ Finset.range r_max := Finset.mem_range.mpr (by omega)
    have hterm : 0 < 317 ^ 0 * 200 ^ (r_max - 1 - 0) := by positivity
    have hle := Finset.single_le_sum (f := fun j => 317 ^ j * 200 ^ (r_max - 1 - j))
      (fun _ _ => Nat.zero_le _) h0
    omega
  have hcontra : 2 ^ (200 ^ (r_max - 1) * 2 ^ j) <
      2 ^ (towerExp 317 200 r_max * (831 + 10 * (j + 1))) := by
    calc 2 ^ (200 ^ (r_max - 1) * 2 ^ j)
        ≤ 2 ^ (200 ^ (r_max - 1) * K) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hj_le)
      _ ≤ (n + 1) ^ towerExp 317 200 r_max := htower_rmax
      _ < (2 ^ (831 + 10 * (j + 1))) ^ towerExp 317 200 r_max :=
            Nat.pow_lt_pow_left hn_lt_pow hE_pos.ne'
      _ = 2 ^ (towerExp 317 200 r_max * (831 + 10 * (j + 1))) := by rw [← pow_mul, mul_comm]
  have hexp_lt := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hcontra
  have hdy := hind j hj0
  omega

/-! ## Section 4: Verified Certificates & Conditional `r ≤ 81` (`X = 2.8 · 10^19`) -/

section Certificates
set_option maxRecDepth 2048

private theorem rhin_81_base :
    towerExpFast 317 200 81 * (831 + 10 * (66 + 1)) ≤ 200 ^ 80 * 2 ^ 66 := by decide

private theorem rhin_81_dom :
    10 * towerExpFast 317 200 81 ≤ 200 ^ 80 * 2 ^ 66 := by decide

-- Interval 81.0: [1, 130441933147714939]
private theorem iv81_0_L :
    9881527843552324 ≤ (dyadicPow3Lo 75 6234549927241963).2 ∧
    dyadicOne < (dyadicPow3Lo 75 6234549927241963).1 := by decide
private theorem iv81_0_U :
    (dyadicPow3Hi 75 124207383220472977).2 + 1 = 196864044717151823 ∧
    (dyadicPow3Hi 75 124207383220472977).1 < 2 * dyadicOne := by decide
private theorem iv81_0_mass :
    (2 * dyadicOne) * (81 * max (28 * 10 ^ 18) (2 ^ 0) + (81 - 81) * max (28 * 10 ^ 18) (2 ^ 0)) ≤
    (2 * dyadicOne - (dyadicPow3Hi 75 124207383220472977).1) *
      (max (28 * 10 ^ 18) (2 ^ 0) * max (28 * 10 ^ 18) (2 ^ 0)) := by decide

-- Interval 81.1: [130441933147714940, 397560349370386782]
private theorem iv81_1_L :
    423372672964960618 ≤ (dyadicPow3Lo 75 267118416222671843).2 ∧
    dyadicOne < (dyadicPow3Lo 75 267118416222671843).1 := by decide
private theorem iv81_1_U :
    (dyadicPow3Hi 75 130441933147714940).2 + 1 = 206745572560704147 ∧
    (dyadicPow3Hi 75 130441933147714940).1 < 2 * dyadicOne := by decide
private theorem iv81_1_t1 :
    75 * sortedWeight 81 6 ≤ 130441933147714940 * 200 ^ (81 - 6 - 1) := by decide
private theorem iv81_1_mass :
    (2 * dyadicOne) * (6 * max (28 * 10 ^ 18) (2 ^ 75) + (81 - 6) * max (28 * 10 ^ 18) (2 ^ 0)) ≤
    (2 * dyadicOne - (dyadicPow3Hi 75 130441933147714940).1) *
      (max (28 * 10 ^ 18) (2 ^ 0) * max (28 * 10 ^ 18) (2 ^ 75)) := by decide

-- Interval 81.2: [397560349370386783, 4640282259296926455]
private theorem iv81_2_L :
    6724555128221608268 ≤ (dyadicPow3Lo 75 4242721909926539673).2 ∧
    dyadicOne < (dyadicPow3Lo 75 4242721909926539673).1 := by decide
private theorem iv81_2_U :
    (dyadicPow3Hi 75 397560349370386783).2 + 1 = 630118245525664765 ∧
    (dyadicPow3Hi 75 397560349370386783).1 < 2 * dyadicOne := by decide
private theorem iv81_2_t1 :
    92 * sortedWeight 81 4 ≤ 397560349370386783 * 200 ^ (81 - 4 - 1) := by decide
private theorem iv81_2_mass :
    (2 * dyadicOne) * (4 * max (28 * 10 ^ 18) (2 ^ 92) + (81 - 4) * max (28 * 10 ^ 18) (2 ^ 0)) ≤
    (2 * dyadicOne - (dyadicPow3Hi 75 397560349370386783).1) *
      (max (28 * 10 ^ 18) (2 ^ 0) * max (28 * 10 ^ 18) (2 ^ 92)) := by decide

-- Interval 81.3: [4640282259296926456, 2^66 - 1]
private theorem iv81_3_L :
    79641170620168673833 ≤ (dyadicPow3Lo 75 50247984153525417450).2 ∧
    dyadicOne < (dyadicPow3Lo 75 50247984153525417450).1 := by decide
private theorem iv81_3_U :
    (dyadicPow3Hi 75 27444133206411171953).2 + 1 = 43497921996957973433 ∧
    (dyadicPow3Hi 75 27444133206411171953).1 < 2 * dyadicOne := by decide
private theorem iv81_3_t1 :
    170 * sortedWeight 81 0 ≤ 4640282259296926456 * 200 ^ (81 - 0 - 1) := by decide
private theorem iv81_3_mass :
    (2 * dyadicOne) * (0 * max (28 * 10 ^ 18) (2 ^ 170) + (81 - 0) * max (28 * 10 ^ 18) (2 ^ 0)) ≤
    (2 * dyadicOne - (dyadicPow3Hi 75 27444133206411171953).1) *
      (max (28 * 10 ^ 18) (2 ^ 0) * max (28 * 10 ^ 18) (2 ^ 170)) := by decide

/-- **Unconditional Above-Floor `FIRST` Strict Descent (`n > 2.8 · 10^19`, `1 ≤ r ≤ 81`):**
For EVERY odd `n > 28 * 10^18`, EVERY `1 ≤ r ≤ 81`, and EVERY contracting partial drop
`3^(K_r) < 2^(S_r - e)`, either an intermediate circuit bottom descends (`circuitNext^[j] n < n`)
or the partial-drop state itself descends (`2^e * circuitNext^[r] n < n`).
Zero axioms, zero Laurent import, zero `Real.log`. -/
theorem first_descent_le_81_above_floor {n r e : ℕ} (hn : Odd n) (hnX : 28 * 10 ^ 18 < n)
    (hr1 : 1 ≤ r) (hr81 : r ≤ 81)
    (he : e ≤ circuitDropStep (circuitNext^[r - 1] n))
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    (∃ j ∈ Finset.Icc 1 (r - 1), circuitNext^[j] n < n) ∨
      2 ^ e * circuitNext^[r] n < n := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hmid, hend⟩ := hnot
  have he_tot : e ≤ circuitDrop n r :=
    he.trans (Finset.single_le_sum (f := fun j => circuitDropStep (circuitNext^[j] n))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
  have hR_lt : circuitRise n r < 2 ^ 66 :=
    open_circuit_dyadic_rhin_cap hn hr1 hr81 (by norm_num) he_tot hmid hend hc
      rhin_81_base rhin_81_dom
  have hR_pos : 1 ≤ circuitRise n r :=
    le_trans (circuitRiseStep_pos hn) (circuitRiseStep_le_circuitRise hr1)
  by_cases h0 : circuitRise n r ≤ 130441933147714939
  · exact exclude_envelope_interval (fuel := 75) (r_max := 81) (X := 28 * 10 ^ 18)
      (A := 1) (B := 130441933147714939)
      (pL := 9881527843552324) (qL := 6234549927241963)
      (pU := 196864044717151823) (qU := 124207383220472977)
      (m := 81) (t0 := 0) (t1 := 0)
      hn hr1 hr81 le_rfl he_tot hmid hend hc hnX (by norm_num) hR_pos h0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      iv81_0_L iv81_0_U (Or.inl rfl) (Or.inl rfl) iv81_0_mass
  · by_cases h1 : circuitRise n r ≤ 397560349370386782
    · exact exclude_envelope_interval (fuel := 75) (r_max := 81) (X := 28 * 10 ^ 18)
        (A := 130441933147714940) (B := 397560349370386782)
        (pL := 423372672964960618) (qL := 267118416222671843)
        (pU := 206745572560704147) (qU := 130441933147714940)
        (m := 6) (t0 := 0) (t1 := 75)
        hn hr1 hr81 (by norm_num) he_tot hmid hend hc hnX (by norm_num) (by omega) h1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        iv81_1_L iv81_1_U (Or.inl rfl) (Or.inr (Or.inr iv81_1_t1)) iv81_1_mass
    · by_cases h2 : circuitRise n r ≤ 4640282259296926455
      · exact exclude_envelope_interval (fuel := 75) (r_max := 81) (X := 28 * 10 ^ 18)
          (A := 397560349370386783) (B := 4640282259296926455)
          (pL := 6724555128221608268) (qL := 4242721909926539673)
          (pU := 630118245525664765) (qU := 397560349370386783)
          (m := 4) (t0 := 0) (t1 := 92)
          hn hr1 hr81 (by norm_num) he_tot hmid hend hc hnX (by norm_num) (by omega) h2
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          iv81_2_L iv81_2_U (Or.inl rfl) (Or.inr (Or.inr iv81_2_t1)) iv81_2_mass
      · exact exclude_envelope_interval (fuel := 75) (r_max := 81) (X := 28 * 10 ^ 18)
          (A := 4640282259296926456) (B := 2 ^ 66 - 1)
          (pL := 79641170620168673833) (qL := 50247984153525417450)
          (pU := 43497921996957973433) (qU := 27444133206411171953)
          (m := 0) (t0 := 0) (t1 := 170)
          hn hr1 hr81 (by norm_num) he_tot hmid hend hc hnX (by norm_num) (by omega) (by omega)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          iv81_3_L iv81_3_U (Or.inl rfl) (Or.inr (Or.inr iv81_3_t1)) iv81_3_mass

/-- **Conditional All-Source `FIRST` Strict Descent (`1 ≤ r ≤ 81`):**
Given the explicit verified-head hypothesis through `2.8 · 10^19` (Rozier–Terracol range),
EVERY odd `n > 1` obeys strict partial-drop `FIRST` descent for ALL `1 ≤ r ≤ 81`. -/
theorem conditional_first_descent_le_81
    (hhead : ∀ {n r e : ℕ}, Odd n → 1 < n → n ≤ 28 * 10 ^ 18 → 1 ≤ r → r ≤ 81 →
      e ≤ circuitDropStep (circuitNext^[r - 1] n) →
      3 ^ circuitRise n r < 2 ^ (circuitClock n r - e) →
      (∃ j ∈ Finset.Icc 1 (r - 1), circuitNext^[j] n < n) ∨ 2 ^ e * circuitNext^[r] n < n)
    {n r e : ℕ} (hn : Odd n) (h1 : 1 < n) (hr1 : 1 ≤ r) (hr81 : r ≤ 81)
    (he : e ≤ circuitDropStep (circuitNext^[r - 1] n))
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    (∃ j ∈ Finset.Icc 1 (r - 1), circuitNext^[j] n < n) ∨
      2 ^ e * circuitNext^[r] n < n := by
  by_cases hle : n ≤ 28 * 10 ^ 18
  · exact hhead hn h1 hle hr1 hr81 he hc
  · exact first_descent_le_81_above_floor hn (by omega) hr1 hr81 he hc

/-! ## Section 5: Verified Certificates & Conditional `r ≤ 91` (`X = 2^71`) & Cycle Exclusion -/

private theorem rhin_91_base :
    towerExpFast 317 200 91 * (831 + 10 * (72 + 1)) ≤ 200 ^ 90 * 2 ^ 72 := by decide

private theorem rhin_91_dom :
    10 * towerExpFast 317 200 91 ≤ 200 ^ 90 * 2 ^ 72 := by decide

-- Interval 91.0: [1, 4640282259296926455] (reuses iv81_2_L and iv81_2_U!)
private theorem iv91_0_mass :
    (2 * dyadicOne) * (91 * max (2 ^ 71) (2 ^ 0) + (91 - 91) * max (2 ^ 71) (2 ^ 0)) ≤
    (2 * dyadicOne - (dyadicPow3Hi 75 397560349370386783).1) *
      (max (2 ^ 71) (2 ^ 0) * max (2 ^ 71) (2 ^ 0)) := by decide

-- Interval 91.1: [4640282259296926456, 77692117359936589402] (reuses iv81_3_L and iv81_3_U!)
private theorem iv91_1_t1 :
    107 * sortedWeight 91 9 ≤ 4640282259296926456 * 200 ^ (91 - 9 - 1) := by decide
private theorem iv91_1_mass :
    (2 * dyadicOne) * (9 * max (2 ^ 71) (2 ^ 107) + (91 - 9) * max (2 ^ 71) (2 ^ 0)) ≤
    (2 * dyadicOne - (dyadicPow3Hi 75 27444133206411171953).1) *
      (max (2 ^ 71) (2 ^ 0) * max (2 ^ 71) (2 ^ 107)) := by decide

-- Interval 91.2: [77692117359936589403, 205632218873398596255]
private theorem iv91_2_L :
    202780263237295321099 ≤ (dyadicPow3Lo 75 127940101513462006853).2 ∧
    dyadicOne < (dyadicPow3Lo 75 127940101513462006853).1 := by decide
private theorem iv91_2_U :
    (dyadicPow3Hi 75 77692117359936589403).2 + 1 = 123139092617126647266 ∧
    (dyadicPow3Hi 75 77692117359936589403).1 < 2 * dyadicOne := by decide
private theorem iv91_2_t1 :
    113 * sortedWeight 91 3 ≤ 77692117359936589403 * 200 ^ (91 - 3 - 1) := by decide
private theorem iv91_2_mass :
    (2 * dyadicOne) * (3 * max (2 ^ 71) (2 ^ 113) + (91 - 3) * max (2 ^ 71) (2 ^ 0)) ≤
    (2 * dyadicOne - (dyadicPow3Hi 75 77692117359936589403).1) *
      (max (2 ^ 71) (2 ^ 0) * max (2 ^ 71) (2 ^ 113)) := by decide

-- Interval 91.3: [205632218873398596256, 2^72 - 1]
private theorem iv91_3_L :
    7373006092034578625129 ≤ (dyadicPow3Lo 75 4651848916728231124485).2 ∧
    dyadicOne < (dyadicPow3Lo 75 4651848916728231124485).1 := by decide
private theorem iv91_3_U :
    (dyadicPow3Hi 75 205632218873398596256).2 + 1 = 325919355854421968365 ∧
    (dyadicPow3Hi 75 205632218873398596256).1 < 2 * dyadicOne := by decide
private theorem iv91_3_t0 :
    75 * sortedWeight 91 0 ≤ 205632218873398596256 * 200 ^ (91 - 1) := by decide
private theorem iv91_3_t1 :
    119 * sortedWeight 91 1 ≤ 205632218873398596256 * 200 ^ (91 - 1 - 1) := by decide
private theorem iv91_3_mass :
    (2 * dyadicOne) * (1 * max (2 ^ 71) (2 ^ 119) + (91 - 1) * max (2 ^ 71) (2 ^ 75)) ≤
    (2 * dyadicOne - (dyadicPow3Hi 75 205632218873398596256).1) *
      (max (2 ^ 71) (2 ^ 75) * max (2 ^ 71) (2 ^ 119)) := by decide

/-- **Unconditional Above-Floor `FIRST` Strict Descent (`n > 2^71`, `1 ≤ r ≤ 91`):**
For EVERY odd `n > 2^71`, EVERY `1 ≤ r ≤ 91`, and EVERY contracting partial drop
`3^(K_r) < 2^(S_r - e)`, either an intermediate circuit bottom descends or `2^e * n_r < n`.
Zero axioms, zero Laurent import, zero `Real.log`. -/
theorem first_descent_le_91_above_floor {n r e : ℕ} (hn : Odd n) (hnX : 2 ^ 71 < n)
    (hr1 : 1 ≤ r) (hr91 : r ≤ 91)
    (he : e ≤ circuitDropStep (circuitNext^[r - 1] n))
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    (∃ j ∈ Finset.Icc 1 (r - 1), circuitNext^[j] n < n) ∨
      2 ^ e * circuitNext^[r] n < n := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hmid, hend⟩ := hnot
  have he_tot : e ≤ circuitDrop n r :=
    he.trans (Finset.single_le_sum (f := fun j => circuitDropStep (circuitNext^[j] n))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
  have hR_lt : circuitRise n r < 2 ^ 72 :=
    open_circuit_dyadic_rhin_cap hn hr1 hr91 (by norm_num) he_tot hmid hend hc
      rhin_91_base rhin_91_dom
  have hR_pos : 1 ≤ circuitRise n r :=
    le_trans (circuitRiseStep_pos hn) (circuitRiseStep_le_circuitRise hr1)
  by_cases h0 : circuitRise n r ≤ 4640282259296926455
  · exact exclude_envelope_interval (fuel := 75) (r_max := 91) (X := 2 ^ 71)
      (A := 1) (B := 4640282259296926455)
      (pL := 6724555128221608268) (qL := 4242721909926539673)
      (pU := 630118245525664765) (qU := 397560349370386783)
      (m := 91) (t0 := 0) (t1 := 0)
      hn hr1 hr91 le_rfl he_tot hmid hend hc hnX (by positivity) hR_pos h0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      iv81_2_L iv81_2_U (Or.inl rfl) (Or.inl rfl) iv91_0_mass
  · by_cases h1 : circuitRise n r ≤ 77692117359936589402
    · exact exclude_envelope_interval (fuel := 75) (r_max := 91) (X := 2 ^ 71)
        (A := 4640282259296926456) (B := 77692117359936589402)
        (pL := 79641170620168673833) (qL := 50247984153525417450)
        (pU := 43497921996957973433) (qU := 27444133206411171953)
        (m := 9) (t0 := 0) (t1 := 107)
        hn hr1 hr91 (by norm_num) he_tot hmid hend hc hnX (by positivity) (by omega) h1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        iv81_3_L iv81_3_U (Or.inl rfl) (Or.inr (Or.inr iv91_1_t1)) iv91_1_mass
    · by_cases h2 : circuitRise n r ≤ 205632218873398596255
      · exact exclude_envelope_interval (fuel := 75) (r_max := 91) (X := 2 ^ 71)
          (A := 77692117359936589403) (B := 205632218873398596255)
          (pL := 202780263237295321099) (qL := 127940101513462006853)
          (pU := 123139092617126647266) (qU := 77692117359936589403)
          (m := 3) (t0 := 0) (t1 := 113)
          hn hr1 hr91 (by norm_num) he_tot hmid hend hc hnX (by positivity) (by omega) h2
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          iv91_2_L iv91_2_U (Or.inl rfl) (Or.inr (Or.inr iv91_2_t1)) iv91_2_mass
      · exact exclude_envelope_interval (fuel := 75) (r_max := 91) (X := 2 ^ 71)
          (A := 205632218873398596256) (B := 2 ^ 72 - 1)
          (pL := 7373006092034578625129) (qL := 4651848916728231124485)
          (pU := 325919355854421968365) (qU := 205632218873398596256)
          (m := 1) (t0 := 75) (t1 := 119)
          hn hr1 hr91 (by norm_num) he_tot hmid hend hc hnX (by positivity) (by omega) (by omega)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          iv91_3_L iv91_3_U (Or.inr iv91_3_t0) (Or.inr (Or.inr iv91_3_t1)) iv91_3_mass

/-- **Conditional 91-Circuit Cycle Exclusion on literal `syracuseStep`:**
Assuming ONLY Barina's convergence range (`∀ odd 1 < m ≤ 2^71, ∃ t, syracuseStep^[t] m < m`),
EVERY positive odd Syracuse cycle with `1 ≤ r ≤ 91` steps of `v₂ ≥ 2` is `{1}`. -/
theorem conditional_no_le_91_circuit_cycle_syracuse
    (hbarina : ∀ {m : ℕ}, Odd m → 1 < m → m ≤ 2 ^ 71 → ∃ t : ℕ, syracuseStep^[t] m < m)
    {n K r : ℕ} (hn : Odd n)
    (hper : syracuseStep^[K] n = n)
    (hr1 : 1 ≤ r) (hr91 : r ≤ 91)
    (hcnt : syracuseGeTwoCount n K = r) :
    n = 1 ∧ K = r := by
  refine no_r_circuit_cycle_of_open_descent hn hper hr1 hcnt ?_
  intro m hm h1 hmin hc
  by_cases hle : m ≤ 2 ^ 71
  · obtain ⟨t, ht⟩ := hbarina hm h1 hle
    have := hmin t
    omega
  · rcases first_descent_le_91_above_floor hm (by omega) hr1 hr91 (Nat.zero_le _)
      (by simpa using hc) with ⟨j, hj, hlt⟩ | hlt
    · rw [Finset.mem_Icc] at hj
      exact ⟨j, Finset.mem_Icc.mpr ⟨hj.1, by omega⟩, hlt⟩
    · exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩, by simpa using hlt⟩

/-- **Conditional 91-Circuit Cycle Exclusion on literal `Collatz.step`:**
Assuming ONLY Barina's `2^71` convergence range as an explicit hypothesis (zero axioms!),
EVERY positive odd Syracuse cycle with `1 ≤ r ≤ 91` steps of `v₂ ≥ 2` is the literal
Collatz cycle `1 → 4 → 2 → 1`. -/
theorem conditional_no_le_91_circuit_cycle_collatz
    (hbarina : ∀ {m : ℕ}, Odd m → 1 < m → m ≤ 2 ^ 71 → ∃ t : ℕ, syracuseStep^[t] m < m)
    {n K r : ℕ} (hn : Odd n)
    (hper : syracuseStep^[K] n = n)
    (hr1 : 1 ≤ r) (hr91 : r ≤ 91)
    (hcnt : syracuseGeTwoCount n K = r) :
    n = 1 ∧ Collatz.step^[3] n = n := by
  obtain ⟨rfl, _⟩ := conditional_no_le_91_circuit_cycle_syracuse hbarina hn hper hr1 hr91 hcnt
  exact ⟨rfl, by decide⟩

/-! ## Section 6: Exact Sharpness Controls at `r = 82` (`2.8 · 10^19`) and `r = 92` (`2^71`) -/

/-- Certifies `(2^p - 3^q) * denom < num * 2^p` cleanly for arbitrary symbolic `(p, q)`
using `dyadicPow3Lo`, avoiding kernel evaluation of `2^p` on huge exponents. -/
theorem sharpness_gap_from_dyadic {fuel p q denom num : ℕ} (hq : q < 2 ^ fuel)
    (hcheck : (dyadicPow3Lo fuel q).2 + 1 = p ∧ (dyadicPow3Lo fuel q).1 < 2 * dyadicOne)
    (hpayoff : (2 * dyadicOne - (dyadicPow3Lo fuel q).1) * denom < num * (2 * dyadicOne)) :
    (2 ^ p - 3 ^ q) * denom < num * 2 ^ p := by
  have hspec := dyadicPow3Lo_spec hq
  have h2p : 2 ^ p = 2 * 2 ^ (dyadicPow3Lo fuel q).2 := by rw [← hcheck.1, pow_succ']
  have h3ge : (dyadicPow3Lo fuel q).1 * 2 ^ p ≤ 3 ^ q * (2 * dyadicOne) := by
    calc (dyadicPow3Lo fuel q).1 * 2 ^ p
        = (dyadicPow3Lo fuel q).1 * (2 * 2 ^ (dyadicPow3Lo fuel q).2) := by rw [h2p]
      _ = 2 * ((dyadicPow3Lo fuel q).1 * 2 ^ (dyadicPow3Lo fuel q).2) := by ring
      _ ≤ 2 * (3 ^ q * dyadicOne) := Nat.mul_le_mul_left 2 hspec
      _ = 3 ^ q * (2 * dyadicOne) := by ring
  have hgap : (2 * dyadicOne) * (2 ^ p - 3 ^ q) ≤ (2 * dyadicOne - (dyadicPow3Lo fuel q).1) * 2 ^ p := by
    by_cases hlt : 3 ^ q ≤ 2 ^ p
    · zify [hcheck.2.le, hlt]
      have h3geZ : ((dyadicPow3Lo fuel q).1 : ℤ) * (2 ^ p : ℤ) ≤ (3 ^ q : ℤ) * (2 * dyadicOne : ℤ) := by
        exact_mod_cast h3ge
      linarith
    · have hzero : 2 ^ p - 3 ^ q = 0 := by omega
      rw [hzero, mul_zero]
      exact Nat.zero_le _
  have h2p_pos : 0 < 2 ^ p := Nat.pow_pos (by norm_num)
  have hmul :
      (2 * dyadicOne) * ((2 ^ p - 3 ^ q) * denom) < (2 * dyadicOne) * (num * 2 ^ p) := by
    calc (2 * dyadicOne) * ((2 ^ p - 3 ^ q) * denom)
        = ((2 * dyadicOne) * (2 ^ p - 3 ^ q)) * denom := by ring
      _ ≤ ((2 * dyadicOne - (dyadicPow3Lo fuel q).1) * 2 ^ p) * denom :=
            Nat.mul_le_mul_right denom hgap
      _ = ((2 * dyadicOne - (dyadicPow3Lo fuel q).1) * denom) * 2 ^ p := by ring
      _ < (num * (2 * dyadicOne)) * 2 ^ p := Nat.mul_lt_mul_of_pos_right hpayoff h2p_pos
      _ = (2 * dyadicOne) * (num * 2 ^ p) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sharp_82_floor : 2 ^ 323 < (28 * 10 ^ 18 + 2) ^ 5 := by
  have h1 : 2 ^ 200 * 2 ^ 123 < (28 * 10 ^ 18 + 2) ^ 5 := by decide
  have hsum : 200 + 123 = 323 := rfl
  rw [← hsum, pow_add]
  exact h1

private theorem sharp_82_gap_lo :
    (dyadicPow3Lo 75 397560349370386783).2 + 1 = 630118245525664765 ∧
    (dyadicPow3Lo 75 397560349370386783).1 < 2 * dyadicOne := by decide

private theorem sharp_82_payoff :
    (2 * dyadicOne - (dyadicPow3Lo 75 397560349370386783).1) * (28 * 10 ^ 18 + 2) <
      5 * (2 * dyadicOne) := by decide

private theorem sharp_82_capacity :
    397560349370386783 * 5 * 665 ^ 77 <
      323 * (4 * 665 ^ 77 + towerExpFast 1054 665 78) := by decide

/-- **Sharpness Control at `r = 82` (`X = 2.8 · 10^19`):**
For `(K, R) = (630118245525664765, 397560349370386783)` and `n = 28 * 10^18 + 1`
(so `2^323 < (n + 1)^5`), a relaxed 82-run height list with `5` entries at floor `323/5`
followed by 77 geometric steps at rate `1054/665 < log₂ 3` has total capacity strictly
exceeding `R` while its 5 floor terms alone strictly exceed the normalized gap `1 - 3^R / 2^K`.
Thus `r = 81` is the exact maximum for the elementary relaxed envelope at `2.8 · 10^19`. -/
theorem envelope_sharpness_82_control :
    2 ^ 323 < (28 * 10 ^ 18 + 2) ^ 5 ∧
    397560349370386783 * 5 * 665 ^ 77 < 323 * (4 * 665 ^ 77 + towerExpFast 1054 665 78) ∧
    (2 ^ 630118245525664765 - 3 ^ 397560349370386783) * (28 * 10 ^ 18 + 2) <
      5 * 2 ^ 630118245525664765 :=
  ⟨sharp_82_floor, sharp_82_capacity,
    sharpness_gap_from_dyadic (fuel := 75) (by norm_num) sharp_82_gap_lo sharp_82_payoff⟩

private theorem sharp_92_gap_lo :
    (dyadicPow3Lo 75 205632218873398596256).2 + 1 = 325919355854421968365 ∧
    (dyadicPow3Lo 75 205632218873398596256).1 < 2 * dyadicOne := by decide

private theorem sharp_92_payoff :
    (2 * dyadicOne - (dyadicPow3Lo 75 205632218873398596256).1) * (2 ^ 71 + 2) <
      1 * (2 * dyadicOne) := by decide

private theorem sharp_92_capacity :
    205632218873398596256 * 665 ^ 91 < 71 * towerExpFast 1054 665 92 := by decide

/-- **Sharpness Control at `r = 92` (`X = 2^71`):**
For `(K, R) = (325919355854421968365, 205632218873398596256)` and `n = 2^71 + 1`,
a single entry at floor `71` followed by 91 geometric steps at rate `1054/665 < log₂ 3`
exceeds capacity `R` while `1 / (2^71 + 2)` strictly exceeds `1 - 3^R / 2^K`.
Thus `r = 91` is the exact maximum for the elementary relaxed envelope at `2^71`. -/
theorem envelope_sharpness_92_control :
    205632218873398596256 * 665 ^ 91 < 71 * towerExpFast 1054 665 92 ∧
    (2 ^ 325919355854421968365 - 3 ^ 205632218873398596256) * (2 ^ 71 + 2) <
      1 * 2 ^ 325919355854421968365 :=
  ⟨sharp_92_capacity,
    sharpness_gap_from_dyadic (fuel := 75) (by norm_num) sharp_92_gap_lo sharp_92_payoff⟩

end Certificates

end ConditionalRunEnvelope
end Langlands
