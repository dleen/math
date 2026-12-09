import Langlands.FareyOpenDescent

/-!
# Unconditional Partial-Drop `FIRST` Strict Descent and Cycle Exclusion for `r ≤ 12`

Extends `Langlands.FareyOpenDescent` (Paper 12, Theorem 2(2)) from `r ≤ 5` to **every `1 ≤ r ≤ 12`**,
using only in-tree Rhin (`Langlands.FareyOpenDescent`), the `(8, 5)` rise tower (`D = 5^11 = 48,828,125`,
`W = (8^12 - 5^12)/3 = 22,825,112,037`), three unimodular Farey brackets reducing to `3 ≤ n ≤ 20,493`,
an algebraic elimination of all `n ≡ 1 (mod 4)`, and a pure-kernel chunked `decide` census (zero
`native_decide`, zero `sorry`, standard axioms only) over the remaining `5,123` starts `n = 4m + 3 ≤ 20,491`.

## Headline Theorems
- `open_twelveCircuit_n_lt_20496`: every non-descending contracting partial-drop prefix with `1 ≤ r ≤ 12`
  forces `n + 1 < 20,496` (`n ≤ 20,493`).
- `open_circuit_first_descent_le_twelve`: unconditional partial-drop `FIRST` strict descent for all odd
  `n > 1` and all `1 ≤ r ≤ 12`.
- `open_circuit_strict_descent_le_twelve`: unconditional full-bottom open-circuit strict descent for `1 ≤ r ≤ 12`.
- `no_le_twelve_circuit_cycle_syracuse` / `no_le_twelve_circuit_cycle_collatz`: unconditional nonunit
  positive Collatz/Syracuse cycle exclusion for every `1 ≤ r ≤ 12` odd runs (zero Barina import).
-/

namespace Langlands
namespace FareyOpenDescent12

open Langlands.OpenCircuitDescent
open Langlands.SyracuseClockExcess
open Langlands.FareyOpenDescent

/-! ## Section 1: `(8, 5)` Rise Tower and Rhin Initial Bound `K < 2^19` for `r ≤ 12` -/

/-- Exact `(8, 5)` tower exponent for `r = 12`: `(8^12 - 5^12) / 3 = 22,825,112,037`. -/
def twelveTowerExp : ℕ := 22825112037

/-- Exact `(8, 5)` rise denominator for `r = 12`: `5^11 = 48,828,125`. -/
def twelveTowerDen : ℕ := 48828125

theorem open_twelveCircuit_tower {n r : ℕ} (hn : Odd n) (hr1 : 1 ≤ r) (hr12 : r ≤ 12) :
    2 ^ (twelveTowerDen * circuitRise n r) ≤ (n + 1) ^ twelveTowerExp := by
  have hgen := open_circuit_general_tower (p := 8) (q := 5) hn hr1 (by norm_num) (by norm_num)
  have h5_mul : 5 ^ (12 - r) * 5 ^ (r - 1) = twelveTowerDen := by
    rw [← pow_add, show 12 - r + (r - 1) = 11 by omega]
    unfold twelveTowerDen; norm_num
  have hpow := Nat.pow_le_pow_left hgen (5 ^ (12 - r))
  rw [← pow_mul, ← pow_mul, mul_comm (5 ^ (r - 1) * circuitRise n r), ← mul_assoc, h5_mul] at hpow
  have hexp_le : towerExp 8 5 r * 5 ^ (12 - r) ≤ twelveTowerExp := by
    unfold towerExp twelveTowerExp
    interval_cases r <;> decide
  have hn1 : 1 ≤ n + 1 := by omega
  exact hpow.trans (Nat.pow_le_pow_right hn1 hexp_le)

private theorem dyadic_rhin_twelve_ineq (j : ℕ) (hj : 19 ≤ j) :
    twelveTowerExp * (828 + 10 * (j + 1)) ≤ twelveTowerDen * 2 ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => unfold twelveTowerExp twelveTowerDen; norm_num
  | succ d ih =>
    have hpow : 2 ^ (19 + (d + 1)) = 2 * 2 ^ (19 + d) := by rw [← Nat.add_assoc, pow_succ']
    have hge : 10 * twelveTowerExp ≤ twelveTowerDen * 2 ^ (19 + d) := by
      have h19 : 2 ^ 19 ≤ 2 ^ (19 + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hbase : 10 * twelveTowerExp ≤ twelveTowerDen * 2 ^ 19 := by
        unfold twelveTowerExp twelveTowerDen; norm_num
      exact hbase.trans (Nat.mul_le_mul_left twelveTowerDen h19)
    rw [hpow]
    have hstep : twelveTowerExp * (828 + 10 * (19 + (d + 1) + 1)) =
        twelveTowerExp * (828 + 10 * (19 + d + 1)) + 10 * twelveTowerExp := by ring
    have hmul2 : twelveTowerDen * (2 * 2 ^ (19 + d)) =
        twelveTowerDen * 2 ^ (19 + d) + twelveTowerDen * 2 ^ (19 + d) := by ring
    rw [hstep, hmul2]
    omega

/-- **In-Tree Rhin Initial Bound for `r ≤ 12`:**
Every non-descending contracting partial-drop prefix with `1 ≤ r ≤ 12` has `circuitRise n r < 524,288` (`2^19`). -/
theorem open_twelveCircuit_K_lt_524288 {n r e : ℕ} (hn : Odd n) (hr1 : 1 ≤ r) (hr12 : r ≤ 12)
    (he : e ≤ circuitDrop n r)
    (hmid : ∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[j] n)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n)
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    circuitRise n r < 524288 := by
  by_contra hge
  push Not at hge
  set K := circuitRise n r
  have hKpos : 0 < K := by omega
  let j := Nat.log 2 K
  have hj_le : 2 ^ j ≤ K := Nat.pow_log_le_self 2 hKpos.ne'
  have hj_lt : K < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K
  have hj19 : 19 ≤ j := by
    by_contra hlt
    have : j + 1 ≤ 19 := by omega
    have hpow : 2 ^ (j + 1) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) this
    norm_num at hpow
    omega
  have hrhin := open_circuit_partial_drop_rhin_upper hn hr1 he hmid hend hc
  have hpow_eq : 2 ^ 4 * 2 ^ 824 * (2 ^ (j + 1)) ^ 10 = 2 ^ (828 + 10 * (j + 1)) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hn_lt_pow : n + 1 < 2 ^ (828 + 10 * (j + 1)) := by
    calc n + 1 < r * 2 ^ 824 * K ^ 10 := hrhin
      _ ≤ 12 * 2 ^ 824 * K ^ 10 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr12)
      _ ≤ 2 ^ 4 * 2 ^ 824 * (2 ^ (j + 1)) ^ 10 := by
            have hKpow : K ^ 10 ≤ (2 ^ (j + 1)) ^ 10 := Nat.pow_le_pow_left hj_lt.le 10
            have h12 : 12 ≤ 2 ^ 4 := by norm_num
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h12) hKpow
      _ = 2 ^ (828 + 10 * (j + 1)) := hpow_eq
  have htower := open_twelveCircuit_tower hn hr1 hr12
  have hpow_contra : 2 ^ (twelveTowerDen * 2 ^ j) < 2 ^ (twelveTowerExp * (828 + 10 * (j + 1))) := by
    calc 2 ^ (twelveTowerDen * 2 ^ j)
        ≤ 2 ^ (twelveTowerDen * K) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left twelveTowerDen hj_le)
      _ ≤ (n + 1) ^ twelveTowerExp := htower
      _ < (2 ^ (828 + 10 * (j + 1))) ^ twelveTowerExp :=
          Nat.pow_lt_pow_left hn_lt_pow (by unfold twelveTowerExp; omega)
      _ = 2 ^ (twelveTowerExp * (828 + 10 * (j + 1))) := by rw [← pow_mul, mul_comm]
  have hexp_lt := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_contra
  have hdy := dyadic_rhin_twelve_ineq j hj19
  omega

/-! ## Section 2: Three Unimodular Farey Brackets Reducing `r ≤ 12` to `n + 1 < 20,496` -/

private theorem farey_r12_step1_L :
    780239 ≤ (dyadicPow3Lo 20 492276).2 ∧ dyadicOne < (dyadicPow3Lo 20 492276).1 := by decide

private theorem farey_r12_step1_U :
    (dyadicPow3Hi 20 190537).2 + 1 = 301994 ∧ (dyadicPow3Hi 20 190537).1 < 2 * dyadicOne := by decide

private theorem farey_r12_step1_C :
    2 * dyadicOne ≤ 15502074 * (2 * dyadicOne - (dyadicPow3Hi 20 190537).1) := by decide

private theorem farey_r12_step2_L :
    1054 ≤ (dyadicPow3Lo 20 665).2 ∧ dyadicOne < (dyadicPow3Lo 20 665).1 := by decide

private theorem farey_r12_step2_U :
    (dyadicPow3Hi 20 12941).2 + 1 = 20511 ∧ (dyadicPow3Hi 20 12941).1 < 2 * dyadicOne := by decide

private theorem farey_r12_step2_C :
    2 * dyadicOne ≤ 5187 * (2 * dyadicOne - (dyadicPow3Hi 20 12941).1) := by decide

private theorem farey_r12_step3_U :
    (dyadicPow3Hi 20 6956).2 + 1 = 11025 ∧ (dyadicPow3Hi 20 6956).1 < 2 * dyadicOne := by decide

private theorem farey_r12_step3_C :
    2 * dyadicOne ≤ 1708 * (2 * dyadicOne - (dyadicPow3Hi 20 6956).1) := by decide

private theorem tower12_kill_step {n K b K0 : ℕ}
    (htower : 2 ^ (twelveTowerDen * K) ≤ (n + 1) ^ twelveTowerExp)
    (hn : n + 1 < 2 ^ b) (hK0 : K0 ≤ K) (hcmp : b * twelveTowerExp ≤ twelveTowerDen * K0) : False := by
  have h1 : 2 ^ (twelveTowerDen * K0) ≤ 2 ^ (twelveTowerDen * K) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left twelveTowerDen hK0)
  have h2 : (n + 1) ^ twelveTowerExp < (2 ^ b) ^ twelveTowerExp :=
    Nat.pow_lt_pow_left hn (by unfold twelveTowerExp; omega)
  rw [← pow_mul] at h2
  have h3 : 2 ^ (twelveTowerDen * K0) < 2 ^ (b * twelveTowerExp) := lt_of_le_of_lt (h1.trans htower) h2
  have hexp := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
  omega

/-- **3-Pair Farey Reduction for `r ≤ 12`:**
Every non-descending contracting partial-drop prefix with `1 ≤ r ≤ 12` forces `n + 1 < 20,496` (`n ≤ 20,493`). -/
theorem open_twelveCircuit_n_lt_20496 {n r e : ℕ} (hn : Odd n) (hr1 : 1 ≤ r) (hr12 : r ≤ 12)
    (he : e ≤ circuitDrop n r)
    (hmid : ∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[j] n)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n)
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    n + 1 < 20496 := by
  have hKlt := open_twelveCircuit_K_lt_524288 hn hr1 hr12 he hmid hend hc
  have htower := open_twelveCircuit_tower hn hr1 hr12
  -- Step 1: Rule out K ∈ [13089, 524287] via (780239/492276, 301994/190537) -> n+1 < 12*15502074 < 2^28
  have hK_le_13088 : circuitRise n r ≤ 13088 := by
    by_contra hgt
    have hK13089 : 13089 ≤ circuitRise n r := by omega
    have hnb := open_circuit_farey_source_bound_dyadic (fuel := 20)
      hn hr1 he hmid hend hc (by omega : circuitRise n r ≤ 524287)
      (by norm_num : 301994 * 492276 = 780239 * 190537 + 1)
      (by norm_num : 524287 < 492276 + 190537)
      (by norm_num) (by norm_num)
      farey_r12_step1_L farey_r12_step1_U farey_r12_step1_C
    exact tower12_kill_step htower (by omega : n + 1 < 2 ^ 28) hK13089
      (by unfold twelveTowerExp twelveTowerDen; omega)
  -- Step 2: Rule out K ∈ [7480, 13088] via (1054/665, 20511/12941) -> n+1 < 12*5187 < 2^16
  have hK_le_7479 : circuitRise n r ≤ 7479 := by
    by_contra hgt
    have hK7480 : 7480 ≤ circuitRise n r := by omega
    have hnb := open_circuit_farey_source_bound_dyadic (fuel := 20)
      hn hr1 he hmid hend hc hK_le_13088
      (by norm_num : 20511 * 665 = 1054 * 12941 + 1)
      (by norm_num : 13088 < 665 + 12941)
      (by norm_num) (by norm_num)
      farey_r12_step2_L farey_r12_step2_U farey_r12_step2_C
    exact tower12_kill_step htower (by omega : n + 1 < 2 ^ 16) hK7480
      (by unfold twelveTowerExp twelveTowerDen; omega)
  -- Step 3: K ∈ [1, 7479] via (1054/665, 11025/6956) -> n+1 < r * 1708 ≤ 20496
  have hnb := open_circuit_farey_source_bound_dyadic (fuel := 20)
    hn hr1 he hmid hend hc hK_le_7479
    (by norm_num : 11025 * 665 = 1054 * 6956 + 1)
    (by norm_num : 7479 < 665 + 6956)
    (by norm_num) (by norm_num)
    farey_r12_step2_L farey_r12_step3_U farey_r12_step3_C
  omega

/-! ## Section 3: Algebraic Elimination of `n ≡ 1 (mod 4)` (All `r ≥ 1`) -/

/-- Every `n ≡ 1 (mod 4)` with `n > 1` descends immediately on its very first circuit (`k = 1`, `top = (3n+1)/2`,
`circuitNext n ≤ (3n+1)/4 < n`), so partial-drop `FIRST` strict descent holds unconditionally for all `r ≥ 1`. -/
theorem open_circuit_first_descent_mod4_one {n r e : ℕ} (hn : n % 4 = 1) (h1 : 1 < n)
    (hr1 : 1 ≤ r) (he : e ≤ circuitDropStep (circuitNext^[r - 1] n))
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    (∃ j ∈ Finset.Icc 1 (r - 1), circuitNext^[j] n < n) ∨
      2 ^ e * circuitNext^[r] n < n := by
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have hk1 : circuitRiseStep n = 1 := by
    have h2 : n + 1 = 2 * (2 * (n / 4) + 1) := by omega
    have hodd_q : ¬ 2 ∣ (2 * (n / 4) + 1) := by omega
    unfold circuitRiseStep
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [h2, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by omega),
        Nat.multiplicity_self (by norm_num), multiplicity_eq_zero_of_not_dvd hodd_q]
  have ha_eq : circuitParam n = 2 * (n / 4) + 1 := by
    unfold circuitParam; rw [hk1]; omega
  have htop_eq : circuitParam n * 3 ^ circuitRiseStep n - 1 = 6 * (n / 4) + 2 := by
    rw [ha_eq, hk1]; omega
  have hspec := circuitNext_spec hodd
  have hell_pos : 1 ≤ circuitDropStep n := hspec.1
  have hmul : 2 ^ circuitDropStep n * circuitNext n = 6 * (n / 4) + 2 := by
    rw [← hspec.2.2.2, htop_eq]
  have hnxt_lt : circuitNext n < n := by
    have h2le : 2 ≤ 2 ^ circuitDropStep n :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hell_pos)
    have : 2 * circuitNext n ≤ 6 * (n / 4) + 2 :=
      (Nat.mul_le_mul_right _ h2le).trans (le_of_eq hmul)
    omega
  rcases Nat.eq_or_lt_of_le hr1 with rfl | hr_gt
  · right
    simp only [Nat.sub_self, Function.iterate_zero, id_eq] at he
    simp only [Function.iterate_one]
    have hK1 : circuitRise n 1 = 1 := by simp [circuitRise, hk1]
    have hS1 : circuitClock n 1 = 1 + circuitDropStep n := by
      simp [circuitClock, circuitRise, circuitDrop, hk1]
    rw [hK1, hS1] at hc
    have hd_ge1 : 1 ≤ circuitDropStep n - e := by
      by_contra hlt
      have : 1 + circuitDropStep n - e ≤ 1 := by omega
      have hpow : 2 ^ (1 + circuitDropStep n - e) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
      norm_num at hc hpow; omega
    have h2d : 2 ^ circuitDropStep n = 2 ^ (circuitDropStep n - e) * 2 ^ e := by
      rw [← pow_add, Nat.sub_add_cancel he]
    have h2le : 2 ≤ 2 ^ (circuitDropStep n - e) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hd_ge1)
    have hprod : 2 * (2 ^ e * circuitNext n) ≤ 6 * (n / 4) + 2 := by
      calc 2 * (2 ^ e * circuitNext n)
          ≤ 2 ^ (circuitDropStep n - e) * (2 ^ e * circuitNext n) :=
            Nat.mul_le_mul_right _ h2le
        _ = 2 ^ circuitDropStep n * circuitNext n := by rw [h2d, mul_assoc]
        _ = 6 * (n / 4) + 2 := hmul
    omega
  · left
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simpa using hnxt_lt⟩

/-! ## Section 4: Pure-Kernel Chunked Census for `n = 4m + 3 ≤ 20,491` (`m < 5,123`) -/

private def v2Fuel24 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x % 2 == 0 then v2Fuel24 fuel (x / 2) + 1 else 0

private theorem v2Fuel24_eq_padicValNat {fuel x : ℕ} (hx : 0 < x) (hf : x < 2 ^ fuel) :
    v2Fuel24 fuel x = padicValNat 2 x := by
  induction fuel generalizing x with
  | zero => simp at hf; omega
  | succ fuel ih =>
    unfold v2Fuel24
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    by_cases h2 : 2 ∣ x
    · have hmod : (x % 2 == 0) = true := by simp [Nat.dvd_iff_mod_eq_zero.mp h2]
      rw [hmod, if_pos rfl]
      obtain ⟨y, rfl⟩ := h2
      have hy_pos : 0 < y := by omega
      have hy_lt : y < 2 ^ fuel := by rw [pow_succ'] at hf; omega
      rw [Nat.mul_div_cancel_left y (by norm_num), ih hy_pos hy_lt]
      rw [Nat.padicValNat_def, Nat.padicValNat_def,
          Nat.multiplicity_mul (by norm_num) hy_pos.ne', Nat.multiplicity_self (by norm_num), add_comm]
    · have hmod : (x % 2 == 0) = false := by
        have : x % 2 ≠ 0 := by intro h; exact h2 (Nat.dvd_of_mod_eq_zero h)
        simp [this]
      rw [hmod, if_neg Bool.false_ne_true]
      rw [Nat.padicValNat_def]; exact (multiplicity_eq_zero_of_not_dvd h2).symm

/-- Check that for a single partial-drop loop over `d ∈ [0, m]`, every contracting
partial drop `3^K < 2^(Sk + d)` has state `top / 2^d < n`. -/
private def checkDropsOk12 (n top K Sk : ℕ) : ℕ → Bool
  | 0 => if 3 ^ K < 2 ^ Sk then top < n else true
  | d + 1 =>
      (if 3 ^ K < 2 ^ (Sk + (d + 1)) then top / 2 ^ (d + 1) < n else true) &&
      checkDropsOk12 n top K Sk d

private theorem checkDropsOk12_spec {n top K Sk m d : ℕ}
    (hok : checkDropsOk12 n top K Sk m = true) (hd : d ≤ m)
    (hc : 3 ^ K < 2 ^ (Sk + d)) :
    top / 2 ^ d < n := by
  induction m with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0
    simp only [checkDropsOk12] at hok
    rw [add_zero] at hc
    rw [if_pos hc] at hok
    simpa using hok
  | succ m ih =>
    simp only [checkDropsOk12, Bool.and_eq_true] at hok
    rcases Nat.eq_or_lt_of_le hd with rfl | hlt
    · have h1 := hok.1
      rw [if_pos hc] at h1
      simpa using h1
    · exact ih hok.2 (by omega)

/-- Check `FIRST` partial-drop strict descent through `rem` circuits starting from `(cur, K, S)`,
with 24-bit valuation ceiling (`2^24 = 16,777,216`, above the true peak `13,557,212`). -/
private def checkFirstAux12 (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, cur, K, S =>
      if cur + 1 < 16777216 then
        let k := v2Fuel24 24 (cur + 1)
        let a := (cur + 1) / 2 ^ k
        let top := a * 3 ^ k - 1
        if top < 16777216 then
          let ell := v2Fuel24 24 top
          let nxt := top / 2 ^ ell
          let K' := K + k
          let Sk := S + k
          let S' := Sk + ell
          checkDropsOk12 n top K' Sk ell &&
            (if nxt < n then true else checkFirstAux12 n rem nxt K' S')
        else false
      else false

/-- Balanced binary tree checker over `2^d` indices `[base, base + 2^d)` (recursion depth `d`, zero `maxRecDepth`). -/
private def checkTree12 : ℕ → ℕ → Bool
  | 0, base => checkFirstAux12 (4 * base + 3) 12 (4 * base + 3) 0 0
  | d + 1, base => checkTree12 d base && checkTree12 d (base + 2 ^ d)

private theorem checkTree12_of_lt {d base idx : ℕ}
    (h : checkTree12 d base = true) (hi : idx < 2 ^ d) :
    checkFirstAux12 (4 * (base + idx) + 3) 12 (4 * (base + idx) + 3) 0 0 = true := by
  induction d generalizing base idx with
  | zero =>
    have hi0 : idx = 0 := by omega
    subst hi0; simpa [checkTree12] using h
  | succ d ih =>
    simp only [checkTree12, Bool.and_eq_true] at h
    by_cases hlt : idx < 2 ^ d
    · exact ih h.1 hlt
    · have hsub : idx - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hi; omega
      have := ih h.2 hsub
      rwa [show base + 2 ^ d + (idx - 2 ^ d) = base + idx by omega] at this

private theorem chunk12_00 : checkTree12 8    0 = true := by decide
private theorem chunk12_01 : checkTree12 8  256 = true := by decide
private theorem chunk12_02 : checkTree12 8  512 = true := by decide
private theorem chunk12_03 : checkTree12 8  768 = true := by decide
private theorem chunk12_04 : checkTree12 8 1024 = true := by decide
private theorem chunk12_05 : checkTree12 8 1280 = true := by decide
private theorem chunk12_06 : checkTree12 8 1536 = true := by decide
private theorem chunk12_07 : checkTree12 8 1792 = true := by decide
private theorem chunk12_08 : checkTree12 8 2048 = true := by decide
private theorem chunk12_09 : checkTree12 8 2304 = true := by decide
private theorem chunk12_10 : checkTree12 8 2560 = true := by decide
private theorem chunk12_11 : checkTree12 8 2816 = true := by decide
private theorem chunk12_12 : checkTree12 8 3072 = true := by decide
private theorem chunk12_13 : checkTree12 8 3328 = true := by decide
private theorem chunk12_14 : checkTree12 8 3584 = true := by decide
private theorem chunk12_15 : checkTree12 8 3840 = true := by decide
private theorem chunk12_16 : checkTree12 8 4096 = true := by decide
private theorem chunk12_17 : checkTree12 8 4352 = true := by decide
private theorem chunk12_18 : checkTree12 8 4608 = true := by decide
private theorem chunk12_19 : checkTree12 8 4864 = true := by decide
private theorem chunk12_20 : checkTree12 2 5120 = true := by decide

private theorem checkFirst12_of_lt_5123 {m : ℕ} (hm : m < 5123) :
    checkFirstAux12 (4 * m + 3) 12 (4 * m + 3) 0 0 = true := by
  have hdiv : m / 256 < 21 := by omega
  have hmod : m % 256 < 2 ^ 8 := by have := Nat.mod_lt m (by norm_num : 0 < 256); norm_num; omega
  have hrec : 256 * (m / 256) + m % 256 = m := Nat.div_add_mod m 256
  set q := m / 256
  set r := m % 256
  interval_cases q
  · simpa [hrec] using checkTree12_of_lt chunk12_00 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_01 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_02 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_03 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_04 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_05 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_06 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_07 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_08 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_09 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_10 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_11 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_12 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_13 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_14 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_15 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_16 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_17 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_18 hmod
  · simpa [hrec] using checkTree12_of_lt chunk12_19 hmod
  · have hr4 : r < 2 ^ 2 := by omega
    simpa [hrec] using checkTree12_of_lt chunk12_20 hr4

private theorem checkFirstAux12_sound {n rem : ℕ} :
    ∀ {s r e : ℕ},
      Odd (circuitNext^[s] n) →
      1 ≤ r → r ≤ rem →
      e ≤ circuitDropStep (circuitNext^[s + (r - 1)] n) →
      (∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[s + j] n) →
      checkFirstAux12 n rem (circuitNext^[s] n) (circuitRise n s) (circuitClock n s) = true →
      3 ^ circuitRise n (s + r) < 2 ^ (circuitClock n (s + r) - e) →
      2 ^ e * circuitNext^[s + r] n < n := by
  induction rem with
  | zero => intro s r e _ hr1 hr0; omega
  | succ rem ih =>
    intro s r e hodd hr1 hrle he hmid hok hc
    unfold checkFirstAux12 at hok
    by_cases hcur : circuitNext^[s] n + 1 < 16777216
    · rw [if_pos hcur] at hok
      have hk_eq : v2Fuel24 24 (circuitNext^[s] n + 1) = circuitRiseStep (circuitNext^[s] n) :=
        v2Fuel24_eq_padicValNat (by omega) (by norm_num; omega)
      have ha_eq : (circuitNext^[s] n + 1) / 2 ^ v2Fuel24 24 (circuitNext^[s] n + 1) =
          circuitParam (circuitNext^[s] n) := by rw [hk_eq]; rfl
      set top := circuitParam (circuitNext^[s] n) * 3 ^ circuitRiseStep (circuitNext^[s] n) - 1
      have htop_eq_let :
          (circuitNext^[s] n + 1) / 2 ^ v2Fuel24 24 (circuitNext^[s] n + 1) *
            3 ^ v2Fuel24 24 (circuitNext^[s] n + 1) - 1 = top := by
        rw [ha_eq, hk_eq]
      dsimp only at hok
      rw [htop_eq_let] at hok
      by_cases htop : top < 16777216
      · rw [if_pos htop] at hok
        have htop_pos : 0 < top := by
          have ha1 := (circuitParam_spec hodd).2.1
          have h31 : 3 ≤ 3 ^ circuitRiseStep (circuitNext^[s] n) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (circuitRiseStep_pos hodd))
          have hprod : 3 ≤ circuitParam (circuitNext^[s] n) * 3 ^ circuitRiseStep (circuitNext^[s] n) := by
            nlinarith
          dsimp only [top]; omega
        have hell_eq : v2Fuel24 24 top = circuitDropStep (circuitNext^[s] n) :=
          v2Fuel24_eq_padicValNat htop_pos (by norm_num; omega)
        have hnxt_eq : top / 2 ^ v2Fuel24 24 top = circuitNext^[s + 1] n := by
          rw [hell_eq, Function.iterate_succ_apply']; rfl
        have hK_succ : circuitRise n (s + 1) = circuitRise n s + circuitRiseStep (circuitNext^[s] n) := by
          unfold circuitRise; rw [Finset.sum_range_succ]
        have hL_succ : circuitDrop n (s + 1) = circuitDrop n s + circuitDropStep (circuitNext^[s] n) := by
          unfold circuitDrop; rw [Finset.sum_range_succ]
        have hS_succ : circuitClock n (s + 1) =
            circuitClock n s + circuitRiseStep (circuitNext^[s] n) +
              circuitDropStep (circuitNext^[s] n) := by
          unfold circuitClock; rw [hK_succ, hL_succ]; omega
        rw [hk_eq, hell_eq, Bool.and_eq_true] at hok
        rcases Nat.eq_or_lt_of_le hr1 with rfl | hr_gt
        · have he1 : e ≤ circuitDropStep (circuitNext^[s] n) := by simpa using he
          set ell := circuitDropStep (circuitNext^[s] n)
          let d := ell - e
          have hd_le : d ≤ ell := Nat.sub_le _ _
          have hclock_eq : circuitClock n (s + 1) - e =
              circuitClock n s + circuitRiseStep (circuitNext^[s] n) + d := by
            rw [hS_succ]; omega
          have htop_div : top / 2 ^ d = 2 ^ e * circuitNext^[s + 1] n := by
            have hmul := (circuitNext_spec hodd).2.2.2
            have hiter : circuitNext^[s + 1] n = circuitNext (circuitNext^[s] n) :=
              Function.iterate_succ_apply' _ _ _
            rw [hiter]
            have hpow : 2 ^ ell = 2 ^ d * 2 ^ e := by
              rw [← pow_add, Nat.sub_add_cancel he1]
            have htop_eq : top = 2 ^ d * (2 ^ e * circuitNext (circuitNext^[s] n)) := by
              dsimp only [top]; rw [hmul, hpow, mul_assoc]
            rw [htop_eq, Nat.mul_div_cancel_left _ (by positivity)]
          rw [hK_succ, hclock_eq] at hc
          have hlt := checkDropsOk12_spec hok.1 hd_le hc
          rwa [htop_div] at hlt
        · have hge1 : n ≤ circuitNext^[s + 1] n :=
            hmid 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          have hnotlt : ¬ (circuitNext^[s + 1] n < n) := by omega
          have hrest := hok.2
          have hnxt_eq' : top / 2 ^ circuitDropStep (circuitNext^[s] n) = circuitNext^[s + 1] n := by
            rw [← hell_eq]; exact hnxt_eq
          rw [hnxt_eq', if_neg hnotlt, ← hK_succ, ← hS_succ] at hrest
          have hmid' : ∀ j ∈ Finset.Icc 1 (r - 1 - 1), n ≤ circuitNext^[s + 1 + j] n := by
            intro j hj
            rw [Finset.mem_Icc] at hj
            have := hmid (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            rwa [show s + 1 + j = s + (j + 1) by omega]
          have he' : e ≤ circuitDropStep (circuitNext^[s + 1 + (r - 1 - 1)] n) := by
            simpa [show s + 1 + (r - 1 - 1) = s + (r - 1) by omega] using he
          have hc' : 3 ^ circuitRise n (s + 1 + (r - 1)) <
              2 ^ (circuitClock n (s + 1 + (r - 1)) - e) := by
            simpa [show s + 1 + (r - 1) = s + r by omega] using hc
          have hres := ih (s := s + 1) (r := r - 1) (e := e)
            (by rw [Function.iterate_succ_apply']; exact (circuitNext_spec hodd).2.1)
            (by omega) (by omega) he' hmid' hrest hc'
          simpa [show s + 1 + (r - 1) = s + r by omega] using hres
      · rw [if_neg htop] at hok; cases hok
    · rw [if_neg hcur] at hok; cases hok

/-! ## Section 5: Unconditional `r ≤ 12` Partial-Drop Descent & Cycle Exclusion -/

/-- **Unconditional Partial-Drop `FIRST` Strict Descent (`1 ≤ r ≤ 12`):**
For EVERY odd `n > 1`, EVERY `1 ≤ r ≤ 12`, and EVERY literal partial final drop
`e ≤ circuitDropStep (circuitNext^[r - 1] n)` with contracting prefix `3^(K_r) < 2^(S_r - e)`,
either some earlier bottom `circuitNext^[j] n < n` (`1 ≤ j < r`) or `2^e * circuitNext^[r] n < n`.
Zero Barina import, zero `sorry`, zero `native_decide`. -/
theorem open_circuit_first_descent_le_twelve {n r e : ℕ} (hn : Odd n) (h1 : 1 < n)
    (hr1 : 1 ≤ r) (hr12 : r ≤ 12)
    (he : e ≤ circuitDropStep (circuitNext^[r - 1] n))
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    (∃ j ∈ Finset.Icc 1 (r - 1), circuitNext^[j] n < n) ∨
      2 ^ e * circuitNext^[r] n < n := by
  by_cases hmod4 : n % 4 = 1
  · exact open_circuit_first_descent_mod4_one hmod4 h1 hr1 he hc
  · have hmod3 : n % 4 = 3 := by obtain ⟨k, rfl⟩ := hn; omega
    by_contra hnot
    push Not at hnot
    obtain ⟨hmid, hend⟩ := hnot
    have he_tot : e ≤ circuitDrop n r := by
      have hmem : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun j => circuitDropStep (circuitNext^[j] n))
        (fun _ _ => Nat.zero_le _) hmem
      exact he.trans hle
    have hn_lt : n + 1 < 20496 :=
      open_twelveCircuit_n_lt_20496 hn hr1 hr12 he_tot hmid hend hc
    have hm_lt : n / 4 < 5123 := by omega
    have hchk := checkFirst12_of_lt_5123 hm_lt
    have hn_eq : 4 * (n / 4) + 3 = n := by omega
    rw [hn_eq] at hchk
    have hdesc := checkFirstAux12_sound (n := n) (rem := 12) (s := 0) (r := r) (e := e)
      hn hr1 hr12 (by simpa using he) (by simpa using hmid)
      (by simpa [circuitRise, circuitDrop, circuitClock] using hchk)
      (by simpa using hc)
    have : 2 ^ e * circuitNext^[r] n < n := by simpa using hdesc
    omega

/-- **Unconditional Open-Circuit Strict Descent (`1 ≤ r ≤ 12`):**
Full-bottom (`e = 0`) specialization of `open_circuit_first_descent_le_twelve`. -/
theorem open_circuit_strict_descent_le_twelve {n r : ℕ} (hn : Odd n) (h1 : 1 < n)
    (hr1 : 1 ≤ r) (hr12 : r ≤ 12)
    (hc : 3 ^ circuitRise n r < 2 ^ circuitClock n r) :
    ∃ j ∈ Finset.Icc 1 r, circuitNext^[j] n < n := by
  rcases open_circuit_first_descent_le_twelve hn h1 hr1 hr12 (Nat.zero_le _) (by simpa using hc) with
    ⟨j, hj, hlt⟩ | hlt
  · rw [Finset.mem_Icc] at hj
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj.1, by omega⟩, hlt⟩
  · exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩, by simpa using hlt⟩

/-- **Unconditional 12-Circuit Cycle Exclusion on literal `syracuseStep`:**
Every positive odd Syracuse cycle containing `1 ≤ r ≤ 12` steps with `v₂ ≥ 2` is `{1}` (`n = 1, K = r`). -/
theorem no_le_twelve_circuit_cycle_syracuse {n K r : ℕ} (hn : Odd n)
    (hper : syracuseStep^[K] n = n)
    (hr1 : 1 ≤ r) (hr12 : r ≤ 12)
    (hcnt : syracuseGeTwoCount n K = r) :
    n = 1 ∧ K = r :=
  no_r_circuit_cycle_of_open_descent hn hper hr1 hcnt
    (fun hm h1 _ hc => open_circuit_strict_descent_le_twelve hm h1 hr1 hr12 hc)

/-- **Unconditional 12-Circuit Cycle Exclusion on literal `Collatz.step`:**
Every positive odd Syracuse cycle with `1 ≤ r ≤ 12` steps of valuation `v₂ ≥ 2` is `1 → 4 → 2 → 1`. -/
theorem no_le_twelve_circuit_cycle_collatz {n K r : ℕ} (hn : Odd n)
    (hper : syracuseStep^[K] n = n)
    (hr1 : 1 ≤ r) (hr12 : r ≤ 12)
    (hcnt : syracuseGeTwoCount n K = r) :
    n = 1 ∧ Collatz.step^[3] n = n := by
  obtain ⟨rfl, _⟩ := no_le_twelve_circuit_cycle_syracuse hn hper hr1 hr12 hcnt
  exact ⟨rfl, by decide⟩

end FareyOpenDescent12
end Langlands
