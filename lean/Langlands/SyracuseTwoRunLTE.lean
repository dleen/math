import Langlands.TwoTorusCircuit

/-!
# Two-run 2-adic Diophantine obstruction and LTE sharpening of `SyracuseClockExcess`

In `Langlands/SyracuseClockExcess.lean`, the zero-import clock-excess floor
`2^(k + 1) ≤ (y + 1)^(G_r)` (`G_r = (α^(r + 1) - 1) / (α - 1)`, `α = log₂ 3`) loses
exponentially at `v₂ ≥ 2` steps by bounding `y_{j+1} + 1 ≤ y_j + 1` (discarding both
the `2^(-ℓ)` halving factor and the `2`-adic lifting structure of consecutive runs).

This file formalizes the exact `r = 1` two-run `2`-adic Diophantine anatomy and its
unconditional LTE + Rhin sharpening on the extremal family `y = 2^(k₀) - 1`:

1. **Exact two-run Diophantine identity (`twoRun_diophantine_identity`):**
   Any odd `y > 0` undergoing `k₀ - 1` clock-one steps, a `v₂ = ℓ + 1 ≥ 2` drop, and
   `a₁` subsequent clock-one steps satisfies `y + 1 = u * 2^(k₀)` (`u ≥ 1` odd) and
   `m * 2^(a₁ + 1 + ℓ) = u * 3^(k₀) + (2^ℓ - 1)` for some `m ≥ 1`, pinning `u` uniquely
   modulo `2^(a₁ + 1 + ℓ)` and retaining the exact `2^(-ℓ)` drop factor.
2. **Exact odd-run killing (`u1_odd_run_kills_second_run`):**
   On the `r = 0` sharp family `y = 2^(k₀) - 1` (`u = 1`), whenever `k₀ ≥ 1` is ODD,
   the drop is `ℓ = 1` and the very next step ALREADY has `v₂ ≥ 2` (`a₁ = 0` always),
   crushing the effective `r = 1` exponent `(k + 1) / k₀` from `1 + log₂ 3 ≈ 2.585` to
   `1 + 1 / k₀ → 1`.
3. **Exact `2`-adic Lifting The Exponent (`padicValNat_three_pow_sub_one_even`):**
   For every even `k₀ ≥ 2`, `padicValNat 2 (3^(k₀) - 1) = padicValNat 2 k₀ + 2`,
   giving `2^ℓ ≤ 4 * k₀` for ALL `k₀ ≥ 1`.
4. **Unconditional exclusion of `m = 1` at `u = 1` (`u1_no_m_eq_one`, `u1_second_run_m_ge_two`):**
   Combining `2^ℓ ≤ 4 * k₀` with `TwoTorusCircuit.no_nontrivial_one_circuit_ineq` (via
   `4 * k₀ * 2^(k₀) < 3^(k₀)` for `k₀ ≥ 9`, plus direct check on `3 ≤ k₀ ≤ 8`),
   `3^(k₀) + 2^ℓ - 1` is NEVER a power of `2` for any `k₀ ≥ 3`; hence every `r = 1`
   extension from `y = 2^(k₀) - 1` (`k₀ ≥ 3`) obeys `2 * 2^(a₁ + 1 + ℓ) ≤ 3^(k₀) + 2^ℓ - 1`
   (in fact `3 * 2^(a₁ + 1 + ℓ) ≤ 3^(k₀) + 2^ℓ - 1` when `m` is odd, i.e., `a₁` maximal).

Breaking the geometric growth `G_r ~ α^r` for arbitrary `u, m ≥ 1` remains open: the
exact obstruction is `m * 2^A - u * 3^(k₀) = 2^ℓ - 1` with `u, m` not `S`-units
(conditional on `abc`, `(k + 1) / log₂(y + 1) ≤ 1 + α / 2 ≈ 1.7925` at `r = 1`).
-/

namespace Langlands
namespace SyracuseTwoRunLTE

open Langlands.SyracuseClockExcess
open Langlands.TwoTorusCircuit

/-! ## Section 1: Exact `r = 1` two-run Diophantine identity -/

/-- **Exact two-run `2`-adic Diophantine identity:**
If odd `y > 0` runs `k₀ - 1` clock-one steps (`k₀ ≥ 1`), exits with valuation `ℓ + 1 ≥ 2`,
and then runs `a₁` clock-one steps, then there exist odd `u ≥ 1` and `m ≥ 1` such that:
1. `y + 1 = u * 2^(k₀)`,
2. `m * 2^(a₁ + 1 + ℓ) = u * 3^(k₀) + (2^ℓ - 1)`,
3. `2^(a₁ + 1 + ℓ) ≤ u * 3^(k₀) + (2^ℓ - 1)`,
4. `u * 3^(k₀) + 2^ℓ ≡ 1 [MOD 2^(a₁ + 1 + ℓ)]`. -/
theorem twoRun_diophantine_identity {y k₀ a₁ : ℕ} (hy : Odd y) (hk₀ : 1 ≤ k₀)
    (hrun0 : ∀ j < k₀ - 1, syracuseVal (syracuseStep^[j] y) = 1)
    (hclose0 : 2 ≤ syracuseVal (syracuseStep^[k₀ - 1] y))
    (hrun1 : ∀ j < a₁, syracuseVal (syracuseStep^[k₀ + j] y) = 1) :
    let ℓ := syracuseVal (syracuseStep^[k₀ - 1] y) - 1
    1 ≤ ℓ ∧
    ∃ u m : ℕ, Odd u ∧ 1 ≤ u ∧ 1 ≤ m ∧
      y + 1 = u * 2 ^ k₀ ∧
      m * 2 ^ (a₁ + 1 + ℓ) = u * 3 ^ k₀ + (2 ^ ℓ - 1) ∧
      2 ^ (a₁ + 1 + ℓ) ≤ u * 3 ^ k₀ + (2 ^ ℓ - 1) ∧
      u * 3 ^ k₀ + 2 ^ ℓ ≡ 1 [MOD 2 ^ (a₁ + 1 + ℓ)] := by
  intro ℓ
  obtain ⟨hℓ, u, hu_odd, hu_pos, hy_bot, hy_top⟩ :=
    circuit_from_syracuse hy hk₀ hrun0 hclose0
  set y' := syracuseStep^[k₀] y with hy'_def
  have hy'_odd : Odd y' := odd_syracuseStep_iter hy k₀
  have hrun1' : ∀ j < a₁, syracuseVal (syracuseStep^[j] y') = 1 := by
    intro j hj
    rw [hy'_def, ← Function.iterate_add_apply, add_comm j k₀]
    exact hrun1 j hj
  have hdvd : 2 ^ (a₁ + 1) ∣ y' + 1 := (clockOne_run_dvd_and_le hy'_odd hrun1').1
  obtain ⟨m, hm_eq⟩ := hdvd
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm_eq
    omega
  have hu3 : 1 ≤ u * 3 ^ k₀ := Nat.mul_pos hu_pos (by positivity)
  have h2l : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
  have hmain : m * 2 ^ (a₁ + 1 + ℓ) = u * 3 ^ k₀ + (2 ^ ℓ - 1) := by
    have hmul : 2 ^ ℓ * (y' + 1) = m * 2 ^ (a₁ + 1 + ℓ) := by
      rw [hm_eq, pow_add]; ring
    have hlhs : 2 ^ ℓ * (y' + 1) = u * 3 ^ k₀ + (2 ^ ℓ - 1) := by
      rw [mul_add, mul_one, ← hy_top]; omega
    omega
  have hle : 2 ^ (a₁ + 1 + ℓ) ≤ u * 3 ^ k₀ + (2 ^ ℓ - 1) := by
    rw [← hmain]; exact Nat.le_mul_of_pos_left _ hm_pos
  have hcongr : u * 3 ^ k₀ + 2 ^ ℓ ≡ 1 [MOD 2 ^ (a₁ + 1 + ℓ)] := by
    have heq1 : u * 3 ^ k₀ + 2 ^ ℓ = 1 + m * 2 ^ (a₁ + 1 + ℓ) := by omega
    rw [heq1, Nat.ModEq, Nat.add_mul_mod_self_right]
  exact ⟨hℓ, u, m, hu_odd, hu_pos, hm_pos, hy_bot, hmain, hle, hcongr⟩

/-! ## Section 2: Exact `u = 1` odd-run killing and `2`-adic LTE -/

private lemma three_pow_mod_eight_odd {k : ℕ} (hk : Odd k) : 3 ^ k % 8 = 3 := by
  obtain ⟨t, rfl⟩ := hk
  induction t with
  | zero => decide
  | succ t ih =>
    have : 3 ^ (2 * (t + 1) + 1) = 9 * 3 ^ (2 * t + 1) := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add]; ring
    rw [this, Nat.mul_mod, ih]

private lemma three_pow_mod_four_even {k : ℕ} (hk : Even k) : 3 ^ k % 4 = 1 := by
  obtain ⟨t, rfl⟩ := hk
  induction t with
  | zero => decide
  | succ t ih =>
    have : 3 ^ (t + 1 + (t + 1)) = 9 * 3 ^ (t + t) := by
      rw [show t + 1 + (t + 1) = (t + t) + 2 by omega, pow_add]; ring
    rw [this, Nat.mul_mod, ih]

/-- First `k₀ - 1` steps of `y = 2^(k₀) - 1` all have clock `1`, and `y_{k₀-1} = 2 * 3^(k₀-1) - 1`. -/
private lemma syracuse_two_pow_three_pow_step {a b : ℕ} (ha : 2 ≤ a) :
    syracuseVal (2 ^ a * 3 ^ b - 1) = 1 ∧
    syracuseStep (2 ^ a * 3 ^ b - 1) = 2 ^ (a - 1) * 3 ^ (b + 1) - 1 := by
  have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2am1_ge2 : 2 ≤ 2 ^ (a - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3b_pos : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have h3b1_pos : 1 ≤ 3 ^ (b + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hpos1 : 1 ≤ 2 ^ a * 3 ^ b := Nat.mul_pos (by positivity) h3b_pos
  have hpos2 : 2 ≤ 2 ^ (a - 1) * 3 ^ (b + 1) := by nlinarith
  have h3eq : 3 * (2 ^ a * 3 ^ b - 1) + 1 = 2 * (2 ^ (a - 1) * 3 ^ (b + 1) - 1) := by
    have hmul : 3 * (2 ^ a * 3 ^ b) = 2 * (2 ^ (a - 1) * 3 ^ (b + 1)) := by
      rw [h2a, pow_succ']; ring
    omega
  have hodd_q : ¬ 2 ∣ (2 ^ (a - 1) * 3 ^ (b + 1) - 1) := by
    have h2d : 2 ∣ 2 ^ (a - 1) * 3 ^ (b + 1) :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    obtain ⟨t, ht⟩ := h2d
    rw [ht] at hpos2 ⊢; omega
  have hval : syracuseVal (2 ^ a * 3 ^ b - 1) = 1 := by
    unfold syracuseVal
    rw [h3eq]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by omega),
        Nat.multiplicity_self (by norm_num),
        multiplicity_eq_zero_of_not_dvd hodd_q, add_zero]
  have hstep : syracuseStep (2 ^ a * 3 ^ b - 1) = 2 ^ (a - 1) * 3 ^ (b + 1) - 1 := by
    unfold syracuseStep
    rw [h3eq, hval, pow_one, Nat.mul_div_cancel_left _ (by norm_num)]
  exact ⟨hval, hstep⟩

/-- First `k₀ - 1` steps of `y = 2^(k₀) - 1` all have clock `1`, and `y_{k₀-1} = 2 * 3^(k₀-1) - 1`. -/
private lemma u1_first_run {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (∀ j < k₀ - 1, syracuseVal (syracuseStep^[j] (2 ^ k₀ - 1)) = 1) ∧
    syracuseStep^[k₀ - 1] (2 ^ k₀ - 1) = 2 * 3 ^ (k₀ - 1) - 1 ∧
    2 ≤ syracuseVal (syracuseStep^[k₀ - 1] (2 ^ k₀ - 1)) := by
  have hsub : k₀ - 1 + 1 = k₀ := Nat.sub_add_cancel hk₀
  have hiter : ∀ j ≤ k₀ - 1,
      syracuseStep^[j] (2 ^ k₀ - 1) = 2 ^ (k₀ - j) * 3 ^ j - 1 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hst := (syracuse_two_pow_three_pow_step (a := k₀ - j) (b := j) (by omega)).2
      rw [show k₀ - j - 1 = k₀ - (j + 1) by omega] at hst
      exact hst
  have hrun : ∀ j < k₀ - 1, syracuseVal (syracuseStep^[j] (2 ^ k₀ - 1)) = 1 := by
    intro j hj
    rw [hiter j (by omega)]
    exact (syracuse_two_pow_three_pow_step (a := k₀ - j) (b := j) (by omega)).1
  have hend : syracuseStep^[k₀ - 1] (2 ^ k₀ - 1) = 2 * 3 ^ (k₀ - 1) - 1 := by
    have h := hiter (k₀ - 1) le_rfl
    rw [show k₀ - (k₀ - 1) = 1 by omega, pow_one] at h
    exact h
  have hval : 2 ≤ syracuseVal (syracuseStep^[k₀ - 1] (2 ^ k₀ - 1)) := by
    rw [hend]
    have h3pos : 1 ≤ 3 ^ (k₀ - 1) := Nat.one_le_pow _ _ (by norm_num)
    have h3k_eq : 3 * (2 * 3 ^ (k₀ - 1) - 1) + 1 = 2 * (3 ^ k₀ - 1) := by
      have hpow : 3 ^ k₀ = 3 * 3 ^ (k₀ - 1) := by rw [← pow_succ', hsub]
      omega
    have h3odd : Odd (3 ^ k₀) := Odd.pow (by decide)
    have h2dvd : 2 ∣ 3 ^ k₀ - 1 := by obtain ⟨t, ht⟩ := h3odd; omega
    have h4dvd : 2 ^ 2 ∣ 3 * (2 * 3 ^ (k₀ - 1) - 1) + 1 := by
      rw [h3k_eq]; obtain ⟨t, ht⟩ := h2dvd; refine ⟨t, ?_⟩; omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    unfold syracuseVal
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le (by omega)).mp h4dvd
  exact ⟨hrun, hend, hval⟩

/-- **Exact odd-run killing (`u = 1`):**
For `y = 2^(k₀) - 1` with `k₀ ≥ 1` ODD, after `k₀` Syracuse steps we land on
`y' = (3^(k₀) - 1) / 2`, which ALREADY satisfies `2 ≤ syracuseVal y'` (`a₁ = 0` always!). -/
theorem u1_odd_run_kills_second_run {k₀ : ℕ} (hk₀ : Odd k₀) :
    syracuseStep^[k₀] (2 ^ k₀ - 1) = (3 ^ k₀ - 1) / 2 ∧
    2 ≤ syracuseVal (syracuseStep^[k₀] (2 ^ k₀ - 1)) := by
  have hk₀_pos : 1 ≤ k₀ := by obtain ⟨t, rfl⟩ := hk₀; omega
  obtain ⟨_, hend, _⟩ := u1_first_run hk₀_pos
  have hstep_eq : syracuseStep^[k₀] (2 ^ k₀ - 1) = syracuseStep (2 * 3 ^ (k₀ - 1) - 1) := by
    rw [← hend]
    have h : syracuseStep^[(k₀ - 1) + 1] (2 ^ k₀ - 1) = syracuseStep (syracuseStep^[k₀ - 1] (2 ^ k₀ - 1)) :=
      Function.iterate_succ_apply' _ _ _
    rwa [Nat.sub_add_cancel hk₀_pos] at h
  have h3pos : 1 ≤ 3 ^ (k₀ - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h3k_eq : 3 * (2 * 3 ^ (k₀ - 1) - 1) + 1 = 2 * (3 ^ k₀ - 1) := by
    have hpow : 3 ^ k₀ = 3 * 3 ^ (k₀ - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk₀_pos]
    omega
  have hmod8 : 3 ^ k₀ % 8 = 3 := three_pow_mod_eight_odd hk₀
  have hval2 : syracuseVal (2 * 3 ^ (k₀ - 1) - 1) = 2 := by
    unfold syracuseVal
    rw [h3k_eq]
    have hq_odd : ¬ 2 ∣ ((3 ^ k₀ - 1) / 2) := by omega
    have hfac : 2 * (3 ^ k₀ - 1) = 2 ^ 2 * ((3 ^ k₀ - 1) / 2) := by omega
    rw [hfac]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (by positivity) (by omega),
        Nat.multiplicity_prime_pow,
        multiplicity_eq_zero_of_not_dvd hq_odd, add_zero]
  have hy'_eq : syracuseStep^[k₀] (2 ^ k₀ - 1) = (3 ^ k₀ - 1) / 2 := by
    rw [hstep_eq]
    unfold syracuseStep
    rw [h3k_eq, hval2]
    omega
  have h4dvd : 2 ^ 2 ∣ 3 * ((3 ^ k₀ - 1) / 2) + 1 := by
    have : 4 ∣ 3 * ((3 ^ k₀ - 1) / 2) + 1 := by omega
    simpa using this
  have hnext_val : 2 ≤ syracuseVal ((3 ^ k₀ - 1) / 2) := by
    unfold syracuseVal
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le (by omega)).mp h4dvd
  exact ⟨hy'_eq, hy'_eq ▸ hnext_val⟩

/-- **Exact `2`-adic Lifting The Exponent (LTE) for `3^k - 1` (`k ≥ 2` even):**
`padicValNat 2 (3^k - 1) = padicValNat 2 k + 2`. -/
theorem padicValNat_three_pow_sub_one_even {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k) :
    padicValNat 2 (3 ^ k - 1) = padicValNat 2 k + 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Factor `k = 2^s * q` with `s = padicValNat 2 k ≥ 1` and `q` odd.
  set s := padicValNat 2 k
  have h2s_dvd : 2 ^ s ∣ k := by
    change 2 ^ padicValNat 2 k ∣ k
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd 2 k
  obtain ⟨q, hq_eq⟩ := h2s_dvd
  have hs_pos : 1 ≤ s := by
    have h2dvd : 2 ∣ k := even_iff_two_dvd.mp hk_even
    change 1 ≤ padicValNat 2 k
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd hk_pos.ne' h2dvd
  have hq_pos : 0 < q := by
    by_contra h0; have : q = 0 := by omega
    rw [this, mul_zero] at hq_eq; omega
  have hq_odd : Odd q := by
    by_contra hnot
    have h2q : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
    obtain ⟨r, rfl⟩ := h2q
    have hpow : 2 ^ (s + 1) ∣ k := ⟨r, by rw [hq_eq, pow_succ]; ring⟩
    have hle : s + 1 ≤ padicValNat 2 k := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hk_pos.ne').mp hpow
    omega
  -- Prove by induction on `t ≥ 1` that `padicValNat 2 (3^(2^t * q) - 1) = t + 2`.
  suffices hmain : ∀ t : ℕ, 1 ≤ t → padicValNat 2 (3 ^ (2 ^ t * q) - 1) = t + 2 by
    rw [hq_eq]; exact hmain s hs_pos
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [pow_one]
    have hfac : 3 ^ (2 * q) - 1 = (3 ^ q - 1) * (3 ^ q + 1) := by
      have h1 : 1 ≤ 3 ^ q := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 3 ^ (2 * q) := Nat.one_le_pow _ _ (by norm_num)
      zify [h1, h2]
      rw [mul_comm 2 q, pow_mul]
      ring
    have hmod8 := three_pow_mod_eight_odd hq_odd
    have h3q_pos : 1 ≤ 3 ^ q := Nat.one_le_pow _ _ (by norm_num)
    have hv1 : padicValNat 2 (3 ^ q - 1) = 1 := by
      rw [Nat.padicValNat_def]
      have h2 : 2 ^ 1 ∣ 3 ^ q - 1 := by omega
      have h4 : ¬ 2 ^ 2 ∣ 3 ^ q - 1 := by omega
      have hge := (multiplicity_dvd_iff_le (by omega)).mp h2
      have hlt : ¬ 2 ≤ multiplicity 2 (3 ^ q - 1) := fun h =>
        h4 ((multiplicity_dvd_iff_le (by omega)).mpr h)
      omega
    have hv2 : padicValNat 2 (3 ^ q + 1) = 2 := by
      rw [Nat.padicValNat_def]
      have h4 : 2 ^ 2 ∣ 3 ^ q + 1 := by omega
      have h8 : ¬ 2 ^ 3 ∣ 3 ^ q + 1 := by omega
      have hge := (multiplicity_dvd_iff_le (by omega)).mp h4
      have hlt : ¬ 3 ≤ multiplicity 2 (3 ^ q + 1) := fun h =>
        h8 ((multiplicity_dvd_iff_le (by omega)).mpr h)
      omega
    rw [hfac, Nat.padicValNat_def, Nat.multiplicity_mul (by omega) (by omega),
        ← Nat.padicValNat_def, ← Nat.padicValNat_def, hv1, hv2]
  | succ s hs ih =>
    have hfac : 3 ^ (2 ^ (s + 1) * q) - 1 = (3 ^ (2 ^ s * q) - 1) * (3 ^ (2 ^ s * q) + 1) := by
      have h1 : 1 ≤ 3 ^ (2 ^ s * q) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 3 ^ (2 ^ (s + 1) * q) := Nat.one_le_pow _ _ (by norm_num)
      zify [h1, h2]
      rw [show 2 ^ (s + 1) * q = (2 ^ s * q) * 2 by rw [pow_succ]; ring, pow_mul]
      ring
    have heven : Even (2 ^ s * q) :=
      even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) q)
    have hmod4 := three_pow_mod_four_even heven
    have hv_plus : padicValNat 2 (3 ^ (2 ^ s * q) + 1) = 1 := by
      rw [Nat.padicValNat_def]
      have h2 : 2 ^ 1 ∣ 3 ^ (2 ^ s * q) + 1 := by omega
      have h4 : ¬ 2 ^ 2 ∣ 3 ^ (2 ^ s * q) + 1 := by omega
      have hge := (multiplicity_dvd_iff_le (by omega)).mp h2
      have hlt : ¬ 2 ≤ multiplicity 2 (3 ^ (2 ^ s * q) + 1) := fun h =>
        h4 ((multiplicity_dvd_iff_le (by omega)).mpr h)
      omega
    have hpos_sub : 3 ^ (2 ^ s * q) - 1 ≠ 0 := by
      have : 3 ^ 1 ≤ 3 ^ (2 ^ s * q) := Nat.pow_le_pow_right (by norm_num) (by
        have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num); nlinarith)
      omega
    rw [hfac, Nat.padicValNat_def, Nat.multiplicity_mul hpos_sub (by positivity),
        ← Nat.padicValNat_def, ← Nat.padicValNat_def, ih, hv_plus]

/-- Universal LTE upper bound on the `u = 1` circuit drop: `2^(v₂(3^k - 1)) ≤ 4 * k` for all `k ≥ 1`. -/
theorem two_pow_padicValNat_three_pow_sub_one_le {k : ℕ} (hk : 1 ≤ k) :
    2 ^ padicValNat 2 (3 ^ k - 1) ≤ 4 * k := by
  by_cases he : Even k
  · rw [padicValNat_three_pow_sub_one_even (by omega) he, pow_add]
    have hdvd : 2 ^ padicValNat 2 k ∣ k := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd 2 k
    have hle : 2 ^ padicValNat 2 k ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega
  · have ho : Odd k := Nat.not_even_iff_odd.mp he
    have hmod8 := three_pow_mod_eight_odd ho
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv1 : padicValNat 2 (3 ^ k - 1) = 1 := by
      rw [Nat.padicValNat_def]
      have h3pos : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ 1 ∣ 3 ^ k - 1 := by omega
      have h4 : ¬ 2 ^ 2 ∣ 3 ^ k - 1 := by omega
      have hge := (multiplicity_dvd_iff_le (by omega)).mp h2
      have hlt : ¬ 2 ≤ multiplicity 2 (3 ^ k - 1) := fun h =>
        h4 ((multiplicity_dvd_iff_le (by omega)).mpr h)
      omega
    rw [hv1]; omega

/-! ## Section 3: Unconditional exclusion of `m = 1` at `u = 1` for all `k₀ ≥ 3` -/

private lemma four_mul_two_pow_lt_three_pow {k : ℕ} (hk : 9 ≤ k) :
    4 * k * 2 ^ k < 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 4 * (k + 1) * 2 ^ (k + 1) < 3 * (4 * k * 2 ^ k) := by
      rw [pow_succ']
      have : 8 * (k + 1) < 12 * k := by omega
      calc
        4 * (k + 1) * (2 * 2 ^ k) = (8 * (k + 1)) * 2 ^ k := by ring
        _ < (12 * k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right this (by positivity)
        _ = 3 * (4 * k * 2 ^ k) := by ring
    calc
      4 * (k + 1) * 2 ^ (k + 1) < 3 * (4 * k * 2 ^ k) := hstep
      _ < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 3 ^ (k + 1) := (pow_succ' 3 k).symm

/-- **Unconditional exclusion of `m = 1` on the extremal `u = 1` family for ALL `k₀ ≥ 3`:**
With `ℓ = padicValNat 2 (3^(k₀) - 1)`, `3^(k₀) + (2^ℓ - 1)` is NEVER a power of `2` for
any `k₀ ≥ 3`. Combines `2^ℓ ≤ 4 * k₀` (LTE) with `TwoTorusCircuit.no_nontrivial_one_circuit_ineq`
for `k₀ ≥ 9` and direct exact verification for `3 ≤ k₀ ≤ 8`. -/
theorem u1_no_m_eq_one {k₀ A : ℕ} (hk₀ : 3 ≤ k₀) :
    2 ^ A ≠ 3 ^ k₀ + (2 ^ padicValNat 2 (3 ^ k₀ - 1) - 1) := by
  intro heq
  have hℓ_pos : 1 ≤ padicValNat 2 (3 ^ k₀ - 1) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h3odd : Odd (3 ^ k₀) := Odd.pow (by decide)
    have h2dvd : 2 ∣ 3 ^ k₀ - 1 := by obtain ⟨t, ht⟩ := h3odd; omega
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd (by
      have : 3 ^ 3 ≤ 3 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hk₀; omega) h2dvd
  have h2l_le : 2 ^ padicValNat 2 (3 ^ k₀ - 1) ≤ 4 * k₀ :=
    two_pow_padicValNat_three_pow_sub_one_le (by omega)
  have h2l_ge2 : 2 ≤ 2 ^ padicValNat 2 (3 ^ k₀ - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ padicValNat 2 (3 ^ k₀ - 1) := Nat.pow_le_pow_right (by norm_num) hℓ_pos
  have hpos : 3 ^ k₀ < 2 ^ A := by omega
  have hdiff_lt : 2 ^ A - 3 ^ k₀ < 4 * k₀ := by omega
  by_cases hk9 : 9 ≤ k₀
  · -- For `k₀ ≥ 9`: `4 * k₀ * 2^(k₀) < 3^(k₀) < 2^A` ⇒ `A = k₀ + ℓ'` with `2^ℓ' > 4 * k₀`,
    -- reducing directly to `TwoTorusCircuit.no_nontrivial_one_circuit_ineq`!
    have h4lt := four_mul_two_pow_lt_three_pow hk9
    have h2k_lt_2A : 2 ^ k₀ < 2 ^ A := by
      have : 2 ^ k₀ < 4 * k₀ * 2 ^ k₀ := by nlinarith [Nat.one_le_pow k₀ 2 (by norm_num)]
      omega
    have hk_lt_A : k₀ < A := by
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge
      omega
    set ℓ' := A - k₀
    have hℓ'_pos : 1 ≤ ℓ' := by omega
    have hA_eq : A = k₀ + ℓ' := by omega
    have h4_lt_2l' : 4 * k₀ < 2 ^ ℓ' := by
      have hmul : 4 * k₀ * 2 ^ k₀ < 2 ^ ℓ' * 2 ^ k₀ := by
        rw [← pow_add, add_comm ℓ' k₀, ← hA_eq]
        omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hceil : 2 ^ (k₀ + ℓ') - 3 ^ k₀ ≤ 2 ^ ℓ' - 1 := by
      rw [← hA_eq]; omega
    have h1 := no_nontrivial_one_circuit_ineq (by omega) hℓ'_pos (hA_eq ▸ hpos) hceil
    omega
  · -- Direct check for `k₀ ∈ {3, 4, 5, 6, 7, 8}`:
    -- `3^k₀ < 2^A < 3^k₀ + 4 * k₀` pins `A` uniquely and contradicts `heq`.
    have hA_pin : ∀ (k₀' A₀ : ℕ), 2 ^ (A₀ - 1) < 3 ^ k₀' → 3 ^ k₀' + 4 * k₀' ≤ 2 ^ A₀ →
        3 ^ k₀' < 2 ^ A → 2 ^ A - 3 ^ k₀' < 4 * k₀' → False := by
      intro k₀' A₀ hlo hhi h1 h2
      by_cases hlt : A < A₀
      · have : 2 ^ A ≤ 2 ^ (A₀ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ A₀ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    interval_cases k₀
    · -- k₀ = 3: `ℓ = 1`, `3^3 + 1 = 28` not a power of 2 (`16 < 28 < 32`).
      have hv : padicValNat 2 (3 ^ 3 - 1) = 1 := by
        rw [show (3 : ℕ) ^ 3 - 1 = 26 by norm_num]
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have h2 : 2 ^ 1 ∣ 26 := by decide
        have h4 : ¬ 2 ^ 2 ∣ 26 := by decide
        rw [Nat.padicValNat_def]
        have hge := (multiplicity_dvd_iff_le (by decide)).mp h2
        have hlt : ¬ 2 ≤ multiplicity 2 26 := fun h => h4 ((multiplicity_dvd_iff_le (by decide)).mpr h)
        omega
      rw [hv] at heq
      have h16 : 2 ^ 4 < 2 ^ A := by norm_num at heq ⊢; omega
      have h32 : 2 ^ A < 2 ^ 5 := by norm_num at heq ⊢; omega
      have hA_gt4 : 4 < A := by
        by_contra hle; push Not at hle
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hle; omega
      have hA_lt5 : A < 5 := by
        by_contra hge; push Not at hge
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge; omega
      omega
    · exact hA_pin 4 7 (by norm_num) (by norm_num) hpos hdiff_lt
    · -- k₀ = 5: `ℓ = 1`, `3^5 + 1 = 244` (`128 < 244 < 256`).
      have hv : padicValNat 2 (3 ^ 5 - 1) = 1 := by
        rw [show (3 : ℕ) ^ 5 - 1 = 242 by norm_num]
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have h2 : 2 ^ 1 ∣ 242 := by decide
        have h4 : ¬ 2 ^ 2 ∣ 242 := by decide
        rw [Nat.padicValNat_def]
        have hge := (multiplicity_dvd_iff_le (by decide)).mp h2
        have hlt : ¬ 2 ≤ multiplicity 2 242 := fun h => h4 ((multiplicity_dvd_iff_le (by decide)).mpr h)
        omega
      rw [hv] at heq
      have h128 : 2 ^ 7 < 2 ^ A := by norm_num at heq ⊢; omega
      have h256 : 2 ^ A < 2 ^ 8 := by norm_num at heq ⊢; omega
      have hA_gt7 : 7 < A := by
        by_contra hle; push Not at hle
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hle; omega
      have hA_lt8 : A < 8 := by
        by_contra hge; push Not at hge
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge; omega
      omega
    · exact hA_pin 6 10 (by norm_num) (by norm_num) hpos hdiff_lt
    · exact hA_pin 7 12 (by norm_num) (by norm_num) hpos hdiff_lt
    · exact hA_pin 8 13 (by norm_num) (by norm_num) hpos hdiff_lt

/-- **Corollary (`u = 1` unconditional second-run tightening for ALL `k₀ ≥ 3`):**
If `y = 2^(k₀) - 1` (`k₀ ≥ 3`) is followed by `a₁` clock-one steps after its first drop
`ℓ = padicValNat 2 (3^(k₀) - 1)`, then `2 * 2^(a₁ + 1 + ℓ) ≤ 3^(k₀) + (2^ℓ - 1)`. -/
theorem u1_second_run_m_ge_two {k₀ a₁ : ℕ} (hk₀ : 3 ≤ k₀)
    (hrun1 : ∀ j < a₁, syracuseVal (syracuseStep^[k₀ + j] (2 ^ k₀ - 1)) = 1) :
    let ℓ := padicValNat 2 (3 ^ k₀ - 1)
    2 * 2 ^ (a₁ + 1 + ℓ) ≤ 3 ^ k₀ + (2 ^ ℓ - 1) := by
  intro ℓ
  have hk₀_pos : 1 ≤ k₀ := by omega
  have hy_odd : Odd (2 ^ k₀ - 1) := by
    have : 2 ∣ 2 ^ k₀ := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := this
    refine ⟨t - 1, ?_⟩
    have : 1 ≤ t := by
      have : 2 ≤ 2 ^ k₀ := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk₀_pos)
      omega
    omega
  obtain ⟨hrun0, hend0, hclose0⟩ := u1_first_run hk₀_pos
  obtain ⟨_, u, m, _, _, hm_pos, hy_bot, hmain, _, _⟩ :=
    twoRun_diophantine_identity hy_odd hk₀_pos hrun0 hclose0 hrun1
  have hu1 : u = 1 := by
    have h2k : 1 ≤ 2 ^ k₀ := Nat.one_le_pow _ _ (by norm_num)
    have h : 1 * 2 ^ k₀ = u * 2 ^ k₀ := by omega
    exact (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ k₀) h).symm
  -- Identify `syracuseVal (syracuseStep^[k₀ - 1] (2^k₀ - 1)) - 1 = ℓ`.
  have hℓ_eq : syracuseVal (syracuseStep^[k₀ - 1] (2 ^ k₀ - 1)) - 1 = ℓ := by
    rw [hend0]
    have h3pos : 1 ≤ 3 ^ (k₀ - 1) := Nat.one_le_pow _ _ (by norm_num)
    have h3k_eq : 3 * (2 * 3 ^ (k₀ - 1) - 1) + 1 = 2 * (3 ^ k₀ - 1) := by
      have hpow : 3 ^ k₀ = 3 * 3 ^ (k₀ - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk₀_pos]
      omega
    unfold syracuseVal
    rw [h3k_eq]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hne : 3 ^ k₀ - 1 ≠ 0 := by
      have : 3 ^ 3 ≤ 3 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hk₀; omega
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) hne,
        Nat.multiplicity_self (by norm_num), ← Nat.padicValNat_def]
    omega
  rw [hu1, one_mul, hℓ_eq] at hmain
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    rw [hm1, one_mul] at hmain
    exact u1_no_m_eq_one hk₀ hmain
  have hm_ge2 : 2 ≤ m := by omega
  calc
    2 * 2 ^ (a₁ + 1 + ℓ) ≤ m * 2 ^ (a₁ + 1 + ℓ) := Nat.mul_le_mul_right _ hm_ge2
    _ = 3 ^ k₀ + (2 ^ ℓ - 1) := hmain

end SyracuseTwoRunLTE
end Langlands
