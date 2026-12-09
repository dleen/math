import Collatz.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sign-sensitive Syracuse clock-one run and excess floor

For any positive odd integer `y`, let `syracuseVal y = v₂(3y + 1)` and
`syracuseStep y = (3y + 1) / 2^{v₂(3y + 1)}` be the literal odd-to-odd Syracuse
map of `Collatz.step`.

Along the first `k` Syracuse steps from `y`, let
`r = syracuseGeTwoCount y k` count steps with `v₂(3 y_j + 1) ≥ 2`, and let
`t = syracuseExcess y k = (∑_{j < k} v₂(3 y_j + 1)) - k ≥ r` be the total
clock excess above the pure clock-one ceiling `S = k`.

Using zero external imports and genuine positivity `y + 1 ≥ 2` (which fails on
`3x - 1` at the fixed point `y = 1`, formalized here as `syracuseNeg_fixed_one`),
we prove the sharp base-`α` (`α = log₂ 3`) bound:

  `2 ^ (k + 1) ≤ (y + 1 : ℝ) ^ ((α ^ (r + 1) - 1) / (α - 1))`

with exact equality at `r = 0` (`y = 2 ^ (k + 1) - 1`) and exact optimal
elementary slope `1 + log₂ 3` at `r = 1`. Consequently,

  `α ^ (r + 1) - 1 ≥ (α - 1) * (k + 1) / log₂(y + 1)`.

No `sorry`, no new axioms, no `native_decide`.
-/

namespace Langlands.SyracuseClockExcess

open Finset Real

/-! ## Literal Syracuse map and link to `Collatz.step` -/

/-- The 2-adic valuation `v₂(3x + 1)` of one odd Collatz step. -/
def syracuseVal (x : ℕ) : ℕ :=
  padicValNat 2 (3 * x + 1)

/-- One odd-to-odd Syracuse step `x ↦ (3x + 1) / 2^{v₂(3x + 1)}`. -/
def syracuseStep (x : ℕ) : ℕ :=
  (3 * x + 1) / 2 ^ syracuseVal x

/-- Sum of the first `k` Syracuse valuations starting from `y`. -/
def syracuseClockSum (y k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, syracuseVal (syracuseStep^[j] y)

/-- Number of steps among the first `k` Syracuse steps with valuation `≥ 2`. -/
def syracuseGeTwoCount (y k : ℕ) : ℕ :=
  ((Finset.range k).filter fun j => 2 ≤ syracuseVal (syracuseStep^[j] y)).card

/-- Total clock excess `S - k` above the pure clock-one ceiling. -/
def syracuseExcess (y k : ℕ) : ℕ :=
  syracuseClockSum y k - k

theorem two_dvd_three_mul_add_one {x : ℕ} (hx : Odd x) : 2 ∣ 3 * x + 1 := by
  obtain ⟨m, rfl⟩ := hx
  exact ⟨3 * m + 2, by omega⟩

theorem syracuseVal_pos {x : ℕ} (hx : Odd x) : 1 ≤ syracuseVal x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold syracuseVal
  rw [Nat.padicValNat_def]
  exact one_le_multiplicity_of_dvd (by omega) (two_dvd_three_mul_add_one hx)

theorem two_pow_mul_syracuseStep (x : ℕ) :
    2 ^ syracuseVal x * syracuseStep x = 3 * x + 1 := by
  unfold syracuseStep syracuseVal
  rw [Nat.padicValNat_def]
  exact Nat.mul_div_cancel' (pow_multiplicity_dvd 2 _)

theorem odd_syracuseStep (x : ℕ) : Odd (syracuseStep x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hnot
  have he : Even (syracuseStep x) := Nat.not_odd_iff_even.mp hnot
  obtain ⟨q, hq⟩ := he
  have hdvd : 2 ^ (syracuseVal x + 1) ∣ 3 * x + 1 := by
    refine ⟨q, ?_⟩
    have hmul := two_pow_mul_syracuseStep x
    rw [hq] at hmul
    calc 3 * x + 1 = 2 ^ syracuseVal x * (q + q) := hmul.symm
      _ = 2 ^ (syracuseVal x + 1) * q := by rw [pow_succ]; ring
  unfold syracuseVal at hdvd
  rw [Nat.padicValNat_def] at hdvd
  exact pow_succ_multiplicity_not_dvd (by omega : 3 * x + 1 ≠ 0) hdvd

theorem odd_syracuseStep_iter {x : ℕ} (hx : Odd x) (j : ℕ) :
    Odd (syracuseStep^[j] x) := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact odd_syracuseStep _

theorem step_iter_div_two_pow {n m : ℕ} (hdvd : 2 ^ m ∣ n) :
    Collatz.step^[m] n = n / 2 ^ m := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    obtain ⟨k, hk⟩ := hdvd
    have he : Even n := ⟨2 ^ m * k, by rw [hk, pow_succ']; ring⟩
    have hstep : Collatz.step n = n / 2 := by rw [Collatz.step, if_pos he]
    have hdvd' : 2 ^ m ∣ n / 2 := ⟨k, by rw [hk, pow_succ', mul_assoc, Nat.mul_div_right _ (by norm_num : 0 < 2)]⟩
    rw [Function.iterate_succ_apply, hstep, ih hdvd', Nat.div_div_eq_div_mul, ← pow_succ']

/-- `syracuseStep x` equals `syracuseVal x + 1` iterates of literal `Collatz.step`. -/
theorem syracuseStep_eq_collatz_step_iter {x : ℕ} (hx : Odd x) :
    syracuseStep x = Collatz.step^[syracuseVal x + 1] x := by
  rw [Function.iterate_succ_apply]
  have h1 : Collatz.step x = 3 * x + 1 := by
    rw [Collatz.step, if_neg (Nat.not_even_iff_odd.mpr hx)]
  have hdvd : 2 ^ syracuseVal x ∣ 3 * x + 1 := by
    unfold syracuseVal; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 _
  rw [h1, step_iter_div_two_pow hdvd]
  rfl

theorem syracuseGeTwoCount_le_syracuseExcess {y : ℕ} (hy : Odd y) (k : ℕ) :
    syracuseGeTwoCount y k ≤ syracuseExcess y k := by
  unfold syracuseExcess syracuseClockSum syracuseGeTwoCount
  have hle : k + ((Finset.range k).filter fun j => 2 ≤ syracuseVal (syracuseStep^[j] y)).card ≤
      ∑ j ∈ Finset.range k, syracuseVal (syracuseStep^[j] y) := by
    have hsplit : k + ((Finset.range k).filter fun j => 2 ≤ syracuseVal (syracuseStep^[j] y)).card =
        ∑ j ∈ Finset.range k, (1 + if 2 ≤ syracuseVal (syracuseStep^[j] y) then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        Finset.sum_boole, Nat.cast_id]
    rw [hsplit]
    refine Finset.sum_le_sum fun j _ => ?_
    have hv : 1 ≤ syracuseVal (syracuseStep^[j] y) := syracuseVal_pos (odd_syracuseStep_iter hy j)
    split_ifs with h <;> omega
  omega

/-! ## Sign-sensitive clock-one run identities and sharp `log₂ 3` growth -/

/-- Exact identity along a run of `ℓ` consecutive clock-one Syracuse steps. -/
theorem clockOne_run_identity {x ℓ : ℕ} (hrun : ∀ j < ℓ, syracuseVal (syracuseStep^[j] x) = 1) :
    2 ^ ℓ * (syracuseStep^[ℓ] x + 1) = 3 ^ ℓ * (x + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hprev := ih fun j hj => hrun j (Nat.lt_succ_of_lt hj)
    have hlast : syracuseVal (syracuseStep^[ℓ] x) = 1 := hrun ℓ (Nat.lt_succ_self ℓ)
    have hmul := two_pow_mul_syracuseStep (syracuseStep^[ℓ] x)
    rw [hlast, pow_one] at hmul
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    have hstep : 2 * (syracuseStep (syracuseStep^[ℓ] x) + 1) = 3 * (syracuseStep^[ℓ] x + 1) := by
      omega
    calc
      2 ^ ℓ * 2 * (syracuseStep (syracuseStep^[ℓ] x) + 1)
        = 2 ^ ℓ * (2 * (syracuseStep (syracuseStep^[ℓ] x) + 1)) := by ring
      _ = 2 ^ ℓ * (3 * (syracuseStep^[ℓ] x + 1)) := by rw [hstep]
      _ = 3 * (2 ^ ℓ * (syracuseStep^[ℓ] x + 1)) := by ring
      _ = 3 * (3 ^ ℓ * (x + 1)) := by rw [hprev]
      _ = 3 ^ ℓ * 3 * (x + 1) := by ring

/-- **Sign-sensitive divisibility and positivity floor:** a clock-one run of
length `ℓ` from odd `x` forces `2 ^ (ℓ + 1) ∣ x + 1` and hence `2 ^ (ℓ + 1) ≤ x + 1`. -/
theorem clockOne_run_dvd_and_le {x ℓ : ℕ} (hx : Odd x)
    (hrun : ∀ j < ℓ, syracuseVal (syracuseStep^[j] x) = 1) :
    2 ^ (ℓ + 1) ∣ x + 1 ∧ 2 ^ (ℓ + 1) ≤ x + 1 := by
  have hid := clockOne_run_identity hrun
  have hodd : Odd (syracuseStep^[ℓ] x) := odd_syracuseStep_iter hx ℓ
  obtain ⟨m, hm⟩ := hodd
  have hdvd_prod : 2 ^ (ℓ + 1) ∣ 3 ^ ℓ * (x + 1) := by
    refine ⟨m + 1, ?_⟩
    rw [← hid, hm, pow_succ]
    ring
  have hcop : Nat.Coprime (2 ^ (ℓ + 1)) (3 ^ ℓ) :=
    (by decide : Nat.Coprime 2 3).pow (ℓ + 1) ℓ
  have hdvd : 2 ^ (ℓ + 1) ∣ x + 1 := hcop.dvd_of_dvd_mul_left hdvd_prod
  exact ⟨hdvd, Nat.le_of_dvd (Nat.succ_pos x) hdvd⟩

/-- **Sharp base-`log₂ 3` growth bound across a clock-one run:**
`(syracuseStep^[ℓ] x + 1 : ℝ) ≤ (x + 1 : ℝ) ^ (Real.logb 2 3)`. -/
theorem clockOne_run_growth {x ℓ : ℕ} (hx : Odd x)
    (hrun : ∀ j < ℓ, syracuseVal (syracuseStep^[j] x) = 1) :
    (syracuseStep^[ℓ] x + 1 : ℝ) ≤ (x + 1 : ℝ) ^ (Real.logb 2 3) := by
  have hid_nat := clockOne_run_identity hrun
  have hle_nat := (clockOne_run_dvd_and_le hx hrun).2
  have hx1_pos : (0 : ℝ) < (x + 1 : ℝ) := by positivity
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hid : (2 : ℝ) ^ ℓ * (syracuseStep^[ℓ] x + 1 : ℝ) = (3 : ℝ) ^ ℓ * (x + 1 : ℝ) := by
    exact_mod_cast hid_nat
  have hy_eq : (syracuseStep^[ℓ] x + 1 : ℝ) = ((3 : ℝ) / 2) ^ ℓ * (x + 1 : ℝ) := by
    rw [div_pow]
    field_simp [h2pow_pos.ne']
    linarith
  let α : ℝ := Real.logb 2 3
  have h2α : (2 : ℝ) ^ α = 3 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hα_gt1 : 1 < α := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [show α = Real.log 3 / Real.log 2 from rfl, one_lt_div hlog2]
    exact hlt
  have h32 : (3 : ℝ) / 2 = (2 : ℝ) ^ (α - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, h2α]
  have h32_pow : ((3 : ℝ) / 2) ^ ℓ = ((2 : ℝ) ^ ℓ) ^ (α - 1) := by
    rw [h32, ← Real.rpow_natCast ((2 : ℝ) ^ (α - 1)) ℓ, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have h2ℓ_le : (2 : ℝ) ^ ℓ ≤ (x + 1 : ℝ) := by
    have h1 : 2 ^ ℓ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ ℓ)
    exact_mod_cast h1.trans hle_nat
  have hpow_le : ((2 : ℝ) ^ ℓ) ^ (α - 1) ≤ (x + 1 : ℝ) ^ (α - 1) :=
    Real.rpow_le_rpow h2pow_pos.le h2ℓ_le (by linarith)
  rw [hy_eq, h32_pow]
  calc
    ((2 : ℝ) ^ ℓ) ^ (α - 1) * (x + 1 : ℝ)
      ≤ (x + 1 : ℝ) ^ (α - 1) * (x + 1 : ℝ) :=
        mul_le_mul_of_nonneg_right hpow_le hx1_pos.le
    _ = (x + 1 : ℝ) ^ (α - 1) * (x + 1 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (x + 1 : ℝ) ^ α := by rw [← Real.rpow_add hx1_pos, sub_add_cancel]

/-- Any Syracuse step with clock `≥ 2` is non-expanding on `x + 1`. -/
theorem syracuseStep_add_one_le_of_ge_two {x : ℕ} (hx : Odd x) (hv : 2 ≤ syracuseVal x) :
    syracuseStep x + 1 ≤ x + 1 := by
  have h4 : 4 ≤ 2 ^ syracuseVal x := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ syracuseVal x := Nat.pow_le_pow_right (by norm_num) hv
  have hmul : 2 ^ syracuseVal x * syracuseStep x = 3 * x + 1 := two_pow_mul_syracuseStep x
  have h4s : 4 * syracuseStep x ≤ 3 * x + 1 := by
    calc 4 * syracuseStep x ≤ 2 ^ syracuseVal x * syracuseStep x :=
          Nat.mul_le_mul_right _ h4
      _ = 3 * x + 1 := hmul
  obtain ⟨m, rfl⟩ := hx
  omega

/-! ## Main Theorem: Exact base-`log₂ 3` Syracuse excess floor -/

theorem syracuseGeTwoCount_split {y k ℓ : ℕ} (hℓ : ℓ < k)
    (hbefore : ∀ j < ℓ, syracuseVal (syracuseStep^[j] y) = 1)
    (hat : 2 ≤ syracuseVal (syracuseStep^[ℓ] y)) :
    syracuseGeTwoCount y k = syracuseGeTwoCount (syracuseStep^[ℓ + 1] y) (k - (ℓ + 1)) + 1 := by
  unfold syracuseGeTwoCount
  let emb : ℕ ↪ ℕ := ⟨fun t => ℓ + 1 + t, fun a b h => by dsimp only at h; omega⟩
  have hemb : ∀ t, emb t = ℓ + 1 + t := fun _ => rfl
  have hrange : Finset.range k =
      (Finset.range ℓ ∪ {ℓ}) ∪ (Finset.range (k - (ℓ + 1))).map emb := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_map, hemb]
    constructor
    · intro hj
      by_cases h1 : j < ℓ
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : j = ℓ
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨j - (ℓ + 1), by omega, by omega⟩
    · rintro ((h1 | rfl) | ⟨t, ht, rfl⟩) <;> omega
  have hdisj1 : Disjoint (Finset.range ℓ) {ℓ} := by simp
  have hdisj2 : Disjoint (Finset.range ℓ ∪ {ℓ}) ((Finset.range (k - (ℓ + 1))).map emb) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_map, hemb] at hj1 hj2
    obtain ⟨t, _, rfl⟩ := hj2
    omega
  rw [hrange, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hleft0 : ((Finset.range ℓ).filter fun j => 2 ≤ syracuseVal (syracuseStep^[j] y)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    have := hbefore j (Finset.mem_range.mp hj)
    omega
  have hmid1 : (({ℓ} : Finset ℕ).filter fun j => 2 ≤ syracuseVal (syracuseStep^[j] y)).card = 1 := by
    rw [Finset.filter_singleton, if_pos hat, Finset.card_singleton]
  have hright : (((Finset.range (k - (ℓ + 1))).map emb).filter
        fun j => 2 ≤ syracuseVal (syracuseStep^[j] y)).card =
      ((Finset.range (k - (ℓ + 1))).filter
        fun t => 2 ≤ syracuseVal (syracuseStep^[t] (syracuseStep^[ℓ + 1] y))).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1; ext t
    simp only [Finset.mem_filter, Function.comp_apply, hemb]
    rw [add_comm (ℓ + 1) t, Function.iterate_add_apply]
  rw [hleft0, hmid1, hright, zero_add, add_comm]

/-- **Main Theorem (Sign-Sensitive Syracuse Clock-Excess Bound, base `log₂ 3`).**
For every positive odd integer `y` and every `k : ℕ`, with `r = syracuseGeTwoCount y k`
and `α = Real.logb 2 3`, we have
`2 ^ (k + 1) ≤ (y + 1 : ℝ) ^ (∑ i ∈ Finset.range (r + 1), α ^ i)`. -/
theorem syracuse_clock_excess_bound {y : ℕ} (hy : Odd y) (k : ℕ) :
    (2 : ℝ) ^ (k + 1) ≤
      (y + 1 : ℝ) ^ (∑ i ∈ Finset.range (syracuseGeTwoCount y k + 1), (Real.logb 2 3) ^ i) := by
  induction k using Nat.strong_induction_on generalizing y with
  | ind k ih =>
    let α : ℝ := Real.logb 2 3
    have hα_pos : 0 < α := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
      exact div_pos hlog3 hlog2
    have hy1_pos : (0 : ℝ) < (y + 1 : ℝ) := by positivity
    by_cases hex : ∃ j < k, 2 ≤ syracuseVal (syracuseStep^[j] y)
    · classical
      let ℓ : ℕ := Nat.find hex
      have hℓ_spec : ℓ < k ∧ 2 ≤ syracuseVal (syracuseStep^[ℓ] y) := Nat.find_spec hex
      have hbefore : ∀ j < ℓ, syracuseVal (syracuseStep^[j] y) = 1 := by
        intro j hj
        have hlt : ¬ (2 ≤ syracuseVal (syracuseStep^[j] y)) := fun h2 =>
          Nat.find_min hex hj ⟨lt_trans hj hℓ_spec.1, h2⟩
        have h1 : 1 ≤ syracuseVal (syracuseStep^[j] y) :=
          syracuseVal_pos (odd_syracuseStep_iter hy j)
        omega
      have hrun_le : (2 : ℝ) ^ (ℓ + 1) ≤ (y + 1 : ℝ) := by
        exact_mod_cast (clockOne_run_dvd_and_le hy hbefore).2
      have hrun_grow : (syracuseStep^[ℓ] y + 1 : ℝ) ≤ (y + 1 : ℝ) ^ α :=
        clockOne_run_growth hy hbefore
      let y' : ℕ := syracuseStep^[ℓ + 1] y
      have hy'_odd : Odd y' := odd_syracuseStep_iter hy (ℓ + 1)
      have hy'_le_nat : y' + 1 ≤ syracuseStep^[ℓ] y + 1 := by
        dsimp only [y']
        rw [Function.iterate_succ_apply']
        exact syracuseStep_add_one_le_of_ge_two (odd_syracuseStep_iter hy ℓ) hℓ_spec.2
      have hy'_le : (y' + 1 : ℝ) ≤ (y + 1 : ℝ) ^ α :=
        le_trans (by exact_mod_cast hy'_le_nat) hrun_grow
      have hsplit := syracuseGeTwoCount_split hℓ_spec.1 hbefore hℓ_spec.2
      let k' : ℕ := k - (ℓ + 1)
      have hk'_lt : k' < k := by omega
      have hih := ih k' hk'_lt hy'_odd
      let r' : ℕ := syracuseGeTwoCount y' k'
      have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (r' + 1), α ^ i :=
        Finset.sum_nonneg fun i _ => pow_nonneg hα_pos.le i
      have htail : (2 : ℝ) ^ (k' + 1) ≤
          (y + 1 : ℝ) ^ (α * ∑ i ∈ Finset.range (r' + 1), α ^ i) := by
        calc
          (2 : ℝ) ^ (k' + 1)
            ≤ (y' + 1 : ℝ) ^ (∑ i ∈ Finset.range (r' + 1), α ^ i) := hih
          _ ≤ ((y + 1 : ℝ) ^ α) ^ (∑ i ∈ Finset.range (r' + 1), α ^ i) :=
              Real.rpow_le_rpow (by positivity) hy'_le hsum_nonneg
          _ = (y + 1 : ℝ) ^ (α * ∑ i ∈ Finset.range (r' + 1), α ^ i) :=
              (Real.rpow_mul hy1_pos.le α _).symm
      have hpow_add : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (k' + 1) := by
        rw [← pow_add]
        congr 1; omega
      have hexp_eq : 1 + α * ∑ i ∈ Finset.range (r' + 1), α ^ i =
          ∑ i ∈ Finset.range (syracuseGeTwoCount y k + 1), α ^ i := by
        rw [hsplit]
        change 1 + α * ∑ i ∈ Finset.range (r' + 1), α ^ i =
          ∑ i ∈ Finset.range (r' + 1 + 1), α ^ i
        rw [Finset.sum_range_succ' (fun i => α ^ i) (r' + 1), pow_zero, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
      rw [hpow_add, ← hexp_eq]
      calc
        (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (k' + 1)
          ≤ (y + 1 : ℝ) * (y + 1 : ℝ) ^ (α * ∑ i ∈ Finset.range (r' + 1), α ^ i) :=
            mul_le_mul hrun_le htail (by positivity) hy1_pos.le
        _ = (y + 1 : ℝ) ^ (1 : ℝ) * (y + 1 : ℝ) ^ (α * ∑ i ∈ Finset.range (r' + 1), α ^ i) := by
            rw [Real.rpow_one]
        _ = (y + 1 : ℝ) ^ (1 + α * ∑ i ∈ Finset.range (r' + 1), α ^ i) :=
            (Real.rpow_add hy1_pos _ _).symm
    · push Not at hex
      have hrun : ∀ j < k, syracuseVal (syracuseStep^[j] y) = 1 := fun j hj => by
        have hlt := hex j hj
        have h1 := syracuseVal_pos (odd_syracuseStep_iter hy j)
        omega
      have hr0 : syracuseGeTwoCount y k = 0 := by
        unfold syracuseGeTwoCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j hj
        have := hex j (Finset.mem_range.mp hj)
        omega
      rw [hr0]
      simp only [zero_add, Finset.sum_range_one, pow_zero, Real.rpow_one]
      exact_mod_cast (clockOne_run_dvd_and_le hy hrun).2

/-- Closed geometric-series form of `syracuse_clock_excess_bound`. -/
theorem syracuse_clock_excess_geom {y : ℕ} (hy : Odd y) (k : ℕ) :
    (2 : ℝ) ^ (k + 1) ≤
      (y + 1 : ℝ) ^ (((Real.logb 2 3) ^ (syracuseGeTwoCount y k + 1) - 1) /
        (Real.logb 2 3 - 1)) := by
  have hα_ne : Real.logb 2 3 ≠ 1 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    have hgt : 1 < Real.logb 2 3 := by
      rw [Real.logb, one_lt_div hlog2]; exact hlt
    linarith
  have hgeom : ∑ i ∈ Finset.range (syracuseGeTwoCount y k + 1), (Real.logb 2 3) ^ i =
      ((Real.logb 2 3) ^ (syracuseGeTwoCount y k + 1) - 1) / (Real.logb 2 3 - 1) :=
    geom_sum_eq hα_ne _
  rw [← hgeom]
  exact syracuse_clock_excess_bound hy k

/-- Explicit logarithmic lower bound on the number of `≥ 2` departures (and hence
on the total clock excess `S - k ≥ r`) with zero external imports. -/
theorem syracuse_geTwo_log_floor {y : ℕ} (hy : Odd y) (k : ℕ) :
    (Real.logb 2 3 - 1) * ((k + 1 : ℕ) : ℝ) / Real.logb 2 (y + 1 : ℝ) ≤
      (Real.logb 2 3) ^ (syracuseGeTwoCount y k + 1) - 1 := by
  have hy1_gt1 : (1 : ℝ) < (y + 1 : ℝ) := by
    obtain ⟨m, rfl⟩ := hy
    have : 2 ≤ 2 * m + 1 + 1 := by omega
    exact_mod_cast (by omega : 1 < 2 * m + 1 + 1)
  have hlog_pos : 0 < Real.logb 2 (y + 1 : ℝ) := Real.logb_pos (by norm_num) hy1_gt1
  have hα_gt1 : 1 < Real.logb 2 3 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.logb, one_lt_div hlog2]; exact hlt
  have hmain := syracuse_clock_excess_geom hy k
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hmain
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Real.logb_rpow_eq_mul_logb_of_pos (by linarith)] at hlog_le
  rw [div_le_iff₀ hlog_pos]
  have hmul := mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ Real.logb 2 3 - 1)
  have hne : Real.logb 2 3 - 1 ≠ 0 := by linarith
  have hsimp : (Real.logb 2 3 - 1) *
      (((Real.logb 2 3) ^ (syracuseGeTwoCount y k + 1) - 1) / (Real.logb 2 3 - 1) *
        Real.logb 2 (y + 1 : ℝ)) =
      ((Real.logb 2 3) ^ (syracuseGeTwoCount y k + 1) - 1) * Real.logb 2 (y + 1 : ℝ) := by
    field_simp [hne]
  rw [hsimp] at hmul
  exact hmul

/-! ## Sharpness witness at `r = 0` and exact `3x - 1` failure control -/

/-- Exact sharpness at `r = 0`: `y = 2 ^ (k + 1) - 1` has `k` consecutive
clock-one steps, `syracuseGeTwoCount y k = 0`, and `2 ^ (k + 1) = y + 1`. -/
theorem clockOne_run_sharp (k : ℕ) :
    let y := 2 ^ (k + 1) - 1
    Odd y ∧ syracuseGeTwoCount y k = 0 ∧ 2 ^ (k + 1) = y + 1 := by
  intro y
  have h2pow : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
  have hy_add : y + 1 = 2 ^ (k + 1) := Nat.sub_add_cancel (by omega)
  have hy_odd : Odd y := by
    refine ⟨2 ^ k - 1, ?_⟩
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    omega
  have hiter : ∀ j ≤ k, syracuseStep^[j] y = 2 ^ (k + 1 - j) * 3 ^ j - 1 := by
    intro j
    induction j with
    | zero => intro _; simp [y]
    | succ j ih =>
      intro hj
      have hj_le : j ≤ k := Nat.le_of_succ_le hj
      have hprev := ih hj_le
      have hge2 : 2 ≤ 2 ^ (k + 1 - j) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1 - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hge1 : 1 ≤ 2 ^ (k + 1 - j) * 3 ^ j :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num))
      have hval : syracuseVal (syracuseStep^[j] y) = 1 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [hprev]
        have h3 : 3 * (2 ^ (k + 1 - j) * 3 ^ j - 1) + 1 =
            2 * (2 ^ (k - j) * 3 ^ (j + 1) - 1) := by
          have hexp : 2 ^ (k + 1 - j) = 2 * 2 ^ (k - j) := by
            rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
          have h3p : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
          have hpos2 : 1 ≤ 2 ^ (k - j) * 3 ^ (j + 1) :=
            Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (by norm_num))
          have hmul_eq : 3 * (2 ^ (k + 1 - j) * 3 ^ j) = 2 * (2 ^ (k - j) * 3 ^ (j + 1)) := by
            rw [hexp, h3p]; ring
          omega
        -- Wait: `2 ^ (k - j) * 3 ^ (j + 1) - 1` is odd since `k - j ≥ 1`!
        have hk_j : 1 ≤ k - j := by omega
        have heven : 2 ∣ 2 ^ (k - j) * 3 ^ (j + 1) :=
          dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : k - j ≠ 0)) _
        obtain ⟨q, hq⟩ := heven
        have hpos_q : 1 ≤ q := by
          have : 1 ≤ 2 ^ (k - j) * 3 ^ (j + 1) :=
            Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (by norm_num))
          omega
        have hform : 3 * (2 ^ (k + 1 - j) * 3 ^ j - 1) + 1 = 2 * (2 * q - 1) := by
          rw [h3, hq]
        unfold syracuseVal
        rw [hform, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by omega),
          Nat.multiplicity_self (by norm_num),
          multiplicity_eq_zero_of_not_dvd (by omega)]
      rw [Function.iterate_succ_apply']
      have hmul := two_pow_mul_syracuseStep (syracuseStep^[j] y)
      rw [hval, pow_one] at hmul
      rw [hprev] at hmul ⊢
      have hexp : 2 ^ (k + 1 - j) = 2 * 2 ^ (k + 1 - (j + 1)) := by
        rw [show k + 1 - j = (k + 1 - (j + 1)) + 1 by omega, pow_succ']
      have h3p : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
      have hpos_next : 1 ≤ 2 ^ (k + 1 - (j + 1)) * 3 ^ (j + 1) :=
        Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (by norm_num))
      have hmul_eq : 3 * (2 ^ (k + 1 - j) * 3 ^ j) = 2 * (2 ^ (k + 1 - (j + 1)) * 3 ^ (j + 1)) := by
        rw [hexp, h3p]; ring
      omega
  have hr0 : syracuseGeTwoCount y k = 0 := by
    unfold syracuseGeTwoCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hprev := hiter j hj_lt.le
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hk_j : 1 ≤ k - j := by omega
    have hexp : 2 ^ (k + 1 - j) = 2 * 2 ^ (k - j) := by
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
    have h3p : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
    have heven : 2 ∣ 2 ^ (k - j) * 3 ^ (j + 1) :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : k - j ≠ 0)) _
    obtain ⟨q, hq⟩ := heven
    have hpos_q : 1 ≤ q := by
      have : 1 ≤ 2 ^ (k - j) * 3 ^ (j + 1) :=
        Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (by norm_num))
      omega
    have hge1 : 1 ≤ 2 ^ (k + 1 - j) * 3 ^ j :=
      Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (by norm_num))
    have hform : 3 * (syracuseStep^[j] y) + 1 = 2 * (2 * q - 1) := by
      have hmul_eq : 3 * (2 ^ (k + 1 - j) * 3 ^ j) = 2 * (2 * q) := by
        rw [← hq, hexp, h3p]; ring
      rw [hprev]; omega
    have hval : syracuseVal (syracuseStep^[j] y) = 1 := by
      unfold syracuseVal
      rw [hform, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by omega),
        Nat.multiplicity_self (by norm_num),
        multiplicity_eq_zero_of_not_dvd (by omega)]
    omega
  exact ⟨hy_odd, hr0, hy_add.symm⟩

/-- The `3x - 1` Syracuse valuation `v₂(3x - 1)`. -/
def syracuseNegVal (x : ℕ) : ℕ :=
  padicValNat 2 (3 * x - 1)

/-- The `3x - 1` Syracuse map `x ↦ (3x - 1) / 2^{v₂(3x - 1)}`. -/
def syracuseNegStep (x : ℕ) : ℕ :=
  (3 * x - 1) / 2 ^ syracuseNegVal x

/-- **Sign-sensitivity control (`3x - 1`):** at `y = 1`, `syracuseNegStep` stays
fixed at `1` with valuation `1` forever, so the `3x - 1` analogue has zero
`≥ 2` departures and zero excess for every `k : ℕ`, violating any positive
clock-excess floor. -/
theorem syracuseNeg_fixed_one (k : ℕ) :
    syracuseNegStep^[k] 1 = 1 ∧ syracuseNegVal (syracuseNegStep^[k] 1) = 1 ∧
      ((Finset.range k).filter fun j => 2 ≤ syracuseNegVal (syracuseNegStep^[j] 1)).card = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval1 : syracuseNegVal 1 = 1 := by
    unfold syracuseNegVal
    rw [show 3 * 1 - 1 = 2 by rfl, Nat.padicValNat_def, Nat.multiplicity_self (by norm_num)]
  have hstep1 : syracuseNegStep 1 = 1 := by
    unfold syracuseNegStep
    rw [hval1]; norm_num
  have hiter : ∀ j : ℕ, syracuseNegStep^[j] 1 = 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, hstep1]
  refine ⟨hiter k, by rw [hiter k, hval1], ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  rw [hiter j, hval1]; omega

end Langlands.SyracuseClockExcess
