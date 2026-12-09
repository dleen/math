import Langlands.SimonsTwoCircuit

/-!
# Unified open-circuit strict descent (`r ≤ 3`) and unconditional 3-circuit cycle exclusion

This file unifies the cycle side (`TwoTorusCircuit`, `SimonsTwoCircuit`) and the
non-descending orbit side (`SyracuseClockExcess`, `FIRST`) into a single open-chain
circuit theory directly on literal `syracuseStep` and `Collatz.step` — with **zero `sorry`**,
**zero `native_decide`**, and **zero Barina verification import**:

1. **Open circuit chain on `Odd ℕ`** (`circuitRiseStep`, `circuitDropStep`, `circuitNext`,
   `circuitRise`, `circuitDrop`, `circuitClock`):
   Starting from any odd `n ≥ 1`, one circuit runs `k = v₂(n + 1)` Syracuse steps
   (`k - 1` clock-one steps followed by a single drop `ℓ + 1 ≥ 2`) to the next bottom
   `circuitNext n = (a * 3^k - 1) / 2^ℓ`, where `n + 1 = a * 2^k` (`a ≥ 1` odd).
   On `r` consecutive circuits (`n_0 → n_1 → ... → n_r`), we prove:
   - Exact open product identity (`open_circuit_product_identity`):
     `2^(L_r) * n_r * ∏_{j < r} n_j = n_0 * ∏_{j < r} (a_j * 3^(k_j) - 1)`,
   - Open non-descending archimedean bound (`open_circuit_arch`):
     if `n_j ≥ n_0` for all `1 ≤ j ≤ r`, then `2^(K_r + L_r) * n_0^r < 3^(K_r) * (n_0 + 1)^r`
     (no contraction needed!), and when contracting (`3^(K_r) < 2^(K_r + L_r)`),
     `(2^(K_r + L_r) - 3^(K_r)) * (n_0 + 1) < r * 2^(K_r + L_r)`,
   - Open non-descending Rhin upper bound (`open_circuit_rhin_upper`):
     `n_0 + 1 < r * 2^824 * K_r^10`,
   - Open `SyracuseClockExcess` coupling (`open_circuit_rise_lower`):
     `2^(K_r) ≤ (n_0 + 1)^((α^r - 1) / (α - 1))` (`α = log₂ 3`),
   - Unconditional open effective finiteness (`open_circuit_effective_K_bound`):
     `2^(K_r) < (r * 2^824 * K_r^10)^((α^r - 1) / (α - 1))` for every `r ≥ 1`.
2. **Unconditional open-circuit strict descent for ALL `r ∈ {1, 2, 3}`**
   (`open_circuit_strict_descent`):
   For EVERY odd `n > 1` and `r ∈ {1, 2, 3}`, if `3^(circuitRise n r) < 2^(circuitClock n r)`,
   then `∃ j ∈ Finset.Icc 1 r, circuitNext^[j] n < n` (and hence `∃ s ∈ Finset.Icc 1 (circuitRise n r),
   syracuseStep^[s] n < n`).
   Proof architecture (zero Barina import):
   - Pure-integer tower bound `2^(25 * K) < (n + 1)^129` (via `3^5 = 243 < 256 = 2^8`, valid for all `r ≤ 3`),
   - Rhin kills `K ≥ 5120` (`open_threeCircuit_K_lt_5120`),
   - Two lower convergents of `log₂ 3` — `(84, 53)` (`K ∈ [52, 100]`, `B = 2^10`) and `(1054, 665)`
     (`K ∈ [68, 5200]`, `B = 2^13`) — kill all `K ∈ [52, 5119]` (`open_threeCircuit_K_le_51`),
   - A 51-case exact check `2^S ≤ 88 * (2^S - 3^K)` for `K ≤ 51` gives `n + 1 < 3 * 88 = 264` (`n ≤ 262`),
   - An exact 130-case kernel check on odd `3 ≤ n ≤ 262` finds zero non-descending contracting starts.
3. **Unconditional 3-circuit cycle exclusion (`no_three_circuit_cycle_syracuse`,
   `no_three_circuit_cycle_collatz`)**:
   As an immediate corollary of `open_circuit_strict_descent` at `r = 3` (re-deriving Steiner `r = 1`
   and Simons `r = 2` simultaneously!), every positive odd Syracuse cycle containing `1`, `2`, or `3`
   steps with `v₂ ≥ 2` is the trivial cycle `{1}` (`n = 1`, literal `Collatz.step^[3] 1 = 1`).
4. **Sharp `23/5` (`3x + 5`) denominator control (`rational_lap_23_5_sharp_control`)**:
   Shows that the `3x + 5` rational lap `23 → 37 → 29 → 23` (word `(2, 1), (1, 1)`) passes BOTH
   the unsharpened ceiling (`12 ≤ 16`) and the old `mod 2^(ℓ + 1)` sharpening (`44 ≤ 52`), and is
   rejected only by the iterated `q = 1` sharpening (`1100 ≤ 988` false).
-/

namespace Langlands
namespace OpenCircuitDescent

open Langlands.SyracuseClockExcess
open Langlands.TwoTorusCircuit
open Langlands.SimonsTwoCircuit

/-! ## Section 1: Open circuit map on odd natural numbers -/

/-- Rise length `k(n) = v₂(n + 1)` of the circuit starting at odd `n`. -/
def circuitRiseStep (n : ℕ) : ℕ := padicValNat 2 (n + 1)

/-- Odd parameter `a(n) = (n + 1) / 2^(k(n))` of the circuit starting at odd `n`. -/
def circuitParam (n : ℕ) : ℕ := (n + 1) / 2 ^ circuitRiseStep n

/-- Drop excess `ℓ(n) = v₂(a(n) * 3^(k(n)) - 1)` of the circuit starting at odd `n`. -/
def circuitDropStep (n : ℕ) : ℕ := padicValNat 2 (circuitParam n * 3 ^ circuitRiseStep n - 1)

/-- Next circuit bottom `n' = (a(n) * 3^(k(n)) - 1) / 2^(ℓ(n))`. -/
def circuitNext (n : ℕ) : ℕ :=
  (circuitParam n * 3 ^ circuitRiseStep n - 1) / 2 ^ circuitDropStep n

/-- Total rise steps `K_r = ∑_{j < r} k(n_j)`. -/
def circuitRise (n r : ℕ) : ℕ := ∑ j ∈ Finset.range r, circuitRiseStep (circuitNext^[j] n)

/-- Total drop excess `L_r = ∑_{j < r} ℓ(n_j)`. -/
def circuitDrop (n r : ℕ) : ℕ := ∑ j ∈ Finset.range r, circuitDropStep (circuitNext^[j] n)

/-- Total halvings `S_r = K_r + L_r`. -/
def circuitClock (n r : ℕ) : ℕ := circuitRise n r + circuitDrop n r

lemma circuitRiseStep_le_circuitRise {n r : ℕ} (hr : 1 ≤ r) :
    circuitRiseStep n ≤ circuitRise n r :=
  Finset.single_le_sum (f := fun j => circuitRiseStep (circuitNext^[j] n))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)

lemma circuitRiseStep_pos {n : ℕ} (hn : Odd n) : 1 ≤ circuitRiseStep n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n + 1 := by obtain ⟨t, rfl⟩ := hn; omega
  unfold circuitRiseStep; rw [Nat.padicValNat_def]
  exact one_le_multiplicity_of_dvd (by omega) h2dvd

lemma circuitParam_spec {n : ℕ} (_hn : Odd n) :
    Odd (circuitParam n) ∧ 1 ≤ circuitParam n ∧
    n + 1 = circuitParam n * 2 ^ circuitRiseStep n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ^ circuitRiseStep n ∣ n + 1 := by
    unfold circuitRiseStep; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 (n + 1)
  have hmul : circuitParam n * 2 ^ circuitRiseStep n = n + 1 := by
    unfold circuitParam; rw [mul_comm]; exact Nat.mul_div_cancel' hdvd
  have ha_pos : 1 ≤ circuitParam n := by
    by_contra h0; have : circuitParam n = 0 := by omega
    rw [this, zero_mul] at hmul; omega
  have ha_odd : Odd (circuitParam n) := by
    by_contra hnot
    have h2dvd : 2 ∣ circuitParam n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
    obtain ⟨t, ht⟩ := h2dvd
    have hpow : 2 ^ (circuitRiseStep n + 1) ∣ n + 1 :=
      ⟨t, by rw [← hmul, ht, pow_succ]; ring⟩
    have hle : circuitRiseStep n + 1 ≤ padicValNat 2 (n + 1) := by
      rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le (by omega)).mp hpow
    unfold circuitRiseStep at hle; omega
  exact ⟨ha_odd, ha_pos, hmul.symm⟩

lemma circuitNext_spec {n : ℕ} (hn : Odd n) :
    1 ≤ circuitDropStep n ∧
    Odd (circuitNext n) ∧ 1 ≤ circuitNext n ∧
    circuitParam n * 3 ^ circuitRiseStep n - 1 = 2 ^ circuitDropStep n * circuitNext n := by
  obtain ⟨ha_odd, ha_pos, _⟩ := circuitParam_spec hn
  have hk_pos : 1 ≤ circuitRiseStep n := circuitRiseStep_pos hn
  have h3_odd : Odd (3 ^ circuitRiseStep n) := Odd.pow (by decide)
  have hprod_odd : Odd (circuitParam n * 3 ^ circuitRiseStep n) := ha_odd.mul h3_odd
  have hprod_ge3 : 3 ≤ circuitParam n * 3 ^ circuitRiseStep n := by
    have : 3 ≤ 3 ^ circuitRiseStep n :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk_pos)
    nlinarith
  have h2dvd : 2 ∣ circuitParam n * 3 ^ circuitRiseStep n - 1 := by
    obtain ⟨t, ht⟩ := hprod_odd; omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hℓ_pos : 1 ≤ circuitDropStep n := by
    unfold circuitDropStep; rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd (by omega) h2dvd
  have hdvd : 2 ^ circuitDropStep n ∣ circuitParam n * 3 ^ circuitRiseStep n - 1 := by
    unfold circuitDropStep; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 _
  have hmul : 2 ^ circuitDropStep n * circuitNext n =
      circuitParam n * 3 ^ circuitRiseStep n - 1 := Nat.mul_div_cancel' hdvd
  have hn'_pos : 1 ≤ circuitNext n := by
    by_contra h0; have : circuitNext n = 0 := by omega
    rw [this, mul_zero] at hmul; omega
  have hn'_odd : Odd (circuitNext n) := by
    by_contra hnot
    have h2n' : 2 ∣ circuitNext n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
    obtain ⟨t, ht⟩ := h2n'
    have hpow : 2 ^ (circuitDropStep n + 1) ∣ circuitParam n * 3 ^ circuitRiseStep n - 1 :=
      ⟨t, by rw [← hmul, ht, pow_succ]; ring⟩
    have hle : circuitDropStep n + 1 ≤ circuitDropStep n := by
      conv_rhs => unfold circuitDropStep; rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le (by omega)).mp hpow
    omega
  exact ⟨hℓ_pos, hn'_odd, hn'_pos, hmul.symm⟩

lemma odd_circuitNext_iter {n : ℕ} (hn : Odd n) (j : ℕ) : Odd (circuitNext^[j] n) := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (circuitNext_spec ih).2.1

/-- Bridge between `circuitNext` and `syracuseStep`: one circuit equals `k = circuitRiseStep n`
Syracuse steps (`k - 1` clock-one steps followed by one step of valuation `ℓ + 1 ≥ 2`). -/
theorem circuitNext_eq_syracuseStep_iter {n : ℕ} (hn : Odd n) :
    (∀ j < circuitRiseStep n - 1, syracuseVal (syracuseStep^[j] n) = 1) ∧
    syracuseVal (syracuseStep^[circuitRiseStep n - 1] n) = circuitDropStep n + 1 ∧
    syracuseStep^[circuitRiseStep n] n = circuitNext n := by
  obtain ⟨ha_odd, ha_pos, hbot⟩ := circuitParam_spec hn
  obtain ⟨hℓ_pos, hn'_odd, _, htop⟩ := circuitNext_spec hn
  set k := circuitRiseStep n
  set a := circuitParam n
  set ℓ := circuitDropStep n
  have hk_pos : 1 ≤ k := circuitRiseStep_pos hn
  -- Induct on `j ≤ k - 1`: `syracuseStep^[j] n = a * 2^(k - j) * 3^j - 1`.
  have hstep_one : ∀ u p q : ℕ, 1 ≤ u → 2 ≤ p →
      syracuseVal (u * 2 ^ p * 3 ^ q - 1) = 1 ∧
      syracuseStep (u * 2 ^ p * 3 ^ q - 1) = u * 2 ^ (p - 1) * 3 ^ (q + 1) - 1 := by
    intro u p q hu hp
    have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2pm1 : 2 ≤ 2 ^ (p - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3q : 1 ≤ 3 ^ q := Nat.one_le_pow _ _ (by norm_num)
    have h3q1 : 1 ≤ 3 ^ (q + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpos1 : 1 ≤ u * 2 ^ p * 3 ^ q :=
      Nat.mul_pos (Nat.mul_pos hu (by positivity)) h3q
    have hpos2 : 2 ≤ u * 2 ^ (p - 1) * 3 ^ (q + 1) :=
      calc 2 ≤ 1 * 2 * 1 := by norm_num
      _ ≤ u * 2 ^ (p - 1) * 3 ^ (q + 1) := Nat.mul_le_mul (Nat.mul_le_mul hu h2pm1) h3q1
    have h3eq : 3 * (u * 2 ^ p * 3 ^ q - 1) + 1 = 2 * (u * 2 ^ (p - 1) * 3 ^ (q + 1) - 1) := by
      have hmul : 3 * (u * 2 ^ p * 3 ^ q) = 2 * (u * 2 ^ (p - 1) * 3 ^ (q + 1)) := by
        rw [h2p, pow_succ']; ring
      omega
    have hodd_q : ¬ 2 ∣ (u * 2 ^ (p - 1) * 3 ^ (q + 1) - 1) := by
      have h2d : 2 ∣ u * 2 ^ (p - 1) * 3 ^ (q + 1) := by
        have : 2 ∣ 2 ^ (p - 1) := dvd_pow_self 2 (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this u) _
      obtain ⟨t, ht⟩ := h2d; rw [ht] at hpos2 ⊢; omega
    have hval : syracuseVal (u * 2 ^ p * 3 ^ q - 1) = 1 := by
      unfold syracuseVal; rw [h3eq]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by omega),
          Nat.multiplicity_self (by norm_num),
          multiplicity_eq_zero_of_not_dvd hodd_q, add_zero]
    have hstep : syracuseStep (u * 2 ^ p * 3 ^ q - 1) = u * 2 ^ (p - 1) * 3 ^ (q + 1) - 1 := by
      unfold syracuseStep; rw [h3eq, hval, pow_one, Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨hval, hstep⟩
  have hiter : ∀ j ≤ k - 1, syracuseStep^[j] n = a * 2 ^ (k - j) * 3 ^ j - 1 := by
    intro j hj
    induction j with
    | zero => simp; omega
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hst := (hstep_one a (k - j) j ha_pos (by omega)).2
      rw [show k - j - 1 = k - (j + 1) by omega] at hst
      exact hst
  have hrun : ∀ j < k - 1, syracuseVal (syracuseStep^[j] n) = 1 := by
    intro j hj
    rw [hiter j (by omega)]
    exact (hstep_one a (k - j) j ha_pos (by omega)).1
  have hend : syracuseStep^[k - 1] n = a * 2 * 3 ^ (k - 1) - 1 := by
    have h := hiter (k - 1) le_rfl
    rw [show k - (k - 1) = 1 by omega, pow_one] at h
    exact h
  have h3_end : 3 * (a * 2 * 3 ^ (k - 1) - 1) + 1 = 2 ^ (ℓ + 1) * circuitNext n := by
    have h3pos : 1 ≤ a * 3 ^ k := Nat.mul_pos ha_pos (by positivity)
    have hpow3 : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk_pos]
    have hpos_end : 1 ≤ a * 2 * 3 ^ (k - 1) := by
      have : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num); nlinarith
    have hmul : 3 * (a * 2 * 3 ^ (k - 1) - 1) + 1 = 2 * (a * 3 ^ k - 1) := by
      have : 3 * (a * 2 * 3 ^ (k - 1)) = 2 * (a * 3 ^ k) := by rw [hpow3]; ring
      omega
    rw [hmul, htop, pow_succ']; ring
  have hval_end : syracuseVal (syracuseStep^[k - 1] n) = ℓ + 1 := by
    rw [hend]; unfold syracuseVal; rw [h3_end]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2ndvd : ¬ 2 ∣ circuitNext n := by obtain ⟨t, ht⟩ := hn'_odd; omega
    have hn'_pos : 0 < circuitNext n := (circuitNext_spec hn).2.2.1
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (by positivity) hn'_pos.ne',
        Nat.multiplicity_prime_pow,
        multiplicity_eq_zero_of_not_dvd h2ndvd, add_zero]
  have hnext : syracuseStep^[k] n = circuitNext n := by
    have hstep : syracuseStep^[k] n = syracuseStep (syracuseStep^[k - 1] n) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos]
      exact Function.iterate_succ_apply' syracuseStep (k - 1) n
    rw [hstep, hend]; unfold syracuseStep
    rw [h3_end, show syracuseVal (a * 2 * 3 ^ (k - 1) - 1) = ℓ + 1 by rwa [← hend],
        Nat.mul_div_cancel_left _ (by positivity)]
  exact ⟨hrun, hval_end, hnext⟩

/-- Multi-circuit bridge to `syracuseStep`: `r` circuits equal `circuitRise n r` Syracuse steps,
containing exactly `r` steps with `v₂ ≥ 2` and total halvings `circuitClock n r`. -/
theorem circuitNext_iter_eq_syracuse {n : ℕ} (hn : Odd n) (r : ℕ) :
    syracuseStep^[circuitRise n r] n = circuitNext^[r] n ∧
    syracuseGeTwoCount n (circuitRise n r) = r ∧
    syracuseClockSum n (circuitRise n r) = circuitClock n r := by
  induction r with
  | zero =>
    simp [circuitRise, circuitDrop, circuitClock, syracuseGeTwoCount, syracuseClockSum]
  | succ r ih =>
    obtain ⟨hiter, hge2, hclk⟩ := ih
    set nr := circuitNext^[r] n with hnr_def
    have hnr_odd : Odd nr := odd_circuitNext_iter hn r
    obtain ⟨hrun, hval_end, hnext⟩ := circuitNext_eq_syracuseStep_iter hnr_odd
    set kr := circuitRiseStep nr
    set ℓr := circuitDropStep nr
    have hkr_pos : 1 ≤ kr := circuitRiseStep_pos hnr_odd
    have hrise : circuitRise n (r + 1) = circuitRise n r + kr := by
      simp [circuitRise, Finset.sum_range_succ, kr, hnr_def]
    have hdrop : circuitDrop n (r + 1) = circuitDrop n r + ℓr := by
      simp [circuitDrop, Finset.sum_range_succ, ℓr, hnr_def]
    have hiter' : syracuseStep^[circuitRise n (r + 1)] n = circuitNext^[r + 1] n := by
      rw [hrise, add_comm, Function.iterate_add_apply, hiter, hnext, Function.iterate_succ_apply']
    have hge2' : syracuseGeTwoCount n (circuitRise n (r + 1)) = r + 1 := by
      rw [hrise]
      unfold syracuseGeTwoCount at hge2 ⊢
      have hsplit :
          (Finset.range (circuitRise n r + kr)).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] n)) =
            ((Finset.range (circuitRise n r)).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] n))) ∪
              {circuitRise n r + (kr - 1)} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hjlt, hjge⟩
          by_cases hlt : j < circuitRise n r
          · exact Or.inl ⟨hlt, hjge⟩
          · right
            have hshift : syracuseStep^[j] n = syracuseStep^[j - circuitRise n r] nr := by
              rw [← hiter, ← Function.iterate_add_apply]; congr 1; omega
            rw [hshift] at hjge
            by_cases hlast : j - circuitRise n r < kr - 1
            · have := hrun (j - circuitRise n r) hlast; omega
            · omega
        · rintro (⟨hlt, hge⟩ | rfl)
          · exact ⟨by omega, hge⟩
          · refine ⟨by omega, ?_⟩
            rw [add_comm, Function.iterate_add_apply, hiter, hval_end]
            have := (circuitNext_spec hnr_odd).1; omega
      rw [hsplit, Finset.card_union_of_disjoint]
      · rw [hge2, Finset.card_singleton]
      · rw [Finset.disjoint_singleton_right]
        simp
    have hclk' : syracuseClockSum n (circuitRise n (r + 1)) = circuitClock n (r + 1) := by
      rw [hrise]
      unfold syracuseClockSum at hclk ⊢
      rw [Finset.sum_range_add, hclk]
      have hsum_last :
          (∑ x ∈ Finset.range kr, syracuseVal (syracuseStep^[circuitRise n r + x] n)) = kr + ℓr := by
        have hkr_eq : kr = (kr - 1) + 1 := (Nat.sub_add_cancel hkr_pos).symm
        conv_lhs => rw [hkr_eq, Finset.sum_range_succ]
        have hhead :
            ∑ x ∈ Finset.range (kr - 1), syracuseVal (syracuseStep^[circuitRise n r + x] n) =
              kr - 1 := by
          calc
            ∑ x ∈ Finset.range (kr - 1), syracuseVal (syracuseStep^[circuitRise n r + x] n)
                = ∑ _x ∈ Finset.range (kr - 1), 1 := by
                  refine Finset.sum_congr rfl fun x hx => ?_
                  rw [Finset.mem_range] at hx
                  rw [add_comm, Function.iterate_add_apply, hiter]
                  exact hrun x hx
            _ = kr - 1 := by simp
        have htail : syracuseVal (syracuseStep^[circuitRise n r + (kr - 1)] n) = ℓr + 1 := by
          rw [add_comm, Function.iterate_add_apply, hiter, hval_end]
        rw [hhead, htail]; omega
      rw [hsum_last]
      unfold circuitClock at hclk ⊢
      rw [hrise, hdrop]; omega
    exact ⟨hiter', hge2', hclk'⟩

/-! ## Section 2: Open product identity, non-descending bounds, and general-`r` effective finiteness -/

/-- **Exact open `r`-circuit product identity:**
`2^(L_r) * n_r * ∏_{j < r} n_j = n_0 * ∏_{j < r} (a_j * 3^(k_j) - 1)`. -/
theorem open_circuit_product_identity {n : ℕ} (hn : Odd n) (r : ℕ) :
    2 ^ circuitDrop n r * circuitNext^[r] n *
        (∏ j ∈ Finset.range r, circuitNext^[j] n) =
      n * ∏ j ∈ Finset.range r,
        (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1) := by
  induction r with
  | zero => simp [circuitDrop]
  | succ r ih =>
    have hnr_odd : Odd (circuitNext^[r] n) := odd_circuitNext_iter hn r
    have htop := (circuitNext_spec hnr_odd).2.2.2
    have hdrop : circuitDrop n (r + 1) = circuitDrop n r + circuitDropStep (circuitNext^[r] n) := by
      simp [circuitDrop, Finset.sum_range_succ]
    rw [hdrop, pow_add, Finset.prod_range_succ, Finset.prod_range_succ,
        Function.iterate_succ_apply']
    calc
      2 ^ circuitDrop n r * 2 ^ circuitDropStep (circuitNext^[r] n) *
          circuitNext (circuitNext^[r] n) *
          ((∏ x ∈ Finset.range r, circuitNext^[x] n) * circuitNext^[r] n)
          = (2 ^ circuitDrop n r * circuitNext^[r] n *
              ∏ x ∈ Finset.range r, circuitNext^[x] n) *
            (2 ^ circuitDropStep (circuitNext^[r] n) * circuitNext (circuitNext^[r] n)) := by ring
      _ = (n * ∏ x ∈ Finset.range r,
              (circuitParam (circuitNext^[x] n) * 3 ^ circuitRiseStep (circuitNext^[x] n) - 1)) *
            (circuitParam (circuitNext^[r] n) * 3 ^ circuitRiseStep (circuitNext^[r] n) - 1) := by
            rw [ih, htop]
      _ = n * ((∏ x ∈ Finset.range r,
              (circuitParam (circuitNext^[x] n) * 3 ^ circuitRiseStep (circuitNext^[x] n) - 1)) *
            (circuitParam (circuitNext^[r] n) * 3 ^ circuitRiseStep (circuitNext^[r] n) - 1)) := by ring

/-- **Open non-descending archimedean bound (Theorem U1):**
If `r ≥ 1` and `n ≤ circuitNext^[j] n` for all `1 ≤ j ≤ r`, then:
1. `2^(circuitClock n r) * n^r < 3^(circuitRise n r) * (n + 1)^r` (no contraction needed!),
2. If moreover contracting (`3^(circuitRise n r) < 2^(circuitClock n r)`), then
   `(2^(circuitClock n r) - 3^(circuitRise n r)) * (n + 1) < r * 2^(circuitClock n r)`. -/
theorem open_circuit_arch {n r : ℕ} (hn : Odd n) (hr : 1 ≤ r)
    (hnd : ∀ j ∈ Finset.Icc 1 r, n ≤ circuitNext^[j] n) :
    2 ^ circuitClock n r * n ^ r < 3 ^ circuitRise n r * (n + 1) ^ r ∧
    (3 ^ circuitRise n r < 2 ^ circuitClock n r →
      (2 ^ circuitClock n r - 3 ^ circuitRise n r) * (n + 1) < r * 2 ^ circuitClock n r) := by
  have hn_pos : 1 ≤ n := by obtain ⟨t, rfl⟩ := hn; omega
  have hnd_all : ∀ j ∈ Finset.range r, n ≤ circuitNext^[j] n := by
    intro j hj
    rw [Finset.mem_range] at hj
    cases j with
    | zero => simp
    | succ j => exact hnd (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hnr_ge : n ≤ circuitNext^[r] n := hnd r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
  -- Step 1: `∏ (a_j * 3^(k_j) - 1) < 3^(K_r) * ∏ a_j` (strict since `r ≥ 1`).
  have hprod_lt :
      ∏ j ∈ Finset.range r,
          (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1) <
        ∏ j ∈ Finset.range r,
          (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n)) := by
    have hpos : ∀ j ∈ Finset.range r,
        0 < circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1 := by
      intro j _
      have hj_odd := odd_circuitNext_iter hn j
      rw [(circuitNext_spec hj_odd).2.2.2]
      exact Nat.mul_pos (by positivity) (circuitNext_spec hj_odd).2.2.1
    have hlt : ∀ j ∈ Finset.range r,
        circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1 <
        circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) := by
      intro j _
      have hj_odd := odd_circuitNext_iter hn j
      have h1 : 1 ≤ circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) :=
        Nat.mul_pos (circuitParam_spec hj_odd).2.1 (by positivity)
      omega
    have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr hr
    rw [← Finset.mul_prod_erase (Finset.range r) _ h0,
        ← Finset.mul_prod_erase (Finset.range r) _ h0]
    have hle_rest :
        ∏ j ∈ (Finset.range r).erase 0,
          (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1) ≤
        ∏ j ∈ (Finset.range r).erase 0,
          (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n)) :=
      Finset.prod_le_prod' fun j hj => (hlt j (Finset.mem_of_mem_erase hj)).le
    have hpos_rest :
        0 < ∏ j ∈ (Finset.range r).erase 0,
          (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1) :=
      Finset.prod_pos fun j hj => hpos j (Finset.mem_of_mem_erase hj)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_rest)
      (Nat.mul_lt_mul_of_pos_right (hlt 0 h0) (lt_of_lt_of_le hpos_rest hle_rest))
  -- Step 2: `n^r * ∏ (a_j * 2^(k_j)) ≤ (n + 1)^r * ∏ n_j`.
  have hmin_step : ∀ j ∈ Finset.range r,
      n * (circuitParam (circuitNext^[j] n) * 2 ^ circuitRiseStep (circuitNext^[j] n)) ≤
        (n + 1) * circuitNext^[j] n := by
    intro j hj
    have hj_odd := odd_circuitNext_iter hn j
    rw [← (circuitParam_spec hj_odd).2.2]
    have hle := hnd_all j hj
    nlinarith
  have hprod_min :
      n ^ r * (∏ j ∈ Finset.range r,
          (circuitParam (circuitNext^[j] n) * 2 ^ circuitRiseStep (circuitNext^[j] n))) ≤
        (n + 1) ^ r * (∏ j ∈ Finset.range r, circuitNext^[j] n) := by
    have h := Finset.prod_le_prod' hmin_step
    have hL : ∏ j ∈ Finset.range r,
          (n * (circuitParam (circuitNext^[j] n) * 2 ^ circuitRiseStep (circuitNext^[j] n))) =
        n ^ r * ∏ j ∈ Finset.range r,
          (circuitParam (circuitNext^[j] n) * 2 ^ circuitRiseStep (circuitNext^[j] n)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hR : ∏ j ∈ Finset.range r, ((n + 1) * circuitNext^[j] n) =
        (n + 1) ^ r * ∏ j ∈ Finset.range r, circuitNext^[j] n := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rwa [hL, hR] at h
  have hprod_a_pos : 0 < ∏ j ∈ Finset.range r, circuitParam (circuitNext^[j] n) :=
    Finset.prod_pos fun j _ => (circuitParam_spec (odd_circuitNext_iter hn j)).2.1
  have hprod_2 :
      ∏ j ∈ Finset.range r,
          (circuitParam (circuitNext^[j] n) * 2 ^ circuitRiseStep (circuitNext^[j] n)) =
        (∏ j ∈ Finset.range r, circuitParam (circuitNext^[j] n)) * 2 ^ circuitRise n r := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  have hprod_3 :
      ∏ j ∈ Finset.range r,
          (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n)) =
        (∏ j ∈ Finset.range r, circuitParam (circuitNext^[j] n)) * 3 ^ circuitRise n r := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  have hmul_all :
      (2 ^ circuitClock n r * n ^ r) * (n * ∏ j ∈ Finset.range r, circuitParam (circuitNext^[j] n)) <
        (3 ^ circuitRise n r * (n + 1) ^ r) *
          (n * ∏ j ∈ Finset.range r, circuitParam (circuitNext^[j] n)) := by
    calc
      (2 ^ circuitClock n r * n ^ r) *
          (n * ∏ j ∈ Finset.range r, circuitParam (circuitNext^[j] n))
          = (2 ^ circuitDrop n r * n) *
              (n ^ r * ((∏ j ∈ Finset.range r, circuitParam (circuitNext^[j] n)) *
                2 ^ circuitRise n r)) := by
            unfold circuitClock; rw [pow_add]; ring
      _ = (2 ^ circuitDrop n r * n) *
              (n ^ r * ∏ j ∈ Finset.range r,
                (circuitParam (circuitNext^[j] n) * 2 ^ circuitRiseStep (circuitNext^[j] n))) := by
            rw [← hprod_2]
      _ ≤ (2 ^ circuitDrop n r * n) *
              ((n + 1) ^ r * ∏ j ∈ Finset.range r, circuitNext^[j] n) :=
            Nat.mul_le_mul_left _ hprod_min
      _ ≤ (2 ^ circuitDrop n r * circuitNext^[r] n) *
              ((n + 1) ^ r * ∏ j ∈ Finset.range r, circuitNext^[j] n) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnr_ge)
      _ = (n + 1) ^ r *
              (2 ^ circuitDrop n r * circuitNext^[r] n *
                ∏ j ∈ Finset.range r, circuitNext^[j] n) := by ring
      _ = (n + 1) ^ r *
              (n * ∏ j ∈ Finset.range r,
                (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1)) := by
            rw [open_circuit_product_identity hn r]
      _ < (n + 1) ^ r *
              (n * ∏ j ∈ Finset.range r,
                (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_left hprod_lt hn_pos) (by positivity)
      _ = (3 ^ circuitRise n r * (n + 1) ^ r) *
              (n * ∏ j ∈ Finset.range r, circuitParam (circuitNext^[j] n)) := by
            rw [hprod_3]; ring
  have harch : 2 ^ circuitClock n r * n ^ r < 3 ^ circuitRise n r * (n + 1) ^ r :=
    Nat.lt_of_mul_lt_mul_right hmul_all
  refine ⟨harch, fun hD_pos => ?_⟩
  -- Same `(n + 1)^r - n^r ≤ r * (n + 1)^(r - 1)` step as `mCircuit_minBottom_arch_bound`.
  have hpow_diff : (n + 1) ^ r - n ^ r ≤ r * (n + 1) ^ (r - 1) := by
    have hgen : ∀ t : ℕ, (n + 1) ^ t - n ^ t ≤ t * (n + 1) ^ (t - 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        cases t with
        | zero => simp
        | succ t =>
          have hle1 : n ^ (t + 1) ≤ (n + 1) ^ (t + 1) := Nat.pow_le_pow_left (by omega) _
          have hle2 : n ^ (t + 2) ≤ (n + 1) ^ (t + 2) := Nat.pow_le_pow_left (by omega) _
          have hstep :
              (n + 1) ^ (t + 2) - n ^ (t + 2) =
                (n + 1) ^ (t + 1) + n * ((n + 1) ^ (t + 1) - n ^ (t + 1)) := by
            zify [hle1, hle2]; rw [pow_succ, pow_succ]; ring
          rw [hstep]
          have hmul : n * ((n + 1) ^ (t + 1) - n ^ (t + 1)) ≤
              (n + 1) * ((t + 1) * (n + 1) ^ t) := Nat.mul_le_mul (by omega) ih
          have hrhs : (n + 1) ^ (t + 1) + (n + 1) * ((t + 1) * (n + 1) ^ t) =
              (t + 1 + 1) * (n + 1) ^ (t + 1 + 1 - 1) := by
            simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring
          omega
    exact hgen r
  have hle : n ^ r ≤ (n + 1) ^ r := Nat.pow_le_pow_left (by omega) r
  have hle2 : 3 ^ circuitRise n r * (n + 1) ^ r ≤ 2 ^ circuitClock n r * (n + 1) ^ r :=
    Nat.mul_le_mul_right _ hD_pos.le
  have hle3 : 2 ^ circuitClock n r * n ^ r ≤ 2 ^ circuitClock n r * (n + 1) ^ r :=
    Nat.mul_le_mul_left _ hle
  have hD_mul :
      (2 ^ circuitClock n r - 3 ^ circuitRise n r) * (n + 1) ^ r <
        2 ^ circuitClock n r * ((n + 1) ^ r - n ^ r) := by
    rw [Nat.sub_mul, Nat.mul_sub]; omega
  have hD_step :
      (2 ^ circuitClock n r - 3 ^ circuitRise n r) * (n + 1) * (n + 1) ^ (r - 1) <
        r * 2 ^ circuitClock n r * (n + 1) ^ (r - 1) := by
    have hpow_r : (n + 1) ^ r = (n + 1) * (n + 1) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    calc
      (2 ^ circuitClock n r - 3 ^ circuitRise n r) * (n + 1) * (n + 1) ^ (r - 1)
          = (2 ^ circuitClock n r - 3 ^ circuitRise n r) * (n + 1) ^ r := by
            rw [mul_assoc, ← hpow_r]
      _ < 2 ^ circuitClock n r * ((n + 1) ^ r - n ^ r) := hD_mul
      _ ≤ 2 ^ circuitClock n r * (r * (n + 1) ^ (r - 1)) := Nat.mul_le_mul_left _ hpow_diff
      _ = r * 2 ^ circuitClock n r * (n + 1) ^ (r - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hD_step

/-- **Open non-descending Rhin upper bound:** `n + 1 < r * 2^824 * (circuitRise n r)^10`. -/
theorem open_circuit_rhin_upper {n r : ℕ} (hn : Odd n) (hr : 1 ≤ r)
    (hnd : ∀ j ∈ Finset.Icc 1 r, n ≤ circuitNext^[j] n)
    (hc : 3 ^ circuitRise n r < 2 ^ circuitClock n r) :
    n + 1 < r * 2 ^ 824 * (circuitRise n r) ^ 10 := by
  have hK_pos : 1 ≤ circuitRise n r :=
    le_trans (circuitRiseStep_pos hn) (circuitRiseStep_le_circuitRise hr)
  have hrhin :=
    Collatz.RhinExplicit.linFormHyp_rhin10_unitLcm_all_positive 1 le_rfl
      (circuitRise n r) (circuitClock n r) hK_pos hc
  have harch := (open_circuit_arch hn hr hnd).2 hc
  have hmul :
      (2 ^ circuitClock n r - 3 ^ circuitRise n r) * (n + 1) <
        (2 ^ circuitClock n r - 3 ^ circuitRise n r) *
          (r * 2 ^ 824 * (circuitRise n r) ^ 10) := by
    calc
      (2 ^ circuitClock n r - 3 ^ circuitRise n r) * (n + 1)
          < r * 2 ^ circuitClock n r := harch
      _ ≤ r * (2 ^ 824 * (circuitRise n r) ^ 10 *
            (2 ^ circuitClock n r - 3 ^ circuitRise n r)) := Nat.mul_le_mul_left r hrhin
      _ = (2 ^ circuitClock n r - 3 ^ circuitRise n r) *
            (r * 2 ^ 824 * (circuitRise n r) ^ 10) := by
            rw [← mul_assoc, ← mul_assoc, mul_comm (r * 2 ^ 824 * (circuitRise n r) ^ 10)]
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Open `SyracuseClockExcess` coupling:** `2^(K_r) ≤ (n + 1)^((α^r - 1) / (α - 1))`. -/
theorem open_circuit_rise_lower {n r : ℕ} (hn : Odd n) (hr : 1 ≤ r) :
    let α := Real.logb 2 3
    (2 : ℝ) ^ circuitRise n r ≤ ((n : ℝ) + 1) ^ ((α ^ r - 1) / (α - 1)) := by
  intro α
  obtain ⟨hiter, hge2, _⟩ := circuitNext_iter_eq_syracuse hn r
  have hK_pos : 1 ≤ circuitRise n r :=
    le_trans (circuitRiseStep_pos hn) (circuitRiseStep_le_circuitRise hr)
  -- The first `K_r - 1` Syracuse steps contain exactly `r - 1` steps with `v₂ ≥ 2`
  -- because step `K_r - 1` is the closing drop of circuit `r - 1` (`v₂ ≥ 2`).
  have hge2_pred : syracuseGeTwoCount n (circuitRise n r - 1) = r - 1 := by
    have hK_eq : circuitRise n r = (circuitRise n r - 1) + 1 := (Nat.sub_add_cancel hK_pos).symm
    -- Step `K_r - 1` is the last step of circuit `r - 1`, so its valuation is `≥ 2`.
    have hlast_ge2 : 2 ≤ syracuseVal (syracuseStep^[circuitRise n r - 1] n) := by
      have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
      have hrise_r : circuitRise n r =
          circuitRise n (r - 1) + circuitRiseStep (circuitNext^[r - 1] n) := by
        conv_lhs => rw [hr_eq]
        simp [circuitRise, Finset.sum_range_succ]
      have hnr_odd := odd_circuitNext_iter hn (r - 1)
      have hkr_pos := circuitRiseStep_pos hnr_odd
      have hprev := (circuitNext_iter_eq_syracuse hn (r - 1)).1
      have hval := (circuitNext_eq_syracuseStep_iter hnr_odd).2.1
      have hstep : syracuseStep^[circuitRise n r - 1] n =
          syracuseStep^[circuitRiseStep (circuitNext^[r - 1] n) - 1] (circuitNext^[r - 1] n) := by
        have hidx : circuitRise n r - 1 =
            (circuitRiseStep (circuitNext^[r - 1] n) - 1) + circuitRise n (r - 1) := by omega
        rw [hidx, Function.iterate_add_apply, hprev]
      rw [hstep, hval]
      have := (circuitNext_spec hnr_odd).1; omega
    unfold syracuseGeTwoCount at hge2 ⊢
    rw [hK_eq, Finset.range_add_one, Finset.filter_insert, if_pos hlast_ge2,
        Finset.card_insert_of_notMem (by simp)] at hge2
    omega
  have hgeom := syracuse_clock_excess_geom hn (circuitRise n r - 1)
  rw [Nat.sub_add_cancel hK_pos, hge2_pred, Nat.sub_add_cancel hr] at hgeom
  exact hgeom

/-- **Unconditional open `r`-circuit effective finiteness (zero Barina import):**
For EVERY `r ≥ 1` and ANY odd `n ≥ 1` whose first `r` circuits contract without descending
below `n`, `2^(K_r) < (r * 2^824 * K_r^10)^((α^r - 1) / (α - 1))`. -/
theorem open_circuit_effective_K_bound {n r : ℕ} (hn : Odd n) (hr : 1 ≤ r)
    (hnd : ∀ j ∈ Finset.Icc 1 r, n ≤ circuitNext^[j] n)
    (hc : 3 ^ circuitRise n r < 2 ^ circuitClock n r) :
    let α := Real.logb 2 3
    (2 : ℝ) ^ circuitRise n r <
      ((r : ℝ) * (2 : ℝ) ^ 824 * (circuitRise n r : ℝ) ^ 10) ^ ((α ^ r - 1) / (α - 1)) := by
  intro α
  have hα_gt1 : 1 < α := by
    dsimp [α]; rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have hG_pos : 0 < (α ^ r - 1) / (α - 1) := by
    have hpow : 1 < α ^ r := one_lt_pow₀ hα_gt1 (by omega)
    exact div_pos (by linarith) (by linarith)
  have hlo := open_circuit_rise_lower hn hr
  have hhi_nat := open_circuit_rhin_upper hn hr hnd hc
  generalize (824 : ℕ) = e at hhi_nat ⊢
  have hhi : ((n : ℝ) + 1) < (r : ℝ) * (2 : ℝ) ^ e * (circuitRise n r : ℝ) ^ 10 := by
    have h : ((n + 1 : ℕ) : ℝ) < ((r * 2 ^ e * (circuitRise n r) ^ 10 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hhi_nat
    push_cast at h
    exact h
  exact lt_of_le_of_lt hlo (Real.rpow_lt_rpow (by positivity) hhi hG_pos)

/-! ## Section 3: Pure-integer `r ≤ 3` tower, Rhin cap `K < 5120`, and two-convergent closure `K ≤ 51` -/

/-- One-circuit pure-integer growth bound (via `3^5 = 243 < 256 = 2^8`):
`(circuitNext n + 1)^5 ≤ (n + 1)^8`. -/
private lemma circuitNext_pow5_le_pow8 {n : ℕ} (hn : Odd n) :
    (circuitNext n + 1) ^ 5 ≤ (n + 1) ^ 8 := by
  obtain ⟨_, ha_pos, hbot⟩ := circuitParam_spec hn
  obtain ⟨hℓ_pos, _, hn'_pos, htop⟩ := circuitNext_spec hn
  set k := circuitRiseStep n
  set ℓ := circuitDropStep n
  have h2k_le : 2 ^ k ≤ n + 1 := by rw [hbot]; exact Nat.le_mul_of_pos_left _ ha_pos
  have ha3 : 1 ≤ circuitParam n * 3 ^ k := Nat.mul_pos ha_pos (by positivity)
  have h2l_ge2 : 2 ≤ 2 ^ ℓ := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hℓ_pos)
  -- `2^k * (n' + 1) ≤ 3^k * (n + 1)`
  have hlin : 2 ^ k * (circuitNext n + 1) ≤ 3 ^ k * (n + 1) := by
    have h1 : 2 ^ (k + ℓ) * circuitNext n + 2 ^ k = 3 ^ k * (n + 1) := by
      have htop' : circuitParam n * 3 ^ k = 2 ^ ℓ * circuitNext n + 1 := by omega
      calc
        2 ^ (k + ℓ) * circuitNext n + 2 ^ k = 2 ^ k * (2 ^ ℓ * circuitNext n + 1) := by
          rw [pow_add]; ring
        _ = 2 ^ k * (circuitParam n * 3 ^ k) := by rw [← htop']
        _ = 3 ^ k * (circuitParam n * 2 ^ k) := by ring
        _ = 3 ^ k * (n + 1) := by rw [← hbot]
    have h2 : 2 ^ k * (circuitNext n + 1) ≤ 2 ^ (k + ℓ) * circuitNext n + 2 ^ k := by
      rw [pow_add, mul_add, mul_one]
      have : 2 ^ k * circuitNext n ≤ 2 ^ k * 2 ^ ℓ * circuitNext n := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
      omega
    omega
  -- Raise to 5th power and use `3^5 = 243 ≤ 256 = 2^8`:
  -- `2^(5k) * (n' + 1)^5 ≤ 3^(5k) * (n + 1)^5 ≤ 2^(8k) * (n + 1)^5 = 2^(5k) * 2^(3k) * (n + 1)^5`.
  have h5 : (2 ^ k) ^ 5 * (circuitNext n + 1) ^ 5 ≤ (2 ^ k) ^ 5 * (n + 1) ^ 8 := by
    have h243 : (3 ^ k) ^ 5 ≤ (2 ^ k) ^ 8 := by
      rw [← pow_mul, ← pow_mul, mul_comm k 5, mul_comm k 8, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by norm_num : 3 ^ 5 ≤ 2 ^ 8) k
    calc
      (2 ^ k) ^ 5 * (circuitNext n + 1) ^ 5 = (2 ^ k * (circuitNext n + 1)) ^ 5 := (mul_pow _ _ 5).symm
      _ ≤ (3 ^ k * (n + 1)) ^ 5 := Nat.pow_le_pow_left hlin 5
      _ = (3 ^ k) ^ 5 * (n + 1) ^ 5 := mul_pow _ _ 5
      _ ≤ (2 ^ k) ^ 8 * (n + 1) ^ 5 := Nat.mul_le_mul_right _ h243
      _ = (2 ^ k) ^ 5 * ((2 ^ k) ^ 3 * (n + 1) ^ 5) := by rw [show (8 : ℕ) = 5 + 3 by rfl, pow_add]; ring
      _ ≤ (2 ^ k) ^ 5 * ((n + 1) ^ 3 * (n + 1) ^ 5) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2k_le 3))
      _ = (2 ^ k) ^ 5 * (n + 1) ^ 8 := by rw [← pow_add]
  exact Nat.le_of_mul_le_mul_left h5 (by positivity)

/-- Pure-integer tower lower bound for EVERY `r ∈ {1, 2, 3}`:
`2^(25 * circuitRise n r) ≤ (n + 1)^129`. -/
theorem open_threeCircuit_pure_integer_lower {n r : ℕ} (hn : Odd n) (hr : r ≤ 3) :
    2 ^ (25 * circuitRise n r) ≤ (n + 1) ^ 129 := by
  have h0 : 2 ^ circuitRiseStep n ≤ n + 1 := by
    obtain ⟨_, ha_pos, hbot⟩ := circuitParam_spec hn
    rw [hbot]; exact Nat.le_mul_of_pos_left _ ha_pos
  have hn1_odd : Odd (circuitNext n) := odd_circuitNext_iter hn 1
  have h1 : 2 ^ circuitRiseStep (circuitNext n) ≤ circuitNext n + 1 := by
    obtain ⟨_, ha_pos, hbot⟩ := circuitParam_spec hn1_odd
    rw [hbot]; exact Nat.le_mul_of_pos_left _ ha_pos
  have hn2_odd : Odd (circuitNext^[2] n) := odd_circuitNext_iter hn 2
  have h2 : 2 ^ circuitRiseStep (circuitNext^[2] n) ≤ circuitNext^[2] n + 1 := by
    obtain ⟨_, ha_pos, hbot⟩ := circuitParam_spec hn2_odd
    rw [hbot]; exact Nat.le_mul_of_pos_left _ ha_pos
  have hg1 : (circuitNext n + 1) ^ 5 ≤ (n + 1) ^ 8 := circuitNext_pow5_le_pow8 hn
  have hg2 : (circuitNext^[2] n + 1) ^ 5 ≤ (circuitNext n + 1) ^ 8 := by
    simpa [Function.iterate_succ_apply'] using circuitNext_pow5_le_pow8 hn1_odd
  have hg1_25 : (circuitNext n + 1) ^ 25 ≤ (n + 1) ^ 40 := by
    calc (circuitNext n + 1) ^ 25 = ((circuitNext n + 1) ^ 5) ^ 5 := by rw [← pow_mul]
    _ ≤ ((n + 1) ^ 8) ^ 5 := Nat.pow_le_pow_left hg1 5
    _ = (n + 1) ^ 40 := by rw [← pow_mul]
  have hg2_25 : (circuitNext^[2] n + 1) ^ 25 ≤ (n + 1) ^ 64 := by
    calc (circuitNext^[2] n + 1) ^ 25 = ((circuitNext^[2] n + 1) ^ 5) ^ 5 := by rw [← pow_mul]
    _ ≤ ((circuitNext n + 1) ^ 8) ^ 5 := Nat.pow_le_pow_left hg2 5
    _ = ((circuitNext n + 1) ^ 5) ^ 8 := by rw [← pow_mul, ← pow_mul]
    _ ≤ ((n + 1) ^ 8) ^ 8 := Nat.pow_le_pow_left hg1 8
    _ = (n + 1) ^ 64 := by rw [← pow_mul]
  have hmono : circuitRise n r ≤ circuitRise n 3 :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hr)
  have hK3 : circuitRise n 3 =
      circuitRiseStep n + circuitRiseStep (circuitNext n) + circuitRiseStep (circuitNext^[2] n) := by
    simp [circuitRise, Finset.sum_range_succ]
  calc
    2 ^ (25 * circuitRise n r) ≤ 2 ^ (25 * circuitRise n 3) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 25 hmono)
    _ = (2 ^ circuitRiseStep n) ^ 25 * (2 ^ circuitRiseStep (circuitNext n)) ^ 25 *
          (2 ^ circuitRiseStep (circuitNext^[2] n)) ^ 25 := by
          rw [hK3, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    _ ≤ (n + 1) ^ 25 * (circuitNext n + 1) ^ 25 * (circuitNext^[2] n + 1) ^ 25 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h0 25) (Nat.pow_le_pow_left h1 25))
            (Nat.pow_le_pow_left h2 25)
    _ ≤ (n + 1) ^ 25 * (n + 1) ^ 40 * (n + 1) ^ 64 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hg1_25) hg2_25
    _ = (n + 1) ^ 129 := by rw [← pow_add, ← pow_add]

private lemma one_add_inv_pow_le_three {A k : ℕ} (hA : 0 < A) (hkA : k < A) :
    (1 + (1 : ℝ) / (A : ℝ)) ^ k ≤ (A : ℝ) / ((A : ℝ) - (k : ℝ)) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    simp [div_self hApos.ne']
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  set x : ℝ := 1 / (A : ℝ)
  have hx_lt1 : x < 1 := by
    rw [div_lt_one hApos]; exact_mod_cast (show 1 < A by omega)
  have h1mx_pos : 0 < 1 - x := by linarith
  have hstep : 1 + x ≤ (1 - x)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) h1mx_pos]
    calc
      1 - x = (1 - x) * 1 := (mul_one _).symm
      _ ≤ 1 / (1 + x) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : 0 ≤ x * x := mul_self_nonneg x
        linarith [show (1 - x) * 1 * (1 + x) = 1 - x * x by ring]
      _ = (1 + x)⁻¹ := one_div _
  have hpow : (1 + x) ^ k ≤ ((1 - x) ^ k)⁻¹ := by
    calc (1 + x) ^ k ≤ ((1 - x)⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hstep k
    _ = ((1 - x) ^ k)⁻¹ := by rw [inv_pow]
  have hbern : 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
    have h := one_add_mul_le_pow (a := -x) (by linarith : (-2 : ℝ) ≤ -x) k
    simpa [sub_eq_add_neg, mul_neg] using h
  have h1mkx_eq : 1 - (k : ℝ) * x = ((A : ℝ) - (k : ℝ)) / (A : ℝ) := by dsimp [x]; field_simp
  have h1mkx_pos : 0 < 1 - (k : ℝ) * x := by
    rw [h1mkx_eq]
    have : (k : ℝ) < (A : ℝ) := by exact_mod_cast hkA
    exact div_pos (by linarith) hApos
  calc
    (1 + x) ^ k ≤ ((1 - x) ^ k)⁻¹ := hpow
    _ ≤ (1 - (k : ℝ) * x)⁻¹ := inv_anti₀ h1mkx_pos hbern
    _ = (A : ℝ) / ((A : ℝ) - (k : ℝ)) := by rw [h1mkx_eq, inv_div]

private lemma step_pow_1290 {K : ℕ} (hK : 2580 ≤ K) : (K + 1) ^ 1290 ≤ 2 ^ 25 * K ^ 1290 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h1 : (1 + (1 : ℝ) / (K : ℝ)) ^ 1290 ≤ (K : ℝ) / ((K : ℝ) - 1290) :=
    one_add_inv_pow_le_three (by omega) (by omega)
  have h2 : (K : ℝ) / ((K : ℝ) - 1290) ≤ 2 := by
    have hK2 : (2580 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    rw [div_le_iff₀ (by linarith)]; linarith
  have h3 : (((K : ℝ) + 1) / (K : ℝ)) ^ 1290 ≤ 2 := by
    have : ((K : ℝ) + 1) / (K : ℝ) = 1 + 1 / (K : ℝ) := by field_simp
    rw [this]; exact le_trans h1 h2
  rw [div_pow, div_le_iff₀ (by positivity)] at h3
  have hcast : (((K + 1) ^ 1290 : ℕ) : ℝ) ≤ ((2 * K ^ 1290 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact h3
  have h2nat : (K + 1) ^ 1290 ≤ 2 * K ^ 1290 := Nat.cast_le.mp hcast
  have h2le25 : 2 ≤ 2 ^ 25 := by norm_num
  exact le_trans h2nat (Nat.mul_le_mul_right _ h2le25)

private lemma pow_le_two_pow_mul {a b c : ℕ} (h : a ≤ 2 ^ b) : a ^ c ≤ 2 ^ (b * c) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left h c

private lemma rhin_threeCircuit_dominates {K : ℕ} (hK : 5120 ≤ K) :
    2 ^ 106554 * K ^ 1290 ≤ 2 ^ (25 * K) := by
  induction K, hK using Nat.le_induction with
  | base =>
    have h5120 : 5120 ≤ 2 ^ 13 := by norm_num
    have hpow1290 : 5120 ^ 1290 ≤ 2 ^ 16770 := by
      have h3 : 13 * 1290 = 16770 := by norm_num
      rw [← h3]
      exact pow_le_two_pow_mul h5120
    calc
      2 ^ 106554 * 5120 ^ 1290 ≤ 2 ^ 106554 * 2 ^ 16770 := Nat.mul_le_mul_left _ hpow1290
      _ ≤ 2 ^ 106554 * 2 ^ 21446 := Nat.mul_le_mul_left _ (by
          rw [show (21446 : ℕ) = 16770 + 4676 by omega, pow_add]
          exact Nat.le_mul_of_pos_right _ (by positivity))
      _ = 2 ^ (106554 + 21446) := (pow_add 2 106554 21446).symm
      _ = 2 ^ (25 * 5120) := by congr 1
  | succ K hK ih =>
    calc
      2 ^ 106554 * (K + 1) ^ 1290 ≤ 2 ^ 106554 * (2 ^ 25 * K ^ 1290) :=
        Nat.mul_le_mul_left _ (step_pow_1290 (by omega))
      _ = 2 ^ 25 * (2 ^ 106554 * K ^ 1290) := by
        rw [← mul_assoc, mul_comm (2 ^ 106554) (2 ^ 25), mul_assoc]
      _ ≤ 2 ^ 25 * 2 ^ (25 * K) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (25 * (K + 1)) := by rw [← pow_add]; congr 1; omega

/-- Unconditional Rhin cap `circuitRise n r < 5120` for any open non-descending contracting
prefix with `1 ≤ r ≤ 3`. -/
theorem open_threeCircuit_K_lt_5120 {n r : ℕ} (hn : Odd n) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hnd : ∀ j ∈ Finset.Icc 1 r, n ≤ circuitNext^[j] n)
    (hc : 3 ^ circuitRise n r < 2 ^ circuitClock n r) :
    circuitRise n r < 5120 := by
  by_contra hge; push Not at hge
  set K := circuitRise n r
  have hlo := open_threeCircuit_pure_integer_lower hn hr3
  have hhi := open_circuit_rhin_upper hn hr1 hnd hc
  have hhi_le : n + 1 < 2 ^ 826 * K ^ 10 := by
    have hr4 : r ≤ 4 := by omega
    have h4 : r * 2 ^ 824 ≤ 2 ^ 826 := by
      have h1 : r * 2 ^ 824 ≤ 2 ^ 2 * 2 ^ 824 := Nat.mul_le_mul_right _ hr4
      have h2 : 2 + 824 = 826 := by norm_num
      rw [← h2, pow_add]; exact h1
    exact lt_of_lt_of_le hhi (Nat.mul_le_mul_right _ h4)
  have hhi129 : (n + 1) ^ 129 < (2 ^ 826 * K ^ 10) ^ 129 :=
    Nat.pow_lt_pow_left hhi_le (by norm_num)
  have hrhs_eq : (2 ^ 826 * K ^ 10) ^ 129 = 2 ^ 106554 * K ^ 1290 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [hrhs_eq] at hhi129
  have hdom := rhin_threeCircuit_dominates hge
  exact not_lt.mpr hdom (lt_of_le_of_lt hlo hhi129)

/-- Generalized lower-convergent interval killer for `r ≤ 3` with `B = 2^b` (`129 * b ≤ 25 * K₀`):
rules out EVERY contracting non-descending `(n, r)` with `K ∈ [K₀, K₁]`. -/
private theorem exclude_open_threeCircuit_interval
    {p q A b K₀ K₁ n r : ℕ}
    (hn : Odd n) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hnd : ∀ j ∈ Finset.Icc 1 r, n ≤ circuitNext^[j] n)
    (hc : 3 ^ circuitRise n r < 2 ^ circuitClock n r)
    (hconv : 2 ^ p < 3 ^ q)
    (happrox : A * 3 ^ q ≤ (A + 1) * 2 ^ p)
    (hA : 0 < A)
    (hK₁A : K₁ < A)
    (hb_exp : 129 * b ≤ 25 * K₀)
    (h3qB : 3 * q ≤ 2 ^ b)
    (hmargin : A * 2 ^ b < 2 * (A - K₁) * (2 ^ b - 3 * q))
    (hK_lo : K₀ ≤ circuitRise n r)
    (hK_hi : circuitRise n r ≤ K₁) : False := by
  set K := circuitRise n r
  set M := circuitClock n r
  set B := 2 ^ b
  have hqpos : 0 < q := by
    by_contra hq0; have hqeq : q = 0 := by omega
    rw [hqeq, pow_zero] at hconv
    have : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by norm_num); omega
  -- Step 1: `M * q ≥ K * p + 1`.
  have hMq : K * p + 1 ≤ M * q := by
    have h1 : 2 ^ (K * p) < 2 ^ (M * q) := by
      calc
        2 ^ (K * p) = (2 ^ p) ^ K := by rw [pow_mul']
        _ ≤ (3 ^ q) ^ K := Nat.pow_le_pow_left hconv.le K
        _ = (3 ^ K) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ M) ^ q := Nat.pow_lt_pow_left hc (by omega)
        _ = 2 ^ (M * q) := by rw [← pow_mul]
    have hlt : K * p < M * q := by
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge; omega
    omega
  -- Step 2: `B ≤ n + 1` (since `B^129 = 2^(129*b) ≤ 2^(25*K₀) ≤ 2^(25*K) ≤ (n + 1)^129`)!
  have hB_le_n1 : B ≤ n + 1 := by
    have h129 : B ^ 129 ≤ (n + 1) ^ 129 := by
      calc
        B ^ 129 = 2 ^ (129 * b) := by dsimp [B]; rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (25 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ (n + 1) ^ 129 := open_threeCircuit_pure_integer_lower hn hr3
    by_contra hgt; push Not at hgt
    have := Nat.pow_lt_pow_left hgt (by norm_num : 129 ≠ 0); omega
  -- Hence `(2^M - 3^K) * B < 3 * 2^M` from `(2^M - 3^K) * (n + 1) < r * 2^M ≤ 3 * 2^M`!
  have hlin : (2 ^ M - 3 ^ K) * B < 3 * 2 ^ M := by
    have harch := (open_circuit_arch hn hr1 hnd).2 hc
    calc
      (2 ^ M - 3 ^ K) * B ≤ (2 ^ M - 3 ^ K) * (n + 1) := Nat.mul_le_mul_left _ hB_le_n1
      _ < r * 2 ^ M := harch
      _ ≤ 3 * 2 ^ M := Nat.mul_le_mul_right _ hr3
  -- Cast to `ℝ`: `(1 - 3 / B) * 2^M < 3^K`.
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
  have hreal_step : (1 - (3 : ℝ) / (B : ℝ)) * (2 : ℝ) ^ M < (3 : ℝ) ^ K := by
    have hcast : ((2 ^ M - 3 ^ K : ℕ) : ℝ) * (B : ℝ) < 3 * (2 : ℝ) ^ M := by exact_mod_cast hlin
    rw [Nat.cast_sub hc.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hcast
    have hrew : (1 - (3 : ℝ) / (B : ℝ)) * (2 : ℝ) ^ M =
        (((B : ℝ) - 3) * (2 : ℝ) ^ M) / (B : ℝ) := by field_simp
    rw [hrew, div_lt_iff₀ hBposR]; nlinarith
  have h3leB : 3 ≤ B := by dsimp [B]; omega
  have h1m_nonneg : 0 ≤ 1 - (3 : ℝ) / (B : ℝ) := by
    have hB3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast h3leB
    have : (3 : ℝ) / (B : ℝ) ≤ 1 := (div_le_one hBposR).mpr hB3
    linarith
  -- Step 3: raise to power `q`, apply Bernoulli `(1 - 3/B)^q ≥ 1 - 3q/B` and `2^(Mq) ≥ 2*(2^p)^K`.
  have hpowq :
      (1 - (3 : ℝ) / (B : ℝ)) ^ q * (2 : ℝ) ^ (M * q) < (3 : ℝ) ^ (q * K) := by
    have h := pow_lt_pow_left₀ hreal_step (mul_nonneg h1m_nonneg (by positivity)) (by omega : q ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K q] at h
    exact h
  have h2Mq : 2 * ((2 : ℝ) ^ p) ^ K ≤ (2 : ℝ) ^ (M * q) := by
    have hnat : 2 * (2 ^ p) ^ K ≤ 2 ^ (M * q) := by
      calc 2 * (2 ^ p) ^ K = 2 ^ (K * p + 1) := by rw [pow_succ', pow_mul']
      _ ≤ 2 ^ (M * q) := Nat.pow_le_pow_right (by norm_num) hMq
    exact_mod_cast hnat
  have hbern : 1 - (3 * (q : ℝ)) / (B : ℝ) ≤ (1 - (3 : ℝ) / (B : ℝ)) ^ q := by
    have hb := one_add_mul_le_pow (a := -((3 : ℝ) / (B : ℝ))) (by linarith) q
    have hsimp : 1 + (q : ℝ) * -((3 : ℝ) / (B : ℝ)) = 1 - (3 * (q : ℝ)) / (B : ℝ) := by ring
    rw [← hsimp]; simpa [sub_eq_add_neg] using hb
  -- Step 4: upper bound RHS by `(A / (A - K₁)) * (2^p)^K`.
  have h3q_le : (3 : ℝ) ^ q ≤ (1 + (1 : ℝ) / (A : ℝ)) * (2 : ℝ) ^ p := by
    have hcast : (A : ℝ) * (3 : ℝ) ^ q ≤ ((A : ℝ) + 1) * (2 : ℝ) ^ p := by exact_mod_cast happrox
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hrew : (1 + (1 : ℝ) / (A : ℝ)) * (2 : ℝ) ^ p =
        (((A : ℝ) + 1) * (2 : ℝ) ^ p) / (A : ℝ) := by field_simp
    rw [hrew, le_div_iff₀ hApos]; linarith
  have hrhs_le : (3 : ℝ) ^ (q * K) ≤ ((A : ℝ) / ((A : ℝ) - (K₁ : ℝ))) * ((2 : ℝ) ^ p) ^ K := by
    have hpow3 : (3 : ℝ) ^ (q * K) ≤ (1 + (1 : ℝ) / (A : ℝ)) ^ K * ((2 : ℝ) ^ p) ^ K := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h3q_le K
    have hAK : (1 + (1 : ℝ) / (A : ℝ)) ^ K ≤ (A : ℝ) / ((A : ℝ) - (K : ℝ)) :=
      one_add_inv_pow_le_three hA (lt_of_le_of_lt hK_hi hK₁A)
    have hAK1 : (A : ℝ) / ((A : ℝ) - (K : ℝ)) ≤ (A : ℝ) / ((A : ℝ) - (K₁ : ℝ)) := by
      have hsub1 : (0 : ℝ) < (A : ℝ) - (K₁ : ℝ) := by
        have : (K₁ : ℝ) < (A : ℝ) := by exact_mod_cast hK₁A
        linarith
      have hsub2 : (A : ℝ) - (K₁ : ℝ) ≤ (A : ℝ) - (K : ℝ) := by
        have : (K : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK_hi
        linarith
      exact div_le_div_of_nonneg_left (by positivity) hsub1 hsub2
    exact le_trans hpow3 (mul_le_mul_of_nonneg_right (le_trans hAK hAK1) (by positivity))
  -- Combine & contradict `hmargin`.
  have hcombined :
      2 * (1 - (3 * (q : ℝ)) / (B : ℝ)) * ((2 : ℝ) ^ p) ^ K <
        ((A : ℝ) / ((A : ℝ) - (K₁ : ℝ))) * ((2 : ℝ) ^ p) ^ K := by
    calc
      2 * (1 - (3 * (q : ℝ)) / (B : ℝ)) * ((2 : ℝ) ^ p) ^ K
          = (1 - (3 * (q : ℝ)) / (B : ℝ)) * (2 * ((2 : ℝ) ^ p) ^ K) := by ring
      _ ≤ (1 - (3 : ℝ) / (B : ℝ)) ^ q * (2 : ℝ) ^ (M * q) :=
        mul_le_mul hbern h2Mq (by positivity) (pow_nonneg h1m_nonneg q)
      _ < (3 : ℝ) ^ (q * K) := hpowq
      _ ≤ ((A : ℝ) / ((A : ℝ) - (K₁ : ℝ))) * ((2 : ℝ) ^ p) ^ K := hrhs_le
  have hcancel : 2 * (1 - (3 * (q : ℝ)) / (B : ℝ)) < (A : ℝ) / ((A : ℝ) - (K₁ : ℝ)) :=
    lt_of_mul_lt_mul_right hcombined (by positivity)
  have hmarginR :
      (A : ℝ) * (B : ℝ) < 2 * ((A : ℝ) - (K₁ : ℝ)) * ((B : ℝ) - 3 * (q : ℝ)) := by
    have h := (show ((A * B : ℕ) : ℝ) < ((2 * (A - K₁) * (B - 3 * q) : ℕ) : ℝ) by
      exact_mod_cast hmargin)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hK₁A.le, Nat.cast_sub h3qB] at h
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have hsubA : (0 : ℝ) < (A : ℝ) - (K₁ : ℝ) := by
    have : (K₁ : ℝ) < (A : ℝ) := by exact_mod_cast hK₁A
    linarith
  have hmul_margin :
      2 * (1 - (3 * (q : ℝ)) / (B : ℝ)) * ((A : ℝ) - (K₁ : ℝ)) * (B : ℝ) < (A : ℝ) * (B : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hcancel hsubA
    rw [div_mul_cancel₀ _ hsubA.ne'] at h1
    exact mul_lt_mul_of_pos_right h1 hBposR
  have hsimp_lhs :
      2 * (1 - (3 * (q : ℝ)) / (B : ℝ)) * ((A : ℝ) - (K₁ : ℝ)) * (B : ℝ) =
        2 * ((A : ℝ) - (K₁ : ℝ)) * ((B : ℝ) - 3 * (q : ℝ)) := by
    field_simp
  linarith

set_option exponentiation.threshold 2048 in
private lemma d2_lt : 2 ^ 84 < 3 ^ 53 := by norm_num
set_option exponentiation.threshold 2048 in
private lemma d2_approx : 470 * 3 ^ 53 ≤ (470 + 1) * 2 ^ 84 := by norm_num
private lemma d2_margin : 470 * 2 ^ 10 < 2 * (470 - 100) * (2 ^ 10 - 3 * 53) := by norm_num

set_option exponentiation.threshold 2048 in
private lemma d3_lt : 2 ^ 1054 < 3 ^ 665 := by norm_num
set_option exponentiation.threshold 2048 in
private lemma d3_approx : 22000 * 3 ^ 665 ≤ (22000 + 1) * 2 ^ 1054 := by norm_num
private lemma d3_margin : 22000 * 2 ^ 13 < 2 * (22000 - 5200) * (2 ^ 13 - 3 * 665) := by norm_num

/-- Every open non-descending contracting prefix with `1 ≤ r ≤ 3` has `circuitRise n r ≤ 51`. -/
theorem open_threeCircuit_K_le_51 {n r : ℕ} (hn : Odd n) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hnd : ∀ j ∈ Finset.Icc 1 r, n ≤ circuitNext^[j] n)
    (hc : 3 ^ circuitRise n r < 2 ^ circuitClock n r) :
    circuitRise n r ≤ 51 := by
  by_contra hgt; push Not at hgt
  have hlt5120 := open_threeCircuit_K_lt_5120 hn hr1 hr3 hnd hc
  by_cases h100 : circuitRise n r ≤ 100
  · exact exclude_open_threeCircuit_interval (K₀ := 52) hn hr1 hr3 hnd hc
      d2_lt d2_approx (by norm_num) (by norm_num) (by norm_num) (by norm_num) d2_margin
      (by omega) h100
  · exact exclude_open_threeCircuit_interval (K₀ := 68) hn hr1 hr3 hnd hc
      d3_lt d3_approx (by norm_num) (by norm_num) (by norm_num) (by norm_num) d3_margin
      (by omega) (by omega)

/-! ## Section 4: Exact small-`K` cap (`n ≤ 262`) and 130-start kernel census -/

/-- Exact 51-row table: for every `1 ≤ K ≤ 51`, putting `S_min = Nat.log 2 (3^K) + 1`
(the least `S` with `3^K < 2^S`), we have `2^S_min ≤ 88 * (2^S_min - 3^K)`. -/
private lemma small_K_ratio_le_88_min :
    ∀ K ∈ Finset.Icc 1 51,
      let S := Nat.log 2 (3 ^ K) + 1
      2 ^ S ≤ 88 * (2 ^ S - 3 ^ K) := by
  decide

private lemma small_K_ratio_le_88 {K S : ℕ} (hK1 : 1 ≤ K) (hK51 : K ≤ 51) (hc : 3 ^ K < 2 ^ S) :
    2 ^ S ≤ 88 * (2 ^ S - 3 ^ K) := by
  set S₀ := Nat.log 2 (3 ^ K) + 1
  have hS₀_gt : 3 ^ K < 2 ^ S₀ := Nat.lt_pow_succ_log_self (by norm_num) (3 ^ K)
  have hS₀_le_S : S₀ ≤ S := by
    by_contra hgt; push Not at hgt
    have hle : S ≤ Nat.log 2 (3 ^ K) := by omega
    have hpow : 2 ^ S ≤ 3 ^ K :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hle) (Nat.pow_log_le_self 2 (by positivity))
    omega
  have hbase : 2 ^ S₀ ≤ 88 * (2 ^ S₀ - 3 ^ K) :=
    small_K_ratio_le_88_min K (Finset.mem_Icc.mpr ⟨hK1, hK51⟩)
  -- `2^S / (2^S - 3^K)` is decreasing in `S` (since `87 * 2^S ≥ 88 * 3^K` follows from `87 * 2^S₀ ≥ 88 * 3^K`)!
  have h87_base : 88 * 3 ^ K ≤ 87 * 2 ^ S₀ := by omega
  have h2mono : 2 ^ S₀ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS₀_le_S
  have h87 : 88 * 3 ^ K ≤ 87 * 2 ^ S := le_trans h87_base (Nat.mul_le_mul_left 87 h2mono)
  omega

/-- Fast executable mirror of `circuitRiseStep` / `circuitDropStep` / `circuitNext` on `ℕ`
(zero `padicValNat` overhead for kernel `decide` on the 130 odd starts in `[3, 262]`). -/
private def v2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m % 2 = 0 then 1 + v2Aux fuel (m / 2) else 0

private lemma v2Aux_eq_padicValNat {fuel m : ℕ} (hm : 0 < m) (hfuel : padicValNat 2 m < fuel) :
    v2Aux fuel m = padicValNat 2 m := by
  induction fuel generalizing m with
  | zero => omega
  | succ fuel ih =>
    unfold v2Aux
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    by_cases he : m % 2 = 0
    · rw [if_pos he]
      have hm2 : 0 < m / 2 := by omega
      have hmul : m = 2 * (m / 2) := by omega
      have hv_eq : padicValNat 2 m = 1 + padicValNat 2 (m / 2) := by
        conv_lhs => rw [hmul]
        rw [Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) hm2.ne',
            Nat.multiplicity_self (by norm_num), ← Nat.padicValNat_def]
      rw [hv_eq] at hfuel ⊢
      rw [ih hm2 (by omega)]
    · rw [if_neg he]
      have hndvd : ¬ 2 ∣ m := by omega
      rw [Nat.padicValNat_def]
      exact (multiplicity_eq_zero_of_not_dvd hndvd).symm

private lemma padicValNat_lt_of_lt_two_pow {m fuel : ℕ} (hm : 0 < m) (hlt : m < 2 ^ fuel) :
    padicValNat 2 m < fuel := by
  have hle : 2 ^ padicValNat 2 m ≤ m := by
    rw [Nat.padicValNat_def]; exact Nat.le_of_dvd hm (pow_multiplicity_dvd 2 m)
  by_contra hge; push Not at hge
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge
  omega

/-- Returns `true` iff odd `n` either descends strictly within `r` circuits or is NOT contracting
at circuit `r`, checking dynamically that every intermediate integer stays below `2^20` so
fixed-fuel `v2Aux 14` is exact without calling `Nat.log` in kernel reduction. -/
private def checkOpenStartAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, K, L => decide (2 ^ (K + L) ≤ 3 ^ K)
  | r + 1, cur, K, L =>
    if cur + 1 < 16384 then
      let k := v2Aux 14 (cur + 1)
      let a := (cur + 1) / 2 ^ k
      let top := a * 3 ^ k - 1
      if top < 16384 then
        let ℓ := v2Aux 14 top
        let nxt := top / 2 ^ ℓ
        if nxt < n then true
        else checkOpenStartAux n r nxt (K + k) (L + ℓ)
      else false
    else false

private lemma checkOpenStartAux_spec {n : ℕ} :
    ∀ r cur K L, Odd cur →
      (∀ j ∈ Finset.Icc 1 r, n ≤ circuitNext^[j] cur) →
      checkOpenStartAux n r cur K L = true →
      2 ^ (K + circuitRise cur r + (L + circuitDrop cur r)) ≤ 3 ^ (K + circuitRise cur r) := by
  intro r
  induction r with
  | zero =>
    intro cur K L _ _ hchk
    simpa [checkOpenStartAux, circuitRise, circuitDrop] using hchk
  | succ r ih =>
    intro cur K L hcur_odd hnd hchk
    unfold checkOpenStartAux at hchk
    by_cases hlt1 : cur + 1 < 16384
    · rw [if_pos hlt1] at hchk
      dsimp only at hchk
      have hk : v2Aux 14 (cur + 1) = circuitRiseStep cur :=
        v2Aux_eq_padicValNat (by omega) (padicValNat_lt_of_lt_two_pow (by omega) (show cur + 1 < 2 ^ 14 by omega))
      rw [hk] at hchk
      change (if circuitParam cur * 3 ^ circuitRiseStep cur - 1 < 16384 then
          if (circuitParam cur * 3 ^ circuitRiseStep cur - 1) /
              2 ^ v2Aux 14 (circuitParam cur * 3 ^ circuitRiseStep cur - 1) < n then true
          else checkOpenStartAux n r
            ((circuitParam cur * 3 ^ circuitRiseStep cur - 1) /
              2 ^ v2Aux 14 (circuitParam cur * 3 ^ circuitRiseStep cur - 1))
            (K + circuitRiseStep cur)
            (L + v2Aux 14 (circuitParam cur * 3 ^ circuitRiseStep cur - 1))
        else false) = true at hchk
      by_cases hlt2 : circuitParam cur * 3 ^ circuitRiseStep cur - 1 < 16384
      · rw [if_pos hlt2] at hchk
        obtain ⟨_, ha_pos, _⟩ := circuitParam_spec hcur_odd
        have hk_pos : 1 ≤ circuitRiseStep cur := circuitRiseStep_pos hcur_odd
        have htop_pos : 0 < circuitParam cur * 3 ^ circuitRiseStep cur - 1 := by
          have h3 : 3 ≤ 3 ^ circuitRiseStep cur :=
            le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk_pos)
          have hprod : 3 ≤ circuitParam cur * 3 ^ circuitRiseStep cur := by nlinarith
          omega
        have hℓ : v2Aux 14 (circuitParam cur * 3 ^ circuitRiseStep cur - 1) = circuitDropStep cur :=
          v2Aux_eq_padicValNat htop_pos (padicValNat_lt_of_lt_two_pow htop_pos (show circuitParam cur * 3 ^ circuitRiseStep cur - 1 < 2 ^ 14 by omega))
        rw [hℓ] at hchk
        change (if circuitNext cur < n then true
          else checkOpenStartAux n r (circuitNext cur)
            (K + circuitRiseStep cur) (L + circuitDropStep cur)) = true at hchk
        have hge1 : n ≤ circuitNext cur := hnd 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        rw [if_neg (by omega : ¬ circuitNext cur < n)] at hchk
        have hnd' : ∀ j ∈ Finset.Icc 1 r, n ≤ circuitNext^[j] (circuitNext cur) := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          have := hnd (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rwa [Function.iterate_succ_apply] at this
        have hrec := ih (circuitNext cur) (K + circuitRiseStep cur) (L + circuitDropStep cur)
          (circuitNext_spec hcur_odd).2.1 hnd' hchk
        have hrise : K + circuitRise cur (r + 1) =
            K + circuitRiseStep cur + circuitRise (circuitNext cur) r := by
          unfold circuitRise
          rw [Finset.sum_range_succ']
          simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]
          omega
        have hdrop : L + circuitDrop cur (r + 1) =
            L + circuitDropStep cur + circuitDrop (circuitNext cur) r := by
          unfold circuitDrop
          rw [Finset.sum_range_succ']
          simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]
          omega
        rw [hrise, hdrop]
        exact hrec
      · rw [if_neg hlt2] at hchk; exact absurd hchk (by decide)
    · rw [if_neg hlt1] at hchk; exact absurd hchk (by decide)

/-- Check all odd starts `2*(a + i) + 1` for `i < count` and `r ∈ {1, 2, 3}` in shallow recursion. -/
private def checkBlock (start : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    let n := 2 * (start + count) + 1
    checkOpenStartAux n 1 n 0 0 &&
    checkOpenStartAux n 2 n 0 0 &&
    checkOpenStartAux n 3 n 0 0 &&
    checkBlock start count

private lemma checkBlock_spec (start count : ℕ) (h : checkBlock start count = true) :
    ∀ t, start ≤ t → t < start + count → ∀ r, 1 ≤ r → r ≤ 3 →
      checkOpenStartAux (2 * t + 1) r (2 * t + 1) 0 0 = true := by
  induction count with
  | zero => intro t h1 h2; omega
  | succ count ih =>
    dsimp only [checkBlock] at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hrest⟩ := h
    intro t ht1 ht2 r hr1 hr3
    by_cases hlast : t = start + count
    · subst hlast
      match r, hr1, hr3 with
      | 1, _, _ => exact h1
      | 2, _, _ => exact h2
      | 3, _, _ => exact h3
      | 0, h, _ => exact absurd h (by omega)
      | _ + 4, _, h => exact absurd h (by omega)
    · exact ih hrest t ht1 (by omega) r hr1 hr3

private lemma small_odd_block1 : checkBlock 1 45 = true := by decide
private lemma small_odd_block2 : checkBlock 46 45 = true := by decide
private lemma small_odd_block3 : checkBlock 91 41 = true := by decide

/-- Kernel-checked 131-start census: NO odd `n ∈ [3, 263]` is non-descending AND contracting
for `r ∈ {1, 2, 3}`! -/
private lemma small_odd_starts_ok :
    ∀ t ∈ Finset.Icc 1 131, ∀ r ∈ Finset.Icc 1 3,
      checkOpenStartAux (2 * t + 1) r (2 * t + 1) 0 0 = true := by
  intro t ht r hr
  rw [Finset.mem_Icc] at ht hr
  by_cases h1 : t < 46
  · exact checkBlock_spec 1 45 small_odd_block1 t ht.1 h1 r hr.1 hr.2
  · by_cases h2 : t < 91
    · exact checkBlock_spec 46 45 small_odd_block2 t (by omega) h2 r hr.1 hr.2
    · exact checkBlock_spec 91 41 small_odd_block3 t (by omega) (by omega) r hr.1 hr.2

/-! ## Section 5: Main Unified Theorem & Corollaries -/

/-- **Unified Open-Circuit Strict Descent Theorem (`r ∈ {1, 2, 3}`, zero Barina import):**
For EVERY odd `n > 1` and EVERY `r ∈ {1, 2, 3}`, if the first `r` circuits contract
(`3^(circuitRise n r) < 2^(circuitClock n r)`), then `n` strictly descends below `n`
at some circuit bottom `1 ≤ j ≤ r`. -/
theorem open_circuit_strict_descent {n r : ℕ} (hn : Odd n) (h1 : 1 < n)
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hc : 3 ^ circuitRise n r < 2 ^ circuitClock n r) :
    ∃ j ∈ Finset.Icc 1 r, circuitNext^[j] n < n := by
  by_contra hno
  push Not at hno
  have hK51 := open_threeCircuit_K_le_51 hn hr1 hr3 hno hc
  have hK1 : 1 ≤ circuitRise n r :=
    le_trans (circuitRiseStep_pos hn) (circuitRiseStep_le_circuitRise hr1)
  have hratio := small_K_ratio_le_88 hK1 hK51 hc
  have harch := (open_circuit_arch hn hr1 hno).2 hc
  -- `(2^S - 3^K) * (n + 1) < r * 2^S ≤ 3 * 88 * (2^S - 3^K) = 264 * (2^S - 3^K)` ⇒ `n ≤ 262`!
  have hn_lt : n + 1 < 264 := by
    have hD_pos : 0 < 2 ^ circuitClock n r - 3 ^ circuitRise n r := by omega
    have hmul :
        (2 ^ circuitClock n r - 3 ^ circuitRise n r) * (n + 1) <
          (2 ^ circuitClock n r - 3 ^ circuitRise n r) * 264 := by
      calc
        (2 ^ circuitClock n r - 3 ^ circuitRise n r) * (n + 1)
            < r * 2 ^ circuitClock n r := harch
        _ ≤ 3 * 2 ^ circuitClock n r := Nat.mul_le_mul_right _ hr3
        _ ≤ 3 * (88 * (2 ^ circuitClock n r - 3 ^ circuitRise n r)) := Nat.mul_le_mul_left 3 hratio
        _ = (2 ^ circuitClock n r - 3 ^ circuitRise n r) * 264 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨t, rfl⟩ := hn
  have ht_mem : t ∈ Finset.Icc 1 131 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hr_mem : r ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨hr1, hr3⟩
  have hchk := small_odd_starts_ok t ht_mem r hr_mem
  have hle := checkOpenStartAux_spec r (2 * t + 1) 0 0
    (by exact ⟨t, rfl⟩) hno hchk
  simp only [zero_add] at hle
  unfold circuitClock at hc
  omega

/-- **Syracuse-level strict descent corollary (`r ∈ {1, 2, 3}`):**
For every odd `n > 1` and `r ∈ {1, 2, 3}`, if `3^(circuitRise n r) < 2^(circuitClock n r)`,
then `syracuseStep^[s] n < n` for some `1 ≤ s ≤ circuitRise n r`. -/
theorem open_syracuse_strict_descent {n r : ℕ} (hn : Odd n) (h1 : 1 < n)
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hc : 3 ^ circuitRise n r < 2 ^ circuitClock n r) :
    ∃ s ∈ Finset.Icc 1 (circuitRise n r), syracuseStep^[s] n < n := by
  obtain ⟨j, hj, hlt⟩ := open_circuit_strict_descent hn h1 hr1 hr3 hc
  rw [Finset.mem_Icc] at hj
  refine ⟨circuitRise n j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · exact le_trans (circuitRiseStep_pos hn) (circuitRiseStep_le_circuitRise hj.1)
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono hj.2)
  · rw [(circuitNext_iter_eq_syracuse hn j).1]; exact hlt

/-- **Unconditional 1-, 2-, and 3-Circuit Cycle Exclusion (shift-invariant, on literal `syracuseStep`):**
Every positive odd Syracuse cycle containing `r ∈ {1, 2, 3}` steps with `v₂ ≥ 2` is the
trivial cycle `{1}` (`n = 1` and `K = r`). Unifies Steiner (`r = 1`), Simons (`r = 2`),
and proves **3-circuit cycle exclusion (`r = 3`)** unconditionally with zero Barina import! -/
theorem no_le_three_circuit_cycle_syracuse {n K r : ℕ} (hn : Odd n)
    (hper : syracuseStep^[K] n = n)
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hcnt : syracuseGeTwoCount n K = r) : n = 1 ∧ K = r := by
  -- Find the minimum element `m₀` of the finite odd orbit `{syracuseStep^[j] n | j < K}`!
  have hK_pos : 0 < K := by
    by_contra h0; have : K = 0 := by omega
    rw [this] at hcnt; simp [syracuseGeTwoCount] at hcnt; omega
  have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK_pos⟩
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.range K) (fun j => syracuseStep^[j] n) hne
  set m₀ := syracuseStep^[j₀] n with hm₀_def
  have hm₀_odd : Odd m₀ := odd_syracuseStep_iter hn j₀
  have hm₀_per : syracuseStep^[K] m₀ = m₀ := by
    rw [hm₀_def, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  -- Every iterate `syracuseStep^[t] m₀` equals some `syracuseStep^[u] n` (`u < K`), so `m₀ ≤ syracuseStep^[t] m₀`!
  have hmod_step : ∀ u : ℕ, syracuseStep^[u] n = syracuseStep^[u % K] n := by
    intro u
    have hdiv := Nat.div_add_mod u K
    have hq : ∀ q rem : ℕ, syracuseStep^[K * q + rem] n = syracuseStep^[rem] n := by
      intro q rem
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, add_right_comm, Function.iterate_add_apply, hper, ih]
    conv_lhs => rw [← hdiv]
    exact hq (u / K) (u % K)
  have hm₀_min : ∀ t : ℕ, m₀ ≤ syracuseStep^[t] m₀ := by
    intro t
    have h1 : syracuseStep^[t] m₀ = syracuseStep^[(t + j₀) % K] n := by
      rw [hm₀_def, ← Function.iterate_add_apply, hmod_step]
    rw [h1]
    exact hmin ((t + j₀) % K) (Finset.mem_range.mpr (Nat.mod_lt _ hK_pos))
  -- Also `syracuseGeTwoCount m₀ K = r` (shifting a periodic sequence preserves the count!).
  have hm₀_cnt : syracuseGeTwoCount m₀ K = r := by
    unfold syracuseGeTwoCount at hcnt ⊢
    rw [← hcnt]
    refine Finset.card_bij (fun j _ => (j + j₀) % K) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨Nat.mod_lt _ hK_pos, ?_⟩
      have heq : syracuseStep^[j] m₀ = syracuseStep^[(j + j₀) % K] n := by
        rw [hm₀_def, ← Function.iterate_add_apply, hmod_step]
      rw [← heq]; exact hj.2
    · intro a ha b hb hab
      rw [Finset.mem_filter, Finset.mem_range] at ha hb
      have hmod := Nat.ModEq.add_right_cancel' j₀ hab
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hmod
      exact hmod
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_range] at hu
      set j := (u + K - j₀ % K) % K
      refine ⟨j, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ hK_pos, ?_⟩
        have hmodj : (j + j₀) % K = u := by
          have hj₀_lt : j₀ < K := Finset.mem_range.mp hj₀
          dsimp [j]
          rw [Nat.mod_eq_of_lt hj₀_lt, Nat.mod_add_mod]
          have : u + K - j₀ + j₀ = u + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu.1]
        have heq : syracuseStep^[j] m₀ = syracuseStep^[u] n := by
          rw [hm₀_def, ← Function.iterate_add_apply, hmod_step, hmodj]
        rw [heq]; exact hu.2
      · have hj₀_lt : j₀ < K := Finset.mem_range.mp hj₀
        dsimp [j]
        rw [Nat.mod_eq_of_lt hj₀_lt, Nat.mod_add_mod]
        have : u + K - j₀ + j₀ = u + K := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu.1]
  -- Key observation: `m₀` MUST be a circuit bottom (i.e. step `K - 1` of `m₀` has `v₂ ≥ 2`)!
  -- Because if `syracuseVal (syracuseStep^[K - 1] m₀) = 1`, then `m₀ = (3 * prev + 1) / 2 > prev ≥ m₀`, impossible!
  have hprev_ge2 : 2 ≤ syracuseVal (syracuseStep^[K - 1] m₀) := by
    by_contra hlt
    have hprev_odd := odd_syracuseStep_iter hm₀_odd (K - 1)
    have hv1 : syracuseVal (syracuseStep^[K - 1] m₀) = 1 := by
      have := syracuseVal_pos hprev_odd; omega
    have hstep := two_pow_mul_syracuseStep (syracuseStep^[K - 1] m₀)
    rw [hv1, pow_one] at hstep
    have hret : syracuseStep (syracuseStep^[K - 1] m₀) = m₀ := by
      have h1 : syracuseStep^[K] m₀ = syracuseStep (syracuseStep^[K - 1] m₀) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK_pos]
        exact Function.iterate_succ_apply' syracuseStep (K - 1) m₀
      exact h1.symm.trans hm₀_per
    rw [hret] at hstep
    have hmin_prev := hm₀_min (K - 1)
    have hprev_pos : 1 ≤ syracuseStep^[K - 1] m₀ := by obtain ⟨t, ht⟩ := hprev_odd; omega
    omega
  -- Now `circuitRise m₀ r = K`! (Because `syracuseGeTwoCount m₀ (circuitRise m₀ r) = r = syracuseGeTwoCount m₀ K`,
  -- and BOTH `K - 1` and `circuitRise m₀ r - 1` are the `r`-th `v₂ ≥ 2` index!)
  have hKr_eq_K : circuitRise m₀ r = K := by
    have hcnt_r := (circuitNext_iter_eq_syracuse hm₀_odd r).2.1
    have hKr_pos : 1 ≤ circuitRise m₀ r :=
      le_trans (circuitRiseStep_pos hm₀_odd) (circuitRiseStep_le_circuitRise hr1)
    have hKr_last : 2 ≤ syracuseVal (syracuseStep^[circuitRise m₀ r - 1] m₀) := by
      have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
      have hrise_r : circuitRise m₀ r =
          circuitRise m₀ (r - 1) + circuitRiseStep (circuitNext^[r - 1] m₀) := by
        conv_lhs => rw [hr_eq]
        simp [circuitRise, Finset.sum_range_succ]
      have hnr_odd := odd_circuitNext_iter hm₀_odd (r - 1)
      have hkr_pos := circuitRiseStep_pos hnr_odd
      have hprev := (circuitNext_iter_eq_syracuse hm₀_odd (r - 1)).1
      have hval := (circuitNext_eq_syracuseStep_iter hnr_odd).2.1
      have hstep : syracuseStep^[circuitRise m₀ r - 1] m₀ =
          syracuseStep^[circuitRiseStep (circuitNext^[r - 1] m₀) - 1] (circuitNext^[r - 1] m₀) := by
        have hidx : circuitRise m₀ r - 1 =
            (circuitRiseStep (circuitNext^[r - 1] m₀) - 1) + circuitRise m₀ (r - 1) := by omega
        rw [hidx, Function.iterate_add_apply, hprev]
      rw [hstep, hval]; have := (circuitNext_spec hnr_odd).1; omega
    by_contra hne_K
    rcases lt_or_gt_of_ne hne_K with hlt | hgt
    · -- `circuitRise m₀ r < K`, so `K - 1 ∉ range (circuitRise m₀ r)` yet `K - 1 ∈ range K` has `v₂ ≥ 2`,
      -- forcing `syracuseGeTwoCount m₀ (circuitRise m₀ r) < syracuseGeTwoCount m₀ K`!
      have hsub : (Finset.range (circuitRise m₀ r)).filter
            (fun j => 2 ≤ syracuseVal (syracuseStep^[j] m₀)) ⊂
          (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] m₀)) := by
        rw [Finset.ssubset_iff_of_subset
          (Finset.filter_subset_filter _ (Finset.range_mono hlt.le))]
        exact ⟨K - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprev_ge2⟩,
          by simp; omega⟩
      have hcard := Finset.card_lt_card hsub
      unfold syracuseGeTwoCount at hcnt_r hm₀_cnt
      omega
    · have hsub : (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] m₀)) ⊂
          (Finset.range (circuitRise m₀ r)).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] m₀)) := by
        rw [Finset.ssubset_iff_of_subset
          (Finset.filter_subset_filter _ (Finset.range_mono hgt.le))]
        exact ⟨circuitRise m₀ r - 1,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hKr_last⟩,
          by simp; omega⟩
      have hcard := Finset.card_lt_card hsub
      unfold syracuseGeTwoCount at hcnt_r hm₀_cnt
      omega
  -- Therefore `circuitNext^[r] m₀ = m₀`, and every `circuitNext^[j] m₀ ≥ m₀`!
  have hnd : ∀ j ∈ Finset.Icc 1 r, m₀ ≤ circuitNext^[j] m₀ := by
    intro j _
    rw [← (circuitNext_iter_eq_syracuse hm₀_odd j).1]
    exact hm₀_min _
  -- Check contraction `3^K < 2^(circuitClock m₀ r)` directly from `open_circuit_arch`?
  -- Even simpler: from `open_circuit_product_identity`, `2^L * ∏ (a_j 2^k_j - 1) = ∏ (a_j 3^k_j - 1)`,
  -- which gives `3^K < 2^(K + L)` immediately because `(a_j 3^k_j - 1) * 2^k_j > (a_j 2^k_j - 1) * 3^k_j`!
  have hret_r : circuitNext^[r] m₀ = m₀ := by
    rw [← (circuitNext_iter_eq_syracuse hm₀_odd r).1, hKr_eq_K, hm₀_per]
  have hcontract : 3 ^ circuitRise m₀ r < 2 ^ circuitClock m₀ r := by
    have hid := open_circuit_product_identity hm₀_odd r
    rw [hret_r] at hid
    have hm₀_pos : 0 < m₀ := by obtain ⟨t, ht⟩ := hm₀_odd; omega
    have hprod_eq :
        2 ^ circuitDrop m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀ =
          ∏ j ∈ Finset.range r,
            (circuitParam (circuitNext^[j] m₀) * 3 ^ circuitRiseStep (circuitNext^[j] m₀) - 1) := by
      have hrew : 2 ^ circuitDrop m₀ r * m₀ * ∏ j ∈ Finset.range r, circuitNext^[j] m₀ =
          m₀ * (2 ^ circuitDrop m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀) := by ring
      rw [hrew] at hid
      exact Nat.eq_of_mul_eq_mul_left hm₀_pos hid
    have hstep_lt : ∀ j ∈ Finset.range r,
        3 ^ circuitRiseStep (circuitNext^[j] m₀) * circuitNext^[j] m₀ <
          2 ^ circuitRiseStep (circuitNext^[j] m₀) *
            (circuitParam (circuitNext^[j] m₀) * 3 ^ circuitRiseStep (circuitNext^[j] m₀) - 1) := by
      intro j _
      have hj_odd := odd_circuitNext_iter hm₀_odd j
      obtain ⟨_, ha_pos, hbot⟩ := circuitParam_spec hj_odd
      have hk_pos := circuitRiseStep_pos hj_odd
      have h2lt3 : 2 ^ circuitRiseStep (circuitNext^[j] m₀) < 3 ^ circuitRiseStep (circuitNext^[j] m₀) :=
        Nat.pow_lt_pow_left (by norm_num) (by omega)
      have ha3 : 1 ≤ circuitParam (circuitNext^[j] m₀) * 3 ^ circuitRiseStep (circuitNext^[j] m₀) :=
        Nat.mul_pos ha_pos (by positivity)
      have h2lt3Z : (2 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) <
          (3 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) := by exact_mod_cast h2lt3
      have hbotZ : (circuitNext^[j] m₀ : ℤ) + 1 =
          (circuitParam (circuitNext^[j] m₀) : ℤ) * (2 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) := by
        exact_mod_cast hbot
      zify [ha3]
      have hdiff :
          (2 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) *
              ((circuitParam (circuitNext^[j] m₀) : ℤ) *
                (3 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) - 1) -
            (3 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) * (circuitNext^[j] m₀ : ℤ) =
          (3 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) -
            (2 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) := by
        have : (circuitNext^[j] m₀ : ℤ) =
            (circuitParam (circuitNext^[j] m₀) : ℤ) *
              (2 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) - 1 := by linarith
        rw [this]; ring
      linarith
    have hprod_lt :
        ∏ j ∈ Finset.range r, (3 ^ circuitRiseStep (circuitNext^[j] m₀) * circuitNext^[j] m₀) <
        ∏ j ∈ Finset.range r, (2 ^ circuitRiseStep (circuitNext^[j] m₀) *
          (circuitParam (circuitNext^[j] m₀) * 3 ^ circuitRiseStep (circuitNext^[j] m₀) - 1)) := by
      have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr hr1
      rw [← Finset.mul_prod_erase (Finset.range r) _ h0,
          ← Finset.mul_prod_erase (Finset.range r) _ h0]
      have hle_rest :
          ∏ j ∈ (Finset.range r).erase 0,
            (3 ^ circuitRiseStep (circuitNext^[j] m₀) * circuitNext^[j] m₀) ≤
          ∏ j ∈ (Finset.range r).erase 0,
            (2 ^ circuitRiseStep (circuitNext^[j] m₀) *
              (circuitParam (circuitNext^[j] m₀) * 3 ^ circuitRiseStep (circuitNext^[j] m₀) - 1)) :=
        Finset.prod_le_prod' fun j hj => (hstep_lt j (Finset.mem_of_mem_erase hj)).le
      have hpos_rest :
          0 < ∏ j ∈ (Finset.range r).erase 0,
            (3 ^ circuitRiseStep (circuitNext^[j] m₀) * circuitNext^[j] m₀) :=
        Finset.prod_pos fun j _ =>
          Nat.mul_pos (by positivity) (by obtain ⟨t, ht⟩ := odd_circuitNext_iter hm₀_odd j; omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_rest)
        (Nat.mul_lt_mul_of_pos_right (hstep_lt 0 h0) (lt_of_lt_of_le hpos_rest hle_rest))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← hprod_eq] at hprod_lt
    have hrew : 2 ^ circuitRise m₀ r * (2 ^ circuitDrop m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀) =
        2 ^ circuitClock m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀ := by
      unfold circuitClock; rw [pow_add, mul_assoc]
    change 3 ^ circuitRise m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀ <
        2 ^ circuitRise m₀ r * (2 ^ circuitDrop m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀) at hprod_lt
    rw [hrew] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  -- Apply `open_circuit_strict_descent`! It forces `m₀ = 1`!
  have hm₀_eq_one : m₀ = 1 := by
    by_contra hne1
    have hgt1 : 1 < m₀ := by obtain ⟨t, ht⟩ := hm₀_odd; omega
    obtain ⟨j, hj, hlt⟩ := open_circuit_strict_descent hm₀_odd hgt1 hr1 hr3 hcontract
    have hge := hnd j hj
    omega
  -- Since `m₀ = 1`, every iterate of `1` under `syracuseStep` is `1`, so `n = 1` and `K = r`!
  have hsyr1 : ∀ t : ℕ, syracuseStep^[t] 1 = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold syracuseStep syracuseVal
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [show 3 * 1 + 1 = 2 ^ 2 by norm_num, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
      norm_num
  have hn1 : n = 1 := by
    have h1 := hm₀_min (K - j₀)
    have hstep_n : syracuseStep^[K - j₀] m₀ = n := by
      have hj₀_lt : j₀ < K := Finset.mem_range.mp hj₀
      rw [hm₀_def, ← Function.iterate_add_apply, show K - j₀ + j₀ = K by omega, hper]
    rw [hm₀_eq_one, hsyr1] at hstep_n
    exact hstep_n.symm
  have hKr : K = r := by
    rw [hn1] at hcnt
    have h1 : syracuseGeTwoCount 1 K = K := by
      unfold syracuseGeTwoCount
      have : (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] 1)) = Finset.range K := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro _
        rw [hsyr1 j]
        have : syracuseVal 1 = 2 := by
          unfold syracuseVal
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          rw [show 3 * 1 + 1 = 2 ^ 2 by norm_num, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
        omega
      rw [this, Finset.card_range]
    omega
  exact ⟨hn1, hKr⟩

/-- **Unconditional 3-Circuit Cycle Exclusion on literal `Collatz.step`:**
Every positive odd Syracuse cycle with `r ∈ {1, 2, 3}` steps of valuation `v₂ ≥ 2`
is the literal Collatz cycle `1 → 4 → 2 → 1`. -/
theorem no_le_three_circuit_cycle_collatz {n K r : ℕ} (hn : Odd n)
    (hper : syracuseStep^[K] n = n)
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hcnt : syracuseGeTwoCount n K = r) :
    n = 1 ∧ Collatz.step^[3] n = n := by
  obtain ⟨rfl, _⟩ := no_le_three_circuit_cycle_syracuse hn hper hr1 hr3 hcnt
  exact ⟨rfl, by decide⟩

/-! ## Section 6: Sharp `23/5` (`3x + 5`) denominator control -/

/-- **Sharp denominator control (`23/5` rational lap in `3x + 5`):**
The 2-circuit lap `23 → 37 → 29 → 23` in `3x + 5` has word `(2, 1), (1, 1)` (`K = 3, L = 2, D = 5`)
with `a_0 = 7/5 > 1, a_1 = 17/5 > 1`. Unlike `7/23`, it PASSES both the `ρ = 1` ceiling (`12 ≤ 16`)
and the old `mod 2^(ℓ + 1)` sharpening (`44 ≤ 52`), and is rejected ONLY by the upgraded iterated
`q = 1` sharpening (`mod 2^(ℓ_j + k_{j+1} + 1)`, where `ρ = (3, 13)` gives `1100 ≤ 988` false). -/
theorem rational_lap_23_5_sharp_control :
    2 ^ (1 + 1) * ((2 ^ 2 - 1) * (2 ^ 1 - 1)) ≤ (3 ^ 2 - 1) * (3 ^ 1 - 1) ∧
    2 ^ (1 + 1) * ((3 * 2 ^ 2 - 1) * (1 * 2 ^ 1 - 1)) ≤ (3 * 3 ^ 2 - 1) * (1 * 3 ^ 1 - 1) ∧
    ¬ (2 ^ (1 + 1) * ((3 * 2 ^ 2 - 1) * (13 * 2 ^ 1 - 1)) ≤
        (3 * 3 ^ 2 - 1) * (13 * 3 ^ 1 - 1)) := by
  decide

end OpenCircuitDescent
end Langlands
