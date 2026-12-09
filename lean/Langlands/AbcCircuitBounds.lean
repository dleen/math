import Langlands.SubLog3ClockExcess

/-!
# Sharp `√(log₂ 3) + ε` Syracuse Clock-Excess & Circuit Bounds from Effective Rational `abc`

Assuming the verbatim rational `abc` statement from `AbcInequalityRationals.lean`
(`∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)`), this module
applies `abc` to the **exact two-run circuit transition equation**
`u * 3^p + (2^ℓ - 1) = 2^(q + ℓ) * m` (rather than the single-step or cycle-gap equations
where `abc` is size-vacuous or weaker than Rhin/Chudnovsky).

Key kernel-checked results (zero `sorry`, zero custom axioms, zero `native_decide`):

1. **Exact Two-Run Cofactor Inequality (`abc_twoRun_cofactor_bound`):**
   For every odd `y`, every `ε > 0`, `K > 0` satisfying `NaturalInequalityAt ε K`,
   `2^q ≤ K * 6^(1 + ε) * u^(1 + ε) * m^ε * 2^(ε * ℓ)`.
   The key cancellation is that `d = gcd(u * 3^p, 2^ℓ - 1)` is odd and divides `2^(q + ℓ) * m`,
   hence `d ∣ m`, giving `rad(abc) ≤ 6 * u * m * 2^ℓ / d^2`, so `d` drops out cleanly.
2. **Two-Run Slope Collapse (`abc_twoRun_slope_collapse`):**
   Collapses the two-run rise coefficient from `1 + log₂ 3 ≈ 2.585` (and Matveev's
   `1 + log₂ 3 - 2^(-48)` in `SubLog3ClockExcess`) down to `1 + (1 + log₂ 3) * ε`
   (arbitrarily close to `1`), up to an explicit additive constant `abcConst ε K`.
3. **Two-Circuit Height Contraction to Base `√(log₂ 3) + ε` (`abc_twoCircuit_height_contraction`):**
   With `β ε = √(α + (α² - 1) ε) → √(log₂ 3) ≈ 1.258953 < 1.584963 = log₂ 3`,
   `H₂ + B ≤ β² * (H₀ + B)` for an explicit shift `B = abcShift ε K`.
4. **All-Start, All-`r` Propagations:**
   `abc_circuitRise_le`, `abc_syracuse_clock_excess`, `abc_open_circuit_effective_K_bound`,
   and `abc_positive_window_emptiness`, plus direct instantiation from `AbcInequality`
   giving base `< 13 / 10` at `n = 20` (`abc_base_lt_13_10`, `abc_syracuse_clock_excess_of_statement`).
5. **Exact Sharpness Control (`abc_sqrt_alpha_sharp_control`):**
   Proves that the full all-pairs multi-step `abc` system `∀ i < j, x j + α * x i ≤ h j`
   admits the exact extremal solution `x j = (√α)^j / (1 + √α)`, `h j = (√α)^j`, certifying
   why pairwise/block `abc` alone hits a hard floor at `√(log₂ 3) > 1` and cannot cross below `1`.
6. **Direct Cycle-Gap Bound (`abc_cycle_gap_bound`):**
   Records the direct `abc` lower bound on `2^K - 3^R` for `3^R < 2^K`.
-/

namespace Langlands.AbcCircuitBounds

open Real Finset
open Langlands.SyracuseClockExcess
open Langlands.OpenCircuitDescent
open Langlands.AdelicEndpointInversion
open Langlands.SubLog3ClockExcess

/-! ## Section 1: Verbatim Rational `abc` Statement (from `AbcInequalityRationals.lean`) -/

/-- Radical of a natural number: product of its distinct prime factors. -/
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- Rational `abc` inequality at exponent `1 + ε` and constant `K`. -/
def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- Iterated base-2 exponential tower. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- Verbatim statement of `AbcInequalityRationals.Statement`. -/
def AbcInequality : Prop :=
  ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (tower 3 (12 * n + 90) : ℕ)

private lemma tower_pos (h x : ℕ) (hx : 0 < x) : 0 < tower h x := by
  induction h with
  | zero => exact hx
  | succ h _ => exact Nat.pos_of_ne_zero (by unfold tower; positivity)

/-! ## Section 2: Elementary Radical Inequalities -/

private lemma naturalRadical_pos (m : ℕ) : 0 < naturalRadical m := by
  unfold naturalRadical
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

private lemma naturalRadical_le_self {m : ℕ} (hm : 0 < m) : naturalRadical m ≤ m := by
  unfold naturalRadical
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma naturalRadical_mul_le (a b : ℕ) :
    naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
  by_cases ha : a = 0
  · subst ha; simpa [naturalRadical] using Nat.one_le_iff_ne_zero.mpr (naturalRadical_pos b).ne'
  by_cases hb : b = 0
  · subst hb; simpa [naturalRadical] using Nat.one_le_iff_ne_zero.mpr (naturalRadical_pos a).ne'
  unfold naturalRadical
  rw [Nat.primeFactors_mul ha hb]
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      ≤ (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p := by
        rw [← Finset.prod_union_inter]
        exact Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos))

private lemma naturalRadical_pow_le (a k : ℕ) : naturalRadical (a ^ k) ≤ naturalRadical a := by
  cases k with
  | zero => simpa [naturalRadical] using Nat.one_le_iff_ne_zero.mpr (naturalRadical_pos a).ne'
  | succ k =>
    unfold naturalRadical
    rw [Nat.primeFactors_pow a (Nat.succ_ne_zero k)]

private lemma naturalRadical_two : naturalRadical 2 = 2 := by
  unfold naturalRadical
  rw [Nat.prime_two.primeFactors]
  simp

private lemma naturalRadical_three : naturalRadical 3 = 3 := by
  unfold naturalRadical
  rw [Nat.prime_three.primeFactors]
  simp

private lemma naturalRadical_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    naturalRadical a ≤ naturalRadical b := by
  unfold naturalRadical
  have hsub : a.primeFactors ⊆ b.primeFactors := Nat.primeFactors_mono hab hb
  exact Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ =>
    (Nat.prime_of_mem_primeFactors hp).one_lt.le)

/-! ## Section 3: Parameters `abcBase`, `abcConst`, `abcShift` -/

/-- Additive logarithmic constant `C(ε, K) = log₂ K + (1 + ε) log₂ 6`. -/
noncomputable def abcConst (ε K : ℝ) : ℝ :=
  Real.logb 2 K + (1 + ε) * Real.logb 2 6

/-- Per-circuit geometric base `β(ε) = √(α + (α² - 1) ε)` where `α = log₂ 3`. -/
noncomputable def abcBase (ε : ℝ) : ℝ :=
  Real.sqrt (α + (α ^ 2 - 1) * ε)

/-- Affine height shift `B(ε, K) = (α - 1) * C(ε, K) / (β(ε)² - 1)`. -/
noncomputable def abcShift (ε K : ℝ) : ℝ :=
  (α - 1) * abcConst ε K / (abcBase ε ^ 2 - 1)

private lemma alpha_gt_three_halves' : (3 : ℝ) / 2 < α := by
  unfold α Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) hlog2]
  have hpow : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma alpha_lt_eight_fifths' : α < (8 : ℝ) / 5 := by
  unfold α Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ hlog2 (by norm_num)]
  have hpow : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem abcBase_sq {ε : ℝ} (hε : 0 < ε) :
    abcBase ε ^ 2 = α + (α ^ 2 - 1) * ε := by
  have hα := alpha_gt_three_halves'
  have hterm : 0 < (α ^ 2 - 1) * ε := mul_pos (by nlinarith) hε
  unfold abcBase
  exact Real.sq_sqrt (by linarith)

theorem abcBase_gt_one {ε : ℝ} (hε : 0 < ε) : 1 < abcBase ε := by
  have hα := alpha_gt_three_halves'
  have hterm : 0 < (α ^ 2 - 1) * ε := mul_pos (by nlinarith) hε
  unfold abcBase
  calc (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ < Real.sqrt (α + (α ^ 2 - 1) * ε) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)

theorem abcBase_lt_alpha {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : abcBase ε < α := by
  have hα := alpha_gt_three_halves'
  have hterm : 0 < (α ^ 2 - 1) * ε := mul_pos (by nlinarith) hε0
  have hterm_le : (α ^ 2 - 1) * ε ≤ (α ^ 2 - 1) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hε1 (by nlinarith)
  have hsq : α + (α ^ 2 - 1) * ε < α ^ 2 := by nlinarith
  unfold abcBase
  calc Real.sqrt (α + (α ^ 2 - 1) * ε)
      < Real.sqrt (α ^ 2) := Real.sqrt_lt_sqrt (by linarith) hsq
    _ = α := Real.sqrt_sq (by linarith)

theorem abcConst_pos {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) : 0 < abcConst ε K := by
  unfold abcConst
  have h1 : 0 ≤ Real.logb 2 K := Real.logb_nonneg (by norm_num) hK
  have h6 : 0 < Real.logb 2 6 := Real.logb_pos (by norm_num) (by norm_num)
  nlinarith

theorem abcShift_pos {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) : 0 < abcShift ε K := by
  unfold abcShift
  have hα := alpha_gt_three_halves'
  have hC := abcConst_pos hε hK
  have hβ := abcBase_gt_one hε
  have hden : 0 < abcBase ε ^ 2 - 1 := by nlinarith
  exact div_pos (mul_pos (by linarith) hC) hden

/-- For `n = 20` (`ε = 1/21`), the per-circuit base is strictly below `1.3`
(vs. `log₂ 3 ≈ 1.585`). -/
theorem abc_base_lt_13_10 : abcBase (1 / 21) < 13 / 10 := by
  have hα_lt := alpha_lt_eight_fifths'
  have hα_gt := alpha_gt_three_halves'
  unfold abcBase
  rw [Real.sqrt_lt' (by norm_num)]
  nlinarith

/-! ## Section 4: Core Two-Run `abc` Cofactor Bound & Slope Collapse -/

/-- **Exact Two-Run `abc` Cofactor Bound:**
Applying `NaturalInequalityAt ε K` to the exact circuit transition identity
`u * 3^p + (2^ℓ - 1) = 2^(q + ℓ) * m`, the odd gcd `d = gcd(u * 3^p, 2^ℓ - 1)` divides `m`,
canceling completely to yield
`2^q ≤ K * 6^(1 + ε) * u^(1 + ε) * m^ε * 2^(ε * ℓ)`. -/
theorem abc_twoRun_cofactor_bound {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (hABC : NaturalInequalityAt ε K) {y : ℕ} (hy : Odd y) :
    let u := circuitParam y
    let ℓ := circuitDropStep y
    let z := circuitNext y
    let q := circuitRiseStep z
    let m := circuitParam z
    (2 : ℝ) ^ q ≤ K * (6 : ℝ) ^ (1 + ε) * (u : ℝ) ^ (1 + ε) * (m : ℝ) ^ ε * (2 : ℝ) ^ (ε * (ℓ : ℝ)) := by
  intro u ℓ z q m
  set p := circuitRiseStep y
  have hp_pos : 1 ≤ p := circuitRiseStep_pos hy
  obtain ⟨_, hu_pos, _⟩ := circuitParam_spec hy
  obtain ⟨hℓ_pos, hz_odd, hz_pos, hnext_eq⟩ := circuitNext_spec hy
  obtain ⟨_, hm_pos, hz_eq⟩ := circuitParam_spec hz_odd
  set Y := u * 3 ^ p
  have h2ℓ_ge2 : 2 ≤ 2 ^ ℓ := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hℓ_pos)
  have hY_ge3 : 3 ≤ Y := le_trans (by norm_num)
    ((Nat.pow_le_pow_right (by norm_num) hp_pos).trans (Nat.le_mul_of_pos_left _ hu_pos))
  have h2run : Y + (2 ^ ℓ - 1) = 2 ^ (q + ℓ) * m := by
    have h1 : 2 ^ ℓ * (z + 1) = Y - 1 + 2 ^ ℓ := by
      have : 2 ^ ℓ * z = Y - 1 := hnext_eq.symm
      nlinarith
    have h2 : 2 ^ (q + ℓ) * m = 2 ^ ℓ * (z + 1) := by
      rw [hz_eq, pow_add]; ring
    omega
  set d := Nat.gcd Y (2 ^ ℓ - 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right Y (by omega : 0 < 2 ^ ℓ - 1)
  have hd_Y : d ∣ Y := Nat.gcd_dvd_left _ _
  have hd_b : d ∣ 2 ^ ℓ - 1 := Nat.gcd_dvd_right _ _
  have hd_sum : d ∣ 2 ^ (q + ℓ) * m := by rw [← h2run]; exact dvd_add hd_Y hd_b
  have hd_odd : Odd d := by
    have hodd_b : Odd (2 ^ ℓ - 1) := by
      have heven : Even (2 ^ ℓ) := Even.pow_of_ne_zero even_two (by omega)
      obtain ⟨t, ht⟩ := heven
      refine ⟨t - 1, ?_⟩
      omega
    exact hodd_b.of_dvd_nat hd_b
  have hcop_d2 : Nat.Coprime d (2 ^ (q + ℓ)) :=
    (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h2d => Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr h2d)))).pow_right _
  have hd_m : d ∣ m := hcop_d2.dvd_of_dvd_mul_left hd_sum
  set a := Y / d
  set b := (2 ^ ℓ - 1) / d
  set c := 2 ^ (q + ℓ) * (m / d)
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd (by positivity) hd_Y) hd_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) hd_b) hd_pos
  have hcop_ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hd_pos
  have habc_eq : a + b = c := by
    have h1 : d * (a + b) = d * c := by
      calc d * (a + b) = d * (Y / d) + d * ((2 ^ ℓ - 1) / d) := by ring
        _ = Y + (2 ^ ℓ - 1) := by rw [Nat.mul_div_cancel' hd_Y, Nat.mul_div_cancel' hd_b]
        _ = 2 ^ (q + ℓ) * m := h2run
        _ = 2 ^ (q + ℓ) * (d * (m / d)) := by rw [Nat.mul_div_cancel' hd_m]
        _ = d * c := by dsimp [c]; ring
    exact Nat.eq_of_mul_eq_mul_left hd_pos h1
  have hrad_a : naturalRadical a ≤ 3 * u := by
    have ha_dvd : a ∣ Y := Nat.div_dvd_of_dvd hd_Y
    have hY_ne : Y ≠ 0 := by positivity
    calc naturalRadical a
        ≤ naturalRadical Y := naturalRadical_le_of_dvd ha_dvd hY_ne
      _ ≤ naturalRadical u * naturalRadical (3 ^ p) := naturalRadical_mul_le u (3 ^ p)
      _ ≤ u * naturalRadical 3 := Nat.mul_le_mul (naturalRadical_le_self hu_pos) (naturalRadical_pow_le 3 p)
      _ = 3 * u := by rw [naturalRadical_three]; ring
  have hrad_b : naturalRadical b ≤ b := naturalRadical_le_self hb_pos
  have hrad_c : naturalRadical c ≤ 2 * (m / d) := by
    have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm_pos hd_m) hd_pos
    calc naturalRadical c
        ≤ naturalRadical (2 ^ (q + ℓ)) * naturalRadical (m / d) := naturalRadical_mul_le _ _
      _ ≤ naturalRadical 2 * (m / d) :=
          Nat.mul_le_mul (naturalRadical_pow_le 2 (q + ℓ)) (naturalRadical_le_self hmd_pos)
      _ = 2 * (m / d) := by rw [naturalRadical_two]
  have hrad_all : naturalRadical (a * b * c) ≤ 6 * u * (m / d) * b := by
    calc naturalRadical (a * b * c)
        ≤ naturalRadical (a * b) * naturalRadical c := naturalRadical_mul_le _ _
      _ ≤ (naturalRadical a * naturalRadical b) * naturalRadical c :=
          Nat.mul_le_mul_right _ (naturalRadical_mul_le a b)
      _ ≤ (3 * u * b) * (2 * (m / d)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hrad_a hrad_b) hrad_c
      _ = 6 * u * (m / d) * b := by ring
  have hdb_le : d * b ≤ 2 ^ ℓ := by
    rw [Nat.mul_div_cancel' hd_b]; omega
  have hrad_real : (naturalRadical (a * b * c) : ℝ) ≤
      (6 : ℝ) * (u : ℝ) * (m : ℝ) * (2 : ℝ) ^ ℓ / ((d : ℝ) ^ 2) := by
    have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    rw [le_div_iff₀ (sq_pos_of_pos hd_rpos)]
    have hnat : naturalRadical (a * b * c) * d ^ 2 ≤ 6 * u * m * 2 ^ ℓ := by
      calc naturalRadical (a * b * c) * d ^ 2
          ≤ (6 * u * (m / d) * b) * d ^ 2 := Nat.mul_le_mul_right _ hrad_all
        _ = 6 * u * (d * (m / d)) * (d * b) := by ring
        _ = 6 * u * m * (d * b) := by rw [Nat.mul_div_cancel' hd_m]
        _ ≤ 6 * u * m * 2 ^ ℓ := Nat.mul_le_mul_left _ hdb_le
    exact_mod_cast hnat
  have habc := hABC a b c ha_pos hb_pos hcop_ab habc_eq
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
  have hu_rpos : (0 : ℝ) < u := Nat.cast_pos.mpr hu_pos
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hc_eq : (c : ℝ) = (2 : ℝ) ^ (q + ℓ) * (m : ℝ) / (d : ℝ) := by
    rw [eq_div_iff hd_rpos.ne']
    have hnat : c * d = 2 ^ (q + ℓ) * m := by
      dsimp [c]
      calc 2 ^ (q + ℓ) * (m / d) * d = 2 ^ (q + ℓ) * (d * (m / d)) := by ring
        _ = 2 ^ (q + ℓ) * m := by rw [Nat.mul_div_cancel' hd_m]
    exact_mod_cast hnat
  have h1e_pos : 0 < 1 + ε := by linarith
  have hrpow_le :
      (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) ≤
      ((6 : ℝ) * (u : ℝ) * (m : ℝ) * (2 : ℝ) ^ ℓ / ((d : ℝ) ^ 2)) ^ (1 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_real h1e_pos.le
  have hstep1 :
      (2 : ℝ) ^ (q + ℓ) * (m : ℝ) / (d : ℝ) ≤
      K * ((6 : ℝ) * (u : ℝ) * (m : ℝ) * (2 : ℝ) ^ ℓ) ^ (1 + ε) / (((d : ℝ) ^ 2) ^ (1 + ε)) := by
    rw [← hc_eq]
    calc (c : ℝ)
        ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) := habc
      _ ≤ K * ((6 : ℝ) * (u : ℝ) * (m : ℝ) * (2 : ℝ) ^ ℓ / ((d : ℝ) ^ 2)) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hrpow_le hK.le
      _ = K * ((6 : ℝ) * (u : ℝ) * (m : ℝ) * (2 : ℝ) ^ ℓ) ^ (1 + ε) / (((d : ℝ) ^ 2) ^ (1 + ε)) := by
          rw [Real.div_rpow (by positivity) (by positivity), mul_div_assoc]
  have hd_cancel : (d : ℝ) ≤ ((d : ℝ) ^ 2) ^ (1 + ε) := by
    have hsq_ge : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hpow_ge : (d : ℝ) ^ 2 ≤ ((d : ℝ) ^ 2) ^ (1 + ε) := by
      calc (d : ℝ) ^ 2 = ((d : ℝ) ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((d : ℝ) ^ 2) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
    linarith
  have hstep2 :
      (2 : ℝ) ^ (q + ℓ) * (m : ℝ) ≤ K * ((6 : ℝ) * (u : ℝ) * (m : ℝ) * (2 : ℝ) ^ ℓ) ^ (1 + ε) := by
    have hmul := mul_le_mul_of_nonneg_right hstep1 hd_rpos.le
    rw [div_mul_cancel₀ _ hd_rpos.ne'] at hmul
    have hdiv_le :
        K * ((6 : ℝ) * (u : ℝ) * (m : ℝ) * (2 : ℝ) ^ ℓ) ^ (1 + ε) / (((d : ℝ) ^ 2) ^ (1 + ε)) * (d : ℝ) ≤
        K * ((6 : ℝ) * (u : ℝ) * (m : ℝ) * (2 : ℝ) ^ ℓ) ^ (1 + ε) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hd_cancel (by positivity)
    exact hmul.trans hdiv_le
  have hexpand :
      ((6 : ℝ) * (u : ℝ) * (m : ℝ) * (2 : ℝ) ^ ℓ) ^ (1 + ε) =
      (6 : ℝ) ^ (1 + ε) * (u : ℝ) ^ (1 + ε) * (m : ℝ) ^ (1 + ε) * ((2 : ℝ) ^ ℓ) ^ (1 + ε) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
  rw [hexpand, pow_add] at hstep2
  have hm_split : (m : ℝ) ^ (1 + ε) = (m : ℝ) * (m : ℝ) ^ ε := by
    rw [Real.rpow_add hm_rpos, Real.rpow_one]
  have h2ℓ_split : ((2 : ℝ) ^ ℓ) ^ (1 + ε) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (ε * (ℓ : ℝ)) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, ← Real.rpow_natCast (2 : ℝ) ℓ,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (ℓ : ℝ) ε]
  rw [hm_split, h2ℓ_split] at hstep2
  have hpos_m2ℓ : 0 < (2 : ℝ) ^ ℓ * (m : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos_m2ℓ
  calc (2 : ℝ) ^ q * ((2 : ℝ) ^ ℓ * (m : ℝ))
      = (2 : ℝ) ^ q * (2 : ℝ) ^ ℓ * (m : ℝ) := by ring
    _ ≤ K * ((6 : ℝ) ^ (1 + ε) * (u : ℝ) ^ (1 + ε) * ((m : ℝ) * (m : ℝ) ^ ε) *
          ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (ε * (ℓ : ℝ)))) := hstep2
    _ = K * (6 : ℝ) ^ (1 + ε) * (u : ℝ) ^ (1 + ε) * (m : ℝ) ^ ε * (2 : ℝ) ^ (ε * (ℓ : ℝ)) *
          ((2 : ℝ) ^ ℓ * (m : ℝ)) := by ring

/-- **Sharp Two-Run Slope Collapse:**
Under `NaturalInequalityAt ε K`, EVERY positive odd integer `y` satisfies
`p + q ≤ (1 + (1 + α) ε) * log₂(y + 1) + abcConst ε K`. -/
theorem abc_twoRun_slope_collapse {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K)
    (hABC : NaturalInequalityAt ε K) {y : ℕ} (hy : Odd y) :
    (circuitRiseStep y : ℝ) + (circuitRiseStep (circuitNext y) : ℝ) ≤
      (1 + (1 + α) * ε) * Real.logb 2 ((y : ℝ) + 1) + abcConst ε K := by
  set p := circuitRiseStep y
  set u := circuitParam y
  set ℓ := circuitDropStep y
  set z := circuitNext y
  set q := circuitRiseStep z
  set m := circuitParam z
  set H := Real.logb 2 ((y : ℝ) + 1)
  have hp_pos : 1 ≤ p := circuitRiseStep_pos hy
  obtain ⟨_, hu_pos, hy_eq⟩ := circuitParam_spec hy
  obtain ⟨hℓ_pos, hz_odd, hz_pos, hnext_eq⟩ := circuitNext_spec hy
  obtain ⟨_, hm_pos, hz_eq⟩ := circuitParam_spec hz_odd
  have hq_pos : 1 ≤ q := circuitRiseStep_pos hz_odd
  have hK_pos : 0 < K := by linarith
  have hH_eq : H = (p : ℝ) + Real.logb 2 (u : ℝ) := by
    have hy_r : (y : ℝ) + 1 = (u : ℝ) * (2 : ℝ) ^ p := by exact_mod_cast hy_eq
    dsimp only [H]
    rw [hy_r, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
  have hlog_u_nn : 0 ≤ Real.logb 2 (u : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hu_pos)
  have hlog_u_le_H : Real.logb 2 (u : ℝ) ≤ H := by
    have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    linarith
  have h2ℓm_lt_Y : 2 ^ ℓ * m < u * 3 ^ p := by
    have h2ℓ_lt : 2 ^ ℓ < u * 3 ^ p := by
      have h1 : 2 ^ ℓ * z = u * 3 ^ p - 1 := hnext_eq.symm
      have h2 : 2 ^ ℓ ≤ 2 ^ ℓ * z := Nat.le_mul_of_pos_right _ hz_pos
      have hY3 : 3 ≤ u * 3 ^ p := le_trans (by norm_num)
        ((Nat.pow_le_pow_right (by norm_num) hp_pos).trans (Nat.le_mul_of_pos_left _ hu_pos))
      omega
    have h2q : 2 ≤ 2 ^ q := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq_pos)
    have h2run : 2 ^ q * (2 ^ ℓ * m) = u * 3 ^ p + (2 ^ ℓ - 1) := by
      have h1 : 2 ^ ℓ * (z + 1) = u * 3 ^ p - 1 + 2 ^ ℓ := by
        have : 2 ^ ℓ * z = u * 3 ^ p - 1 := hnext_eq.symm
        nlinarith
      have h2 : 2 ^ q * (2 ^ ℓ * m) = 2 ^ ℓ * (z + 1) := by rw [hz_eq]; ring
      have h2ℓ : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
      omega
    have h2mul : 2 * (2 ^ ℓ * m) ≤ 2 ^ q * (2 ^ ℓ * m) := Nat.mul_le_mul_right _ h2q
    have h2ℓ : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
    have hlt2 : 2 * (2 ^ ℓ * m) < 2 * (u * 3 ^ p) := by omega
    omega
  have hℓm_le_αH : (ℓ : ℝ) + Real.logb 2 (m : ℝ) ≤ α * H := by
    have hr : (2 : ℝ) ^ ℓ * (m : ℝ) < (u : ℝ) * (3 : ℝ) ^ p := by exact_mod_cast h2ℓm_lt_Y
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hr
    rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    change (ℓ : ℝ) + Real.logb 2 (m : ℝ) < Real.logb 2 (u : ℝ) + (p : ℝ) * α at hlog
    have hα_gt := alpha_gt_three_halves'
    have hu_le : Real.logb 2 (u : ℝ) ≤ α * Real.logb 2 (u : ℝ) := by nlinarith
    rw [hH_eq]; linarith
  have hraw := abc_twoRun_cofactor_bound hε hK_pos hABC hy
  have hlog_raw := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hraw
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog_raw
  have hq_le : (q : ℝ) ≤ (1 + ε) * Real.logb 2 (u : ℝ) + ε * ((ℓ : ℝ) + Real.logb 2 (m : ℝ)) +
      abcConst ε K := by
    unfold abcConst; linarith
  have hε_u : ε * Real.logb 2 (u : ℝ) ≤ ε * H := mul_le_mul_of_nonneg_left hlog_u_le_H hε.le
  have hε_ℓm : ε * ((ℓ : ℝ) + Real.logb 2 (m : ℝ)) ≤ ε * (α * H) :=
    mul_le_mul_of_nonneg_left hℓm_le_αH hε.le
  linarith

/-! ## Section 5: Two-Circuit Contraction to Base `√(log₂ 3) + ε` and All-`r` Propagations -/

/-- **Two-Circuit Height Contraction (`H₂ + B ≤ β² (H₀ + B)`):**
Under `NaturalInequalityAt ε K`, the shifted height `log₂(y + 1) + abcShift ε K` grows by at most
`abcBase ε ^ 2 = α + (α² - 1) ε` across two circuits (so per-circuit base `β → √(log₂ 3)`). -/
theorem abc_twoCircuit_height_contraction {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K)
    (hABC : NaturalInequalityAt ε K) {y : ℕ} (hy : Odd y) :
    Real.logb 2 ((circuitNext^[2] y : ℝ) + 1) + abcShift ε K ≤
      abcBase ε ^ 2 * (Real.logb 2 ((y : ℝ) + 1) + abcShift ε K) := by
  have hy1 : Odd (circuitNext y) := (circuitNext_spec hy).2.1
  have h1 := oneCircuit_log_height_step hy
  have h2 := oneCircuit_log_height_step hy1
  have h2r := abc_twoRun_slope_collapse hε hK hABC hy
  have hα := alpha_gt_three_halves'
  have hβ2 := abcBase_sq hε
  have hβ1 := abcBase_gt_one hε
  have hden_ne : abcBase ε ^ 2 - 1 ≠ 0 := by nlinarith
  have hB_id : (α - 1) * abcConst ε K + abcShift ε K = abcBase ε ^ 2 * abcShift ε K := by
    unfold abcShift
    field_simp [hden_ne]
    ring
  have hstep2 : circuitNext^[2] y = circuitNext (circuitNext y) := rfl
  rw [hstep2]
  have hcomb : Real.logb 2 ((circuitNext (circuitNext y) : ℝ) + 1) ≤
      Real.logb 2 ((y : ℝ) + 1) +
        (α - 1) * ((circuitRiseStep y : ℝ) + (circuitRiseStep (circuitNext y) : ℝ)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left h2r (by linarith : 0 ≤ α - 1)
  have hlin : Real.logb 2 ((y : ℝ) + 1) +
      (α - 1) * ((1 + (1 + α) * ε) * Real.logb 2 ((y : ℝ) + 1) + abcConst ε K) + abcShift ε K =
      (α + (α ^ 2 - 1) * ε) * Real.logb 2 ((y : ℝ) + 1) +
        ((α - 1) * abcConst ε K + abcShift ε K) := by ring
  rw [hβ2] at hB_id ⊢
  linarith

private lemma abc_twoRun_le_shifted {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hK : 1 ≤ K)
    (hABC : NaturalInequalityAt ε K) {y : ℕ} (hy : Odd y) :
    (circuitRiseStep y : ℝ) + (circuitRiseStep (circuitNext y) : ℝ) ≤
      (1 + abcBase ε) * (Real.logb 2 ((y : ℝ) + 1) + abcShift ε K) := by
  have h2r := abc_twoRun_slope_collapse hε0 hK hABC hy
  have hα_gt := alpha_gt_three_halves'
  have hα_lt := alpha_lt_eight_fifths'
  have hβ_gt1 := abcBase_gt_one hε0
  have hβ_ltα := abcBase_lt_alpha hε0 hε1
  have hβ_sq := abcBase_sq hε0
  have hH_nn : 0 ≤ Real.logb 2 ((y : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by obtain ⟨t, rfl⟩ := hy; norm_cast; omega)
  have hC_pos := abcConst_pos hε0 hK
  have hslope_le : (1 + α) * ε ≤ abcBase ε := by
    have hsq : ((1 + α) * ε) ^ 2 ≤ abcBase ε ^ 2 := by
      rw [hβ_sq]
      have hε2 : ε ^ 2 ≤ (1 / 2) * ε := by nlinarith
      have h1a : (1 + α) ^ 2 < 7 := by nlinarith
      have h1 : ((1 + α) * ε) ^ 2 = (1 + α) ^ 2 * ε ^ 2 := by ring
      have h2 : (1 + α) ^ 2 * ε ^ 2 ≤ 7 * ((1 / 2) * ε) := by
        calc (1 + α) ^ 2 * ε ^ 2 ≤ 7 * ε ^ 2 := mul_le_mul_of_nonneg_right h1a.le (sq_nonneg ε)
          _ ≤ 7 * ((1 / 2) * ε) := mul_le_mul_of_nonneg_left hε2 (by norm_num)
      have h3 : (5 / 4 : ℝ) * ε ≤ (α ^ 2 - 1) * ε :=
        mul_le_mul_of_nonneg_right (by nlinarith) hε0.le
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by nlinarith), Real.sqrt_sq (by linarith)] at h1
  have hC_le : abcConst ε K ≤ (1 + abcBase ε) * abcShift ε K := by
    unfold abcShift
    have hβ_sub_pos : 0 < abcBase ε - 1 := by linarith
    have hden_eq : abcBase ε ^ 2 - 1 = (1 + abcBase ε) * (abcBase ε - 1) := by ring
    rw [hden_eq]
    have h1β_ne : (1 + abcBase ε) ≠ 0 := by linarith
    have heq : (1 + abcBase ε) * ((α - 1) * abcConst ε K / ((1 + abcBase ε) * (abcBase ε - 1))) =
        (α - 1) * abcConst ε K / (abcBase ε - 1) := by
      field_simp [h1β_ne, hβ_sub_pos.ne']
    rw [heq, le_div_iff₀ hβ_sub_pos]
    nlinarith
  nlinarith

/-- **Sharp `√(log₂ 3) + ε` Total Rise Bound for `m` Circuits:**
For EVERY odd `y`, EVERY `m : ℕ`, and EVERY `0 < ε ≤ 1/2`, `1 ≤ K` with `NaturalInequalityAt ε K`:
`circuitRise y m ≤ (log₂(y + 1) + abcShift ε K) * ∑_{i < m} (abcBase ε)^i`. -/
theorem abc_circuitRise_le {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hK : 1 ≤ K)
    (hABC : NaturalInequalityAt ε K) {y : ℕ} (hy : Odd y) (m : ℕ) :
    (circuitRise y m : ℝ) ≤
      (Real.logb 2 ((y : ℝ) + 1) + abcShift ε K) * ∑ i ∈ Finset.range m, abcBase ε ^ i := by
  induction m using Nat.strong_induction_on generalizing y with
  | ind m ih =>
    match m with
    | 0 => simp [circuitRise]
    | 1 =>
      simp only [circuitRise, Finset.sum_range_one, Function.iterate_zero, id_eq, pow_zero, mul_one]
      have hB_pos := abcShift_pos hε0 hK
      obtain ⟨_, hu_pos, hy_eq⟩ := circuitParam_spec hy
      have h1 : (2 : ℝ) ^ circuitRiseStep y ≤ (y : ℝ) + 1 := by
        have : 2 ^ circuitRiseStep y ≤ y + 1 := by nlinarith
        exact_mod_cast this
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      linarith
    | m + 2 =>
      have hsplit : circuitRise y (m + 2) =
          (circuitRiseStep y + circuitRiseStep (circuitNext y)) +
            circuitRise (circuitNext^[2] y) m := by
        unfold circuitRise
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.zero_add, Function.iterate_zero, Function.iterate_one, id_eq]
        have hshift :
            ∑ x ∈ Finset.range m, circuitRiseStep (circuitNext^[x + 1 + 1] y) =
            ∑ x ∈ Finset.range m, circuitRiseStep (circuitNext^[x] (circuitNext^[2] y)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [show x + 1 + 1 = x + 2 by omega, Function.iterate_add_apply]
        rw [hshift]; ring
      have hsum_split :
          ∑ i ∈ Finset.range (m + 2), abcBase ε ^ i =
          (1 + abcBase ε) + abcBase ε ^ 2 * ∑ i ∈ Finset.range m, abcBase ε ^ i := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.zero_add, pow_zero, pow_one, Finset.mul_sum]
        have hcongr : ∑ x ∈ Finset.range m, abcBase ε ^ (x + 1 + 1) =
            ∑ x ∈ Finset.range m, abcBase ε ^ 2 * abcBase ε ^ x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [show x + 1 + 1 = 2 + x by omega, pow_add]
        rw [hcongr]; ring
      rw [hsplit, hsum_split]
      push_cast
      have hpair := abc_twoRun_le_shifted hε0 hε1 hK hABC hy
      have htail := ih m (by omega) (odd_circuitNext_iter hy 2)
      have hH2 := abc_twoCircuit_height_contraction hε0 hK hABC hy
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range m, abcBase ε ^ i :=
        Finset.sum_nonneg (fun i _ => pow_nonneg (by linarith [abcBase_gt_one hε0]) i)
      have htail_bound :
          (circuitRise (circuitNext^[2] y) m : ℝ) ≤
          abcBase ε ^ 2 * (Real.logb 2 ((y : ℝ) + 1) + abcShift ε K) *
            ∑ i ∈ Finset.range m, abcBase ε ^ i :=
        htail.trans (mul_le_mul_of_nonneg_right hH2 hsum_nn)
      linarith

/-- Closed geometric sum for `abcBase ε`. -/
theorem geom_sum_abcBase {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∑ i ∈ Finset.range m, abcBase ε ^ i = (abcBase ε ^ m - 1) / (abcBase ε - 1) :=
  geom_sum_eq (ne_of_gt (abcBase_gt_one hε)) m

/-- **All-Start, All-`r` Syracuse Clock-Excess with Base `√(log₂ 3) + ε`:**
For EVERY odd `y`, EVERY Syracuse horizon `k`, and `r = syracuseGeTwoCount y k`:
`k + 1 ≤ (log₂(y + 1) + abcShift ε K) * (abcBase ε ^ (r + 1) - 1) / (abcBase ε - 1)`. -/
theorem abc_syracuse_clock_excess {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hK : 1 ≤ K)
    (hABC : NaturalInequalityAt ε K) {y k : ℕ} (hy : Odd y) :
    ((k + 1 : ℕ) : ℝ) ≤
      (Real.logb 2 ((y : ℝ) + 1) + abcShift ε K) *
        ((abcBase ε ^ (syracuseGeTwoCount y k + 1) - 1) / (abcBase ε - 1)) := by
  set r := syracuseGeTwoCount y k
  have hcnt := (circuitNext_iter_eq_syracuse hy (r + 1)).2.1
  have hk_lt : k < circuitRise y (r + 1) := by
    by_contra hge
    have hle : circuitRise y (r + 1) ≤ k := by omega
    have hmono : syracuseGeTwoCount y (circuitRise y (r + 1)) ≤ syracuseGeTwoCount y k := by
      unfold syracuseGeTwoCount
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))
    rw [hcnt] at hmono
    omega
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (circuitRise y (r + 1) : ℝ) := by exact_mod_cast hk_lt
  have hrise := abc_circuitRise_le hε0 hε1 hK hABC hy (r + 1)
  rw [geom_sum_abcBase hε0] at hrise
  exact hk1_le.trans hrise

/-- **General `r`-Circuit Effective Finiteness with Base `√(log₂ 3) + ε`:**
Replaces `α = log₂ 3` (and Matveev's `γ ≈ 1.585`) in `open_circuit_effective_K_bound` by
`abcBase ε → √(log₂ 3) ≈ 1.259`:
`2^(K_r) < (2^(abcShift ε K) · r · 2^824 · K_r^10)^((β^r - 1) / (β - 1))`. -/
theorem abc_open_circuit_effective_K_bound {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hK : 1 ≤ K)
    (hABC : NaturalInequalityAt ε K) {n r : ℕ}
    (hn : Odd n) (hr : 1 ≤ r)
    (hnd : ∀ j ∈ Finset.Icc 1 r, n ≤ circuitNext^[j] n)
    (hc : 3 ^ circuitRise n r < 2 ^ circuitClock n r) :
    (2 : ℝ) ^ circuitRise n r <
      ((2 : ℝ) ^ abcShift ε K *
        ((r : ℝ) * (2 : ℝ) ^ (824 : ℕ) * (circuitRise n r : ℝ) ^ (10 : ℕ))) ^
        ((abcBase ε ^ r - 1) / (abcBase ε - 1)) := by
  have hrise := abc_circuitRise_le hε0 hε1 hK hABC hn r
  rw [geom_sum_abcBase hε0] at hrise
  have hrhin := open_circuit_rhin_upper hn hr hnd hc
  generalize (824 : ℕ) = e at hrhin ⊢
  have hrhin_r : (n : ℝ) + 1 < (r : ℝ) * (2 : ℝ) ^ e * (circuitRise n r : ℝ) ^ (10 : ℕ) := by
    have h : ((n + 1 : ℕ) : ℝ) < ((r * 2 ^ e * (circuitRise n r) ^ 10 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hrhin
    push_cast at h
    exact h
  have hβ1 := abcBase_gt_one hε0
  have hE_pos : 0 < (abcBase ε ^ r - 1) / (abcBase ε - 1) := by
    have hpow : 1 < abcBase ε ^ r := one_lt_pow₀ hβ1 (by omega)
    exact div_pos (by linarith) (by linarith)
  have hpow_le :
      (2 : ℝ) ^ circuitRise n r ≤
      ((2 : ℝ) ^ abcShift ε K * ((n : ℝ) + 1)) ^ ((abcBase ε ^ r - 1) / (abcBase ε - 1)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_eq : Real.log ((2 : ℝ) ^ circuitRise n r) ≤
        Real.log (((2 : ℝ) ^ abcShift ε K * ((n : ℝ) + 1)) ^ ((abcBase ε ^ r - 1) / (abcBase ε - 1))) := by
      rw [Real.log_pow, Real.log_rpow (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_right hrise hlog2.le
      have hlogb : Real.logb 2 ((n : ℝ) + 1) * Real.log 2 = Real.log ((n : ℝ) + 1) := by
        unfold Real.logb; field_simp [hlog2.ne']
      calc (circuitRise n r : ℝ) * Real.log 2
          ≤ (Real.logb 2 ((n : ℝ) + 1) + abcShift ε K) *
              ((abcBase ε ^ r - 1) / (abcBase ε - 1)) * Real.log 2 := hmul
        _ = ((abcBase ε ^ r - 1) / (abcBase ε - 1)) *
              (abcShift ε K * Real.log 2 + Real.logb 2 ((n : ℝ) + 1) * Real.log 2) := by ring
        _ = ((abcBase ε ^ r - 1) / (abcBase ε - 1)) *
              (abcShift ε K * Real.log 2 + Real.log ((n : ℝ) + 1)) := by rw [hlogb]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_eq
  have hmul_lt :
      (2 : ℝ) ^ abcShift ε K * ((n : ℝ) + 1) <
      (2 : ℝ) ^ abcShift ε K * ((r : ℝ) * (2 : ℝ) ^ e * (circuitRise n r : ℝ) ^ (10 : ℕ)) :=
    mul_lt_mul_of_pos_left hrhin_r (by positivity)
  exact lt_of_le_of_lt hpow_le (Real.rpow_lt_rpow (by positivity) hmul_lt hE_pos)

/-- **Tao `3`-Adic Positive-Window Emptiness with Base `√(log₂ 3) + ε`:**
Propagates `abcBase ε → √(log₂ 3)` directly into `AdelicEndpointInversion.positive_window_emptiness`. -/
theorem abc_positive_window_emptiness {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hK : 1 ≤ K)
    (hABC : NaturalInequalityAt ε K)
    {w : List ℕ} (hw : ∀ e ∈ w, 1 ≤ e) {v : ℕ} (hv : Odd v)
    (hcongr : 2 ^ wordSum w * v ≡ wordCarry w [MOD 3 ^ w.length])
    {M : ℝ} (hM : 0 < M)
    (hwin : (v : ℝ) ≤ M * ((3 : ℝ) / 2) ^ w.length) :
    let k := w.length
    let r := wordGeTwoCount w
    let t := wordExcess w
    let G_r := (abcBase ε ^ (r + 1) - 1) / (abcBase ε - 1)
    let G_t := (abcBase ε ^ (t + 1) - 1) / (abcBase ε - 1)
    ((k : ℝ) + 1) ≤ G_r * (Real.logb 2 (M * (2 : ℝ) ^ t + 1) + abcShift ε K) ∧
    ((k : ℝ) + 1) ≤ G_t * (Real.logb 2 (M * (2 : ℝ) ^ t + 1) + abcShift ε K) := by
  intro k r t G_r G_t
  obtain ⟨_, hy_odd, _, hy_eq, _, _, hge2⟩ := adelic_endpoint_inversion hw hv hcongr
  set y := (2 ^ wordSum w * v - wordCarry w) / 3 ^ k
  have hcarry_lo : 3 ^ k ≤ wordCarry w + 2 ^ k := wordCarry_lower_bound hw
  have hint : 3 ^ k * (y + 1) ≤ 2 ^ wordSum w * v + 2 ^ k := by
    have hmul : 3 ^ k * (y + 1) = 3 ^ k * y + 3 ^ k := by ring
    change 3 ^ k * y + wordCarry w = 2 ^ wordSum w * v at hy_eq
    omega
  have hS_ge_k : k ≤ wordSum w := by
    dsimp only [k, wordSum]
    clear * - hw
    induction w with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, List.sum_cons]
      have ha : 1 ≤ a := hw a (by simp)
      have hl : l.length ≤ l.sum := ih (fun e he => hw e (by simp [he]))
      omega
  have hy1_le : (y : ℝ) + 1 ≤ M * (2 : ℝ) ^ t + 1 := by
    have hr_int : (3 : ℝ) ^ k * ((y : ℝ) + 1) ≤ (2 : ℝ) ^ wordSum w * (v : ℝ) + (2 : ℝ) ^ k := by
      exact_mod_cast hint
    have h2S : (2 : ℝ) ^ wordSum w = (2 : ℝ) ^ t * (2 : ℝ) ^ k := by
      dsimp only [t, wordExcess, wordSum]
      have hlen : w.length ≤ w.sum := hS_ge_k; rw [← pow_add, show w.sum - w.length + k = w.sum by dsimp only [k]; omega]
    have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have h2_le_3 : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k := by
      exact_mod_cast (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) k)
    have hrhs : (2 : ℝ) ^ wordSum w * (v : ℝ) + (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k * (M * (2 : ℝ) ^ t + 1) := by
      have hv_mul : (2 : ℝ) ^ wordSum w * (v : ℝ) ≤ (2 : ℝ) ^ wordSum w * (M * ((3 : ℝ) / 2) ^ k) :=
        mul_le_mul_of_nonneg_left hwin (by positivity)
      have heq : (2 : ℝ) ^ wordSum w * (M * ((3 : ℝ) / 2) ^ k) = (3 : ℝ) ^ k * (M * (2 : ℝ) ^ t) := by
        rw [h2S, div_pow]
        field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
      linarith
    exact le_of_mul_le_mul_left (hr_int.trans hrhs) h3k_pos
  have hclock := abc_syracuse_clock_excess hε0 hε1 hK hABC (k := k) hy_odd
  rw [hge2] at hclock
  have hlog_le : Real.logb 2 ((y : ℝ) + 1) ≤ Real.logb 2 (M * (2 : ℝ) ^ t + 1) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hy1_le
  have hβ_gt1 := abcBase_gt_one hε0
  have hG_r_nn : 0 ≤ G_r := by
    dsimp only [G_r]
    have hpow : (1 : ℝ) ≤ abcBase ε ^ (r + 1) := one_le_pow₀ hβ_gt1.le
    exact div_nonneg (by linarith) (by linarith)
  have hr_bound : ((k : ℝ) + 1) ≤ G_r * (Real.logb 2 (M * (2 : ℝ) ^ t + 1) + abcShift ε K) := by
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [← hk_cast]
    calc ((k + 1 : ℕ) : ℝ)
        ≤ (Real.logb 2 ((y : ℝ) + 1) + abcShift ε K) * G_r := hclock
      _ ≤ (Real.logb 2 (M * (2 : ℝ) ^ t + 1) + abcShift ε K) * G_r :=
          mul_le_mul_of_nonneg_right (by linarith) hG_r_nn
      _ = G_r * (Real.logb 2 (M * (2 : ℝ) ^ t + 1) + abcShift ε K) := mul_comm _ _
  have hr_le_t : r ≤ t := wordGeTwoCount_le_wordExcess hw
  have hG_mono : G_r ≤ G_t := by
    dsimp only [G_r, G_t]
    have hpow : abcBase ε ^ (r + 1) ≤ abcBase ε ^ (t + 1) := pow_le_pow_right₀ hβ_gt1.le (by omega)
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.logb 2 (M * (2 : ℝ) ^ t + 1) + abcShift ε K := by
    have h1 : 0 ≤ Real.logb 2 (M * (2 : ℝ) ^ t + 1) := by
      apply Real.logb_nonneg (by norm_num)
      have : 0 < M * (2 : ℝ) ^ t := by positivity
      linarith
    have h2 := abcShift_pos hε0 hK
    linarith
  exact ⟨hr_bound, hr_bound.trans (mul_le_mul_of_nonneg_right hG_mono hlog_nn)⟩

/-- Direct instantiation from the verbatim `AbcInequality` (`AbcInequalityRationals.Statement`)
at any `n ≥ 1` (so `ε = 1/(n+1) ≤ 1/2`, with base `abcBase (1/(n+1)) → √(log₂ 3) ≈ 1.259`). -/
theorem abc_syracuse_clock_excess_of_statement (hABC : AbcInequality) {n : ℕ} (hn : 1 ≤ n)
    {y k : ℕ} (hy : Odd y) :
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    let K : ℝ := (tower 3 (12 * n + 90) : ℕ)
    ((k + 1 : ℕ) : ℝ) ≤
      (Real.logb 2 ((y : ℝ) + 1) + abcShift ε K) *
        ((abcBase ε ^ (syracuseGeTwoCount y k + 1) - 1) / (abcBase ε - 1)) := by
  intro ε K
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hK1 : 1 ≤ K := by
    dsimp [K]
    exact_mod_cast tower_pos 3 (12 * n + 90) (by omega)
  exact abc_syracuse_clock_excess hε0 hε1 hK1 (hABC n) hy

/-! ## Section 6: Exact Sharpness Control (`√(log₂ 3)` Floor for Pairwise/Block `abc`) -/

/-- **Exact Sharpness Control:**
The full all-pairs multi-step `abc` system `x_j + α * x_i ≤ h_j` (for all `0 ≤ i < j`)
with `h_j = 1 + (α - 1) * ∑_{t < j} x_t` has the exact extremal solution
`x_j = (√α)^j / (1 + √α)`, `h_j = (√α)^j`. Thus pairwise/block `abc` alone cannot push
the per-circuit growth base below `√(log₂ 3) ≈ 1.258953 > 1`. -/
theorem abc_sqrt_alpha_sharp_control :
    let ρ : ℝ := Real.sqrt α
    let x : ℕ → ℝ := fun j => ρ ^ j / (1 + ρ)
    let h : ℕ → ℝ := fun j => 1 + (α - 1) * ∑ t ∈ Finset.range j, x t
    (1 < ρ) ∧
    (∀ j, h j = ρ ^ j) ∧
    (∀ j, 0 < x j ∧ x j ≤ h j) ∧
    (∀ i j, i < j → x j + α * x i ≤ h j) ∧
    (∀ j, x (j + 1) + α * x j = h (j + 1)) := by
  intro ρ x h
  have hα := alpha_gt_three_halves'
  have hρ_sq : ρ ^ 2 = α := Real.sq_sqrt (by linarith)
  have hρ_gt1 : 1 < ρ := by
    dsimp [ρ]
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ < Real.sqrt α := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  have hρ_sub_pos : 0 < ρ - 1 := by linarith
  have hα_sub : α - 1 = (ρ - 1) * (1 + ρ) := by nlinarith
  have hh_eq : ∀ j, h j = ρ ^ j := by
    intro j
    dsimp [h, x]
    rw [← Finset.sum_div, geom_sum_eq (ne_of_gt hρ_gt1) j, hα_sub]
    field_simp [hρ_sub_pos.ne', h1ρ_pos.ne']
    ring
  refine ⟨hρ_gt1, hh_eq, ?_, ?_, ?_⟩
  · intro j
    rw [hh_eq j]
    dsimp [x]
    constructor
    · exact div_pos (pow_pos (by linarith) j) h1ρ_pos
    · exact div_le_self (pow_nonneg (by linarith) j) (by linarith)
  · intro i j hij
    rw [hh_eq j]
    have hi_le : i ≤ j - 1 := by omega
    have hpow_le : ρ ^ i ≤ ρ ^ (j - 1) := pow_le_pow_right₀ hρ_gt1.le hi_le
    have hxj1 : ρ ^ j = ρ * ρ ^ (j - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
    dsimp [x]
    have hkey : ρ ^ j / (1 + ρ) + α * (ρ ^ (j - 1) / (1 + ρ)) = ρ ^ j := by
      rw [hxj1, ← hρ_sq]
      field_simp [h1ρ_pos.ne']
    have hmono : α * (ρ ^ i / (1 + ρ)) ≤ α * (ρ ^ (j - 1) / (1 + ρ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_le h1ρ_pos.le) (by linarith)
    linarith
  · intro j
    rw [hh_eq (j + 1)]
    dsimp [x]
    rw [pow_succ, ← hρ_sq]
    field_simp [h1ρ_pos.ne']

/-! ## Section 7: Direct Cycle-Gap `abc` Bound -/

/-- Direct `abc` lower bound on `2^K - 3^R` for any `R, K ≥ 1` with `3^R < 2^K`. -/
theorem abc_cycle_gap_bound {ε K_const : ℝ} (hε : 0 < ε) (hK_pos : 0 < K_const)
    (hABC : NaturalInequalityAt ε K_const) {R K : ℕ} (hlt : 3 ^ R < 2 ^ K) :
    (2 : ℝ) ^ K ≤ K_const * (6 * ((2 ^ K - 3 ^ R : ℕ) : ℝ)) ^ (1 + ε) := by
  set D := 2 ^ K - 3 ^ R
  have ha_pos : 0 < 3 ^ R := by positivity
  have hb_pos : 0 < D := by dsimp [D]; omega
  have hsum : 3 ^ R + D = 2 ^ K := by dsimp [D]; omega
  have hcop : (3 ^ R).Coprime D := by
    have hcop32 : (3 ^ R).Coprime (2 ^ K) :=
      (Nat.Coprime.pow_left R (Nat.Coprime.pow_right K (by decide : Nat.Coprime 3 2)))
    have hgcd : Nat.gcd (3 ^ R) D = Nat.gcd (3 ^ R) (3 ^ R + D) := by
      rw [Nat.gcd_comm (3 ^ R) (3 ^ R + D), add_comm (3 ^ R) D, Nat.gcd_add_self_left, Nat.gcd_comm]
    rw [Nat.Coprime, hgcd, hsum]
    exact hcop32
  have habc := hABC (3 ^ R) D (2 ^ K) ha_pos hb_pos hcop hsum
  have hrad : naturalRadical (3 ^ R * D * 2 ^ K) ≤ 6 * D := by
    calc naturalRadical (3 ^ R * D * 2 ^ K)
        ≤ naturalRadical (3 ^ R * D) * naturalRadical (2 ^ K) := naturalRadical_mul_le _ _
      _ ≤ (naturalRadical (3 ^ R) * naturalRadical D) * naturalRadical (2 ^ K) :=
          Nat.mul_le_mul_right _ (naturalRadical_mul_le _ _)
      _ ≤ (naturalRadical 3 * D) * naturalRadical 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (naturalRadical_pow_le 3 R) (naturalRadical_le_self hb_pos))
            (naturalRadical_pow_le 2 K)
      _ = 6 * D := by rw [naturalRadical_three, naturalRadical_two]; ring
  have hrad_r : (naturalRadical (3 ^ R * D * 2 ^ K) : ℝ) ≤ 6 * (D : ℝ) := by exact_mod_cast hrad
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by linarith : 0 ≤ 1 + ε)
  have hcast : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; rfl
  rw [← hcast]
  exact habc.trans (mul_le_mul_of_nonneg_left hrpow hK_pos.le)

/-! ## Section 8: Radical-Preserving Record Floor, Uniform-in-Period Cycle Bound, & No $S$-Unit Escape -/

namespace RadicalBounds

/-- **Radical-Preserving Two-Run `abc` Bound:**
Unlike `abc_twoRun_cofactor_bound`, this retains `naturalRadical u` and `naturalRadical m`
without relaxing them to `u` and `m`. The single factor `1/d` from `b = (2^ℓ - 1)/d` already
cancels `d` via `d / d^(1 + ε) = d^(-ε) ≤ 1`, yielding
`z + 1 ≤ K * 6^(1 + ε) * (rad u * rad m)^(1 + ε) * (y + 1)^(α * ε)`. -/
theorem abc_twoRun_radical_bound {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (hABC : NaturalInequalityAt ε K) {y : ℕ} (hy : Odd y) :
    let u := circuitParam y
    let z := circuitNext y
    let m := circuitParam z
    ((z : ℝ) + 1) ≤
      K * (6 : ℝ) ^ (1 + ε) * ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) ^ (1 + ε) *
        ((y : ℝ) + 1) ^ (α * ε) := by
  intro u z m
  set p := circuitRiseStep y
  set ℓ := circuitDropStep y
  set q := circuitRiseStep z
  have hp_pos : 1 ≤ p := circuitRiseStep_pos hy
  obtain ⟨_, hu_pos, hy_eq⟩ := circuitParam_spec hy
  obtain ⟨hℓ_pos, hz_odd, hz_pos, hnext_eq⟩ := circuitNext_spec hy
  obtain ⟨_, hm_pos, hz_eq⟩ := circuitParam_spec hz_odd
  set Y := u * 3 ^ p
  have hY_ge3 : 3 ≤ Y := le_trans (by norm_num)
    ((Nat.pow_le_pow_right (by norm_num) hp_pos).trans (Nat.le_mul_of_pos_left _ hu_pos))
  have h2ℓ_ge2 : 2 ≤ 2 ^ ℓ := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hℓ_pos)
  have h2run : Y + (2 ^ ℓ - 1) = 2 ^ (q + ℓ) * m := by
    have h1 : 2 ^ ℓ * (z + 1) = Y - 1 + 2 ^ ℓ := by
      have : 2 ^ ℓ * z = Y - 1 := hnext_eq.symm
      nlinarith
    have h2 : 2 ^ (q + ℓ) * m = 2 ^ ℓ * (z + 1) := by rw [hz_eq, pow_add]; ring
    omega
  set d := Nat.gcd Y (2 ^ ℓ - 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right Y (by omega : 0 < 2 ^ ℓ - 1)
  have hd_Y : d ∣ Y := Nat.gcd_dvd_left _ _
  have hd_b : d ∣ 2 ^ ℓ - 1 := Nat.gcd_dvd_right _ _
  have hd_sum : d ∣ 2 ^ (q + ℓ) * m := by rw [← h2run]; exact dvd_add hd_Y hd_b
  have hd_odd : Odd d := by
    have hodd_b : Odd (2 ^ ℓ - 1) := by
      have heven : Even (2 ^ ℓ) := Even.pow_of_ne_zero even_two (by omega)
      obtain ⟨t, ht⟩ := heven
      refine ⟨t - 1, ?_⟩; omega
    exact hodd_b.of_dvd_nat hd_b
  have hcop_d2 : Nat.Coprime d (2 ^ (q + ℓ)) :=
    (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h2d => Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr h2d)))).pow_right _
  have hd_m : d ∣ m := hcop_d2.dvd_of_dvd_mul_left hd_sum
  set a := Y / d
  set b := (2 ^ ℓ - 1) / d
  set c := 2 ^ (q + ℓ) * (m / d)
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd (by positivity) hd_Y) hd_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) hd_b) hd_pos
  have hcop_ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hd_pos
  have habc_eq : a + b = c := by
    have h1 : d * (a + b) = d * c := by
      calc d * (a + b) = d * (Y / d) + d * ((2 ^ ℓ - 1) / d) := by ring
        _ = Y + (2 ^ ℓ - 1) := by rw [Nat.mul_div_cancel' hd_Y, Nat.mul_div_cancel' hd_b]
        _ = 2 ^ (q + ℓ) * m := h2run
        _ = 2 ^ (q + ℓ) * (d * (m / d)) := by rw [Nat.mul_div_cancel' hd_m]
        _ = d * c := by dsimp [c]; ring
    exact Nat.eq_of_mul_eq_mul_left hd_pos h1
  -- Retain exact radicals: rad(a) ≤ 3 * rad(u), rad(b) ≤ b, rad(c) ≤ 2 * rad(m)
  have hrad_a : naturalRadical a ≤ 3 * naturalRadical u := by
    have ha_dvd : a ∣ Y := Nat.div_dvd_of_dvd hd_Y
    have hY_ne : Y ≠ 0 := by positivity
    calc naturalRadical a
        ≤ naturalRadical Y := naturalRadical_le_of_dvd ha_dvd hY_ne
      _ ≤ naturalRadical u * naturalRadical (3 ^ p) := naturalRadical_mul_le u (3 ^ p)
      _ ≤ naturalRadical u * naturalRadical 3 :=
          Nat.mul_le_mul_left _ (naturalRadical_pow_le 3 p)
      _ = 3 * naturalRadical u := by rw [naturalRadical_three]; ring
  have hrad_b : naturalRadical b ≤ b := naturalRadical_le_self hb_pos
  have hrad_c : naturalRadical c ≤ 2 * naturalRadical m := by
    have hmd_dvd : m / d ∣ m := Nat.div_dvd_of_dvd hd_m
    have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm_pos
    calc naturalRadical c
        ≤ naturalRadical (2 ^ (q + ℓ)) * naturalRadical (m / d) := naturalRadical_mul_le _ _
      _ ≤ naturalRadical 2 * naturalRadical m :=
          Nat.mul_le_mul (naturalRadical_pow_le 2 (q + ℓ)) (naturalRadical_le_of_dvd hmd_dvd hm_ne)
      _ = 2 * naturalRadical m := by rw [naturalRadical_two]
  have hrad_all : naturalRadical (a * b * c) ≤ 6 * naturalRadical u * naturalRadical m * b := by
    calc naturalRadical (a * b * c)
        ≤ naturalRadical (a * b) * naturalRadical c := naturalRadical_mul_le _ _
      _ ≤ (naturalRadical a * naturalRadical b) * naturalRadical c :=
          Nat.mul_le_mul_right _ (naturalRadical_mul_le a b)
      _ ≤ (3 * naturalRadical u * b) * (2 * naturalRadical m) :=
          Nat.mul_le_mul (Nat.mul_le_mul hrad_a hrad_b) hrad_c
      _ = 6 * naturalRadical u * naturalRadical m * b := by ring
  have hdb_le : d * b ≤ 2 ^ ℓ := by rw [Nat.mul_div_cancel' hd_b]; omega
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
  have hrad_real : (naturalRadical (a * b * c) : ℝ) ≤
      (6 : ℝ) * ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) * (2 : ℝ) ^ ℓ / (d : ℝ) := by
    rw [le_div_iff₀ hd_rpos]
    have hnat : naturalRadical (a * b * c) * d ≤ 6 * (naturalRadical u * naturalRadical m) * 2 ^ ℓ := by
      calc naturalRadical (a * b * c) * d
          ≤ (6 * naturalRadical u * naturalRadical m * b) * d := Nat.mul_le_mul_right _ hrad_all
        _ = 6 * (naturalRadical u * naturalRadical m) * (d * b) := by ring
        _ ≤ 6 * (naturalRadical u * naturalRadical m) * 2 ^ ℓ := Nat.mul_le_mul_left _ hdb_le
    exact_mod_cast hnat
  have habc := hABC a b c ha_pos hb_pos hcop_ab habc_eq
  have hc_eq : (c : ℝ) = (2 : ℝ) ^ ℓ * ((z : ℝ) + 1) / (d : ℝ) := by
    rw [eq_div_iff hd_rpos.ne']
    have hnat : c * d = 2 ^ ℓ * (z + 1) := by
      calc c * d = 2 ^ (q + ℓ) * (d * (m / d)) := by dsimp [c]; ring
        _ = 2 ^ (q + ℓ) * m := by rw [Nat.mul_div_cancel' hd_m]
        _ = 2 ^ ℓ * (m * 2 ^ q) := by rw [pow_add]; ring
        _ = 2 ^ ℓ * (z + 1) := by rw [← hz_eq]
    exact_mod_cast hnat
  have h1e_pos : 0 < 1 + ε := by linarith
  have hrad_u_pos : (0 : ℝ) < naturalRadical u := Nat.cast_pos.mpr (naturalRadical_pos u)
  have hrad_m_pos : (0 : ℝ) < naturalRadical m := Nat.cast_pos.mpr (naturalRadical_pos m)
  have hstep1 :
      (2 : ℝ) ^ ℓ * ((z : ℝ) + 1) / (d : ℝ) ≤
      K * ((6 : ℝ) * ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) * (2 : ℝ) ^ ℓ) ^ (1 + ε) /
        ((d : ℝ) ^ (1 + ε)) := by
    rw [← hc_eq]
    calc (c : ℝ)
        ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) := habc
      _ ≤ K * ((6 : ℝ) * ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) * (2 : ℝ) ^ ℓ / (d : ℝ)) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_real h1e_pos.le) hK.le
      _ = K * ((6 : ℝ) * ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) * (2 : ℝ) ^ ℓ) ^ (1 + ε) /
            ((d : ℝ) ^ (1 + ε)) := by
          rw [Real.div_rpow (by positivity) hd_rpos.le, mul_div_assoc]
  -- Cancel d via d ≤ d^(1 + ε)
  have hd_cancel : (d : ℝ) ≤ (d : ℝ) ^ (1 + ε) := by
    calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
  have hstep2 :
      (2 : ℝ) ^ ℓ * ((z : ℝ) + 1) ≤
      K * ((6 : ℝ) * ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) * (2 : ℝ) ^ ℓ) ^ (1 + ε) := by
    have hmul := mul_le_mul_of_nonneg_right hstep1 hd_rpos.le
    rw [div_mul_cancel₀ _ hd_rpos.ne'] at hmul
    have hdiv_le :
        K * ((6 : ℝ) * ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) * (2 : ℝ) ^ ℓ) ^ (1 + ε) /
          ((d : ℝ) ^ (1 + ε)) * (d : ℝ) ≤
        K * ((6 : ℝ) * ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) * (2 : ℝ) ^ ℓ) ^ (1 + ε) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hd_cancel (by positivity)
    exact hmul.trans hdiv_le
  -- Divide out 2^ℓ and bound (2^ℓ)^ε ≤ (y + 1)^(α * ε)
  have h2ℓ_le_yα : (2 : ℝ) ^ ℓ ≤ ((y : ℝ) + 1) ^ α := by
    have h2ℓ_lt_Y : 2 ^ ℓ < Y := by
      have h1 : 2 ^ ℓ * z = Y - 1 := hnext_eq.symm
      have h2 : 2 ^ ℓ ≤ 2 ^ ℓ * z := Nat.le_mul_of_pos_right _ hz_pos
      omega
    have hY_le_yα : (Y : ℝ) ≤ ((y : ℝ) + 1) ^ α := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hα_gt := alpha_gt_three_halves'
      have hy_r : (y : ℝ) + 1 = (u : ℝ) * (2 : ℝ) ^ p := by exact_mod_cast hy_eq
      have hlog_le : Real.log (Y : ℝ) ≤ Real.log (((y : ℝ) + 1) ^ α) := by
        have hYr : (Y : ℝ) = (u : ℝ) * (3 : ℝ) ^ p := by exact_mod_cast rfl
        rw [hYr, Real.log_mul (by positivity) (by positivity), Real.log_pow,
            Real.log_rpow (by positivity), hy_r, Real.log_mul (by positivity) (by positivity),
            Real.log_pow]
        have hlog3 : Real.log 3 = α * Real.log 2 := by
          unfold α Real.logb; field_simp [hlog2.ne']
        have hlu : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu_pos)
        rw [hlog3]
        nlinarith
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    have h2ℓ_r : (2 : ℝ) ^ ℓ < (Y : ℝ) := by exact_mod_cast h2ℓ_lt_Y
    linarith
  have h2ℓε_le : ((2 : ℝ) ^ ℓ) ^ ε ≤ ((y : ℝ) + 1) ^ (α * ε) := by
    calc ((2 : ℝ) ^ ℓ) ^ ε
        ≤ (((y : ℝ) + 1) ^ α) ^ ε := Real.rpow_le_rpow (by positivity) h2ℓ_le_yα hε.le
      _ = ((y : ℝ) + 1) ^ (α * ε) := by rw [← Real.rpow_mul (by positivity)]
  have hexpand :
      ((6 : ℝ) * ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) * (2 : ℝ) ^ ℓ) ^ (1 + ε) =
      (6 : ℝ) ^ (1 + ε) * ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) ^ (1 + ε) *
        ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ) ^ ε) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  rw [hexpand] at hstep2
  have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  refine le_of_mul_le_mul_left ?_ h2ℓ_pos
  calc (2 : ℝ) ^ ℓ * ((z : ℝ) + 1)
      ≤ K * ((6 : ℝ) ^ (1 + ε) * ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) ^ (1 + ε) *
          ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ) ^ ε)) := hstep2
    _ = (2 : ℝ) ^ ℓ * (K * (6 : ℝ) ^ (1 + ε) *
          ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) ^ (1 + ε) * ((2 : ℝ) ^ ℓ) ^ ε) := by ring
    _ ≤ (2 : ℝ) ^ ℓ * (K * (6 : ℝ) ^ (1 + ε) *
          ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) ^ (1 + ε) * ((y : ℝ) + 1) ^ (α * ε)) := by
        have hpre : 0 ≤ K * (6 : ℝ) ^ (1 + ε) *
            ((naturalRadical u : ℝ) * (naturalRadical m : ℝ)) ^ (1 + ε) := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2ℓε_le hpre) h2ℓ_pos.le

/-- **Record-Step Radical Floor (`(z + 1)^(1 - αε) ≤ K · 6^(1+ε) · (rad u · rad m)^(1+ε)`):**
Whenever `y ≤ circuitNext y`, the product of the two consecutive shifted-core radicals must
grow nearly linearly in `z + 1` (so `max(rad u, rad m) ≫ (z + 1)^(1/2 - O(ε))`). -/
theorem abc_record_step_radical_floor {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (hABC : NaturalInequalityAt ε K) {y : ℕ} (hy : Odd y) (hrec : y ≤ circuitNext y) :
    ((circuitNext y : ℝ) + 1) ^ (1 - α * ε) ≤
      K * (6 : ℝ) ^ (1 + ε) *
        ((naturalRadical (circuitParam y) : ℝ) * (naturalRadical (circuitParam (circuitNext y)) : ℝ)) ^
          (1 + ε) := by
  have hraw := abc_twoRun_radical_bound hε hK hABC hy
  have hα_pos : 0 < α := by linarith [alpha_gt_three_halves']
  have hy_le_z : (y : ℝ) + 1 ≤ (circuitNext y : ℝ) + 1 := by exact_mod_cast (by omega : y + 1 ≤ circuitNext y + 1)
  have hpow_le : ((y : ℝ) + 1) ^ (α * ε) ≤ ((circuitNext y : ℝ) + 1) ^ (α * ε) :=
    Real.rpow_le_rpow (by positivity) hy_le_z (mul_nonneg hα_pos.le hε.le)
  have hpre_nn : 0 ≤ K * (6 : ℝ) ^ (1 + ε) *
      ((naturalRadical (circuitParam y) : ℝ) * (naturalRadical (circuitParam (circuitNext y)) : ℝ)) ^
        (1 + ε) := by positivity
  have hcomb : ((circuitNext y : ℝ) + 1) ≤
      K * (6 : ℝ) ^ (1 + ε) *
        ((naturalRadical (circuitParam y) : ℝ) * (naturalRadical (circuitParam (circuitNext y)) : ℝ)) ^
          (1 + ε) * ((circuitNext y : ℝ) + 1) ^ (α * ε) :=
    hraw.trans (mul_le_mul_of_nonneg_left hpow_le hpre_nn)
  have hz_pos : (0 : ℝ) < (circuitNext y : ℝ) + 1 := by positivity
  have hsplit : ((circuitNext y : ℝ) + 1) =
      ((circuitNext y : ℝ) + 1) ^ (1 - α * ε) * ((circuitNext y : ℝ) + 1) ^ (α * ε) := by
    rw [← Real.rpow_add hz_pos, sub_add_cancel, Real.rpow_one]
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hz_pos (α * ε))
  rw [← hsplit]
  exact hcomb

/-- **Uniform-in-Period Bounded-Radical Cycle Height Bound:**
For ANY positive odd periodic orbit of `circuitNext` of ARBITRARY period `r ≥ 1`, if every
shifted core along the cycle has radical `≤ R_max`, then EVERY element `y_j` of the cycle
obeys `(y_j + 1)^(1 - αε) ≤ K * 6^(1 + ε) * R_max^(2 * (1 + ε))` — completely independent
of the cycle length `r`! -/
theorem abc_bounded_radical_cycle_bound {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hK : 0 < K)
    (hABC : NaturalInequalityAt ε K) {y₀ r R_max : ℕ} (hy₀ : Odd y₀) (hr : 1 ≤ r)
    (hper : circuitNext^[r] y₀ = y₀)
    (hrad : ∀ j < r, naturalRadical (circuitParam (circuitNext^[j] y₀)) ≤ R_max) :
    ∀ j < r, ((circuitNext^[j] y₀ : ℝ) + 1) ^ (1 - α * ε) ≤
      K * (6 : ℝ) ^ (1 + ε) * ((R_max : ℝ) * (R_max : ℝ)) ^ (1 + ε) := by
  have hne : (Finset.range r).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨j_max, hj_mem, hj_max⟩ :=
    Finset.exists_max_image (Finset.range r) (fun j => circuitNext^[j] y₀) hne
  have hj_lt : j_max < r := Finset.mem_range.mp hj_mem
  -- Find predecessor index j_prev < r with circuitNext (circuitNext^[j_prev] y₀) = circuitNext^[j_max] y₀
  let j_prev : ℕ := if j_max = 0 then r - 1 else j_max - 1
  have hj_prev_lt : j_prev < r := by dsimp [j_prev]; split_ifs <;> omega
  have hnext_eq : circuitNext (circuitNext^[j_prev] y₀) = circuitNext^[j_max] y₀ := by
    dsimp [j_prev]
    split_ifs with h0
    · subst h0
      rw [← Function.iterate_succ_apply' circuitNext (r - 1) y₀,
          show (r - 1).succ = r by omega, hper, Function.iterate_zero, id_eq]
    · rw [← Function.iterate_succ_apply' circuitNext (j_max - 1) y₀,
          show (j_max - 1).succ = j_max by omega]
  have hle_prev : circuitNext^[j_prev] y₀ ≤ circuitNext (circuitNext^[j_prev] y₀) := by
    rw [hnext_eq]
    exact hj_max j_prev (Finset.mem_range.mpr hj_prev_lt)
  have hrec := abc_record_step_radical_floor hε0 hK hABC (odd_circuitNext_iter hy₀ j_prev) hle_prev
  rw [hnext_eq] at hrec
  have hr1 : (naturalRadical (circuitParam (circuitNext^[j_prev] y₀)) : ℝ) ≤ R_max := by
    exact_mod_cast hrad j_prev hj_prev_lt
  have hr2 : (naturalRadical (circuitParam (circuitNext^[j_max] y₀)) : ℝ) ≤ R_max := by
    exact_mod_cast hrad j_max hj_lt
  have hprod_le :
      ((naturalRadical (circuitParam (circuitNext^[j_prev] y₀)) : ℝ) *
        (naturalRadical (circuitParam (circuitNext^[j_max] y₀)) : ℝ)) ^ (1 + ε) ≤
      ((R_max : ℝ) * (R_max : ℝ)) ^ (1 + ε) :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul hr1 hr2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
  have hmax_bound :
      ((circuitNext^[j_max] y₀ : ℝ) + 1) ^ (1 - α * ε) ≤
      K * (6 : ℝ) ^ (1 + ε) * ((R_max : ℝ) * (R_max : ℝ)) ^ (1 + ε) :=
    hrec.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  have hexp_pos : 0 ≤ 1 - α * ε := by
    have hα_lt := alpha_lt_eight_fifths'
    nlinarith
  intro j hj
  have hle_max : (circuitNext^[j] y₀ : ℝ) + 1 ≤ (circuitNext^[j_max] y₀ : ℝ) + 1 := by
    have := hj_max j (Finset.mem_range.mpr hj)
    exact_mod_cast (by omega : circuitNext^[j] y₀ + 1 ≤ circuitNext^[j_max] y₀ + 1)
  exact (Real.rpow_le_rpow (by positivity) hle_max hexp_pos).trans hmax_bound

/-- **No Escaping Orbit with Bounded-Radical Shifted Cores:**
Under `AbcInequality`, if an odd positive start `y₀` has uniformly bounded shifted-core radicals
`rad(circuitParam (circuitNext^[j] y₀)) ≤ R_max` for all `j`, then its `circuitNext` orbit is
uniformly bounded (it cannot escape to `∞`). -/
theorem abc_no_bounded_radical_escape (hABC : AbcInequality) {y₀ R_max : ℕ} (hy₀ : Odd y₀)
    (hrad : ∀ j, naturalRadical (circuitParam (circuitNext^[j] y₀)) ≤ R_max) :
    ∃ M : ℕ, ∀ j, circuitNext^[j] y₀ ≤ M := by
  -- Use n = 1 (ε = 1/2, K = tower 3 102)
  have hε0 : (0 : ℝ) < 1 / ((1 : ℕ) + 1 : ℝ) := by norm_num
  have hK_pos : (0 : ℝ) < (tower 3 (12 * 1 + 90) : ℕ) := by
    exact_mod_cast tower_pos 3 (12 * 1 + 90) (by omega)
  set K : ℝ := ((tower 3 (12 * 1 + 90) : ℕ) : ℝ)
  set C : ℝ := K * (6 : ℝ) ^ (1 + (1 / 2 : ℝ)) * ((R_max : ℝ) * (R_max : ℝ)) ^ (1 + (1 / 2 : ℝ))
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hα_lt := alpha_lt_eight_fifths'
  have hexp_gt : (1 : ℝ) / 5 < 1 - α * (1 / 2 : ℝ) := by linarith
  -- Choose M large enough that (M + 1)^(1/5) > C and M ≥ y₀
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (C ^ (5 : ℕ))
  refine ⟨max y₀ M₀, ?_⟩
  by_contra hnot
  push Not at hnot
  -- Let j₀ be the least index where circuitNext^[j₀] y₀ > max y₀ M₀
  let P : ℕ → Prop := fun j => max y₀ M₀ < circuitNext^[j] y₀
  classical
  have hex : ∃ j, P j := hnot
  let j₀ := Nat.find hex
  have hj₀_gt : max y₀ M₀ < circuitNext^[j₀] y₀ := Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have hz : j₀ = 0 := by omega
    rw [hz, Function.iterate_zero, id_eq] at hj₀_gt
    exact absurd hj₀_gt (not_lt.mpr (le_max_left _ _))
  have hprev_le : circuitNext^[j₀ - 1] y₀ ≤ max y₀ M₀ := by
    have hlt := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
    dsimp [P] at hlt; omega
  have hstep_eq : circuitNext (circuitNext^[j₀ - 1] y₀) = circuitNext^[j₀] y₀ := by
    rw [← Function.iterate_succ_apply' circuitNext (j₀ - 1) y₀, show (j₀ - 1).succ = j₀ by omega]
  have hrec_le : circuitNext^[j₀ - 1] y₀ ≤ circuitNext (circuitNext^[j₀ - 1] y₀) := by
    rw [hstep_eq]; omega
  have hfloor := abc_record_step_radical_floor (ε := 1 / ((1 : ℕ) + 1 : ℝ)) (K := K)
    hε0 hK_pos (hABC 1) (odd_circuitNext_iter hy₀ (j₀ - 1)) hrec_le
  rw [hstep_eq] at hfloor
  have hhalf : (1 : ℝ) / ((1 : ℕ) + 1 : ℝ) = 1 / 2 := by norm_num
  rw [hhalf] at hfloor
  have hr1 : (naturalRadical (circuitParam (circuitNext^[j₀ - 1] y₀)) : ℝ) ≤ R_max := by
    exact_mod_cast hrad (j₀ - 1)
  have hr2 : (naturalRadical (circuitParam (circuitNext^[j₀] y₀)) : ℝ) ≤ R_max := by
    exact_mod_cast hrad j₀
  have hprod :
      ((naturalRadical (circuitParam (circuitNext^[j₀ - 1] y₀)) : ℝ) *
        (naturalRadical (circuitParam (circuitNext^[j₀] y₀)) : ℝ)) ^ (1 + (1 / 2 : ℝ)) ≤
      ((R_max : ℝ) * (R_max : ℝ)) ^ (1 + (1 / 2 : ℝ)) :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul hr1 hr2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  have hle_C : ((circuitNext^[j₀] y₀ : ℝ) + 1) ^ (1 - α * (1 / 2 : ℝ)) ≤ C :=
    hfloor.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  have hy_gt_M0 : (M₀ : ℝ) < (circuitNext^[j₀] y₀ : ℝ) + 1 := by
    have : M₀ < circuitNext^[j₀] y₀ := lt_of_le_of_lt (le_max_right _ _) hj₀_gt
    exact_mod_cast (by omega : M₀ < circuitNext^[j₀] y₀ + 1)
  have hy_ge1 : (1 : ℝ) ≤ (circuitNext^[j₀] y₀ : ℝ) + 1 := by
    exact_mod_cast (by omega : 1 ≤ circuitNext^[j₀] y₀ + 1)
  have hC5_lt : C ^ (5 : ℕ) < (circuitNext^[j₀] y₀ : ℝ) + 1 := lt_trans hM₀ hy_gt_M0
  have hgt_C : C < ((circuitNext^[j₀] y₀ : ℝ) + 1) ^ (1 - α * (1 / 2 : ℝ)) := by
    have hpow5 : C ^ (5 : ℕ) < (((circuitNext^[j₀] y₀ : ℝ) + 1) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast (((circuitNext^[j₀] y₀ : ℝ) + 1) ^ ((1 : ℝ) / 5)) 5,
          ← Real.rpow_mul (by positivity)]
      norm_num
      exact hC5_lt
    have h15 : C < ((circuitNext^[j₀] y₀ : ℝ) + 1) ^ ((1 : ℝ) / 5) := by
      by_contra hle; push Not at hle
      have := pow_le_pow_left₀ (by positivity) hle 5
      linarith
    have hmono : ((circuitNext^[j₀] y₀ : ℝ) + 1) ^ ((1 : ℝ) / 5) ≤
        ((circuitNext^[j₀] y₀ : ℝ) + 1) ^ (1 - α * (1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hy_ge1 hexp_gt.le
    linarith
  linarith

end RadicalBounds

/-! ## Section 9: Exact 3-Circuit Conic `2`-Adic Obstruction (`X₁(X₀ + X₁) = X₀ X₂`) -/

/-- **Unconditional `2`-Adic Valuation Identity on the Exceptional 3-Intersection Conic:**
For any odd `y₀` with `y₁ = circuitNext y₀`, `y₂ = circuitNext y₁`, if the 3-circuit point
`[T₁ : T₂ : T₃] = [u₀ 3^(p₀ + p₁) : (2^ℓ₀ - 1) 3^p₁ : (2^ℓ₁ - 1) 2^(p₁ + ℓ₀)]` lies on the
exceptional conic `X₁ (X₀ + X₁) = X₀ X₂`, then:
1. `2^ℓ₁ (2^ℓ₀ - 1) (y₂ + 1) = 2^ℓ₀ (2^ℓ₁ - 1) (y₁ + 1)` (so `y₂ + 1 < 2 (y₁ + 1)`), and
2. `ℓ₁ + p₂ = ℓ₀ + p₁` (exact `2`-adic valuation cancellation!). -/
theorem conic_threeCircuit_identities {y₀ : ℕ} (hy₀ : Odd y₀) :
    let p₀ := circuitRiseStep y₀
    let u₀ := circuitParam y₀
    let ℓ₀ := circuitDropStep y₀
    let y₁ := circuitNext y₀
    let p₁ := circuitRiseStep y₁
    let u₁ := circuitParam y₁
    let ℓ₁ := circuitDropStep y₁
    let y₂ := circuitNext y₁
    let p₂ := circuitRiseStep y₂
    (2 ^ ℓ₀ - 1) * (u₁ * 3 ^ p₁) = (u₀ * 3 ^ p₀) * (2 ^ ℓ₁ - 1) →
    y₂ + 1 < 2 * (y₁ + 1) ∧ ℓ₁ + p₂ = ℓ₀ + p₁ := by
  intro p₀ u₀ ℓ₀ y₁ p₁ u₁ ℓ₁ y₂ p₂ hconic
  obtain ⟨hℓ₀_pos, hy₁_odd, _, hnext₀⟩ := circuitNext_spec hy₀
  obtain ⟨hℓ₁_pos, hy₂_odd, _, hnext₁⟩ := circuitNext_spec hy₁_odd
  obtain ⟨hu₁_odd, hu₁_pos, hy₁_eq⟩ := circuitParam_spec hy₁_odd
  obtain ⟨hu₂_odd, hu₂_pos, hy₂_eq⟩ := circuitParam_spec hy₂_odd
  have h2ℓ₀ : 2 ≤ 2 ^ ℓ₀ := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hℓ₀_pos)
  have h2ℓ₁ : 2 ≤ 2 ^ ℓ₁ := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hℓ₁_pos)
  have hY₀_eq : u₀ * 3 ^ p₀ = 2 ^ ℓ₀ * y₁ + 1 := by
    have h1 : u₀ * 3 ^ p₀ - 1 = 2 ^ ℓ₀ * y₁ := hnext₀
    have hpos : 1 ≤ u₀ * 3 ^ p₀ := Nat.mul_pos (circuitParam_spec hy₀).2.1 (Nat.one_le_pow _ _ (by norm_num))
    omega
  have hY₁_eq : u₁ * 3 ^ p₁ = 2 ^ ℓ₁ * y₂ + 1 := by
    have h1 : u₁ * 3 ^ p₁ - 1 = 2 ^ ℓ₁ * y₂ := hnext₁
    have hpos : 1 ≤ u₁ * 3 ^ p₁ := Nat.mul_pos hu₁_pos (Nat.one_le_pow _ _ (by norm_num))
    omega
  -- Exact identity: 2^ℓ₁ * (2^ℓ₀ - 1) * (y₂ + 1) = 2^ℓ₀ * (2^ℓ₁ - 1) * (y₁ + 1)
  have hmain : 2 ^ ℓ₁ * (2 ^ ℓ₀ - 1) * (y₂ + 1) = 2 ^ ℓ₀ * (2 ^ ℓ₁ - 1) * (y₁ + 1) := by
    rw [hY₀_eq, hY₁_eq] at hconic
    have hL : 2 ^ ℓ₁ * (2 ^ ℓ₀ - 1) * (y₂ + 1) =
        (2 ^ ℓ₀ - 1) * (2 ^ ℓ₁ * y₂ + 1) + (2 ^ ℓ₀ - 1) * (2 ^ ℓ₁ - 1) := by
      zify [show 1 ≤ 2 ^ ℓ₀ by omega, show 1 ≤ 2 ^ ℓ₁ by omega]; ring
    have hR : 2 ^ ℓ₀ * (2 ^ ℓ₁ - 1) * (y₁ + 1) =
        (2 ^ ℓ₀ * y₁ + 1) * (2 ^ ℓ₁ - 1) + (2 ^ ℓ₀ - 1) * (2 ^ ℓ₁ - 1) := by
      zify [show 1 ≤ 2 ^ ℓ₀ by omega, show 1 ≤ 2 ^ ℓ₁ by omega]; ring
    rw [hL, hR, hconic]
  constructor
  · -- y₂ + 1 < 2 * (y₁ + 1) because 2^ℓ₀ * (2^ℓ₁ - 1) < 2 * 2^ℓ₁ * (2^ℓ₀ - 1)
    have hcoef : 2 ^ ℓ₀ * (2 ^ ℓ₁ - 1) < 2 * (2 ^ ℓ₁ * (2 ^ ℓ₀ - 1)) := by
      zify [show 1 ≤ 2 ^ ℓ₀ by omega, show 1 ≤ 2 ^ ℓ₁ by omega]
      nlinarith
    have h1 : 2 ^ ℓ₁ * (2 ^ ℓ₀ - 1) * (y₂ + 1) < 2 ^ ℓ₁ * (2 ^ ℓ₀ - 1) * (2 * (y₁ + 1)) := by
      rw [hmain]
      calc 2 ^ ℓ₀ * (2 ^ ℓ₁ - 1) * (y₁ + 1)
          < 2 * (2 ^ ℓ₁ * (2 ^ ℓ₀ - 1)) * (y₁ + 1) :=
            Nat.mul_lt_mul_of_pos_right hcoef (by omega)
        _ = 2 ^ ℓ₁ * (2 ^ ℓ₀ - 1) * (2 * (y₁ + 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  · -- Compare 2-adic valuations of 2^(ℓ₁ + p₂) * ((2^ℓ₀ - 1) * u₂) = 2^(ℓ₀ + p₁) * ((2^ℓ₁ - 1) * u₁)
    set u₂ := circuitParam y₂
    have hpow_eq : 2 ^ (ℓ₁ + p₂) * ((2 ^ ℓ₀ - 1) * u₂) = 2 ^ (ℓ₀ + p₁) * ((2 ^ ℓ₁ - 1) * u₁) := by
      calc 2 ^ (ℓ₁ + p₂) * ((2 ^ ℓ₀ - 1) * u₂)
          = 2 ^ ℓ₁ * (2 ^ ℓ₀ - 1) * (u₂ * 2 ^ p₂) := by rw [pow_add]; ring
        _ = 2 ^ ℓ₁ * (2 ^ ℓ₀ - 1) * (y₂ + 1) := by rw [← hy₂_eq]
        _ = 2 ^ ℓ₀ * (2 ^ ℓ₁ - 1) * (y₁ + 1) := hmain
        _ = 2 ^ ℓ₀ * (2 ^ ℓ₁ - 1) * (u₁ * 2 ^ p₁) := by rw [hy₁_eq]
        _ = 2 ^ (ℓ₀ + p₁) * ((2 ^ ℓ₁ - 1) * u₁) := by rw [pow_add]; ring
    have hodd_sub : ∀ e : ℕ, 1 ≤ e → Odd (2 ^ e - 1) := by
      intro e he
      have h2e : 2 ∣ 2 ^ e := dvd_trans (dvd_refl 2) (pow_dvd_pow 2 he)
      obtain ⟨t, ht⟩ := h2e
      have ht_pos : 1 ≤ t := by
        have : 2 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
        omega
      exact ⟨t - 1, by omega⟩
    have hodd_L : Odd ((2 ^ ℓ₀ - 1) * u₂) := (hodd_sub ℓ₀ hℓ₀_pos).mul hu₂_odd
    have hodd_R : Odd ((2 ^ ℓ₁ - 1) * u₁) := (hodd_sub ℓ₁ hℓ₁_pos).mul hu₁_odd
    have hinj : ∀ a b x y : ℕ, 2 ^ a * x = 2 ^ b * y → Odd x → Odd y → a = b := by
      intro a b x y heq hx hy
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso
        have h2 : 2 ∣ x := by
          have hsub : b = a + (b - a) := by omega
          rw [hsub, pow_add, mul_assoc] at heq
          have hx_eq : x = 2 ^ (b - a) * y := Nat.eq_of_mul_eq_mul_left (by positivity) heq
          rw [hx_eq]
          exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 1 ≤ b - a)) y
        exact Nat.not_even_iff_odd.mpr hx (even_iff_two_dvd.mpr h2)
      · rfl
      · exfalso
        have h2 : 2 ∣ y := by
          have hsub : a = b + (a - b) := by omega
          rw [hsub, pow_add, mul_assoc] at heq
          have hy_eq : y = 2 ^ (a - b) * x := Nat.eq_of_mul_eq_mul_left (by positivity) heq.symm
          rw [hy_eq]
          exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 1 ≤ a - b)) x
        exact Nat.not_even_iff_odd.mpr hy (even_iff_two_dvd.mpr h2)
    exact hinj (ℓ₁ + p₂) (ℓ₀ + p₁) ((2 ^ ℓ₀ - 1) * u₂) ((2 ^ ℓ₁ - 1) * u₁) hpow_eq hodd_L hodd_R

/-- **3-Circuit Contraction Even on the Exceptional Conic:**
Combining `conic_threeCircuit_identities` with `abc_twoRun_slope_collapse`, if `[T₁ : T₂ : T₃]`
lies on `X₁(X₀ + X₁) = X₀ X₂`, then `H₃ ≤ (α + (α² - 1) ε) H₀ + (α - 1) C + 3` — preserving
the full 3-circuit contraction base `α^(1/3) + ε ≈ 1.166`! -/
theorem conic_threeCircuit_height_bound {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K)
    (hABC : NaturalInequalityAt ε K) {y₀ : ℕ} (hy₀ : Odd y₀)
    (hconic : (2 ^ circuitDropStep y₀ - 1) * (circuitParam (circuitNext y₀) * 3 ^ circuitRiseStep (circuitNext y₀)) =
      (circuitParam y₀ * 3 ^ circuitRiseStep y₀) * (2 ^ circuitDropStep (circuitNext y₀) - 1)) :
    Real.logb 2 ((circuitNext^[3] y₀ : ℝ) + 1) ≤
      (α + (α ^ 2 - 1) * ε) * Real.logb 2 ((y₀ : ℝ) + 1) + (α - 1) * abcConst ε K + 3 := by
  set p₀ := circuitRiseStep y₀
  set u₀ := circuitParam y₀
  set ℓ₀ := circuitDropStep y₀
  set y₁ := circuitNext y₀
  set p₁ := circuitRiseStep y₁
  set u₁ := circuitParam y₁
  set ℓ₁ := circuitDropStep y₁
  set y₂ := circuitNext y₁
  set p₂ := circuitRiseStep y₂
  obtain ⟨hℓ₀_pos, hy₁_odd, hy₁_pos, hnext₀⟩ := circuitNext_spec hy₀
  obtain ⟨hℓ₁_pos, hy₂_odd, hy₂_pos, hnext₁⟩ := circuitNext_spec hy₁_odd
  obtain ⟨_, hu₀_pos, hy₀_eq⟩ := circuitParam_spec hy₀
  obtain ⟨_, hu₁_pos, hy₁_eq⟩ := circuitParam_spec hy₁_odd
  obtain ⟨hy₂_lt, hval_eq⟩ := conic_threeCircuit_identities hy₀ hconic
  set H₀ := Real.logb 2 ((y₀ : ℝ) + 1)
  set H₁ := Real.logb 2 ((y₁ : ℝ) + 1)
  set H₂ := Real.logb 2 ((y₂ : ℝ) + 1)
  have hα_gt := alpha_gt_three_halves'
  have hα_lt := alpha_lt_eight_fifths'
  -- Step 1: ℓ₀ + H₁ ≤ H₀ + (α - 1) * p₀ + 1
  have hstep₀ : (ℓ₀ : ℝ) + H₁ ≤ H₀ + (α - 1) * (p₀ : ℝ) + 1 := by
    have hnat : 2 ^ ℓ₀ * (y₁ + 1) < 2 * (u₀ * 3 ^ p₀) := by
      have h2ℓ₀_lt : 2 ^ ℓ₀ < u₀ * 3 ^ p₀ := by
        have h1 : 2 ^ ℓ₀ * y₁ = u₀ * 3 ^ p₀ - 1 := hnext₀.symm
        have h2 : 2 ^ ℓ₀ ≤ 2 ^ ℓ₀ * y₁ := Nat.le_mul_of_pos_right _ hy₁_pos
        have hp₀ := circuitRiseStep_pos hy₀
        have hY3 : 3 ≤ u₀ * 3 ^ p₀ := le_trans (by norm_num)
          ((Nat.pow_le_pow_right (by norm_num) hp₀).trans (Nat.le_mul_of_pos_left _ hu₀_pos))
        omega
      have h1 : 2 ^ ℓ₀ * (y₁ + 1) = u₀ * 3 ^ p₀ - 1 + 2 ^ ℓ₀ := by
        have : 2 ^ ℓ₀ * y₁ = u₀ * 3 ^ p₀ - 1 := hnext₀.symm; nlinarith
      omega
    have hr : (2 : ℝ) ^ ℓ₀ * ((y₁ : ℝ) + 1) < 2 * ((u₀ : ℝ) * (3 : ℝ) ^ p₀) := by exact_mod_cast hnat
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hr
    rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hH₀_eq : H₀ = (p₀ : ℝ) + Real.logb 2 (u₀ : ℝ) := by
      have hyr : (y₀ : ℝ) + 1 = (u₀ : ℝ) * (2 : ℝ) ^ p₀ := by exact_mod_cast hy₀_eq
      dsimp [H₀]; rw [hyr, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
    change (ℓ₀ : ℝ) + H₁ < 1 + (Real.logb 2 (u₀ : ℝ) + (p₀ : ℝ) * α) at hlog
    linarith
  -- Step 2: H₁ + (α - 1) * p₁ ≤ ℓ₁ + H₂ (since u₁ * 3^p₁ ≤ 2^ℓ₁ * (y₂ + 1))
  have hstep₁ : H₁ + (α - 1) * (p₁ : ℝ) ≤ (ℓ₁ : ℝ) + H₂ := by
    have hnat : u₁ * 3 ^ p₁ ≤ 2 ^ ℓ₁ * (y₂ + 1) := by
      have h1 : 2 ^ ℓ₁ * y₂ = u₁ * 3 ^ p₁ - 1 := hnext₁.symm
      have h2ℓ₁ : 1 ≤ 2 ^ ℓ₁ := Nat.one_le_pow _ _ (by norm_num)
      have hmul : 2 ^ ℓ₁ * (y₂ + 1) = 2 ^ ℓ₁ * y₂ + 2 ^ ℓ₁ := by ring
      omega
    have hr : (u₁ : ℝ) * (3 : ℝ) ^ p₁ ≤ (2 : ℝ) ^ ℓ₁ * ((y₂ : ℝ) + 1) := by exact_mod_cast hnat
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hr
    rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hH₁_eq : H₁ = (p₁ : ℝ) + Real.logb 2 (u₁ : ℝ) := by
      have hyr : (y₁ : ℝ) + 1 = (u₁ : ℝ) * (2 : ℝ) ^ p₁ := by exact_mod_cast hy₁_eq
      dsimp [H₁]; rw [hyr, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
    change Real.logb 2 (u₁ : ℝ) + (p₁ : ℝ) * α ≤ (ℓ₁ : ℝ) + H₂ at hlog
    linarith
  -- Step 3: H₂ < H₁ + 1 and H₁ ≤ H₀ + (α - 1) * p₀
  have hH₂_lt : H₂ < H₁ + 1 := by
    have hr : (y₂ : ℝ) + 1 < 2 * ((y₁ : ℝ) + 1) := by exact_mod_cast hy₂_lt
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hr
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at hlog
    change H₂ < 1 + H₁ at hlog; linarith
  have hH₁_le : H₁ ≤ H₀ + (α - 1) * (p₀ : ℝ) := oneCircuit_log_height_step hy₀
  have hH₃_le : Real.logb 2 ((circuitNext^[3] y₀ : ℝ) + 1) ≤ H₂ + (α - 1) * (p₂ : ℝ) := by
    change Real.logb 2 ((circuitNext y₂ : ℝ) + 1) ≤ H₂ + (α - 1) * (p₂ : ℝ)
    exact oneCircuit_log_height_step hy₂_odd
  have hp₂_eq : (p₂ : ℝ) = (ℓ₀ : ℝ) - (ℓ₁ : ℝ) + (p₁ : ℝ) := by
    have : ((ℓ₁ + p₂ : ℕ) : ℝ) = ((ℓ₀ + p₁ : ℕ) : ℝ) := by exact_mod_cast hval_eq
    push_cast at this; linarith
  have h2r := abc_twoRun_slope_collapse hε hK hABC hy₀
  have hp₁_nn : (0 : ℝ) ≤ (p₁ : ℝ) := Nat.cast_nonneg p₁
  -- Combine: H₃ ≤ H₀ + (α - 1) * (p₀ + p₁) + (2α - 1) ≤ (α + (α² - 1) ε) H₀ + (α - 1) C + 3
  have hbound1 : Real.logb 2 ((circuitNext^[3] y₀ : ℝ) + 1) ≤
      H₀ + (α - 1) * ((p₀ : ℝ) + (p₁ : ℝ)) + (2 * α - 1) := by
    have hdiff : (ℓ₀ : ℝ) - (ℓ₁ : ℝ) ≤ H₀ + (α - 1) * (p₀ : ℝ) - (α - 1) * (p₁ : ℝ) + H₂ - 2 * H₁ + 1 := by
      linarith
    have hmul_d : (α - 1) * ((ℓ₀ : ℝ) - (ℓ₁ : ℝ) + (p₁ : ℝ)) ≤
        (α - 1) * (H₀ + (α - 1) * (p₀ : ℝ) + (2 - α) * (p₁ : ℝ) + H₂ - 2 * H₁ + 1) := by
      have : (ℓ₀ : ℝ) - (ℓ₁ : ℝ) + (p₁ : ℝ) ≤
          H₀ + (α - 1) * (p₀ : ℝ) + (2 - α) * (p₁ : ℝ) + H₂ - 2 * H₁ + 1 := by linarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have hH₂_comb : H₂ + (α - 1) * (H₂ - 2 * H₁) ≤ (2 - α) * H₁ + α := by nlinarith
    have hH₁_mul : (2 - α) * H₁ ≤ (2 - α) * (H₀ + (α - 1) * (p₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hH₁_le (by linarith)
    have hp₁_shrink : (α - 1) * ((2 - α) * (p₁ : ℝ)) ≤ (α - 1) * (p₁ : ℝ) := by
      have h1 : (2 - α) * (p₁ : ℝ) ≤ (p₁ : ℝ) := by nlinarith only [hα_gt, hp₁_nn]
      exact mul_le_mul_of_nonneg_left h1 (by linarith only [hα_gt])
    have halg1 : (α - 1) * (H₀ + (α - 1) * (p₀ : ℝ) + (2 - α) * (p₁ : ℝ) + H₂ - 2 * H₁ + 1) =
        (α - 1) * H₀ + (α - 1) ^ 2 * (p₀ : ℝ) + (α - 1) * ((2 - α) * (p₁ : ℝ)) +
          (α - 1) * (H₂ - 2 * H₁) + (α - 1) := by ring
    have halg2 : (α - 1) * H₀ + (2 - α) * (H₀ + (α - 1) * (p₀ : ℝ)) + (α - 1) ^ 2 * (p₀ : ℝ) =
        H₀ + (α - 1) * (p₀ : ℝ) := by ring
    have halg3 : (α - 1) * (p₀ : ℝ) + (α - 1) * (p₁ : ℝ) = (α - 1) * ((p₀ : ℝ) + (p₁ : ℝ)) := by ring
    rw [hp₂_eq] at hH₃_le
    linarith only [hH₃_le, hmul_d, halg1, hH₂_comb, hH₁_mul, halg2, hp₁_shrink, halg3]
  have hmul_2r : (α - 1) * ((p₀ : ℝ) + (p₁ : ℝ)) ≤
      (α - 1) * ((1 + (1 + α) * ε) * H₀ + abcConst ε K) :=
    mul_le_mul_of_nonneg_left h2r (by linarith only [hα_gt])
  have halg4 : H₀ + (α - 1) * ((1 + (1 + α) * ε) * H₀ + abcConst ε K) =
      (α + (α ^ 2 - 1) * ε) * H₀ + (α - 1) * abcConst ε K := by ring
  linarith only [hbound1, hmul_2r, halg4, hα_lt]

end Langlands.AbcCircuitBounds
