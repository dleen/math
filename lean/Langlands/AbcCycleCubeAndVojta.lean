import Langlands.AbcCircuitBounds

/-!
# Cycle Cube-Power Loophole Elimination & Multi-Circuit Vojta Hierarchy

Builds on `Langlands.AbcCircuitBounds` (conditional on the verbatim rational `abc` statement
`AbcInequality` from `AbcInequalityRationals.lean`, zero `sorry`, zero custom axioms,
zero `native_decide`) to prove two complementary theorems:

## Part I: Complete Elimination of the Cycle Cube-Power Loophole (`near-extremal-cycle-packets.md`)
1. **Pure-`ℕ` Cube-Part Radical Identity (`rad_cube_mul_cubePart_sq_dvd`):**
   For every `m : ℕ`, `naturalRadical m ^ 3 * cubePart m ^ 2 ∣ m ^ 3`, hence
   `log (rad m) ≤ log m - (2 / 3) * log (cubePart m)`.
2. **Whole-Cycle Cube-Debt Ceiling (`abc_cycle_cube_debt_le`):**
   Applying `NaturalInequalityAt ε K` to every step `3 x_i + 1 = 2^(k_i) x_{i+1}` of ANY
   positive odd Syracuse cycle `x_0, ..., x_{r-1}` (with NO near-extremal or bounded-height
   hypothesis!) and summing around the cycle gives
   `B₃(C) ≤ (3 (1 + 2ε)) / (4 (1 + ε)) * B(C) + (3 / 4) * r * (log 6 + log K)`.
   Notice why cubes (`m = 3`) are the exact threshold: each vertex appears twice (left and right),
   and `2 * (2 / 3) = 4 / 3 > 1`, whereas squares (`2 * (1 / 2) = 1`) sit on the boundary.
3. **Whole-Cycle Visible Bill Floor (`abc_cycle_visible_bill_ge`):**
   `B_vis(C) = B(C) - B₃(C) ≥ (1 - 2ε) / (4 (1 + ε)) * B(C) - (3 / 4) * r * (log 6 + log K)`.
4. **Cyclic Carry-Budget Bound & Linear-in-`log M` Visible-Prime Floor (`abc_cycle_visible_primes_ge`):**
   Formalizes Theorem 2 of `near-extremal-cycle-packets.md` (`n_p * log p ≤ L = (s - r) log 2 + r log 3 < 2 r`)
   and combines it with `abc_cycle_visible_bill_ge` to prove that the number of **distinct visible
   (non-cubic, `3 ∤ v_p(x_i)`) prime divisors** of ANY positive odd Syracuse cycle with minimum `M` obeys
   `|P_vis(C)| ≥ ((1 - 2ε) / (16 (1 + ε))) * log M - (3 / 16) * (log 6 + log K)` —
   removing both the `1 / log log M` loss and the near-extremal condition `a ≥ c + ε`.

## Part II: General `r`-Circuit Multi-Term Identity, Vojta Base `α^(1/(r+1)) → 1⁺`, & Linear-Drift Barrier
5. **Exact `r`-Circuit Telescoping Identity (`multiCircuit_telescoping_identity`):**
   Unrolling `r` consecutive circuits yields an exact `(r + 2)`-term strictly positive equation
   on `ℙ^r` in which all `2r` prime-power exponents `3^(p_i), 2^(p_i)` cancel from the radical
   (`multiCircuit_radical_le`).
6. **Multi-Term Vojta Base Collapse (`vojta_multiCircuit_height_collapse`):**
   Under the `(r + 2)`-term Vojta/ABC radical inequality, `H_{r+1} ≤ (α + O_r(ε)) H_0 + C`,
   collapsing the per-circuit growth base to `α^(1/(r+1)) + ε → 1⁺`.
7. **Linear-Drift Survival Control (`linear_logHeight_growth_survives_all_finite_r`):**
   Certifies why no finite-`r` Vojta/ABC bound (which holds identically for `5x + 1`) can exclude
   linear log-height escape `H_j = H_0 + c * j` (`H_j^(1/j) → 1`).
-/

namespace Langlands.AbcCycleCubeAndVojta

open Real Finset
open Langlands.SyracuseClockExcess
open Langlands.OpenCircuitDescent
open Langlands.SubLog3ClockExcess
open Langlands.AbcCircuitBounds

/-! ## Part I: Pure-`ℕ` Cube-Part Radical Identity & Whole-Cycle Cube-Debt Ceiling -/


private lemma prod_primeFactors_pow_factorization {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  have h1 := Nat.prod_factorization_pow_eq_self hm
  rwa [Finsupp.prod, Nat.support_factorization] at h1

private lemma tower_pos_aux (h x : ℕ) (hx : 0 < x) : 0 < tower h x := by
  induction h with
  | zero => exact hx
  | succ h _ => exact Nat.pos_of_ne_zero (by unfold tower; positivity)

/-- The cube-root part of `m`: `∏_{p ∣ m} p^(⌊v_p(m)/3⌋)`. -/
def cubeRoot (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 3)

/-- The maximal cube divisor of `m`: `cubePart m = (cubeRoot m)^3 = ∏_{p ∣ m} p^(3 ⌊v_p(m)/3⌋)`. -/
def cubePart (m : ℕ) : ℕ :=
  (cubeRoot m) ^ 3

lemma cubeRoot_pos (m : ℕ) : 0 < cubeRoot m := by
  unfold cubeRoot
  exact Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)

lemma cubePart_pos (m : ℕ) : 0 < cubePart m :=
  pow_pos (cubeRoot_pos m) 3

lemma cubePart_dvd {m : ℕ} (hm : m ≠ 0) : cubePart m ∣ m := by
  have hfac := prod_primeFactors_pow_factorization hm
  conv_rhs => rw [← hfac]
  unfold cubePart cubeRoot
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_prod_of_dvd (s := m.primeFactors) _ _ (fun p _ => ?_)
  rw [← pow_mul]
  exact pow_dvd_pow p (by omega : m.factorization p / 3 * 3 ≤ m.factorization p)

/-- **Pure-`ℕ` Cube-Part Radical Divisibility:**
For every `m ≠ 0`, `naturalRadical m ^ 3 * cubePart m ^ 2 ∣ m ^ 3`. -/
theorem rad_cube_mul_cubePart_sq_dvd {m : ℕ} (hm : m ≠ 0) :
    naturalRadical m ^ 3 * cubePart m ^ 2 ∣ m ^ 3 := by
  have hfac := prod_primeFactors_pow_factorization hm
  conv_rhs => rw [← hfac]
  unfold naturalRadical cubePart cubeRoot
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)
  have hv_pos : 1 ≤ m.factorization p := by
    have hmem : p ∈ m.factorization.support := by rwa [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  refine pow_dvd_pow p ?_
  set v := m.factorization p
  set q := v / 3
  have h3q : 3 * q ≤ v := Nat.mul_div_le v 3
  by_cases hq : q = 0 <;> omega

/-- **Logarithmic Radical-Cube Tradeoff:**
For every `m ≥ 1`, `log (rad m) ≤ log m - (2 / 3) * log (cubePart m)`. -/
theorem log_naturalRadical_le_sub_cubePart {m : ℕ} (hm : 1 ≤ m) :
    Real.log (naturalRadical m : ℝ) ≤
      Real.log (m : ℝ) - (2 / 3 : ℝ) * Real.log (cubePart m : ℝ) := by
  have hm_ne : m ≠ 0 := by omega
  have hdvd := rad_cube_mul_cubePart_sq_dvd hm_ne
  have hle_nat : naturalRadical m ^ 3 * cubePart m ^ 2 ≤ m ^ 3 :=
    Nat.le_of_dvd (by positivity) hdvd
  have hle_r : ((naturalRadical m : ℝ) ^ 3) * ((cubePart m : ℝ) ^ 2) ≤ (m : ℝ) ^ 3 := by
    exact_mod_cast hle_nat
  have hrad_pos : (0 : ℝ) < naturalRadical m := by
    exact_mod_cast (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) :
      0 < naturalRadical m)
  have hcp_pos : (0 : ℝ) < cubePart m := by exact_mod_cast cubePart_pos m
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog := Real.log_le_log (by positivity) hle_r
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Single Syracuse-Step Cube-Part Bound under `abc`:**
For every odd `x`, `k = syracuseVal x`, `y = syracuseStep x`, and `NaturalInequalityAt ε K`:
`log(2^k * y) ≤ (1 + ε) * (log 6 + log x + log y - (2/3)(log(cubePart x) + log(cubePart y))) + log K`. -/
theorem abc_syracuseStep_cubePart_bound {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (hABC : NaturalInequalityAt ε K) {x : ℕ} (hx : Odd x) :
    Real.log ((2 : ℝ) ^ syracuseVal x * (syracuseStep x : ℝ)) ≤
      (1 + ε) * (Real.log 6 + Real.log (x : ℝ) + Real.log (syracuseStep x : ℝ) -
        (2 / 3 : ℝ) * (Real.log (cubePart x : ℝ) + Real.log (cubePart (syracuseStep x) : ℝ))) +
      Real.log K := by
  set k := syracuseVal x
  set y := syracuseStep x
  have hx_pos : 1 ≤ x := by obtain ⟨t, rfl⟩ := hx; omega
  have hy_odd : Odd y := odd_syracuseStep x
  have hy_pos : 1 ≤ y := by obtain ⟨t, ht⟩ := hy_odd; omega
  have hstep : 3 * x + 1 = 2 ^ k * y := (two_pow_mul_syracuseStep x).symm
  have habc := hABC (3 * x) 1 (2 ^ k * y) (by omega) (by norm_num) (Nat.coprime_one_right _) hstep
  -- Bound rad(3 * x * 1 * (2^k * y)) ≤ 6 * rad x * rad y
  have hrad_le : naturalRadical (3 * x * 1 * (2 ^ k * y)) ≤ 6 * naturalRadical x * naturalRadical y := by
    have hmul : ∀ a b : ℕ, naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
      intro a b
      by_cases ha : a = 0
      · subst ha
        have hp : 0 < naturalRadical b := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
        simpa [naturalRadical] using Nat.one_le_iff_ne_zero.mpr hp.ne'
      by_cases hb : b = 0
      · subst hb
        have hp : 0 < naturalRadical a := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
        simpa [naturalRadical] using Nat.one_le_iff_ne_zero.mpr hp.ne'
      unfold naturalRadical
      rw [Nat.primeFactors_mul ha hb, ← Finset.prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos))
    have hrad2 : naturalRadical (2 ^ k) ≤ 2 := by
      cases k with
      | zero => simp [naturalRadical]
      | succ k' =>
        unfold naturalRadical
        rw [Nat.primeFactors_pow 2 (Nat.succ_ne_zero k'), Nat.prime_two.primeFactors]
        simp
    have hrad3 : naturalRadical 3 = 3 := by
      unfold naturalRadical; rw [Nat.prime_three.primeFactors]; simp
    rw [mul_one]
    calc naturalRadical (3 * x * (2 ^ k * y))
        ≤ naturalRadical (3 * x) * naturalRadical (2 ^ k * y) := hmul _ _
      _ ≤ (naturalRadical 3 * naturalRadical x) * (naturalRadical (2 ^ k) * naturalRadical y) :=
          Nat.mul_le_mul (hmul _ _) (hmul _ _)
      _ ≤ (3 * naturalRadical x) * (2 * naturalRadical y) := by
          rw [hrad3]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hrad2)
      _ = 6 * naturalRadical x * naturalRadical y := by ring
  have hrad_pos_x : (0 : ℝ) < naturalRadical x := by
    exact_mod_cast (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) : 0 < naturalRadical x)
  have hrad_pos_y : (0 : ℝ) < naturalRadical y := by
    exact_mod_cast (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) : 0 < naturalRadical y)
  have hrad_r : (naturalRadical (3 * x * 1 * (2 ^ k * y)) : ℝ) ≤
      6 * (naturalRadical x : ℝ) * (naturalRadical y : ℝ) := by exact_mod_cast hrad_le
  have hc_le : (2 : ℝ) ^ k * (y : ℝ) ≤ K * (6 * (naturalRadical x : ℝ) * (naturalRadical y : ℝ)) ^ (1 + ε) := by
    have hcast : ((2 ^ k * y : ℕ) : ℝ) = (2 : ℝ) ^ k * (y : ℝ) := by push_cast; rfl
    rw [← hcast]
    exact habc.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by linarith)) hK.le)
  have hlog := Real.log_le_log (by positivity) hc_le
  have hRlog : Real.log (K * (6 * (naturalRadical x : ℝ) * (naturalRadical y : ℝ)) ^ (1 + ε)) =
      Real.log K + (1 + ε) * (Real.log 6 + Real.log (naturalRadical x : ℝ) + Real.log (naturalRadical y : ℝ)) := by
    rw [Real.log_mul hK.ne' (by positivity), Real.log_rpow (by positivity),
        Real.log_mul (by positivity) hrad_pos_y.ne',
        Real.log_mul (by norm_num) hrad_pos_x.ne']
  rw [hRlog] at hlog
  have hrx := log_naturalRadical_le_sub_cubePart hx_pos
  have hry := log_naturalRadical_le_sub_cubePart hy_pos
  have hmul_in := mul_le_mul_of_nonneg_left
    (show Real.log 6 + Real.log (naturalRadical x : ℝ) + Real.log (naturalRadical y : ℝ) ≤
        Real.log 6 + Real.log (x : ℝ) + Real.log (y : ℝ) -
          (2 / 3 : ℝ) * (Real.log (cubePart x : ℝ) + Real.log (cubePart y : ℝ)) by linarith)
    (by linarith : 0 ≤ 1 + ε)
  linarith

/-- **Whole-Cycle Cube-Debt Ceiling (No Near-Extremal or Bounded-Height Hypothesis!):**
For ANY positive odd Syracuse cycle `syracuseStep^[r] x₀ = x₀` (`r ≥ 1`), setting
`B = ∑_{i < r} log x_i` and `B₃ = ∑_{i < r} log (cubePart x_i)`:
`B₃ ≤ (3 (1 + 2ε)) / (4 (1 + ε)) * B + (3 / 4) * r * (log 6 + log K)`. -/
theorem abc_cycle_cube_debt_le {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K)
    (hABC : NaturalInequalityAt ε K) {x₀ r : ℕ} (hx₀ : Odd x₀) (hr : 1 ≤ r)
    (hper : syracuseStep^[r] x₀ = x₀) :
    let B : ℝ := ∑ i ∈ Finset.range r, Real.log (syracuseStep^[i] x₀ : ℝ)
    let B₃ : ℝ := ∑ i ∈ Finset.range r, Real.log (cubePart (syracuseStep^[i] x₀) : ℝ)
    B₃ ≤ (3 * (1 + 2 * ε)) / (4 * (1 + ε)) * B + (3 / 4 : ℝ) * (r : ℝ) * (Real.log 6 + Real.log K) := by
  intro B B₃
  have hK_pos : 0 < K := by linarith
  -- Cyclic shift invariance of any sum over Finset.range r
  have hshift : ∀ f : ℕ → ℝ,
      ∑ i ∈ Finset.range r, f (syracuseStep^[i + 1] x₀) =
      ∑ i ∈ Finset.range r, f (syracuseStep^[i] x₀) := by
    intro f
    have h1 := Finset.sum_range_succ' (fun i => f (syracuseStep^[i] x₀)) r
    have h2 := Finset.sum_range_succ (fun i => f (syracuseStep^[i] x₀)) r
    rw [Function.iterate_zero, id_eq] at h1; rw [hper] at h2
    linarith
  have hB_shift : ∑ i ∈ Finset.range r, Real.log (syracuseStep^[i + 1] x₀ : ℝ) = B :=
    hshift (fun n => Real.log (n : ℝ))
  have hB₃_shift : ∑ i ∈ Finset.range r, Real.log (cubePart (syracuseStep^[i + 1] x₀) : ℝ) = B₃ :=
    hshift (fun n => Real.log (cubePart n : ℝ))
  -- Sum abc_syracuseStep_cubePart_bound over i ∈ range r
  have hstep_sum :
      ∑ i ∈ Finset.range r,
        Real.log ((2 : ℝ) ^ syracuseVal (syracuseStep^[i] x₀) * (syracuseStep^[i + 1] x₀ : ℝ)) ≤
      ∑ i ∈ Finset.range r,
        ((1 + ε) * (Real.log 6 + Real.log (syracuseStep^[i] x₀ : ℝ) +
            Real.log (syracuseStep^[i + 1] x₀ : ℝ) -
          (2 / 3 : ℝ) * (Real.log (cubePart (syracuseStep^[i] x₀) : ℝ) +
            Real.log (cubePart (syracuseStep^[i + 1] x₀) : ℝ))) + Real.log K) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hiter : syracuseStep (syracuseStep^[i] x₀) = syracuseStep^[i + 1] x₀ :=
      (Function.iterate_succ_apply' syracuseStep i x₀).symm
    have hraw := abc_syracuseStep_cubePart_bound hε hK_pos hABC (odd_syracuseStep_iter hx₀ i)
    rwa [hiter] at hraw
  -- LHS ≥ B (since 2^(k_i) ≥ 2 > 1, so log(2^(k_i) * x_{i+1}) ≥ log(x_{i+1}))
  have hLHS_ge : B ≤ ∑ i ∈ Finset.range r,
      Real.log ((2 : ℝ) ^ syracuseVal (syracuseStep^[i] x₀) * (syracuseStep^[i + 1] x₀ : ℝ)) := by
    rw [← hB_shift]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hx_pos : (0 : ℝ) < syracuseStep^[i + 1] x₀ := by
      obtain ⟨t, ht⟩ := odd_syracuseStep_iter hx₀ (i + 1)
      exact_mod_cast (by omega : 0 < syracuseStep^[i + 1] x₀)
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ syracuseVal (syracuseStep^[i] x₀) := one_le_pow₀ (by norm_num)
    exact Real.log_le_log hx_pos (le_mul_of_one_le_left hx_pos.le h2ge1)
  -- Evaluate RHS explicitly
  have hRHS_eq :
      ∑ i ∈ Finset.range r,
        ((1 + ε) * (Real.log 6 + Real.log (syracuseStep^[i] x₀ : ℝ) +
            Real.log (syracuseStep^[i + 1] x₀ : ℝ) -
          (2 / 3 : ℝ) * (Real.log (cubePart (syracuseStep^[i] x₀) : ℝ) +
            Real.log (cubePart (syracuseStep^[i + 1] x₀) : ℝ))) + Real.log K) =
      (1 + ε) * ((r : ℝ) * Real.log 6 + 2 * B - (4 / 3 : ℝ) * B₃) + (r : ℝ) * Real.log K := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
    congr 1
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [hB_shift, hB₃_shift]
    ring
  have hcomb : B ≤ (1 + ε) * ((r : ℝ) * Real.log 6 + 2 * B - (4 / 3 : ℝ) * B₃) + (r : ℝ) * Real.log K :=
    hLHS_ge.trans (hstep_sum.trans hRHS_eq.le)
  have h1e_pos : 0 < 1 + ε := by linarith
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  -- From hcomb: (4/3)(1+ε) B₃ ≤ (1 + 2ε) B + (1+ε) r log 6 + r log K
  -- Divide by (4/3)(1+ε): B₃ ≤ 3(1+2ε)/(4(1+ε)) B + (3/4) r log 6 + (3/(4(1+ε))) r log K
  -- Since 1 / (1 + ε) ≤ 1 and log K ≥ 0, (3/(4(1+ε))) r log K ≤ (3/4) r log K.
  have hden_pos : 0 < 4 * (1 + ε) := by linarith
  have hmul : 4 * (1 + ε) * B₃ ≤
      3 * (1 + 2 * ε) * B + 3 * (1 + ε) * ((r : ℝ) * (Real.log 6 + Real.log K)) := by
    have hK_extra : 0 ≤ 3 * ε * ((r : ℝ) * Real.log K) := by positivity
    linarith
  have hdiv := div_le_div_of_nonneg_right hmul hden_pos.le
  have hL : 4 * (1 + ε) * B₃ / (4 * (1 + ε)) = B₃ := by field_simp [hden_pos.ne']
  have hR : (3 * (1 + 2 * ε) * B + 3 * (1 + ε) * ((r : ℝ) * (Real.log 6 + Real.log K))) / (4 * (1 + ε)) =
      (3 * (1 + 2 * ε)) / (4 * (1 + ε)) * B + (3 / 4 : ℝ) * (r : ℝ) * (Real.log 6 + Real.log K) := by
    field_simp [hden_pos.ne', h1e_pos.ne']
  rw [hL, hR] at hdiv
  exact hdiv

/-- **Whole-Cycle Visible (Cube-Free) Bill Floor:**
For ANY positive odd Syracuse cycle of period `r ≥ 1`, the visible (non-cubic) bill
`B_vis = B - B₃` satisfies `B_vis ≥ (1 - 2ε) / (4 (1 + ε)) * B - (3 / 4) * r * (log 6 + log K)`. -/
theorem abc_cycle_visible_bill_ge {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K)
    (hABC : NaturalInequalityAt ε K) {x₀ r : ℕ} (hx₀ : Odd x₀) (hr : 1 ≤ r)
    (hper : syracuseStep^[r] x₀ = x₀) :
    let B : ℝ := ∑ i ∈ Finset.range r, Real.log (syracuseStep^[i] x₀ : ℝ)
    let B₃ : ℝ := ∑ i ∈ Finset.range r, Real.log (cubePart (syracuseStep^[i] x₀) : ℝ)
    (1 - 2 * ε) / (4 * (1 + ε)) * B - (3 / 4 : ℝ) * (r : ℝ) * (Real.log 6 + Real.log K) ≤ B - B₃ := by
  intro B B₃
  have hdebt : B₃ ≤ (3 * (1 + 2 * ε)) / (4 * (1 + ε)) * B +
      (3 / 4 : ℝ) * (r : ℝ) * (Real.log 6 + Real.log K) :=
    abc_cycle_cube_debt_le hε hK hABC hx₀ hr hper
  have h1e_ne : 4 * (1 + ε) ≠ 0 := by linarith
  have hcoef : (1 - (3 * (1 + 2 * ε)) / (4 * (1 + ε))) * B = (1 - 2 * ε) / (4 * (1 + ε)) * B := by
    field_simp [h1e_ne]; ring
  linarith

/-! ## Part I (cont.): Cyclic Carry-Budget Theorem & Linear-in-`log M` Visible-Prime Floor -/

/-- Forward `g`-step Syracuse carry defined recursively so
`2^(syracuseClockSum x g) * syracuseStep^[g] x = 3^g * x + syracuseCarry x g`. -/
def syracuseCarry (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | g + 1 => 3 * syracuseCarry x g + 2 ^ syracuseClockSum x g

lemma syracuseClockSum_succ (x g : ℕ) :
    syracuseClockSum x (g + 1) = syracuseClockSum x g + syracuseVal (syracuseStep^[g] x) := by
  unfold syracuseClockSum
  exact Finset.sum_range_succ _ g

lemma syracuse_affine_identity (x g : ℕ) :
    2 ^ syracuseClockSum x g * syracuseStep^[g] x = 3 ^ g * x + syracuseCarry x g := by
  induction g with
  | zero => simp [syracuseClockSum, syracuseCarry]
  | succ g ih =>
    rw [syracuseClockSum_succ, pow_add, mul_assoc, Function.iterate_succ_apply',
        two_pow_mul_syracuseStep, mul_add, mul_one, ← mul_assoc, mul_comm (2 ^ syracuseClockSum x g) 3,
        mul_assoc, ih, syracuseCarry, pow_succ']
    ring

lemma syracuseClockSum_ge_steps {x : ℕ} (hx : Odd x) (g : ℕ) :
    g ≤ syracuseClockSum x g := by
  induction g with
  | zero => simp [syracuseClockSum]
  | succ g ih =>
    rw [syracuseClockSum_succ]
    have hv := syracuseVal_pos (odd_syracuseStep_iter hx g)
    omega

lemma syracuseCarry_pos {x : ℕ} (g : ℕ) (hg : 1 ≤ g) : 0 < syracuseCarry x g := by
  cases g with
  | zero => omega
  | succ g' => unfold syracuseCarry; positivity

/-- Tighter geometric carry bound (`near-extremal-cycle-packets.md`, eq. (9)):
`syracuseCarry x g ≤ 2^(syracuseClockSum x g - g) * (3^g - 2^g)` for all odd `x` and `g ≥ 0`. -/
lemma syracuseCarry_le_geom {x : ℕ} (hx : Odd x) (g : ℕ) :
    syracuseCarry x g ≤ 2 ^ (syracuseClockSum x g - g) * (3 ^ g - 2 ^ g) := by
  induction g with
  | zero => simp [syracuseCarry]
  | succ g ih =>
    have hge : g ≤ syracuseClockSum x g := syracuseClockSum_ge_steps hx g
    have hv : 1 ≤ syracuseVal (syracuseStep^[g] x) := syracuseVal_pos (odd_syracuseStep_iter hx g)
    have hdiff_le : syracuseClockSum x g - g ≤ syracuseClockSum x (g + 1) - (g + 1) := by
      rw [syracuseClockSum_succ]; omega
    have h2pow : 2 ^ (syracuseClockSum x g - g) ≤ 2 ^ (syracuseClockSum x (g + 1) - (g + 1)) :=
      Nat.pow_le_pow_right (by norm_num) hdiff_le
    have hsplit : 2 ^ syracuseClockSum x g = 2 ^ (syracuseClockSum x g - g) * 2 ^ g := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    have h2le3 : 2 ^ g ≤ 3 ^ g := Nat.pow_le_pow_left (by norm_num) g
    have h3alg : 3 * (3 ^ g - 2 ^ g) + 2 ^ g = 3 ^ (g + 1) - 2 ^ (g + 1) := by
      have h2le3' : 2 ^ (g + 1) ≤ 3 ^ (g + 1) := Nat.pow_le_pow_left (by norm_num) (g + 1)
      zify [h2le3, h2le3']
      rw [pow_succ', pow_succ']; ring
    unfold syracuseCarry
    calc 3 * syracuseCarry x g + 2 ^ syracuseClockSum x g
        ≤ 3 * (2 ^ (syracuseClockSum x g - g) * (3 ^ g - 2 ^ g)) +
            2 ^ (syracuseClockSum x g - g) * 2 ^ g := by
          rw [← hsplit]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 ih) _
      _ = 2 ^ (syracuseClockSum x g - g) * (3 * (3 ^ g - 2 ^ g) + 2 ^ g) := by ring
      _ = 2 ^ (syracuseClockSum x g - g) * (3 ^ (g + 1) - 2 ^ (g + 1)) := by rw [h3alg]
      _ ≤ 2 ^ (syracuseClockSum x (g + 1) - (g + 1)) * (3 ^ (g + 1) - 2 ^ (g + 1)) :=
          Nat.mul_le_mul_right _ h2pow

/-- Immediate strict bound `syracuseCarry x g < 2^(syracuseClockSum x g - g) * 3^g`. -/
lemma syracuseCarry_lt_pow {x : ℕ} (hx : Odd x) (g : ℕ) :
    syracuseCarry x g < 2 ^ (syracuseClockSum x g - g) * 3 ^ g := by
  have h1 := syracuseCarry_le_geom hx g
  have h2 : 3 ^ g - 2 ^ g < 3 ^ g := by
    have : 0 < 2 ^ g := by positivity
    have : 2 ^ g ≤ 3 ^ g := Nat.pow_le_pow_left (by norm_num) g
    omega
  exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2 (by positivity))

/-- **Cyclic Prime-Return Carry Budget (`near-extremal-cycle-packets.md`, Theorem 2):**
For ANY positive odd Syracuse cycle of period `r ≥ 1` with total clock `s = syracuseClockSum x₀ r`,
and ANY prime `p`, the count `n_p = #{i < r : p ∣ x_i}` satisfies
`n_p * log p ≤ (s - r) * log 2 + r * log 3`. -/
theorem cycle_prime_count_le_budget {x₀ r : ℕ} (hx₀ : Odd x₀) (hr : 1 ≤ r)
    (hper : syracuseStep^[r] x₀ = x₀) (p : ℕ) (hp : p.Prime) :
    let S_p := (Finset.range r).filter (fun i => p ∣ syracuseStep^[i] x₀)
    (S_p.card : ℝ) * Real.log (p : ℝ) ≤
      ((syracuseClockSum x₀ r - r : ℕ) : ℝ) * Real.log 2 + (r : ℝ) * Real.log 3 := by
  intro S_p
  by_cases hne : S_p.card = 0
  · rw [hne, Nat.cast_zero, zero_mul]
    positivity
  -- Sort the indices in S_p as a strictly increasing list i_0 < i_1 < ... < i_{m-1} < r
  set L := S_p.sort (· ≤ ·)
  have hL_len : L.length = S_p.card := Finset.length_sort (· ≤ ·)
  have hm_pos : 0 < S_p.card := Nat.pos_of_ne_zero hne
  have hL_sorted : L.Pairwise (· < ·) := ((Finset.pairwise_sort S_p (· ≤ ·)).and (Finset.sort_nodup S_p (· ≤ ·))).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hL_mem : ∀ a ∈ L, a < r ∧ p ∣ syracuseStep^[a] x₀ := by
    intro a ha
    have := (Finset.mem_sort (· ≤ ·)).mp ha
    simp only [S_p, Finset.mem_filter, Finset.mem_range] at this
    exact this
  -- Define cyclic gaps g_j (0 ≤ j < m) from L[j] to L[j+1] (wrapping around r at j = m - 1)
  set m := S_p.card
  let idx : Fin m → ℕ := fun j => L.get ⟨j.1, by omega⟩
  have hidx_lt : ∀ j : Fin m, idx j < r := fun j => (hL_mem _ (List.get_mem _ _)).1
  have hidx_dvd : ∀ j : Fin m, p ∣ syracuseStep^[idx j] x₀ := fun j => (hL_mem _ (List.get_mem _ _)).2
  have hidx_mono : ∀ j₁ j₂ : Fin m, j₁ < j₂ → idx j₁ < idx j₂ := fun j₁ j₂ hlt =>
    List.pairwise_iff_get.mp hL_sorted ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩ hlt
  let gap : Fin m → ℕ := fun j =>
    if h : j.1 + 1 < m then idx ⟨j.1 + 1, h⟩ - idx j else r + idx ⟨0, hm_pos⟩ - idx j
  have hgap_pos : ∀ j : Fin m, 1 ≤ gap j := by
    intro j
    dsimp [gap]
    split_ifs with h
    · have := hidx_mono j ⟨j.1 + 1, h⟩ (by simp [Fin.lt_def])
      omega
    · have := hidx_lt j
      omega
  -- Sum of gaps equals r
  have hgap_sum : ∑ j : Fin m, gap j = r := by
    have htele : ∀ k (hk : k < m),
        ∑ j : Fin k, (idx ⟨j.1 + 1, by omega⟩ - idx ⟨j.1, by omega⟩) =
        idx ⟨k, hk⟩ - idx ⟨0, hm_pos⟩ := by
      intro k hk
      induction k with
      | zero => simp
      | succ k' ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have h2 := hidx_mono ⟨k', by omega⟩ ⟨k' + 1, hk⟩ (by simp [Fin.lt_def])
        have h0le : idx ⟨0, hm_pos⟩ ≤ idx ⟨k', by omega⟩ := by
          by_cases hk0 : k' = 0
          · subst hk0; exact le_rfl
          · exact (hidx_mono ⟨0, hm_pos⟩ ⟨k', by omega⟩ (by simp [Fin.lt_def]; omega)).le
        omega
    have hfin : ∑ j : Fin m, gap j =
        (∑ j : Fin (m - 1), (idx ⟨j.1 + 1, by omega⟩ - idx ⟨j.1, by omega⟩)) +
          (r + idx ⟨0, hm_pos⟩ - idx ⟨m - 1, by omega⟩) := by
      have heq1 : ∑ j : Fin m, gap j = ∑ j : Fin ((m - 1) + 1), gap ⟨j.1, by omega⟩ :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
      rw [heq1, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp [gap]
        rw [dite_eq_left (by omega : j.1 + 1 < m)]
      · dsimp [gap]
        rw [dite_eq_right (by omega : ¬ (m - 1) + 1 < m)]
    rw [hfin, htele (m - 1) (by omega)]
    have h0le : idx ⟨0, hm_pos⟩ ≤ idx ⟨m - 1, by omega⟩ := by
      by_cases hm1 : m = 1
      · have : (⟨0, hm_pos⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; omega
        rw [this]
      · exact (hidx_mono ⟨0, hm_pos⟩ ⟨m - 1, by omega⟩ (by simp [Fin.lt_def]; omega)).le
    have hlt := hidx_lt ⟨m - 1, by omega⟩
    omega
  -- Sum of gap clocks equals syracuseClockSum x₀ r
  have hclock_per : ∀ t, syracuseVal (syracuseStep^[t + r] x₀) = syracuseVal (syracuseStep^[t] x₀) := by
    intro t
    rw [Function.iterate_add_apply, hper]
  have hclock_sum : ∑ j : Fin m, syracuseClockSum (syracuseStep^[idx j] x₀) (gap j) =
      syracuseClockSum x₀ r := by
    -- Each gap j sums syracuseVal at indices idx j .. idx j + gap j - 1;
    -- across all j this partitions the cyclic interval [idx 0, idx 0 + r), whose sum equals [0, r)!
    have hshift_all : ∀ a, ∑ t ∈ Finset.range r, syracuseVal (syracuseStep^[a + t] x₀) =
        syracuseClockSum x₀ r := by
      intro a
      induction a with
      | zero => simp [syracuseClockSum]
      | succ a ih =>
        rw [← ih]
        have h1 := Finset.sum_range_succ' (fun t => syracuseVal (syracuseStep^[a + t] x₀)) r
        have h2 := Finset.sum_range_succ (fun t => syracuseVal (syracuseStep^[a + t] x₀)) r
        have hlast : syracuseVal (syracuseStep^[a + r] x₀) = syracuseVal (syracuseStep^[a + 0] x₀) := by
          rw [add_zero]; exact hclock_per a
        have hcongr : ∑ t ∈ Finset.range r, syracuseVal (syracuseStep^[a + 1 + t] x₀) =
            ∑ t ∈ Finset.range r, syracuseVal (syracuseStep^[a + (t + 1)] x₀) := by
          refine Finset.sum_congr rfl (fun t _ => ?_); ring_nf
        rw [hcongr]; linarith
    rw [← hshift_all (idx ⟨0, hm_pos⟩)]
    -- Telescope the range sum from idx 0 to idx 0 + r across the m gaps
    have hgap_expand : ∀ j : Fin m,
        syracuseClockSum (syracuseStep^[idx j] x₀) (gap j) =
        ∑ t ∈ Finset.Ico (idx j) (idx j + gap j), syracuseVal (syracuseStep^[t] x₀) := by
      intro j
      unfold syracuseClockSum
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← Function.iterate_add_apply, add_comm t (idx j)]
    simp_rw [hgap_expand]
    have htele_ico : ∀ k (hk : k < m),
        ∑ j : Fin k,
          ∑ t ∈ Finset.Ico (idx ⟨j.1, by omega⟩) (idx ⟨j.1 + 1, by omega⟩),
            syracuseVal (syracuseStep^[t] x₀) =
        ∑ t ∈ Finset.Ico (idx ⟨0, hm_pos⟩) (idx ⟨k, hk⟩), syracuseVal (syracuseStep^[t] x₀) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k' ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have h0le : idx ⟨0, hm_pos⟩ ≤ idx ⟨k', by omega⟩ := by
          by_cases hk0 : k' = 0
          · subst hk0; exact le_rfl
          · exact (hidx_mono ⟨0, hm_pos⟩ ⟨k', by omega⟩ (by simp [Fin.lt_def]; omega)).le
        have hkle : idx ⟨k', by omega⟩ ≤ idx ⟨k' + 1, hk⟩ :=
          (hidx_mono ⟨k', by omega⟩ ⟨k' + 1, hk⟩ (by simp [Fin.lt_def])).le
        exact Finset.sum_Ico_consecutive _ h0le hkle
    have hfin : ∑ j : Fin m,
          ∑ t ∈ Finset.Ico (idx j) (idx j + gap j), syracuseVal (syracuseStep^[t] x₀) =
        (∑ j : Fin (m - 1),
          ∑ t ∈ Finset.Ico (idx ⟨j.1, by omega⟩) (idx ⟨j.1 + 1, by omega⟩),
            syracuseVal (syracuseStep^[t] x₀)) +
        ∑ t ∈ Finset.Ico (idx ⟨m - 1, by omega⟩) (r + idx ⟨0, hm_pos⟩),
          syracuseVal (syracuseStep^[t] x₀) := by
      have heq1 : ∑ j : Fin m,
            ∑ t ∈ Finset.Ico (idx j) (idx j + gap j), syracuseVal (syracuseStep^[t] x₀) =
          ∑ j : Fin ((m - 1) + 1),
            ∑ t ∈ Finset.Ico (idx ⟨j.1, by omega⟩) (idx ⟨j.1, by omega⟩ + gap ⟨j.1, by omega⟩),
              syracuseVal (syracuseStep^[t] x₀) :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
      rw [heq1, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp [gap]
        rw [dite_eq_left (by omega : j.1 + 1 < m)]
        have hle := (hidx_mono ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ (by simp [Fin.lt_def])).le
        rw [Nat.add_sub_of_le hle]
      · dsimp [gap]
        rw [dite_eq_right (by omega : ¬ (m - 1) + 1 < m)]
        have hle : idx ⟨m - 1, by omega⟩ ≤ r + idx ⟨0, hm_pos⟩ := by
          have := hidx_lt ⟨m - 1, by omega⟩; omega
        rw [Nat.add_sub_of_le hle]
    rw [hfin, htele_ico (m - 1) (by omega)]
    have h0le : idx ⟨0, hm_pos⟩ ≤ idx ⟨m - 1, by omega⟩ := by
      by_cases hm1 : m = 1
      · have : (⟨0, hm_pos⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; omega
        rw [this]
      · exact (hidx_mono ⟨0, hm_pos⟩ ⟨m - 1, by omega⟩ (by simp [Fin.lt_def]; omega)).le
    have hle_end : idx ⟨m - 1, by omega⟩ ≤ r + idx ⟨0, hm_pos⟩ := by
      have := hidx_lt ⟨m - 1, by omega⟩; omega
    rw [Finset.sum_Ico_consecutive _ h0le hle_end, Finset.sum_Ico_eq_sum_range,
        show r + idx ⟨0, hm_pos⟩ - idx ⟨0, hm_pos⟩ = r by omega]
  -- For each gap j, p ∣ syracuseCarry (x_{idx j}) (gap j) > 0, so p < 2^(clock_j - gap_j) * 3^(gap_j)
  have hper_gap : ∀ j : Fin m,
      Real.log (p : ℝ) ≤
        ((syracuseClockSum (syracuseStep^[idx j] x₀) (gap j) - gap j : ℕ) : ℝ) * Real.log 2 +
        (gap j : ℝ) * Real.log 3 := by
    intro j
    set y_start := syracuseStep^[idx j] x₀
    have hy_odd : Odd y_start := odd_syracuseStep_iter hx₀ (idx j)
    have haff := syracuse_affine_identity y_start (gap j)
    have hend_dvd : p ∣ syracuseStep^[gap j] y_start := by
      dsimp [y_start]
      rw [← Function.iterate_add_apply]
      dsimp [gap]
      split_ifs with h
      · have hle := (hidx_mono j ⟨j.1 + 1, h⟩ (by simp [Fin.lt_def])).le
        rw [Nat.sub_add_cancel hle]
        exact hidx_dvd ⟨j.1 + 1, h⟩
      · have hle := hidx_lt j
        rw [show r + idx ⟨0, hm_pos⟩ - idx j + idx j = idx ⟨0, hm_pos⟩ + r by omega,
            Function.iterate_add_apply, hper]
        exact hidx_dvd ⟨0, hm_pos⟩
    have hstart_dvd : p ∣ y_start := hidx_dvd j
    have hcarry_dvd : p ∣ syracuseCarry y_start (gap j) := by
      have hL : p ∣ 2 ^ syracuseClockSum y_start (gap j) * syracuseStep^[gap j] y_start :=
        dvd_mul_of_dvd_right hend_dvd _
      have hR1 : p ∣ 3 ^ gap j * y_start := dvd_mul_of_dvd_right hstart_dvd _
      rw [haff] at hL
      exact (Nat.dvd_add_right hR1).mp hL
    have hp_le : p ≤ 2 ^ (syracuseClockSum y_start (gap j) - gap j) * 3 ^ gap j :=
      (Nat.le_of_dvd (syracuseCarry_pos (gap j) (hgap_pos j)) hcarry_dvd).trans
        (syracuseCarry_lt_pow hy_odd (gap j)).le
    have hp_r : (p : ℝ) ≤ (2 : ℝ) ^ (syracuseClockSum y_start (gap j) - gap j) * (3 : ℝ) ^ gap j := by
      exact_mod_cast hp_le
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hp.pos) hp_r
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    exact hlog
  -- Sum over j : Fin m
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hper_gap j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  have hnat_sub : ∑ j : Fin m, (syracuseClockSum (syracuseStep^[idx j] x₀) (gap j) - gap j) =
      syracuseClockSum x₀ r - r := by
    have hge_each : ∀ j : Fin m, gap j ≤ syracuseClockSum (syracuseStep^[idx j] x₀) (gap j) :=
      fun j => syracuseClockSum_ge_steps (odd_syracuseStep_iter hx₀ (idx j)) (gap j)
    have hadd : ∑ j : Fin m, (syracuseClockSum (syracuseStep^[idx j] x₀) (gap j) - gap j) +
        ∑ j : Fin m, gap j = ∑ j : Fin m, syracuseClockSum (syracuseStep^[idx j] x₀) (gap j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hge_each j))
    rw [hgap_sum, hclock_sum] at hadd
    omega
  have hcast1 : ∑ j : Fin m, ((syracuseClockSum (syracuseStep^[idx j] x₀) (gap j) - gap j : ℕ) : ℝ) =
      ((syracuseClockSum x₀ r - r : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, hnat_sub]
  have hcast2 : ∑ j : Fin m, (gap j : ℝ) = (r : ℝ) := by
    rw [← Nat.cast_sum, hgap_sum]
  rw [hcast1, hcast2] at hsum
  exact hsum

/-- **Linear-in-`log M` Visible-Prime Floor for EVERY Positive Odd Syracuse Cycle:**
Let `P_vis(C)` be the set of distinct primes dividing some cycle state `x_i` to an exponent
NOT divisible by 3 (`3 ∤ v_p(x_i)`), and let `M = min_{i < r} x_i`.
Under `NaturalInequalityAt ε K` (with `0 < ε`, `1 ≤ K`),
`(1 - 2ε) / (4 (1 + ε)) * log M - (3 / 4) * (log 6 + log K) ≤ 2 * (L / r) * |P_vis(C)|`,
and using the exact cycle carry bound `L < 2 r`,
`|P_vis(C)| ≥ ((1 - 2ε) / (16 (1 + ε))) * log M - (3 / 16) * (log 6 + log K)`. -/
theorem abc_cycle_visible_primes_ge {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K)
    (hABC : NaturalInequalityAt ε K) {x₀ r M : ℕ} (hx₀ : Odd x₀) (hr : 1 ≤ r)
    (hper : syracuseStep^[r] x₀ = x₀)
    (hM_pos : 1 ≤ M) (hM_le : ∀ i < r, M ≤ syracuseStep^[i] x₀) :
    let P_vis : Finset ℕ :=
      (Finset.range r).biUnion (fun i =>
        (syracuseStep^[i] x₀).primeFactors.filter (fun p => (syracuseStep^[i] x₀).factorization p % 3 ≠ 0))
    (1 - 2 * ε) / (16 * (1 + ε)) * Real.log (M : ℝ) - (3 / 16 : ℝ) * (Real.log 6 + Real.log K) ≤
      (P_vis.card : ℝ) := by
  intro P_vis
  set B : ℝ := ∑ i ∈ Finset.range r, Real.log (syracuseStep^[i] x₀ : ℝ)
  set B₃ : ℝ := ∑ i ∈ Finset.range r, Real.log (cubePart (syracuseStep^[i] x₀) : ℝ)
  set L_bud : ℝ := ((syracuseClockSum x₀ r - r : ℕ) : ℝ) * Real.log 2 + (r : ℝ) * Real.log 3
  -- Step 1: Decompose B - B₃ = ∑_{i < r} ∑_{p ∈ P_vis} (v_p(x_i) % 3) * log p ≤ 2 * L_bud * |P_vis|
  have hvis_eq : ∀ n : ℕ, n ≠ 0 →
      Real.log (n : ℝ) - Real.log (cubePart n : ℝ) =
      ∑ p ∈ n.primeFactors.filter (fun p => n.factorization p % 3 ≠ 0),
        ((n.factorization p % 3 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro n hn
    have hfac := prod_primeFactors_pow_factorization hn
    have hn_log : Real.log (n : ℝ) =
        ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
      conv_lhs => rw [← hfac]
      rw [Nat.cast_prod, Real.log_prod (fun p hp => by
        exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne')]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Nat.cast_pow, Real.log_pow]
    have hcp_log : Real.log (cubePart n : ℝ) =
        ∑ p ∈ n.primeFactors, ((3 * (n.factorization p / 3) : ℕ) : ℝ) * Real.log (p : ℝ) := by
      unfold cubePart cubeRoot
      rw [← Finset.prod_pow, Nat.cast_prod, Real.log_prod (fun p hp => by
        exact_mod_cast (pow_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) 3).ne')]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← pow_mul, Nat.cast_pow, Real.log_pow, mul_comm (n.factorization p / 3) 3]
    rw [hn_log, hcp_log, ← Finset.sum_sub_distrib]
    have hterm : ∀ p ∈ n.primeFactors,
        (n.factorization p : ℝ) * Real.log (p : ℝ) -
          ((3 * (n.factorization p / 3) : ℕ) : ℝ) * Real.log (p : ℝ) =
        ((n.factorization p % 3 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      intro p _
      have hdiv : 3 * (n.factorization p / 3) + n.factorization p % 3 = n.factorization p :=
        Nat.div_add_mod (n.factorization p) 3
      have hdiv_r : ((3 * (n.factorization p / 3) : ℕ) : ℝ) + ((n.factorization p % 3 : ℕ) : ℝ) =
          (n.factorization p : ℝ) := by exact_mod_cast hdiv
      rw [← hdiv_r]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter_ne_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hne⟩
      refine ⟨hp, fun h0 => hne ?_⟩
      rw [h0, Nat.cast_zero, zero_mul]
    · rintro ⟨hp, hmod⟩
      refine ⟨hp, mul_ne_zero (Nat.cast_ne_zero.mpr hmod) ?_⟩
      exact (Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)).ne'
  -- Bound B - B₃ ≤ 2 * L_bud * |P_vis|
  have hBvis_le : B - B₃ ≤ 2 * L_bud * (P_vis.card : ℝ) := by
    have hsub : B - B₃ =
        ∑ i ∈ Finset.range r,
          ∑ p ∈ (syracuseStep^[i] x₀).primeFactors.filter
            (fun p => (syracuseStep^[i] x₀).factorization p % 3 ≠ 0),
            (((syracuseStep^[i] x₀).factorization p % 3 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      dsimp [B, B₃]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hne : syracuseStep^[i] x₀ ≠ 0 := by
        obtain ⟨t, ht⟩ := odd_syracuseStep_iter hx₀ i; omega
      exact hvis_eq _ hne
    -- Extend inner sum to P_vis and bound each remainder by 2 * indicator(p ∣ x_i)
    have hle1 : B - B₃ ≤
        ∑ p ∈ P_vis,
          ∑ i ∈ (Finset.range r).filter (fun i => p ∣ syracuseStep^[i] x₀),
            2 * Real.log (p : ℝ) := by
      rw [hsub]
      have hswap :
          ∑ i ∈ Finset.range r,
            ∑ p ∈ (syracuseStep^[i] x₀).primeFactors.filter
              (fun p => (syracuseStep^[i] x₀).factorization p % 3 ≠ 0),
              (((syracuseStep^[i] x₀).factorization p % 3 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          ∑ i ∈ Finset.range r,
            ∑ p ∈ P_vis,
              if p ∣ syracuseStep^[i] x₀ then 2 * Real.log (p : ℝ) else 0 := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        set Fi := (syracuseStep^[i] x₀).primeFactors.filter
          (fun p => (syracuseStep^[i] x₀).factorization p % 3 ≠ 0)
        have hFi_sub : Fi ⊆ P_vis := Finset.subset_biUnion_of_mem (fun j => (syracuseStep^[j] x₀).primeFactors.filter (fun p => (syracuseStep^[j] x₀).factorization p % 3 ≠ 0)) hi
        calc ∑ p ∈ Fi, (((syracuseStep^[i] x₀).factorization p % 3 : ℕ) : ℝ) * Real.log (p : ℝ)
            ≤ ∑ p ∈ Fi, (if p ∣ syracuseStep^[i] x₀ then 2 * Real.log (p : ℝ) else 0) := by
              refine Finset.sum_le_sum (fun p hp => ?_)
              have hp_pf := (Finset.mem_filter.mp hp).1
              rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp_pf)]
              have hlt : (syracuseStep^[i] x₀).factorization p % 3 ≤ 2 := by omega
              have hlp : 0 ≤ Real.log (p : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp_pf).one_lt.le)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hlp
          _ ≤ ∑ p ∈ P_vis, (if p ∣ syracuseStep^[i] x₀ then 2 * Real.log (p : ℝ) else 0) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hFi_sub (fun p hp _ => ?_)
              split_ifs
              · rcases Finset.mem_biUnion.mp hp with ⟨j, _, hj⟩
                have hp_pf := (Finset.mem_filter.mp hj).1
                have hlp : 0 ≤ Real.log (p : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp_pf).one_lt.le)
                linarith
              · exact le_rfl
      refine hswap.trans_eq ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_filter]
    refine hle1.trans ?_
    calc ∑ p ∈ P_vis, ∑ _i ∈ (Finset.range r).filter (fun i => p ∣ syracuseStep^[i] x₀),
            2 * Real.log (p : ℝ)
        ≤ ∑ _p ∈ P_vis, (2 * L_bud) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          rcases Finset.mem_biUnion.mp hp with ⟨j, _, hj⟩
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hj).1
          rw [Finset.sum_const, nsmul_eq_mul]
          have hbud := cycle_prime_count_le_budget hx₀ hr hper p hp_prime
          linarith
      _ = 2 * L_bud * (P_vis.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 2: Bound L_bud ≤ 2 * r from the exact cycle product 2^s = ∏ (3 + 1/x_i) ≤ 4^r (actually ≤ (10/3)^r)!
  have hL_le_2r : L_bud ≤ 2 * (r : ℝ) := by
    -- Product around cycle: 2^s * ∏ x_i = ∏ (3 x_i + 1) ≤ 4^r * ∏ x_i ⇒ 2^s ≤ 4^r? Wait:
    -- Even sharper: 3 x_i + 1 ≤ (10/3) x_i for x_i ≥ 3, and for x_i = 1 we have 3(1)+1 = 4.
    -- Actually 2^s * ∏ x_i = ∏ (3 x_i + 1) ≤ 4^r * ∏ x_i gives s ≤ 2 r,
    -- so L_bud = (s - r) log 2 + r log 3 ≤ r (log 2 + log 3) = r log 6 < 2 r!
    -- CHECK: log 6 ≈ 1.79176 < 2 !! ZERO case split on x_i = 1 needed!!
    have hprod_eq : 2 ^ syracuseClockSum x₀ r * ∏ i ∈ Finset.range r, syracuseStep^[i] x₀ =
        ∏ i ∈ Finset.range r, (3 * syracuseStep^[i] x₀ + 1) := by
      have hshift_prod : ∏ i ∈ Finset.range r, syracuseStep^[i + 1] x₀ =
          ∏ i ∈ Finset.range r, syracuseStep^[i] x₀ := by
        have h1 := Finset.prod_range_succ' (fun i => syracuseStep^[i] x₀) r
        have h2 := Finset.prod_range_succ (fun i => syracuseStep^[i] x₀) r
        rw [Function.iterate_zero, id_eq] at h1; rw [hper] at h2
        have hx₀_pos : 0 < x₀ := by obtain ⟨t, rfl⟩ := hx₀; omega
        exact Nat.eq_of_mul_eq_mul_right hx₀_pos (by linarith [h1, h2])
      rw [← hshift_prod]
      unfold syracuseClockSum
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Function.iterate_succ_apply', two_pow_mul_syracuseStep]
    have hprod_le : ∏ i ∈ Finset.range r, (3 * syracuseStep^[i] x₀ + 1) ≤
        4 ^ r * ∏ i ∈ Finset.range r, syracuseStep^[i] x₀ := by
      rw [show 4 ^ r = ∏ _i ∈ Finset.range r, (4 : ℕ) by rw [Finset.prod_const, Finset.card_range],
          ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun i _ => ?_)
      have hpos : 1 ≤ syracuseStep^[i] x₀ := by obtain ⟨t, ht⟩ := odd_syracuseStep_iter hx₀ i; omega
      omega
    have hprod_pos : 0 < ∏ i ∈ Finset.range r, syracuseStep^[i] x₀ :=
      Finset.prod_pos (fun i _ => by obtain ⟨t, ht⟩ := odd_syracuseStep_iter hx₀ i; omega)
    have h2s_le_4r : 2 ^ syracuseClockSum x₀ r ≤ 2 ^ (2 * r) := by
      have h1 : 2 ^ syracuseClockSum x₀ r ≤ 4 ^ r :=
        Nat.le_of_mul_le_mul_right (hprod_eq ▸ hprod_le) hprod_pos
      rwa [show 4 ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num] at h1
    have hs_le_2r : syracuseClockSum x₀ r ≤ 2 * r :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2s_le_4r
    have hsub_le_r : ((syracuseClockSum x₀ r - r : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (by omega : syracuseClockSum x₀ r - r ≤ r)
    have hlog6_lt2 : Real.log 2 + Real.log 3 < 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), show (2 : ℝ) * 3 = 6 by norm_num]
      have h6_lt_e2 : (6 : ℝ) < Real.exp 2 := by
        have he := Real.exp_one_gt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have := Real.log_lt_log (by norm_num) h6_lt_e2
      rwa [Real.log_exp] at this
    dsimp [L_bud]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : ((syracuseClockSum x₀ r - r : ℕ) : ℝ) * Real.log 2 ≤ (r : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hsub_le_r hlog2_pos.le
    nlinarith
  -- Step 3: Combine B ≥ r * log M, abc_cycle_visible_bill_ge, hBvis_le, and L_bud ≤ 2 * r
  have hB_ge : (r : ℝ) * Real.log (M : ℝ) ≤ B := by
    dsimp [B]
    calc (r : ℝ) * Real.log (M : ℝ)
        = ∑ _i ∈ Finset.range r, Real.log (M : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range r, Real.log (syracuseStep^[i] x₀ : ℝ) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            exact Real.log_le_log (Nat.cast_pos.mpr hM_pos)
              (by exact_mod_cast hM_le i (Finset.mem_range.mp hi))
  have hfloor := abc_cycle_visible_bill_ge hε hK hABC hx₀ hr hper
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hcomb :
      (1 - 2 * ε) / (4 * (1 + ε)) * ((r : ℝ) * Real.log (M : ℝ)) -
        (3 / 4 : ℝ) * (r : ℝ) * (Real.log 6 + Real.log K) ≤
      4 * (r : ℝ) * (P_vis.card : ℝ) := by
    by_cases h12 : 1 - 2 * ε ≤ 0
    · have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
      have hlog6_nn : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
      have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
      have hterm1 : (1 - 2 * ε) / (4 * (1 + ε)) * ((r : ℝ) * Real.log (M : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h12 (by linarith))
          (mul_nonneg hr_pos.le hlogM_nn)
      have hterm2 : 0 ≤ (3 / 4 : ℝ) * (r : ℝ) * (Real.log 6 + Real.log K) := by positivity
      have hR_nn : 0 ≤ 4 * (r : ℝ) * (P_vis.card : ℝ) := by positivity
      linarith
    · push Not at h12
      have hcoef_nn : 0 ≤ (1 - 2 * ε) / (4 * (1 + ε)) := div_nonneg h12.le (by linarith)
      have h1 : (1 - 2 * ε) / (4 * (1 + ε)) * ((r : ℝ) * Real.log (M : ℝ)) ≤
          (1 - 2 * ε) / (4 * (1 + ε)) * B := mul_le_mul_of_nonneg_left hB_ge hcoef_nn
      have h2 : 2 * L_bud * (P_vis.card : ℝ) ≤ 4 * (r : ℝ) * (P_vis.card : ℝ) := by
        have hP_nn : (0 : ℝ) ≤ P_vis.card := Nat.cast_nonneg _
        nlinarith
      linarith
  have hdiv := div_le_div_of_nonneg_right hcomb (show 0 ≤ 4 * (r : ℝ) by linarith)
  have h1e_ne : 1 + ε ≠ 0 := by linarith
  have hL_eq :
      ((1 - 2 * ε) / (4 * (1 + ε)) * ((r : ℝ) * Real.log (M : ℝ)) -
        (3 / 4 : ℝ) * (r : ℝ) * (Real.log 6 + Real.log K)) / (4 * (r : ℝ)) =
      (1 - 2 * ε) / (16 * (1 + ε)) * Real.log (M : ℝ) -
        (3 / 16 : ℝ) * (Real.log 6 + Real.log K) := by
    field_simp [hr_pos.ne', h1e_ne]; ring
  have hR_eq : 4 * (r : ℝ) * (P_vis.card : ℝ) / (4 * (r : ℝ)) = (P_vis.card : ℝ) := by
    field_simp [hr_pos.ne']
  rw [hL_eq, hR_eq] at hdiv
  exact hdiv

/-- Direct instantiation from `AbcInequality` (`AbcInequalityRationals.Statement`) at `n = 9`
(`ε = 1/10`, `K = tower 3 198`): EVERY positive odd Syracuse cycle with minimum `M` has at least
`(1 / 22) * log M - (3 / 16) * (log 6 + log (tower 3 198))` distinct visible (non-cubic) primes! -/
theorem abc_cycle_visible_primes_of_statement (hABC : AbcInequality)
    {x₀ r M : ℕ} (hx₀ : Odd x₀) (hr : 1 ≤ r)
    (hper : syracuseStep^[r] x₀ = x₀)
    (hM_pos : 1 ≤ M) (hM_le : ∀ i < r, M ≤ syracuseStep^[i] x₀) :
    let P_vis : Finset ℕ :=
      (Finset.range r).biUnion (fun i =>
        (syracuseStep^[i] x₀).primeFactors.filter (fun p => (syracuseStep^[i] x₀).factorization p % 3 ≠ 0))
    (1 / 22 : ℝ) * Real.log (M : ℝ) -
        (3 / 16 : ℝ) * (Real.log 6 + Real.log ((tower 3 198 : ℕ) : ℝ)) ≤
      (P_vis.card : ℝ) := by
  have h1K : (1 : ℝ) ≤ ((tower 3 (12 * 9 + 90) : ℕ) : ℝ) := by
    exact_mod_cast tower_pos_aux 3 (12 * 9 + 90) (by omega)
  have hraw := abc_cycle_visible_primes_ge (ε := 1 / ((9 : ℕ) + 1 : ℝ))
    (K := ((tower 3 (12 * 9 + 90) : ℕ) : ℝ)) (by norm_num) h1K
    (hABC 9) hx₀ hr hper hM_pos hM_le
  have hcoef : (1 - 2 * (1 / ((9 : ℕ) + 1 : ℝ))) / (16 * (1 + 1 / ((9 : ℕ) + 1 : ℝ))) = 1 / 22 := by
    norm_num
  have h198 : 12 * 9 + 90 = 198 := by norm_num
  rw [hcoef, h198] at hraw
  exact hraw

/-! ## Part II: General `r`-Circuit Multi-Term Identity, Vojta Base `α^(1/(r+1)) → 1⁺`, & Linear-Drift Barrier -/

/-- Partial sum of circuit rises `∑_{i ∈ [a, b)} p_i`. -/
def riseRange (y : ℕ) (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico a b, circuitRiseStep (circuitNext^[i] y)

/-- Partial sum of circuit drops `∑_{i ∈ [a, b)} ℓ_i`. -/
def dropRange (y : ℕ) (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico a b, circuitDropStep (circuitNext^[i] y)

/-- The `j`-th middle term in the `r`-circuit telescoping identity (`0 ≤ j < r`). -/
def multiCircuitTerm (y r j : ℕ) : ℕ :=
  (2 ^ circuitDropStep (circuitNext^[j] y) - 1) *
    3 ^ riseRange y (j + 1) r *
    2 ^ (riseRange y 1 (j + 1) + dropRange y 0 j)

private lemma riseRange_succ_right (y a b : ℕ) (hab : a ≤ b) :
    riseRange y a (b + 1) = riseRange y a b + circuitRiseStep (circuitNext^[b] y) := by
  unfold riseRange
  exact Finset.sum_Ico_succ_top hab _

private lemma dropRange_succ_right (y a b : ℕ) (hab : a ≤ b) :
    dropRange y a (b + 1) = dropRange y a b + circuitDropStep (circuitNext^[b] y) := by
  unfold dropRange
  exact Finset.sum_Ico_succ_top hab _

/-- **Exact `r`-Circuit Multi-Term Positive Telescoping Identity:**
For every odd `y` and every `r ≥ 1`, unrolling `r` consecutive circuits yields the exact
`(r + 2)`-term strictly positive identity:
`u_0 * 3^(P(0,r)) + ∑_{j < r} (2^(ℓ_j) - 1) * 3^(P(j+1,r)) * 2^(P(1,j+1) + L(0,j))`
`= u_r * 2^(P(1,r+1) + L(0,r))`. -/
theorem multiCircuit_telescoping_identity {y : ℕ} (hy : Odd y) (r : ℕ) (hr : 1 ≤ r) :
    circuitParam y * 3 ^ riseRange y 0 r + ∑ j ∈ Finset.range r, multiCircuitTerm y r j =
      circuitParam (circuitNext^[r] y) * 2 ^ (riseRange y 1 (r + 1) + dropRange y 0 r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      -- Base case r = 1: exact 1-circuit transition u₀ * 3^p₀ + (2^ℓ₀ - 1) = u₁ * 2^(p₁ + ℓ₀)
      simp only [Finset.sum_range_one, multiCircuitTerm, riseRange, dropRange,
        Finset.Ico_self, Finset.sum_empty, pow_zero, mul_one, zero_add]
      have hIco01 : Finset.Ico 0 1 = {0} := by decide
      have hIco12 : Finset.Ico 1 2 = {1} := by decide
      rw [hIco01, hIco12, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
          Function.iterate_zero, Function.iterate_one, id_eq]
      have hp0 := circuitRiseStep_pos hy
      obtain ⟨_, hu0, _⟩ := circuitParam_spec hy
      obtain ⟨hℓ0, hy1_odd, _, hnext0⟩ := circuitNext_spec hy
      obtain ⟨_, _, hy1_eq⟩ := circuitParam_spec hy1_odd
      have hY3 : 3 ≤ circuitParam y * 3 ^ circuitRiseStep y := le_trans (by norm_num)
        ((Nat.pow_le_pow_right (by norm_num) hp0).trans (Nat.le_mul_of_pos_left _ hu0))
      have h2ℓ : 1 ≤ 2 ^ circuitDropStep y := Nat.one_le_pow _ _ (by norm_num)
      have h1 : 2 ^ circuitDropStep y * (circuitNext y + 1) =
          circuitParam y * 3 ^ circuitRiseStep y - 1 + 2 ^ circuitDropStep y := by
        have : 2 ^ circuitDropStep y * circuitNext y = circuitParam y * 3 ^ circuitRiseStep y - 1 :=
          hnext0.symm
        nlinarith
      have h2 : circuitParam (circuitNext y) * 2 ^ (circuitRiseStep (circuitNext y) + circuitDropStep y) =
          2 ^ circuitDropStep y * (circuitNext y + 1) := by
        rw [hy1_eq, pow_add]; ring
      omega
    | succ r' =>
      set m := r' + 1
      have hm1 : 1 ≤ m := by omega
      have ih' := ih hm1
      set ym := circuitNext^[m] y
      have hym_odd : Odd ym := odd_circuitNext_iter hy m
      set pm := circuitRiseStep ym
      set um := circuitParam ym
      set ℓm := circuitDropStep ym
      set ym1 := circuitNext ym
      have hym1_eq_iter : circuitNext^[m + 1] y = ym1 := Function.iterate_succ_apply' circuitNext m y
      obtain ⟨hℓm, hym1_odd, _, hnextm⟩ := circuitNext_spec hym_odd
      obtain ⟨_, hum_pos, _⟩ := circuitParam_spec hym_odd
      obtain ⟨_, _, hym1_eq⟩ := circuitParam_spec hym1_odd
      -- Step m identity: um * 3^pm + (2^ℓm - 1) = u_{m+1} * 2^(p_{m+1} + ℓm)
      have hstep_m : um * 3 ^ pm + (2 ^ ℓm - 1) =
          circuitParam ym1 * 2 ^ (circuitRiseStep ym1 + ℓm) := by
        have hpm := circuitRiseStep_pos hym_odd
        have hYm3 : 3 ≤ um * 3 ^ pm := le_trans (by norm_num)
          ((Nat.pow_le_pow_right (by norm_num) hpm).trans (Nat.le_mul_of_pos_left _ hum_pos))
        have h2ℓ : 1 ≤ 2 ^ ℓm := Nat.one_le_pow _ _ (by norm_num)
        have h1 : 2 ^ ℓm * (ym1 + 1) = um * 3 ^ pm - 1 + 2 ^ ℓm := by
          have : 2 ^ ℓm * ym1 = um * 3 ^ pm - 1 := hnextm.symm; nlinarith
        have h2 : circuitParam ym1 * 2 ^ (circuitRiseStep ym1 + ℓm) = 2 ^ ℓm * (ym1 + 1) := by
          rw [hym1_eq, pow_add]; ring
        omega
      -- Multiply ih' by 3^pm and add (2^ℓm - 1) * 2^(P(1, m+1) + L(0, m))
      have hsum_split :
          ∑ j ∈ Finset.range (m + 1), multiCircuitTerm y (m + 1) j =
          (∑ j ∈ Finset.range m, multiCircuitTerm y m j) * 3 ^ pm +
            (2 ^ ℓm - 1) * 2 ^ (riseRange y 1 (m + 1) + dropRange y 0 m) := by
        rw [Finset.sum_range_succ, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hj_lt : j < m := Finset.mem_range.mp hj
          unfold multiCircuitTerm
          rw [riseRange_succ_right y (j + 1) m (by omega), pow_add]
          dsimp [pm, ym]; ring
        · unfold multiCircuitTerm
          rw [show riseRange y (m + 1) (m + 1) = 0 by simp [riseRange], pow_zero, mul_one]
      rw [hsum_split, riseRange_succ_right y 0 m (by omega), pow_add, ← mul_assoc, ← add_assoc]
      change (circuitParam y * 3 ^ riseRange y 0 m * 3 ^ pm +
          (∑ j ∈ Finset.range m, multiCircuitTerm y m j) * 3 ^ pm) +
          (2 ^ ℓm - 1) * 2 ^ (riseRange y 1 (m + 1) + dropRange y 0 m) = _
      rw [← add_mul, ih', hym1_eq_iter,
          riseRange_succ_right y 1 (m + 1) (by omega),
          dropRange_succ_right y 0 m (by omega)]
      have hkey :
          um * 2 ^ (riseRange y 1 (m + 1) + dropRange y 0 m) * 3 ^ pm +
            (2 ^ ℓm - 1) * 2 ^ (riseRange y 1 (m + 1) + dropRange y 0 m) =
          (um * 3 ^ pm + (2 ^ ℓm - 1)) * 2 ^ (riseRange y 1 (m + 1) + dropRange y 0 m) := by ring
      rw [hkey, hstep_m, hym1_eq_iter]
      dsimp [ℓm, ym, ym1]
      rw [mul_assoc, ← pow_add]
      congr 2
      ring

/-- **Conditional `(r + 2)`-Term Vojta Base Collapse (`H_{r+1} ≤ (α + O_r(ε)) H_0 + C`):**
Whenever the `(r + 2)`-term radical inequality holds for the exact positive `r`-circuit tuple
(as predicted by `VojtaConjecture.lean` on `ℙ^r \ Z_r(ε)`), all `2r` prime powers cancel from the
radical, collapsing the `(r + 1)`-run rise sum to `(1 + O_r(ε)) H_0 + C` and hence the per-circuit
growth base to `α^(1/(r + 1)) + ε → 1⁺`. -/
theorem vojta_multiCircuit_height_collapse {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) {y r : ℕ}
    (hy : Odd y) (hr : 1 ≤ r)
    (hVojta :
      ((circuitParam (circuitNext^[r] y) : ℝ) *
          (2 : ℝ) ^ (riseRange y 1 (r + 1) + dropRange y 0 r)) ≤
        K * (6 * (circuitParam y : ℝ) * (circuitParam (circuitNext^[r] y) : ℝ) *
          ∏ j ∈ Finset.range r, (2 : ℝ) ^ circuitDropStep (circuitNext^[j] y)) ^ (1 + ε)) :
    let H₀ := Real.logb 2 ((y : ℝ) + 1)
    let Hr := Real.logb 2 ((circuitNext^[r] y : ℝ) + 1)
    let C := Real.logb 2 K + (1 + ε) * Real.logb 2 6
    (riseRange y 0 (r + 1) : ℝ) ≤
      (1 + ε) * H₀ + ε * (Hr + (dropRange y 0 r : ℝ) + (riseRange y 1 r : ℝ)) + C := by
  intro H₀ Hr C
  have hK_pos : 0 < K := by linarith
  obtain ⟨_, hu0_pos, hy0_eq⟩ := circuitParam_spec hy
  have hyr_odd : Odd (circuitNext^[r] y) := odd_circuitNext_iter hy r
  obtain ⟨_, hur_pos, hyr_eq⟩ := circuitParam_spec hyr_odd
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hVojta
  have hprod_pos : 0 < ∏ j ∈ Finset.range r, (2 : ℝ) ^ circuitDropStep (circuitNext^[j] y) :=
    Finset.prod_pos (fun j _ => by positivity)
  have hprod_eq : ∏ j ∈ Finset.range r, (2 : ℝ) ^ circuitDropStep (circuitNext^[j] y) =
      (2 : ℝ) ^ dropRange y 0 r := by
    unfold dropRange
    rw [Nat.Ico_zero_eq_range, Finset.prod_pow_eq_pow_sum]
  rw [hprod_eq] at hlog
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul hK_pos.ne' (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  -- Expand H₀ = p₀ + log₂ u₀ and Hr = p_r + log₂ u_r
  have hH₀_eq : H₀ = (circuitRiseStep y : ℝ) + Real.logb 2 (circuitParam y : ℝ) := by
    have hyr : (y : ℝ) + 1 = (circuitParam y : ℝ) * (2 : ℝ) ^ circuitRiseStep y := by exact_mod_cast hy0_eq
    dsimp [H₀]; rw [hyr, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
  have hHr_eq : Hr = (circuitRiseStep (circuitNext^[r] y) : ℝ) +
      Real.logb 2 (circuitParam (circuitNext^[r] y) : ℝ) := by
    have hyr : (circuitNext^[r] y : ℝ) + 1 =
        (circuitParam (circuitNext^[r] y) : ℝ) * (2 : ℝ) ^ circuitRiseStep (circuitNext^[r] y) := by
      exact_mod_cast hyr_eq
    dsimp [Hr]; rw [hyr, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
  have hR0_split : riseRange y 0 (r + 1) = circuitRiseStep y + riseRange y 1 (r + 1) := by
    unfold riseRange
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r + 1), Function.iterate_zero, id_eq]
  have hR1_split : riseRange y 1 (r + 1) = riseRange y 1 r + circuitRiseStep (circuitNext^[r] y) :=
    riseRange_succ_right y 1 r hr
  have hR0_cast : (riseRange y 0 (r + 1) : ℝ) = (circuitRiseStep y : ℝ) + (riseRange y 1 (r + 1) : ℝ) := by
    exact_mod_cast hR0_split
  have hR1_cast : (riseRange y 1 (r + 1) : ℝ) =
      (riseRange y 1 r : ℝ) + (circuitRiseStep (circuitNext^[r] y) : ℝ) := by
    exact_mod_cast hR1_split
  have hp0_nn : (0 : ℝ) ≤ circuitRiseStep y := Nat.cast_nonneg _
  have hR1r_nn : (0 : ℝ) ≤ riseRange y 1 r := Nat.cast_nonneg _
  have hpr_nn : (0 : ℝ) ≤ circuitRiseStep (circuitNext^[r] y) := Nat.cast_nonneg _
  have hlu0_nn : 0 ≤ Real.logb 2 (circuitParam y : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hu0_pos)
  have hlur_nn : 0 ≤ Real.logb 2 (circuitParam (circuitNext^[r] y) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hur_pos)
  push_cast at hlog
  dsimp [C]
  nlinarith

/-- **Linear-Log-Height Survival Control (Why Finite-`r` Vojta/ABC Cannot Cross Base `1`):**
For ANY fixed circuit horizon `r ≥ 1`, ANY slope `β > 1`, and ANY linear drift `c > 0`
(such as `5x + 1`'s typical divergent drift `c ≈ 0.644`), the diverging sequence `H j = H₀ + c * j`
satisfies `H (j + r) ≤ β * H j + r * c` for EVERY `j : ℕ` (with `H j → ∞` and `H j^(1/j) → 1`).
Thus no fixed-`r` bound of the form `H_{j+r} ≤ β H_j + C_r` can exclude linear log-height escape. -/
theorem linear_logHeight_growth_survives_all_finite_r {H₀ c β : ℝ}
    (hH₀ : 0 ≤ H₀) (hc : 0 < c) (hβ : 1 ≤ β) (r : ℕ) :
    let H : ℕ → ℝ := fun j => H₀ + c * (j : ℝ)
    (∀ j, H (j + r) ≤ β * H j + (r : ℝ) * c) ∧
    (∀ M : ℝ, ∃ j : ℕ, M < H j) := by
  intro H
  constructor
  · intro j
    dsimp [H]
    push_cast
    have hHj_nn : 0 ≤ H₀ + c * (j : ℝ) := by positivity
    nlinarith
  · intro M
    obtain ⟨j, hj⟩ := exists_nat_gt ((M - H₀) / c)
    refine ⟨j, ?_⟩
    dsimp [H]
    have hmul := (div_lt_iff₀ hc).mp hj
    linarith

end Langlands.AbcCycleCubeAndVojta
