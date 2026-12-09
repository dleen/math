import Langlands.TwoSidedCycleSieve
import Langlands.FareyOpenDescent12
import Langlands.ParadoxicalSegments

/-!
# Paper 12 Completion: Full `R ≥ 64` Cycle Sieve and Exact Paradoxical Bound `C_m`

Closes the two remaining written-extension items in Paper 12
(`12-effective-collatz-run-bounds`):

1. **Theorem `thm:sieve`(1) for ALL `R ≥ 64` and `4 ≤ q ≤ R / 16`:**
   - `excluded_schedule_totals_all`
   - `excluded_schedule_exists_pos_rat_cycle_all`
   - `excluded_schedule_no_pos_cycle_all`
   covering:
   - `64 ≤ R < 208` (`q ≤ 12`) via `FareyOpenDescent12.open_circuit_strict_descent_le_twelve`,
   - `208 ≤ R < 4815` via the unimodular Farey bracket `1054 / 665 < log₂ 3 < 11025 / 6956`
     (exact reciprocal-gap ceiling `1708`, `300 * 1708 = 512400 < 2^41 ≤ 2^(R / 5)`),
   - `4815 ≤ R` via `TwoSidedCycleSieve.excluded_schedule_no_pos_cycle`.

2. **Theorem `thm:paradoxical-low`(1) exact written bound `C_m = ⌈10000 A_m (m + 1)^2⌉`:**
   - `paradoxical_effective_finiteness_exact`: proves unconditionally (from in-tree Rhin
     `2^820 R^10`, zero external Laurent import) that every paradoxical pair `(N, K)` with
     `m = oddRunCount N K ≥ 2` satisfies `m ≤ R < C_m`, `K < 2 * R`, and
     `N < 2 ^ (2 * K) < 2 ^ (4 * C_m)`.
-/

namespace Langlands.Paper12Completion

open Function Finset
open Langlands.TwoSidedCycleSieve
open Langlands.OpenCircuitDescent
open Langlands.FareyOpenDescent
open Langlands.FareyOpenDescent12
open Langlands.ParadoxicalSegments

/-! ## Part 1: Full `R ≥ 64` Single-Schedule Cycle Sieve -/

private theorem clock_lt_all (R : ℕ) : 3 ^ R < 2 ^ excludedClock R :=
  Nat.lt_size_self _

private theorem pow_split_le_all (R q : ℕ) (hq : 2 * q ≤ R) : 2 ^ (R + q) ≤ 3 ^ R := by
  have h₁ : R + q = R - 2 * q + 3 * q := by omega
  have h₂ : R = R - 2 * q + 2 * q := by omega
  calc
    2 ^ (R + q) = 2 ^ (R - 2 * q) * 8 ^ q := by rw [h₁, pow_add, pow_mul]; rfl
    _ ≤ 3 ^ (R - 2 * q) * 9 ^ q :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = 3 ^ R := by
      conv_rhs => rw [h₂, pow_add, pow_mul]
      rfl

private theorem clock_gt_all (R q : ℕ) (hq : 2 * q ≤ R) : R + q < excludedClock R :=
  Nat.lt_size.mpr (pow_split_le_all R q hq)

private theorem clock_pow_lt_all (R : ℕ) (hR : 1 ≤ R) : 2 ^ excludedClock R < 2 * 3 ^ R := by
  have hK := clock_gt_all R 0 (by omega)
  have hpow : 2 ^ (excludedClock R - 1) ≤ 3 ^ R :=
    Nat.lt_size.mp (show excludedClock R - 1 < excludedClock R by omega)
  have hneq : 2 ^ (excludedClock R - 1) ≠ 3 ^ R := by
    intro h
    have hm := congrArg (· % 2) h
    change 2 ^ (excludedClock R - 1) % 2 = 3 ^ R % 2 at hm
    rw [Nat.pow_mod, Nat.pow_mod 3] at hm
    simp [zero_pow (by omega : excludedClock R - 1 ≠ 0)] at hm
  have hlt := lt_of_le_of_ne hpow hneq
  rw [show excludedClock R = (excludedClock R - 1) + 1 by omega, pow_succ]
  omega

private theorem schedule_last_all {R q : ℕ} (hq : 4 ≤ q) :
    excludedSchedule R q (q - 1) = ⟨R / 2, excludedClock R - R - q⟩ := by
  simp [excludedSchedule, show q - 1 ≠ 0 by omega, show q - 1 ≠ 1 by omega,
    show ¬ q - 1 + 2 < q by omega, show ¬ q - 1 + 1 < q by omega]

private theorem schedule_penultimate_all {R q : ℕ} (hq : 4 ≤ q) :
    excludedSchedule R q (q - 2) = ⟨R + 1 - 2 * q - R / 2, 2⟩ := by
  simp [excludedSchedule, show q - 2 ≠ 0 by omega, show q - 2 ≠ 1 by omega,
    show ¬ q - 2 + 2 < q by omega, show q - 2 + 1 < q by omega]

private theorem schedule_sum_all {R q : ℕ} (hq : 4 ≤ q) (f : Run → ℕ) :
    (∑ i ∈ range q, f (excludedSchedule R q i)) =
      f ⟨4, 1⟩ + f ⟨3, 1⟩ + (q - 4) * f ⟨2, 1⟩ +
        f ⟨R + 1 - 2 * q - R / 2, 2⟩ + f ⟨R / 2, excludedClock R - R - q⟩ := by
  have hBody : (∑ i ∈ range (q - 4), f (excludedSchedule R q (i + 1 + 1))) =
      (q - 4) * f ⟨2, 1⟩ := by
    calc
      _ = ∑ _i ∈ range (q - 4), f ⟨2, 1⟩ := by
        apply sum_congr rfl
        intro i hi
        have h := mem_range.mp hi
        simp [excludedSchedule, show i + 1 + 1 + 2 < q by omega]
      _ = _ := by simp
  let g := fun i => f (excludedSchedule R q i)
  have hSplit (n : ℕ) (hn : 1 ≤ n) :
      (∑ i ∈ range n, g i) = (∑ i ∈ range (n - 1), g i) + g (n - 1) := by
    simpa only [show n - 1 + 1 = n by omega] using sum_range_succ g (n - 1)
  calc
    _ = (∑ i ∈ range (q - 2), g i) + g (q - 2) + g (q - 1) := by
      rw [hSplit q (by omega), hSplit (q - 1) (by omega),
        show q - 1 - 1 = q - 2 by omega]
    _ = _ := by
      dsimp only [g]
      rw [schedule_penultimate_all hq, schedule_last_all hq]
      rw [show q - 2 = (q - 4) + 1 + 1 by omega, sum_range_succ', sum_range_succ']
      rw [hBody]
      simp [excludedSchedule, add_comm, add_left_comm, add_assoc]

/-- The odd and shortcut totals are `R` and `bitLength (3^R)` for every `R ≥ 64`, `4 ≤ q ≤ R / 16`. -/
theorem excluded_schedule_totals_all {R q : ℕ} (hR : 64 ≤ R) (hq : 4 ≤ q)
    (hqR : q ≤ R / 16) :
    oddTotal (excludedSchedule R q) q = R ∧
      stepTotal (excludedSchedule R q) q = excludedClock R := by
  have hK := clock_gt_all R q (by omega)
  unfold oddTotal stepTotal
  constructor
  · rw [schedule_sum_all hq Run.a]
    dsimp
    omega
  · rw [schedule_sum_all hq (fun r => r.a + r.b)]
    dsimp
    omega

private theorem excluded_b_pos_all {R q i : ℕ} (hqR : q ≤ R / 16) :
    0 < (excludedSchedule R q i).b := by
  have hK := clock_gt_all R q (by omega)
  unfold excludedSchedule
  split_ifs <;> dsimp <;> omega

private theorem slope_pos_all (r : Run) : 0 < runSlope r := by
  unfold runSlope; positivity

private theorem correction_bounds_all (r : Run) (hb : 0 < r.b) :
    1 / 2 ≤ runCorrection r ∧ runCorrection r < 1 := by
  have h : (2 : ℚ) ≤ 2 ^ r.b := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show 1 ≤ r.b by omega))
  unfold runCorrection
  constructor
  · have h' := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h
    linarith
  · have h' : (0 : ℚ) < 1 / 2 ^ r.b := by positivity
    linarith

private theorem slope_gt_one_all {r : Run} (ha : 4 ≤ r.a) (hb : r.b ≤ 2) :
    1 < runSlope r := by
  have h₁ : (3 / 2 : ℚ) ^ 4 ≤ (3 / 2 : ℚ) ^ r.a :=
    pow_le_pow_right₀ (by norm_num) ha
  have h₂ : (2 : ℚ) ^ r.b ≤ (2 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) hb
  rw [runSlope, pow_add, ← div_div, ← div_pow]
  apply (lt_div_iff₀ (by positivity)).2
  norm_num at h₁ h₂ ⊢
  linarith

private theorem excluded_expands_all {R q i : ℕ} (hR : 64 ≤ R) (hqR : q ≤ R / 16)
    (hi : i + 1 < q) : 1 < runSlope (excludedSchedule R q i) := by
  unfold excludedSchedule
  split_ifs
  · norm_num [runSlope]
  · norm_num [runSlope]
  · norm_num [runSlope]
  · exact slope_gt_one_all (by dsimp; omega) le_rfl

private theorem orbit_affine_all (s : ℕ → Run) (v : ℚ) (n : ℕ) :
    runOrbit s v n = (∏ i ∈ range n, runSlope (s i)) * v + runOrbit s 0 n := by
  induction n with
  | zero => simp [runOrbit]
  | succ n ih =>
    simp only [runOrbit, ih, prod_range_succ]
    ring

private theorem orbit_nonneg_all {s : ℕ → Run} {v : ℚ} (hv : 0 ≤ v)
    (hb : ∀ i, 0 < (s i).b) (n : ℕ) : 0 ≤ runOrbit s v n := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [runOrbit]
    have hc := (correction_bounds_all (s n) (hb n)).1
    have hh := mul_nonneg (slope_pos_all (s n)).le ih
    linarith

private theorem slope_product_all (s : ℕ → Run) (q : ℕ) :
    (∏ i ∈ range q, runSlope (s i)) = 3 ^ oddTotal s q / 2 ^ stepTotal s q := by
  induction q with
  | zero => simp [oddTotal, stepTotal]
  | succ q ih =>
    simp only [oddTotal, stepTotal, prod_range_succ, sum_range_succ] at ih ⊢
    rw [ih, runSlope, div_mul_div_comm, ← pow_add, ← pow_add]

private theorem excluded_min_all {R q : ℕ} {v : ℕ → ℚ} (hR : 64 ≤ R)
    (hqR : q ≤ R / 16) (hv : 0 < v 0)
    (hRun : ∀ i, i < q → v (i + 1) =
      runSlope (excludedSchedule R q i) * v i + runCorrection (excludedSchedule R q i)) :
    ∀ j, 0 < j → j < q → v 0 < v j := by
  intro j
  induction j with
  | zero => omega
  | succ i ih =>
    intro _ hi
    have hle : v 0 ≤ v i := by
      by_cases h : i = 0
      · simp [h]
      · exact (ih (by omega) (by omega)).le
    have hpos := hv.trans_le hle
    have hr := hRun i (by omega)
    have hm := mul_lt_mul_of_pos_right (excluded_expands_all hR hqR hi) hpos
    have hc := (correction_bounds_all _ (excluded_b_pos_all (i := i) hqR)).1
    have hl : v i < v (i + 1) := by linarith
    exact hle.trans_lt hl

private theorem excluded_gap_all {R q : ℕ} (hR : 64 ≤ R) (hq : 4 ≤ q)
    (hqR : q ≤ R / 16) :
    0 < cycleGap (excludedSchedule R q) q ∧ cycleGap (excludedSchedule R q) q < 1 / 2 := by
  obtain ⟨hOdd, hStep⟩ := excluded_schedule_totals_all hR hq hqR
  rw [cycleGap, hOdd, hStep]
  have hUpper : (3 : ℚ) ^ R < 2 ^ excludedClock R := by exact_mod_cast clock_lt_all R
  have hLower : (2 : ℚ) ^ excludedClock R < 2 * 3 ^ R := by
    exact_mod_cast clock_pow_lt_all R (by omega)
  constructor
  · exact sub_pos.mpr ((div_lt_one (by positivity)).2 hUpper)
  · have h := (lt_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ excludedClock R)).2
      (show (1 / 2 : ℚ) * 2 ^ excludedClock R < 3 ^ R by linarith)
    linarith

/-- Unique positive rational closing start for every `R ≥ 64` and `4 ≤ q ≤ R / 16`. -/
theorem excluded_schedule_exists_pos_rat_cycle_all {R q : ℕ} (hR : 64 ≤ R)
    (hq : 4 ≤ q) (hqR : q ≤ R / 16) :
    ∃! v : ℚ, runOrbit (excludedSchedule R q) v q = v ∧ 1 < v ∧
      ∀ i, 0 < i → i < q → v < runOrbit (excludedSchedule R q) v i := by
  let s := excludedSchedule R q
  let d := cycleGap s q
  let C := runOrbit s 0 q
  obtain ⟨hd₀, hd₁⟩ := excluded_gap_all hR hq hqR
  change 0 < d at hd₀
  change d < 1 / 2 at hd₁
  have hconst : 1 / 2 ≤ C := by
    change 1 / 2 ≤ runOrbit s 0 q
    conv_rhs => rw [show q = (q - 1) + 1 by omega, runOrbit]
    have hp := orbit_nonneg_all (s := s) (v := 0) le_rfl (fun _ => excluded_b_pos_all hqR) (q - 1)
    have hm := mul_nonneg (slope_pos_all (s (q - 1))).le hp
    have hc := (correction_bounds_all (s (q - 1)) (excluded_b_pos_all hqR)).1
    linarith
  have hLap (v : ℚ) : runOrbit s v q = (1 - d) * v + C := by
    rw [orbit_affine_all, slope_product_all]
    simp [d, cycleGap, C]
  have hfix (v : ℚ) : runOrbit s v q = v ↔ v = C / d := by
    rw [hLap, eq_div_iff hd₀.ne']
    constructor <;> intro h <;> linarith
  have hv : 1 < C / d := (lt_div_iff₀ hd₀).2 (by linarith)
  refine ⟨C / d, ⟨(hfix _).2 rfl, hv, ?_⟩, fun w hw => (hfix w).1 hw.1⟩
  exact excluded_min_all hR hqR (lt_trans (by norm_num) hv)
    (v := runOrbit s (C / d)) (fun _ _ => rfl)

private theorem incoming_exponential_all {R q : ℕ} (hR : 64 ≤ R) (hq : 4 ≤ q)
    (hqR : q ≤ R / 16) :
    (2 : ℚ) ^ (R / 5) < 3 ^ (R / 2) / 2 ^ (excludedClock R - R - q) := by
  let u := R / 10
  let s := R % 10
  let t := R / 5
  let k := R / 2
  let b := excludedClock R - R - q
  have hR' : 10 * u + s = R := Nat.div_add_mod R 10
  have hs_lt : s < 10 := Nat.mod_lt R (by decide)
  have hK := clock_gt_all R q (by omega)
  have ht : t = 2 * u + s / 5 := by dsimp [t, u, s]; omega
  have hk : R - k = 5 * u + (s + 1) / 2 := by dsimp [k, u, s]; omega
  have hSmall : (2 : ℚ) ^ (s / 5) * 3 ^ ((s + 1) / 2) ≤ 2 ^ (s + 2) := by
    interval_cases s <;> norm_num
  have hBlock : (3 : ℚ) ^ (5 * u) ≤ 2 ^ (8 * u) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hExp : (2 : ℚ) ^ t * 3 ^ (R - k) ≤ 2 ^ (R + 2) := calc
    2 ^ t * 3 ^ (R - k) = (2 ^ (2 * u) * 3 ^ (5 * u)) * (2 ^ (s / 5) * 3 ^ ((s + 1) / 2)) := by
      rw [ht, hk, pow_add, pow_add]; ring
    _ ≤ (2 ^ (2 * u) * 2 ^ (8 * u)) * 2 ^ (s + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hBlock (by positivity)) hSmall
        (by positivity) (by positivity)
    _ = 2 ^ (R + 2) := by
      rw [← pow_add, ← pow_add, show 2 * u + 8 * u + (s + 2) = R + 2 by omega]
  have h2 : (2 : ℚ) * (2 ^ t * 3 ^ (R - k)) < 2 ^ (R + q) := calc
    (2 : ℚ) * (2 ^ t * 3 ^ (R - k)) ≤ 2 * 2 ^ (R + 2) :=
      mul_le_mul_of_nonneg_left hExp (by norm_num)
    _ = 2 ^ (R + 3) := (pow_succ' (2 : ℚ) (R + 2)).symm
    _ < 2 ^ (R + q) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hUpper : (2 : ℚ) ^ excludedClock R < 2 * 3 ^ R := by
    exact_mod_cast clock_pow_lt_all R (by omega)
  have hClock : b + (R + q) = excludedClock R := by dsimp [b]; omega
  change (2 : ℚ) ^ t < 3 ^ k / 2 ^ b
  apply (lt_div_iff₀ (by positivity)).mpr
  refine lt_of_mul_lt_mul_right ?_ (show (0 : ℚ) ≤ 2 ^ (R + q) by positivity)
  calc
    2 ^ t * 2 ^ b * 2 ^ (R + q) = 2 ^ t * 2 ^ excludedClock R := by
      rw [mul_assoc, ← pow_add, hClock]
    _ < 2 ^ t * (2 * 3 ^ R) := mul_lt_mul_of_pos_left hUpper (by positivity)
    _ = (2 * (2 ^ t * 3 ^ (R - k))) * 3 ^ k := by
      rw [mul_assoc (2 : ℚ), mul_assoc (2 ^ t), ← pow_add,
        show R - k + k = R by dsimp [k]; omega]
      ring
    _ < 3 ^ k * 2 ^ (R + q) := by
      rw [mul_comm (3 ^ k)]
      exact mul_lt_mul_of_pos_right h2 (by positivity)

private theorem blocks_pos {x y : ℤ} {r : Run} (hr : RealizesRun 1 r x y) :
    (2 : ℤ) ^ r.a * ((TwoSidedCycleSieve.shortcut 1)^[r.a] x + 1) = 3 ^ r.a * (x + 1) ∧
      (2 : ℤ) ^ r.b * y = (TwoSidedCycleSieve.shortcut 1)^[r.a] x := by
  have ho (n : ℕ) (hn : n ≤ r.a) :
      (2 : ℤ) ^ n * ((TwoSidedCycleSieve.shortcut 1)^[n] x + 1) = 3 ^ n * (x + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hna : n < r.a := by omega
      have hp := hr.2.2.1 ⟨n, by omega⟩
      change ((TwoSidedCycleSieve.shortcut 1)^[n] x) % 2 = (if n < r.a then 1 else 0) at hp
      simp only [hna, ↓reduceIte] at hp
      rw [Function.iterate_succ_apply', pow_succ, pow_succ]
      have hstep : 2 * (TwoSidedCycleSieve.shortcut 1 ((TwoSidedCycleSieve.shortcut 1)^[n] x) + 1) =
          3 * ((TwoSidedCycleSieve.shortcut 1)^[n] x + 1) := by
        let z := (TwoSidedCycleSieve.shortcut 1)^[n] x
        change 2 * (TwoSidedCycleSieve.shortcut 1 z + 1) = 3 * (z + 1)
        change z % 2 = 1 at hp
        unfold TwoSidedCycleSieve.shortcut
        simp only [show z % 2 ≠ 0 by rw [hp]; decide, ↓reduceIte]
        have hmod : (3 * z + 1) % 2 = 0 := by
          rw [Int.add_emod, Int.mul_emod, hp]; decide
        have he := Int.mul_ediv_cancel_of_emod_eq_zero hmod
        omega
      calc
        _ = 2 ^ n * (2 * (TwoSidedCycleSieve.shortcut 1 ((TwoSidedCycleSieve.shortcut 1)^[n] x) + 1)) := by ring
        _ = 3 * (2 ^ n * ((TwoSidedCycleSieve.shortcut 1)^[n] x + 1)) := by rw [hstep]; ring
        _ = _ := by rw [ih (by omega)]; ring
  have he (n : ℕ) (hn : n ≤ r.b) :
      (2 : ℤ) ^ n * (TwoSidedCycleSieve.shortcut 1)^[r.a + n] x =
        (TwoSidedCycleSieve.shortcut 1)^[r.a] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp := hr.2.2.1 ⟨r.a + n, by omega⟩
      change ((TwoSidedCycleSieve.shortcut 1)^[r.a + n] x) % 2 = (if r.a + n < r.a then 1 else 0) at hp
      simp only [show ¬ (r.a + n < r.a) by omega, ↓reduceIte] at hp
      have hstep : 2 * TwoSidedCycleSieve.shortcut 1 ((TwoSidedCycleSieve.shortcut 1)^[r.a + n] x) =
          (TwoSidedCycleSieve.shortcut 1)^[r.a + n] x := by
        simp only [TwoSidedCycleSieve.shortcut, hp, ↓reduceIte]; omega
      change (2 : ℤ) ^ n.succ * (TwoSidedCycleSieve.shortcut 1)^[r.a + n.succ] x = _
      rw [Nat.add_succ, Function.iterate_succ_apply', pow_succ, mul_assoc, hstep]
      exact ih (by omega)
  exact ⟨ho _ le_rfl, hr.2.2.2.1 ▸ he _ le_rfl⟩

private theorem integer_run_affine_all {r : Run} {x y : ℤ} (hr : RealizesRun 1 r x y) :
    (y : ℚ) + 1 = runSlope r * ((x : ℚ) + 1) + runCorrection r := by
  obtain ⟨ho, he⟩ := blocks_pos hr
  rw [← he] at ho
  have h : (2 : ℚ) ^ r.a * (2 ^ r.b * (y : ℚ) + 1) = 3 ^ r.a * ((x : ℚ) + 1) := by
    exact_mod_cast ho
  have h2a : (2 : ℚ) ^ r.a ≠ 0 := by positivity
  have h2b : (2 : ℚ) ^ r.b ≠ 0 := by positivity
  rw [runSlope, runCorrection, pow_add]
  field_simp
  linear_combination h

private theorem padicValNat_two_mul_pow {u k : ℕ} (hu : Odd u) :
    padicValNat 2 (u * 2 ^ k) = k := by
  have hu_pos : 0 < u := by rcases hu with ⟨t, rfl⟩; omega
  have hne : u * 2 ^ k ≠ 0 := by positivity
  have h1 : 2 ^ k ∣ u * 2 ^ k := dvd_mul_left _ _
  have h2 : ¬ 2 ^ (k + 1) ∣ u * 2 ^ k := by
    rintro ⟨c, hc⟩
    rw [pow_succ, mul_assoc] at hc
    have hmul : 2 ^ k * (2 * c) = 2 ^ k * u := by linarith
    have hu2 : 2 * c = u := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    rcases hu with ⟨t, ht⟩
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : k ≤ padicValNat 2 (u * 2 ^ k) := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hne).mp h1
  have hlt : padicValNat 2 (u * 2 ^ k) < k + 1 := by
    by_contra hge
    push Not at hge
    rw [Nat.padicValNat_def] at hge
    exact h2 ((multiplicity_dvd_iff_le hne).mpr hge)
  omega

/-- Bridge from `RealizesRun 1 r x y` to `OpenCircuitDescent.circuitNext`. -/
private theorem realizesRun_to_circuit {r : Run} {x y : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hr : RealizesRun 1 r x y) :
    Odd x.toNat ∧
      circuitRiseStep x.toNat = r.a ∧
      circuitDropStep x.toNat = r.b ∧
      circuitNext x.toNat = y.toNat := by
  have hx_eq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
  have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy.le
  obtain ⟨u, hu, huOdd, huPos⟩ := signed_run_cofactor (Or.inl rfl) hx hr
  have hu_eq : (u.toNat : ℤ) = u := Int.toNat_of_nonneg huPos.le
  have hOdd_uNat : Odd u.toNat := by
    rcases huOdd with ⟨k, hk⟩
    refine ⟨k.toNat, ?_⟩
    have hk0 : 0 ≤ k := by omega
    have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
    omega
  have hNat_a : x.toNat + 1 = u.toNat * 2 ^ r.a := by
    have hZ : ((x.toNat + 1 : ℕ) : ℤ) = ((u.toNat * 2 ^ r.a : ℕ) : ℤ) := by
      push_cast; rw [hx_eq, hu_eq]; linarith
    exact_mod_cast hZ
  have hx_odd : Odd x.toNat := by
    have h0 := hr.2.2.1 ⟨0, by have := hr.1; omega⟩
    simp only [Function.iterate_zero, id_eq, hr.1, ↓reduceIte] at h0
    rw [Nat.odd_iff]
    omega
  have hRise : circuitRiseStep x.toNat = r.a := by
    unfold circuitRiseStep
    rw [hNat_a]
    exact padicValNat_two_mul_pow hOdd_uNat
  have hParam : circuitParam x.toNat = u.toNat := by
    unfold circuitParam
    rw [hRise, hNat_a]
    exact Nat.mul_div_cancel u.toNat (by positivity)
  obtain ⟨ho, he⟩ := blocks_pos hr
  rw [hu, ← he, ← mul_left_comm] at ho
  have hJoinZ : (2 : ℤ) ^ r.b * y + 1 = 3 ^ r.a * u :=
    mul_left_cancel₀ (show (2 : ℤ) ^ r.a ≠ 0 by positivity) ho
  have hJoinNat : u.toNat * 3 ^ r.a - 1 = y.toNat * 2 ^ r.b := by
    have hZ : ((y.toNat * 2 ^ r.b + 1 : ℕ) : ℤ) = ((u.toNat * 3 ^ r.a : ℕ) : ℤ) := by
      push_cast; rw [hy_eq, hu_eq]; linarith
    have hN : y.toNat * 2 ^ r.b + 1 = u.toNat * 3 ^ r.a := by exact_mod_cast hZ
    omega
  have hy_odd : Odd y.toNat := by
    have hmod := hr.2.2.2.2
    rw [Nat.odd_iff]
    omega
  have hDrop : circuitDropStep x.toNat = r.b := by
    unfold circuitDropStep
    rw [hParam, hRise, hJoinNat]
    exact padicValNat_two_mul_pow hy_odd
  have hNext : circuitNext x.toNat = y.toNat := by
    unfold circuitNext
    rw [hParam, hRise, hDrop, hJoinNat]
    exact Nat.mul_div_cancel y.toNat (by positivity)
  exact ⟨hx_odd, hRise, hDrop, hNext⟩

set_option exponentiation.threshold 16384 in
/-- Pure-kernel Farey bracket certificate for `208 ≤ R < 4815`:
`1054 / 665 < log₂ 3 < 11025 / 6956` with reciprocal-gap ceiling `1708`. -/
private theorem farey_midrange_gap {R K : ℕ} (hR1 : 1 ≤ R) (hRlt : R < 4815)
    (hcon : 3 ^ R < 2 ^ K) :
    2 ^ K ≤ 1708 * (2 ^ K - 3 ^ R) := by
  have hL : 2 ^ 1054 < 3 ^ 665 :=
    pow2_lt_pow3_of_dyadic (fuel := 13) (p := 1054) (q := 665) (by decide) (by decide)
  have hU_pair :=
    pow3_lt_pow2_and_gap_of_dyadic (fuel := 13) (p := 11025) (q := 6956) (by decide) (by decide)
  have hU : 3 ^ 6956 < 2 ^ 11025 := hU_pair.1
  have hdyad : (2 * dyadicOne - (dyadicPow3Hi 13 6956).1) * 2 ^ 11025 ≤
      (2 * dyadicOne) * (2 ^ 11025 - 3 ^ 6956) := hU_pair.2
  have hC : 2 * dyadicOne ≤ 1708 * (2 * dyadicOne - (dyadicPow3Hi 13 6956).1) := by decide
  have hgap : (2 ^ 11025 - 3 ^ 6956) * 2 ^ K ≤ 2 ^ 11025 * (2 ^ K - 3 ^ R) :=
    farey_normalized_gap (pL := 1054) (qL := 665) (pU := 11025) (qU := 6956) (B := 4814)
      (by decide) hL hU hR1 (by omega) (by decide) hcon
  have hmul : (2 * dyadicOne * 2 ^ 11025) * 2 ^ K ≤
      (2 * dyadicOne * 2 ^ 11025) * (1708 * (2 ^ K - 3 ^ R)) := by
    calc (2 * dyadicOne * 2 ^ 11025) * 2 ^ K
        = (2 * dyadicOne) * (2 ^ 11025 * 2 ^ K) := by ring
      _ ≤ (1708 * (2 * dyadicOne - (dyadicPow3Hi 13 6956).1)) * (2 ^ 11025 * 2 ^ K) :=
          Nat.mul_le_mul_right _ hC
      _ = 1708 * ((2 * dyadicOne - (dyadicPow3Hi 13 6956).1) * 2 ^ 11025) * 2 ^ K := by ring
      _ ≤ 1708 * ((2 * dyadicOne) * (2 ^ 11025 - 3 ^ 6956)) * 2 ^ K :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1708 hdyad)
      _ = 1708 * (2 * dyadicOne) * ((2 ^ 11025 - 3 ^ 6956) * 2 ^ K) := by ring
      _ ≤ 1708 * (2 * dyadicOne) * (2 ^ 11025 * (2 ^ K - 3 ^ R)) :=
          Nat.mul_le_mul_left _ hgap
      _ = (2 * dyadicOne * 2 ^ 11025) * (1708 * (2 ^ K - 3 ^ R)) := by ring
  have hpos : 0 < 2 * dyadicOne * 2 ^ 11025 := by unfold dyadicOne; positivity
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- **Paper 12, Theorem `thm:sieve`(1) (Full Range `R ≥ 64`):**
For every `R ≥ 64` and `4 ≤ q ≤ R / 16`, the schedule `excludedSchedule R q` has NO
positive integer cycle realization. -/
theorem excluded_schedule_no_pos_cycle_all {R q : ℕ} (hR : 64 ≤ R)
    (hq : 4 ≤ q) (hqR : q ≤ R / 16) (x : ℕ → ℤ) :
    ¬ SignedCycle 1 (excludedSchedule R q) q x := by
  by_cases h4815 : 4815 ≤ R
  · exact excluded_schedule_no_pos_cycle h4815 hq hqR x
  intro h
  let s := excludedSchedule R q
  let v : ℕ → ℚ := fun i => (x i : ℚ) + 1
  have hClose : v q = v 0 := by simp [v, h.closes]
  have hRun (i : ℕ) (hi : i < q) :
      v (i + 1) = runSlope (s i) * v i + runCorrection (s i) :=
    integer_run_affine_all (h.run i hi)
  have hv0 : 0 < v 0 := by
    have hp := h.positive 0 (Nat.zero_le q)
    dsimp [v]; exact_mod_cast (show (0 : ℤ) < x 0 + 1 by omega)
  have hMin := excluded_min_all hR hqR hv0 hRun
  by_cases h208 : 208 ≤ R
  · -- Midrange `208 ≤ R < 4815`: Farey gap ceiling `1708`, `300 * 1708 = 512400 < 2^41 ≤ 2^(R/5)`.
    have hi : q - 1 < q := by omega
    have he : q - 1 + 1 = q := by omega
    have hMin' (j : ℕ) (hj : j ≤ q) : v (q - 1 + 1) ≤ v j := by
      rw [he, hClose]
      by_cases h' : j = 0 ∨ j = q
      · rcases h' with rfl | rfl
        · exact le_rfl
        · rw [hClose]
      · exact (hMin j (by omega) (by omega)).le
    have hMinInt (j : ℕ) (hj : j ≤ q) : x (q - 1 + 1) ≤ x j := by
      have hj' := hMin' j hj
      dsimp [v] at hj'
      exact_mod_cast (le_of_add_le_add_right hj')
    have hHeight : v q < (q : ℚ) / cycleGap s q := by
      simpa only [v, he] using (cycle_min_polarity_bounds h hi hMinInt).2.2
    have hLast := h.run (q - 1) hi
    rw [schedule_last_all hq, he] at hLast
    obtain ⟨u, hu, _, huPos⟩ := signed_run_cofactor (Or.inl rfl)
      (h.positive (q - 1) (by omega)) hLast
    obtain ⟨hOdd, hEven⟩ := blocks_pos hLast
    dsimp at hu hOdd hEven
    rw [hu, ← hEven, ← mul_left_comm] at hOdd
    have hJoin := mul_left_cancel₀ (show (2 : ℤ) ^ (R / 2) ≠ 0 by positivity) hOdd
    have hJoin' : (2 : ℚ) ^ (excludedClock R - R - q) * (v q - 1) + 1 =
        3 ^ (R / 2) * (u : ℚ) := by
      dsimp [v]
      rw [add_sub_cancel_right]
      exact_mod_cast hJoin
    have hLower := incoming_run_v_ge hJoin' (show (1 : ℚ) ≤ u by exact_mod_cast huPos)
    have hExp : (2 : ℚ) ^ (R / 5) < v q := by
      apply (incoming_exponential_all hR hq hqR).trans_le
      apply le_trans _ hLower
      have hDen : (0 : ℚ) < 2 ^ (excludedClock R - R - q) := by positivity
      have hDen' : (1 : ℚ) ≤ 2 ^ (excludedClock R - R - q) := one_le_pow₀ (by norm_num)
      rw [sub_div]
      have hInv := (div_le_one hDen).2 hDen'
      linarith
    -- Upper bound `(q : ℚ) / cycleGap s q ≤ 1708 * q ≤ 512400 < 2^41 ≤ 2^(R/5)`.
    obtain ⟨hOddT, hStepT⟩ := excluded_schedule_totals_all hR hq hqR
    have hd := (excluded_gap_all hR hq hqR).1
    have hFarey := farey_midrange_gap (by omega) (by omega) (clock_lt_all R)
    have hForm : (2 : ℚ) ^ excludedClock R ≤ 1708 * (2 ^ excludedClock R - 3 ^ R) := by
      have hCast := (Nat.cast_le (α := ℚ)).mpr hFarey
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (clock_lt_all R).le] at hCast
      exact hCast
    have hPow : (0 : ℚ) < 2 ^ excludedClock R := by positivity
    have hCap : (q : ℚ) / cycleGap s q ≤ 1708 * (q : ℚ) := by
      rw [cycleGap, hOddT, hStepT] at hd ⊢
      have hScale : (1 : ℚ) ≤ 1708 * (1 - 3 ^ R / 2 ^ excludedClock R) := by
        calc (1 : ℚ) = 2 ^ excludedClock R / 2 ^ excludedClock R := (div_self hPow.ne').symm
          _ ≤ 1708 * ((2 ^ excludedClock R - 3 ^ R) / 2 ^ excludedClock R) := by
            rw [← mul_div_assoc]
            exact (div_le_div_iff_of_pos_right hPow).2 hForm
          _ = _ := by rw [sub_div, div_self hPow.ne']
      apply (div_le_iff₀ hd).2
      calc (q : ℚ) = q * 1 := (mul_one _).symm
        _ ≤ q * (1708 * (1 - 3 ^ R / 2 ^ excludedClock R)) :=
            mul_le_mul_of_nonneg_left hScale (by positivity)
        _ = _ := by ring
    have hq300 : (q : ℚ) ≤ 300 := by exact_mod_cast (show q ≤ 300 by omega)
    have h2_41 : (2 : ℚ) ^ 41 ≤ (2 : ℚ) ^ (R / 5) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h512 : 1708 * (q : ℚ) < (2 : ℚ) ^ 41 := by
      have : (512400 : ℚ) < (2 : ℚ) ^ 41 := by norm_num
      linarith
    linarith
  · -- Low range `64 ≤ R < 208`: `q ≤ 12`, directly excluded by `open_circuit_strict_descent_le_twelve`.
    have hq12 : q ≤ 12 := by omega
    let n0 : ℕ := (x 0).toNat
    have hStepAll : ∀ j ≤ q, circuitNext^[j] n0 = (x j).toNat := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        exact (realizesRun_to_circuit (h.positive j (by omega)) (h.positive (j + 1) hj)
          (h.run j (by omega))).2.2.2
    have hn0_odd : Odd n0 :=
      (realizesRun_to_circuit (h.positive 0 (by omega)) (h.positive 1 (by omega))
        (h.run 0 (by omega))).1
    have hn0_gt1 : 1 < n0 := by
      have h0 := h.run 0 (by omega)
      have h0_s : excludedSchedule R q 0 = ⟨4, 1⟩ := by simp [excludedSchedule]
      rw [h0_s] at h0
      obtain ⟨u, hu, _, huPos⟩ := signed_run_cofactor (Or.inl rfl) (h.positive 0 (by omega)) h0
      dsimp at hu
      have hx0_eq : (n0 : ℤ) = x 0 := Int.toNat_of_nonneg (h.positive 0 (by omega)).le
      omega
    have hRiseEq : circuitRise n0 q = R := by
      have hsum : circuitRise n0 q = oddTotal s q := by
        unfold circuitRise oddTotal
        apply Finset.sum_congr rfl
        intro j hj
        have hjl : j < q := mem_range.mp hj
        rw [hStepAll j (by omega)]
        exact (realizesRun_to_circuit (h.positive j (by omega)) (h.positive (j + 1) (by omega))
          (h.run j hjl)).2.1
      rw [hsum, (excluded_schedule_totals_all hR hq hqR).1]
    have hClockEq : circuitClock n0 q = excludedClock R := by
      have hdrop : circuitDrop n0 q = ∑ j ∈ range q, (s j).b := by
        unfold circuitDrop
        apply Finset.sum_congr rfl
        intro j hj
        have hjl : j < q := mem_range.mp hj
        rw [hStepAll j (by omega)]
        exact (realizesRun_to_circuit (h.positive j (by omega)) (h.positive (j + 1) (by omega))
          (h.run j hjl)).2.2.1
      have hsum : circuitClock n0 q = stepTotal s q := by
        unfold circuitClock stepTotal
        rw [hRiseEq, ← (excluded_schedule_totals_all hR hq hqR).1, hdrop, oddTotal, ← sum_add_distrib]
      rw [hsum, (excluded_schedule_totals_all hR hq hqR).2]
    have hcon : 3 ^ circuitRise n0 q < 2 ^ circuitClock n0 q := by
      rw [hRiseEq, hClockEq]; exact clock_lt_all R
    obtain ⟨j, hj, hlt⟩ := open_circuit_strict_descent_le_twelve hn0_odd hn0_gt1 (by omega) hq12 hcon
    rw [Finset.mem_Icc] at hj
    rw [hStepAll j hj.2] at hlt
    have hx_le : x 0 ≤ x j := by
      by_cases hjq : j = q
      · rw [hjq, h.closes]
      · have hvm := hMin j (by omega) (by omega)
        dsimp [v] at hvm
        exact_mod_cast (le_of_lt (lt_of_add_lt_add_right hvm))
    have hnat_le : n0 ≤ (x j).toNat := by
      have h0 : (n0 : ℤ) = x 0 := Int.toNat_of_nonneg (h.positive 0 (by omega)).le
      have hj0 : ((x j).toNat : ℤ) = x j := Int.toNat_of_nonneg (h.positive j hj.2).le
      omega
    omega

/-! ## Part 2: Exact Written Bound `C_m = ⌈10000 A_m (m + 1)^2⌉` for Paradoxical Segments -/

/-- The geometric tower coefficient `A_m = ∑_{j=0}^{m-1} (8/5)^j` from Paper 12 Theorem `thm:paradoxical-low`. -/
def paradoxicalAm (m : ℕ) : ℚ := ∑ j ∈ Finset.range m, (8 / 5 : ℚ) ^ j

/-- The exact effective run ceiling `C_m = ⌈10000 A_m (m + 1)^2⌉` from Paper 12 Theorem `thm:paradoxical-low`. -/
def paradoxicalCm (m : ℕ) : ℕ := ⌈(10000 : ℚ) * paradoxicalAm m * ((m + 1 : ℕ) : ℚ) ^ 2⌉₊

private theorem paradoxicalAm_geom (n : ℕ) :
    (3 / 5 : ℚ) * paradoxicalAm n = (8 / 5 : ℚ) ^ n - 1 := by
  unfold paradoxicalAm
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private theorem paradoxicalAm_eq (m : ℕ) (hm : 1 ≤ m) :
    paradoxicalAm m = ((8 ^ m - 5 ^ m : ℕ) : ℚ) / (3 * (5 : ℚ) ^ (m - 1)) := by
  have h58 : 5 ^ m ≤ 8 ^ m := Nat.pow_le_pow_left (by decide) m
  have hgeom := paradoxicalAm_geom m
  have hnum : ((8 ^ m - 5 ^ m : ℕ) : ℚ) = (8 : ℚ) ^ m - (5 : ℚ) ^ m := by
    rw [Nat.cast_sub h58]; push_cast; rfl
  rw [hnum]
  have h5pos : (5 : ℚ) ^ (m - 1) ≠ 0 := by positivity
  have h5m : (5 : ℚ) ^ m = 5 * (5 : ℚ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  rw [div_pow, h5m] at hgeom
  field_simp at hgeom ⊢
  linarith

private theorem nat_div3_mul_three (m : ℕ) : 3 * ((8 ^ m - 5 ^ m) / 3) = 8 ^ m - 5 ^ m := by
  have hdvd : 3 ∣ 8 ^ m - 5 ^ m := by
    have h58 : 5 ^ m ≤ 8 ^ m := Nat.pow_le_pow_left (by decide) m
    have hmod : (8 ^ m - 5 ^ m) % 3 = 0 := by
      have h1 : 8 ^ m % 3 = 2 ^ m % 3 := by rw [Nat.pow_mod 8, Nat.pow_mod 2]
      have h2 : 5 ^ m % 3 = 2 ^ m % 3 := by rw [Nat.pow_mod 5, Nat.pow_mod 2]
      omega
    exact Nat.dvd_of_mod_eq_zero hmod
  exact Nat.mul_div_cancel' hdvd

private theorem pow2_gt_poly10 (t : ℕ) (ht : 400 ≤ t) : t ^ 10 < 2 ^ (t / 2) := by
  -- Prove `k < 2^(k / 20)` for all `k ≥ 200`, then raise to the 10th power.
  have hlin : ∀ k, 200 ≤ k → k < 2 ^ (k / 20) := by
    intro k hk
    -- Write `k = 20 * q + r` with `q ≥ 10`, `r < 20`. Enough to show `20 * (q + 1) ≤ 2^q` for `q ≥ 10`.
    have hq : ∀ q, 10 ≤ q → 20 * (q + 1) ≤ 2 ^ q := by
      intro q hq10
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq10
      induction d with
      | zero => decide
      | succ d ih =>
        rw [show 10 + (d + 1) = (10 + d) + 1 by omega, pow_succ]
        omega
    have hq10 : 10 ≤ k / 20 := by omega
    have h1 := hq (k / 20) hq10
    omega
  have h1 := hlin t (by omega)
  have h2 : t ^ 10 < (2 ^ (t / 20)) ^ 10 := Nat.pow_lt_pow_left h1 (by decide)
  rw [← pow_mul] at h2
  exact h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- **Paper 12, Theorem `thm:paradoxical-low`(1) (Exact Written Bound `C_m`):**
For every paradoxical pair `(N, K)` with `m = oddRunCount N K ≥ 2` and `R = oddCount N K`,
putting `A_m = ∑_{j=0}^{m-1} (8/5)^j` and `C_m = ⌈10000 A_m (m + 1)^2⌉`:
`m ≤ R < C_m`, `K < 2 * R`, and `N < 2 ^ (2 * K) < 2 ^ (4 * C_m)`.
Proved unconditionally from the in-tree Rhin bound (zero external Laurent import). -/
theorem paradoxical_effective_finiteness_exact {N K : ℕ} (hP : IsParadoxical N K)
    (hm2 : 2 ≤ oddRunCount N K) :
    let m := oddRunCount N K
    let R := oddCount N K
    let Cm := paradoxicalCm m
    m ≤ R ∧ R < Cm ∧ K < 2 * R ∧ N < 2 ^ (2 * K) ∧ 2 ^ (2 * K) < 2 ^ (4 * Cm) := by
  obtain ⟨hm1, hmR, hK2R, _⟩ := paradoxical_structure hP
  obtain ⟨t0, _, _, _, hH_lt, htower⟩ := paradoxical_rhin_height_cap hP
  set m := oddRunCount N K
  set R := oddCount N K
  set H := ParadoxicalSegments.shortcut^[t0] N
  set Cm := paradoxicalCm m
  have hR_lt_Cm : R < Cm := by
    by_contra hge
    push Not at hge
    -- From `R ≥ Cm ≥ 10000 * A_m * (m + 1)^2`, set `W = (8^m - 5^m) / 3` and `D = 5^(m - 1)`.
    -- Then `A_m = W / D`, so `D * R ≥ 10000 * W * (m + 1)^2`.
    set W : ℕ := (8 ^ m - 5 ^ m) / 3
    set D : ℕ := 5 ^ (m - 1)
    have hD_pos : 0 < D := by positivity
    have h3W : 3 * W = 8 ^ m - 5 ^ m := nat_div3_mul_three m
    have h85 : 5 ^ m + 3 ≤ 8 ^ m := by
      have : ∀ n, 1 ≤ n → 5 ^ n + 3 ≤ 8 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · norm_num
          · have := ih hk; rw [pow_succ, pow_succ]; omega
      exact this m hm1
    have hW_pos : 0 < W := by omega
    have hAm_eq : paradoxicalAm m = (W : ℚ) / (D : ℚ) := by
      rw [paradoxicalAm_eq m hm1]
      have h3WQ : (3 : ℚ) * (W : ℚ) = ((8 ^ m - 5 ^ m : ℕ) : ℚ) := by exact_mod_cast h3W
      rw [← h3WQ]
      have h3ne : (3 : ℚ) ≠ 0 := by norm_num
      have hDQ : (D : ℚ) = (5 : ℚ) ^ (m - 1) := by dsimp [D]; push_cast; rfl
      rw [hDQ]
      field_simp
    have hR_ge_Q : (10000 : ℚ) * ((W : ℚ) / (D : ℚ)) * ((m + 1 : ℕ) : ℚ) ^ 2 ≤ (R : ℚ) := by
      rw [← hAm_eq]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hge)
    have hDR_ge : 10000 * W * (m + 1) ^ 2 ≤ D * R := by
      have hmulQ : (10000 : ℚ) * (W : ℚ) * ((m + 1 : ℕ) : ℚ) ^ 2 ≤ (D : ℚ) * (R : ℚ) := by
        have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
        have := mul_le_mul_of_nonneg_left hR_ge_Q hDq.le
        field_simp at this
        linarith
      exact_mod_cast hmulQ
    -- Let `t = (D * R) / W`, so `t ≥ 10000 * (m + 1)^2` and `W * t ≤ D * R < W * (t + 1)`.
    set t : ℕ := (D * R) / W
    have ht_ge : 10000 * (m + 1) ^ 2 ≤ t := by
      rw [Nat.le_div_iff_mul_le hW_pos]
      nlinarith
    have hWt_le : W * t ≤ D * R := Nat.mul_div_le (D * R) W
    have hDR_lt : D * R < W * (t + 1) := Nat.lt_mul_div_succ (D * R) hW_pos
    -- Upper bound `R`: `W / D = (8^m - 5^m) / (3 * 5^(m-1)) < 2 * 2^m`, so `R < 2^(m + 1) * (t + 1)`.
    have hW_lt : W < 2 ^ (m + 1) * D := by
      -- `3 * W = 8^m - 5^m < 8^m ≤ 3 * 2^(m+1) * 5^(m-1)` since `8^m = 8 * 8^(m-1)` vs `6 * 2 * 10^(m-1)`.
      have hpow : 8 ^ (m - 1) ≤ 10 ^ (m - 1) := Nat.pow_le_pow_left (by decide) (m - 1)
      have h8m : 8 ^ m = 8 * 8 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have h10 : 10 ^ (m - 1) = 2 ^ (m - 1) * D := by
        dsimp [D]; rw [← mul_pow]; rfl
      have h2m : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
        have : 2 ^ (m + 1) = 2 ^ (m - 1) * 2 ^ 2 := by
          rw [← pow_add]; congr 1; omega
        omega
      have : 3 * W < 3 * (2 ^ (m + 1) * D) := by
        rw [h3W, h2m]
        have h1 : 8 ^ m ≤ 8 * (2 ^ (m - 1) * D) := by rw [h8m, ← h10]; exact Nat.mul_le_mul_left 8 hpow
        have hposD : 0 < 2 ^ (m - 1) * D := by positivity
        have hsub : 8 ^ m - 5 ^ m ≤ 8 ^ m := Nat.sub_le _ _
        have h12 : 3 * (4 * 2 ^ (m - 1) * D) = 12 * (2 ^ (m - 1) * D) := by ring
        rw [h12]
        omega
      omega
    have hR_lt_t : R < 2 ^ (m + 1) * (t + 1) := by
      have h1 : D * R < D * (2 ^ (m + 1) * (t + 1)) := by
        calc D * R < W * (t + 1) := hDR_lt
          _ ≤ (2 ^ (m + 1) * D) * (t + 1) := Nat.mul_le_mul_right _ hW_lt.le
          _ = D * (2 ^ (m + 1) * (t + 1)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    -- Since `t ≥ 90000`, `t + 1 ≤ 2 * t`, so `R < 2^(m + 2) * t`, and `m ≤ 2^m`.
    -- Hence `H + 1 < 2^m * 2^820 * (2^(m+2) * t)^10 = 2^(840 + 11 * m) * t^10`.
    have hm_le_pow : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
    have ht_90k : 90000 ≤ t := by nlinarith
    have hR_lt_2t : R < 2 ^ (m + 2) * t := by
      calc R < 2 ^ (m + 1) * (t + 1) := hR_lt_t
        _ ≤ 2 ^ (m + 1) * (2 * t) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (m + 2) * t := by rw [pow_succ]; ring
    have hH_upper : H + 1 < 2 ^ t := by
      have h1 : H + 1 < 2 ^ (840 + 11 * m) * t ^ 10 := by
        calc H + 1 < m * 2 ^ 820 * R ^ 10 := hH_lt
          _ ≤ 2 ^ m * 2 ^ 820 * (2 ^ (m + 2) * t) ^ 10 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hm_le_pow) (Nat.pow_le_pow_left hR_lt_2t.le 10)
          _ = 2 ^ (840 + 11 * m) * t ^ 10 := by
              rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, ← pow_add]
              congr 2; omega
      have h2 : t ^ 10 < 2 ^ (t / 2) := pow2_gt_poly10 t (by omega)
      have h3 : 840 + 11 * m ≤ t / 2 := by
        have h2t : 2 * (840 + 11 * m) ≤ t := by nlinarith
        omega
      calc H + 1 < 2 ^ (840 + 11 * m) * t ^ 10 := h1
        _ < 2 ^ (840 + 11 * m) * 2 ^ (t / 2) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = 2 ^ (840 + 11 * m + t / 2) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    -- Contradiction with `2^(D * R) ≤ (H + 1)^W`!
    have hpow_contra : 2 ^ (W * t) < 2 ^ (W * t) := by
      calc 2 ^ (W * t) ≤ 2 ^ (D * R) := Nat.pow_le_pow_right (by decide) hWt_le
        _ ≤ (H + 1) ^ W := htower
        _ < (2 ^ t) ^ W := Nat.pow_lt_pow_left hH_upper hW_pos.ne'
        _ = 2 ^ (W * t) := by rw [← pow_mul, mul_comm]
    exact lt_irrefl _ hpow_contra
  refine ⟨hmR, hR_lt_Cm, hK2R, paradoxical_N_lt_pow2 hP, ?_⟩
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end Langlands.Paper12Completion
