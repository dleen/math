import Langlands.AbcCircuitBounds
import Langlands.AbcCycleCubeAndVojta
import Langlands.AbcHeight1GapChain

/-!
# Existential-`K` (ineffective) `abc` wrappers for Paper 30

`Langlands.AbcCircuitBounds.AbcInequality` hard-codes the constants `tower 3 (12 n + 90)`.
Every core theorem of Paper 30 is already stated for an arbitrary `NaturalInequalityAt ε K`,
so the tower is only used by the four `…_of_statement` / `abc_no_bounded_radical_escape`
wrappers. This module replaces those by wrappers that assume only the classical statement

  `∀ ε > 0, ∃ C > 0, ∀ a b c coprime, a + b = c → c < C * rad (a b c) ^ (1 + ε)`,

which is the shape of `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`
(see `classicalAbcStatement_of_pairwise` for the exact bridge).

The last section records what the four-term (`r = 2`) circuit inequality gives. It is stated
as an explicit hypothesis: it is *not* a consequence of `ClassicalAbcStatement`, and it is not
known to hold on the exceptional curves of the four-term theorem (see `r2-avoidance.md`).
-/

namespace Langlands.AbcExistentialWrappers

open Real Finset
open Langlands.SyracuseClockExcess
open Langlands.OpenCircuitDescent
open Langlands.SubLog3ClockExcess
open Langlands.AbcCircuitBounds
open Langlands.AbcCycleCubeAndVojta
open Langlands.AbcHeight1GapChain

/-! ## Section 1: The classical statement and its bridge to `NaturalInequalityAt` -/

/-- Classical (ineffective) rational `abc`: one constant per `ε > 0`. -/
def ClassicalAbcStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) < C * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- The classical statement gives `NaturalInequalityAt ε K` for some `K ≥ 1`. -/
theorem exists_naturalInequalityAt (hABC : ClassicalAbcStatement) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ NaturalInequalityAt ε K := by
  obtain ⟨C, _, hC⟩ := hABC ε hε
  refine ⟨max C 1, le_max_right _ _, fun a b c ha hb hcop hsum => ?_⟩
  exact (hC a b c ha hb hcop hsum).le.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- The explicit tower statement implies the classical one. -/
theorem classicalAbcStatement_of_abcInequality (hABC : AbcInequality) :
    ClassicalAbcStatement := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hK0 : (0 : ℝ) ≤ ((tower 3 (12 * n + 90) : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨((tower 3 (12 * n + 90) : ℕ) : ℝ) + 1, by linarith, fun a b c ha hb hcop hsum => ?_⟩
  have hc : 0 < c := by omega
  have hR1 : (1 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) := by
    have : 0 < naturalRadical (a * b * c) := by
      unfold naturalRadical
      exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    exact_mod_cast this
  have hpow : (naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) ≤
      (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hpos : 0 < (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (by linarith) _
  calc (c : ℝ)
      ≤ ((tower 3 (12 * n + 90) : ℕ) : ℝ) *
          (naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
        hABC n a b c ha hb hcop hsum
    _ ≤ ((tower 3 (12 * n + 90) : ℕ) : ℝ) * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left hpow hK0
    _ < (((tower 3 (12 * n + 90) : ℕ) : ℝ) + 1) * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) :=
        mul_lt_mul_of_pos_right (by linarith) hpos

/-- Bridge from the exact shape of `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`
(pairwise-coprime set, `0 < c`, radical `n.primeFactors.prod id`, no sign on `K`). -/
theorem classicalAbcStatement_of_pairwise
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    ClassicalAbcStatement := by
  have hrad : ∀ m : ℕ, naturalRadical m = m.primeFactors.prod id := fun _ => rfl
  have hpair : ∀ a b c : ℕ, Nat.Coprime a b → a + b = c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    intro a b c hcop hsum
    have hac : Nat.Coprime a c := by rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcop
    have hbc : Nat.Coprime b c := by
      rw [← hsum]; exact Nat.coprime_add_self_right.mpr hcop.symm
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hcop
      | exact hcop.symm
      | exact hac
      | exact hac.symm
      | exact hbc
      | exact hbc.symm
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  have hbound : ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) < K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) := by
    intro a b c ha hb hcop hsum
    rw [hrad]
    exact hK a b c ha hb (by omega) (hpair a b c hcop hsum) hsum
  refine ⟨K, ?_, hbound⟩
  have h112 := hbound 1 1 2 one_pos one_pos (Nat.coprime_one_left 1) rfl
  by_contra hneg
  have hle : K * (naturalRadical (1 * 1 * 2) : ℝ) ^ (1 + ε) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h2 : (0 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
  linarith

private lemma alpha_lt_eight_fifths : α < (8 : ℝ) / 5 := by
  unfold α Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ hlog2 (by norm_num)]
  have hpow : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma one_le_alpha : (1 : ℝ) ≤ α := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 3)
  rw [Real.logb_self_eq_one (by norm_num)] at h
  exact h

/-! ## Section 2: Two-run circuit base `< 1.3` -/

/-- **All-start Syracuse clock excess, any `0 < ε ≤ 1/2`, existential constant.** -/
theorem abc_syracuse_clock_excess_of_classical_abc_at (hABC : ClassicalAbcStatement)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {y k : ℕ}, Odd y →
      ((k + 1 : ℕ) : ℝ) ≤
        (Real.logb 2 ((y : ℝ) + 1) + abcShift ε K) *
          ((abcBase ε ^ (syracuseGeTwoCount y k + 1) - 1) / (abcBase ε - 1)) := by
  obtain ⟨K, hK, hAt⟩ := exists_naturalInequalityAt hABC hε0
  exact ⟨K, hK, fun hy => abc_syracuse_clock_excess hε0 hε1 hK hAt hy⟩

/-- **Two-run circuit base `< 13/10`** (at `ε = 1/21`), existential constant. -/
theorem abc_syracuse_clock_excess_of_classical_abc (hABC : ClassicalAbcStatement) :
    abcBase (1 / 21) < 13 / 10 ∧
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {y k : ℕ}, Odd y →
      ((k + 1 : ℕ) : ℝ) ≤
        (Real.logb 2 ((y : ℝ) + 1) + abcShift (1 / 21) K) *
          ((abcBase (1 / 21) ^ (syracuseGeTwoCount y k + 1) - 1) / (abcBase (1 / 21) - 1)) :=
  ⟨abc_base_lt_13_10,
    abc_syracuse_clock_excess_of_classical_abc_at hABC (by norm_num) (by norm_num)⟩

/-! ## Section 3: No escape with bounded shifted-core radicals -/

/-- Constant-generic form of `RadicalBounds.abc_no_bounded_radical_escape`. -/
theorem abc_no_bounded_radical_escape_of_at {K : ℝ} (hK : 0 < K)
    (hAt : NaturalInequalityAt (1 / 2) K) {y₀ R_max : ℕ} (hy₀ : Odd y₀)
    (hrad : ∀ j, naturalRadical (circuitParam (circuitNext^[j] y₀)) ≤ R_max) :
    ∃ M : ℕ, ∀ j, circuitNext^[j] y₀ ≤ M := by
  set C : ℝ := K * (6 : ℝ) ^ (1 + (1 / 2 : ℝ)) * ((R_max : ℝ) * (R_max : ℝ)) ^ (1 + (1 / 2 : ℝ))
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hα_lt := alpha_lt_eight_fifths
  have hexp_gt : (1 : ℝ) / 5 < 1 - α * (1 / 2 : ℝ) := by linarith
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (C ^ (5 : ℕ))
  refine ⟨max y₀ M₀, ?_⟩
  by_contra hnot
  push Not at hnot
  classical
  have hex : ∃ j, max y₀ M₀ < circuitNext^[j] y₀ := hnot
  let j₀ := Nat.find hex
  have hj₀_gt : max y₀ M₀ < circuitNext^[j₀] y₀ := Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have hz : j₀ = 0 := by omega
    rw [hz, Function.iterate_zero, id_eq] at hj₀_gt
    exact absurd hj₀_gt (not_lt.mpr (le_max_left _ _))
  have hprev_le : circuitNext^[j₀ - 1] y₀ ≤ max y₀ M₀ :=
    not_lt.mp (Nat.find_min hex (show j₀ - 1 < j₀ by omega))
  have hstep_eq : circuitNext (circuitNext^[j₀ - 1] y₀) = circuitNext^[j₀] y₀ := by
    rw [← Function.iterate_succ_apply' circuitNext (j₀ - 1) y₀, show (j₀ - 1).succ = j₀ by omega]
  have hrec_le : circuitNext^[j₀ - 1] y₀ ≤ circuitNext (circuitNext^[j₀ - 1] y₀) := by
    rw [hstep_eq]; omega
  have hfloor := RadicalBounds.abc_record_step_radical_floor (ε := 1 / 2) (K := K)
    (by norm_num) hK hAt (odd_circuitNext_iter hy₀ (j₀ - 1)) hrec_le
  rw [hstep_eq] at hfloor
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
  have h15 : C < ((circuitNext^[j₀] y₀ : ℝ) + 1) ^ ((1 : ℝ) / 5) := by
    have hpow5 : C ^ (5 : ℕ) < (((circuitNext^[j₀] y₀ : ℝ) + 1) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast (((circuitNext^[j₀] y₀ : ℝ) + 1) ^ ((1 : ℝ) / 5)) 5,
          ← Real.rpow_mul (by positivity)]
      norm_num
      exact hC5_lt
    by_contra hle
    have := pow_le_pow_left₀ (by positivity) (not_lt.mp hle) 5
    linarith
  have hmono : ((circuitNext^[j₀] y₀ : ℝ) + 1) ^ ((1 : ℝ) / 5) ≤
      ((circuitNext^[j₀] y₀ : ℝ) + 1) ^ (1 - α * (1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hy_ge1 hexp_gt.le
  linarith

/-- **No escaping orbit with bounded-radical shifted cores**, from classical `abc`. -/
theorem abc_no_bounded_radical_escape_of_classical_abc (hABC : ClassicalAbcStatement)
    {y₀ R_max : ℕ} (hy₀ : Odd y₀)
    (hrad : ∀ j, naturalRadical (circuitParam (circuitNext^[j] y₀)) ≤ R_max) :
    ∃ M : ℕ, ∀ j, circuitNext^[j] y₀ ≤ M := by
  obtain ⟨K, hK, hAt⟩ := exists_naturalInequalityAt hABC (ε := 1 / 2) (by norm_num)
  exact abc_no_bounded_radical_escape_of_at (by linarith) hAt hy₀ hrad

/-! ## Section 4: Cycle visible-prime floor `(1/22) log M - O(1)` -/

/-- **Visible-prime floor for every positive odd Syracuse cycle**, from classical `abc`:
one constant `C₀` works for all cycles. -/
theorem abc_cycle_visible_primes_of_classical_abc (hABC : ClassicalAbcStatement) :
    ∃ C₀ : ℝ, ∀ {x₀ r M : ℕ}, Odd x₀ → 1 ≤ r → syracuseStep^[r] x₀ = x₀ → 1 ≤ M →
      (∀ i < r, M ≤ syracuseStep^[i] x₀) →
      (1 / 22 : ℝ) * Real.log (M : ℝ) - C₀ ≤
        (((Finset.range r).biUnion (fun i =>
          (syracuseStep^[i] x₀).primeFactors.filter
            (fun p => (syracuseStep^[i] x₀).factorization p % 3 ≠ 0))).card : ℝ) := by
  obtain ⟨K, hK, hAt⟩ := exists_naturalInequalityAt hABC (ε := 1 / 10) (by norm_num)
  refine ⟨(3 / 16 : ℝ) * (Real.log 6 + Real.log K), fun hx₀ hr hper hM_pos hM_le => ?_⟩
  have hraw := abc_cycle_visible_primes_ge (ε := 1 / 10) (K := K) (by norm_num) hK hAt
    hx₀ hr hper hM_pos hM_le
  have hcoef : (1 - 2 * (1 / 10 : ℝ)) / (16 * (1 + 1 / 10)) = 1 / 22 := by norm_num
  rw [hcoef] at hraw
  exact hraw

/-! ## Section 5: Height-1 gap-chain doubling -/

/-- **Gap-chain doubling**, from classical `abc`: for every `ε > 0` one constant `K > 0`
works for all positive small-force height-1 compressed gap cycles. -/
theorem abc_gap_chain_doubling_of_classical_abc (hABC : ClassicalAbcStatement)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {E : ℕ} (G : CompressedGapCycle E),
      3 ^ G.r < 2 ^ G.s → (∀ k, (G.u k).natAbs ≤ 3) →
      (2 + 2 * ε) * (G.r : ℝ) * Real.log 3 <
        (E : ℝ) * ((1 + 2 * ε) * Real.log (G.X / (E : ℝ)) + Real.log K) := by
  obtain ⟨C, hC, hAt⟩ := exists_naturalInequalityAt hABC hε
  have hC0 : 0 < C := by linarith
  exact ⟨C * (6 : ℝ) ^ (1 + ε) * (3 : ℝ) ^ (2 + 2 * ε), by positivity,
    fun G hdrift hsmall => abc_gap_chain_E_lower G hε hC0 hAt hdrift hsmall⟩

/-! ## Section 6: The `(r + 2)`-term circuit inequality as an explicit hypothesis

For `r = 2` this is the four-term inequality. It does **not** follow from
`ClassicalAbcStatement`. OpenAI's four-term theorem gives it only for those `y` whose
circuit point lies off a finite, non-explicit union of exceptional curves. -/

/-- The `(r + 2)`-term radical inequality for the `r`-circuit tuple starting at `y`
(verbatim the hypothesis of `vojta_multiCircuit_height_collapse`). -/
def MultiCircuitRadicalBound (ε K : ℝ) (y r : ℕ) : Prop :=
  ((circuitParam (circuitNext^[r] y) : ℝ) *
      (2 : ℝ) ^ (riseRange y 1 (r + 1) + dropRange y 0 r)) ≤
    K * (6 * (circuitParam y : ℝ) * (circuitParam (circuitNext^[r] y) : ℝ) *
      ∏ j ∈ Finset.range r, (2 : ℝ) ^ circuitDropStep (circuitNext^[j] y)) ^ (1 + ε)

/-- Unconditional: `H_n ≤ H_0 + (α - 1) * (p_0 + … + p_{n-1})`. -/
theorem logHeight_iterate_le {y : ℕ} (hy : Odd y) (n : ℕ) :
    Real.logb 2 ((circuitNext^[n] y : ℝ) + 1) ≤
      Real.logb 2 ((y : ℝ) + 1) + (α - 1) * (riseRange y 0 n : ℝ) := by
  induction n with
  | zero => simp [riseRange]
  | succ n ih =>
    have hstep := oneCircuit_log_height_step (odd_circuitNext_iter hy n)
    have hsum : riseRange y 0 (n + 1) = riseRange y 0 n + circuitRiseStep (circuitNext^[n] y) := by
      unfold riseRange
      exact Finset.sum_Ico_succ_top (Nat.zero_le n) _
    rw [Function.iterate_succ_apply', hsum, Nat.cast_add, mul_add]
    linarith

/-- **`(r + 1)`-circuit height bound from the `(r + 2)`-term inequality.**
With `H_j = log₂ (y_j + 1)`:
`H_{r+1} ≤ H_0 + (α - 1) ((1 + ε) H_0 + ε (H_r + L(0,r) + P(1,r)) + C)`. -/
theorem multiCircuit_logHeight_bound {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) {y r : ℕ}
    (hy : Odd y) (hr : 1 ≤ r) (hV : MultiCircuitRadicalBound ε K y r) :
    Real.logb 2 ((circuitNext^[r + 1] y : ℝ) + 1) ≤
      Real.logb 2 ((y : ℝ) + 1) + (α - 1) *
        ((1 + ε) * Real.logb 2 ((y : ℝ) + 1) +
          ε * (Real.logb 2 ((circuitNext^[r] y : ℝ) + 1) + (dropRange y 0 r : ℝ) +
            (riseRange y 1 r : ℝ)) +
          (Real.logb 2 K + (1 + ε) * Real.logb 2 6)) := by
  have hcol := vojta_multiCircuit_height_collapse hε hK hy hr hV
  dsimp only at hcol
  have hmul := mul_le_mul_of_nonneg_left hcol (sub_nonneg.mpr one_le_alpha)
  exact (logHeight_iterate_le hy (r + 1)).trans (by linarith)

/-- **Three-circuit bound from the four-term inequality (`r = 2`)**, existential constant.
The hypothesis is the four-term inequality on a set `S` of starts; it is what OpenAI's
four-term theorem supplies for `S` = starts whose circuit point is off the exceptional curves. -/
theorem threeCircuit_logHeight_bound_of_fourTerm {S : Set ℕ} {ε : ℝ} (hε : 0 < ε)
    (hFour : ∃ K : ℝ, 1 ≤ K ∧ ∀ y ∈ S, Odd y → MultiCircuitRadicalBound ε K y 2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ y ∈ S, Odd y →
      Real.logb 2 ((circuitNext^[3] y : ℝ) + 1) ≤
        Real.logb 2 ((y : ℝ) + 1) + (α - 1) *
          ((1 + ε) * Real.logb 2 ((y : ℝ) + 1) +
            ε * (Real.logb 2 ((circuitNext^[2] y : ℝ) + 1) + (dropRange y 0 2 : ℝ) +
              (riseRange y 1 2 : ℝ)) +
            (Real.logb 2 K + (1 + ε) * Real.logb 2 6)) := by
  obtain ⟨K, hK, hV⟩ := hFour
  exact ⟨K, hK, fun y hyS hy => multiCircuit_logHeight_bound hε hK hy (by norm_num) (hV y hyS hy)⟩

end Langlands.AbcExistentialWrappers
