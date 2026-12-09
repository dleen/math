import Langlands.DirichletCartierRange
import Langlands.CFDyadicCoverage
import Langlands.TwoScaleLogGauge
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sharp Cartier-range extensions, unconditional non-closedness, vanishing-weight no-go, and pure-survivor rational-IFS exclusion

This module establishes four **completely unconditional** theorems (zero axioms, zero `sorry`,
zero `native_decide`), strengthening the analytic and geometric boundaries around the Collatz
Cartier operator and five-slot survivor sets:

1. **Strict extension of the exact polynomial-range theorem past `𝒟_{-1}` (`IterLogDirichlet`):**
   With iterated-logarithmic weight
   `w(m) = m / ((1 + log m) * (1 + log (1 + log m)))` (strictly smaller than `dirWeight (-1) m`),
   the positive shortcut Cartier operator `Q` remains bounded on `ℓ²_w ≅ L2N`, and **unconditionally**
   - `iterLog_poly_mem_range_iff`: a polynomial `p` lies in `ran(I - Q)` iff its coefficient sum
     vanishes on every positive `shortcutStep` component;
   - `iterLog_dirMonomial_not_mem_range`: no monomial `z^n` lies in `ran(I - Q)`;
   - `collatz_reachesOne_iff_mem_range_iterLog`: `n` reaches `1` under `Collatz.step` iff
     `z^n - z ∈ ran(I - Q)`.
   The decisive step is applying Cauchy–Schwarz **separately** on each disjoint dyadic cut
   `cutSet x (2^j)` (`j ≥ j₀`), giving cut denominator `O(j (1 + log j))` whose reciprocal sum
   diverges by dyadic condensation.

2. **Unconditional non-closedness of `ran(I - Q)` for ALL `η ≥ -1` AND on `IterLogDirichlet`**
   (removing `MazurPositiveDensityHyp` completely!):
   - `kernel_vanishes_off_cycle` / `iterLog_kernel_vanishes_off_cycle`: every fixed vector
     `f ∈ ker(I - Q)` vanishes at every non-periodic `r : ℕ+` (restrict `f` to the backward tree
     `T_r` to contradict the monomial obstruction).
   - `exists_balanced_unit_path`: for every `L ≥ 1`, greedy balanced parity words plus
     `CFDyadicCoverage.bounded_joint_target` onto `2^a` yield arbitrarily large `x₀` in `C(1)`
     whose first `L + 1` iterates `x_0, ..., x_L > 2` are distinct, non-periodic, and satisfy
     `x₀ / 2 ≤ x_j ≤ 2 * x₀`.
   - `range_sub_cartierOp_not_closed_unconditional` & `iterLog_range_not_closed_unconditional`:
     testing on `v_L = ∑_{j < L} z^{x_j} ∈ (ker(I - Q))ᗮ` gives `‖(I - Q) v_L‖ / ‖v_L‖ = O(L^{-1/2})`,
     contradicting the Banach Bounded Inverse Theorem on `(ker(I - Q))ᗮ`.

3. **Unconditional vanishing-circle-weight unboundedness (`cartier_weighted_circle_min_pos`):**
   For any continuous `W : CircleT → ℝ` with `W ≥ 0`, not identically zero, and any polynomial-log
   weight `v(m) = m^s (1 + log m)^t`, if the shortcut Cartier operator on analytic polynomials is
   bounded in `‖p‖²_{v,W} = ∫_𝕋 |∑ v(m) p_m e(m θ)|² W(θ) dθ`, then `∀ α ∈ 𝕋, 0 < W α` (so
   `min W > 0`). In particular, any continuous circle weight with even a single zero makes `Q`
   unbounded on analytic polynomials.

4. **Unconditional pure-survivor exclusion from countable rational signed base-`b` IFS attractors
   (`pure_fiveSlotSurvivor_not_subset_countable_rational_selfSimilar`):**
   Every base-`b` normal point `x ∈ 𝕋` has dense `b`-orbit after any integer scaling `D • x`,
   whereas any compact null attractor `F ⊆ ℝ` of a finite IFS `x ↦ ± b^{-k_i} x + t_i` (`t_i ∈ ℚ`,
   `k_i ≥ 1`) traps the `b`-orbit of `D • (y : 𝕋)` inside a compact null subset of `𝕋`. Combining
   this with `TwoScaleLogGauge.exists_absolutelyNormal_mem_pure_fiveSlotSurvivor`, no nonempty
   closed `AntipodalFree` or `Symmetric` five-slot survivor is contained in a countable union of
   projections of such null attractors (even with varying bases `b_n ≥ 2`).
-/

namespace Langlands
namespace DirichletCartierSharp

open scoped Classical Pointwise
open Collatz Langlands.CartierFluxCost Langlands.DirichletCartierRange
open Langlands.TwoScaleCovering Langlands.TwoScaleLogGauge Langlands.CartierFiveSlot
open MeasureTheory Filter Topology

/-! ## Section 1: Iterated-Logarithmic Dirichlet Space `IterLogDirichlet` Strictly Larger Than `𝒟_{-1}` -/

/-- Iterated-logarithmic weight `w(m) = m / ((1 + log m) * (1 + log (1 + log m)))`. -/
noncomputable def iterLogWeight (m : ℕ) : ℝ :=
  (m : ℝ) / ((1 + Real.log (m : ℝ)) * (1 + Real.log (1 + Real.log (m : ℝ))))

lemma one_le_one_add_log_log {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) ≤ 1 + Real.log (1 + Real.log (m : ℝ)) := by
  have h1 : (1 : ℝ) ≤ 1 + Real.log (m : ℝ) := one_le_one_add_log hm
  have h2 : 0 ≤ Real.log (1 + Real.log (m : ℝ)) := Real.log_nonneg h1
  linarith

lemma iterLogWeight_pos {m : ℕ} (hm : 1 ≤ m) : 0 < iterLogWeight m := by
  unfold iterLogWeight
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have h1 : (0 : ℝ) < 1 + Real.log (m : ℝ) := by linarith [one_le_one_add_log hm]
  have h2 : (0 : ℝ) < 1 + Real.log (1 + Real.log (m : ℝ)) := by linarith [one_le_one_add_log_log hm]
  positivity

/-- `iterLogWeight m ≤ dirWeight (-1) m` for all `m ≥ 1`, and strictly smaller for `m ≥ 2`. -/
lemma iterLogWeight_le_dirWeight_neg_one {m : ℕ} (hm : 1 ≤ m) :
    iterLogWeight m ≤ dirWeight (-1) m := by
  unfold iterLogWeight dirWeight
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : (0 : ℝ) < 1 + Real.log (m : ℝ) := by linarith [one_le_one_add_log hm]
  have h2 : (1 : ℝ) ≤ 1 + Real.log (1 + Real.log (m : ℝ)) := one_le_one_add_log_log hm
  exact div_le_div_of_nonneg_left hm_nn h1 (le_mul_of_one_le_right h1.le h2)

lemma iterLogWeight_lt_dirWeight_neg_one {m : ℕ} (hm : 2 ≤ m) :
    iterLogWeight m < dirWeight (-1) m := by
  unfold iterLogWeight dirWeight
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have h1 : (1 : ℝ) < 1 + Real.log (m : ℝ) := by linarith
  have h2 : (1 : ℝ) < 1 + Real.log (1 + Real.log (m : ℝ)) := by
    have := Real.log_pos h1; linarith
  exact div_lt_div_of_pos_left hm_pos (by linarith) (lt_mul_of_one_lt_right (by linarith) h2)

/-- Uniform ratio constant for `iterLogWeight (shortcutStep m) / iterLogWeight m`. -/
noncomputable def iterLogStepConst : ℝ :=
  2 * (1 + Real.log 2) * (1 + Real.log (1 + Real.log 2))

lemma iterLogStepConst_pos : 0 < iterLogStepConst := by
  unfold iterLogStepConst
  have h1 : (1 : ℝ) ≤ 1 + Real.log 2 := one_le_one_add_log_two
  have h2 : 0 ≤ Real.log (1 + Real.log 2) := Real.log_nonneg h1
  positivity

lemma one_add_log_log_mul_two_le {m : ℕ} (hm : 1 ≤ m) :
    1 + Real.log (1 + Real.log ((2 * m : ℕ) : ℝ)) ≤
      (1 + Real.log (1 + Real.log 2)) * (1 + Real.log (1 + Real.log (m : ℝ))) := by
  have h1 : (1 : ℝ) ≤ 1 + Real.log 2 := one_le_one_add_log_two
  have h2 : (1 : ℝ) ≤ 1 + Real.log (m : ℝ) := one_le_one_add_log hm
  have hle : 1 + Real.log ((2 * m : ℕ) : ℝ) ≤ (1 + Real.log 2) * (1 + Real.log (m : ℝ)) :=
    one_add_log_mul_two_le hm
  have hlog_le : Real.log (1 + Real.log ((2 * m : ℕ) : ℝ)) ≤
      Real.log ((1 + Real.log 2) * (1 + Real.log (m : ℝ))) :=
    Real.log_le_log (by linarith [one_le_one_add_log (m := 2 * m) (by omega)]) hle
  rw [Real.log_mul (by linarith) (by linarith)] at hlog_le
  have ha : 0 ≤ Real.log (1 + Real.log 2) := Real.log_nonneg h1
  have hb : 0 ≤ Real.log (1 + Real.log (m : ℝ)) := Real.log_nonneg h2
  nlinarith

/-- For every `m ≥ 1`, `iterLogWeight (shortcutStep m) ≤ iterLogStepConst * iterLogWeight m`. -/
lemma iterLogWeight_shortcutStep_le {m : ℕ} (hm : 1 ≤ m) :
    iterLogWeight (shortcutStep m) ≤ iterLogStepConst * iterLogWeight m := by
  set r := shortcutStep m
  have hr1 : 1 ≤ r := (shortcutStepPNat ⟨m, hm⟩).2
  have hr_le_2m : r ≤ 2 * m := by
    by_cases he : Even m
    · simp only [r, shortcutStep, he, ↓reduceIte]; omega
    · simp only [r, shortcutStep, he, ↓reduceIte]; omega
  have hm_le_2r : m ≤ 2 * r := by
    by_cases he : Even m
    · simp only [r, shortcutStep, he, ↓reduceIte]; rcases he with ⟨k, hk⟩; omega
    · simp only [r, shortcutStep, he, ↓reduceIte]; omega
  have hLm : (1 : ℝ) ≤ 1 + Real.log (m : ℝ) := one_le_one_add_log hm
  have hLr : (1 : ℝ) ≤ 1 + Real.log (r : ℝ) := one_le_one_add_log hr1
  have hLLm : (1 : ℝ) ≤ 1 + Real.log (1 + Real.log (m : ℝ)) := one_le_one_add_log_log hm
  have hLLr : (1 : ℝ) ≤ 1 + Real.log (1 + Real.log (r : ℝ)) := one_le_one_add_log_log hr1
  have hLm_le : 1 + Real.log (m : ℝ) ≤ (1 + Real.log 2) * (1 + Real.log (r : ℝ)) := by
    have hlog : Real.log (m : ℝ) ≤ Real.log ((2 * r : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hm_le_2r)
    linarith [one_add_log_mul_two_le hr1]
  have hLLm_le : 1 + Real.log (1 + Real.log (m : ℝ)) ≤
      (1 + Real.log (1 + Real.log 2)) * (1 + Real.log (1 + Real.log (r : ℝ))) := by
    have hlog : Real.log (m : ℝ) ≤ Real.log ((2 * r : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hm_le_2r)
    have hlog2 : Real.log (1 + Real.log (m : ℝ)) ≤ Real.log (1 + Real.log ((2 * r : ℕ) : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith [one_add_log_log_mul_two_le hr1]
  unfold iterLogWeight iterLogStepConst
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hrR : (r : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hr_le_2m
  have hprod : (1 + Real.log (m : ℝ)) * (1 + Real.log (1 + Real.log (m : ℝ))) ≤
      (1 + Real.log 2) * (1 + Real.log (1 + Real.log 2)) *
        ((1 + Real.log (r : ℝ)) * (1 + Real.log (1 + Real.log (r : ℝ)))) := by
    have h1 := mul_le_mul hLm_le hLLm_le (by linarith) (by positivity)
    linarith
  have hstep := mul_le_mul hrR hprod (by positivity) (by positivity)
  linarith

/-- Coordinate formula for the conjugated Cartier operator on `IterLogDirichlet ≅ L2N`. -/
noncomputable def iterLogCartierRaw (f : L2N) (r : ℕ+) : ℂ :=
  ((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ) *
    (((Real.sqrt (iterLogWeight (2 * r.1)) : ℝ) : ℂ)⁻¹ * f (evenPred r) +
      if r.1 % 3 = 2 then
        ((Real.sqrt (iterLogWeight ((2 * r.1 - 1) / 3)) : ℝ) : ℂ)⁻¹ * f (oddPred r)
      else 0)

lemma norm_iterLogCartierRaw_sq_le (f : L2N) (r : ℕ+) :
    ‖iterLogCartierRaw f r‖ ^ 2 ≤
      2 * iterLogStepConst *
        (‖f (evenPred r)‖ ^ 2 + if r.1 % 3 = 2 then ‖f (oddPred r)‖ ^ 2 else 0) := by
  have hr1 : 1 ≤ r.1 := r.2
  have hwr_pos : 0 < iterLogWeight r.1 := iterLogWeight_pos hr1
  have hwe_pos : 0 < iterLogWeight (2 * r.1) := iterLogWeight_pos (by omega)
  have hratio_e : iterLogWeight r.1 / iterLogWeight (2 * r.1) ≤ iterLogStepConst := by
    rw [div_le_iff₀ hwe_pos]
    have hstep := iterLogWeight_shortcutStep_le (m := 2 * r.1) (by omega)
    have hsc : shortcutStep (2 * r.1) = r.1 := by
      have he : Even (2 * r.1) := ⟨r.1, by ring⟩
      simp [shortcutStep, he]
    simpa [hsc] using hstep
  set a : ℂ := ((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ) *
    (((Real.sqrt (iterLogWeight (2 * r.1)) : ℝ) : ℂ)⁻¹ * f (evenPred r))
  set b : ℂ := if r.1 % 3 = 2 then
    ((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ) *
      (((Real.sqrt (iterLogWeight ((2 * r.1 - 1) / 3)) : ℝ) : ℂ)⁻¹ * f (oddPred r))
    else 0
  have hraw : iterLogCartierRaw f r = a + b := by
    unfold iterLogCartierRaw
    by_cases hr : r.1 % 3 = 2 <;> simp [a, b, hr, mul_add]
  have htri : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
      nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have ha_sq : ‖a‖ ^ 2 ≤ iterLogStepConst * ‖f (evenPred r)‖ ^ 2 := by
    have hna : ‖a‖ = Real.sqrt (iterLogWeight r.1) *
        ((Real.sqrt (iterLogWeight (2 * r.1)))⁻¹ * ‖f (evenPred r)‖) := by
      simp [a, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hna]
    calc (Real.sqrt (iterLogWeight r.1) *
            ((Real.sqrt (iterLogWeight (2 * r.1)))⁻¹ * ‖f (evenPred r)‖)) ^ 2
        = (Real.sqrt (iterLogWeight r.1) ^ 2 / Real.sqrt (iterLogWeight (2 * r.1)) ^ 2) *
            ‖f (evenPred r)‖ ^ 2 := by ring
      _ = (iterLogWeight r.1 / iterLogWeight (2 * r.1)) * ‖f (evenPred r)‖ ^ 2 := by
          rw [Real.sq_sqrt hwr_pos.le, Real.sq_sqrt hwe_pos.le]
      _ ≤ iterLogStepConst * ‖f (evenPred r)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hratio_e (sq_nonneg _)
  have hb_sq : ‖b‖ ^ 2 ≤ iterLogStepConst * (if r.1 % 3 = 2 then ‖f (oddPred r)‖ ^ 2 else 0) := by
    by_cases hr : r.1 % 3 = 2
    · simp only [b, hr, ↓reduceIte]
      have hwo_pos : 0 < iterLogWeight ((2 * r.1 - 1) / 3) := iterLogWeight_pos (by omega)
      have hratio_o : iterLogWeight r.1 / iterLogWeight ((2 * r.1 - 1) / 3) ≤ iterLogStepConst := by
        rw [div_le_iff₀ hwo_pos]
        have hstep := iterLogWeight_shortcutStep_le (m := (2 * r.1 - 1) / 3) (by omega)
        rwa [shortcutStep_oddPred_val hr] at hstep
      have hnb : ‖((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ) *
          (((Real.sqrt (iterLogWeight ((2 * r.1 - 1) / 3)) : ℝ) : ℂ)⁻¹ * f (oddPred r))‖ =
          Real.sqrt (iterLogWeight r.1) *
            ((Real.sqrt (iterLogWeight ((2 * r.1 - 1) / 3)))⁻¹ * ‖f (oddPred r)‖) := by
        simp [Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hnb]
      calc (Real.sqrt (iterLogWeight r.1) *
              ((Real.sqrt (iterLogWeight ((2 * r.1 - 1) / 3)))⁻¹ * ‖f (oddPred r)‖)) ^ 2
          = (Real.sqrt (iterLogWeight r.1) ^ 2 / Real.sqrt (iterLogWeight ((2 * r.1 - 1) / 3)) ^ 2) *
              ‖f (oddPred r)‖ ^ 2 := by ring
        _ = (iterLogWeight r.1 / iterLogWeight ((2 * r.1 - 1) / 3)) * ‖f (oddPred r)‖ ^ 2 := by
            rw [Real.sq_sqrt hwr_pos.le, Real.sq_sqrt hwo_pos.le]
        _ ≤ iterLogStepConst * ‖f (oddPred r)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hratio_o (sq_nonneg _)
    · simp [b, hr]
  rw [hraw]
  linarith

lemma iterLogCartierRaw_memℓp (f : L2N) : Memℓp (iterLogCartierRaw f) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hsum : Summable (fun m : ℕ+ => ‖f m‖ ^ 2) := summable_norm_sq_L2N f
  have hsum_even : Summable (fun r : ℕ+ => ‖f (evenPred r)‖ ^ 2) :=
    hsum.comp_injective evenPred_injective
  have hsum_odd : Summable (fun r : ℕ+ => if r.1 % 3 = 2 then ‖f (oddPred r)‖ ^ 2 else 0) := by
    let S : Set ℕ+ := {r : ℕ+ | r.1 % 3 = 2}
    have hsub : Summable (fun r : S => ‖f (oddPred r.1)‖ ^ 2) := by
      refine hsum.comp_injective ?_
      intro a b hab
      exact Subtype.ext (oddPred_injOn a.2 b.2 hab)
    have hind : Summable (S.indicator (fun r : ℕ+ => ‖f (oddPred r)‖ ^ 2)) :=
      (summable_subtype_iff_indicator (s := S) (f := fun r : ℕ+ => ‖f (oddPred r)‖ ^ 2)).mp hsub
    convert hind using 1
    ext r
    by_cases hr : r.1 % 3 = 2 <;> simp [S, Set.indicator, hr]
  have hdom := (hsum_even.add hsum_odd).mul_left (2 * iterLogStepConst)
  simpa using Summable.of_nonneg_of_le (fun r => sq_nonneg _) (norm_iterLogCartierRaw_sq_le f) hdom

lemma norm_iterLogCartierRaw_le (f : L2N) :
    ‖(⟨iterLogCartierRaw f, iterLogCartierRaw_memℓp f⟩ : L2N)‖ ≤
      Real.sqrt (2 * iterLogStepConst) * ‖f‖ := by
  have hC : 0 ≤ 2 * iterLogStepConst := by linarith [iterLogStepConst_pos]
  have hsum_f : Summable (fun m : ℕ+ => ‖f m‖ ^ 2) := summable_norm_sq_L2N f
  set q : L2N := ⟨iterLogCartierRaw f, iterLogCartierRaw_memℓp f⟩
  have hsum_q : Summable (fun r : ℕ+ => ‖q r‖ ^ 2) := summable_norm_sq_L2N q
  have hfin : ∀ s : Finset ℕ+,
      ∑ r ∈ s, ‖q r‖ ^ 2 ≤ (2 * iterLogStepConst) * ∑' m : ℕ+, ‖f m‖ ^ 2 := by
    intro s
    have hstep1 : ∑ r ∈ s, ‖q r‖ ^ 2 ≤
        ∑ r ∈ s, (2 * iterLogStepConst *
          (‖f (evenPred r)‖ ^ 2 + if r.1 % 3 = 2 then ‖f (oddPred r)‖ ^ 2 else 0)) :=
      Finset.sum_le_sum fun r _ => norm_iterLogCartierRaw_sq_le f r
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hstep1
    have hfilter : ∑ r ∈ s, (if r.1 % 3 = 2 then ‖f (oddPred r)‖ ^ 2 else 0) =
        ∑ r ∈ s.filter (fun r => r.1 % 3 = 2), ‖f (oddPred r)‖ ^ 2 := by
      rw [Finset.sum_filter]
    rw [hfilter] at hstep1
    have heven_eq : ∑ r ∈ s, ‖f (evenPred r)‖ ^ 2 = ∑ m ∈ s.image evenPred, ‖f m‖ ^ 2 :=
      (Finset.sum_image (f := fun m : ℕ+ => ‖f m‖ ^ 2) (fun a _ b _ h => evenPred_injective h)).symm
    have hodd_eq : ∑ r ∈ s.filter (fun r => r.1 % 3 = 2), ‖f (oddPred r)‖ ^ 2 =
        ∑ m ∈ (s.filter (fun r => r.1 % 3 = 2)).image oddPred, ‖f m‖ ^ 2 := by
      refine (Finset.sum_image (f := fun m : ℕ+ => ‖f m‖ ^ 2) ?_).symm
      intro a ha b hb h
      exact oddPred_injOn (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 h
    have hdisj : Disjoint (s.image evenPred) ((s.filter (fun r => r.1 % 3 = 2)).image oddPred) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rcases Finset.mem_image.mp hm1 with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hm2 with ⟨r₂, hr₂, heq⟩
      exact evenPred_ne_oddPred r₁ r₂ (Finset.mem_filter.mp hr₂).2 heq.symm
    have hsum_le : ∑ r ∈ s, ‖f (evenPred r)‖ ^ 2 +
        ∑ r ∈ s.filter (fun r => r.1 % 3 = 2), ‖f (oddPred r)‖ ^ 2 ≤
        ∑' m : ℕ+, ‖f m‖ ^ 2 := by
      rw [heven_eq, hodd_eq, ← Finset.sum_union hdisj]
      exact hsum_f.sum_le_tsum _ (fun m _ => sq_nonneg _)
    exact hstep1.trans (mul_le_mul_of_nonneg_left hsum_le hC)
  have htsum_le : ∑' r : ℕ+, ‖q r‖ ^ 2 ≤ (2 * iterLogStepConst) * ∑' m : ℕ+, ‖f m‖ ^ 2 :=
    hsum_q.tsum_le_of_sum_le hfin
  rw [← norm_sq_eq_tsum_L2N q, ← norm_sq_eq_tsum_L2N f] at htsum_le
  have hsq : ‖q‖ ^ 2 ≤ (Real.sqrt (2 * iterLogStepConst) * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]; exact htsum_le
  have hrhs_nn : 0 ≤ Real.sqrt (2 * iterLogStepConst) * ‖f‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg q, hrhs_nn]

/-- Bounded positive shortcut Cartier operator on `IterLogDirichlet ≅ L2N`. -/
noncomputable def iterLogCartierOp : L2N →L[ℂ] L2N :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨iterLogCartierRaw f, iterLogCartierRaw_memℓp f⟩
      map_add' := fun f g => by
        ext r
        simp only [iterLogCartierRaw, lp.coeFn_add, Pi.add_apply]
        by_cases hr : r.1 % 3 = 2 <;> simp [hr] <;> ring
      map_smul' := fun c f => by
        ext r
        simp only [iterLogCartierRaw, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        by_cases hr : r.1 % 3 = 2 <;> simp [hr] <;> ring }
    (Real.sqrt (2 * iterLogStepConst))
    norm_iterLogCartierRaw_le

/-- The operator `I - Q` on `IterLogDirichlet ≅ L2N`. -/
noncomputable def iterLogSubCartierOp : L2N →L[ℂ] L2N :=
  ContinuousLinearMap.id ℂ L2N - iterLogCartierOp

@[simp] lemma iterLogCartierOp_apply (f : L2N) (r : ℕ+) :
    (iterLogCartierOp f) r = iterLogCartierRaw f r := rfl

/-- Monomial `z^m` in `IterLogDirichlet ≅ L2N`. -/
noncomputable def iterLogMonomial (m : ℕ+) : L2N :=
  lp.single 2 m ((Real.sqrt (iterLogWeight m.1) : ℝ) : ℂ)

lemma iterLogMonomial_apply (m r : ℕ+) :
    iterLogMonomial m r = if r = m then ((Real.sqrt (iterLogWeight m.1) : ℝ) : ℂ) else 0 := by
  simp only [iterLogMonomial, lp.single_apply, Pi.single_apply]

/-- Exact monomial action `Q (z^m) = z^{shortcutStep m}` on `IterLogDirichlet`. -/
theorem iterLogCartierOp_monomial (m : ℕ+) :
    iterLogCartierOp (iterLogMonomial m) = iterLogMonomial (shortcutStepPNat m) := by
  ext r
  rw [iterLogCartierOp_apply, iterLogMonomial_apply]
  unfold iterLogCartierRaw
  rw [iterLogMonomial_apply, iterLogMonomial_apply]
  have hwm_ne : ((Real.sqrt (iterLogWeight m.1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (iterLogWeight_pos m.2)).ne'
  by_cases hrm : r = shortcutStepPNat m
  · subst hrm
    simp only [↓reduceIte]
    by_cases he : Even m.1
    · have heven : evenPred (shortcutStepPNat m) = m := by
        apply Subtype.ext
        change 2 * shortcutStep m.1 = m.1
        rcases he with ⟨k, hk⟩
        have hsc : shortcutStep m.1 = k := by
          simp only [shortcutStep, show Even m.1 from ⟨k, hk⟩, ↓reduceIte]; omega
        omega
      have hodd_ne : ∀ hr : (shortcutStepPNat m).1 % 3 = 2,
          oddPred (shortcutStepPNat m) ≠ m := fun hr heq =>
        evenPred_ne_oddPred (shortcutStepPNat m) (shortcutStepPNat m) hr (heven.trans heq.symm)
      have h2m : 2 * (shortcutStepPNat m).1 = m.1 := by
        have := congrArg Subtype.val heven; rwa [evenPred_val] at this
      rw [if_pos heven]
      by_cases hr3 : (shortcutStepPNat m).1 % 3 = 2
      · rw [if_pos hr3, if_neg (hodd_ne hr3), mul_zero, add_zero, h2m, inv_mul_cancel₀ hwm_ne, mul_one]
      · rw [if_neg hr3, add_zero, h2m, inv_mul_cancel₀ hwm_ne, mul_one]
    · have hsc_val : (shortcutStepPNat m).1 = (3 * m.1 + 1) / 2 := by
        rw [shortcutStepPNat_val]; simp [shortcutStep, he]
      have hm_mod2 : m.1 % 2 = 1 := by rw [Nat.even_iff] at he; omega
      have hodd_mod : (shortcutStepPNat m).1 % 3 = 2 := by omega
      have hodd : oddPred (shortcutStepPNat m) = m := by
        apply Subtype.ext
        change (oddPred (shortcutStepPNat m)).1 = m.1
        rw [oddPred_val hodd_mod]; omega
      have heven_ne : evenPred (shortcutStepPNat m) ≠ m := fun heq =>
        evenPred_ne_oddPred (shortcutStepPNat m) (shortcutStepPNat m) hodd_mod (heq.trans hodd.symm)
      have h2m : (2 * (shortcutStepPNat m).1 - 1) / 3 = m.1 := by
        have := congrArg Subtype.val hodd; rwa [oddPred_val hodd_mod] at this
      rw [if_neg heven_ne, if_pos hodd_mod, if_pos hodd, mul_zero, zero_add,
        h2m, inv_mul_cancel₀ hwm_ne, mul_one]
  · simp only [hrm, ↓reduceIte]
    have heven_ne : evenPred r ≠ m := fun h => hrm (by rw [← h, shortcutStepPNat_evenPred])
    have hodd_ne : ∀ hr : r.1 % 3 = 2, oddPred r ≠ m :=
      fun hr h => hrm (by rw [← h, shortcutStepPNat_oddPred hr])
    by_cases hr : r.1 % 3 = 2
    · simp [heven_ne, hodd_ne hr, hr]
    · simp [heven_ne, hr]

/-- Recover formal power-series coefficients from `f ∈ IterLogDirichlet ≅ L2N`. -/
noncomputable def iterLogToCoeff (f : L2N) (m : ℕ) : ℂ :=
  if h : 0 < m then
    ((Real.sqrt (iterLogWeight m) : ℝ) : ℂ)⁻¹ * f ⟨m, h⟩
  else 0

/-- Embed a finitely supported polynomial `p : ℕ+ →₀ ℂ` into `IterLogDirichlet ≅ L2N`. -/
noncomputable def iterLogEmbed (p : ℕ+ →₀ ℂ) : L2N :=
  ∑ m ∈ p.support, p m • iterLogMonomial m

lemma iterLogEmbed_apply (p : ℕ+ →₀ ℂ) (r : ℕ+) :
    iterLogEmbed p r = p r * ((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ) := by
  unfold iterLogEmbed
  have hsum : (∑ m ∈ p.support, p m • iterLogMonomial m) r =
      ∑ m ∈ p.support, (p m • iterLogMonomial m) r := by
    induction p.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hsum]
  have hterm : ∀ m ∈ p.support, (p m • iterLogMonomial m) r =
      if m = r then p r * ((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ) else 0 := by
    intro m _
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, iterLogMonomial_apply]
    by_cases h : m = r
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hr : r ∈ p.support
  · simp [hr]
  · simp only [hr, ↓reduceIte, Finsupp.notMem_support_iff.mp hr, zero_mul]

lemma iterLog_coeff_recursion {f : L2N} {p : ℕ+ →₀ ℂ}
    (h : iterLogSubCartierOp f = iterLogEmbed p) (r : ℕ+) :
    iterLogToCoeff f r.1 - iterLogToCoeff f (2 * r.1) -
      (if r.1 % 3 = 2 then iterLogToCoeff f ((2 * r.1 - 1) / 3) else 0) = p r := by
  have hcoord := congrArg (fun g : L2N => g r) h
  rw [iterLogEmbed_apply] at hcoord
  have hlhs : (iterLogSubCartierOp f) r = f r - iterLogCartierRaw f r := by
    change ((ContinuousLinearMap.id ℂ L2N - iterLogCartierOp) f) r = _
    simp [iterLogCartierOp_apply]
  rw [hlhs] at hcoord
  have hwr_ne : ((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (iterLogWeight_pos r.2)).ne'
  have hmul := congrArg (fun z : ℂ => ((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ)⁻¹ * z) hcoord
  have hrhs_simp : ((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ)⁻¹ *
      (p r * ((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ)) = p r := by
    rw [mul_comm (p r), ← mul_assoc, inv_mul_cancel₀ hwr_ne, one_mul]
  rw [hrhs_simp] at hmul
  rw [← hmul]
  unfold iterLogCartierRaw iterLogToCoeff
  have hr_pos : 0 < r.1 := r.2
  have h2r_pos : 0 < 2 * r.1 := Nat.mul_pos (by decide) r.2
  have heq_r : (⟨r.1, hr_pos⟩ : ℕ+) = r := PNat.eq rfl
  have heq_e : (⟨2 * r.1, h2r_pos⟩ : ℕ+) = evenPred r := PNat.eq rfl
  simp only [hr_pos, h2r_pos, ↓reduceDIte, heq_r, heq_e]
  by_cases h3 : r.1 % 3 = 2
  · have hodd_pos : 0 < (2 * r.1 - 1) / 3 := by omega
    have heq_o : (⟨(2 * r.1 - 1) / 3, hodd_pos⟩ : ℕ+) = oddPred r := by
      apply Subtype.ext; exact (oddPred_val h3).symm
    simp only [h3, ↓reduceIte, hodd_pos, ↓reduceDIte, heq_o]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hwr_ne, one_mul]; ring
  · simp only [h3, ↓reduceIte, add_zero, sub_zero]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hwr_ne, one_mul]

/-- Every index `m ∈ cutSet x (2^j)` (`j ≥ 2`) satisfies `2^(j - 1) ≤ m ≤ 2^(j + 1)`. -/
lemma cutSet_pow_two_bounds {x j m : ℕ} (hj : 2 ≤ j) (hm : m ∈ cutSet x (2 ^ j)) :
    2 ^ (j - 1) ≤ m ∧ m ≤ 2 ^ (j + 1) := by
  have hIcc := Finset.mem_Icc.mp (cutSet_subset_Icc x (2 ^ j) hm)
  refine ⟨?_, by rw [pow_succ']; exact hIcc.2⟩
  have hcross := (Finset.mem_filter.mp hm).2.2
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
  rcases hcross with ⟨_, hgt⟩ | ⟨_, hgt⟩
  · by_cases he : Even m
    · simp only [shortcutStep, he, ↓reduceIte] at hgt; omega
    · simp only [shortcutStep, he, ↓reduceIte] at hgt
      have hge4 : 4 ≤ 2 ^ j := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      omega
  · omega

/-- Per-cut Cauchy–Schwarz denominator bound:
`∑_{m ∈ cutSet x (2^j)} (iterLogWeight m)⁻¹ ≤ 32 * j * (1 + log j)` for all `j ≥ 2`. -/
lemma cutSet_inv_iterLogWeight_sum_le {x j : ℕ} (hj : 2 ≤ j) :
    ∑ m ∈ cutSet x (2 ^ j), (iterLogWeight m)⁻¹ ≤
      32 * (j : ℝ) * (1 + Real.log (j : ℝ)) := by
  have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hterm : ∀ m ∈ cutSet x (2 ^ j),
      (iterLogWeight m)⁻¹ ≤
        (8 * (j : ℝ) * (1 + Real.log (j : ℝ))) / ((2 ^ (j - 1) : ℕ) : ℝ) := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := cutSet_pow_two_bounds hj hm
    have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by decide)) hlo
    unfold iterLogWeight
    rw [inv_div]
    have hlogm_le : 1 + Real.log (m : ℝ) ≤ 2 * (j : ℝ) := by
      have h1 : Real.log (m : ℝ) ≤ Real.log ((2 ^ (j + 1) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hhi)
      have h2 : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      rw [h2] at h1
      push_cast at h1
      have h3 : ((j : ℝ) + 1) * Real.log 2 ≤ (j : ℝ) + 1 := by nlinarith
      linarith
    have hloglogm_le : 1 + Real.log (1 + Real.log (m : ℝ)) ≤ 4 * (1 + Real.log (j : ℝ)) := by
      have h1 : Real.log (1 + Real.log (m : ℝ)) ≤ Real.log (2 * (j : ℝ)) :=
        Real.log_le_log (by linarith [one_le_one_add_log hm1]) hlogm_le
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith)
      linarith
    have hnum : (1 + Real.log (m : ℝ)) * (1 + Real.log (1 + Real.log (m : ℝ))) ≤
        8 * (j : ℝ) * (1 + Real.log (j : ℝ)) := by
      have h1 := mul_le_mul hlogm_le hloglogm_le
        (by linarith [one_le_one_add_log_log hm1]) (by linarith)
      linarith
    have hden : ((2 ^ (j - 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo
    have hden_pos : (0 : ℝ) < ((2 ^ (j - 1) : ℕ) : ℝ) := by positivity
    exact (div_le_div_of_nonneg_right hnum (by exact_mod_cast (by omega : 0 ≤ m))).trans
      (div_le_div_of_nonneg_left (by positivity) hden_pos hden)
  have hcard : (cutSet x (2 ^ j)).card ≤ 4 * 2 ^ (j - 1) := by
    have hsub : cutSet x (2 ^ j) ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
      refine (cutSet_subset_Icc x (2 ^ j)).trans ?_
      rw [pow_succ']
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    have hpow : 2 ^ (j + 1) = 4 * 2 ^ (j - 1) := by
      have : j + 1 = (j - 1) + 2 := by omega
      rw [this, pow_add]; ring
    omega
  calc ∑ m ∈ cutSet x (2 ^ j), (iterLogWeight m)⁻¹
      ≤ ∑ _m ∈ cutSet x (2 ^ j),
          (8 * (j : ℝ) * (1 + Real.log (j : ℝ))) / ((2 ^ (j - 1) : ℕ) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ((cutSet x (2 ^ j)).card : ℝ) *
          ((8 * (j : ℝ) * (1 + Real.log (j : ℝ))) / ((2 ^ (j - 1) : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((4 * 2 ^ (j - 1) : ℕ) : ℝ) *
          ((8 * (j : ℝ) * (1 + Real.log (j : ℝ))) / ((2 ^ (j - 1) : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 32 * (j : ℝ) * (1 + Real.log (j : ℝ)) := by
        have hpos : ((2 ^ (j - 1) : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hpos]; ring

/-- **Divergence of `∑ 1 / (j * (1 + log j))` via dyadic condensation:**
For any `k₀ ≥ 1` and `B : ℝ`, there exists `K : ℕ` with
`B < ∑ j ∈ Finset.Ico (2 ^ k₀ : ℕ) (2 ^ (k₀ + K)), (j * (1 + log j))⁻¹`. -/
lemma exists_iterLog_partial_sum_gt (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (B : ℝ) :
    ∃ K : ℕ, B < ∑ j ∈ Finset.Ico (2 ^ k₀ : ℕ) (2 ^ (k₀ + K)),
      ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹ := by
  -- On block `Ico (2^k) (2^(k+1))`, each of the `2^k` terms is `≥ (4 * 2^k * (k + 1))⁻¹`,
  -- so the block sum is `≥ (1/4) / (k + 1)`.
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hblock : ∀ k : ℕ, 1 ≤ k →
      (1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ ≤
        ∑ j ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹ := by
    intro k hk
    have hterm : ∀ j ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
        ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ * (2 * ((k + 1 : ℕ) : ℝ))⁻¹ ≤
          ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹ := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj1 : 1 ≤ j := le_trans (Nat.one_le_pow _ _ (by decide)) hj.1
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have h1 : (j : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hj.2.le
      have h2 : 1 + Real.log (j : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
        have hlog : Real.log (j : ℝ) ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
          Real.log_le_log hj_pos h1
        have hpow : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        rw [hpow] at hlog
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
        nlinarith
      rw [← mul_inv]
      refine inv_anti₀ (mul_pos hj_pos (by linarith [one_le_one_add_log hj1])) ?_
      exact mul_le_mul h1 h2 (by linarith [one_le_one_add_log hj1]) (by positivity)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ']; omega
    rw [hsub] at hsum
    have h2k : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
    have heq : ((2 ^ k : ℕ) : ℝ) * (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ * (2 * ((k + 1 : ℕ) : ℝ))⁻¹) =
        (1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [h2k]
      have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne, hne2]; ring
    linarith
  have hsplit : ∀ K : ℕ,
      ∑ k ∈ Finset.Ico k₀ (k₀ + K),
          ∑ j ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹ =
        ∑ j ∈ Finset.Ico (2 ^ k₀ : ℕ) (2 ^ (k₀ + K)), ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show k₀ + (K + 1) = (k₀ + K) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : k₀ ≤ k₀ + K), ih,
        Finset.sum_Ico_consecutive (f := fun j : ℕ => ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k₀ ≤ k₀ + K))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k₀ + K ≤ k₀ + K + 1))]
  -- Harmonic tail diverges: `¬ Summable (fun n : ℕ => ((n : ℝ))⁻¹)`.
  by_contra hall
  push Not at hall
  have htail_bdd : ∀ K : ℕ,
      ∑ k ∈ Finset.Ico k₀ (k₀ + K), ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 4 * max B 0 := by
    intro K
    have h1 : (1 / 4 : ℝ) * ∑ k ∈ Finset.Ico k₀ (k₀ + K), ((k + 1 : ℕ) : ℝ)⁻¹ ≤ B := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.Ico k₀ (k₀ + K), (1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹
          ≤ ∑ k ∈ Finset.Ico k₀ (k₀ + K),
              ∑ j ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹ :=
            Finset.sum_le_sum fun k hk => hblock k (by have := (Finset.mem_Ico.mp hk).1; omega)
        _ = ∑ j ∈ Finset.Ico (2 ^ k₀ : ℕ) (2 ^ (k₀ + K)), ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹ :=
            hsplit K
        _ ≤ B := hall K
    linarith [le_max_left B 0]
  have hsum_shift : Summable (fun m : ℕ => (((m + (k₀ + 1) : ℕ) : ℝ))⁻¹) := by
    refine summable_of_sum_range_le (c := 4 * max B 0) (fun m => by positivity) fun K => ?_
    have hbi : ∑ m ∈ Finset.range K, (((m + (k₀ + 1) : ℕ) : ℝ))⁻¹ =
        ∑ k ∈ Finset.Ico k₀ (k₀ + K), ((k + 1 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun m _ => k₀ + m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m₁ _ m₂ _ h; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k - k₀, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _; congr 1; push_cast; ring
    rw [hbi]; exact htail_bdd K
  have hsum_nat : Summable (fun n : ℕ => (n : ℝ)⁻¹) :=
    (summable_nat_add_iff (k₀ + 1)).mp hsum_shift
  exact Real.not_summable_natCast_inv hsum_nat

lemma iterLogMonomial_sub_mem_range_of_sameComp {m n : ℕ+} (h : SameComp m.1 n.1) :
    iterLogMonomial m - iterLogMonomial n ∈
      LinearMap.range iterLogSubCartierOp.toLinearMap := by
  have htelescope : ∀ (t : ℕ) (x : ℕ+),
      iterLogMonomial x - iterLogMonomial (shortcutStepPNat^[t] x) ∈
        LinearMap.range iterLogSubCartierOp.toLinearMap := by
    intro t
    induction t with
    | zero => intro x; simp only [Function.iterate_zero, id_eq, sub_self]; exact Submodule.zero_mem _
    | succ t ih =>
      intro x
      have h1 : iterLogMonomial x - iterLogMonomial (shortcutStepPNat x) ∈
          LinearMap.range iterLogSubCartierOp.toLinearMap :=
        ⟨iterLogMonomial x, by simp [iterLogSubCartierOp, iterLogCartierOp_monomial]⟩
      have h2 := ih (shortcutStepPNat x)
      rw [← Function.iterate_succ_apply] at h2
      simpa [sub_add_sub_cancel] using Submodule.add_mem _ h1 h2
  obtain ⟨i, j, hij⟩ := h
  have hEQ : shortcutStepPNat^[i] m = shortcutStepPNat^[j] n := by
    apply Subtype.ext
    change (shortcutStepPNat^[i] m).1 = (shortcutStepPNat^[j] n).1
    rw [shortcutStepPNat_iter_val, shortcutStepPNat_iter_val]; exact hij
  have hm := htelescope i m
  have hn := htelescope j n
  rw [hEQ] at hm
  simpa [sub_sub_sub_cancel_right] using Submodule.sub_mem _ hm hn

/-- **Unconditional Exact Polynomial Range on `IterLogDirichlet` (strictly larger than `𝒟_{-1}`!):**
A polynomial `p : ℕ+ →₀ ℂ` lies in `ran_{IterLogDirichlet}(I - Q)` if and only if its coefficient
sum vanishes on every positive `shortcutStep` component. -/
theorem iterLog_poly_mem_range_iff (p : ℕ+ →₀ ℂ) :
    iterLogEmbed p ∈ LinearMap.range iterLogSubCartierOp.toLinearMap ↔
      ∀ x : ℕ+, ∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m = 0 := by
  constructor
  · rintro ⟨f, hf⟩ x
    by_contra hne
    set Sx := ∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m
    have hSx_pos : 0 < ‖Sx‖ := norm_pos_iff.mpr hne
    have hrec := iterLog_coeff_recursion hf
    set U : ℕ := max 4 (p.support.sup (fun m : ℕ+ => m.1))
    set k₀ : ℕ := Nat.log 2 U + 1
    have hk₀_ge : 1 ≤ k₀ := by dsimp [k₀]; omega
    have h2k₀_ge : ∀ j : ℕ, 2 ^ k₀ ≤ j → (∀ m ∈ p.support, m.1 ≤ 2 ^ j) ∧ 2 ≤ j := by
      intro j hj
      have hU_lt : U < 2 ^ k₀ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) U
      have h2k_le : 2 ^ k₀ ≤ 2 ^ j := by
        have h1 : k₀ ≤ 2 ^ k₀ := Nat.le_of_lt (Nat.lt_two_pow_self)
        exact Nat.pow_le_pow_right (by decide) (le_trans h1 hj)
      refine ⟨fun m hm => ?_, ?_⟩
      · have hmU : m.1 ≤ U := (Finset.le_sup (f := fun m : ℕ+ => m.1) hm).trans (le_max_right _ _)
        omega
      · have : 2 ≤ 2 ^ k₀ := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by decide) hk₀_ge
        omega
    -- Per-cut Cauchy–Schwarz lower bound on `cutSet x.1 (2 ^ j)` for each `j ≥ 2 ^ k₀`.
    have hcut_lb : ∀ j : ℕ, 2 ^ k₀ ≤ j →
        (‖Sx‖ ^ 2 / 32) * ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹ ≤
          ∑ m ∈ cutSet x.1 (2 ^ j),
            if hm : 0 < m then ‖f ⟨m, hm⟩‖ ^ 2 else 0 := by
      intro j hj
      obtain ⟨hU_j, hj2⟩ := h2k₀_ge j hj
      have hflux := single_cut_poly_flux hrec x hU_j
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (cutSet x.1 (2 ^ j))
        (fun m => if hm : 0 < m then ‖f ⟨m, hm⟩‖ else 0)
        (fun m => (Real.sqrt (iterLogWeight m))⁻¹)
      have hprod_eq : ∑ m ∈ cutSet x.1 (2 ^ j),
          (if hm : 0 < m then ‖f ⟨m, hm⟩‖ else 0) * (Real.sqrt (iterLogWeight m))⁻¹ =
          ∑ m ∈ cutSet x.1 (2 ^ j), ‖iterLogToCoeff f m‖ := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (cutSet_subset_Icc x.1 (2 ^ j) hm)).1
        have hmpos : 0 < m := by omega
        simp only [hmpos, ↓reduceDIte, iterLogToCoeff, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      have hsq_eq1 : ∑ m ∈ cutSet x.1 (2 ^ j), (if hm : 0 < m then ‖f ⟨m, hm⟩‖ else 0) ^ 2 =
          ∑ m ∈ cutSet x.1 (2 ^ j), if hm : 0 < m then ‖f ⟨m, hm⟩‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
      have hsq_eq2 : ∑ m ∈ cutSet x.1 (2 ^ j), ((Real.sqrt (iterLogWeight m))⁻¹) ^ 2 =
          ∑ m ∈ cutSet x.1 (2 ^ j), (iterLogWeight m)⁻¹ := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (cutSet_subset_Icc x.1 (2 ^ j) hm)).1
        rw [inv_pow, Real.sq_sqrt (iterLogWeight_pos hm1).le]
      rw [hprod_eq, hsq_eq1, hsq_eq2] at hcs
      have hflux_sq : ‖Sx‖ ^ 2 ≤ (∑ m ∈ cutSet x.1 (2 ^ j), ‖iterLogToCoeff f m‖) ^ 2 := by
        have hnn : 0 ≤ ∑ m ∈ cutSet x.1 (2 ^ j), ‖iterLogToCoeff f m‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        nlinarith [norm_nonneg Sx]
      have hden_le := cutSet_inv_iterLogWeight_sum_le (x := x.1) hj2
      have hE_nn : 0 ≤ ∑ m ∈ cutSet x.1 (2 ^ j), if hm : 0 < m then ‖f ⟨m, hm⟩‖ ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hcombined : ‖Sx‖ ^ 2 ≤
          (∑ m ∈ cutSet x.1 (2 ^ j), if hm : 0 < m then ‖f ⟨m, hm⟩‖ ^ 2 else 0) *
            (32 * (j : ℝ) * (1 + Real.log (j : ℝ))) :=
        hflux_sq.trans (hcs.trans (mul_le_mul_of_nonneg_left hden_le hE_nn))
      have hpos_j : (0 : ℝ) < (j : ℝ) * (1 + Real.log (j : ℝ)) :=
        mul_pos (by exact_mod_cast (by omega : 0 < j)) (by linarith [one_le_one_add_log (by omega : 1 ≤ j)])
      have h32_pos : (0 : ℝ) < 32 * ((j : ℝ) * (1 + Real.log (j : ℝ))) := by positivity
      have hdiv := (div_le_iff₀ h32_pos).mpr (by linarith : ‖Sx‖ ^ 2 ≤
        (∑ m ∈ cutSet x.1 (2 ^ j), if hm : 0 < m then ‖f ⟨m, hm⟩‖ ^ 2 else 0) *
          (32 * ((j : ℝ) * (1 + Real.log (j : ℝ)))))
      have hrew : ‖Sx‖ ^ 2 / (32 * ((j : ℝ) * (1 + Real.log (j : ℝ)))) =
          (‖Sx‖ ^ 2 / 32) * ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹ := by
        field_simp [hpos_j.ne']
      linarith
    -- Sum over `j ∈ Ico (2^k₀) (2^(k₀ + K))` using pairwise disjointness of `cutSet x.1 (2^j)`.
    have hcoeff_pos : 0 < ‖Sx‖ ^ 2 / 32 := by positivity
    obtain ⟨K, hK⟩ := exists_iterLog_partial_sum_gt k₀ hk₀_ge (‖f‖ ^ 2 / (‖Sx‖ ^ 2 / 32))
    let J := Finset.Ico (2 ^ k₀ : ℕ) (2 ^ (k₀ + K))
    have hdisj : (J : Set ℕ).PairwiseDisjoint (fun j => cutSet x.1 (2 ^ j)) := by
      intro j₁ _ j₂ _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact cutSet_disjoint_of_two_mul_le'
          (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hlt)
      · exact (cutSet_disjoint_of_two_mul_le'
          (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hgt)).symm
    have hsum_le_norm :
        ∑ j ∈ J, (∑ m ∈ cutSet x.1 (2 ^ j), if hm : 0 < m then ‖f ⟨m, hm⟩‖ ^ 2 else 0) ≤
          ‖f‖ ^ 2 := by
      rw [← Finset.sum_biUnion hdisj, norm_sq_eq_tsum_L2N f]
      let S := J.biUnion (fun j => cutSet x.1 (2 ^ j))
      have hS_pos : ∀ m ∈ S, 0 < m := by
        intro m hm
        rcases Finset.mem_biUnion.mp hm with ⟨j, _, hmj⟩
        have := (Finset.mem_Icc.mp (cutSet_subset_Icc x.1 (2 ^ j) hmj)).1; omega
      let S_pnat : Finset ℕ+ := S.attach.image (fun m => ⟨m.1, hS_pos m.1 m.2⟩)
      have heq : ∑ m ∈ S, (if hm : 0 < m then ‖f ⟨m, hm⟩‖ ^ 2 else 0) =
          ∑ m ∈ S_pnat, ‖f m‖ ^ 2 := by
        refine Finset.sum_bij (fun m hm => (⟨m, hS_pos m hm⟩ : ℕ+)) ?_ ?_ ?_ ?_
        · intro m hm
          exact Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩
        · intro m₁ _ m₂ _ h; exact congrArg Subtype.val h
        · intro m hm
          rcases Finset.mem_image.mp hm with ⟨⟨a, ha⟩, _, rfl⟩
          exact ⟨a, ha, rfl⟩
        · intro m hm; simp [hS_pos m hm]
      rw [heq]
      exact (summable_norm_sq_L2N f).sum_le_tsum S_pnat (fun _ _ => sq_nonneg _)
    have hlb : (‖Sx‖ ^ 2 / 32) * ∑ j ∈ J, ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹ ≤ ‖f‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun j hj => hcut_lb j (Finset.mem_Ico.mp hj).1).trans hsum_le_norm
    have hgt : ‖f‖ ^ 2 < (‖Sx‖ ^ 2 / 32) * ∑ j ∈ J, ((j : ℝ) * (1 + Real.log (j : ℝ)))⁻¹ := by
      have := mul_lt_mul_of_pos_left hK hcoeff_pos
      rwa [mul_div_cancel₀ _ hcoeff_pos.ne'] at this
    linarith
  · intro hzero
    let rep (m : ℕ+) : ℕ+ :=
      if h : (p.support.filter (fun y => SameComp y.1 m.1)).Nonempty then
        (p.support.filter (fun y => SameComp y.1 m.1)).min' h
      else m
    have hrep_comp : ∀ m ∈ p.support, SameComp m.1 (rep m).1 := by
      intro m hm
      have hne : (p.support.filter (fun y => SameComp y.1 m.1)).Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨hm, sameComp_refl m.1⟩⟩
      simp only [rep, hne, ↓reduceDIte]
      exact sameComp_symm (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hrep_eq : ∀ m ∈ p.support, ∀ c : ℕ+,
        rep m = c ↔ (c = rep c ∧ c ∈ p.support ∧ SameComp m.1 c.1) := by
      intro m hm c
      have hne_m : (p.support.filter (fun y => SameComp y.1 m.1)).Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨hm, sameComp_refl m.1⟩⟩
      have hclass : ∀ y₁ y₂ : ℕ+, SameComp y₁.1 y₂.1 →
          p.support.filter (fun y => SameComp y.1 y₁.1) =
            p.support.filter (fun y => SameComp y.1 y₂.1) := by
        intro y₁ y₂ h12; ext y; simp only [Finset.mem_filter]
        exact and_congr_right fun _ =>
          ⟨fun h => sameComp_trans h h12, fun h => sameComp_trans h (sameComp_symm h12)⟩
      constructor
      · intro hmc; subst hmc
        have hmem_rep : rep m ∈ p.support.filter (fun y => SameComp y.1 m.1) := by
          simp only [rep, hne_m, ↓reduceDIte]; exact Finset.min'_mem _ hne_m
        have hcomp_mr : SameComp m.1 (rep m).1 := sameComp_symm (Finset.mem_filter.mp hmem_rep).2
        have hfilt_eq := hclass (rep m) m (sameComp_symm hcomp_mr)
        refine ⟨?_, (Finset.mem_filter.mp hmem_rep).1, hcomp_mr⟩
        have hne_r : (p.support.filter (fun y => SameComp y.1 (rep m).1)).Nonempty := by
          rw [hfilt_eq]; exact hne_m
        have h1 : rep m = (p.support.filter (fun y => SameComp y.1 m.1)).min' hne_m := dif_pos hne_m
        have h2 : rep (rep m) = (p.support.filter (fun y => SameComp y.1 (rep m).1)).min' hne_r := dif_pos hne_r
        rw [h2]; refine h1.trans ?_; congr 1; exact hfilt_eq.symm
      · rintro ⟨hcr, hc_supp, hmc⟩
        have hfilt_eq := hclass m c hmc
        have hne_c : (p.support.filter (fun y => SameComp y.1 c.1)).Nonempty :=
          ⟨c, Finset.mem_filter.mpr ⟨hc_supp, sameComp_refl c.1⟩⟩
        rw [hcr]; dsimp only [rep]; simp only [hne_m, hne_c, ↓reduceDIte]; congr 1
    have hsplit : iterLogEmbed p =
        (∑ m ∈ p.support, p m • (iterLogMonomial m - iterLogMonomial (rep m))) +
        (∑ m ∈ p.support, p m • iterLogMonomial (rep m)) := by
      unfold iterLogEmbed; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [smul_sub, sub_add_cancel]
    have hsecond_zero : ∑ m ∈ p.support, p m • iterLogMonomial (rep m) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := rep) (t := p.support.image rep)
        (fun m hm => Finset.mem_image_of_mem rep hm)]
      refine Finset.sum_eq_zero fun c hc => ?_
      rcases Finset.mem_image.mp hc with ⟨m₀, hm₀, rfl⟩
      have hfib : p.support.filter (fun m => rep m = rep m₀) =
          p.support.filter (fun m => SameComp m.1 (rep m₀).1) := by
        ext m; simp only [Finset.mem_filter]
        refine and_congr_right fun hm => ?_
        have h1 := (hrep_eq m₀ hm₀ (rep m₀)).mp rfl
        rw [hrep_eq m hm (rep m₀)]
        exact ⟨fun h => h.2.2, fun h => ⟨h1.1, h1.2.1, h⟩⟩
      rw [hfib]
      have hpull : ∑ m ∈ p.support.filter (fun m => SameComp m.1 (rep m₀).1),
          p m • iterLogMonomial (rep m) =
          (∑ m ∈ p.support.filter (fun m => SameComp m.1 (rep m₀).1), p m) •
            iterLogMonomial (rep m₀) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := Finset.mem_filter.mp hm
        have h1 := (hrep_eq m₀ hm₀ (rep m₀)).mp rfl
        rw [(hrep_eq m hm'.1 (rep m₀)).mpr ⟨h1.1, h1.2.1, hm'.2⟩]
      rw [hpull, hzero (rep m₀), zero_smul]
    rw [hsplit, hsecond_zero, add_zero]
    exact Submodule.sum_mem _ fun m hm =>
      Submodule.smul_mem _ (p m) (iterLogMonomial_sub_mem_range_of_sameComp (hrep_comp m hm))

/-- **No monomial lies in `ran_{IterLogDirichlet}(I - Q)` (unconditional).** -/
theorem iterLog_dirMonomial_not_mem_range (n : ℕ+) :
    iterLogMonomial n ∉ LinearMap.range iterLogSubCartierOp.toLinearMap := by
  have hembed : iterLogEmbed (Finsupp.single n 1) = iterLogMonomial n := by simp [iterLogEmbed]
  rw [← hembed, iterLog_poly_mem_range_iff]
  intro h
  have h1 := h n
  have hfilt : (Finsupp.single n (1 : ℂ)).support.filter (fun m => SameComp m.1 n.1) = {n} := by
    ext m
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finsupp.single_apply, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, _⟩; by_contra hne; exact hm (if_neg (Ne.symm hne))
    · rintro rfl; exact ⟨by simp, sameComp_refl m.1⟩
  rw [hfilt, Finset.sum_singleton, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

/-- **Unconditional Collatz equivalence on `IterLogDirichlet` (strictly larger than `𝒟_{-1}`):** -/
theorem collatz_reachesOne_iff_mem_range_iterLog (n : ℕ+) :
    (∃ j : ℕ, Collatz.step^[j] n.1 = 1) ↔
      (iterLogMonomial n - iterLogMonomial 1) ∈
        LinearMap.range iterLogSubCartierOp.toLinearMap := by
  have hcomp_iff : (∃ j : ℕ, Collatz.step^[j] n.1 = 1) ↔ SameComp n.1 1 :=
    ⟨fun ⟨j, hj⟩ => sameComp_of_collatz_iter n.2 hj,
     fun h => step_reachesOne_of_shortcut_reachesOne (sameComp_one_iff_reachesOne.mp h)⟩
  rw [hcomp_iff]
  constructor
  · intro h; exact iterLogMonomial_sub_mem_range_of_sameComp (m := n) (n := 1) h
  · intro hmem
    by_contra hsep
    let p : ℕ+ →₀ ℂ := Finsupp.single n 1 - Finsupp.single 1 1
    have hne : n ≠ 1 := fun h => hsep (by rw [h]; exact sameComp_refl 1)
    have hsupp : p.support = {n, 1} := by
      ext m
      simp only [p, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : m = n
      · subst h1; simp [hne, hne.symm]
      · by_cases h2 : m = 1
        · subst h2; simp [hne]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    have hembed : iterLogEmbed p = iterLogMonomial n - iterLogMonomial 1 := by
      unfold iterLogEmbed; rw [hsupp, Finset.sum_pair hne]
      simp [p, hne, hne.symm, sub_eq_add_neg]
    rw [← hembed, iterLog_poly_mem_range_iff] at hmem
    have hfilt : p.support.filter (fun m => SameComp m.1 n.1) = {n} := by
      rw [hsupp]; ext m; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hc⟩
        · rfl
        · exact (hsep (sameComp_symm hc)).elim
      · rintro rfl; exact ⟨Or.inl rfl, sameComp_refl m.1⟩
    have hzero := hmem n
    rw [hfilt, Finset.sum_singleton] at hzero
    have hpn : p n = 1 := by simp [p, hne.symm]
    rw [hpn] at hzero
    exact one_ne_zero hzero

/-! ## Section 2: Unconditional Non-Closedness of `ran(I - Q)` for All `η ≥ -1` and `IterLogDirichlet` -/

/-- Backward orbit tree `T_r = {m : ℕ+ | ∃ k, shortcutStepPNat^[k] m = r}` of a vertex `r`. -/
def invTree (r : ℕ+) : Set ℕ+ :=
  {m : ℕ+ | ∃ k : ℕ, shortcutStepPNat^[k] m = r}

/-- Restricting any `f ∈ L2N` to a subset `S ⊆ ℕ+` stays in `L2N`. -/
lemma restrictL2N_memℓp (S : Set ℕ+) (f : L2N) : Memℓp (fun m : ℕ+ => if m ∈ S then f m else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (summable_norm_sq_L2N f)
  split_ifs <;> simp

noncomputable def restrictL2N (S : Set ℕ+) (f : L2N) : L2N :=
  ⟨fun m => if m ∈ S then f m else 0, restrictL2N_memℓp S f⟩

@[simp] lemma restrictL2N_apply (S : Set ℕ+) (f : L2N) (m : ℕ+) :
    restrictL2N S f m = if m ∈ S then f m else 0 := rfl

/-- Helper: backward-tree membership behavior across a single step `m ↦ shortcutStepPNat m`. -/
private lemma invTree_step_iff {r m : ℕ+}
    (hnp : ∀ k : ℕ, 1 ≤ k → shortcutStepPNat^[k] r ≠ r) :
    (m ∈ invTree r ∧ shortcutStepPNat m ∉ invTree r) ↔ m = r := by
  constructor
  · rintro ⟨⟨k, hk⟩, hnot⟩
    cases k with
    | zero => simpa using hk
    | succ k =>
      exfalso; apply hnot
      exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
  · rintro rfl
    refine ⟨⟨0, rfl⟩, ?_⟩
    rintro ⟨k, hk⟩
    exact hnp (k + 1) (by omega) (by rwa [Function.iterate_succ_apply])

private lemma invTree_of_step_mem {r m : ℕ+} (h : shortcutStepPNat m ∈ invTree r) :
    m ∈ invTree r := by
  rcases h with ⟨k, hk⟩
  exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- **Unconditional kernel vanishing off periodic orbits on `𝒟_η` (`η ≥ -1`):**
Every fixed vector `f ∈ ker(I - Q)` vanishes at every non-periodic `r : ℕ+`. -/
theorem kernel_vanishes_off_cycle {η : ℝ} (hη : -1 ≤ η) {f : L2N}
    (hf : subCartierOp η f = 0) {r : ℕ+}
    (hnp : ∀ k : ℕ, 1 ≤ k → shortcutStepPNat^[k] r ≠ r) :
    f r = 0 := by
  by_contra hne
  let g : L2N := restrictL2N (invTree r) f
  let s : ℕ+ := shortcutStepPNat r
  have hs_not : s ∉ invTree r := (invTree_step_iff hnp).mpr rfl |>.2
  have hsub_eq : subCartierOp η g =
      (-(((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ)⁻¹ * f r)) • dirMonomial η s := by
    ext q
    have hq_lhs : (subCartierOp η g) q = g q - cartierRaw η g q := by
      change ((ContinuousLinearMap.id ℂ L2N - cartierOp η) g) q = _
      simp [cartierOp_apply]
    have hq_f : f q - cartierRaw η f q = 0 := by
      have := congrArg (fun v : L2N => v q) hf
      change f q - cartierRaw η f q = 0 at this
      exact this
    rw [hq_lhs, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, dirMonomial_apply]
    by_cases hqs : q = s
    · subst hqs
      simp only [↓reduceIte, g, restrictL2N_apply, hs_not]
      unfold cartierRaw
      simp only [restrictL2N_apply]
      have hpre_e : evenPred s ∈ invTree r ↔ evenPred s = r :=
        ⟨fun he => (invTree_step_iff hnp).mp ⟨he, by rwa [shortcutStepPNat_evenPred]⟩,
         fun he => by rw [he]; exact ⟨0, rfl⟩⟩
      have hpre_o : ∀ h3 : s.1 % 3 = 2, oddPred s ∈ invTree r ↔ oddPred s = r := fun h3 =>
        ⟨fun ho => (invTree_step_iff hnp).mp ⟨ho, by rwa [shortcutStepPNat_oddPred h3]⟩,
         fun ho => by rw [ho]; exact ⟨0, rfl⟩⟩
      by_cases he : Even r.1
      · have hev : evenPred s = r := by
          apply PNat.eq; change 2 * shortcutStep r.1 = r.1
          rcases he with ⟨k, hk⟩
          have : shortcutStep r.1 = k := by simp [shortcutStep, show Even r.1 from ⟨k, hk⟩]; omega
          omega
        have h2s : 2 * s.1 = r.1 := by have := congrArg Subtype.val hev; rwa [evenPred_val] at this
        have ho_ne : ∀ h3 : s.1 % 3 = 2, oddPred s ≠ r := fun h3 heq =>
          evenPred_ne_oddPred s s h3 (hev.trans heq.symm)
        rw [if_pos (hpre_e.mpr hev), hev, h2s]
        by_cases h3 : s.1 % 3 = 2
        · rw [if_pos h3, if_neg (mt (hpre_o h3).mp (ho_ne h3))]; ring
        · rw [if_neg h3]; ring
      · have hsc : s.1 = (3 * r.1 + 1) / 2 := by
          change shortcutStep r.1 = _; simp [shortcutStep, he]
        have hr2 : r.1 % 2 = 1 := by rw [Nat.even_iff] at he; omega
        have h3 : s.1 % 3 = 2 := by omega
        have hod : oddPred s = r := by
          apply PNat.eq; change (oddPred s).1 = r.1; rw [oddPred_val h3]; omega
        have h3s : (2 * s.1 - 1) / 3 = r.1 := by
          have := congrArg Subtype.val hod; rwa [oddPred_val h3] at this
        have he_ne : evenPred s ≠ r := fun heq =>
          evenPred_ne_oddPred s s h3 (heq.trans hod.symm)
        rw [if_neg (mt hpre_e.mp he_ne), if_pos h3, if_pos ((hpre_o h3).mpr hod), hod, h3s]; ring
    · simp only [hqs, ↓reduceIte, mul_zero]
      by_cases hq_mem : q ∈ invTree r
      · have he_mem : evenPred q ∈ invTree r :=
          invTree_of_step_mem (by rwa [shortcutStepPNat_evenPred])
        have ho_mem : ∀ h3 : q.1 % 3 = 2, oddPred q ∈ invTree r := fun h3 =>
          invTree_of_step_mem (by rwa [shortcutStepPNat_oddPred h3])
        have hcart : cartierRaw η g q = cartierRaw η f q := by
          unfold cartierRaw; simp only [g, restrictL2N_apply, he_mem, ↓reduceIte]
          by_cases h3 : q.1 % 3 = 2
          · simp [h3, ho_mem h3]
          · simp [h3]
        simp only [g, restrictL2N_apply, hq_mem, ↓reduceIte]
        rw [hcart]; exact hq_f
      · have he_not : evenPred q ∉ invTree r := by
          intro he
          have heq : evenPred q = r :=
            (invTree_step_iff hnp).mp ⟨he, by rwa [shortcutStepPNat_evenPred]⟩
          exact hqs (by rw [← shortcutStepPNat_evenPred q, heq])
        have ho_not : ∀ h3 : q.1 % 3 = 2, oddPred q ∉ invTree r := by
          intro h3 ho
          have heq : oddPred q = r :=
            (invTree_step_iff hnp).mp ⟨ho, by rwa [shortcutStepPNat_oddPred h3]⟩
          exact hqs (by rw [← shortcutStepPNat_oddPred h3, heq])
        simp only [g, restrictL2N_apply, hq_mem, ↓reduceIte]
        unfold cartierRaw
        simp only [restrictL2N_apply, he_not, ↓reduceIte, mul_zero, zero_add]
        by_cases h3 : q.1 % 3 = 2
        · simp [h3, ho_not h3]
        · simp [h3]
  have hc_ne : -(((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ)⁻¹ * f r) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ?_) hne)
    exact_mod_cast (Real.sqrt_pos.mpr (dirWeight_pos η r.2)).ne'
  have hmem : dirMonomial η s ∈ LinearMap.range (subCartierOp η).toLinearMap := by
    refine ⟨(-(((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ)⁻¹ * f r))⁻¹ • g, ?_⟩
    change subCartierOp η _ = _
    rw [map_smul, hsub_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  exact dirMonomial_not_mem_range hη s hmem

/-- **Unconditional kernel vanishing off periodic orbits on `IterLogDirichlet`:** -/
theorem iterLog_kernel_vanishes_off_cycle {f : L2N}
    (hf : iterLogSubCartierOp f = 0) {r : ℕ+}
    (hnp : ∀ k : ℕ, 1 ≤ k → shortcutStepPNat^[k] r ≠ r) :
    f r = 0 := by
  by_contra hne
  let g : L2N := restrictL2N (invTree r) f
  let s : ℕ+ := shortcutStepPNat r
  have hs_not : s ∉ invTree r := (invTree_step_iff hnp).mpr rfl |>.2
  have hsub_eq : iterLogSubCartierOp g =
      (-(((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ)⁻¹ * f r)) • iterLogMonomial s := by
    ext q
    have hq_lhs : (iterLogSubCartierOp g) q = g q - iterLogCartierRaw g q := by
      change ((ContinuousLinearMap.id ℂ L2N - iterLogCartierOp) g) q = _
      simp [iterLogCartierOp_apply]
    have hq_f : f q - iterLogCartierRaw f q = 0 := by
      have := congrArg (fun v : L2N => v q) hf
      change f q - iterLogCartierRaw f q = 0 at this
      exact this
    rw [hq_lhs, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, iterLogMonomial_apply]
    by_cases hqs : q = s
    · subst hqs
      simp only [↓reduceIte, g, restrictL2N_apply, hs_not]
      unfold iterLogCartierRaw
      simp only [restrictL2N_apply]
      have hpre_e : evenPred s ∈ invTree r ↔ evenPred s = r :=
        ⟨fun he => (invTree_step_iff hnp).mp ⟨he, by rwa [shortcutStepPNat_evenPred]⟩,
         fun he => by rw [he]; exact ⟨0, rfl⟩⟩
      have hpre_o : ∀ h3 : s.1 % 3 = 2, oddPred s ∈ invTree r ↔ oddPred s = r := fun h3 =>
        ⟨fun ho => (invTree_step_iff hnp).mp ⟨ho, by rwa [shortcutStepPNat_oddPred h3]⟩,
         fun ho => by rw [ho]; exact ⟨0, rfl⟩⟩
      by_cases he : Even r.1
      · have hev : evenPred s = r := by
          apply PNat.eq; change 2 * shortcutStep r.1 = r.1
          rcases he with ⟨k, hk⟩
          have : shortcutStep r.1 = k := by simp [shortcutStep, show Even r.1 from ⟨k, hk⟩]; omega
          omega
        have h2s : 2 * s.1 = r.1 := by have := congrArg Subtype.val hev; rwa [evenPred_val] at this
        have ho_ne : ∀ h3 : s.1 % 3 = 2, oddPred s ≠ r := fun h3 heq =>
          evenPred_ne_oddPred s s h3 (hev.trans heq.symm)
        rw [if_pos (hpre_e.mpr hev), hev, h2s]
        by_cases h3 : s.1 % 3 = 2
        · rw [if_pos h3, if_neg (mt (hpre_o h3).mp (ho_ne h3))]; ring
        · rw [if_neg h3]; ring
      · have hsc : s.1 = (3 * r.1 + 1) / 2 := by
          change shortcutStep r.1 = _; simp [shortcutStep, he]
        have hr2 : r.1 % 2 = 1 := by rw [Nat.even_iff] at he; omega
        have h3 : s.1 % 3 = 2 := by omega
        have hod : oddPred s = r := by
          apply PNat.eq; change (oddPred s).1 = r.1; rw [oddPred_val h3]; omega
        have h3s : (2 * s.1 - 1) / 3 = r.1 := by
          have := congrArg Subtype.val hod; rwa [oddPred_val h3] at this
        have he_ne : evenPred s ≠ r := fun heq =>
          evenPred_ne_oddPred s s h3 (heq.trans hod.symm)
        rw [if_neg (mt hpre_e.mp he_ne), if_pos h3, if_pos ((hpre_o h3).mpr hod), hod, h3s]; ring
    · simp only [hqs, ↓reduceIte, mul_zero]
      by_cases hq_mem : q ∈ invTree r
      · have he_mem : evenPred q ∈ invTree r :=
          invTree_of_step_mem (by rwa [shortcutStepPNat_evenPred])
        have ho_mem : ∀ h3 : q.1 % 3 = 2, oddPred q ∈ invTree r := fun h3 =>
          invTree_of_step_mem (by rwa [shortcutStepPNat_oddPred h3])
        have hcart : iterLogCartierRaw g q = iterLogCartierRaw f q := by
          unfold iterLogCartierRaw; simp only [g, restrictL2N_apply, he_mem, ↓reduceIte]
          by_cases h3 : q.1 % 3 = 2
          · simp [h3, ho_mem h3]
          · simp [h3]
        simp only [g, restrictL2N_apply, hq_mem, ↓reduceIte]
        rw [hcart]; exact hq_f
      · have he_not : evenPred q ∉ invTree r := fun he =>
          hqs (by rw [← shortcutStepPNat_evenPred q,
            (invTree_step_iff hnp).mp ⟨he, by rwa [shortcutStepPNat_evenPred]⟩])
        have ho_not : ∀ h3 : q.1 % 3 = 2, oddPred q ∉ invTree r := fun h3 ho =>
          hqs (by rw [← shortcutStepPNat_oddPred h3,
            (invTree_step_iff hnp).mp ⟨ho, by rwa [shortcutStepPNat_oddPred h3]⟩])
        simp only [g, restrictL2N_apply, hq_mem, ↓reduceIte]
        unfold iterLogCartierRaw
        simp only [restrictL2N_apply, he_not, ↓reduceIte, mul_zero, zero_add]
        by_cases h3 : q.1 % 3 = 2
        · simp [h3, ho_not h3]
        · simp [h3]
  have hc_ne : -(((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ)⁻¹ * f r) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ?_) hne)
    exact_mod_cast (Real.sqrt_pos.mpr (iterLogWeight_pos r.2)).ne'
  have hmem : iterLogMonomial s ∈ LinearMap.range iterLogSubCartierOp.toLinearMap := by
    refine ⟨(-(((Real.sqrt (iterLogWeight r.1) : ℝ) : ℂ)⁻¹ * f r))⁻¹ • g, ?_⟩
    change iterLogSubCartierOp _ = _
    rw [map_smul, hsub_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  exact iterLog_dirMonomial_not_mem_range s hmem

/-! ### Greedy balanced parity words and arbitrarily long off-cycle paths in `C(1)` -/

/-- Greedy balanced odd-step count keeping `3^(oddCount j) / 2^j ∈ [1/2, 3/2]`. -/
def balancedOddCount : ℕ → ℕ
  | 0 => 0
  | j + 1 => if 3 ^ balancedOddCount j ≤ 2 ^ j then balancedOddCount j + 1 else balancedOddCount j

/-- Parity bit (`true` = odd, `false` = even) of step `j` in the balanced word. -/
def balancedParity (j : ℕ) : Bool :=
  decide (3 ^ balancedOddCount j ≤ 2 ^ j)

lemma balancedOddCount_bounds (j : ℕ) :
    2 ^ j ≤ 2 * 3 ^ balancedOddCount j ∧ 2 * 3 ^ balancedOddCount j ≤ 3 * 2 ^ j := by
  induction j with
  | zero => simp [balancedOddCount]
  | succ j ih =>
    simp only [balancedOddCount]
    split_ifs with h
    · rw [pow_succ', pow_succ']; omega
    · rw [pow_succ']; omega

/-- Dyadic cylinder lifting: for any parity sequence `p : ℕ → Bool` and length `L`, there exist
a residue `c < 2^L` and affine constants `B : ℕ → ℕ` such that for every `x ≡ c [MOD 2^L]`
and every `j ≤ L`, `2^j * shortcutStep^[j] x = 3^(odd_p j) * x + B j`. -/
private lemma exists_dyadic_word_affine (p : ℕ → Bool) (L : ℕ) :
    ∃ (c : ℕ) (A B : ℕ → ℕ),
      (∀ j ≤ L, A j = 3 ^ ((Finset.range j).filter (fun i => p i = true)).card) ∧
      (∀ x : ℕ, (2 : ℤ) ^ L ∣ (x : ℤ) - (c : ℤ) →
        ∀ j ≤ L, 2 ^ j * shortcutStep^[j] x = A j * x + B j) := by
  induction L with
  | zero =>
    refine ⟨0, fun _ => 1, fun _ => 0, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0; simp
    · intro x _ j hj
      have hj0 : j = 0 := by omega
      subst hj0; simp
  | succ L ih =>
    obtain ⟨c, A, B, hA, haff⟩ := ih
    -- Check the parity of `shortcutStep^[L] c` vs `p L`.
    -- Adding `2^L` to `c` flips `shortcutStep^[L]` by `A L = 3^o` (odd!), hence flips its parity!
    have hAL_odd : A L % 2 = 1 := by
      rw [hA L le_rfl, Nat.pow_mod]; simp
    have hdiv_c : 2 ^ L * shortcutStep^[L] c = A L * c + B L :=
      haff c (by simp) L le_rfl
    let c' : ℕ := if decide (shortcutStep^[L] c % 2 = 1) = p L then c else c + 2 ^ L
    have hc'_mod : (2 : ℤ) ^ L ∣ (c' : ℤ) - (c : ℤ) := by
      dsimp only [c']; split_ifs
      · simp
      · push_cast; ring_nf; exact dvd_refl _
    have hpar_c' : ∀ x : ℕ, (2 : ℤ) ^ (L + 1) ∣ (x : ℤ) - (c' : ℤ) →
        decide (shortcutStep^[L] x % 2 = 1) = p L := by
      intro x hx
      have hxL : (2 : ℤ) ^ L ∣ (x : ℤ) - (c : ℤ) := by
        have h1 : (2 : ℤ) ^ L ∣ (x : ℤ) - (c' : ℤ) :=
          dvd_trans (pow_dvd_pow 2 (Nat.le_succ L)) hx
        have h2 := dvd_add h1 hc'_mod
        simpa [sub_add_sub_cancel] using h2
      have hxe := haff x hxL L le_rfl
      have hce' := haff c' hc'_mod L le_rfl
      -- `(2^L) * (shortcutStep^[L] x - shortcutStep^[L] c') = A L * (x - c')`, divisible by `2^(L+1)`.
      have hdiff_even : (2 : ℤ) ∣ (shortcutStep^[L] x : ℤ) - (shortcutStep^[L] c' : ℤ) := by
        rcases hx with ⟨q, hq⟩
        have hZ : ((2 : ℤ) ^ L) * ((shortcutStep^[L] x : ℤ) - (shortcutStep^[L] c' : ℤ)) =
            (A L : ℤ) * ((x : ℤ) - (c' : ℤ)) := by
          have h1 : ((2 : ℤ) ^ L) * (shortcutStep^[L] x : ℤ) = (A L : ℤ) * (x : ℤ) + (B L : ℤ) := by
            exact_mod_cast hxe
          have h2 : ((2 : ℤ) ^ L) * (shortcutStep^[L] c' : ℤ) = (A L : ℤ) * (c' : ℤ) + (B L : ℤ) := by
            exact_mod_cast hce'
          linarith
        rw [hq, pow_succ'] at hZ
        have hZ2 : (2 : ℤ) ^ L * ((shortcutStep^[L] x : ℤ) - (shortcutStep^[L] c' : ℤ)) =
            (2 : ℤ) ^ L * (2 * ((A L : ℤ) * q)) := by linarith
        have hcancel := mul_left_cancel₀ (by positivity : ((2 : ℤ) ^ L) ≠ 0) hZ2
        exact ⟨(A L : ℤ) * q, hcancel⟩
      have hmod_eq : shortcutStep^[L] x % 2 = shortcutStep^[L] c' % 2 := by
        rcases hdiff_even with ⟨t, ht⟩; omega
      rw [hmod_eq]
      dsimp only [c']
      split_ifs with h
      · exact h
      · -- `shortcutStep^[L] (c + 2^L) = shortcutStep^[L] c + A L`, which flips parity!
        have hstep_plus : 2 ^ L * shortcutStep^[L] (c + 2 ^ L) =
            2 ^ L * (shortcutStep^[L] c + A L) := by
          have h1 := haff (c + 2 ^ L) (by push_cast; ring_nf; exact dvd_refl _) L le_rfl
          linarith
        have hsc_plus : shortcutStep^[L] (c + 2 ^ L) = shortcutStep^[L] c + A L :=
          Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos L) hstep_plus
        rw [hsc_plus]
        cases hpL : p L with
        | true =>
          rw [hpL] at h
          have hc0 : shortcutStep^[L] c % 2 = 0 := by
            have : ¬ (shortcutStep^[L] c % 2 = 1) := by simpa using h
            omega
          simp [show (shortcutStep^[L] c + A L) % 2 = 1 by omega]
        | false =>
          rw [hpL] at h
          have hc1 : shortcutStep^[L] c % 2 = 1 := by simpa using h
          simp [show (shortcutStep^[L] c + A L) % 2 = 0 by omega]
    let A' (j : ℕ) : ℕ := if j ≤ L then A j else if p L = true then 3 * A L else A L
    let B' (j : ℕ) : ℕ := if j ≤ L then B j else if p L = true then 3 * B L + 2 ^ L else B L
    refine ⟨c', A', B', ?_, ?_⟩
    · intro j hj
      by_cases hjL : j ≤ L
      · simp only [A', hjL, ↓reduceIte]; exact hA j hjL
      · have hj_eq : j = L + 1 := by omega
        subst hj_eq
        simp only [A', show ¬ (L + 1 ≤ L) by omega, ↓reduceIte, Finset.range_add_one,
          Finset.filter_insert]
        split_ifs with hp
        · rw [Finset.card_insert_of_notMem (by simp), pow_succ', hA L le_rfl]
        · exact hA L le_rfl
    · intro x hx j hj
      have hxL : (2 : ℤ) ^ L ∣ (x : ℤ) - (c : ℤ) := by
        have h1 := dvd_trans (pow_dvd_pow 2 (Nat.le_succ L)) hx
        simpa [sub_add_sub_cancel] using dvd_add h1 hc'_mod
      by_cases hjL : j ≤ L
      · simp only [A', B', hjL, ↓reduceIte]; exact haff x hxL j hjL
      · have hj_eq : j = L + 1 := by omega
        subst hj_eq
        simp only [A', B', show ¬ (L + 1 ≤ L) by omega, ↓reduceIte]
        have hL := haff x hxL L le_rfl
        have hpar := hpar_c' x hx
        rw [Function.iterate_succ_apply']
        split_ifs with hp
        · rw [hp] at hpar
          have hmod1 : shortcutStep^[L] x % 2 = 1 := by simpa using hpar
          have hodd : ¬ Even (shortcutStep^[L] x) := by rw [Nat.even_iff]; omega
          have hsc : shortcutStep (shortcutStep^[L] x) = (3 * shortcutStep^[L] x + 1) / 2 := by
            simp [shortcutStep, hodd]
          have h2sc : 2 * shortcutStep (shortcutStep^[L] x) = 3 * shortcutStep^[L] x + 1 := by
            rw [hsc]; omega
          rw [pow_succ']
          calc 2 * 2 ^ L * shortcutStep (shortcutStep^[L] x)
              = 2 ^ L * (2 * shortcutStep (shortcutStep^[L] x)) := by ring
            _ = 2 ^ L * (3 * shortcutStep^[L] x + 1) := by rw [h2sc]
            _ = 3 * (2 ^ L * shortcutStep^[L] x) + 2 ^ L := by ring
            _ = 3 * (A L * x + B L) + 2 ^ L := by rw [hL]
            _ = 3 * A L * x + (3 * B L + 2 ^ L) := by ring
        · have hpF : p L = false := by cases h : p L <;> simp_all
          rw [hpF] at hpar
          have hmod0 : ¬ shortcutStep^[L] x % 2 = 1 := by simpa using hpar
          have heven : Even (shortcutStep^[L] x) := by rw [Nat.even_iff]; omega
          have h2sc : 2 * shortcutStep (shortcutStep^[L] x) = shortcutStep^[L] x := by
            simp only [shortcutStep, heven, ↓reduceIte]; rcases heven with ⟨k, hk⟩; omega
          calc 2 ^ (L + 1) * shortcutStep (shortcutStep^[L] x)
              = 2 ^ L * (2 * shortcutStep (shortcutStep^[L] x)) := by rw [pow_succ']; ring
            _ = 2 ^ L * shortcutStep^[L] x := by rw [h2sc]
            _ = A L * x + B L := hL

lemma balancedOddCount_eq_filter_card (j : ℕ) :
    balancedOddCount j = ((Finset.range j).filter (fun i => balancedParity i = true)).card := by
  induction j with
  | zero => simp [balancedOddCount]
  | succ j ih =>
    simp only [balancedOddCount, Finset.range_add_one, Finset.filter_insert]
    have hp : balancedParity j = true ↔ 3 ^ balancedOddCount j ≤ 2 ^ j := by simp [balancedParity]
    by_cases h : 3 ^ balancedOddCount j ≤ 2 ^ j
    · rw [if_pos h, if_pos (hp.mpr h), Finset.card_insert_of_notMem (by simp), ih]
    · rw [if_neg h, if_neg (mt hp.mp h), ih]

/-- `U 3` from `CrandallTree` equals `Collatz.shortcutStep`. -/
lemma U_three_eq_shortcutStep (x : ℕ) : Collatz.CrandallTree.U 3 x = shortcutStep x := by
  by_cases h : x % 2 = 0
  · rw [Collatz.CrandallTree.U_even h]
    have he : Even x := Nat.even_iff.mpr h
    simp [shortcutStep, he]
  · have ho : x % 2 = 1 := by omega
    rw [Collatz.CrandallTree.U_odd ho]
    have hne : ¬ Even x := by rw [Nat.even_iff]; omega
    simp [shortcutStep, hne]

lemma shortcutStep_iter_one_mem (t : ℕ) : shortcutStep^[t] 1 = 1 ∨ shortcutStep^[t] 1 = 2 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right; decide
    · left; decide

lemma nonperiodic_of_reachesOne_gt_two {x : ℕ+} (hx : 2 < x.1)
    (hreach : ∃ t : ℕ, shortcutStep^[t] x.1 = 1) :
    ∀ k : ℕ, 1 ≤ k → shortcutStepPNat^[k] x ≠ x := by
  intro k hk hper
  obtain ⟨t, ht⟩ := hreach
  have hiter_eq : ∀ m : ℕ, shortcutStep^[m * k] x.1 = x.1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, ← shortcutStepPNat_iter_val, hper, ih]
  have hge : t ≤ t * k := Nat.le_mul_of_pos_right t (by omega)
  have hsplit : shortcutStep^[t * k] x.1 = shortcutStep^[t * k - t] (shortcutStep^[t] x.1) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
  rw [hiter_eq t, ht] at hsplit
  rcases shortcutStep_iter_one_mem (t * k - t) with h1 | h2 <;> omega

lemma shortcutStep_iter_le_two_pow (u x : ℕ) : shortcutStep^[u] x ≤ 2 ^ u * x := by
  induction u generalizing x with
  | zero => simp
  | succ u ih =>
    rw [Function.iterate_succ_apply, pow_succ']
    have h1 : shortcutStep x ≤ 2 * x := by
      by_cases he : Even x <;> simp [shortcutStep, he] <;> omega
    exact (ih _).trans ((Nat.mul_le_mul_left (2 ^ u) h1).trans_eq (by ring))

/-- **Unconditional arbitrarily long balanced non-periodic paths in `C(1)`:**
For every `L ≥ 1`, there exists `x₀ : ℕ+` such that `x_j := shortcutStepPNat^[j] x₀` (`0 ≤ j ≤ L`)
are all `> 2`, all non-periodic, pairwise distinct, and obey `x₀ / 2 ≤ x_j ≤ 2 * x₀`. -/
theorem exists_balanced_unit_path (L : ℕ) :
    ∃ x₀ : ℕ+,
      (∀ j ≤ L, 2 < (shortcutStepPNat^[j] x₀).1) ∧
      (∀ j ≤ L, ∀ k : ℕ, 1 ≤ k → shortcutStepPNat^[k] (shortcutStepPNat^[j] x₀) ≠ shortcutStepPNat^[j] x₀) ∧
      (∀ i ≤ L, ∀ j ≤ L, shortcutStepPNat^[i] x₀ = shortcutStepPNat^[j] x₀ → i = j) ∧
      (∀ j ≤ L, x₀.1 ≤ 2 * (shortcutStepPNat^[j] x₀).1 ∧ (shortcutStepPNat^[j] x₀).1 ≤ 2 * x₀.1) := by
  obtain ⟨c, A, B, hA, haff⟩ := exists_dyadic_word_affine balancedParity L
  let Bmax : ℕ := (Finset.range (L + 1)).sup B
  let umax : ℕ := 2 * 3 ^ L + L
  let a : ℕ := umax + Nat.log 2 (2 * Bmax + 8) + 2
  have hy3 : ¬ 3 ∣ 2 ^ a := by
    intro h3
    have hcop : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
    have := Nat.Coprime.eq_one_of_dvd hcop h3
    omega
  obtain ⟨x, u, hxpos, hu_le, hx2, _, hUx⟩ :=
    Langlands.CFDyadicCoverage.bounded_joint_target L 0 (c : ℤ) 0 (2 ^ a) (Nat.two_pow_pos a) hy3
  have hsc_u : shortcutStep^[u] x = 2 ^ a := by
    have hU : ∀ n m, (Collatz.CrandallTree.U 3)^[n] m = shortcutStep^[n] m := by
      intro n; induction n with
      | zero => intro m; rfl
      | succ n ih => intro m; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, U_three_eq_shortcutStep, ih]
    rwa [hU] at hUx
  have hx_ge : 2 * Bmax + 8 ≤ x := by
    have hle := shortcutStep_iter_le_two_pow u x
    rw [hsc_u] at hle
    have ha_ge : u + (Nat.log 2 (2 * Bmax + 8) + 2) ≤ a := by rw [zero_add] at hu_le; dsimp [a, umax]; omega
    have hpow1 : 2 ^ u * 2 ^ (Nat.log 2 (2 * Bmax + 8) + 2) ≤ 2 ^ a := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) ha_ge
    have hpow2 : 2 * Bmax + 8 < 2 ^ (Nat.log 2 (2 * Bmax + 8) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hpow3 : 2 ^ (Nat.log 2 (2 * Bmax + 8) + 1) ≤ 2 ^ (Nat.log 2 (2 * Bmax + 8) + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 2 ^ u * (2 * Bmax + 8) ≤ 2 ^ u * x := by
      calc 2 ^ u * (2 * Bmax + 8) ≤ 2 ^ u * 2 ^ (Nat.log 2 (2 * Bmax + 8) + 2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 ^ a := hpow1
        _ ≤ 2 ^ u * x := hle
    exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos u)
  let x₀ : ℕ+ := ⟨x, hxpos⟩
  have hcomp_bounds : ∀ j ≤ L, x₀.1 ≤ 2 * (shortcutStepPNat^[j] x₀).1 ∧
      (shortcutStepPNat^[j] x₀).1 ≤ 2 * x₀.1 := by
    intro j hj
    have heq := haff x hx2 j hj
    rw [← shortcutStepPNat_iter_val j x₀] at heq
    have hAj : A j = 3 ^ balancedOddCount j := by
      rw [hA j hj, balancedOddCount_eq_filter_card]
    rw [hAj] at heq
    obtain ⟨hlo, hhi⟩ := balancedOddCount_bounds j
    have hBj_le : B j ≤ Bmax := Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega))
    have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
    constructor
    · -- `2^j * x ≤ 2 * 3^(o) * x ≤ 2 * (3^o * x + B j) = 2 * 2^j * x_j`
      have h1 : 2 ^ j * x ≤ 2 ^ j * (2 * (shortcutStepPNat^[j] x₀).1) := by
        calc 2 ^ j * x ≤ 2 * 3 ^ balancedOddCount j * x := Nat.mul_le_mul_right x hlo
          _ ≤ 2 * (3 ^ balancedOddCount j * x + B j) := by linarith
          _ = 2 * (2 ^ j * (shortcutStepPNat^[j] x₀).1) := by rw [heq]
          _ = 2 ^ j * (2 * (shortcutStepPNat^[j] x₀).1) := by ring
      exact Nat.le_of_mul_le_mul_left h1 h2j_pos
    · -- `2 * 2^j * x_j = 2 * 3^o * x + 2 * B j ≤ 3 * 2^j * x + 2^j * x = 4 * 2^j * x`
      have h1 : 2 ^ j * (2 * (shortcutStepPNat^[j] x₀).1) ≤ 2 ^ j * (4 * x) := by
        have hBj_2j : 2 * B j ≤ 2 ^ j * x := by
          calc 2 * B j ≤ 2 * Bmax := by omega
            _ ≤ x := by omega
            _ = 1 * x := by ring
            _ ≤ 2 ^ j * x := Nat.mul_le_mul_right x (Nat.one_le_pow j 2 (by decide))
        calc 2 ^ j * (2 * (shortcutStepPNat^[j] x₀).1)
            = 2 * (2 ^ j * (shortcutStepPNat^[j] x₀).1) := by ring
          _ = 2 * 3 ^ balancedOddCount j * x + 2 * B j := by rw [heq]; ring
          _ ≤ 3 * 2 ^ j * x + 2 ^ j * x := Nat.add_le_add (Nat.mul_le_mul_right x hhi) hBj_2j
          _ = 2 ^ j * (4 * x) := by ring
      have h2 := Nat.le_of_mul_le_mul_left h1 h2j_pos
      change (shortcutStepPNat^[j] x₀).1 ≤ 2 * x
      omega
  have hgt2 : ∀ j ≤ L, 2 < (shortcutStepPNat^[j] x₀).1 := fun j hj => by
    have h1 : x ≤ 2 * (shortcutStepPNat^[j] x₀).1 := (hcomp_bounds j hj).1
    omega
  have hreach1 : ∀ j ≤ L, ∃ t : ℕ, shortcutStep^[t] (shortcutStepPNat^[j] x₀).1 = 1 := by
    intro j hj
    have hpow2_to_1 : ∀ m : ℕ, shortcutStep^[m] (2 ^ m) = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply, pow_succ']
        have he : Even (2 * 2 ^ m) := ⟨2 ^ m, by ring⟩
        have hsc : shortcutStep (2 * 2 ^ m) = 2 ^ m := by simp [shortcutStep, he]
        rwa [hsc]
    have hreach_x : shortcutStep^[u + a] x = 1 := by
      rw [add_comm, Function.iterate_add_apply, hsc_u, hpow2_to_1 a]
    -- `x_j` reaches `1` after `(u + a - j)` if `j ≤ u + a`, or is already in `{1, 2}` (impossible since `x_j > 2`).
    by_cases hju : j ≤ u + a
    · refine ⟨u + a - j, ?_⟩
      rw [shortcutStepPNat_iter_val, ← Function.iterate_add_apply, Nat.sub_add_cancel hju]
      exact hreach_x
    · exfalso
      have h1 : shortcutStep^[j] x = shortcutStep^[j - (u + a)] (shortcutStep^[u + a] x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [hreach_x] at h1
      have hgt := hgt2 j hj
      rw [shortcutStepPNat_iter_val] at hgt
      rcases shortcutStep_iter_one_mem (j - (u + a)) with h2 | h2 <;> omega
  have hnp : ∀ j ≤ L, ∀ k : ℕ, 1 ≤ k →
      shortcutStepPNat^[k] (shortcutStepPNat^[j] x₀) ≠ shortcutStepPNat^[j] x₀ :=
    fun j hj => nonperiodic_of_reachesOne_gt_two (hgt2 j hj) (hreach1 j hj)
  have hinj : ∀ i ≤ L, ∀ j ≤ L, shortcutStepPNat^[i] x₀ = shortcutStepPNat^[j] x₀ → i = j := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hper : shortcutStepPNat^[j - i] (shortcutStepPNat^[i] x₀) = shortcutStepPNat^[i] x₀ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
      exact hnp i hi (j - i) (by omega) hper
    · have hper : shortcutStepPNat^[i - j] (shortcutStepPNat^[j] x₀) = shortcutStepPNat^[j] x₀ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, heq]
      exact hnp j hj (i - j) (by omega) hper
  exact ⟨x₀, hgt2, hnp, hinj, hcomp_bounds⟩

/-- Abstract Banach closed-range lower bound on `(ker T)ᗮ` for a bounded operator `T : L2N →L[ℂ] L2N`. -/
private lemma closed_range_lower_bound (T : L2N →L[ℂ] L2N)
    (hclosed : IsClosed (LinearMap.range T.toLinearMap : Set L2N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ (LinearMap.ker T.toLinearMap)ᗮ, ‖v‖ ≤ C * ‖T v‖ := by
  let K : Submodule ℂ L2N := (LinearMap.ker T.toLinearMap)ᗮ
  let R : Submodule ℂ L2N := LinearMap.range T.toLinearMap
  have hK_closed : IsClosed (K : Set L2N) := Submodule.isClosed_orthogonal _
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : CompleteSpace R := hclosed.completeSpace_coe
  have hker_closed : IsClosed (LinearMap.ker T.toLinearMap : Set L2N) :=
    isClosed_eq T.continuous continuous_const
  have : CompleteSpace (LinearMap.ker T.toLinearMap) := hker_closed.completeSpace_coe
  let T' : K →L[ℂ] R :=
    ContinuousLinearMap.codRestrict (T.comp K.subtypeL) R fun v => ⟨v.1, rfl⟩
  have hker' : LinearMap.ker T'.toLinearMap = ⊥ := by
    ext ⟨v, hvK⟩
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hTv
      have hker : v ∈ LinearMap.ker T.toLinearMap := congrArg Subtype.val hTv
      have h0 : inner ℂ v v = 0 := hvK v hker
      exact Subtype.ext (inner_self_eq_zero.mp h0)
    · intro hv0
      have hv : v = 0 := congrArg Subtype.val hv0
      exact Subtype.ext (show T v = 0 by rw [hv, map_zero])
  have hran' : LinearMap.range T'.toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨y, ⟨x, rfl⟩⟩
    obtain ⟨xk, hxk, xp, hxp, rfl⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.ker T.toLinearMap) x
    refine ⟨⟨xp, hxp⟩, ?_⟩
    apply Subtype.ext
    change T xp = T (xk + xp)
    have hxk0 : T xk = 0 := hxk
    rw [map_add, hxk0, zero_add]
  let e : K ≃L[ℂ] R := ContinuousLinearEquiv.ofBijective T' hker' hran'
  refine ⟨‖e.symm.toContinuousLinearMap‖, norm_nonneg e.symm.toContinuousLinearMap, fun v hv => ?_⟩
  have heq : e.symm (T' ⟨v, hv⟩) = ⟨v, hv⟩ := e.symm_apply_apply ⟨v, hv⟩
  have hle := e.symm.toContinuousLinearMap.le_opNorm (T' ⟨v, hv⟩)
  change ‖e.symm (T' ⟨v, hv⟩)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖T' ⟨v, hv⟩‖ at hle
  rw [heq] at hle
  exact hle

/-- **Unconditional non-closedness of `ran_{𝒟_η}(I - Q)` for EVERY `η ≥ -1` (NO `MazurPositiveDensityHyp`!):** -/
theorem range_sub_cartierOp_not_closed_unconditional {η : ℝ} (hη : -1 ≤ η) :
    ¬ IsClosed (LinearMap.range (subCartierOp η).toLinearMap : Set L2N) := by
  intro hclosed
  obtain ⟨C, hC_nn, hbound⟩ := closed_range_lower_bound (subCartierOp η) hclosed
  -- Uniform weight comparison for `x₀ / 2 ≤ y ≤ 2 * x₀`:
  -- `dirWeight η y ≥ (1 / weightStepConst η) * dirWeight η x₀` and `dirWeight η y ≤ weightStepConst η * dirWeight η x₀`.
  have hcomp_w : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → a ≤ 2 * b → b ≤ 2 * a →
      dirWeight η a ≤ weightStepConst η * dirWeight η b := by
    intro a b ha hb hab hba
    unfold dirWeight weightStepConst
    have haR : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hab
    have hLa : (1 : ℝ) ≤ 1 + Real.log (a : ℝ) := one_le_one_add_log ha
    have hLb : (1 : ℝ) ≤ 1 + Real.log (b : ℝ) := one_le_one_add_log hb
    have hpow_le : (1 + Real.log (a : ℝ)) ^ η ≤
        (1 + Real.log 2) ^ |η| * (1 + Real.log (b : ℝ)) ^ η := by
      by_cases hη0 : 0 ≤ η
      · rw [abs_of_nonneg hη0]
        have h1 : 1 + Real.log (a : ℝ) ≤ (1 + Real.log 2) * (1 + Real.log (b : ℝ)) := by
          have := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab : (a : ℝ) ≤ ((2 * b : ℕ) : ℝ))
          linarith [one_add_log_mul_two_le hb]
        calc (1 + Real.log (a : ℝ)) ^ η
            ≤ ((1 + Real.log 2) * (1 + Real.log (b : ℝ))) ^ η :=
              Real.rpow_le_rpow (by linarith) h1 hη0
          _ = (1 + Real.log 2) ^ η * (1 + Real.log (b : ℝ)) ^ η :=
              Real.mul_rpow (by linarith [one_le_one_add_log_two]) (by linarith)
      · push Not at hη0
        rw [abs_of_neg hη0]
        have h1 : 1 + Real.log (b : ℝ) ≤ (1 + Real.log 2) * (1 + Real.log (a : ℝ)) := by
          have := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast hba : (b : ℝ) ≤ ((2 * a : ℕ) : ℝ))
          linarith [one_add_log_mul_two_le ha]
        have h2 : (1 + Real.log (b : ℝ)) ^ (-η) ≤
            (1 + Real.log 2) ^ (-η) * (1 + Real.log (a : ℝ)) ^ (-η) := by
          calc (1 + Real.log (b : ℝ)) ^ (-η)
              ≤ ((1 + Real.log 2) * (1 + Real.log (a : ℝ))) ^ (-η) :=
                Real.rpow_le_rpow (by linarith) h1 (by linarith)
            _ = (1 + Real.log 2) ^ (-η) * (1 + Real.log (a : ℝ)) ^ (-η) :=
                Real.mul_rpow (by linarith [one_le_one_add_log_two]) (by linarith)
        have hpos_a : 0 < (1 + Real.log (a : ℝ)) ^ (-η) := Real.rpow_pos_of_pos (by linarith) _
        have hpos_b : 0 < (1 + Real.log (b : ℝ)) ^ (-η) := Real.rpow_pos_of_pos (by linarith) _
        have h3 : ((1 + Real.log (a : ℝ)) ^ (-η))⁻¹ ≤
            (1 + Real.log 2) ^ (-η) * ((1 + Real.log (b : ℝ)) ^ (-η))⁻¹ := by
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos_a hpos_b]
          linarith
        have hna : (1 + Real.log (a : ℝ)) ^ η = ((1 + Real.log (a : ℝ)) ^ (-η))⁻¹ := by
          rw [← Real.rpow_neg (by linarith), neg_neg]
        have hnb : (1 + Real.log (b : ℝ)) ^ η = ((1 + Real.log (b : ℝ)) ^ (-η))⁻¹ := by
          rw [← Real.rpow_neg (by linarith), neg_neg]
        rw [hna, hnb]; exact h3
    have hmul := mul_le_mul haR hpow_le (Real.rpow_nonneg (by linarith) _) (by positivity)
    linarith
  let Kconst : ℝ := weightStepConst η
  have hKpos : 0 < Kconst := weightStepConst_pos η
  obtain ⟨L, hL⟩ := exists_nat_gt (C ^ 2 * Kconst * (1 + Kconst) + 1)
  have hLpos : 1 ≤ L := by
    have : (1 : ℝ) < (L : ℝ) := by linarith [show 0 ≤ C ^ 2 * Kconst * (1 + Kconst) by positivity]
    have : 1 < L := by exact_mod_cast this
    omega
  obtain ⟨x₀, _, hnp, hinj, hcomp⟩ := exists_balanced_unit_path L
  let x (j : ℕ) : ℕ+ := shortcutStepPNat^[j] x₀
  let v : L2N := ∑ j ∈ Finset.range L, dirMonomial η (x j)
  -- `v ∈ (ker (subCartierOp η))ᗮ` since every `x j` is non-periodic.
  have hv_orth : v ∈ (LinearMap.ker (subCartierOp η).toLinearMap)ᗮ := by
    intro f hf
    have hf0 : subCartierOp η f = 0 := hf
    have hinner_single : ∀ j ∈ Finset.range L, inner ℂ f (dirMonomial η (x j)) = 0 := by
      intro j hj
      have hjL : j ≤ L := (Finset.mem_range.mp hj).le
      have hfx : f (x j) = 0 := kernel_vanishes_off_cycle hη hf0 (hnp j hjL)
      rw [lp.inner_eq_tsum, show (fun m : ℕ+ => inner ℂ (f m) (dirMonomial η (x j) m)) = (fun _ => 0) from funext fun m => by
        by_cases hmx : m = x j
        · subst hmx; simp [hfx]
        · simp [dirMonomial_apply, hmx], tsum_zero]
    rw [inner_sum]
    exact Finset.sum_eq_zero hinner_single
  -- Compute `(subCartierOp η) v = dirMonomial η (x 0) - dirMonomial η (x L)`.
  have hTv : subCartierOp η v = dirMonomial η (x 0) - dirMonomial η (x L) := by
    dsimp only [v]
    rw [map_sum]
    have hterm : ∀ j : ℕ, subCartierOp η (dirMonomial η (x j)) =
        dirMonomial η (x j) - dirMonomial η (x (j + 1)) := by
      intro j
      simp only [subCartierOp, sub_apply, ContinuousLinearMap.id_apply,
        cartierOp_dirMonomial, x, Function.iterate_succ_apply']
    simp_rw [hterm]
    exact Finset.sum_range_sub' (fun j => dirMonomial η (x j)) L
  -- Norm of `v` via disjoint supports of `x 0, ..., x (L - 1)`.
  have hv_norm_sq : ‖v‖ ^ 2 = ∑ j ∈ Finset.range L, dirWeight η (x j).1 := by
    rw [norm_sq_eq_tsum_L2N v]
    have hv_apply : ∀ m : ℕ+, v m =
        ∑ j ∈ Finset.range L, if m = x j then ((Real.sqrt (dirWeight η (x j).1) : ℝ) : ℂ) else 0 := by
      intro m
      dsimp only [v]
      have hsum : (∑ j ∈ Finset.range L, dirMonomial η (x j)) m =
          ∑ j ∈ Finset.range L, (dirMonomial η (x j)) m := by
        induction Finset.range L using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
      rw [hsum]; refine Finset.sum_congr rfl fun j _ => dirMonomial_apply η (x j) m
    have hsupp : ∀ m : ℕ+, m ∉ (Finset.range L).image x → ‖v m‖ ^ 2 = 0 := by
      intro m hm
      rw [hv_apply m, Finset.sum_eq_zero]
      · simp
      · intro j hj
        have hne : m ≠ x j := fun h => hm (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)
        simp [hne]
    rw [tsum_eq_sum hsupp, Finset.sum_image (fun i hi j hj heq =>
      hinj i (Finset.mem_range.mp hi).le j (Finset.mem_range.mp hj).le heq)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hv_apply (x j)]
    have hsing : ∑ i ∈ Finset.range L,
        (if x j = x i then ((Real.sqrt (dirWeight η (x i).1) : ℝ) : ℂ) else 0) =
        ((Real.sqrt (dirWeight η (x j).1) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i hi hij
        have hne : x j ≠ x i := fun h =>
          hij (hinj j (Finset.mem_range.mp hj).le i (Finset.mem_range.mp hi).le h).symm
        simp [hne]
      · intro hnot; exact (hnot hj).elim
    rw [hsing, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (dirWeight_pos η (x j).2).le]
  -- Norm of `subCartierOp η v`.
  have hTv_norm_sq : ‖subCartierOp η v‖ ^ 2 ≤ dirWeight η x₀.1 + dirWeight η (x L).1 := by
    rw [hTv, norm_sq_eq_tsum_L2N]
    have hx0L : x 0 ≠ x L := fun h => by
      have := hinj 0 (Nat.zero_le L) L le_rfl h; omega
    have hsupp : ∀ m : ℕ+, m ∉ ({x 0, x L} : Finset ℕ+) →
        ‖(dirMonomial η (x 0) - dirMonomial η (x L)) m‖ ^ 2 = 0 := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [dirMonomial_apply, hm.1, hm.2]
    rw [tsum_eq_sum hsupp, Finset.sum_pair hx0L]
    simp only [lp.coeFn_sub, Pi.sub_apply, dirMonomial_apply, ↓reduceIte, hx0L, hx0L.symm,
      sub_zero, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (dirWeight_pos η (x 0).2).le,
      Real.sq_sqrt (dirWeight_pos η (x L).2).le]
    exact le_rfl
  -- Compare with `dirWeight η x₀.1`.
  have hv_lb : (L : ℝ) * (dirWeight η x₀.1 / Kconst) ≤ ‖v‖ ^ 2 := by
    rw [hv_norm_sq]
    have hterm : ∀ j ∈ Finset.range L, dirWeight η x₀.1 / Kconst ≤ dirWeight η (x j).1 := by
      intro j hj
      have hjL : j ≤ L := (Finset.mem_range.mp hj).le
      obtain ⟨h1, h2⟩ := hcomp j hjL
      have hle := hcomp_w x₀.2 (x j).2 h1 h2
      exact (div_le_iff₀ hKpos).mpr (by linarith)
    calc (L : ℝ) * (dirWeight η x₀.1 / Kconst)
        = ∑ _j ∈ Finset.range L, dirWeight η x₀.1 / Kconst := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range L, dirWeight η (x j).1 := Finset.sum_le_sum hterm
  have hTv_ub : ‖subCartierOp η v‖ ^ 2 ≤ (1 + Kconst) * dirWeight η x₀.1 := by
    obtain ⟨h1, h2⟩ := hcomp L le_rfl
    have hle := hcomp_w (x L).2 x₀.2 h2 h1
    linarith
  have hsq_bound : ‖v‖ ^ 2 ≤ C ^ 2 * ‖subCartierOp η v‖ ^ 2 := by
    have h1 := hbound v hv_orth
    have h2 : ‖v‖ ^ 2 ≤ (C * ‖subCartierOp η v‖) ^ 2 := by
      nlinarith [norm_nonneg v, norm_nonneg (subCartierOp η v)]
    linarith [mul_pow C ‖subCartierOp η v‖ 2]
  have hw0_pos : 0 < dirWeight η x₀.1 := dirWeight_pos η x₀.2
  have hcontra : (L : ℝ) * (dirWeight η x₀.1 / Kconst) ≤ C ^ 2 * ((1 + Kconst) * dirWeight η x₀.1) :=
    hv_lb.trans (hsq_bound.trans (mul_le_mul_of_nonneg_left hTv_ub (sq_nonneg C)))
  have hcontra2 : (L : ℝ) ≤ C ^ 2 * Kconst * (1 + Kconst) := by
    have hmul := mul_le_mul_of_nonneg_right hcontra hKpos.le
    have hLHS : (L : ℝ) * (dirWeight η x₀.1 / Kconst) * Kconst = (L : ℝ) * dirWeight η x₀.1 := by
      field_simp [hKpos.ne']
    have hRHS : C ^ 2 * ((1 + Kconst) * dirWeight η x₀.1) * Kconst =
        (C ^ 2 * Kconst * (1 + Kconst)) * dirWeight η x₀.1 := by ring
    rw [hLHS, hRHS] at hmul
    exact le_of_mul_le_mul_right hmul hw0_pos
  linarith

/-- **Unconditional non-closedness of `ran_{IterLogDirichlet}(I - Q)`:** -/
theorem iterLog_range_not_closed_unconditional :
    ¬ IsClosed (LinearMap.range iterLogSubCartierOp.toLinearMap : Set L2N) := by
  intro hclosed
  obtain ⟨C, hC_nn, hbound⟩ := closed_range_lower_bound iterLogSubCartierOp hclosed
  have hcomp_w : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → a ≤ 2 * b → b ≤ 2 * a →
      iterLogWeight a ≤ iterLogStepConst * iterLogWeight b := by
    intro a b ha hb hab hba
    have hLa : (1 : ℝ) ≤ 1 + Real.log (a : ℝ) := one_le_one_add_log ha
    have hLb : (1 : ℝ) ≤ 1 + Real.log (b : ℝ) := one_le_one_add_log hb
    have hLLa : (1 : ℝ) ≤ 1 + Real.log (1 + Real.log (a : ℝ)) := one_le_one_add_log_log ha
    have hLLb : (1 : ℝ) ≤ 1 + Real.log (1 + Real.log (b : ℝ)) := one_le_one_add_log_log hb
    have hLb_le : 1 + Real.log (b : ℝ) ≤ (1 + Real.log 2) * (1 + Real.log (a : ℝ)) := by
      have hlog := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast hba : (b : ℝ) ≤ ((2 * a : ℕ) : ℝ))
      linarith [one_add_log_mul_two_le ha]
    have hLLb_le : 1 + Real.log (1 + Real.log (b : ℝ)) ≤
        (1 + Real.log (1 + Real.log 2)) * (1 + Real.log (1 + Real.log (a : ℝ))) := by
      have hlog := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast hba : (b : ℝ) ≤ ((2 * a : ℕ) : ℝ))
      have hlog2 := Real.log_le_log (by linarith) (by linarith : 1 + Real.log (b : ℝ) ≤ 1 + Real.log ((2 * a : ℕ) : ℝ))
      linarith [one_add_log_log_mul_two_le ha]
    unfold iterLogWeight iterLogStepConst
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have haR : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hab
    have hprod : (1 + Real.log (b : ℝ)) * (1 + Real.log (1 + Real.log (b : ℝ))) ≤
        (1 + Real.log 2) * (1 + Real.log (1 + Real.log 2)) *
          ((1 + Real.log (a : ℝ)) * (1 + Real.log (1 + Real.log (a : ℝ)))) := by
      have h1 := mul_le_mul hLb_le hLLb_le (by linarith) (by positivity)
      linarith
    have hstep := mul_le_mul haR hprod (by positivity) (by positivity)
    linarith
  let Kconst : ℝ := iterLogStepConst
  have hKpos : 0 < Kconst := iterLogStepConst_pos
  obtain ⟨L, hL⟩ := exists_nat_gt (C ^ 2 * Kconst * (1 + Kconst) + 1)
  have hLpos : 1 ≤ L := by
    have : (1 : ℝ) < (L : ℝ) := by linarith [show 0 ≤ C ^ 2 * Kconst * (1 + Kconst) by positivity]
    have : 1 < L := by exact_mod_cast this
    omega
  obtain ⟨x₀, _, hnp, hinj, hcomp⟩ := exists_balanced_unit_path L
  let x (j : ℕ) : ℕ+ := shortcutStepPNat^[j] x₀
  let v : L2N := ∑ j ∈ Finset.range L, iterLogMonomial (x j)
  have hv_orth : v ∈ (LinearMap.ker iterLogSubCartierOp.toLinearMap)ᗮ := by
    intro f hf
    have hf0 : iterLogSubCartierOp f = 0 := hf
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hfx : f (x j) = 0 := iterLog_kernel_vanishes_off_cycle hf0 (hnp j (Finset.mem_range.mp hj).le)
    rw [lp.inner_eq_tsum, show (fun m : ℕ+ => inner ℂ (f m) (iterLogMonomial (x j) m)) = (fun _ => 0) from funext fun m => by
      by_cases hmx : m = x j
      · subst hmx; simp [hfx]
      · simp [iterLogMonomial_apply, hmx], tsum_zero]
  have hTv : iterLogSubCartierOp v = iterLogMonomial (x 0) - iterLogMonomial (x L) := by
    dsimp only [v]; rw [map_sum]
    have hterm : ∀ j : ℕ, iterLogSubCartierOp (iterLogMonomial (x j)) =
        iterLogMonomial (x j) - iterLogMonomial (x (j + 1)) := fun j => by
      simp only [iterLogSubCartierOp, sub_apply, ContinuousLinearMap.id_apply,
        iterLogCartierOp_monomial, x, Function.iterate_succ_apply']
    simp_rw [hterm]
    exact Finset.sum_range_sub' (fun j => iterLogMonomial (x j)) L
  have hv_norm_sq : ‖v‖ ^ 2 = ∑ j ∈ Finset.range L, iterLogWeight (x j).1 := by
    rw [norm_sq_eq_tsum_L2N v]
    have hv_apply : ∀ m : ℕ+, v m =
        ∑ j ∈ Finset.range L, if m = x j then ((Real.sqrt (iterLogWeight (x j).1) : ℝ) : ℂ) else 0 := by
      intro m; dsimp only [v]
      have hsum : (∑ j ∈ Finset.range L, iterLogMonomial (x j)) m =
          ∑ j ∈ Finset.range L, (iterLogMonomial (x j)) m := by
        induction Finset.range L using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
      rw [hsum]; exact Finset.sum_congr rfl fun j _ => iterLogMonomial_apply (x j) m
    have hsupp : ∀ m : ℕ+, m ∉ (Finset.range L).image x → ‖v m‖ ^ 2 = 0 := by
      intro m hm; rw [hv_apply m, Finset.sum_eq_zero]; · simp
      · intro j hj; simp [show m ≠ x j from fun h => hm (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)]
    rw [tsum_eq_sum hsupp, Finset.sum_image (fun i hi j hj heq =>
      hinj i (Finset.mem_range.mp hi).le j (Finset.mem_range.mp hj).le heq)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hv_apply (x j)]
    have hsing : ∑ i ∈ Finset.range L,
        (if x j = x i then ((Real.sqrt (iterLogWeight (x i).1) : ℝ) : ℂ) else 0) =
        ((Real.sqrt (iterLogWeight (x j).1) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i hi hij
        simp [show x j ≠ x i from fun h =>
          hij (hinj j (Finset.mem_range.mp hj).le i (Finset.mem_range.mp hi).le h).symm]
      · intro hnot; exact (hnot hj).elim
    rw [hsing, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (iterLogWeight_pos (x j).2).le]
  have hTv_norm_sq : ‖iterLogSubCartierOp v‖ ^ 2 ≤ iterLogWeight x₀.1 + iterLogWeight (x L).1 := by
    rw [hTv, norm_sq_eq_tsum_L2N]
    have hx0L : x 0 ≠ x L := fun h => by have := hinj 0 (Nat.zero_le L) L le_rfl h; omega
    have hsupp : ∀ m : ℕ+, m ∉ ({x 0, x L} : Finset ℕ+) →
        ‖(iterLogMonomial (x 0) - iterLogMonomial (x L)) m‖ ^ 2 = 0 := by
      intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [iterLogMonomial_apply, hm.1, hm.2]
    rw [tsum_eq_sum hsupp, Finset.sum_pair hx0L]
    simp only [lp.coeFn_sub, Pi.sub_apply, iterLogMonomial_apply, ↓reduceIte, hx0L, hx0L.symm,
      sub_zero, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (iterLogWeight_pos (x 0).2).le,
      Real.sq_sqrt (iterLogWeight_pos (x L).2).le]
    exact le_rfl
  have hv_lb : (L : ℝ) * (iterLogWeight x₀.1 / Kconst) ≤ ‖v‖ ^ 2 := by
    rw [hv_norm_sq]
    have hterm : ∀ j ∈ Finset.range L, iterLogWeight x₀.1 / Kconst ≤ iterLogWeight (x j).1 := by
      intro j hj; obtain ⟨h1, h2⟩ := hcomp j (Finset.mem_range.mp hj).le
      exact (div_le_iff₀ hKpos).mpr (by linarith [hcomp_w x₀.2 (x j).2 h1 h2])
    calc (L : ℝ) * (iterLogWeight x₀.1 / Kconst)
        = ∑ _j ∈ Finset.range L, iterLogWeight x₀.1 / Kconst := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range L, iterLogWeight (x j).1 := Finset.sum_le_sum hterm
  have hTv_ub : ‖iterLogSubCartierOp v‖ ^ 2 ≤ (1 + Kconst) * iterLogWeight x₀.1 := by
    obtain ⟨h1, h2⟩ := hcomp L le_rfl; linarith [hcomp_w (x L).2 x₀.2 h2 h1]
  have hsq_bound : ‖v‖ ^ 2 ≤ C ^ 2 * ‖iterLogSubCartierOp v‖ ^ 2 := by
    have h1 := hbound v hv_orth
    nlinarith [norm_nonneg v, norm_nonneg (iterLogSubCartierOp v), mul_pow C ‖iterLogSubCartierOp v‖ 2]
  have hw0_pos : 0 < iterLogWeight x₀.1 := iterLogWeight_pos x₀.2
  have hcontra := hv_lb.trans (hsq_bound.trans (mul_le_mul_of_nonneg_left hTv_ub (sq_nonneg C)))
  have hcontra2 : (L : ℝ) ≤ C ^ 2 * Kconst * (1 + Kconst) := by
    have hmul := mul_le_mul_of_nonneg_right hcontra hKpos.le
    have hLHS : (L : ℝ) * (iterLogWeight x₀.1 / Kconst) * Kconst = (L : ℝ) * iterLogWeight x₀.1 := by
      field_simp [hKpos.ne']
    have hRHS : C ^ 2 * ((1 + Kconst) * iterLogWeight x₀.1) * Kconst =
        (C ^ 2 * Kconst * (1 + Kconst)) * iterLogWeight x₀.1 := by ring
    rw [hLHS, hRHS] at hmul
    exact le_of_mul_le_mul_right hmul hw0_pos
  linarith

/-! ## Section 3: Unconditional Vanishing-Circle-Weight Unboundedness Theorem -/

private lemma mk_int_eq_zero (m : ℤ) : ((m : ℝ) : CircleT) = 0 := by
  have h1 : ((m : ℝ) : CircleT) = m • ((1 : ℝ) : CircleT) := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_one]
  rw [h1, AddCircle.coe_period, smul_zero]

/-- Polynomial-log weight `v_{s,t}(m) = m^s * (1 + log m)^t`. -/
noncomputable def polyLogWeight (s t : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ s * (1 + Real.log (m : ℝ)) ^ t

/-- Literal shortcut Cartier operator on analytic polynomials `p : ℕ+ →₀ ℂ`. -/
noncomputable def polyCartier (p : ℕ+ →₀ ℂ) : ℕ+ →₀ ℂ :=
  p.sum (fun m c => Finsupp.single (shortcutStepPNat m) c)

/-- Weighted circle evaluation `∑_{m} v(m) p_m e(m θ)` on `CircleT = AddCircle 1`. -/
noncomputable def weightedPolyEval (v : ℕ → ℝ) (p : ℕ+ →₀ ℂ) (θ : CircleT) : ℂ :=
  ∑ m ∈ p.support, ((v m.1 : ℝ) : ℂ) * p m * fourier (T := (1 : ℝ)) (m.1 : ℤ) θ

/-- Squared angularly weighted norm `∫_𝕋 |∑ v(m) p_m e(m θ)|² W(θ) dθ`. -/
noncomputable def weightedCircleNormSq (v : ℕ → ℝ) (W : CircleT → ℝ) (p : ℕ+ →₀ ℂ) : ℝ :=
  ∫ θ : CircleT, ‖weightedPolyEval v p θ‖ ^ 2 * W θ

/-- Fejér kernel `F_N(θ) = (1 / N) * ‖∑_{r=0}^{N-1} e(r θ)‖²` on `CircleT`. -/
noncomputable def fejerKernel (N : ℕ) (θ : CircleT) : ℝ :=
  (N : ℝ)⁻¹ * ‖∑ r ∈ Finset.range N, fourier (T := (1 : ℝ)) (r : ℤ) θ‖ ^ 2

private lemma integral_fourier_circleT (k : ℤ) :
    ∫ θ : CircleT, fourier (T := (1 : ℝ)) k θ = if k = 0 then 1 else 0 := by
  rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) 0]
  simp only [zero_add, fourier_coe_apply, Complex.ofReal_one, div_one]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hne : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hkC
    have hrew : (fun a : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑a)) =
        (fun a : ℝ => Complex.exp ((2 * ↑Real.pi * Complex.I * ↑k) * ↑a)) := by ext a; ring
    rw [hrew, integral_exp_mul_complex hne]
    have hexp1 : Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ)) = 1 := by
      rw [show 2 * ↑Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hexp1]

private lemma riemann_lebesgue_circleT (W : C(CircleT, ℝ)) :
    Tendsto (fun k : ℤ => ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) k θ)
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Wc : C(CircleT, ℂ) := ⟨fun θ => (W θ : ℂ), Complex.continuous_ofReal.comp W.continuous⟩
  have hdense := span_fourier_closure_eq_top (T := (1 : ℝ))
  have hmem : Wc ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [hdense]; trivial
  have hmem' : Wc ∈ closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) : Set C(CircleT, ℂ)) := hmem
  rw [Metric.mem_closure_iff] at hmem'
  obtain ⟨P, hP_span, hdist⟩ := hmem' (ε / 2) (by linarith)
  change P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) at hP_span
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  obtain ⟨c, hc⟩ := hP_span
  let M : ℤ := ((c.support.sup (fun j => j.natAbs) : ℕ) : ℤ) + 1
  refine ⟨M, fun k hk => ?_⟩
  rw [dist_zero_right]
  have hP_int : ∫ θ : CircleT, P θ * fourier (T := (1 : ℝ)) k θ = 0 := by
    have hP_eval : ∀ θ : CircleT, P θ = ∑ j ∈ c.support, c j * fourier (T := (1 : ℝ)) j θ := by
      intro θ; rw [← hc]; simp [Finsupp.sum, ContinuousMap.coe_sum]
    simp_rw [hP_eval, Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hrew : (fun θ : CircleT => c j * fourier (T := (1 : ℝ)) j θ * fourier (T := (1 : ℝ)) k θ) =
          (fun θ : CircleT => c j * fourier (T := (1 : ℝ)) (j + k) θ) := by
        ext θ; rw [fourier_add]; ring
      rw [hrew, integral_const_mul, integral_fourier_circleT]
      have hjM : j.natAbs ≤ c.support.sup (fun i => i.natAbs) := Finset.le_sup (f := fun i => i.natAbs) hj
      have hjk : j + k ≠ 0 := by
        have h1 : (j.natAbs : ℤ) ≤ ((c.support.sup (fun i => i.natAbs) : ℕ) : ℤ) := by exact_mod_cast hjM
        have h2 : -j ≤ (j.natAbs : ℤ) := by omega
        omega
      simp [hjk]
    · intro j _
      exact ((Continuous.mul continuous_const ((fourier (T := (1 : ℝ)) j).continuous)).mul
        (fourier (T := (1 : ℝ)) k).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) k θ =
      ∫ θ : CircleT, ((Wc θ - P θ) * fourier (T := (1 : ℝ)) k θ) := by
    have h1 : ∫ θ : CircleT, (Wc θ - P θ) * fourier (T := (1 : ℝ)) k θ =
        (∫ θ : CircleT, Wc θ * fourier (T := (1 : ℝ)) k θ) -
        (∫ θ : CircleT, P θ * fourier (T := (1 : ℝ)) k θ) := by
      simp_rw [sub_mul]
      exact integral_sub
        ((Wc.continuous.mul (fourier (T := (1 : ℝ)) k).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((P.continuous.mul (fourier (T := (1 : ℝ)) k).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    rw [h1, hP_int, sub_zero]; rfl
  rw [hsub]
  have hnorm_le : ∀ θ : CircleT, ‖(Wc θ - P θ) * fourier (T := (1 : ℝ)) k θ‖ ≤ ε / 2 := by
    intro θ
    rw [norm_mul]
    have hfourier1 : ‖fourier (T := (1 : ℝ)) k θ‖ = 1 := by
      induction θ using QuotientAddGroup.induction_on with
      | H a =>
        rw [fourier_coe_apply, Complex.ofReal_one, div_one]
        have : 2 * ↑Real.pi * Complex.I * ↑k * ↑a = ↑(2 * Real.pi * (k : ℝ) * a) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hfourier1, mul_one]
    have h2 : ‖Wc θ - P θ‖ ≤ ‖Wc - P‖ := ContinuousMap.norm_coe_le_norm (Wc - P) θ
    have h3 : ‖Wc - P‖ < ε / 2 := by simpa [dist_eq_norm] using hdist
    linarith
  have hvol : volume.real (Set.univ : Set CircleT) = 1 := by
    rw [Measure.real_def, AddCircle.volume_eq_smul_haarAddCircle]; simp
  calc ‖∫ θ : CircleT, (Wc θ - P θ) * fourier (T := (1 : ℝ)) k θ‖
      ≤ ∫ θ : CircleT, ‖(Wc θ - P θ) * fourier (T := (1 : ℝ)) k θ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _θ : CircleT, (ε / 2 : ℝ) :=
        integral_mono
          (((Wc.continuous.sub P.continuous).mul (fourier (T := (1 : ℝ)) k).continuous).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          hnorm_le
    _ = ε / 2 := by simp [hvol]
    _ < ε := by linarith

private lemma integral_fejerKernel (N : ℕ) (hN : 0 < N) :
    ∫ θ : CircleT, fejerKernel N θ = 1 := by
  unfold fejerKernel
  rw [integral_const_mul]
  have hnorm_sq : ∀ θ : CircleT,
      ‖∑ r ∈ Finset.range N, fourier (T := (1 : ℝ)) (r : ℤ) θ‖ ^ 2 =
        (∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N,
          fourier (T := (1 : ℝ)) ((r : ℤ) - (q : ℤ)) θ).re := by
    intro θ
    let z : ℂ := ∑ r ∈ Finset.range N, fourier (T := (1 : ℝ)) (r : ℤ) θ
    have hC : ((‖z‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N,
          fourier (T := (1 : ℝ)) ((r : ℤ) - (q : ℤ)) θ := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp only [z]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]
    have hre := congrArg Complex.re hC
    dsimp only [z] at hre
    rw [Complex.ofReal_re] at hre
    exact hre
  simp_rw [hnorm_sq]
  have hint_re : ∫ θ : CircleT, (∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N,
      fourier (T := (1 : ℝ)) ((r : ℤ) - (q : ℤ)) θ).re =
      (∫ θ : CircleT, ∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N,
        fourier (T := (1 : ℝ)) ((r : ℤ) - (q : ℤ)) θ).re := by
    have hcont : Continuous (fun θ : CircleT =>
        ∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N, fourier (T := (1 : ℝ)) ((r : ℤ) - (q : ℤ)) θ) :=
      continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun q _ => (fourier _).continuous
    change (∫ θ : CircleT, Complex.reCLM _) = Complex.reCLM _
    exact Complex.reCLM.integral_comp_comm
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hint_re, integral_finsetSum]
  · have hsum : ∑ r ∈ Finset.range N,
        ∫ θ : CircleT, ∑ q ∈ Finset.range N, fourier (T := (1 : ℝ)) ((r : ℤ) - (q : ℤ)) θ = (N : ℂ) := by
      have h1 : ∀ r ∈ Finset.range N,
          ∫ θ : CircleT, ∑ q ∈ Finset.range N, fourier (T := (1 : ℝ)) ((r : ℤ) - (q : ℤ)) θ = 1 := by
        intro r hr
        rw [integral_finsetSum]
        · simp_rw [integral_fourier_circleT, sub_eq_zero, Int.ofNat_inj]
          rw [Finset.sum_ite_eq, if_pos hr]
        · intro q _; exact (fourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum, Complex.natCast_re, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]
  · intro r _
    exact (continuous_finsetSum _ fun q _ => (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma fejerKernel_le_of_abs_ge {N : ℕ} (hN : 0 < N) {a δ : ℝ}
    (hδ : 0 < δ) (hlo : -1 / 2 ≤ a) (hhi : a ≤ 1 / 2) (habs : δ ≤ |a|) :
    fejerKernel N (a : CircleT) ≤ ((N : ℝ) * (4 * δ ^ 2))⁻¹ := by
  unfold fejerKernel
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * a)
  have hsum_eq : ∑ r ∈ Finset.range N, fourier (T := (1 : ℝ)) (r : ℤ) (a : CircleT) =
      ∑ r ∈ Finset.range N, z ^ r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hsum_eq]
  have hgeom : (z - 1) * ∑ r ∈ Finset.range N, z ^ r = z ^ N - 1 := by
    rw [mul_comm]; exact geom_sum_mul z N
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]
    rw [show 2 * ↑Real.pi * Complex.I * (a : ℂ) = ↑(2 * Real.pi * a) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnum_le : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  have hden_ge : 4 * δ ≤ ‖z - 1‖ := by
    -- `‖exp(2πia) - 1‖ = 2 |sin(πa)| ≥ 4 |a| ≥ 4 δ` on `[-1/2, 1/2]`.
    have hsin : ‖z - 1‖ = 2 * |Real.sin (Real.pi * a)| := by
      have hfactor : z - 1 = Complex.exp (↑(Real.pi * a) * Complex.I) *
          (Complex.exp (↑(Real.pi * a) * Complex.I) - Complex.exp (↑(-(Real.pi * a)) * Complex.I)) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        have h1 : ↑(Real.pi * a) * Complex.I + ↑(Real.pi * a) * Complex.I =
            2 * ↑Real.pi * Complex.I * (a : ℂ) := by push_cast; ring
        have h2 : ↑(Real.pi * a) * Complex.I + ↑(-(Real.pi * a)) * Complex.I = 0 := by
          push_cast; ring
        rw [h1, h2, Complex.exp_zero]
      have hdiff : Complex.exp (↑(Real.pi * a) * Complex.I) - Complex.exp (↑(-(Real.pi * a)) * Complex.I) =
          2 * Complex.I * (Real.sin (Real.pi * a) : ℂ) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        push_cast
        simp only [Complex.cos_neg, Complex.sin_neg]
        ring
      rw [hfactor, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hsin]
    have habs_le : |Real.pi * a| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have : |a| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hhi⟩
      nlinarith [Real.pi_pos]
    have hsin_ge : 2 * |a| ≤ |Real.sin (Real.pi * a)| := by
      have h1 := Real.mul_le_sin (abs_nonneg (Real.pi * a)) habs_le
      have h2 : |Real.sin (Real.pi * a)| = Real.sin |Real.pi * a| := by
        rcases le_or_gt 0 (Real.pi * a) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
            (by linarith [abs_of_nonneg h, Real.pi_pos]))]
        · have hnn : 0 ≤ Real.sin (-(Real.pi * a)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg h, Real.pi_pos])
          rw [Real.sin_neg] at hnn
          rw [abs_of_neg h, abs_of_nonpos (by linarith), Real.sin_neg]
      rw [← h2] at h1
      rw [abs_mul, abs_of_pos Real.pi_pos] at h1
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have heq : 2 / Real.pi * (Real.pi * |a|) = 2 * |a| := by field_simp [hpi_ne]
      linarith
    linarith
  have hsum_le : ‖∑ r ∈ Finset.range N, z ^ r‖ ≤ 2 / (4 * δ) := by
    have hden_pos : 0 < ‖z - 1‖ := lt_of_lt_of_le (by positivity) hden_ge
    have hmul : ‖z - 1‖ * ‖∑ r ∈ Finset.range N, z ^ r‖ ≤ 2 := by
      rw [← norm_mul, hgeom]; exact hnum_le
    calc ‖∑ r ∈ Finset.range N, z ^ r‖ ≤ 2 / ‖z - 1‖ := (le_div_iff₀' hden_pos).mpr hmul
      _ ≤ 2 / (4 * δ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
  have hsq : ‖∑ r ∈ Finset.range N, z ^ r‖ ^ 2 ≤ (4 * δ ^ 2)⁻¹ := by
    have h1 : ‖∑ r ∈ Finset.range N, z ^ r‖ ^ 2 ≤ (2 / (4 * δ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    have h2 : (2 / (4 * δ)) ^ 2 = (4 * δ ^ 2)⁻¹ := by field_simp [hδ.ne']; ring
    linarith
  calc (N : ℝ)⁻¹ * ‖∑ r ∈ Finset.range N, z ^ r‖ ^ 2
      ≤ (N : ℝ)⁻¹ * (4 * δ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ((N : ℝ) * (4 * δ ^ 2))⁻¹ := by rw [mul_inv]; ring

/-- Fejér approximate identity on `CircleT`: `∫ F_N(θ - α) g(θ) → g(α)` for any continuous `g`. -/
private lemma tendsto_fejerKernel_mul (g : C(CircleT, ℝ)) (α : CircleT) :
    Tendsto (fun N : ℕ => ∫ θ : CircleT, fejerKernel N (θ - α) * g θ) atTop (nhds (g α)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Shift by `α`: `∫ F_N(θ - α) g(θ) = ∫ F_N(u) g(u + α)`.
  have hshift : ∀ N : ℕ, ∫ θ : CircleT, fejerKernel N (θ - α) * g θ =
      ∫ u : CircleT, fejerKernel N u * g (u + α) := by
    intro N
    simpa [sub_add_cancel] using
      (MeasureTheory.integral_add_right_eq_self (fun θ : CircleT => fejerKernel N (θ - α) * g θ) α).symm
  -- Continuity of `u ↦ g ((u : CircleT) + α)` at `0 : ℝ`.
  have hcont_r : Continuous (fun a : ℝ => g ((a : CircleT) + α)) :=
    g.continuous.comp ((QuotientAddGroup.continuous_mk).add continuous_const)
  rw [Metric.continuous_iff] at hcont_r
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont_r 0 (ε / 2) (by linarith)
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ g.continuous.continuousOn
  let B : ℝ := max M 1
  have hB_pos : 0 < B := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * B) / (2 * δ ^ 2 * ε) + 1)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (by decide) (le_trans (le_max_right N₀ 1) hN)
  rw [hshift N, Real.dist_eq]
  have hsub : (∫ u : CircleT, fejerKernel N u * g (u + α)) - g α =
      ∫ u : CircleT, fejerKernel N u * (g (u + α) - g α) := by
    have hint1 : Integrable (fun u : CircleT => fejerKernel N u * g (u + α)) :=
      ((Continuous.mul continuous_const
        ((continuous_finsetSum _ fun r _ => (fourier _).continuous).norm.pow 2)).mul
        (g.continuous.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u : CircleT => fejerKernel N u * g α) :=
      ((Continuous.mul continuous_const
        ((continuous_finsetSum _ fun r _ => (fourier _).continuous).norm.pow 2)).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [mul_sub]
    rw [integral_sub hint1 hint2, integral_mul_const, integral_fejerKernel N hN_pos, one_mul]
  rw [hsub, ← AddCircle.integral_preimage (1 : ℝ) (-1 / 2)]
  have hIoc_eq : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  rw [hIoc_eq]
  have hpoint : ∀ a ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      |fejerKernel N (a : CircleT) * (g ((a : CircleT) + α) - g α)| ≤
        (ε / 2) * fejerKernel N (a : CircleT) + 2 * B * ((N : ℝ) * (4 * δ ^ 2))⁻¹ := by
    intro a ha
    have hF_nn : 0 ≤ fejerKernel N (a : CircleT) := by unfold fejerKernel; positivity
    rw [abs_mul, abs_of_nonneg hF_nn]
    by_cases hlt : |a| < δ
    · have hclose : |g ((a : CircleT) + α) - g α| < ε / 2 := by
        have h1 := hδ₀ a (by simpa [Real.dist_eq] using lt_of_lt_of_le hlt (min_le_left _ _))
        simpa [Real.dist_eq] using h1
      have h1 : fejerKernel N (a : CircleT) * |g ((a : CircleT) + α) - g α| ≤
          (ε / 2) * fejerKernel N (a : CircleT) := by nlinarith
      linarith [show 0 ≤ 2 * B * ((N : ℝ) * (4 * δ ^ 2))⁻¹ by positivity]
    · push Not at hlt
      have hF_le := fejerKernel_le_of_abs_ge hN_pos hδ_pos ha.1.le ha.2 hlt
      have hg_le : |g ((a : CircleT) + α) - g α| ≤ 2 * B := by
        have h1M : |g ((a : CircleT) + α)| ≤ M := by simpa [Real.norm_eq_abs] using hM ((a : CircleT) + α) trivial
        have h2M : |g α| ≤ M := by simpa [Real.norm_eq_abs] using hM α trivial
        have h1 : |g ((a : CircleT) + α)| ≤ B := h1M.trans (le_max_left _ _)
        have h2 : |g α| ≤ B := h2M.trans (le_max_left _ _)
        have h3 := abs_sub (g ((a : CircleT) + α)) (g α)
        linarith
      have h1 : fejerKernel N (a : CircleT) * |g ((a : CircleT) + α) - g α| ≤
          2 * B * ((N : ℝ) * (4 * δ ^ 2))⁻¹ := by
        have := mul_le_mul hF_le hg_le (abs_nonneg _) (by positivity)
        linarith
      linarith [show 0 ≤ (ε / 2) * fejerKernel N (a : CircleT) by positivity]
  have hint_lhs : IntegrableOn (fun a : ℝ => |fejerKernel N (a : CircleT) * (g ((a : CircleT) + α) - g α)|)
      (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    have hcont : Continuous (fun a : ℝ => |fejerKernel N (a : CircleT) * (g ((a : CircleT) + α) - g α)|) :=
      ((Continuous.mul continuous_const
        ((continuous_finsetSum _ fun r _ => (fourier _).continuous.comp QuotientAddGroup.continuous_mk).norm.pow 2)).mul
        ((g.continuous.comp (QuotientAddGroup.continuous_mk.add continuous_const)).sub continuous_const)).abs
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_rhs : IntegrableOn (fun a : ℝ => (ε / 2) * fejerKernel N (a : CircleT) +
      2 * B * ((N : ℝ) * (4 * δ ^ 2))⁻¹) (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    have hcont : Continuous (fun a : ℝ => (ε / 2) * fejerKernel N (a : CircleT) +
        2 * B * ((N : ℝ) * (4 * δ ^ 2))⁻¹) :=
      (continuous_const.mul (Continuous.mul continuous_const
        ((continuous_finsetSum _ fun r _ => (fourier _).continuous.comp QuotientAddGroup.continuous_mk).norm.pow 2))).add
        continuous_const
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hle_int : |∫ a in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        fejerKernel N (a : CircleT) * (g ((a : CircleT) + α) - g α)| ≤
      ∫ a in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        ((ε / 2) * fejerKernel N (a : CircleT) + 2 * B * ((N : ℝ) * (4 * δ ^ 2))⁻¹) := by
    have h1 := norm_integral_le_integral_norm
      (f := fun a : ℝ => fejerKernel N (a : CircleT) * (g ((a : CircleT) + α) - g α))
      (μ := volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)))
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpoint)
  have hrhs_eval : ∫ a in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      ((ε / 2) * fejerKernel N (a : CircleT) + 2 * B * ((N : ℝ) * (4 * δ ^ 2))⁻¹) =
      ε / 2 + 2 * B * ((N : ℝ) * (4 * δ ^ 2))⁻¹ := by
    have hF_int : IntegrableOn (fun a : ℝ => (ε / 2) * fejerKernel N (a : CircleT))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
      have hcont : Continuous (fun a : ℝ => (ε / 2) * fejerKernel N (a : CircleT)) :=
        continuous_const.mul (Continuous.mul continuous_const
          ((continuous_finsetSum _ fun r _ => (fourier _).continuous.comp QuotientAddGroup.continuous_mk).norm.pow 2))
      exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hc_int : IntegrableOn (fun _ : ℝ => 2 * B * ((N : ℝ) * (4 * δ ^ 2))⁻¹)
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :=
      continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hF1 : ∫ a in Set.Ioc (-1 / 2 : ℝ) (1 / 2), fejerKernel N (a : CircleT) = 1 := by
      rw [show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by ring,
        AddCircle.integral_preimage (1 : ℝ) (-1 / 2) (fejerKernel N),
        integral_fejerKernel N hN_pos]
    have hvol : volume.real (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
      rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]; ring
    rw [integral_add hF_int hc_int, integral_const_mul, hF1, mul_one, setIntegral_const, smul_eq_mul, hvol, one_mul]
  have htail_lt : 2 * B * ((N : ℝ) * (4 * δ ^ 2))⁻¹ < ε / 2 := by
    have hN_gt : (2 * B) / (2 * δ ^ 2 * ε) < (N : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left N₀ 1) hN
      linarith
    have hden_pos : 0 < (N : ℝ) * (4 * δ ^ 2) := by positivity
    rw [← div_eq_mul_inv, div_lt_iff₀ hden_pos]
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * δ ^ 2 * ε)).mp hN_gt
    linarith
  linarith

/-- Exact three-fold covering identity using real lifts: for continuous `f, W : CircleT → ℝ`,
`∫_𝕋 f(3 • θ) W(θ) dθ = (1/3) ∑_{j < 3} ∫_0^1 f(u) W((u + j)/3) du`. -/
private lemma integral_three_smul_eq (f W : C(CircleT, ℝ)) :
    ∫ θ : CircleT, f (3 • θ) * W θ =
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
        ∫ u in (0 : ℝ)..1, f (u : CircleT) * W (((u + (j : ℝ)) / 3 : ℝ) : CircleT) := by
  rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) 0]
  simp only [zero_add]
  have hcont : Continuous (fun a : ℝ => f (3 • (a : CircleT)) * W (a : CircleT)) :=
    (f.continuous.comp ((continuous_const_smul 3).comp QuotientAddGroup.continuous_mk)).mul
      (W.continuous.comp QuotientAddGroup.continuous_mk)
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => f (3 • (t : CircleT)) * W (t : CircleT)) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 3)) (hint (1 / 3) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (1 / 3) (2 / 3)) (hint (2 / 3) 1)]
  have hsub : ∀ j : ℕ,
      ∫ a in ((j : ℝ) / 3)..(((j : ℝ) + 1) / 3), f (3 • (a : CircleT)) * W (a : CircleT) =
        (1 / 3 : ℝ) * ∫ u in (0 : ℝ)..1, f (u : CircleT) * W (((u + (j : ℝ)) / 3 : ℝ) : CircleT) := by
    intro j
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun a : ℝ => f (3 • (a : CircleT)) * W (a : CircleT))
      (a := (0 : ℝ)) (b := 1) (c := (1 / 3 : ℝ)) (d := (j : ℝ) / 3) (by norm_num)
    simp only [mul_zero, zero_add, mul_one, inv_div, div_one] at hcomp
    have hhi : (1 / 3 : ℝ) + (j : ℝ) / 3 = ((j : ℝ) + 1) / 3 := by ring
    rw [hhi] at hcomp
    have hrew : ∀ u : ℝ, f (3 • (((1 / 3 : ℝ) * u + (j : ℝ) / 3 : ℝ) : CircleT)) *
        W (((1 / 3 : ℝ) * u + (j : ℝ) / 3 : ℝ) : CircleT) =
        f (u : CircleT) * W (((u + (j : ℝ)) / 3 : ℝ) : CircleT) := by
      intro u
      have harg : (1 / 3 : ℝ) * u + (j : ℝ) / 3 = (u + (j : ℝ)) / 3 := by ring
      rw [harg]
      congr 2
      rw [show (3 : ℕ) • (((u + (j : ℝ)) / 3 : ℝ) : CircleT) =
          (((3 : ℕ) * ((u + (j : ℝ)) / 3) : ℝ) : CircleT) by
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]]
      have h3 : (3 : ℕ) * ((u + (j : ℝ)) / 3) = u + (j : ℤ) := by push_cast; ring
      rw [h3, QuotientAddGroup.mk_add, mk_int_eq_zero, add_zero]
    simp_rw [hrew, smul_eq_mul] at hcomp
    linarith
  have h0 := hsub 0; have h1 := hsub 1; have h2 := hsub 2
  norm_num at h0 h1 h2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  linarith

/-- Limit of `polyLogWeight s t (a * M + b) / polyLogWeight s t (2 * M)` as `M → ∞`. -/
private lemma tendsto_polyLogWeight_ratio (s t : ℝ) (a : ℕ) (ha : 0 < a) (b : ℕ) :
    Tendsto (fun M : ℕ => polyLogWeight s t (a * M + b) / polyLogWeight s t (2 * M))
      atTop (nhds (((a : ℝ) / 2) ^ s)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbase : Tendsto (fun M : ℕ => ((a * M + b : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))
      atTop (nhds ((a : ℝ) / 2)) := by
    have h1 : ∀ᶠ M : ℕ in atTop,
        ((a * M + b : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) = (a : ℝ) / 2 + (b : ℝ) / (2 * (M : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hMne]
    rw [tendsto_congr' h1]
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))))
  have hrpow1 : Tendsto (fun M : ℕ => (((a * M + b : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) ^ s)
      atTop (nhds (((a : ℝ) / 2) ^ s)) :=
    (ContinuousAt.rpow_const (continuousAt_id) (Or.inl (by positivity : (a : ℝ) / 2 ≠ 0))).tendsto.comp hbase
  have hlog_ratio : Tendsto (fun M : ℕ =>
      (1 + Real.log ((a * M + b : ℕ) : ℝ)) / (1 + Real.log ((2 * M : ℕ) : ℝ)))
      atTop (nhds 1) := by
    have hrew : ∀ᶠ M : ℕ in atTop,
        (1 + Real.log ((a * M + b : ℕ) : ℝ)) / (1 + Real.log ((2 * M : ℕ) : ℝ)) =
          1 + Real.log (((a * M + b : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) /
            (1 + Real.log ((2 * M : ℕ) : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have h1 : (0 : ℝ) < ((a * M + b : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < a * M + b)
      have h2 : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M)
      have h3 : (1 + Real.log ((2 * M : ℕ) : ℝ)) ≠ 0 := by
        linarith [one_le_one_add_log (m := 2 * M) (by omega)]
      rw [Real.log_div h1.ne' h2.ne']; field_simp [h3]; ring
    rw [tendsto_congr' hrew]
    have hnum : Tendsto (fun M : ℕ => Real.log (((a * M + b : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)))
        atTop (nhds (Real.log ((a : ℝ) / 2))) :=
      (Real.continuousAt_log (by positivity)).tendsto.comp hbase
    have hden : Tendsto (fun M : ℕ => 1 + Real.log ((2 * M : ℕ) : ℝ)) atTop atTop := by
      have h2M : Tendsto (fun M : ℕ => ((2 * M : ℕ) : ℝ)) atTop atTop := by
        simpa [Nat.cast_mul] using tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      exact tendsto_atTop_add_const_left atTop 1 (Real.tendsto_log_atTop.comp h2M)
    simpa using tendsto_const_nhds.add (hnum.div_atTop hden)
  have hrpow2 : Tendsto (fun M : ℕ =>
      ((1 + Real.log ((a * M + b : ℕ) : ℝ)) / (1 + Real.log ((2 * M : ℕ) : ℝ))) ^ t)
      atTop (nhds 1) := by
    have h := (ContinuousAt.rpow_const (p := t) (x := (1 : ℝ)) continuousAt_id (Or.inl one_ne_zero)).tendsto.comp hlog_ratio
    simpa [Function.comp_def] using h
  have hprod := hrpow1.mul hrpow2
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  unfold polyLogWeight
  have h1 : (0 : ℝ) ≤ ((a * M + b : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ 1 + Real.log ((a * M + b : ℕ) : ℝ) := by linarith [one_le_one_add_log (m := a * M + b) (by nlinarith)]
  have h4 : (0 : ℝ) ≤ 1 + Real.log ((2 * M : ℕ) : ℝ) := by linarith [one_le_one_add_log (m := 2 * M) (by omega)]
  rw [Real.div_rpow h1 h2, Real.div_rpow h3 h4]; ring

private lemma fourier_sub_eq (n : ℤ) (x y : CircleT) :
    fourier (T := (1 : ℝ)) n (x - y) =
      fourier (T := (1 : ℝ)) (-n) y * fourier (T := (1 : ℝ)) n x := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
      change fourier (T := (1 : ℝ)) n ((a - b : ℝ) : CircleT) = _
      simp only [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_add]
      congr 1; push_cast; ring

private lemma fourier_nsmul_eq (n : ℤ) (k : ℕ) (x : CircleT) :
    fourier (T := (1 : ℝ)) n (k • x) = fourier (T := (1 : ℝ)) ((k : ℤ) * n) x := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    rw [show k • (a : CircleT) = (((k : ℝ) * a : ℝ) : CircleT) by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]]
    simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
    congr 1; push_cast; ring

private lemma riemann_lebesgue_circleT_neg (W : C(CircleT, ℝ)) :
    Tendsto (fun k : ℤ => ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) (-k) θ)
      atTop (nhds 0) := by
  have hconj : ∀ k : ℤ,
      ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) (-k) θ =
        (starRingEnd ℂ) (∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) k θ) := by
    intro k
    have hcont : Continuous (fun θ : CircleT => (W θ : ℂ) * fourier (T := (1 : ℝ)) k θ) :=
      (Complex.continuous_ofReal.comp W.continuous).mul (fourier _).continuous
    change ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) (-k) θ =
      Complex.conjCLE.toContinuousLinearMap (∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) k θ)
    rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    congr 1; ext θ
    simp
  simp_rw [hconj]
  have h := (Complex.conjCLE.continuous.tendsto 0).comp (riemann_lebesgue_circleT W)
  simpa [Function.comp_def, map_zero] using h

/-- Helper: expand `∫ ‖∑_{i ∈ I} c_i e(f_i θ)‖² W(θ)` as a finite double sum of Fourier integrals. -/
private lemma integral_norm_sq_trig_sum {ι : Type*} (I : Finset ι)
    (c : ι → ℂ) (freq : ι → ℤ) (W : C(CircleT, ℝ)) :
    ∫ θ : CircleT, ‖∑ i ∈ I, c i * fourier (T := (1 : ℝ)) (freq i) θ‖ ^ 2 * W θ =
      ∑ i ∈ I, ∑ j ∈ I,
        (c i * (starRingEnd ℂ) (c j) *
          ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) (freq i - freq j) θ).re := by
  have hpt : ∀ θ : CircleT,
      ‖∑ i ∈ I, c i * fourier (T := (1 : ℝ)) (freq i) θ‖ ^ 2 * W θ =
        (∑ i ∈ I, ∑ j ∈ I,
          c i * (starRingEnd ℂ) (c j) *
            ((W θ : ℂ) * fourier (T := (1 : ℝ)) (freq i - freq j) θ)).re := by
    intro θ
    let z : ℂ := ∑ i ∈ I, c i * fourier (T := (1 : ℝ)) (freq i) θ
    have hC : ((‖z‖ ^ 2 * W θ : ℝ) : ℂ) =
        ∑ i ∈ I, ∑ j ∈ I,
          c i * (starRingEnd ℂ) (c j) *
            ((W θ : ℂ) * fourier (T := (1 : ℝ)) (freq i - freq j) θ) := by
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp only [z]
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, ← fourier_neg]
      have hf : fourier (T := (1 : ℝ)) (freq i) θ * fourier (T := (1 : ℝ)) (-freq j) θ =
          fourier (T := (1 : ℝ)) (freq i - freq j) θ := by
        rw [← fourier_add, sub_eq_add_neg]
      rw [← hf]; ring
    have hre := congrArg Complex.re hC; dsimp only [z] at hre; rw [Complex.ofReal_re] at hre; exact hre
  simp_rw [hpt]
  have hcont_i : ∀ i ∈ I, Continuous (fun θ : CircleT => ∑ j ∈ I,
      c i * (starRingEnd ℂ) (c j) *
        ((W θ : ℂ) * fourier (T := (1 : ℝ)) (freq i - freq j) θ)) := fun i _ =>
    continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((Complex.continuous_ofReal.comp W.continuous).mul (fourier _).continuous)
  have hcont : Continuous (fun θ : CircleT => ∑ i ∈ I, ∑ j ∈ I,
      c i * (starRingEnd ℂ) (c j) *
        ((W θ : ℂ) * fourier (T := (1 : ℝ)) (freq i - freq j) θ)) :=
    continuous_finsetSum _ hcont_i
  change ∫ θ : CircleT, Complex.reCLM (∑ i ∈ I, ∑ j ∈ I,
      c i * (starRingEnd ℂ) (c j) *
        ((W θ : ℂ) * fourier (T := (1 : ℝ)) (freq i - freq j) θ)) = _
  rw [Complex.reCLM.integral_comp_comm
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_finsetSum _ (fun i hi => (hcont_i i hi).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp only [Complex.reCLM_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hint_j : ∀ j ∈ I, Integrable (fun θ : CircleT =>
      c i * (starRingEnd ℂ) (c j) * ((W θ : ℂ) * fourier (T := (1 : ℝ)) (freq i - freq j) θ)) := fun j _ =>
    (continuous_const.mul ((Complex.continuous_ofReal.comp W.continuous).mul
      (fourier _).continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum I hint_j, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]

private lemma cartier_weighted_circle_fejer_le {s t B : ℝ}
    (W : C(CircleT, ℝ))
    (hbdd : ∀ p : ℕ+ →₀ ℂ,
      weightedCircleNormSq (polyLogWeight s t) W (polyCartier p) ≤
        B ^ 2 * weightedCircleNormSq (polyLogWeight s t) W p)
    (α : CircleT) (N : ℕ) (hN : 1 ≤ N) :
    ((2 : ℝ) ^ (-(2 * s)) / 2) * (∫ θ : CircleT, fejerKernel N (θ - 2 • α) * W θ) +
      (((3 : ℝ) / 2) ^ (2 * s) / 2) * (∫ θ : CircleT, fejerKernel N (3 • θ - 2 • α) * W θ) ≤
      B ^ 2 * (∫ θ : CircleT, fejerKernel (2 * N) (θ - α) * W θ) := by
  let v := polyLogWeight s t
  let c (j : ℕ) : ℂ := ((Real.sqrt ((2 * N : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
    fourier (T := (1 : ℝ)) (-(j : ℤ)) α
  let idx (M j : ℕ) : ℕ+ := ⟨2 * (M + 1) + j, by omega⟩
  let q (M : ℕ) : ℕ+ →₀ ℂ :=
    ∑ j ∈ Finset.range (2 * N), Finsupp.single (idx M j) (c j)
  -- Step 1a: Evaluate `weightedCircleNormSq v W (q M) / v(2M)^2` and take `M → ∞`.
  have hRHS_lim : Tendsto (fun M : ℕ => weightedCircleNormSq v W (q M) / (v (2 * M)) ^ 2)
      atTop (nhds (∫ θ : CircleT, fejerKernel (2 * N) (θ - α) * W θ)) := by
    have hrew : ∀ᶠ M : ℕ in atTop,
        weightedCircleNormSq v W (q M) / (v (2 * M)) ^ 2 =
          ∑ j ∈ Finset.range (2 * N), ∑ k ∈ Finset.range (2 * N),
            ((((v (2 * (M + 1) + j) / v (2 * M) : ℝ) : ℂ) * c j) *
              (starRingEnd ℂ) (((v (2 * (M + 1) + k) / v (2 * M) : ℝ) : ℂ) * c k) *
              ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) ((j : ℤ) - (k : ℤ)) θ).re := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hv_pos : 0 < v (2 * M) := by
        unfold v polyLogWeight
        exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < 2 * M)) s)
          (Real.rpow_pos_of_pos (by linarith [one_le_one_add_log (m := 2 * M) (by omega)]) t)
      have hq_supp : (q M).support ⊆ (Finset.range (2 * N)).image (idx M) := by
        intro m hm; rw [Finsupp.mem_support_iff] at hm; by_contra hnot; apply hm
        dsimp only [q]; rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finsupp.single_apply, if_neg]; intro h; exact hnot (Finset.mem_image.mpr ⟨j, hj, h⟩)
      have hq_val : ∀ j ∈ Finset.range (2 * N), q M (idx M j) = c j := by
        intro j hj; dsimp only [q]; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; rw [Finsupp.single_apply, if_neg]; intro h
          have hv := congrArg Subtype.val h; dsimp [idx] at hv; omega
        · intro hnot; exact (hnot hj).elim
      unfold weightedCircleNormSq
      rw [← integral_div]
      have hpt : ∀ θ : CircleT,
          ‖weightedPolyEval v (q M) θ‖ ^ 2 * W θ / (v (2 * M)) ^ 2 =
            ‖∑ j ∈ Finset.range (2 * N),
              (((v (2 * (M + 1) + j) / v (2 * M) : ℝ) : ℂ) * c j) *
                fourier (T := (1 : ℝ)) ((2 * (M + 1) + j : ℕ) : ℤ) θ‖ ^ 2 * W θ := by
        intro θ
        rw [mul_div_right_comm, show ‖weightedPolyEval v (q M) θ‖ ^ 2 / (v (2 * M)) ^ 2 =
          ‖weightedPolyEval v (q M) θ / ((v (2 * M) : ℝ) : ℂ)‖ ^ 2 by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos, div_pow]]
        have hsum_eq : weightedPolyEval v (q M) θ / ((v (2 * M) : ℝ) : ℂ) =
            ∑ j ∈ Finset.range (2 * N),
              (((v (2 * (M + 1) + j) / v (2 * M) : ℝ) : ℂ) * c j) *
                fourier (T := (1 : ℝ)) ((2 * (M + 1) + j : ℕ) : ℤ) θ := by
          unfold weightedPolyEval
          rw [Finset.sum_subset hq_supp (fun m _ hm => by simp [Finsupp.notMem_support_iff.mp hm]),
            Finset.sum_image (fun i _ j _ h => by have := congrArg Subtype.val h; dsimp [idx] at this; omega), Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hq_val j hj]; dsimp only [idx]; rw [Complex.ofReal_div]; ring
        rw [hsum_eq]
      simp_rw [hpt]
      rw [integral_norm_sq_trig_sum (Finset.range (2 * N))
        (fun j => ((v (2 * (M + 1) + j) / v (2 * M) : ℝ) : ℂ) * c j)
        (fun j => ((2 * (M + 1) + j : ℕ) : ℤ)) W]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hf : ((2 * (M + 1) + j : ℕ) : ℤ) - ((2 * (M + 1) + k : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) := by
        push_cast; ring
      rw [hf]
    rw [tendsto_congr' hrew]
    have hlim : Tendsto (fun M : ℕ =>
        ∑ j ∈ Finset.range (2 * N), ∑ k ∈ Finset.range (2 * N),
          ((((v (2 * (M + 1) + j) / v (2 * M) : ℝ) : ℂ) * c j) *
            (starRingEnd ℂ) (((v (2 * (M + 1) + k) / v (2 * M) : ℝ) : ℂ) * c k) *
            ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) ((j : ℤ) - (k : ℤ)) θ).re)
        atTop (nhds (∑ j ∈ Finset.range (2 * N), ∑ k ∈ Finset.range (2 * N),
          ((c j * (starRingEnd ℂ) (c k) *
            ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) ((j : ℤ) - (k : ℤ)) θ)).re)) := by
      refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
      have hj := tendsto_polyLogWeight_ratio s t 2 (by decide) (2 + j)
      have hk := tendsto_polyLogWeight_ratio s t 2 (by decide) (2 + k)
      simp only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.one_rpow] at hj hk
      have hj' : Tendsto (fun M : ℕ => (((v (2 * (M + 1) + j) / v (2 * M) : ℝ) : ℂ) * c j))
          atTop (nhds (c j)) := by
        have h1 : Tendsto (fun M : ℕ => v (2 * (M + 1) + j) / v (2 * M)) atTop (nhds 1) := by
          convert hj using 1; ext M; congr 2; ring
        simpa using ((Complex.continuous_ofReal.tendsto 1).comp h1).mul tendsto_const_nhds
      have hk' : Tendsto (fun M : ℕ => (starRingEnd ℂ) (((v (2 * (M + 1) + k) / v (2 * M) : ℝ) : ℂ) * c k))
          atTop (nhds ((starRingEnd ℂ) (c k))) := by
        have h1 : Tendsto (fun M : ℕ => v (2 * (M + 1) + k) / v (2 * M)) atTop (nhds 1) := by
          convert hk using 1; ext M; congr 2; ring
        have h2 : Tendsto (fun M : ℕ => (((v (2 * (M + 1) + k) / v (2 * M) : ℝ) : ℂ) * c k))
            atTop (nhds (c k)) := by
          simpa using ((Complex.continuous_ofReal.tendsto 1).comp h1).mul tendsto_const_nhds
        exact (Complex.continuous_conj.tendsto _).comp h2
      exact (Complex.continuous_re.tendsto _).comp ((hj'.mul hk').mul tendsto_const_nhds)
    convert hlim using 1
    congr 1
    rw [← integral_norm_sq_trig_sum (Finset.range (2 * N)) c (fun j => (j : ℤ)) W]
    congr 1; ext θ; congr 1
    unfold fejerKernel
    have hsum_c : ∑ j ∈ Finset.range (2 * N), c j * fourier (T := (1 : ℝ)) (j : ℤ) θ =
        ((Real.sqrt ((2 * N : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
          ∑ j ∈ Finset.range (2 * N), fourier (T := (1 : ℝ)) (j : ℤ) (θ - α) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [c]; rw [mul_assoc, ← fourier_sub_eq]
    rw [hsum_c, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  -- Step 1b: Evaluate `weightedCircleNormSq v W (polyCartier (q M)) / v(2M)^2` and take `M → ∞`.
  have hLHS_lim : Tendsto (fun M : ℕ => weightedCircleNormSq v W (polyCartier (q M)) / (v (2 * M)) ^ 2)
      atTop (nhds (((2 : ℝ) ^ (-(2 * s)) / 2) * (∫ θ : CircleT, fejerKernel N (θ - 2 • α) * W θ) +
        (((3 : ℝ) / 2) ^ (2 * s) / 2) * (∫ θ : CircleT, fejerKernel N (3 • θ - 2 • α) * W θ))) := by
    let evIdx (M r : ℕ) : ℕ+ := ⟨M + 1 + r, by omega⟩
    let odIdx (M r : ℕ) : ℕ+ := ⟨3 * M + 5 + 3 * r, by omega⟩
    have hpolyQ : ∀ M : ℕ, 2 * N ≤ M →
        polyCartier (q M) =
          (∑ r ∈ Finset.range N, Finsupp.single (evIdx M r) (c (2 * r))) +
          (∑ r ∈ Finset.range N, Finsupp.single (odIdx M r) (c (2 * r + 1))) := by
      intro M _
      dsimp only [polyCartier, q]
      have hsum_map : ∀ s : Finset ℕ,
          (∑ j ∈ s, Finsupp.single (idx M j) (c j)).sum
            (fun m a => Finsupp.single (shortcutStepPNat m) a) =
          ∑ j ∈ s, Finsupp.single (shortcutStepPNat (idx M j)) (c j) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.sum_insert hj,
            Finsupp.sum_add_index' (fun a => Finsupp.single_zero (a := shortcutStepPNat a))
              (fun _ _ _ => Finsupp.single_add _ _ _),
            Finsupp.sum_single_index (Finsupp.single_zero _), ih, Finset.sum_insert hj]
      rw [hsum_map]
      have hsplit_gen : ∀ n : ℕ, ∑ j ∈ Finset.range (2 * n),
          Finsupp.single (shortcutStepPNat (idx M j)) (c j) =
          (∑ r ∈ Finset.range n, Finsupp.single (shortcutStepPNat (idx M (2 * r))) (c (2 * r))) +
          (∑ r ∈ Finset.range n, Finsupp.single (shortcutStepPNat (idx M (2 * r + 1))) (c (2 * r + 1))) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            ih, Finset.sum_range_succ, Finset.sum_range_succ]
          abel
      rw [hsplit_gen N]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        congr 1; apply Subtype.ext; change shortcutStep (2 * (M + 1) + 2 * r) = M + 1 + r
        have he : Even (2 * (M + 1) + 2 * r) := ⟨M + 1 + r, by ring⟩
        simp [shortcutStep, he]; omega
      · refine Finset.sum_congr rfl fun r _ => ?_
        congr 1; apply Subtype.ext; change shortcutStep (2 * (M + 1) + (2 * r + 1)) = 3 * M + 5 + 3 * r
        have ho : ¬ Even (2 * (M + 1) + (2 * r + 1)) := by rw [Nat.even_iff]; omega
        simp [shortcutStep, ho]; omega
    let I : Finset (ℕ ⊕ ℕ) := (Finset.range N).disjSum (Finset.range N)
    let coeffM (M : ℕ) : ℕ ⊕ ℕ → ℂ :=
      Sum.elim
        (fun r => ((v (M + 1 + r) / v (2 * M) : ℝ) : ℂ) * c (2 * r))
        (fun r => ((v (3 * M + 5 + 3 * r) / v (2 * M) : ℝ) : ℂ) * c (2 * r + 1))
    let freqM (M : ℕ) : ℕ ⊕ ℕ → ℤ :=
      Sum.elim
        (fun r => ((M + 1 + r : ℕ) : ℤ))
        (fun r => ((3 * M + 5 + 3 * r : ℕ) : ℤ))
    have hrew_Q : ∀ᶠ M : ℕ in atTop,
        weightedCircleNormSq v W (polyCartier (q M)) / (v (2 * M)) ^ 2 =
          ∑ i ∈ I, ∑ j ∈ I,
            (coeffM M i * (starRingEnd ℂ) (coeffM M j) *
              ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) (freqM M i - freqM M j) θ).re := by
      filter_upwards [Filter.eventually_ge_atTop (max (2 * N) 1)] with M hM
      have hM2N : 2 * N ≤ M := le_trans (le_max_left _ _) hM
      have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
      have hv_pos : 0 < v (2 * M) := by
        unfold v polyLogWeight
        exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < 2 * M)) s)
          (Real.rpow_pos_of_pos (by linarith [one_le_one_add_log (m := 2 * M) (by omega)]) t)
      have hPQ := hpolyQ M hM2N
      have hPQ_eval : ∀ θ : CircleT,
          weightedPolyEval v (polyCartier (q M)) θ / ((v (2 * M) : ℝ) : ℂ) =
            ∑ i ∈ I, coeffM M i * fourier (T := (1 : ℝ)) (freqM M i) θ := by
        intro θ
        have hsupp : (polyCartier (q M)).support ⊆
            I.image (Sum.elim (evIdx M) (odIdx M)) := by
          intro m hm; rw [Finsupp.mem_support_iff] at hm; by_contra hnot; apply hm
          rw [hPQ, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
          have h1 : ∑ r ∈ Finset.range N, (Finsupp.single (evIdx M r) (c (2 * r))) m = 0 :=
            Finset.sum_eq_zero fun r hr => by
              rw [Finsupp.single_apply, if_neg]; intro h
              exact hnot (Finset.mem_image.mpr ⟨Sum.inl r, Finset.inl_mem_disjSum.mpr hr, h⟩)
          have h2 : ∑ r ∈ Finset.range N, (Finsupp.single (odIdx M r) (c (2 * r + 1))) m = 0 :=
            Finset.sum_eq_zero fun r hr => by
              rw [Finsupp.single_apply, if_neg]; intro h
              exact hnot (Finset.mem_image.mpr ⟨Sum.inr r, Finset.inr_mem_disjSum.mpr hr, h⟩)
          rw [h1, h2, add_zero]
        have hinj_I : Set.InjOn (Sum.elim (evIdx M) (odIdx M)) (I : Set (ℕ ⊕ ℕ)) := by
          intro i hi j hj heq
          have hv : (Sum.elim (evIdx M) (odIdx M) i).1 = (Sum.elim (evIdx M) (odIdx M) j).1 :=
            congrArg Subtype.val heq
          rcases i with r₁ | r₁ <;> rcases j with r₂ | r₂
          · change M + 1 + r₁ = M + 1 + r₂ at hv; congr 1; omega
          · have hr1 : r₁ < N := Finset.mem_range.mp (Finset.inl_mem_disjSum.mp hi)
            change M + 1 + r₁ = 3 * M + 5 + 3 * r₂ at hv; omega
          · have hr2 : r₂ < N := Finset.mem_range.mp (Finset.inl_mem_disjSum.mp hj)
            change 3 * M + 5 + 3 * r₁ = M + 1 + r₂ at hv; omega
          · change 3 * M + 5 + 3 * r₁ = 3 * M + 5 + 3 * r₂ at hv; congr 1; omega
        have hval_ev : ∀ r ∈ Finset.range N, polyCartier (q M) (evIdx M r) = c (2 * r) := by
          intro r hr; rw [hPQ, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
          have h1 : ∑ i ∈ Finset.range N, (Finsupp.single (evIdx M i) (c (2 * i))) (evIdx M r) = c (2 * r) := by
            rw [Finset.sum_eq_single r]; · simp
            · intro i _ hir; rw [Finsupp.single_apply, if_neg]; intro h
              have := congrArg Subtype.val h; dsimp [evIdx] at this; omega
            · intro hnot; exact (hnot hr).elim
          have h2 : ∑ i ∈ Finset.range N, (Finsupp.single (odIdx M i) (c (2 * i + 1))) (evIdx M r) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [Finsupp.single_apply, if_neg]; intro h
              have := congrArg Subtype.val h; dsimp [evIdx, odIdx] at this
              rw [Finset.mem_range] at hr hi; omega
          rw [h1, h2, add_zero]
        have hval_od : ∀ r ∈ Finset.range N, polyCartier (q M) (odIdx M r) = c (2 * r + 1) := by
          intro r hr; rw [hPQ, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
          have h1 : ∑ i ∈ Finset.range N, (Finsupp.single (evIdx M i) (c (2 * i))) (odIdx M r) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [Finsupp.single_apply, if_neg]; intro h
              have := congrArg Subtype.val h; dsimp [evIdx, odIdx] at this
              rw [Finset.mem_range] at hr hi; omega
          have h2 : ∑ i ∈ Finset.range N, (Finsupp.single (odIdx M i) (c (2 * i + 1))) (odIdx M r) = c (2 * r + 1) := by
            rw [Finset.sum_eq_single r]; · simp
            · intro i _ hir; rw [Finsupp.single_apply, if_neg]; intro h
              have := congrArg Subtype.val h; dsimp [odIdx] at this; omega
            · intro hnot; exact (hnot hr).elim
          rw [h1, h2, zero_add]
        unfold weightedPolyEval
        rw [Finset.sum_subset hsupp (fun m _ hm => by simp [Finsupp.notMem_support_iff.mp hm]),
          Finset.sum_image hinj_I, Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        rcases i with r | r
        · have hr : r ∈ Finset.range N := Finset.inl_mem_disjSum.mp hi
          simp only [Sum.elim_inl, hval_ev r hr, coeffM, freqM]
          dsimp only [evIdx]
          rw [Complex.ofReal_div]; ring
        · have hr : r ∈ Finset.range N := Finset.inr_mem_disjSum.mp hi
          simp only [Sum.elim_inr, hval_od r hr, coeffM, freqM]
          dsimp only [odIdx]
          rw [Complex.ofReal_div]; ring
      unfold weightedCircleNormSq
      rw [← integral_div]
      have hpt : ∀ θ : CircleT,
          ‖weightedPolyEval v (polyCartier (q M)) θ‖ ^ 2 * W θ / (v (2 * M)) ^ 2 =
            ‖∑ i ∈ I, coeffM M i * fourier (T := (1 : ℝ)) (freqM M i) θ‖ ^ 2 * W θ := by
        intro θ
        rw [mul_div_right_comm, ← hPQ_eval θ, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hv_pos, div_pow]
      simp_rw [hpt]
      exact integral_norm_sq_trig_sum I (coeffM M) (freqM M) W
    rw [tendsto_congr' hrew_Q]
    let limCoeff : ℕ ⊕ ℕ → ℂ :=
      Sum.elim
        (fun r => (((2 : ℝ) ^ (-s) : ℝ) : ℂ) * c (2 * r))
        (fun r => ((((3 : ℝ) / 2) ^ s : ℝ) : ℂ) * c (2 * r + 1))
    have hcoeff_lim : ∀ i ∈ I, Tendsto (fun M : ℕ => coeffM M i) atTop (nhds (limCoeff i)) := by
      intro i _
      rcases i with r | r
      · simp only [coeffM, limCoeff, Sum.elim_inl]
        have h1 := tendsto_polyLogWeight_ratio s t 1 (by decide) (1 + r)
        have h2 : (((1 : ℕ) : ℝ) / 2) ^ s = (2 : ℝ) ^ (-s) := by
          rw [Nat.cast_one, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num)]
        rw [h2] at h1
        have h3 : Tendsto (fun M : ℕ => v (M + 1 + r) / v (2 * M)) atTop (nhds ((2 : ℝ) ^ (-s))) := by
          convert h1 using 1; ext M; congr 2; omega
        exact ((Complex.continuous_ofReal.tendsto _).comp h3).mul tendsto_const_nhds
      · simp only [coeffM, limCoeff, Sum.elim_inr]
        have h1 := tendsto_polyLogWeight_ratio s t 3 (by decide) (5 + 3 * r)
        rw [Nat.cast_ofNat] at h1
        have h3 : Tendsto (fun M : ℕ => v (3 * M + 5 + 3 * r) / v (2 * M)) atTop (nhds (((3 : ℝ) / 2) ^ s)) := by
          convert h1 using 1; ext M; congr 2; omega
        exact ((Complex.continuous_ofReal.tendsto _).comp h3).mul tendsto_const_nhds
    let limTerm (i j : ℕ ⊕ ℕ) : ℝ :=
      match i, j with
      | Sum.inl r₁, Sum.inl r₂ =>
          (limCoeff (Sum.inl r₁) * (starRingEnd ℂ) (limCoeff (Sum.inl r₂)) *
            ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) ((r₁ : ℤ) - (r₂ : ℤ)) θ).re
      | Sum.inr r₁, Sum.inr r₂ =>
          (limCoeff (Sum.inr r₁) * (starRingEnd ℂ) (limCoeff (Sum.inr r₂)) *
            ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) (3 * ((r₁ : ℤ) - (r₂ : ℤ))) θ).re
      | _, _ => 0
    have hterm_lim : ∀ i ∈ I, ∀ j ∈ I,
        Tendsto (fun M : ℕ =>
          (coeffM M i * (starRingEnd ℂ) (coeffM M j) *
            ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) (freqM M i - freqM M j) θ).re)
          atTop (nhds (limTerm i j)) := by
      intro i hi j hj
      rcases i with r₁ | r₁ <;> rcases j with r₂ | r₂
      · simp only [freqM, Sum.elim_inl, limTerm]
        have hdiff : ∀ M : ℕ, ((M + 1 + r₁ : ℕ) : ℤ) - ((M + 1 + r₂ : ℕ) : ℤ) = (r₁ : ℤ) - (r₂ : ℤ) := by
          intro M; push_cast; ring
        simp_rw [hdiff]
        exact (Complex.continuous_re.tendsto _).comp
          (((hcoeff_lim _ hi).mul ((Complex.continuous_conj.tendsto _).comp (hcoeff_lim _ hj))).mul
            tendsto_const_nhds)
      · simp only [freqM, Sum.elim_inl, Sum.elim_inr, limTerm]
        have hdiff : ∀ M : ℕ, ((M + 1 + r₁ : ℕ) : ℤ) - ((3 * M + 5 + 3 * r₂ : ℕ) : ℤ) =
            -((2 * (M : ℤ) + 4 + 3 * (r₂ : ℤ) - (r₁ : ℤ))) := by
          intro M; push_cast; ring
        simp_rw [hdiff]
        have hgo : Tendsto (fun M : ℕ => (2 * (M : ℤ) + 4 + 3 * (r₂ : ℤ) - (r₁ : ℤ))) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b; refine ⟨(b + r₁).toNat + 1, fun M hM => by omega⟩
        have hint0 := (riemann_lebesgue_circleT_neg W).comp hgo
        have hprod := ((hcoeff_lim _ hi).mul ((Complex.continuous_conj.tendsto _).comp (hcoeff_lim _ hj))).mul hint0
        rw [mul_zero] at hprod
        have h0 : Tendsto (fun M : ℕ => (coeffM M (Sum.inl r₁) * (starRingEnd ℂ) (coeffM M (Sum.inr r₂)) *
            ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) (-(2 * (M : ℤ) + 4 + 3 * (r₂ : ℤ) - (r₁ : ℤ))) θ).re)
            atTop (nhds (0 : ℂ).re) :=
          (Complex.continuous_re.tendsto 0).comp hprod
        simpa [Complex.zero_re] using h0
      · simp only [freqM, Sum.elim_inl, Sum.elim_inr, limTerm]
        have hdiff : ∀ M : ℕ, ((3 * M + 5 + 3 * r₁ : ℕ) : ℤ) - ((M + 1 + r₂ : ℕ) : ℤ) =
            2 * (M : ℤ) + 4 + 3 * (r₁ : ℤ) - (r₂ : ℤ) := by
          intro M; push_cast; ring
        simp_rw [hdiff]
        have hgo : Tendsto (fun M : ℕ => (2 * (M : ℤ) + 4 + 3 * (r₁ : ℤ) - (r₂ : ℤ))) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b; refine ⟨(b + r₂).toNat + 1, fun M hM => by omega⟩
        have hint0 := (riemann_lebesgue_circleT W).comp hgo
        have hprod := ((hcoeff_lim _ hi).mul ((Complex.continuous_conj.tendsto _).comp (hcoeff_lim _ hj))).mul hint0
        rw [mul_zero] at hprod
        have h0 : Tendsto (fun M : ℕ => (coeffM M (Sum.inr r₁) * (starRingEnd ℂ) (coeffM M (Sum.inl r₂)) *
            ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) (2 * (M : ℤ) + 4 + 3 * (r₁ : ℤ) - (r₂ : ℤ)) θ).re)
            atTop (nhds (0 : ℂ).re) :=
          (Complex.continuous_re.tendsto 0).comp hprod
        simpa [Complex.zero_re] using h0
      · simp only [freqM, Sum.elim_inr, limTerm]
        have hdiff : ∀ M : ℕ, ((3 * M + 5 + 3 * r₁ : ℕ) : ℤ) - ((3 * M + 5 + 3 * r₂ : ℕ) : ℤ) =
            3 * ((r₁ : ℤ) - (r₂ : ℤ)) := by
          intro M; push_cast; ring
        simp_rw [hdiff]
        exact (Complex.continuous_re.tendsto _).comp
          (((hcoeff_lim _ hi).mul ((Complex.continuous_conj.tendsto _).comp (hcoeff_lim _ hj))).mul
            tendsto_const_nhds)
    have hsum_lim := tendsto_finsetSum I fun i hi => tendsto_finsetSum I fun j hj => hterm_lim i hi j hj
    convert hsum_lim using 1
    congr 1
    dsimp only [I]
    rw [Finset.sum_disjSum]
    simp_rw [Finset.sum_disjSum, limTerm, Finset.sum_const_zero, add_zero, zero_add]
    congr 1
    · rw [← integral_norm_sq_trig_sum (Finset.range N) (fun r => limCoeff (Sum.inl r)) (fun r => (r : ℤ)) W,
        ← integral_const_mul]
      congr 1; ext θ
      unfold fejerKernel
      have hev_eval : ∑ r ∈ Finset.range N, limCoeff (Sum.inl r) * fourier (T := (1 : ℝ)) (r : ℤ) θ =
          (((2 : ℝ) ^ (-s) : ℝ) : ℂ) * ((Real.sqrt ((2 * N : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
            ∑ r ∈ Finset.range N, fourier (T := (1 : ℝ)) (r : ℤ) (θ - 2 • α) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        simp only [limCoeff, Sum.elim_inl, c]
        rw [fourier_sub_eq, fourier_nsmul_eq]
        have h2r : -((2 * r : ℕ) : ℤ) = (2 : ℕ) * (-(r : ℤ)) := by push_cast; ring
        rw [h2r]; ring
      rw [hev_eval, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by norm_num) _), abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : -s * ((2 : ℕ) : ℝ) = -(2 * s) := by push_cast; ring
      have h2 : ((2 * N : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) * (N : ℝ)⁻¹ := by push_cast; rw [mul_inv]; ring
      rw [h1, h2]; ring
    · have h3eq : ∑ r₁ ∈ Finset.range N, ∑ r₂ ∈ Finset.range N,
          (limCoeff (Sum.inr r₁) * (starRingEnd ℂ) (limCoeff (Sum.inr r₂)) *
            ∫ θ : CircleT, (W θ : ℂ) * fourier (T := (1 : ℝ)) (3 * ((r₁ : ℤ) - (r₂ : ℤ))) θ).re =
          ∫ θ : CircleT, ‖∑ r ∈ Finset.range N, limCoeff (Sum.inr r) *
            fourier (T := (1 : ℝ)) (3 * (r : ℤ)) θ‖ ^ 2 * W θ := by
        rw [integral_norm_sq_trig_sum (Finset.range N) (fun r => limCoeff (Sum.inr r))
          (fun r => 3 * (r : ℤ)) W]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
        have hf : 3 * ((r₁ : ℤ) - (r₂ : ℤ)) = 3 * (r₁ : ℤ) - 3 * (r₂ : ℤ) := by ring
        rw [hf]
      rw [h3eq, ← integral_const_mul]
      congr 1; ext θ
      unfold fejerKernel
      have hod_eval : ∑ r ∈ Finset.range N, limCoeff (Sum.inr r) * fourier (T := (1 : ℝ)) (3 * (r : ℤ)) θ =
          ((((3 : ℝ) / 2) ^ s : ℝ) : ℂ) * ((Real.sqrt ((2 * N : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
            fourier (T := (1 : ℝ)) (-1) α *
            ∑ r ∈ Finset.range N, fourier (T := (1 : ℝ)) (r : ℤ) (3 • θ - 2 • α) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        simp only [limCoeff, Sum.elim_inr, c]
        rw [fourier_sub_eq, fourier_nsmul_eq, fourier_nsmul_eq]
        have h1 : -((2 * r + 1 : ℕ) : ℤ) = (-1 : ℤ) + (2 : ℕ) * (-(r : ℤ)) := by push_cast; ring
        have h3 : ((3 : ℕ) : ℤ) * (r : ℤ) = 3 * (r : ℤ) := by push_cast; ring
        rw [h1, h3, fourier_add]; ring
      have hfnorm1 : ‖fourier (T := (1 : ℝ)) (-1) α‖ = 1 := by
        induction α using QuotientAddGroup.induction_on with
        | H x =>
          rw [fourier_coe_apply, Complex.ofReal_one, div_one]
          rw [show 2 * ↑Real.pi * Complex.I * ↑(-1 : ℤ) * ↑x = ↑(2 * Real.pi * (-1) * x) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [hod_eval, norm_mul, norm_mul, norm_mul, hfnorm1, mul_one, norm_inv,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by norm_num) _), abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        ← Real.rpow_natCast (((3 : ℝ) / 2) ^ s) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      have h1 : s * ((2 : ℕ) : ℝ) = 2 * s := by push_cast; ring
      have h2 : ((2 * N : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) * (N : ℝ)⁻¹ := by push_cast; rw [mul_inv]; ring
      rw [h1, h2]; ring
  have hineq_ev : ∀ᶠ M : ℕ in atTop,
      weightedCircleNormSq v W (polyCartier (q M)) / (v (2 * M)) ^ 2 ≤
        B ^ 2 * (weightedCircleNormSq v W (q M) / (v (2 * M)) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hbdd (q M)) (sq_nonneg _)
  exact le_of_tendsto_of_tendsto hLHS_lim (hRHS_lim.const_mul (B ^ 2)) hineq_ev

private noncomputable def fejerShiftCont (N : ℕ) (β : CircleT) : C(CircleT, ℝ) where
  toFun := fun u => fejerKernel N (u - β)
  continuous_toFun :=
    Continuous.mul continuous_const
      ((continuous_finsetSum _ fun _r _ => (fourier _).continuous.comp
        (continuous_id.sub continuous_const)).norm.pow 2)

private noncomputable def circleAvg3Raw (W : C(CircleT, ℝ)) (u : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (W ((u / 3 : ℝ) : CircleT) +
    W (((u + 1) / 3 : ℝ) : CircleT) +
    W (((u + 2) / 3 : ℝ) : CircleT))

private lemma circleAvg3Raw_add_one (W : C(CircleT, ℝ)) (u : ℝ) :
    circleAvg3Raw W (u + 1) = circleAvg3Raw W u := by
  unfold circleAvg3Raw
  have h0 : (u + 1 + 1) / 3 = (u + 2) / 3 := by ring
  have h1 : (u + 1 + 2) / 3 = u / 3 + 1 := by ring
  have h2 : (((u / 3 + 1 : ℝ) : CircleT)) = ((u / 3 : ℝ) : CircleT) := by
    rw [QuotientAddGroup.mk_add, show ((1 : ℝ) : CircleT) = (((1 : ℤ) : ℝ) : CircleT) by norm_num,
      mk_int_eq_zero, add_zero]
  rw [h0, h1, h2]; ring

private lemma circleAvg3Raw_add_int (W : C(CircleT, ℝ)) (u : ℝ) (m : ℤ) :
    circleAvg3Raw W (u + (m : ℝ)) = circleAvg3Raw W u := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => push_cast; rw [← add_assoc, circleAvg3Raw_add_one]; exact ih
  | pred n ih =>
    have h1 := circleAvg3Raw_add_one W (u + (-((n : ℝ) + 1)))
    have h2 : u + (-((n : ℝ) + 1)) + 1 = u + (-(n : ℝ)) := by ring
    rw [h2] at h1
    push_cast at ih ⊢
    have h3 : u + (-(n : ℝ) - 1) = u + (-((n : ℝ) + 1)) := by ring
    rw [h3]; linarith

private noncomputable def circleAvg3 (W : C(CircleT, ℝ)) : C(CircleT, ℝ) where
  toFun := fun u => Quotient.liftOn' u (circleAvg3Raw W) (by
    intro x y hrel
    rw [QuotientAddGroup.leftRel_apply] at hrel
    rcases AddSubgroup.mem_zmultiples_iff.mp hrel with ⟨m, hm⟩
    have hxy : y = x + (m : ℝ) := by
      have : (m : ℝ) = -x + y := by simpa [zsmul_eq_mul] using hm
      linarith
    rw [hxy, circleAvg3Raw_add_int])
  continuous_toFun := by
    refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
    have c1 : Continuous (fun u : ℝ => W ((u / 3 : ℝ) : CircleT)) :=
      W.continuous.comp (QuotientAddGroup.continuous_mk.comp (continuous_id.div_const 3))
    have c2 : Continuous (fun u : ℝ => W (((u + 1) / 3 : ℝ) : CircleT)) :=
      W.continuous.comp (QuotientAddGroup.continuous_mk.comp ((continuous_id.add continuous_const).div_const 3))
    have c3 : Continuous (fun u : ℝ => W (((u + 2) / 3 : ℝ) : CircleT)) :=
      W.continuous.comp (QuotientAddGroup.continuous_mk.comp ((continuous_id.add continuous_const).div_const 3))
    exact continuous_const.mul ((c1.add c2).add c3)

private lemma circleAvg3_mk (W : C(CircleT, ℝ)) (u : ℝ) :
    circleAvg3 W (u : CircleT) = circleAvg3Raw W u := rfl

private lemma integral_three_smul_eq_circleAvg3 (f W : C(CircleT, ℝ)) :
    ∫ θ : CircleT, f (3 • θ) * W θ =
      ∫ u : CircleT, f u * circleAvg3 W u := by
  rw [integral_three_smul_eq f W, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0]
  simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat]
  have hcont_j : ∀ j : ℝ, IntervalIntegrable
      (fun u : ℝ => f (u : CircleT) * W (((u + j) / 3 : ℝ) : CircleT)) volume 0 1 := fun j =>
    ((f.continuous.comp QuotientAddGroup.continuous_mk).mul
      (W.continuous.comp (QuotientAddGroup.continuous_mk.comp
        ((continuous_id.add continuous_const).div_const 3)))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add (hcont_j 0) (hcont_j 1),
    ← intervalIntegral.integral_add ((hcont_j 0).add (hcont_j 1)) (hcont_j 2),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [circleAvg3_mk, circleAvg3Raw]
  simp only [add_zero]
  ring

private lemma integral_fejer_three_smul_eq (W : C(CircleT, ℝ)) (β : CircleT) (N : ℕ) :
    ∫ θ : CircleT, fejerKernel N (3 • θ - β) * W θ =
      ∫ u : CircleT, fejerKernel N (u - β) * circleAvg3 W u :=
  integral_three_smul_eq_circleAvg3 (fejerShiftCont N β) W

/-- **Pointwise Cartier transfer inequality for continuous circle weights:**
If `polyCartier` is bounded with constant `B ≥ 0` in `weightedCircleNormSq (polyLogWeight s t) W`
for continuous `W ≥ 0`, then at EVERY `α ∈ CircleT` with real lift `a : ℝ`:
`((2^(-(2*s)) / 2) * W (2 • α) + (((3/2)^(2*s)) / 6) * ∑_{j < 3} W ((2*a + j)/3)) ≤ B^2 * W α`. -/
theorem cartier_weighted_circle_pointwise_le {s t B : ℝ} (_hB : 0 ≤ B)
    (W : C(CircleT, ℝ)) (_hW_nn : ∀ θ, 0 ≤ W θ)
    (hbdd : ∀ p : ℕ+ →₀ ℂ,
      weightedCircleNormSq (polyLogWeight s t) W (polyCartier p) ≤
        B ^ 2 * weightedCircleNormSq (polyLogWeight s t) W p)
    (a : ℝ) :
    ((2 : ℝ) ^ (-(2 * s)) / 2) * W (2 • (a : CircleT)) +
      (((3 : ℝ) / 2) ^ (2 * s) / 6) *
        (W (((2 * a : ℝ) / 3 : ℝ) : CircleT) +
         W (((2 * a + 1 : ℝ) / 3 : ℝ) : CircleT) +
         W (((2 * a + 2 : ℝ) / 3 : ℝ) : CircleT)) ≤
      B ^ 2 * W (a : CircleT) := by
  have hlim_even : Tendsto (fun N : ℕ => ∫ θ : CircleT, fejerKernel N (θ - 2 • (a : CircleT)) * W θ)
      atTop (nhds (W (2 • (a : CircleT)))) := tendsto_fejerKernel_mul W (2 • (a : CircleT))
  have hlim_rhs : Tendsto (fun N : ℕ => ∫ θ : CircleT, fejerKernel (2 * N) (θ - (a : CircleT)) * W θ)
      atTop (nhds (W (a : CircleT))) :=
    (tendsto_fejerKernel_mul W (a : CircleT)).comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩)
  have hlim_odd : Tendsto (fun N : ℕ => ∫ θ : CircleT, fejerKernel N (3 • θ - 2 • (a : CircleT)) * W θ)
      atTop (nhds (circleAvg3 W (2 • (a : CircleT)))) := by
    simp_rw [integral_fejer_three_smul_eq W (2 • (a : CircleT))]
    exact tendsto_fejerKernel_mul (circleAvg3 W) (2 • (a : CircleT))
  have havg_2a : circleAvg3 W (2 • (a : CircleT)) = (1 / 3 : ℝ) *
      (W (((2 * a : ℝ) / 3 : ℝ) : CircleT) +
       W (((2 * a + 1 : ℝ) / 3 : ℝ) : CircleT) +
       W (((2 * a + 2 : ℝ) / 3 : ℝ) : CircleT)) := by
    have h2a : 2 • (a : CircleT) = ((2 * a : ℝ) : CircleT) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; push_cast; rfl
    rw [h2a, circleAvg3_mk, circleAvg3Raw]
  have hLHS_N := (hlim_even.const_mul ((2 : ℝ) ^ (-(2 * s)) / 2)).add
    (hlim_odd.const_mul (((3 : ℝ) / 2) ^ (2 * s) / 2))
  have hRHS_N := hlim_rhs.const_mul (B ^ 2)
  have hfinal : ((2 : ℝ) ^ (-(2 * s)) / 2) * W (2 • (a : CircleT)) +
      (((3 : ℝ) / 2) ^ (2 * s) / 2) * circleAvg3 W (2 • (a : CircleT)) ≤
      B ^ 2 * W (a : CircleT) :=
    le_of_tendsto_of_tendsto hLHS_N hRHS_N
      (Filter.eventually_atTop.mpr ⟨1, fun N hN =>
        cartier_weighted_circle_fejer_le W hbdd (a : CircleT) N hN⟩)
  rw [havg_2a] at hfinal
  have hcoef : (((3 : ℝ) / 2) ^ (2 * s) / 2) *
      ((1 / 3 : ℝ) * (W (((2 * a : ℝ) / 3 : ℝ) : CircleT) +
        W (((2 * a + 1 : ℝ) / 3 : ℝ) : CircleT) +
        W (((2 * a + 2 : ℝ) / 3 : ℝ) : CircleT))) =
      (((3 : ℝ) / 2) ^ (2 * s) / 6) *
        (W (((2 * a : ℝ) / 3 : ℝ) : CircleT) +
         W (((2 * a + 1 : ℝ) / 3 : ℝ) : CircleT) +
         W (((2 * a + 2 : ℝ) / 3 : ℝ) : CircleT)) := by ring
  rw [hcoef] at hfinal
  exact hfinal

/-- **Unconditional Vanishing-Circle-Weight Unboundedness Theorem:**
Let `W : C(CircleT, ℝ)` be continuous and nonnegative. If the literal shortcut Cartier operator
`polyCartier` is bounded on analytic polynomials in `weightedCircleNormSq (polyLogWeight s t) W`
and `W` is not identically zero, then `∀ θ : CircleT, 0 < W θ` (equivalently, `min W > 0`).
In particular, ANY continuous weight with even a single zero makes `Q` unbounded! -/
theorem cartier_weighted_circle_min_pos {s t B : ℝ} (hB : 0 ≤ B)
    (W : C(CircleT, ℝ)) (hW_nn : ∀ θ, 0 ≤ W θ)
    (hW_ne : ∃ θ₀ : CircleT, 0 < W θ₀)
    (hbdd : ∀ p : ℕ+ →₀ ℂ,
      weightedCircleNormSq (polyLogWeight s t) W (polyCartier p) ≤
        B ^ 2 * weightedCircleNormSq (polyLogWeight s t) W p) :
    ∀ θ : CircleT, 0 < W θ := by
  -- Contrapositively, if `W α = 0`, then `W` vanishes on `{((2^j a + k) / 3^j : CircleT)}` for all `j, k`,
  -- which is dense in `CircleT`, forcing `W ≡ 0`!
  intro α
  by_contra hnotpos
  have hWα : W α = 0 := le_antisymm (not_lt.mp hnotpos) (hW_nn α)
  -- Step 1: Zero propagation `W (a : CircleT) = 0 → ∀ k : ℤ, W ((2*a + k)/3) = 0`.
  have hprop : ∀ a : ℝ, W (a : CircleT) = 0 →
      ∀ k : ℤ, W ((((2 * a + (k : ℝ)) / 3 : ℝ) : CircleT)) = 0 := by
    intro a ha k
    have hineq := cartier_weighted_circle_pointwise_le hB W hW_nn hbdd a
    rw [ha, mul_zero] at hineq
    have hc1 : 0 < (2 : ℝ) ^ (-(2 * s)) / 2 := by positivity
    have hc2 : 0 < ((3 : ℝ) / 2) ^ (2 * s) / 6 := by positivity
    have hsum0 : W (((2 * a : ℝ) / 3 : ℝ) : CircleT) +
        W (((2 * a + 1 : ℝ) / 3 : ℝ) : CircleT) +
        W (((2 * a + 2 : ℝ) / 3 : ℝ) : CircleT) = 0 := by
      have hnn1 : 0 ≤ ((2 : ℝ) ^ (-(2 * s)) / 2) * W (2 • (a : CircleT)) :=
        mul_nonneg hc1.le (hW_nn _)
      have hnn2 : 0 ≤ W (((2 * a : ℝ) / 3 : ℝ) : CircleT) +
          W (((2 * a + 1 : ℝ) / 3 : ℝ) : CircleT) +
          W (((2 * a + 2 : ℝ) / 3 : ℝ) : CircleT) :=
        add_nonneg (add_nonneg (hW_nn _) (hW_nn _)) (hW_nn _)
      nlinarith
    have hw0 := hW_nn (((2 * a : ℝ) / 3 : ℝ) : CircleT)
    have hw1 := hW_nn (((2 * a + 1 : ℝ) / 3 : ℝ) : CircleT)
    have hw2 := hW_nn (((2 * a + 2 : ℝ) / 3 : ℝ) : CircleT)
    have h0 : W (((2 * a : ℝ) / 3 : ℝ) : CircleT) = 0 := by linarith
    have h1 : W (((2 * a + 1 : ℝ) / 3 : ℝ) : CircleT) = 0 := by linarith
    have h2 : W (((2 * a + 2 : ℝ) / 3 : ℝ) : CircleT) = 0 := by linarith
    -- Reduce `k mod 3`: `(2a + k)/3 = (2a + r)/3 + q` where `r = k % 3 ∈ {0, 1, 2}` and `q = k / 3 : ℤ`.
    have hkr : k = 3 * (k / 3) + k % 3 := by omega
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hshift : (((2 * a + (k : ℝ)) / 3 : ℝ) : CircleT) =
        (((2 * a + ((k % 3 : ℤ) : ℝ)) / 3 : ℝ) : CircleT) := by
      have hdiv : (2 * a + (k : ℝ)) / 3 = (2 * a + ((k % 3 : ℤ) : ℝ)) / 3 + ((k / 3 : ℤ) : ℝ) := by
        have hkR : (k : ℝ) = 3 * ((k / 3 : ℤ) : ℝ) + ((k % 3 : ℤ) : ℝ) := by exact_mod_cast hkr
        rw [hkR]; ring
      rw [hdiv, QuotientAddGroup.mk_add, mk_int_eq_zero, add_zero]
    rw [hshift]
    rcases hrem with hr | hr | hr <;> rw [hr]
    · simpa using h0
    · simpa using h1
    · simpa using h2
  -- Step 2: By induction on `j : ℕ`, `W (((2^j * a₀ + k) / 3^j : ℝ) : CircleT) = 0` for ALL `j : ℕ, k : ℤ`!
  obtain ⟨a₀, ha₀⟩ := QuotientAddGroup.mk_surjective α
  have hWa₀ : W (a₀ : CircleT) = 0 := by rwa [ha₀]
  have hgrid : ∀ (j : ℕ) (k : ℤ),
      W (((((2 : ℝ) ^ j * a₀ + (k : ℝ)) / (3 : ℝ) ^ j : ℝ) : CircleT)) = 0 := by
    intro j
    induction j with
    | zero =>
      intro k
      simp only [pow_zero, one_mul, div_one, QuotientAddGroup.mk_add, mk_int_eq_zero, add_zero]
      exact hWa₀
    | succ j ih =>
      intro k
      -- Since `3^j` is odd, pick `r ∈ {0, 1}` so `k - r` is divisible by `2`? No: pick `m ∈ {0, 1}`
      -- so `k + m * 3^j` is even? Wait: `(2 * ((2^j a₀ + t) / 3^j) + r) / 3 = (2^(j+1) a₀ + 2*t + r*3^j) / 3^(j+1)`!
      -- Since `3^j` is odd, for ANY `k : ℤ`, either `k` is even (`r = 0, t = k / 2`) or `k - 3^j` is even (`r = 1, t = (k - 3^j) / 2`)!
      have h3j_odd_all : ∀ n : ℕ, ((3 : ℤ) ^ n) % 2 = 1 := by
        intro n; induction n with
        | zero => decide
        | succ n ihn => rw [pow_succ, Int.mul_emod, ihn]; decide
      have h3j_odd := h3j_odd_all j
      by_cases hke : k % 2 = 0
      · have h1 := hprop (((2 : ℝ) ^ j * a₀ + ((k / 2 : ℤ) : ℝ)) / (3 : ℝ) ^ j) (ih (k / 2)) 0
        have heq : (2 * (((2 : ℝ) ^ j * a₀ + ((k / 2 : ℤ) : ℝ)) / (3 : ℝ) ^ j) + ((0 : ℤ) : ℝ)) / 3 =
            ((2 : ℝ) ^ (j + 1) * a₀ + (k : ℝ)) / (3 : ℝ) ^ (j + 1) := by
          have hk2 : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : k = 2 * (k / 2))
          rw [hk2, pow_succ', pow_succ']; push_cast; field_simp; ring
        rwa [heq] at h1
      · let t : ℤ := (k - (3 : ℤ) ^ j) / 2
        have hkt : k = 2 * t + (3 : ℤ) ^ j := by dsimp [t]; omega
        have h1 := hprop (((2 : ℝ) ^ j * a₀ + (t : ℝ)) / (3 : ℝ) ^ j) (ih t) 1
        have heq : (2 * (((2 : ℝ) ^ j * a₀ + (t : ℝ)) / (3 : ℝ) ^ j) + ((1 : ℤ) : ℝ)) / 3 =
            ((2 : ℝ) ^ (j + 1) * a₀ + (k : ℝ)) / (3 : ℝ) ^ (j + 1) := by
          have hkR : (k : ℝ) = 2 * (t : ℝ) + (3 : ℝ) ^ j := by exact_mod_cast hkt
          rw [hkR, pow_succ', pow_succ']; push_cast; field_simp; ring
        rwa [heq] at h1
  -- Step 3: Approximate `θ₀` within `1 / 3^j` on the grid and take `j → ∞` to contradict `0 < W θ₀`!
  obtain ⟨θ₀, hθ₀_pos⟩ := hW_ne
  obtain ⟨b₀, hb₀⟩ := QuotientAddGroup.mk_surjective θ₀
  let seq (j : ℕ) : ℝ :=
    ((2 : ℝ) ^ j * a₀ + ((⌊(3 : ℝ) ^ j * b₀ - (2 : ℝ) ^ j * a₀⌋ : ℤ) : ℝ)) / (3 : ℝ) ^ j
  have hseq_tendsto : Tendsto (fun j : ℕ => (seq j : CircleT)) atTop (nhds θ₀) := by
    rw [← hb₀]
    refine QuotientAddGroup.continuous_mk.continuousAt.tendsto.comp ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨j₀, fun j hj => ?_⟩
    rw [Real.dist_eq]
    have hfl1 := Int.floor_le ((3 : ℝ) ^ j * b₀ - (2 : ℝ) ^ j * a₀)
    have hfl2 := Int.lt_floor_add_one ((3 : ℝ) ^ j * b₀ - (2 : ℝ) ^ j * a₀)
    have h3j_pos : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
    have hdiff_le : |seq j - b₀| ≤ 1 / (3 : ℝ) ^ j := by
      dsimp only [seq]
      have hsub : ((2 : ℝ) ^ j * a₀ + ↑⌊(3 : ℝ) ^ j * b₀ - (2 : ℝ) ^ j * a₀⌋) / (3 : ℝ) ^ j - b₀ =
          ((↑⌊(3 : ℝ) ^ j * b₀ - (2 : ℝ) ^ j * a₀⌋) - ((3 : ℝ) ^ j * b₀ - (2 : ℝ) ^ j * a₀)) / (3 : ℝ) ^ j := by
        field_simp [h3j_pos.ne']; ring
      rw [hsub, abs_div, abs_of_pos h3j_pos, div_le_div_iff_of_pos_right h3j_pos]
      rw [abs_le]; constructor <;> linarith
    have h3j_gt : (1 / ε) < (3 : ℝ) ^ j := by
      have h1 : (j₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have h2 : (j : ℝ) < (3 : ℝ) ^ j := by
        have : j < 3 ^ j := Nat.lt_pow_self (by decide : 1 < 3)
        exact_mod_cast this
      linarith
    have hinv_lt : 1 / (3 : ℝ) ^ j < ε := by
      rw [div_lt_iff₀ h3j_pos]
      have := (div_lt_iff₀ hε).mp h3j_gt
      linarith
    linarith
  have hW_tendsto : Tendsto (fun j : ℕ => W (seq j : CircleT)) atTop (nhds (W θ₀)) :=
    (W.continuous.tendsto θ₀).comp hseq_tendsto
  have hW_zero : ∀ j : ℕ, W (seq j : CircleT) = 0 := fun j =>
    hgrid j ⌊(3 : ℝ) ^ j * b₀ - (2 : ℝ) ^ j * a₀⌋
  simp_rw [hW_zero] at hW_tendsto
  have h0eq : (0 : ℝ) = W θ₀ := tendsto_nhds_unique tendsto_const_nhds hW_tendsto
  linarith

/-! ## Section 4: Unconditional Pure-Survivor Exclusion from Rational-Translation Signed Base-`b` IFS Attractors -/

/-- A compact null real self-similar attractor of a finite signed rational-translation base-`b`
IFS: `F ⊆ ℝ` is compact, `volume F = 0`, and every `y ∈ F` satisfies `y = ε * b^{-k} * y' + t`
for some `y' ∈ F` and some `(ε, k, t)` in a finite family with `ε ∈ {-1, 1}`, `k ≥ 1`, `t ∈ ℚ`. -/
structure RationalSelfSimilarAttractor (b : ℕ) (F : Set ℝ) : Prop where
  hb : 2 ≤ b
  compact : IsCompact F
  null : volume F = 0
  maps : ∃ (S : Finset (ℤ × ℕ × ℚ)),
    (∀ m ∈ S, (m.1 = 1 ∨ m.1 = -1) ∧ 1 ≤ m.2.1) ∧
    ∀ y ∈ F, ∃ m ∈ S, ∃ y' ∈ F,
      y = (m.1 : ℝ) * ((b : ℝ) ^ m.2.1)⁻¹ * y' + (m.2.2 : ℝ)

/-- Every base-`b` normal point `x ∈ CircleT` has dense `b`-orbit after any positive integer
scaling `D • x`. -/
theorem normal_mul_orbit_dense {b D : ℕ} (hb : 2 ≤ b) (hD : 1 ≤ D) {x : CircleT}
    (hnorm : IsNormalInBase b x) :
    Dense (Set.range (fun n : ℕ => (b ^ n * D) • x)) := by
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective y
  -- Pick a real open interval `(y₀ - δ, y₀ + δ)` mapped into `Metric.ball y ε`, and shift to `[0, 1)`.
  have hcont_mk : Continuous (QuotientAddGroup.mk : ℝ → CircleT) := QuotientAddGroup.continuous_mk
  rw [Metric.continuous_iff] at hcont_mk
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont_mk y₀ ε hε
  let y₁ : ℝ := Int.fract y₀
  have hy₁_mk : (y₁ : CircleT) = y := by
    rw [← hy₀]
    dsimp only [y₁, Int.fract]
    have hsub : y₀ - (⌊y₀⌋ : ℝ) = y₀ + (((-⌊y₀⌋ : ℤ) : ℝ)) := by push_cast; ring
    rw [hsub, QuotientAddGroup.mk_add, mk_int_eq_zero (-⌊y₀⌋), add_zero]
  have hy₁_ge : 0 ≤ y₁ := Int.fract_nonneg y₀
  have hy₁_lt : y₁ < 1 := Int.fract_lt_one y₀
  -- Pick a small subinterval `[c / b^K, (c + 1) / b^K)` inside `[0, 1)` within `δ₀` of `y₁`.
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 / (b : ℝ) ^ K < δ := by
    have htend : Tendsto (fun K : ℕ => (2 : ℝ) / (b : ℝ) ^ K) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < b)))
    exact (htend.eventually (gt_mem_nhds hδ_pos)).exists
  have hbK_pos : (0 : ℝ) < (b : ℝ) ^ K := by positivity
  -- Choose `c < b^K` with `|c / b^K - y₁| ≤ 1 / b^K` (so the whole interval `[c/b^K, (c+1)/b^K]` is within `2/b^K < δ` of `y₁`).
  let c : ℕ := min (⌊y₁ * (b : ℝ) ^ K⌋.toNat) (b ^ K - 1)
  have hc_lt : c < b ^ K := by
    have : 1 ≤ b ^ K := Nat.one_le_pow K b (by omega)
    dsimp [c]; omega
  -- Choose `M` large enough that `2 / b^M < 1 / (D * b^K)`.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 ≤ M ∧ (2 : ℝ) * (D : ℝ) * (b : ℝ) ^ K < (b : ℝ) ^ M := by
    have htend := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < b) : (1 : ℝ) < (b : ℝ))
    obtain ⟨M₀, hM₀⟩ := (htend.eventually (Filter.eventually_gt_atTop (2 * (D : ℝ) * (b : ℝ) ^ K))).exists
    refine ⟨max M₀ 1, le_max_right _ _, lt_of_lt_of_le hM₀
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (le_max_left _ _))⟩
  have hbM_pos : (0 : ℝ) < (b : ℝ) ^ M := by positivity
  -- Pick `u : ℕ` such that `[u / b^M, (u + 1) / b^M) ⊆ [c / (D * b^K), (c + 1) / (D * b^K))`!
  let loR : ℝ := (c : ℝ) / ((D : ℝ) * (b : ℝ) ^ K)
  let u : ℕ := ⌊loR * (b : ℝ) ^ M⌋.toNat + 1
  have hloR_nn : 0 ≤ loR := by dsimp [loR]; positivity
  have hu_ge : loR ≤ (u : ℝ) / (b : ℝ) ^ M := by
    rw [le_div_iff₀ hbM_pos]
    dsimp only [u]
    have hfl := Int.lt_floor_add_one (loR * (b : ℝ) ^ M)
    have hnn : 0 ≤ ⌊loR * (b : ℝ) ^ M⌋ := Int.floor_nonneg.mpr (mul_nonneg hloR_nn hbM_pos.le)
    have hcast : ((⌊loR * (b : ℝ) ^ M⌋.toNat : ℕ) : ℝ) = (⌊loR * (b : ℝ) ^ M⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    push_cast; rw [hcast]; linarith
  have hu_hi : ((u + 1 : ℕ) : ℝ) / (b : ℝ) ^ M ≤ ((c + 1 : ℕ) : ℝ) / ((D : ℝ) * (b : ℝ) ^ K) := by
    have hfl := Int.floor_le (loR * (b : ℝ) ^ M)
    have hnn : 0 ≤ ⌊loR * (b : ℝ) ^ M⌋ := Int.floor_nonneg.mpr (mul_nonneg hloR_nn hbM_pos.le)
    have hcast : ((⌊loR * (b : ℝ) ^ M⌋.toNat : ℕ) : ℝ) = (⌊loR * (b : ℝ) ^ M⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hstep : ((u + 1 : ℕ) : ℝ) / (b : ℝ) ^ M ≤ loR + 2 / (b : ℝ) ^ M := by
      dsimp only [u]; push_cast; rw [hcast]
      rw [div_le_iff₀ hbM_pos]; field_simp [hbM_pos.ne']; linarith
    have h2lt : 2 / (b : ℝ) ^ M ≤ 1 / ((D : ℝ) * (b : ℝ) ^ K) := by
      rw [div_le_div_iff₀ hbM_pos (by positivity)]
      linarith [hM.2]
    have hsum : loR + 1 / ((D : ℝ) * (b : ℝ) ^ K) = ((c + 1 : ℕ) : ℝ) / ((D : ℝ) * (b : ℝ) ^ K) := by
      dsimp only [loR]; push_cast; ring
    linarith
  have hu_lt : u < b ^ M := by
    have h1 : ((u + 1 : ℕ) : ℝ) / (b : ℝ) ^ M ≤ 1 := by
      refine hu_hi.trans ?_
      rw [div_le_one (by positivity)]
      have hc1 : ((c + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ K := by exact_mod_cast hc_lt
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      nlinarith
    have h2 : ((u + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ M := (div_le_one hbM_pos).mp h1
    have h3 : u + 1 ≤ b ^ M := by exact_mod_cast h2
    omega
  -- Form the length-`M` base-`b` word `w` of `u`: `w[j] = (u / b^(M - 1 - j)) % b`.
  let w : List ℕ := List.ofFn (fun j : Fin M => (u / b ^ (M - 1 - j.val)) % b)
  have hw_len : w.length = M := by simp [w]
  have hw_pos : 0 < w.length := by rw [hw_len]; exact hM.1
  have hw_dig : ∀ d ∈ w, d < b := by
    intro d hd; simp only [w, List.mem_ofFn] at hd
    rcases hd with ⟨j, rfl⟩; exact Nat.mod_lt _ (by omega)
  -- By normality, `blockCount b w x N / N → b^{-M} > 0`, so `w` occurs at some index `n`!
  have hfreq := hnorm w hw_pos hw_dig
  have hpos_lim : (0 : ℝ) < ((b : ℝ) ^ w.length)⁻¹ := by positivity
  obtain ⟨N, hN⟩ := (hfreq.eventually (lt_mem_nhds hpos_lim)).exists
  have hbc_pos : 0 < blockCount b w x N := by
    by_contra h0; push Not at h0
    have hzero : blockCount b w x N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hzero, Nat.cast_zero, zero_div] at hN; linarith
  obtain ⟨n, hn_mem⟩ := Finset.card_pos.mp hbc_pos
  have hn_dig : ∀ j : Fin w.length, baseDigitT b x (n + j.val) = w[j] :=
    (Finset.mem_filter.mp hn_mem).2
  -- Show `u / b^M ≤ Int.fract (b^n * t) < (u + 1) / b^M`!
  have hfract_bounds : (u : ℝ) / (b : ℝ) ^ M ≤ Int.fract ((b : ℝ) ^ n * t) ∧
      Int.fract ((b : ℝ) ^ n * t) < ((u + 1 : ℕ) : ℝ) / (b : ℝ) ^ M := by
    -- Let `r = Int.fract (b^n * t) ∈ [0, 1)` and `v = ⌊r * b^M⌋.toNat < b^M`.
    -- Its `j`-th base-`b` digit `baseDigit b r j` equals `baseDigit b t (n + j) = w[j] = (u / b^(M-1-j)) % b`!
    let r : ℝ := Int.fract ((b : ℝ) ^ n * t)
    have hr0 : 0 ≤ r := Int.fract_nonneg _
    have hr1 : r < 1 := Int.fract_lt_one _
    let v : ℕ := ⌊r * (b : ℝ) ^ M⌋.toNat
    have hv_nn : 0 ≤ ⌊r * (b : ℝ) ^ M⌋ := Int.floor_nonneg.mpr (mul_nonneg hr0 hbM_pos.le)
    have hv_cast : (v : ℝ) = (⌊r * (b : ℝ) ^ M⌋ : ℝ) := by dsimp only [v]; exact_mod_cast Int.toNat_of_nonneg hv_nn
    have hv_lo : (v : ℝ) / (b : ℝ) ^ M ≤ r := by
      rw [div_le_iff₀ hbM_pos, hv_cast]; exact Int.floor_le _
    have hv_hi : r < ((v + 1 : ℕ) : ℝ) / (b : ℝ) ^ M := by
      rw [lt_div_iff₀ hbM_pos]; push_cast; rw [hv_cast]; exact Int.lt_floor_add_one _
    have hv_lt : v < b ^ M := by
      have : (v : ℝ) < (b : ℝ) ^ M := by
        have := mul_lt_mul_of_pos_right hr1 hbM_pos
        rw [one_mul] at this
        exact lt_of_le_of_lt (by rw [hv_cast]; exact Int.floor_le _) this
      exact_mod_cast this
    -- Show `v = u` by comparing all `M` base-`b` digits!
    have hdig_eq : ∀ k : ℕ, k < M → (v / b ^ (M - 1 - k)) % b = (u / b ^ (M - 1 - k)) % b := by
      intro k hk
      have h1 := baseDigit_of_cylinder hb hk hv_lo hv_hi
      have h2 : baseDigit b r k = baseDigit b t (n + k) := by
        unfold baseDigit
        dsimp only [r]
        have hpow_mul : (b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * t) =
            (b : ℝ) ^ (n + k) * t - ((b ^ k * ⌊(b : ℝ) ^ n * t⌋ : ℤ) : ℝ) := by
          rw [Int.fract, mul_sub, pow_add, mul_comm ((b : ℝ) ^ n), mul_assoc]; push_cast; ring

        have hb_fract : Int.fract ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * t)) =
            Int.fract ((b : ℝ) ^ (n + k) * t) := by
          rw [hpow_mul, sub_eq_add_neg, show -((b ^ k * ⌊(b : ℝ) ^ n * t⌋ : ℤ) : ℝ) =
            ((-(b ^ k * ⌊(b : ℝ) ^ n * t⌋) : ℤ) : ℝ) by push_cast; rfl, Int.fract_add_intCast]
        simp only [hb_fract]
      have h3 : baseDigit b t (n + k) = w[k]'(by rw [hw_len]; exact hk) := by
        have := hn_dig ⟨k, by rw [hw_len]; exact hk⟩
        rw [← ht, baseDigitT_mk] at this
        exact this
      have h4 : w[k]'(by rw [hw_len]; exact hk) = (u / b ^ (M - 1 - k)) % b := by
        simp [w]
      rw [← h1, h2, h3, h4]
    have hvu : v = u := by
      -- Two numbers `< b^M` with identical base-`b` digits at all positions `0..M-1` are equal.
      have hrec : ∀ m : ℕ, m ≤ M → v % b ^ m = u % b ^ m := by
        intro m
        induction m with
        | zero => intro _; simp [Nat.mod_one]
        | succ m ih =>
          intro hm
          have hd := hdig_eq (M - 1 - m) (by omega)
          have hsub : M - 1 - (M - 1 - m) = m := by omega
          rw [hsub] at hd
          have hlo := ih (by omega)
          have hmod_step : ∀ x : ℕ, x % b ^ (m + 1) = (x / b ^ m % b) * b ^ m + x % b ^ m := fun x => by
            have h1 := (Nat.div_add_mod x (b ^ m)).symm
            have h2 := (Nat.div_add_mod (x / b ^ m) b).symm
            have h3 : x = b ^ (m + 1) * (x / b ^ m / b) + ((x / b ^ m % b) * b ^ m + x % b ^ m) := by
              calc x = b ^ m * (x / b ^ m) + x % b ^ m := h1
                _ = b ^ m * (b * (x / b ^ m / b) + x / b ^ m % b) + x % b ^ m := by rw [← h2]
                _ = b ^ (m + 1) * (x / b ^ m / b) + ((x / b ^ m % b) * b ^ m + x % b ^ m) := by
                    rw [pow_succ]; ring
            have hlt : (x / b ^ m % b) * b ^ m + x % b ^ m < b ^ (m + 1) := by
              have ha : x / b ^ m % b + 1 ≤ b := Nat.mod_lt (x / b ^ m) (by omega : 0 < b)
              have hb' := Nat.mod_lt x (pow_pos (by omega : 0 < b) m)
              calc (x / b ^ m % b) * b ^ m + x % b ^ m
                  < (x / b ^ m % b) * b ^ m + b ^ m := Nat.add_lt_add_left hb' _
                _ = (x / b ^ m % b + 1) * b ^ m := by ring
                _ ≤ b * b ^ m := Nat.mul_le_mul_right _ ha
                _ = b ^ (m + 1) := by rw [pow_succ']
            conv_lhs => rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          have h1 := hmod_step v
          have h2 := hmod_step u
          rw [h1, h2, hd, hlo]
      have hM_eq := hrec M le_rfl
      rwa [Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt hu_lt] at hM_eq
    rw [← hvu]
    exact ⟨hv_lo, hv_hi⟩
  -- Hence `(b^n * D) • x = ((D * Int.fract (b^n * t)) : CircleT)` lies within `ε` of `y`!
  refine ⟨(b ^ n * D) • x, ?_, ⟨n, rfl⟩⟩
  have hpoint_eq : (b ^ n * D) • x = ((D * Int.fract ((b : ℝ) ^ n * t) : ℝ) : CircleT) := by
    rw [← ht, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have hdiff : ((b ^ n * D : ℕ) : ℝ) * t =
        (D : ℝ) * Int.fract ((b : ℝ) ^ n * t) + (((D : ℤ) * ⌊(b : ℝ) ^ n * t⌋ : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [hdiff, QuotientAddGroup.mk_add, mk_int_eq_zero, add_zero]
  rw [hpoint_eq]
  have hD_bounds : (c : ℝ) / (b : ℝ) ^ K ≤ (D : ℝ) * Int.fract ((b : ℝ) ^ n * t) ∧
      (D : ℝ) * Int.fract ((b : ℝ) ^ n * t) < ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ K := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    constructor
    · have h1 := mul_le_mul_of_nonneg_left (hu_ge.trans hfract_bounds.1) hD_pos.le
      have h2 : (D : ℝ) * loR = (c : ℝ) / (b : ℝ) ^ K := by
        dsimp only [loR]; field_simp [hD_pos.ne']
      linarith
    · have h1 := mul_lt_mul_of_pos_left (hfract_bounds.2.trans_le hu_hi) hD_pos
      have h2 : (D : ℝ) * (((c + 1 : ℕ) : ℝ) / ((D : ℝ) * (b : ℝ) ^ K)) = ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ K := by
        field_simp [hD_pos.ne']
      linarith
  have hclose_y1 : |(D : ℝ) * Int.fract ((b : ℝ) ^ n * t) - y₁| < δ₀ := by
    have hc_dist : |(c : ℝ) / (b : ℝ) ^ K - y₁| ≤ 1 / (b : ℝ) ^ K := by
      have h1 : ⌊y₁ * (b : ℝ) ^ K⌋.toNat < b ^ K := by
        have hlt : y₁ * (b : ℝ) ^ K < (b : ℝ) ^ K := by nlinarith
        have hfl := Int.floor_le (y₁ * (b : ℝ) ^ K)
        have hnn : 0 ≤ ⌊y₁ * (b : ℝ) ^ K⌋ := Int.floor_nonneg.mpr (mul_nonneg hy₁_ge hbK_pos.le)
        have : ((⌊y₁ * (b : ℝ) ^ K⌋.toNat : ℕ) : ℝ) < (b : ℝ) ^ K := by
          have hc : ((⌊y₁ * (b : ℝ) ^ K⌋.toNat : ℕ) : ℝ) = (⌊y₁ * (b : ℝ) ^ K⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          linarith
        exact_mod_cast this
      have hc_eq : c = ⌊y₁ * (b : ℝ) ^ K⌋.toNat := by dsimp [c]; omega
      rw [hc_eq]
      have hnn : 0 ≤ ⌊y₁ * (b : ℝ) ^ K⌋ := Int.floor_nonneg.mpr (mul_nonneg hy₁_ge hbK_pos.le)
      have hcast : ((⌊y₁ * (b : ℝ) ^ K⌋.toNat : ℕ) : ℝ) = (⌊y₁ * (b : ℝ) ^ K⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast, abs_le]
      have hfl1 := Int.floor_le (y₁ * (b : ℝ) ^ K)
      have hfl2 := Int.lt_floor_add_one (y₁ * (b : ℝ) ^ K)
      have hd1 : (⌊y₁ * (b : ℝ) ^ K⌋ : ℝ) / (b : ℝ) ^ K ≤ y₁ := by
        rw [div_le_iff₀ hbK_pos]; exact hfl1
      have hd2 : y₁ < ((⌊y₁ * (b : ℝ) ^ K⌋ : ℝ) + 1) / (b : ℝ) ^ K := by
        rw [lt_div_iff₀ hbK_pos]; exact hfl2
      have hsplit : ((⌊y₁ * (b : ℝ) ^ K⌋ : ℝ) + 1) / (b : ℝ) ^ K =
          (⌊y₁ * (b : ℝ) ^ K⌋ : ℝ) / (b : ℝ) ^ K + 1 / (b : ℝ) ^ K := by ring
      constructor <;> linarith
    have htri : |(D : ℝ) * Int.fract ((b : ℝ) ^ n * t) - (c : ℝ) / (b : ℝ) ^ K| ≤ 1 / (b : ℝ) ^ K := by
      rw [abs_le]; constructor <;> push_cast at hD_bounds
      · linarith [show (0 : ℝ) < 1 / (b : ℝ) ^ K by positivity]
      · have : ((c : ℝ) + 1) / (b : ℝ) ^ K - (c : ℝ) / (b : ℝ) ^ K = 1 / (b : ℝ) ^ K := by ring
        linarith
    have hsum := abs_add_le ((D : ℝ) * Int.fract ((b : ℝ) ^ n * t) - (c : ℝ) / (b : ℝ) ^ K)
      ((c : ℝ) / (b : ℝ) ^ K - y₁)
    rw [sub_add_sub_cancel] at hsum
    have h2K : 1 / (b : ℝ) ^ K + 1 / (b : ℝ) ^ K = 2 / (b : ℝ) ^ K := by ring
    linarith [min_le_left δ₀ (1 / 4)]
  -- Shift by `⌊y₀⌋` so `(D * fract) + ⌊y₀⌋` is within `δ₀` of `y₀` and projects to the same `CircleT` point!
  let z : ℝ := (D : ℝ) * Int.fract ((b : ℝ) ^ n * t) + (⌊y₀⌋ : ℝ)
  have hz_mk : (z : CircleT) = ((D * Int.fract ((b : ℝ) ^ n * t) : ℝ) : CircleT) := by
    dsimp only [z]; rw [QuotientAddGroup.mk_add, mk_int_eq_zero, add_zero]
  rw [← hz_mk, ← hy₀]
  refine hδ₀ z ?_
  rw [Real.dist_eq]
  have hzy : z - y₀ = (D : ℝ) * Int.fract ((b : ℝ) ^ n * t) - y₁ := by
    dsimp only [z, y₁, Int.fract]; ring
  rwa [hzy]

/-- Projection of a `RationalSelfSimilarAttractor b F` to `CircleT` contains NO base-`b` normal point. -/
theorem not_normal_of_mem_rationalSelfSimilar {b : ℕ} {F : Set ℝ}
    (hF : RationalSelfSimilarAttractor b F) {x : CircleT}
    (hx : x ∈ (QuotientAddGroup.mk : ℝ → CircleT) '' F) :
    ¬ IsNormalInBase b x := by
  intro hnorm
  obtain ⟨S, hS_ok, hS_cov⟩ := hF.maps
  -- Clear all rational denominators by `D = ∏_{m ∈ S} m.2.2.den ≥ 1`.
  let D : ℕ := ∏ m ∈ S, m.2.2.den
  have hD_pos : 1 ≤ D := by
    have : 0 < D := Finset.prod_pos fun m _ => m.2.2.den_pos
    omega
  have hD_int : ∀ m ∈ S, ∃ z : ℤ, (D : ℝ) * (m.2.2 : ℝ) = (z : ℝ) := by
    intro m hm
    have hdvd : m.2.2.den ∣ D := Finset.dvd_prod_of_mem (fun x => x.2.2.den) hm
    rcases hdvd with ⟨q, hq⟩
    refine ⟨m.2.2.num * (q : ℤ), ?_⟩
    rw [Rat.cast_def, hq]; push_cast
    have hden_ne : (m.2.2.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.2.2.den_ne_zero
    field_simp [hden_ne]
  let kMax : ℕ := max 1 (S.sup (fun m => m.2.1))
  let q : ℝ → CircleT := QuotientAddGroup.mk
  -- Define the compact null trapping set `E := ⋃ r < kMax, ((b^r * D) • (q '' F) ∪ -((b^r * D) • (q '' F)))`.
  let piece (r : ℕ) : Set CircleT :=
    ((fun u : CircleT => (b ^ r * D) • u) '' (q '' F)) ∪
    ((fun u : CircleT => -((b ^ r * D) • u)) '' (q '' F))
  let E : Set CircleT := ⋃ r ∈ Finset.range kMax, piece r
  -- Step 1: For EVERY `y ∈ F` and EVERY `n : ℕ`, `(b^n * D) • q y ∈ E`!
  have horbit_in_E : ∀ (n : ℕ) (y : ℝ), y ∈ F → (b ^ n * D) • q y ∈ E := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hyF
      by_cases hlt : n < kMax
      · exact Set.mem_biUnion (Finset.mem_range.mpr hlt) (Or.inl ⟨q y, ⟨y, hyF, rfl⟩, rfl⟩)
      · obtain ⟨m, hmS, y', hy'F, hy_eq⟩ := hS_cov y hyF
        obtain ⟨hε, hk1⟩ := hS_ok m hmS
        have hk_le : m.2.1 ≤ kMax := le_trans (Finset.le_sup (f := fun x => x.2.1) hmS) (le_max_right _ _)
        have hn_ge : m.2.1 ≤ n := by omega
        obtain ⟨z, hz⟩ := hD_int m hmS
        -- `(b^{k} * D) • q y = m.1 • (D • q y')` in `CircleT`!
        have hstep : (b ^ m.2.1 * D) • q y = m.1 • (D • q y') := by
          dsimp only [q]
          rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_zsmul,
            nsmul_eq_mul, nsmul_eq_mul, zsmul_eq_mul, hy_eq]
          have hcalc : ((b ^ m.2.1 * D : ℕ) : ℝ) * ((m.1 : ℝ) * ((b : ℝ) ^ m.2.1)⁻¹ * y' + (m.2.2 : ℝ)) =
              (m.1 : ℝ) * ((D : ℝ) * y') + (((b : ℤ) ^ m.2.1 * z : ℤ) : ℝ) := by
            have hb_ne : (b : ℝ) ^ m.2.1 ≠ 0 := by
              have hb2 := hF.hb; have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
              positivity
            push_cast
            calc (b : ℝ) ^ m.2.1 * (D : ℝ) * ((m.1 : ℝ) * ((b : ℝ) ^ m.2.1)⁻¹ * y' + (m.2.2 : ℝ))
                = ((b : ℝ) ^ m.2.1 * ((b : ℝ) ^ m.2.1)⁻¹) * ((m.1 : ℝ) * ((D : ℝ) * y')) +
                  (b : ℝ) ^ m.2.1 * ((D : ℝ) * (m.2.2 : ℝ)) := by ring
              _ = 1 * ((m.1 : ℝ) * ((D : ℝ) * y')) + (b : ℝ) ^ m.2.1 * (z : ℝ) := by
                  rw [mul_inv_cancel₀ hb_ne, hz]
              _ = (m.1 : ℝ) * ((D : ℝ) * y') + (b : ℝ) ^ m.2.1 * (z : ℝ) := by ring
          rw [hcalc, QuotientAddGroup.mk_add, mk_int_eq_zero, add_zero]
        -- Scale by `b^{n - m.2.1}`:
        have hmul_step : (b ^ n * D) • q y = m.1 • ((b ^ (n - m.2.1) * D) • q y') := by
          have hpow : b ^ n * D = b ^ (n - m.2.1) * (b ^ m.2.1 * D) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn_ge]
          rw [hpow, mul_smul, hstep, smul_comm, ← mul_smul]
        have hrec := ih (n - m.2.1) (by omega) y' hy'F
        rw [hmul_step]
        rcases hε with h1 | hm1
        · rw [h1, one_zsmul]; exact hrec
        · rw [hm1, neg_one_zsmul]
          -- `E` is symmetric under negation!
          rcases Set.mem_iUnion₂.mp hrec with ⟨r, hr, hmem | hmem⟩
          · refine Set.mem_iUnion₂.mpr ⟨r, hr, Or.inr ?_⟩
            rcases hmem with ⟨u, hu, hu_eq⟩; exact ⟨u, hu, by rw [← hu_eq]⟩
          · refine Set.mem_iUnion₂.mpr ⟨r, hr, Or.inl ?_⟩
            rcases hmem with ⟨u, hu, hu_eq⟩; exact ⟨u, hu, by rw [← hu_eq, neg_neg]⟩
  -- Step 2: `E` is closed and has Haar measure `0`, hence `E ≠ Set.univ`!
  have hE_closed : IsClosed E := by
    refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun r _ => ?_
    have hqF : IsCompact (q '' F) := hF.compact.image QuotientAddGroup.continuous_mk
    exact (hqF.image (continuous_const_smul _)).isClosed.union
      (hqF.image ((continuous_const_smul _).neg)).isClosed
  have hE_null : volume E = 0 := by
    -- First show `volume (q '' F) = 0` via `AddCircle.measurePreserving_mk` on `[m, m + 1]` covers!
    have hqF_null : volume (q '' F) = 0 := by
      have hcov : q '' F ⊆ ⋃ m : ℤ, q '' (F ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1)) := by
        intro u hu; rcases hu with ⟨y, hyF, rfl⟩
        refine Set.mem_iUnion.mpr ⟨⌈y⌉ - 1, y, ⟨hyF, ?_⟩, rfl⟩
        have h1 := Int.le_ceil y
        have h2 := Int.ceil_lt_add_one y
        constructor <;> push_cast <;> linarith
      refine measure_mono_null hcov (measure_iUnion_null fun m => ?_)
      have hmp := AddCircle.measurePreserving_mk (1 : ℝ) (m : ℝ)
      have hsub : F ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1) ⊆ q ⁻¹' (q '' (F ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1))) :=
        Set.subset_preimage_image _ _
      -- Actually `q` is injective on `Ioc m (m + 1)`, so `q ⁻¹' (q '' A) ∩ Ioc m (m + 1) = A`!
      have hpre_eq : q ⁻¹' (q '' (F ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1))) ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1) =
          F ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1) := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨⟨y, ⟨hyF, hyI⟩, hqy⟩, haI⟩
          have hrel := QuotientAddGroup.eq.mp hqy
          rcases hrel with ⟨k, hk⟩
          have hya : a = y + (k : ℝ) := by
            have : (k : ℝ) = -y + a := by simpa [zsmul_eq_mul] using hk
            linarith
          have hk0 : k = 0 := by
            have hlt1 : (k : ℝ) < 1 := by linarith [haI.2, hyI.1]
            have hgt1 : (-1 : ℝ) < (k : ℝ) := by linarith [haI.1, hyI.2]
            have h1 : k < 1 := by exact_mod_cast hlt1
            have h2 : -1 < k := by exact_mod_cast hgt1
            omega
          subst hk0; simp only [Int.cast_zero, add_zero] at hya; subst hya
          exact ⟨hyF, haI⟩
        · rintro ⟨haF, haI⟩; exact ⟨⟨a, ⟨haF, haI⟩, rfl⟩, haI⟩
      have hmeas_q : MeasurableSet (q '' (F ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1))) := by
        -- `F ∩ Ioc m (m+1) = ⋃ n ≥ 1, F ∩ Icc (m + 1/(n+1)) (m + 1)` is a countable union of compacts!
        have hsig : F ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1) =
            ⋃ n : ℕ, F ∩ Set.Icc ((m : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)) ((m : ℝ) + 1) := by
          ext a; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_iUnion, Set.mem_Icc]
          constructor
          · rintro ⟨haF, hlo, hhi⟩
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlo)
            exact ⟨n, haF, by push_cast at hn ⊢; linarith, hhi⟩
          · rintro ⟨n, haF, hlo, hhi⟩
            have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
            exact ⟨haF, by linarith, hhi⟩
        rw [hsig, Set.image_iUnion]
        refine MeasurableSet.iUnion fun n => ?_
        exact ((hF.compact.inter_right isClosed_Icc).image QuotientAddGroup.continuous_mk).isClosed.measurableSet
      rw [← hmp.measure_preimage hmeas_q.nullMeasurableSet, Measure.restrict_apply (hmp.measurable hmeas_q),
        hpre_eq]
      exact measure_mono_null Set.inter_subset_left hF.null
    -- Image of a real null set under `y ↦ (c : ℝ) * y` is null, hence `q '' ((c •) '' F) = (c •) '' (q '' F)` is null!
    have hsmul_null : ∀ c : ℕ, 0 < c → volume ((fun u : CircleT => c • u) '' (q '' F)) = 0 := by
      intro c hc
      -- `(c •) '' (q '' F) = q '' ((fun y => (c : ℝ) * y) '' F)`, and `volume ((c : ℝ) * · '' F) = 0`!
      have himg_eq : (fun u : CircleT => c • u) '' (q '' F) =
          q '' ((fun y : ℝ => (c : ℝ) * y) '' F) := by
        ext u; simp only [Set.mem_image, exists_exists_and_eq_and]
        constructor
        · rintro ⟨y, hyF, rfl⟩
          exact ⟨y, hyF, by dsimp [q]; rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]⟩
        · rintro ⟨y, hyF, rfl⟩
          exact ⟨y, hyF, by dsimp [q]; rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]⟩
      rw [himg_eq]
      have hF_scaled_null : volume ((fun y : ℝ => (c : ℝ) * y) '' F) = 0 := by
        change volume ((c : ℝ) • F) = 0
        rw [Measure.addHaar_smul, hF.null, mul_zero]
      have hF_scaled_cpt : IsCompact ((fun y : ℝ => (c : ℝ) * y) '' F) :=
        hF.compact.image (continuous_const.mul continuous_id)
      -- Repeat the exact same covering null proof for `F' := (c * ·) '' F`:
      let F' := (fun y : ℝ => (c : ℝ) * y) '' F
      have hcov : q '' F' ⊆ ⋃ m : ℤ, q '' (F' ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1)) := by
        intro u hu; rcases hu with ⟨y, hyF, rfl⟩
        refine Set.mem_iUnion.mpr ⟨⌈y⌉ - 1, y, ⟨hyF, ?_⟩, rfl⟩
        have h1 := Int.le_ceil y; have h2 := Int.ceil_lt_add_one y
        constructor <;> push_cast <;> linarith
      refine measure_mono_null hcov (measure_iUnion_null fun m => ?_)
      have hmp := AddCircle.measurePreserving_mk (1 : ℝ) (m : ℝ)
      have hpre_eq : q ⁻¹' (q '' (F' ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1))) ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1) =
          F' ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1) := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨⟨y, ⟨hyF, hyI⟩, hqy⟩, haI⟩
          rcases QuotientAddGroup.eq.mp hqy with ⟨k, hk⟩
          have hya : a = y + (k : ℝ) := by
            have : (k : ℝ) = -y + a := by simpa [zsmul_eq_mul] using hk
            linarith
          have hk0 : k = 0 := by
            have h1 : k < 1 := by exact_mod_cast (by linarith [haI.2, hyI.1] : (k : ℝ) < 1)
            have h2 : -1 < k := by exact_mod_cast (by linarith [haI.1, hyI.2] : (-1 : ℝ) < (k : ℝ))
            omega
          subst hk0; simp only [Int.cast_zero, add_zero] at hya; subst hya
          exact ⟨hyF, haI⟩
        · rintro ⟨haF, haI⟩; exact ⟨⟨a, ⟨haF, haI⟩, rfl⟩, haI⟩
      have hmeas_q : MeasurableSet (q '' (F' ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1))) := by
        have hsig : F' ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1) =
            ⋃ n : ℕ, F' ∩ Set.Icc ((m : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)) ((m : ℝ) + 1) := by
          ext a; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_iUnion, Set.mem_Icc]
          constructor
          · rintro ⟨haF, hlo, hhi⟩
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlo)
            exact ⟨n, haF, by push_cast at hn ⊢; linarith, hhi⟩
          · rintro ⟨n, haF, hlo, hhi⟩
            have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
            exact ⟨haF, by linarith, hhi⟩
        rw [hsig, Set.image_iUnion]
        exact MeasurableSet.iUnion fun n =>
          ((hF_scaled_cpt.inter_right isClosed_Icc).image QuotientAddGroup.continuous_mk).isClosed.measurableSet
      rw [← hmp.measure_preimage hmeas_q.nullMeasurableSet, Measure.restrict_apply (hmp.measurable hmeas_q),
        hpre_eq]
      exact measure_mono_null Set.inter_subset_left hF_scaled_null
    refine measure_iUnion_null fun r => measure_iUnion_null fun _ => ?_
    have hb2 := hF.hb
    have hc_pos : 0 < b ^ r * D := Nat.mul_pos (pow_pos (by omega) r) (by omega)
    have h1 := hsmul_null (b ^ r * D) hc_pos
    have h2 : volume ((fun u : CircleT => -((b ^ r * D) • u)) '' (q '' F)) = 0 := by
      have hneg_eq : (fun u : CircleT => -((b ^ r * D) • u)) '' (q '' F) =
          Neg.neg '' ((fun u : CircleT => (b ^ r * D) • u) '' (q '' F)) := by
        ext u; simp only [Set.mem_image, exists_exists_and_eq_and]
      rw [hneg_eq, show Neg.neg '' ((fun u : CircleT => (b ^ r * D) • u) '' (q '' F)) =
          Neg.neg ⁻¹' ((fun u : CircleT => (b ^ r * D) • u) '' (q '' F)) from
        congrFun (Set.image_eq_preimage_of_inverse neg_neg neg_neg) _,
        Measure.measurePreserving_neg volume |>.measure_preimage
          (((hF.compact.image QuotientAddGroup.continuous_mk).image
            (continuous_const_smul _)).isClosed.measurableSet.nullMeasurableSet)]
      exact h1
    exact measure_union_null h1 h2
  -- Step 3: `E` is closed with measure `0`, while `volume univ = 1 > 0`, so `Eᶜ` is nonempty open,
  -- contradicting density of `{(b^n * D) • x}`!
  have hE_ne_univ : E ≠ Set.univ := by
    intro huniv
    have hv1 : volume (Set.univ : Set CircleT) = 1 := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
    rw [huniv, hv1] at hE_null
    exact one_ne_zero hE_null
  obtain ⟨y₀, hy₀_not⟩ : ∃ y₀ : CircleT, y₀ ∉ E := by
    by_contra hall; push Not at hall
    exact hE_ne_univ (Set.eq_univ_of_forall hall)
  rcases hx with ⟨y, hyF, rfl⟩
  have hdense := normal_mul_orbit_dense hF.hb hD_pos hnorm
  have hmem_cl : y₀ ∈ closure (Set.range (fun n : ℕ => (b ^ n * D) • q y)) := hdense y₀
  have hsub : Set.range (fun n : ℕ => (b ^ n * D) • q y) ⊆ E := by
    rintro _ ⟨n, rfl⟩; exact horbit_in_E n y hyF
  exact hy₀_not (hE_closed.closure_subset_iff.mpr hsub hmem_cl)

/-- **Unconditional Pure-Survivor Exclusion from Countable Rational Signed Self-Similar Attractors:**
No nonempty closed `AntipodalFree` or `Symmetric` five-slot survivor `K ⊆ CircleT` is contained
in a countable union of circle projections of compact null attractors of finite signed
rational-translation base-`b_m` IFSs (even with varying bases `b_m ≥ 2`). -/
theorem pure_fiveSlotSurvivor_not_subset_countable_rational_selfSimilar
    {K : Set CircleT} (hK : IsClosed K) (hKne : K.Nonempty)
    (hsurv : FiveSlotSurvivor K) (hpure : AntipodalFree K ∨ Symmetric K)
    (b : ℕ → ℕ) (F : ℕ → Set ℝ)
    (hF : ∀ m : ℕ, RationalSelfSimilarAttractor (b m) (F m)) :
    ¬ (K ⊆ ⋃ m : ℕ, (QuotientAddGroup.mk : ℝ → CircleT) '' (F m)) := by
  intro hsub
  obtain ⟨x, hxK, hxNorm⟩ := exists_absolutelyNormal_mem_pure_fiveSlotSurvivor hK hKne hsurv hpure
  rcases Set.mem_iUnion.mp (hsub hxK) with ⟨m, hxm⟩
  exact not_normal_of_mem_rationalSelfSimilar (hF m) hxm (hxNorm (b m) (hF m).hb)

/-- **Two-scale generalization:** No nonempty closed two-scale survivor `B ⊆ CircleT`
(`d⁻¹ B ⊆ B ∪ e⁻¹ B`, `d ≥ 2`, `Nat.Coprime d e`) is contained in a countable union of circle
projections of compact null rational-translation signed base-`b_m` IFS attractors. -/
theorem twoScale_not_subset_countable_rational_selfSimilar
    {d e : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d e)
    {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B)
    (b : ℕ → ℕ) (F : ℕ → Set ℝ)
    (hF : ∀ m : ℕ, RationalSelfSimilarAttractor (b m) (F m)) :
    ¬ (B ⊆ ⋃ m : ℕ, (QuotientAddGroup.mk : ℝ → CircleT) '' (F m)) := by
  intro hsub
  obtain ⟨x, hxB, hxNorm⟩ := exists_absolutelyNormal_mem_twoScale hd hcop hBclosed hBne hB
  rcases Set.mem_iUnion.mp (hsub hxB) with ⟨m, hxm⟩
  exact not_normal_of_mem_rationalSelfSimilar (hF m) hxm (hxNorm (b m) (hF m).hb)

end DirichletCartierSharp
end Langlands
