import Langlands.CartierFluxCost
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries

/-!
# Critical-range trichotomy for the positive Cartier operator on logarithmic Dirichlet spaces

This module formalizes the simultaneous **dense range**, **non-closedness**, and **exact
polynomial range** of `I - Q` on the entire critical logarithmic Dirichlet scale
`𝒟_η = { ∑_{m ≥ 1} a_m z^m : ∑_{m ≥ 1} m (1 + log m)^η |a_m|^2 < ∞ }` for `-1 ≤ η ≤ 1`,
combining the repository's disjoint dyadic-cut flux bound (`Langlands/CartierFluxCost.lean`)
with Lech Mazur's positive lower density theorem for Collatz predecessors (ProofAtlas, Sept 2026),
stated here as an explicit `Prop` hypothesis `MazurPositiveDensityHyp` with **zero axioms**.

## Main results

We identify `𝒟_η` unitarily with `L2N := lp (fun _ : ℕ+ => ℂ) 2` via `f_m = √(w_η(m)) · a_m`,
where `w_η(m) = m (1 + log m)^η` (`dirWeight η m`, equal to `m (log (e · m))^η` for `m ≥ 1`).
Under this isometry, the positive shortcut Cartier operator `Q z^m = z^{shortcutStep m}`
becomes a bounded linear operator `cartierOp η : L2N →L[ℂ] L2N` satisfying:

1. **Boundedness & monomial action** (`cartierOp_dirMonomial`):
   `cartierOp η (dirMonomial η m) = dirMonomial η (shortcutStepPNat m)` for every `m : ℕ+`,
   and `Q` is bounded on `𝒟_η` for every `η : ℝ`.
2. **Component harmonic/log-Dirichlet divergence** (`component_dirichlet_not_summable_of_mazur`,
   `component_zeta_one_diverges_of_mazur`):
   assuming `MazurPositiveDensityHyp`, every positive `shortcutStep` component `C(n)` contains
   a `3`-free target and satisfies `∑_{m ∈ C(n)} [m (1 + log m)^η]⁻¹ = ∞` for every `η ≤ 1`
   (in particular `ζ_{C(n)}(1) = ∞` at `η = 0`, closing the abscissa question `δ_C = 1`).
3. **Dense range for `η ≤ 1`** (`range_sub_cartierOp_dense`):
   assuming `MazurPositiveDensityHyp`, `ker(I - Q^*) = {0}` and
   `(LinearMap.range (subCartierOp η).toLinearMap).topologicalClosure = ⊤`.
4. **Exact polynomial range & Collatz equivalence for `η ≥ -1`** (`poly_mem_range_iff`,
   `dirMonomial_not_mem_range`, `collatz_reachesOne_iff_mem_range_dirichlet`):
   **unconditionally** (no Mazur hypothesis needed!), for every `η ≥ -1`:
   - a finitely supported polynomial `p : ℕ+ →₀ ℂ` lies in `ran_{𝒟_η}(I - Q)` if and only if
     its coefficient sum vanishes on every positive `shortcutStep` component;
   - no monomial `z^n` lies in `ran_{𝒟_η}(I - Q)`;
   - `(∃ j, Collatz.step^[j] n = 1) ↔ (dirMonomial η n - dirMonomial η 1) ∈ ran_{𝒟_η}(I - Q)`.
5. **Critical-range trichotomy for `-1 ≤ η ≤ 1`** (`dirichlet_cartier_critical_trichotomy`):
   assuming `MazurPositiveDensityHyp`, for every `-1 ≤ η ≤ 1`, `ran_{𝒟_η}(I - Q)` is
   **dense**, **not closed**, misses every monomial while containing every monomial in its
   closure, and has exact polynomial intersection equal to the zero-component-sum subspace.
-/

namespace Langlands
namespace DirichletCartierRange

open scoped Classical
open Collatz Langlands.CartierFluxCost

/-- The Hilbert space `ℓ²(ℕ+, ℂ)`, unitarily identified with the logarithmic Dirichlet space
`𝒟_η` via `f_m = √(dirWeight η m) · a_m`. -/
noncomputable abbrev L2N := lp (fun _ : ℕ+ => ℂ) 2

/-- Positive shortcut step on `ℕ+`. -/
def shortcutStepPNat (m : ℕ+) : ℕ+ :=
  ⟨shortcutStep m.1, by
    rcases m with ⟨m, hm⟩
    by_cases he : Even m
    · simp only [shortcutStep, he, ↓reduceIte]
      rcases he with ⟨k, rfl⟩
      omega
    · simp only [shortcutStep, he, ↓reduceIte]
      omega⟩

@[simp] lemma shortcutStepPNat_val (m : ℕ+) : (shortcutStepPNat m).1 = shortcutStep m.1 := rfl

lemma shortcutStepPNat_iter_val (k : ℕ) (m : ℕ+) :
    (shortcutStepPNat^[k] m).1 = shortcutStep^[k] m.1 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

/-! ## Section 1: Logarithmic Dirichlet weight and boundedness along `shortcutStep` -/

/-- Logarithmic Dirichlet weight `w_η(m) = m · (1 + log m)^η` (equal to `m · (log (e · m))^η`
for `m ≥ 1`). -/
noncomputable def dirWeight (η : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * (1 + Real.log (m : ℝ)) ^ η

lemma one_le_one_add_log {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  linarith

lemma dirWeight_pos (η : ℝ) {m : ℕ} (hm : 1 ≤ m) : 0 < dirWeight η m := by
  unfold dirWeight
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hlog_pos : (0 : ℝ) < 1 + Real.log (m : ℝ) := by linarith [one_le_one_add_log hm]
  exact mul_pos hm_pos (Real.rpow_pos_of_pos hlog_pos η)

lemma dirWeight_mono_eta {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) {m : ℕ} (hm : 1 ≤ m) :
    dirWeight η₁ m ≤ dirWeight η₂ m := by
  unfold dirWeight
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_log hm) hη) hm_nonneg

lemma one_add_log_mul_two_le {m : ℕ} (hm : 1 ≤ m) :
    1 + Real.log ((2 * m : ℕ) : ℝ) ≤ (1 + Real.log 2) * (1 + Real.log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have h2_pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmul : Real.log ((2 * m : ℕ) : ℝ) = Real.log 2 + Real.log (m : ℝ) := by
    push_cast
    exact Real.log_mul h2_pos.ne' hm_pos.ne'
  rw [hmul]
  nlinarith

/-- Uniform ratio constant for `w_η(shortcutStep m) / w_η(m)`. -/
noncomputable def weightStepConst (η : ℝ) : ℝ :=
  2 * (1 + Real.log 2) ^ |η|

lemma one_le_one_add_log_two : (1 : ℝ) ≤ 1 + Real.log 2 := by
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith

lemma weightStepConst_pos (η : ℝ) : 0 < weightStepConst η := by
  unfold weightStepConst
  have h1 : (0 : ℝ) < 1 + Real.log 2 := by linarith [one_le_one_add_log_two]
  positivity

/-- For every `η : ℝ` and `m ≥ 1`, `w_η(shortcutStep m) ≤ weightStepConst η * w_η(m)`. -/
lemma dirWeight_shortcutStep_le (η : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    dirWeight η (shortcutStep m) ≤ weightStepConst η * dirWeight η m := by
  set r := shortcutStep m
  have hr1 : 1 ≤ r := (shortcutStepPNat ⟨m, hm⟩).2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hLm : (1 : ℝ) ≤ 1 + Real.log (m : ℝ) := one_le_one_add_log hm
  have hLr : (1 : ℝ) ≤ 1 + Real.log (r : ℝ) := one_le_one_add_log hr1
  have hrm_le : (r : ℝ) ≤ 2 * (m : ℝ) := by
    have hnat : r ≤ 2 * m := by
      dsimp [r, shortcutStep]
      split_ifs <;> omega
    exact_mod_cast hnat
  have hmr_le : (m : ℝ) ≤ 2 * (r : ℝ) := by
    have hnat : m ≤ 2 * r := by
      dsimp [r, shortcutStep]
      split_ifs with he
      · rcases he with ⟨k, rfl⟩; omega
      · omega
    exact_mod_cast hnat
  have hLr_le : 1 + Real.log (r : ℝ) ≤ (1 + Real.log 2) * (1 + Real.log (m : ℝ)) := by
    have h1 : Real.log (r : ℝ) ≤ Real.log ((2 * m : ℕ) : ℝ) := by
      apply Real.log_le_log hr_pos
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hrm_le
    linarith [one_add_log_mul_two_le hm]
  have hLm_le : 1 + Real.log (m : ℝ) ≤ (1 + Real.log 2) * (1 + Real.log (r : ℝ)) := by
    have h1 : Real.log (m : ℝ) ≤ Real.log ((2 * r : ℕ) : ℝ) := by
      apply Real.log_le_log hm_pos
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hmr_le
    linarith [one_add_log_mul_two_le hr1]
  have hpow_ratio :
      (1 + Real.log (r : ℝ)) ^ η ≤ (1 + Real.log 2) ^ |η| * (1 + Real.log (m : ℝ)) ^ η := by
    have hLr_pos : 0 < 1 + Real.log (r : ℝ) := by linarith
    have hLm_pos : 0 < 1 + Real.log (m : ℝ) := by linarith
    have hL2_pos : 0 < 1 + Real.log 2 := by linarith [one_le_one_add_log_two]
    by_cases hη : 0 ≤ η
    · rw [abs_of_nonneg hη]
      calc (1 + Real.log (r : ℝ)) ^ η
          ≤ ((1 + Real.log 2) * (1 + Real.log (m : ℝ))) ^ η :=
            Real.rpow_le_rpow hLr_pos.le hLr_le hη
        _ = (1 + Real.log 2) ^ η * (1 + Real.log (m : ℝ)) ^ η :=
            Real.mul_rpow hL2_pos.le hLm_pos.le
    · push Not at hη
      have hneg : 0 ≤ -η := by linarith
      rw [abs_of_neg hη]
      have h1 : (1 + Real.log (m : ℝ)) ^ (-η) ≤
          (1 + Real.log 2) ^ (-η) * (1 + Real.log (r : ℝ)) ^ (-η) := by
        calc (1 + Real.log (m : ℝ)) ^ (-η)
            ≤ ((1 + Real.log 2) * (1 + Real.log (r : ℝ))) ^ (-η) :=
              Real.rpow_le_rpow hLm_pos.le hLm_le hneg
          _ = (1 + Real.log 2) ^ (-η) * (1 + Real.log (r : ℝ)) ^ (-η) :=
              Real.mul_rpow hL2_pos.le hLr_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hLr_pos η).le
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hLm_pos η).le
      have hcancel_m : (1 + Real.log (m : ℝ)) ^ (-η) * (1 + Real.log (m : ℝ)) ^ η = 1 := by
        rw [← Real.rpow_add hLm_pos, neg_add_cancel, Real.rpow_zero]
      have hcancel_r : (1 + Real.log (r : ℝ)) ^ η * (1 + Real.log (r : ℝ)) ^ (-η) = 1 := by
        rw [← Real.rpow_add hLr_pos, add_neg_cancel, Real.rpow_zero]
      calc (1 + Real.log (r : ℝ)) ^ η
          = (1 + Real.log (r : ℝ)) ^ η *
              ((1 + Real.log (m : ℝ)) ^ (-η) * (1 + Real.log (m : ℝ)) ^ η) := by
            rw [hcancel_m, mul_one]
        _ ≤ (1 + Real.log (r : ℝ)) ^ η *
              ((1 + Real.log 2) ^ (-η) * (1 + Real.log (r : ℝ)) ^ (-η)) *
              (1 + Real.log (m : ℝ)) ^ η := by
            simpa [mul_assoc] using h3
        _ = (1 + Real.log 2) ^ (-η) *
              ((1 + Real.log (r : ℝ)) ^ η * (1 + Real.log (r : ℝ)) ^ (-η)) *
              (1 + Real.log (m : ℝ)) ^ η := by ring
        _ = (1 + Real.log 2) ^ (-η) * (1 + Real.log (m : ℝ)) ^ η := by
            rw [hcancel_r, mul_one]
  unfold dirWeight weightStepConst
  have h1 : (r : ℝ) * (1 + Real.log (r : ℝ)) ^ η ≤
      (2 * (m : ℝ)) * ((1 + Real.log 2) ^ |η| * (1 + Real.log (m : ℝ)) ^ η) := by
    exact mul_le_mul hrm_le hpow_ratio (Real.rpow_pos_of_pos (by linarith) η).le (by positivity)
  linarith

/-! ## Section 2: The bounded Cartier operator `Q` on `𝒟_η ≅ L2N` -/

/-- Even predecessor `2 * r` as a `ℕ+`. -/
def evenPred (r : ℕ+) : ℕ+ := ⟨2 * r.1, Nat.mul_pos (by decide) r.2⟩

/-- Odd predecessor `(2 * r - 1) / 3` as a `ℕ+` when `r % 3 = 2` (returns `1` otherwise). -/
def oddPred (r : ℕ+) : ℕ+ :=
  if h : r.1 % 3 = 2 then
    ⟨(2 * r.1 - 1) / 3, by have := r.2; omega⟩
  else
    ⟨1, Nat.one_pos⟩

lemma evenPred_val (r : ℕ+) : (evenPred r).1 = 2 * r.1 := rfl

lemma oddPred_val {r : ℕ+} (hr : r.1 % 3 = 2) : (oddPred r).1 = (2 * r.1 - 1) / 3 := by
  simp [oddPred, hr]

lemma shortcutStepPNat_evenPred (r : ℕ+) : shortcutStepPNat (evenPred r) = r := by
  apply Subtype.ext
  change shortcutStep (2 * r.1) = r.1
  have he : Even (2 * r.1) := ⟨r.1, by ring⟩
  simp [shortcutStep, he]

lemma shortcutStep_oddPred_val {r : ℕ+} (hr : r.1 % 3 = 2) :
    shortcutStep ((2 * r.1 - 1) / 3) = r.1 := by
  have hodd : ¬ Even ((2 * r.1 - 1) / 3) := by
    rw [Nat.even_iff]
    omega
  simp only [shortcutStep, hodd, ↓reduceIte]
  omega

lemma shortcutStepPNat_oddPred {r : ℕ+} (hr : r.1 % 3 = 2) : shortcutStepPNat (oddPred r) = r := by
  apply Subtype.ext
  change shortcutStep (oddPred r).1 = r.1
  rw [oddPred_val hr]
  exact shortcutStep_oddPred_val hr

lemma evenPred_injective : Function.Injective evenPred := by
  intro r₁ r₂ h
  apply Subtype.ext
  have hv : (evenPred r₁).1 = (evenPred r₂).1 := congrArg Subtype.val h
  change r₁.1 = r₂.1
  rw [evenPred_val, evenPred_val] at hv
  omega

lemma oddPred_injOn : Set.InjOn oddPred {r : ℕ+ | r.1 % 3 = 2} := by
  intro r₁ hr₁ r₂ hr₂ h
  apply Subtype.ext
  have hv : (oddPred r₁).1 = (oddPred r₂).1 := congrArg Subtype.val h
  change r₁.1 = r₂.1
  rw [oddPred_val hr₁, oddPred_val hr₂] at hv
  have h1 : r₁.1 % 3 = 2 := hr₁
  have h2 : r₂.1 % 3 = 2 := hr₂
  omega

lemma evenPred_ne_oddPred (r₁ r₂ : ℕ+) (hr₂ : r₂.1 % 3 = 2) : evenPred r₁ ≠ oddPred r₂ := by
  intro h
  have hv : (evenPred r₁).1 = (oddPred r₂).1 := congrArg Subtype.val h
  rw [evenPred_val, oddPred_val hr₂] at hv
  omega

/-- Coordinate formula for the unitarily conjugated Cartier operator `Q` on `L2N`. -/
noncomputable def cartierRaw (η : ℝ) (f : L2N) (r : ℕ+) : ℂ :=
  ((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ) *
    (((Real.sqrt (dirWeight η (2 * r.1)) : ℝ) : ℂ)⁻¹ * f (evenPred r) +
      if r.1 % 3 = 2 then
        ((Real.sqrt (dirWeight η ((2 * r.1 - 1) / 3)) : ℝ) : ℂ)⁻¹ * f (oddPred r)
      else 0)

lemma norm_cartierRaw_sq_le (η : ℝ) (f : L2N) (r : ℕ+) :
    ‖cartierRaw η f r‖ ^ 2 ≤
      2 * weightStepConst η *
        (‖f (evenPred r)‖ ^ 2 + if r.1 % 3 = 2 then ‖f (oddPred r)‖ ^ 2 else 0) := by
  have hr1 : 1 ≤ r.1 := r.2
  have hwr_pos : 0 < dirWeight η r.1 := dirWeight_pos η hr1
  have hwe_pos : 0 < dirWeight η (2 * r.1) := dirWeight_pos η (by omega)
  have hratio_e : dirWeight η r.1 / dirWeight η (2 * r.1) ≤ weightStepConst η := by
    rw [div_le_iff₀ hwe_pos]
    have hstep := dirWeight_shortcutStep_le η (m := 2 * r.1) (by omega)
    have hsc : shortcutStep (2 * r.1) = r.1 := by
      have he : Even (2 * r.1) := ⟨r.1, by ring⟩
      simp [shortcutStep, he]
    simpa [hsc] using hstep
  set a : ℂ := ((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ) *
    (((Real.sqrt (dirWeight η (2 * r.1)) : ℝ) : ℂ)⁻¹ * f (evenPred r))
  set b : ℂ := if r.1 % 3 = 2 then
    ((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ) *
      (((Real.sqrt (dirWeight η ((2 * r.1 - 1) / 3)) : ℝ) : ℂ)⁻¹ * f (oddPred r))
    else 0
  have hraw : cartierRaw η f r = a + b := by
    unfold cartierRaw
    by_cases hr : r.1 % 3 = 2 <;> simp [a, b, hr, mul_add]
  have htri : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
      nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have ha_sq : ‖a‖ ^ 2 ≤ weightStepConst η * ‖f (evenPred r)‖ ^ 2 := by
    have hna : ‖a‖ = Real.sqrt (dirWeight η r.1) *
        ((Real.sqrt (dirWeight η (2 * r.1)))⁻¹ * ‖f (evenPred r)‖) := by
      simp [a, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hna]
    calc (Real.sqrt (dirWeight η r.1) *
            ((Real.sqrt (dirWeight η (2 * r.1)))⁻¹ * ‖f (evenPred r)‖)) ^ 2
        = (Real.sqrt (dirWeight η r.1) ^ 2 / Real.sqrt (dirWeight η (2 * r.1)) ^ 2) *
            ‖f (evenPred r)‖ ^ 2 := by ring
      _ = (dirWeight η r.1 / dirWeight η (2 * r.1)) * ‖f (evenPred r)‖ ^ 2 := by
          rw [Real.sq_sqrt hwr_pos.le, Real.sq_sqrt hwe_pos.le]
      _ ≤ weightStepConst η * ‖f (evenPred r)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hratio_e (sq_nonneg _)
  have hb_sq : ‖b‖ ^ 2 ≤ weightStepConst η * (if r.1 % 3 = 2 then ‖f (oddPred r)‖ ^ 2 else 0) := by
    by_cases hr : r.1 % 3 = 2
    · simp only [b, hr, ↓reduceIte]
      have hwo_pos : 0 < dirWeight η ((2 * r.1 - 1) / 3) := dirWeight_pos η (by omega)
      have hratio_o : dirWeight η r.1 / dirWeight η ((2 * r.1 - 1) / 3) ≤ weightStepConst η := by
        rw [div_le_iff₀ hwo_pos]
        have hstep := dirWeight_shortcutStep_le η (m := (2 * r.1 - 1) / 3) (by omega)
        rwa [shortcutStep_oddPred_val hr] at hstep
      have hnb : ‖((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ) *
          (((Real.sqrt (dirWeight η ((2 * r.1 - 1) / 3)) : ℝ) : ℂ)⁻¹ * f (oddPred r))‖ =
          Real.sqrt (dirWeight η r.1) *
            ((Real.sqrt (dirWeight η ((2 * r.1 - 1) / 3)))⁻¹ * ‖f (oddPred r)‖) := by
        simp [Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hnb]
      calc (Real.sqrt (dirWeight η r.1) *
              ((Real.sqrt (dirWeight η ((2 * r.1 - 1) / 3)))⁻¹ * ‖f (oddPred r)‖)) ^ 2
          = (Real.sqrt (dirWeight η r.1) ^ 2 / Real.sqrt (dirWeight η ((2 * r.1 - 1) / 3)) ^ 2) *
              ‖f (oddPred r)‖ ^ 2 := by ring
        _ = (dirWeight η r.1 / dirWeight η ((2 * r.1 - 1) / 3)) * ‖f (oddPred r)‖ ^ 2 := by
            rw [Real.sq_sqrt hwr_pos.le, Real.sq_sqrt hwo_pos.le]
        _ ≤ weightStepConst η * ‖f (oddPred r)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hratio_o (sq_nonneg _)
    · simp [b, hr]
  rw [hraw]
  linarith

lemma summable_norm_sq_L2N (f : L2N) : Summable (fun m : ℕ+ => ‖f m‖ ^ 2) := by
  have h := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h
  simpa using h

lemma norm_sq_eq_tsum_L2N (f : L2N) : ‖f‖ ^ 2 = ∑' m : ℕ+, ‖f m‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f
  simpa using h

lemma cartierRaw_memℓp (η : ℝ) (f : L2N) : Memℓp (cartierRaw η f) 2 := by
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
    by_cases hr : r.1 % 3 = 2
    · simp [S, Set.indicator, hr]
    · simp [S, Set.indicator, hr]
  have hdom : Summable (fun r : ℕ+ =>
      2 * weightStepConst η *
        (‖f (evenPred r)‖ ^ 2 + if r.1 % 3 = 2 then ‖f (oddPred r)‖ ^ 2 else 0)) :=
    (hsum_even.add hsum_odd).mul_left (2 * weightStepConst η)
  simpa using Summable.of_nonneg_of_le (fun r => sq_nonneg _) (norm_cartierRaw_sq_le η f) hdom

lemma norm_cartierRaw_le (η : ℝ) (f : L2N) :
    ‖(⟨cartierRaw η f, cartierRaw_memℓp η f⟩ : L2N)‖ ≤
      Real.sqrt (2 * weightStepConst η) * ‖f‖ := by
  have hC : 0 ≤ 2 * weightStepConst η := by linarith [weightStepConst_pos η]
  have hsum_f : Summable (fun m : ℕ+ => ‖f m‖ ^ 2) := summable_norm_sq_L2N f
  set q : L2N := ⟨cartierRaw η f, cartierRaw_memℓp η f⟩
  have hsum_q : Summable (fun r : ℕ+ => ‖q r‖ ^ 2) := summable_norm_sq_L2N q
  have hfin : ∀ s : Finset ℕ+,
      ∑ r ∈ s, ‖q r‖ ^ 2 ≤ (2 * weightStepConst η) * ∑' m : ℕ+, ‖f m‖ ^ 2 := by
    intro s
    have hstep1 : ∑ r ∈ s, ‖q r‖ ^ 2 ≤
        ∑ r ∈ s, (2 * weightStepConst η *
          (‖f (evenPred r)‖ ^ 2 + if r.1 % 3 = 2 then ‖f (oddPred r)‖ ^ 2 else 0)) :=
      Finset.sum_le_sum fun r _ => norm_cartierRaw_sq_le η f r
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hstep1
    have hfilter : ∑ r ∈ s, (if r.1 % 3 = 2 then ‖f (oddPred r)‖ ^ 2 else 0) =
        ∑ r ∈ s.filter (fun r => r.1 % 3 = 2), ‖f (oddPred r)‖ ^ 2 := by
      rw [Finset.sum_filter]
    rw [hfilter] at hstep1
    have heven_eq : ∑ r ∈ s, ‖f (evenPred r)‖ ^ 2 =
        ∑ m ∈ s.image evenPred, ‖f m‖ ^ 2 :=
      (Finset.sum_image (f := fun m : ℕ+ => ‖f m‖ ^ 2)
        (fun a _ b _ h => evenPred_injective h)).symm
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
  have htsum_le : ∑' r : ℕ+, ‖q r‖ ^ 2 ≤ (2 * weightStepConst η) * ∑' m : ℕ+, ‖f m‖ ^ 2 :=
    hsum_q.tsum_le_of_sum_le hfin
  rw [← norm_sq_eq_tsum_L2N q, ← norm_sq_eq_tsum_L2N f] at htsum_le
  have hsq : ‖q‖ ^ 2 ≤ (Real.sqrt (2 * weightStepConst η) * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
    exact htsum_le
  have hrhs_nn : 0 ≤ Real.sqrt (2 * weightStepConst η) * ‖f‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg q, hrhs_nn]

/-- The bounded positive shortcut Cartier operator `Q : 𝒟_η →L[ℂ] 𝒟_η` (in `L2N` coordinates). -/
noncomputable def cartierOp (η : ℝ) : L2N →L[ℂ] L2N :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨cartierRaw η f, cartierRaw_memℓp η f⟩
      map_add' := fun f g => by
        ext r
        simp only [cartierRaw, lp.coeFn_add, Pi.add_apply]
        by_cases hr : r.1 % 3 = 2 <;> simp [hr] <;> ring
      map_smul' := fun c f => by
        ext r
        simp only [cartierRaw, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        by_cases hr : r.1 % 3 = 2 <;> simp [hr] <;> ring }
    (Real.sqrt (2 * weightStepConst η))
    (fun f => norm_cartierRaw_le η f)

/-- The operator `I - Q` on `𝒟_η ≅ L2N`. -/
noncomputable def subCartierOp (η : ℝ) : L2N →L[ℂ] L2N :=
  ContinuousLinearMap.id ℂ L2N - cartierOp η

@[simp] lemma cartierOp_apply (η : ℝ) (f : L2N) (r : ℕ+) :
    (cartierOp η f) r = cartierRaw η f r := rfl

/-- The monomial `z^m` in `𝒟_η`, represented in `L2N` by `√(dirWeight η m) · e_m`. -/
noncomputable def dirMonomial (η : ℝ) (m : ℕ+) : L2N :=
  lp.single 2 m ((Real.sqrt (dirWeight η m.1) : ℝ) : ℂ)

lemma dirMonomial_apply (η : ℝ) (m r : ℕ+) :
    dirMonomial η m r = if r = m then ((Real.sqrt (dirWeight η m.1) : ℝ) : ℂ) else 0 := by
  simp only [dirMonomial, lp.single_apply, Pi.single_apply]

/-- **Exact monomial action:** `Q (z^m) = z^{shortcutStep m}` in `𝒟_η`. -/
theorem cartierOp_dirMonomial (η : ℝ) (m : ℕ+) :
    cartierOp η (dirMonomial η m) = dirMonomial η (shortcutStepPNat m) := by
  ext r
  rw [cartierOp_apply, dirMonomial_apply]
  unfold cartierRaw
  rw [dirMonomial_apply, dirMonomial_apply]
  have hwm_ne : ((Real.sqrt (dirWeight η m.1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (dirWeight_pos η m.2)).ne'
  by_cases hrm : r = shortcutStepPNat m
  · subst hrm
    simp only [↓reduceIte]
    by_cases he : Even m.1
    · have heven : evenPred (shortcutStepPNat m) = m := by
        apply Subtype.ext
        change 2 * shortcutStep m.1 = m.1
        rcases he with ⟨k, hk⟩
        have hsc : shortcutStep m.1 = k := by
          simp only [shortcutStep, show Even m.1 from ⟨k, hk⟩, ↓reduceIte]
          omega
        omega
      have hodd_ne : ∀ hr : (shortcutStepPNat m).1 % 3 = 2,
          oddPred (shortcutStepPNat m) ≠ m := by
        intro hr heq
        exact evenPred_ne_oddPred (shortcutStepPNat m) (shortcutStepPNat m) hr (heven.trans heq.symm)
      have h2m : 2 * (shortcutStepPNat m).1 = m.1 := by
        have := congrArg Subtype.val heven
        rwa [evenPred_val] at this
      rw [if_pos heven]
      by_cases hr3 : (shortcutStepPNat m).1 % 3 = 2
      · rw [if_pos hr3, if_neg (hodd_ne hr3), mul_zero, add_zero, h2m, inv_mul_cancel₀ hwm_ne, mul_one]
      · rw [if_neg hr3, add_zero, h2m, inv_mul_cancel₀ hwm_ne, mul_one]
    · have hsc_val : (shortcutStepPNat m).1 = (3 * m.1 + 1) / 2 := by
        rw [shortcutStepPNat_val]
        simp [shortcutStep, he]
      have hm_mod2 : m.1 % 2 = 1 := by
        rw [Nat.even_iff] at he
        omega
      have hodd_mod : (shortcutStepPNat m).1 % 3 = 2 := by omega
      have hodd : oddPred (shortcutStepPNat m) = m := by
        apply Subtype.ext
        change (oddPred (shortcutStepPNat m)).1 = m.1
        rw [oddPred_val hodd_mod]
        omega
      have heven_ne : evenPred (shortcutStepPNat m) ≠ m := by
        intro heq
        exact evenPred_ne_oddPred (shortcutStepPNat m) (shortcutStepPNat m) hodd_mod (heq.trans hodd.symm)
      have h2m : (2 * (shortcutStepPNat m).1 - 1) / 3 = m.1 := by
        have := congrArg Subtype.val hodd
        rwa [oddPred_val hodd_mod] at this
      rw [if_neg heven_ne, if_pos hodd_mod, if_pos hodd, mul_zero, zero_add,
        h2m, inv_mul_cancel₀ hwm_ne, mul_one]
  · simp only [hrm, ↓reduceIte]
    have heven_ne : evenPred r ≠ m := by
      intro h
      apply hrm
      rw [← h, shortcutStepPNat_evenPred]
    have hodd_ne : ∀ hr : r.1 % 3 = 2, oddPred r ≠ m := by
      intro hr h
      apply hrm
      rw [← h, shortcutStepPNat_oddPred hr]
    by_cases hr : r.1 % 3 = 2
    · simp [heven_ne, hodd_ne hr, hr]
    · simp [heven_ne, hr]

/-- Recover the original formal power-series coefficient `a_m = f_m / √(w_η(m))` from `f ∈ L2N`. -/
noncomputable def toCoeff (η : ℝ) (f : L2N) (m : ℕ) : ℂ :=
  if h : 0 < m then
    ((Real.sqrt (dirWeight η m) : ℝ) : ℂ)⁻¹ * f ⟨m, h⟩
  else 0

/-- Embed a finitely supported polynomial `p : ℕ+ →₀ ℂ` into `𝒟_η ≅ L2N`. -/
noncomputable def dirEmbed (η : ℝ) (p : ℕ+ →₀ ℂ) : L2N :=
  ∑ m ∈ p.support, p m • dirMonomial η m

lemma dirEmbed_apply (η : ℝ) (p : ℕ+ →₀ ℂ) (r : ℕ+) :
    dirEmbed η p r = p r * ((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ) := by
  unfold dirEmbed
  have hsum : (∑ m ∈ p.support, p m • dirMonomial η m) r =
      ∑ m ∈ p.support, (p m • dirMonomial η m) r := by
    induction p.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hsum]
  have hterm : ∀ m ∈ p.support, (p m • dirMonomial η m) r =
      if m = r then p r * ((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ) else 0 := by
    intro m _
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, dirMonomial_apply]
    by_cases h : m = r
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hr : r ∈ p.support
  · simp [hr]
  · simp only [hr, ↓reduceIte, Finsupp.notMem_support_iff.mp hr, zero_mul]

/-- The Hilbert-space equation `(I - Q) f = dirEmbed η p` is equivalent to the exact
coefficient recursion `a r - a (2r) - [r % 3 = 2] a ((2r - 1)/3) = p r` for `a = toCoeff η f`. -/
lemma coeff_recursion_of_sub_cartierOp {η : ℝ} {f : L2N} {p : ℕ+ →₀ ℂ}
    (h : subCartierOp η f = dirEmbed η p) (r : ℕ+) :
    toCoeff η f r.1 - toCoeff η f (2 * r.1) -
      (if r.1 % 3 = 2 then toCoeff η f ((2 * r.1 - 1) / 3) else 0) = p r := by
  have hcoord := congrArg (fun g : L2N => g r) h
  simp only [subCartierOp, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, lp.coeFn_sub, cartierOp_apply, dirEmbed_apply] at hcoord
  unfold cartierRaw at hcoord
  have hwr_ne : ((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (dirWeight_pos η r.2)).ne'
  have hdiv := congrArg (fun z : ℂ => ((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ)⁻¹ * z) hcoord
  have hr_pos : 0 < r.1 := r.2
  have h2r_pos : 0 < 2 * r.1 := Nat.mul_pos (by decide) hr_pos
  have hr_eq : (⟨r.1, hr_pos⟩ : ℕ+) = r := PNat.eq rfl
  have he_eq : (⟨2 * r.1, h2r_pos⟩ : ℕ+) = evenPred r := PNat.eq rfl
  have hLHS : ((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ)⁻¹ *
      (f r - ((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ) *
        (((Real.sqrt (dirWeight η (2 * r.1)) : ℝ) : ℂ)⁻¹ * f (evenPred r) +
          if r.1 % 3 = 2 then
            ((Real.sqrt (dirWeight η ((2 * r.1 - 1) / 3)) : ℝ) : ℂ)⁻¹ * f (oddPred r)
          else 0)) =
      toCoeff η f r.1 - toCoeff η f (2 * r.1) -
        (if r.1 % 3 = 2 then toCoeff η f ((2 * r.1 - 1) / 3) else 0) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hwr_ne, one_mul]
    by_cases h3 : r.1 % 3 = 2
    · have ho_pos : 0 < (2 * r.1 - 1) / 3 := by omega
      have ho_eq : (⟨(2 * r.1 - 1) / 3, ho_pos⟩ : ℕ+) = oddPred r := by
        apply PNat.eq; exact (oddPred_val h3).symm
      simp only [toCoeff, hr_pos, h2r_pos, ho_pos, h3, ↓reduceDIte, ↓reduceIte, hr_eq, he_eq, ho_eq]
      ring
    · simp only [toCoeff, hr_pos, h2r_pos, h3, ↓reduceDIte, ↓reduceIte, hr_eq, he_eq]
      ring
  have hRHS : ((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ)⁻¹ *
      (p r * ((Real.sqrt (dirWeight η r.1) : ℝ) : ℂ)) = p r := by
    rw [mul_comm (p r), ← mul_assoc, inv_mul_cancel₀ hwr_ne, one_mul]
  rw [hLHS, hRHS] at hdiv
  exact hdiv

/-! ## Section 3: Mazur positive lower density ⇒ harmonic divergence & dense range for `η ≤ 1` -/

/-- Explicit `Prop` statement of Lech Mazur's positive lower density theorem
(ProofAtlas, Sept 6, 2026): for every fixed `a > 0` with `3 ∤ a`, the positive integers
reaching `a` under `Collatz.step` have positive lower natural density. Zero axioms. -/
def MazurPositiveDensityHyp : Prop :=
  ∀ a : ℕ, 0 < a → ¬ (3 ∣ a) →
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ≤ (((Finset.range X).filter
        (fun n => 0 < n ∧ ∃ k : ℕ, Collatz.step^[k] n = a)).card : ℝ)

/-- Every `Collatz.step` iterate stays in the same `shortcutStep` component. -/
lemma sameComp_collatz_step {m : ℕ} (hm : 0 < m) : SameComp m (Collatz.step m) := by
  by_cases he : Even m
  · have hstep : Collatz.step m = shortcutStep m := by simp [Collatz.step, shortcutStep, he]
    rw [hstep]
    exact sameComp_shortcutStep m
  · have hstep : Collatz.step m = 3 * m + 1 := by simp [Collatz.step, he]
    have h3even : Even (3 * m + 1) := by
      have ho : Odd m := Nat.not_even_iff_odd.mp he
      rcases ho with ⟨t, rfl⟩
      exact ⟨3 * t + 2, by omega⟩
    rw [hstep]
    refine ⟨1, 1, ?_⟩
    simp [shortcutStep, he, h3even]

lemma sameComp_of_collatz_iter {m a k : ℕ} (hm : 0 < m) (h : Collatz.step^[k] m = a) :
    SameComp m a := by
  induction k generalizing m with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at h
    subst h
    exact sameComp_refl m
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    have hpos : 0 < Collatz.step m := by
      by_cases he : Even m
      · rcases he with ⟨t, rfl⟩
        simp only [Collatz.step, show Even (t + t) from ⟨t, rfl⟩, ↓reduceIte]
        omega
      · simp only [Collatz.step, he, ↓reduceIte]
        omega
    exact sameComp_trans (sameComp_collatz_step hm) (ih hpos h)

/-- Every positive `shortcutStep` component contains a positive `3`-free target `a`. -/
lemma exists_threeFree_in_component {n : ℕ} (hn : 0 < n) :
    ∃ a : ℕ, 0 < a ∧ ¬ (3 ∣ a) ∧ SameComp a n := by
  have hodd : ∀ m : ℕ, 0 < m → ∃ u : ℕ, 0 < u ∧ Odd u ∧ SameComp u m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases he : Even m
      · rcases he with ⟨t, rfl⟩
        have ht : 0 < t := by omega
        have hlt : t < t + t := by omega
        obtain ⟨u, hu_pos, hu_odd, hu_comp⟩ := ih t hlt ht
        have hsc : shortcutStep (t + t) = t := by
          simp only [shortcutStep, show Even (t + t) from ⟨t, rfl⟩, ↓reduceIte]
          omega
        have ht_comp : SameComp t (t + t) := by
          have h1 := sameComp_symm (sameComp_shortcutStep (t + t))
          rwa [hsc] at h1
        exact ⟨u, hu_pos, hu_odd, sameComp_trans hu_comp ht_comp⟩
      · exact ⟨m, hm, Nat.not_even_iff_odd.mp he, sameComp_refl m⟩
  obtain ⟨u, hu_pos, hu_odd, hu_comp⟩ := hodd n hn
  by_cases h3 : 3 ∣ u
  · refine ⟨shortcutStep u, (shortcutStepPNat ⟨u, hu_pos⟩).2, ?_,
      sameComp_trans (sameComp_symm (sameComp_shortcutStep u)) hu_comp⟩
    have hnot_even : ¬ Even u := Nat.not_even_iff_odd.mpr hu_odd
    have hsc : shortcutStep u = (3 * u + 1) / 2 := by simp [shortcutStep, hnot_even]
    rw [hsc]
    rcases hu_odd with ⟨t, rfl⟩
    omega
  · exact ⟨u, hu_pos, h3, hu_comp⟩

/-- **Positive lower density forces log-Dirichlet divergence for all `η ≤ 1`:**
If `P : ℕ → Prop` has lower natural density `≥ c > 0`, then
`∑_{m ≥ 1, P m} (dirWeight η m)⁻¹ = ∞` for every `η ≤ 1`. -/
theorem not_summable_inv_dirWeight_of_positive_density {P : ℕ → Prop}
    (hden : ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ≤ (((Finset.range X).filter (fun n => 0 < n ∧ P n)).card : ℝ))
    {η : ℝ} (hη : η ≤ 1) :
    ¬ Summable (fun m : ℕ+ => if P m.1 then (dirWeight η m.1)⁻¹ else 0) := by
  obtain ⟨c, hc, X₀, hX₀⟩ := hden
  set M : ℕ := max 2 (Nat.ceil (2 / c))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hcM : 2 ≤ c * (M : ℝ) := by
    have h1 : 2 / c ≤ (M : ℝ) :=
      (Nat.le_ceil (2 / c)).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (2 / c)))
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [mul_div_cancel₀ 2 hc.ne'] at h2
  set B : ℕ := max 1 X₀
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBX₀ : X₀ ≤ B := le_max_right _ _
  intro hsum
  let block (j : ℕ) : Finset ℕ+ :=
    (Finset.Ico (M ^ j * B) (M ^ (j + 1) * B)).attach.map
      ⟨fun (x : {y : ℕ // y ∈ Finset.Ico (M ^ j * B) (M ^ (j + 1) * B)}) => (⟨x.1, by
        have hx := (Finset.mem_Ico.mp x.2).1
        have hpos : 0 < M ^ j * B := Nat.mul_pos (pow_pos (by omega) j) (by omega)
        omega⟩ : ℕ+),
       fun a b hab => Subtype.ext (show a.1 = b.1 from congrArg (fun z : ℕ+ => z.1) hab)⟩
  have hblock_disj : Pairwise (fun j₁ j₂ => Disjoint (block j₁) (block j₂)) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_map.mp hm1 with ⟨⟨x, hx⟩, _, hxm⟩
    rcases Finset.mem_map.mp hm2 with ⟨⟨y, hy⟩, _, hym⟩
    have hxy : x = y := by
      have h1 : x = m.1 := congrArg Subtype.val hxm
      have h2 : y = m.1 := congrArg Subtype.val hym
      omega
    subst hxy
    have hx1 := Finset.mem_Ico.mp hx
    have hy1 := Finset.mem_Ico.mp hy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : M ^ (j₁ + 1) ≤ M ^ j₂ := Nat.pow_le_pow_right (by omega) hlt
      have : M ^ (j₁ + 1) * B ≤ M ^ j₂ * B := Nat.mul_le_mul_right B hpow
      omega
    · have hpow : M ^ (j₂ + 1) ≤ M ^ j₁ := Nat.pow_le_pow_right (by omega) hgt
      have : M ^ (j₂ + 1) * B ≤ M ^ j₁ * B := Nat.mul_le_mul_right B hpow
      omega
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogB_nonneg : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB1)
  set K : ℝ := 1 + Real.log (B : ℝ) + Real.log (M : ℝ)
  have hK_pos : 0 < K := by linarith
  have hblock_lb : ∀ j : ℕ,
      (1 / ((M : ℝ) * K)) * ((j + 1 : ℕ) : ℝ)⁻¹ ≤
        ∑ m ∈ block j, (if P m.1 then (dirWeight η m.1)⁻¹ else 0) := by
    intro j
    let lo := M ^ j * B
    let hi := M ^ (j + 1) * B
    have hlo_ge : X₀ ≤ lo := by
      have h1 : 1 ≤ M ^ j := Nat.one_le_pow j M (by omega)
      calc X₀ ≤ B := hBX₀
        _ = 1 * B := (one_mul B).symm
        _ ≤ M ^ j * B := Nat.mul_le_mul_right B h1
    have hhi_ge : X₀ ≤ hi := by
      have h1 : M ^ j ≤ M ^ (j + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ j)
      exact hlo_ge.trans (Nat.mul_le_mul_right B h1)
    have hcard_hi := hX₀ hi hhi_ge
    have hsplit : ((Finset.range hi).filter (fun n => 0 < n ∧ P n)).card ≤
        lo + ((Finset.Ico lo hi).filter (fun n => 0 < n ∧ P n)).card := by
      have hsub : (Finset.range hi).filter (fun n => 0 < n ∧ P n) ⊆
          Finset.range lo ∪ (Finset.Ico lo hi).filter (fun n => 0 < n ∧ P n) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hn ⊢
        by_cases hlt : n < lo
        · left; exact hlt
        · right; exact ⟨⟨by omega, hn.1⟩, hn.2⟩
      calc ((Finset.range hi).filter (fun n => 0 < n ∧ P n)).card
          ≤ (Finset.range lo ∪ (Finset.Ico lo hi).filter (fun n => 0 < n ∧ P n)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range lo).card + ((Finset.Ico lo hi).filter (fun n => 0 < n ∧ P n)).card :=
            Finset.card_union_le _ _
        _ = lo + ((Finset.Ico lo hi).filter (fun n => 0 < n ∧ P n)).card := by
            rw [Finset.card_range]
    have hcount : (lo : ℝ) ≤ (((Finset.Ico lo hi).filter (fun n => 0 < n ∧ P n)).card : ℝ) := by
      have hsplitR : (((Finset.range hi).filter (fun n => 0 < n ∧ P n)).card : ℝ) ≤
          (lo : ℝ) + (((Finset.Ico lo hi).filter (fun n => 0 < n ∧ P n)).card : ℝ) := by
        exact_mod_cast hsplit
      have hhi_eq : (hi : ℝ) = (M : ℝ) * (lo : ℝ) := by
        dsimp [hi, lo]; push_cast; ring
      have h2lo : 2 * (lo : ℝ) ≤ c * (hi : ℝ) := by
        rw [hhi_eq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcM (Nat.cast_nonneg lo)
      linarith
    have hhi_pos : (0 : ℝ) < (hi : ℝ) := by
      have : 0 < hi := Nat.mul_pos (pow_pos (by omega) (j + 1)) (by omega)
      exact_mod_cast this
    have hlog_hi : 1 + Real.log (hi : ℝ) ≤ K * ((j + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (hi : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.log (M : ℝ) + Real.log (B : ℝ) := by
        dsimp [hi]
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
        rw [Nat.cast_mul, Nat.cast_pow,
          Real.log_mul (pow_pos hM_pos _).ne' hB_pos.ne',
          Real.log_pow]
      rw [h1]
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      dsimp [K]
      nlinarith
    have hterm_lb : ∀ m ∈ block j, P m.1 →
        ((hi : ℝ) * (K * ((j + 1 : ℕ) : ℝ)))⁻¹ ≤ (dirWeight η m.1)⁻¹ := by
      intro m hm _
      rcases Finset.mem_map.mp hm with ⟨⟨x, hx⟩, _, hxm⟩
      have hx_eq : x = m.1 := congrArg Subtype.val hxm
      have hx_lt : m.1 < hi := by rw [← hx_eq]; exact (Finset.mem_Ico.mp hx).2
      have hm_le_hi : (m.1 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hx_lt.le
      have hdw_le : dirWeight η m.1 ≤ (hi : ℝ) * (K * ((j + 1 : ℕ) : ℝ)) := by
        calc dirWeight η m.1
            ≤ dirWeight 1 m.1 := dirWeight_mono_eta hη m.2
          _ = (m.1 : ℝ) * (1 + Real.log (m.1 : ℝ)) := by simp [dirWeight]
          _ ≤ (hi : ℝ) * (1 + Real.log (hi : ℝ)) := by
              apply mul_le_mul hm_le_hi _ (by linarith [one_le_one_add_log m.2]) hhi_pos.le
              linarith [Real.log_le_log (by exact_mod_cast m.2) hm_le_hi]
          _ ≤ (hi : ℝ) * (K * ((j + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_hi hhi_pos.le
      exact inv_anti₀ (dirWeight_pos η m.2) hdw_le
    have hcard_eq : ((block j).filter (fun m => P m.1)).card =
        ((Finset.Ico lo hi).filter (fun n => 0 < n ∧ P n)).card := by
      refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm ⊢
        rcases Finset.mem_map.mp hm.1 with ⟨⟨x, hx⟩, _, hxm⟩
        have hx_eq : x = m.1 := congrArg Subtype.val hxm
        exact ⟨by rw [← hx_eq]; exact hx, m.2, hm.2⟩
      · intro m₁ _ m₂ _ h
        exact PNat.eq h
      · intro n hn
        rw [Finset.mem_filter] at hn
        refine ⟨(⟨n, hn.2.1⟩ : ℕ+), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_map.mpr ⟨⟨n, hn.1⟩, Finset.mem_attach _ _, rfl⟩, hn.2.2⟩
    have hsum_ge : (((block j).filter (fun m => P m.1)).card : ℝ) *
        ((hi : ℝ) * (K * ((j + 1 : ℕ) : ℝ)))⁻¹ ≤
        ∑ m ∈ block j, (if P m.1 then (dirWeight η m.1)⁻¹ else 0) := by
      rw [← Finset.sum_filter]
      calc (((block j).filter (fun m => P m.1)).card : ℝ) *
              ((hi : ℝ) * (K * ((j + 1 : ℕ) : ℝ)))⁻¹
          = ∑ _m ∈ (block j).filter (fun m => P m.1),
              ((hi : ℝ) * (K * ((j + 1 : ℕ) : ℝ)))⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ (block j).filter (fun m => P m.1), (dirWeight η m.1)⁻¹ :=
            Finset.sum_le_sum fun m hm =>
              hterm_lb m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
    have hlo_pos : (0 : ℝ) < (lo : ℝ) := by
      have : 0 < lo := Nat.mul_pos (pow_pos (by omega) j) (by omega)
      exact_mod_cast this
    have hhi_eq : (hi : ℝ) = (M : ℝ) * (lo : ℝ) := by
      dsimp [hi, lo]; push_cast; ring
    have hcalc : (1 / ((M : ℝ) * K)) * ((j + 1 : ℕ) : ℝ)⁻¹ =
        (lo : ℝ) * ((hi : ℝ) * (K * ((j + 1 : ℕ) : ℝ)))⁻¹ := by
      rw [hhi_eq]
      have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have hK_ne : K ≠ 0 := hK_pos.ne'
      have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hlo_pos.ne', hM_ne, hK_ne, hj_ne]
    rw [hcalc]
    calc (lo : ℝ) * ((hi : ℝ) * (K * ((j + 1 : ℕ) : ℝ)))⁻¹
        ≤ (((Finset.Ico lo hi).filter (fun n => 0 < n ∧ P n)).card : ℝ) *
            ((hi : ℝ) * (K * ((j + 1 : ℕ) : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = (((block j).filter (fun m => P m.1)).card : ℝ) *
            ((hi : ℝ) * (K * ((j + 1 : ℕ) : ℝ)))⁻¹ := by rw [hcard_eq]
      _ ≤ ∑ m ∈ block j, (if P m.1 then (dirWeight η m.1)⁻¹ else 0) := hsum_ge
  have hbound : ∀ N : ℕ, ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ)⁻¹ ≤
      ((M : ℝ) * K) * ∑' m : ℕ+, (if P m.1 then (dirWeight η m.1)⁻¹ else 0) := by
    intro N
    have hnonneg : ∀ m : ℕ+, 0 ≤ (if P m.1 then (dirWeight η m.1)⁻¹ else 0) := by
      intro m; split_ifs
      · exact (inv_pos.mpr (dirWeight_pos η m.2)).le
      · exact le_rfl
    have hdisj_N : (Finset.range N : Set ℕ).PairwiseDisjoint block :=
      fun _ _ _ _ hne => hblock_disj hne
    have h1 : (1 / ((M : ℝ) * K)) * ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ)⁻¹ ≤
        ∑' m : ℕ+, (if P m.1 then (dirWeight η m.1)⁻¹ else 0) := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range N, (1 / ((M : ℝ) * K)) * ((j + 1 : ℕ) : ℝ)⁻¹
          ≤ ∑ j ∈ Finset.range N, ∑ m ∈ block j, (if P m.1 then (dirWeight η m.1)⁻¹ else 0) :=
            Finset.sum_le_sum fun j _ => hblock_lb j
        _ = ∑ m ∈ (Finset.range N).biUnion block, (if P m.1 then (dirWeight η m.1)⁻¹ else 0) :=
            (Finset.sum_biUnion hdisj_N).symm
        _ ≤ ∑' m : ℕ+, (if P m.1 then (dirWeight η m.1)⁻¹ else 0) :=
            hsum.sum_le_tsum _ (fun m _ => hnonneg m)
    have hMK_pos : 0 < (M : ℝ) * K := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hMK_pos.le
    have hcancel : (M : ℝ) * K * (1 / ((M : ℝ) * K)) = 1 := mul_one_div_cancel hMK_pos.ne'
    rw [← mul_assoc, hcancel, one_mul] at h2
    exact h2
  have hharm : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ)⁻¹) :=
    summable_of_sum_range_le (fun j => by positivity) hbound
  have hnot := Real.not_summable_natCast_inv
  rw [← summable_nat_add_iff 1] at hnot
  exact hnot (by simpa [Nat.cast_add, Nat.cast_one] using hharm)

/-- **Component log-Dirichlet divergence (`η ≤ 1`) under Mazur's positive lower density theorem:**
For every positive `n ≥ 1` and every `η ≤ 1`,
`∑_{m ∈ C(n)} [m (1 + log m)^η]⁻¹ = ∞`. -/
theorem component_dirichlet_not_summable_of_mazur (hmazur : MazurPositiveDensityHyp)
    {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : η ≤ 1) :
    ¬ Summable (fun m : ℕ+ => if SameComp m.1 n then (dirWeight η m.1)⁻¹ else 0) := by
  obtain ⟨a, ha_pos, ha3, ha_comp⟩ := exists_threeFree_in_component hn
  obtain ⟨c, hc, X₀, hX₀⟩ := hmazur a ha_pos ha3
  apply not_summable_inv_dirWeight_of_positive_density (P := fun m => SameComp m n) _ hη
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  refine (hX₀ X hX).trans ?_
  have hsub : (Finset.range X).filter (fun m => 0 < m ∧ ∃ k : ℕ, Collatz.step^[k] m = a) ⊆
      (Finset.range X).filter (fun m => 0 < m ∧ SameComp m n) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨hm.1, hm.2.1, ?_⟩
    rcases hm.2.2 with ⟨k, hk⟩
    exact sameComp_trans (sameComp_of_collatz_iter hm.2.1 hk) ha_comp
  exact_mod_cast Finset.card_le_card hsub

/-- **Component zeta abscissa `δ_C = 1` with divergence at `1` (`η = 0`):**
Under Mazur's positive lower density theorem, `∑_{m ∈ C(n)} 1/m = ∞` for every `n ≥ 1`. -/
theorem component_zeta_one_diverges_of_mazur (hmazur : MazurPositiveDensityHyp)
    {n : ℕ} (hn : 0 < n) :
    ¬ Summable (fun m : ℕ+ => if SameComp m.1 n then ((m.1 : ℝ)⁻¹) else 0) := by
  have h := component_dirichlet_not_summable_of_mazur hmazur hn (η := 0) (by norm_num)
  simpa [dirWeight] using h

/-- **Dense range of `I - Q` in `𝒟_η` for all `η ≤ 1`:**
Assuming `MazurPositiveDensityHyp`, `ker(I - Q^*) = {0}` and
`(LinearMap.range (subCartierOp η).toLinearMap).topologicalClosure = ⊤`. -/
theorem range_sub_cartierOp_dense (hmazur : MazurPositiveDensityHyp)
    {η : ℝ} (hη : η ≤ 1) :
    (LinearMap.range (subCartierOp η).toLinearMap).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  have hstep : ∀ m : ℕ+,
      ((Real.sqrt (dirWeight η m.1) : ℝ) : ℂ) * g m =
        ((Real.sqrt (dirWeight η (shortcutStepPNat m).1) : ℝ) : ℂ) * g (shortcutStepPNat m) := by
    intro m
    have horth : inner ℂ (subCartierOp η (dirMonomial η m)) g = 0 :=
      hg _ ⟨dirMonomial η m, rfl⟩
    simp only [subCartierOp, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply, cartierOp_dirMonomial, inner_sub_left] at horth
    have hinner : ∀ k : ℕ+,
        inner ℂ (dirMonomial η k) g = ((Real.sqrt (dirWeight η k.1) : ℝ) : ℂ) * g k := by
      intro k
      rw [lp.inner_eq_tsum]
      have hterm : ∀ r : ℕ+, inner ℂ (dirMonomial η k r) (g r) =
          if r = k then ((Real.sqrt (dirWeight η k.1) : ℝ) : ℂ) * g k else 0 := by
        intro r
        rw [dirMonomial_apply]
        by_cases hr : r = k
        · subst hr
          simp [mul_comm]
        · simp [hr]
      simp_rw [hterm]
      rw [tsum_ite_eq]
    rw [hinner m, hinner (shortcutStepPNat m)] at horth
    exact sub_eq_zero.mp horth
  have hiter : ∀ k : ℕ, ∀ m : ℕ+,
      ((Real.sqrt (dirWeight η m.1) : ℝ) : ℂ) * g m =
        ((Real.sqrt (dirWeight η (shortcutStepPNat^[k] m).1) : ℝ) : ℂ) *
          g (shortcutStepPNat^[k] m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply]
      exact (hstep m).trans (ih (shortcutStepPNat m))
  have hcomp_const : ∀ m n : ℕ+, SameComp m.1 n.1 →
      ((Real.sqrt (dirWeight η m.1) : ℝ) : ℂ) * g m =
        ((Real.sqrt (dirWeight η n.1) : ℝ) : ℂ) * g n := by
    intro m n ⟨i, j, hij⟩
    have hEQ : shortcutStepPNat^[i] m = shortcutStepPNat^[j] n := by
      apply Subtype.ext
      change (shortcutStepPNat^[i] m).1 = (shortcutStepPNat^[j] n).1
      rw [shortcutStepPNat_iter_val, shortcutStepPNat_iter_val]
      exact hij
    rw [hiter i m, hiter j n, hEQ]
  ext n
  by_contra hgn
  set c₀ : ℂ := ((Real.sqrt (dirWeight η n.1) : ℝ) : ℂ) * g n
  have hc₀ : c₀ ≠ 0 := by
    apply mul_ne_zero _ hgn
    exact_mod_cast (Real.sqrt_pos.mpr (dirWeight_pos η n.2)).ne'
  have hc₀_norm : 0 < ‖c₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₀)
  have hdom : Summable (fun m : ℕ+ =>
      if SameComp m.1 n.1 then ‖c₀‖ ^ 2 * (dirWeight η m.1)⁻¹ else 0) := by
    refine Summable.of_nonneg_of_le (fun m => by split_ifs; exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (dirWeight_pos η m.2).le); exact le_rfl)
      (fun m => ?_) (summable_norm_sq_L2N g)
    by_cases hm : SameComp m.1 n.1
    · simp only [hm, ↓reduceIte]
      have heq := hcomp_const m n hm
      have hnorm : Real.sqrt (dirWeight η m.1) * ‖g m‖ = ‖c₀‖ := by
        have := congrArg norm heq
        simpa [c₀, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)] using this
      have hsq : dirWeight η m.1 * ‖g m‖ ^ 2 = ‖c₀‖ ^ 2 := by
        have := congrArg (fun t : ℝ => t ^ 2) hnorm
        rw [mul_pow, Real.sq_sqrt (dirWeight_pos η m.2).le] at this
        exact this
      have hpos := dirWeight_pos η m.2
      have heq' : ‖c₀‖ ^ 2 * (dirWeight η m.1)⁻¹ = ‖g m‖ ^ 2 := by
        rw [← hsq]; field_simp [hpos.ne']
      exact heq'.le
    · simp only [hm, ↓reduceIte]
      exact sq_nonneg _
  have hsum_inv : Summable (fun m : ℕ+ => if SameComp m.1 n.1 then (dirWeight η m.1)⁻¹ else 0) := by
    have hmul := hdom.mul_left (‖c₀‖ ^ 2)⁻¹
    refine hmul.congr fun m => ?_
    by_cases hm : SameComp m.1 n.1
    · simp only [hm, ↓reduceIte]; field_simp [hc₀_norm.ne']
    · simp [hm]
  exact component_dirichlet_not_summable_of_mazur hmazur n.2 hη hsum_inv

/-! ## Section 4: Generalized polynomial flux bound & tail Cauchy–Schwarz for `η ≥ -1` -/

/-- **Generalized single-cut flux lower bound for any finite-support RHS `p : ℕ+ →₀ ℂ`:**
If `u` exceeds the support of `p`, summing `(I - Q) a = p` over `F = {r ∈ [1, u] | SameComp r x}`
yields `‖∑_{m ∈ C(x)} p m‖ ≤ ∑_{m ∈ cutSet x u} ‖a m‖`. -/
lemma single_cut_poly_flux {p : ℕ+ →₀ ℂ} {a : ℕ → ℂ}
    (hrec : ∀ r : ℕ+,
      a r.1 - a (2 * r.1) - (if r.1 % 3 = 2 then a ((2 * r.1 - 1) / 3) else 0) = p r)
    (x : ℕ+) {u : ℕ} (hu : ∀ m ∈ p.support, m.1 ≤ u) :
    ‖∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m‖ ≤
      ∑ m ∈ cutSet x.1 u, ‖a m‖ := by
  let F : Finset ℕ := (Finset.Icc 1 u).filter (fun r => SameComp r x.1)
  let B : Finset ℕ := Finset.Icc 1 (2 * u)
  have hF_mem : ∀ r, r ∈ F ↔ 1 ≤ r ∧ r ≤ u ∧ SameComp r x.1 := by
    intro r; simp [F, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  have hRHS : ∑ r ∈ F, (if h : 0 < r then p ⟨r, h⟩ else 0) =
      ∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m := by
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_bij (fun r hr => (⟨r, by
      have h1 := (hF_mem r).mp (Finset.mem_filter.mp hr).1
      omega⟩ : ℕ+)) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrF, hrne⟩
      have h1 := (hF_mem r).mp hrF
      have hrpos : 0 < r := by omega
      simp only [hrpos, ↓reduceDIte] at hrne
      exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hrne, h1.2.2⟩
    · intro r₁ _ r₂ _ h
      exact congrArg Subtype.val h
    · intro m hm
      rw [Finset.mem_filter, Finsupp.mem_support_iff] at hm
      refine ⟨m.1, ?_, PNat.eq rfl⟩
      rw [Finset.mem_filter, hF_mem]
      refine ⟨⟨m.2, hu m (Finsupp.mem_support_iff.mpr hm.1), hm.2⟩, ?_⟩
      have hm_eq : (⟨m.1, m.2⟩ : ℕ+) = m := PNat.eq rfl
      simp [m.2, hm_eq, hm.1]
    · intro r hr
      have h1 := (hF_mem r).mp (Finset.mem_filter.mp hr).1
      have hrpos : 0 < r := by omega
      simp [hrpos]
  have hrecF : ∑ r ∈ F, (a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0)) =
      ∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m := by
    rw [← hRHS]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrpos : 0 < r := by have := (hF_mem r).mp hr; omega
    simp only [hrpos, ↓reduceDIte]
    exact hrec ⟨r, hrpos⟩
  have hF_sub_B : F ⊆ B := by
    intro r hr
    rw [hF_mem] at hr
    exact Finset.mem_Icc.mpr ⟨hr.1, by omega⟩
  have h1 : ∑ r ∈ F, a r = ∑ m ∈ B, (if m ∈ F then a m else 0) := by
    rw [← Finset.sum_filter]
    congr 1; ext m
    simp only [Finset.mem_filter]
    exact ⟨fun hm => ⟨hF_sub_B hm, hm⟩, fun h => h.2⟩
  have h2 : ∑ r ∈ F, a (2 * r) =
      ∑ m ∈ B, (if Even m ∧ shortcutStep m ∈ F then a m else 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => 2 * r) ?_ ?_ ?_ ?_
    · intro r hr
      have hr' := (hF_mem r).mp hr
      rw [Finset.mem_filter, Finset.mem_Icc]
      have he : Even (2 * r) := ⟨r, by ring⟩
      have hsc : shortcutStep (2 * r) = r := by simp [shortcutStep, he]
      exact ⟨⟨by omega, by omega⟩, he, by rwa [hsc]⟩
    · intro r₁ _ r₂ _ h; omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.2.1 with ⟨k, rfl⟩
      have hsc : shortcutStep (k + k) = k := by
        simp [shortcutStep, show Even (k + k) from ⟨k, rfl⟩]; omega
      refine ⟨k, ?_, by omega⟩
      have hkF : shortcutStep (k + k) ∈ F := hm.2.2
      rwa [hsc] at hkF
    · intro r _; rfl
  have h3 : ∑ r ∈ F, (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0) =
      ∑ m ∈ B, (if ¬ Even m ∧ shortcutStep m ∈ F then a m else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => (2 * r - 1) / 3) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrF, hr3⟩
      have hr' := (hF_mem r).mp hrF
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hodd : ¬ Even ((2 * r - 1) / 3) := by rw [Nat.even_iff]; omega
      have hsc : shortcutStep ((2 * r - 1) / 3) = r := by
        simp only [shortcutStep, hodd, ↓reduceIte]; omega
      exact ⟨⟨by omega, by omega⟩, hodd, by rwa [hsc]⟩
    · intro r₁ hr₁ r₂ hr₂ h
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      omega
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmB, hm_odd, hm_sc⟩
      rw [Finset.mem_Icc] at hmB
      have hsc : shortcutStep m = (3 * m + 1) / 2 := by simp [shortcutStep, hm_odd]
      rw [Nat.even_iff] at hm_odd
      refine ⟨shortcutStep m, ?_, ?_⟩
      · rw [Finset.mem_filter]; exact ⟨hm_sc, by omega⟩
      · omega
    · intro r _; rfl
  have hLHS : ∑ r ∈ F, (a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0)) =
      ∑ m ∈ B, ((if m ∈ F then a m else 0) - (if shortcutStep m ∈ F then a m else 0)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases he : Even m <;> by_cases hsc : shortcutStep m ∈ F <;> simp [he, hsc]
  have hterm_norm : ∀ m ∈ B,
      ‖(if m ∈ F then a m else 0) - (if shortcutStep m ∈ F then a m else 0)‖ ≤
        if m ∈ cutSet x.1 u then ‖a m‖ else 0 := by
    intro m hmB
    have hm_bounds := Finset.mem_Icc.mp hmB
    have hm1 : 1 ≤ m := hm_bounds.1
    have hsc_pos : 1 ≤ shortcutStep m := (shortcutStepPNat ⟨m, hm1⟩).2
    by_cases hmF : m ∈ F <;> by_cases hscF : shortcutStep m ∈ F
    · simp only [hmF, hscF, ↓reduceIte, sub_self, norm_zero]
      split_ifs <;> positivity
    · have hm' := (hF_mem m).mp hmF
      have hsc_gt : u < shortcutStep m := by
        by_contra hle; push Not at hle
        exact hscF ((hF_mem _).mpr ⟨hsc_pos, hle,
          (sameComp_iff_shortcutStep m x.1).mp hm'.2.2⟩)
      have hcut : m ∈ cutSet x.1 u := by
        simp [cutSet, hm_bounds.1, hm_bounds.2, hm'.2.2, hm'.2.1, hsc_gt]
      simp [hmF, hscF, hcut]
    · have hsc' := (hF_mem (shortcutStep m)).mp hscF
      have hm_comp : SameComp m x.1 := (sameComp_iff_shortcutStep m x.1).mpr hsc'.2.2
      have hm_gt : u < m := by
        by_contra hle; push Not at hle
        exact hmF ((hF_mem m).mpr ⟨hm1, hle, hm_comp⟩)
      have hcut : m ∈ cutSet x.1 u := by
        simp [cutSet, hm_bounds.1, hm_bounds.2, hm_comp, hsc'.2.1, hm_gt]
      simp [hmF, hscF, hcut]
    · simp only [hmF, hscF, ↓reduceIte, sub_self, norm_zero]
      split_ifs <;> positivity
  calc ‖∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m‖
      = ‖∑ m ∈ B, ((if m ∈ F then a m else 0) - (if shortcutStep m ∈ F then a m else 0))‖ := by
        rw [← hLHS, hrecF]
    _ ≤ ∑ m ∈ B, ‖(if m ∈ F then a m else 0) - (if shortcutStep m ∈ F then a m else 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ B, (if m ∈ cutSet x.1 u then ‖a m‖ else 0) :=
        Finset.sum_le_sum hterm_norm
    _ = ∑ m ∈ cutSet x.1 u, ‖a m‖ := by
        rw [← Finset.sum_filter]
        congr 1; ext m
        simp only [Finset.mem_filter]
        exact ⟨fun hm => hm.2, fun hm => ⟨cutSet_subset_Icc x.1 u hm, hm⟩⟩

/-- Disjointness of `cutSet x u₁` and `cutSet x u₂` when `2 * u₁ ≤ u₂`. -/
lemma cutSet_disjoint_of_two_mul_le' {x u₁ u₂ : ℕ} (h : 2 * u₁ ≤ u₂) :
    Disjoint (cutSet x u₁) (cutSet x u₂) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  have hm_le : m ≤ 2 * u₁ := (Finset.mem_Icc.mp (cutSet_subset_Icc x u₁ hm₁)).2
  have hm₁_mem := (Finset.mem_filter.mp hm₁).2.2
  have hsc_le : shortcutStep m ≤ 2 * u₁ := by
    rcases hm₁_mem with ⟨h1, _⟩ | ⟨h1, _⟩
    · by_cases he : Even m
      · simp only [shortcutStep, he, ↓reduceIte]; omega
      · simp only [shortcutStep, he, ↓reduceIte]; omega
    · omega
  have hm₂_mem := (Finset.mem_filter.mp hm₂).2.2
  rcases hm₂_mem with ⟨_, hgt⟩ | ⟨_, hgt⟩ <;> omega

/-- Dyadic-stacked polynomial flux lower bound: for any formal solution `(I - Q) a = p`,
if `U ≥ supp p`, then `k * ‖∑_{m ∈ C(x)} p m‖ ≤ ∑_{1 ≤ m ≤ 2^k * U} ‖a m‖` for every `k : ℕ`. -/
lemma poly_flux_lower_bound {p : ℕ+ →₀ ℂ} {a : ℕ → ℂ}
    (hrec : ∀ r : ℕ+,
      a r.1 - a (2 * r.1) - (if r.1 % 3 = 2 then a ((2 * r.1 - 1) / 3) else 0) = p r)
    (x : ℕ+) {U : ℕ} (hU : ∀ m ∈ p.support, m.1 ≤ U) (k : ℕ) :
    (k : ℝ) * ‖∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m‖ ≤
      ∑ m ∈ Finset.Icc 1 (2 ^ k * U), ‖a m‖ := by
  let S := (Finset.range k).biUnion (fun i => cutSet x.1 (2 ^ i * U))
  have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint (fun i => cutSet x.1 (2 ^ i * U)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · apply cutSet_disjoint_of_two_mul_le'
      have hpow : 2 * 2 ^ i ≤ 2 ^ j := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hlt
      calc 2 * (2 ^ i * U) = (2 * 2 ^ i) * U := by ring
        _ ≤ 2 ^ j * U := Nat.mul_le_mul_right U hpow
    · apply (cutSet_disjoint_of_two_mul_le' _).symm
      have hpow : 2 * 2 ^ j ≤ 2 ^ i := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hgt
      calc 2 * (2 ^ j * U) = (2 * 2 ^ j) * U := by ring
        _ ≤ 2 ^ i * U := Nat.mul_le_mul_right U hpow
  have hsub : S ⊆ Finset.Icc 1 (2 ^ k * U) := by
    rw [Finset.biUnion_subset]
    intro i hi
    rw [Finset.mem_range] at hi
    refine (cutSet_subset_Icc x.1 (2 ^ i * U)).trans (Finset.Icc_subset_Icc_right ?_)
    have hpow : 2 * 2 ^ i ≤ 2 ^ k := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) hi
    calc 2 * (2 ^ i * U) = (2 * 2 ^ i) * U := by ring
      _ ≤ 2 ^ k * U := Nat.mul_le_mul_right U hpow
  calc (k : ℝ) * ‖∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m‖
      = ∑ _i ∈ Finset.range k, ‖∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range k, ∑ m ∈ cutSet x.1 (2 ^ i * U), ‖a m‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply single_cut_poly_flux hrec x
        intro m hm
        exact (hU m hm).trans (Nat.le_mul_of_pos_left U (by positivity))
    _ = ∑ m ∈ S, ‖a m‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ m ∈ Finset.Icc 1 (2 ^ k * U), ‖a m‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)

/-- Elementary dyadic upper bound on the harmonic sum: `∑_{1 ≤ m ≤ 2^t} (1/m) ≤ t + 1`. -/
lemma harmonic_sum_pow_two_le (t : ℕ) :
    ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ t), ((m : ℝ)⁻¹) ≤ (t : ℝ) + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (t + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ t) ∪ Finset.Ioc (2 ^ t) (2 ^ (t + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hpow : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ t)) (Finset.Ioc (2 ^ t) (2 ^ (t + 1))) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      rw [Finset.mem_Icc] at h1
      rw [Finset.mem_Ioc] at h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : ∑ m ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1) : ℕ), ((m : ℝ)⁻¹) ≤ 1 := by
      have hcard : (Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1) : ℕ)).card = 2 ^ t := by
        rw [Nat.card_Ioc, pow_succ, mul_two, Nat.add_sub_cancel]
      calc ∑ m ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1) : ℕ), ((m : ℝ)⁻¹)
          ≤ ∑ _m ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1) : ℕ), ((2 ^ t : ℕ) : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hlt := (Finset.mem_Ioc.mp hm).1
            exact inv_anti₀ (by positivity) (by exact_mod_cast hlt.le)
        _ = ((Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1) : ℕ)).card : ℝ) * ((2 ^ t : ℕ) : ℝ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            rw [hcard]
            have hpos : ((2 ^ t : ℕ) : ℝ) ≠ 0 := by positivity
            exact mul_inv_cancel₀ hpos
    push_cast
    linarith

/-- **Tail Cauchy–Schwarz bound at `η ≥ -1`:**
For any `f ∈ L2N` and `η ≥ -1`, the partial `ℓ¹` sums of `a = toCoeff η f` satisfy
`∑_{1 ≤ m ≤ 2^k * U} ‖a m‖ = o(k)` — explicitly, for every `ε > 0` and `U ≥ 1`, there exists
`k : ℕ` with `1 ≤ k` and `∑_{1 ≤ m ≤ 2^k * U} ‖toCoeff η f m‖ < ε * k`. -/
lemma dirichlet_partial_sum_small {η : ℝ} (hη : -1 ≤ η) (f : L2N) {U : ℕ}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∑ m ∈ Finset.Icc 1 (2 ^ k * U), ‖toCoeff η f m‖ < ε * (k : ℝ) := by
  have hsum : Summable (fun m : ℕ+ => ‖f m‖ ^ 2) := summable_norm_sq_L2N f
  set L₀ : ℕ := Nat.log 2 U + 1
  have hU_le : U ≤ 2 ^ L₀ := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) U).le
  set Clog : ℝ := 2 + Real.log 2
  have hClog_pos : 0 < Clog := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  set δ : ℝ := (ε / 4) ^ 2 / Clog
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨s₀, hs₀⟩ := (Metric.tendsto_atTop.mp hsum.hasSum) δ hδ_pos
  let M : ℕ := max 1 (s₀.sup (fun m : ℕ+ => m.1))
  have hM_ge : ∀ m ∈ s₀, m.1 ≤ M := fun m hm =>
    (Finset.le_sup (f := fun m : ℕ+ => m.1) hm).trans (le_max_right _ _)
  have htail : ∀ R : ℕ,
      ∑ m ∈ Finset.Ioc M R, (if h : 0 < m then ‖f ⟨m, h⟩‖ ^ 2 else 0) ≤ δ := by
    intro R
    let T : Finset ℕ+ := (Finset.Ioc M R).attach.map
      ⟨fun (x : {y : ℕ // y ∈ Finset.Ioc M R}) => (⟨x.1, by have := (Finset.mem_Ioc.mp x.2).1; omega⟩ : ℕ+),
       fun a b hab => Subtype.ext (show a.1 = b.1 from congrArg (fun z : ℕ+ => z.1) hab)⟩
    have hdisj : Disjoint s₀ T := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rcases Finset.mem_map.mp hm2 with ⟨⟨x, hx⟩, _, hxm⟩
      have hx_eq : x = m.1 := congrArg Subtype.val hxm
      have h1 : m.1 ≤ M := hM_ge m hm1
      have h2 : M < m.1 := by rw [← hx_eq]; exact (Finset.mem_Ioc.mp hx).1
      omega
    have hsum_union : ∑ m ∈ s₀ ∪ T, ‖f m‖ ^ 2 ≤ ∑' m : ℕ+, ‖f m‖ ^ 2 :=
      hsum.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    rw [Finset.sum_union hdisj] at hsum_union
    have hs₀_close : ∑' m : ℕ+, ‖f m‖ ^ 2 - ∑ m ∈ s₀, ‖f m‖ ^ 2 < δ := by
      have h1 := hs₀ s₀ (le_refl s₀)
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hTeq : ∑ m ∈ Finset.Ioc M R, (if h : 0 < m then ‖f ⟨m, h⟩‖ ^ 2 else 0) =
        ∑ m ∈ T, ‖f m‖ ^ 2 := by
      refine Finset.sum_bij
        (fun m hm => (⟨m, by have := (Finset.mem_Ioc.mp hm).1; omega⟩ : ℕ+))
        ?_ ?_ ?_ ?_
      · intro m hm
        exact Finset.mem_map.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro m hm
        rcases Finset.mem_map.mp hm with ⟨⟨x, hx⟩, _, hxm⟩
        exact ⟨x, hx, hxm⟩
      · intro m hm
        have hpos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
        simp [hpos]
    rw [hTeq]
    linarith
  set H : ℝ := ∑ m ∈ Finset.Icc 1 M, ‖toCoeff η f m‖
  set k : ℕ := max (max 1 (L₀ + 1)) (Nat.ceil (2 * H / ε) + 1)
  have hk1 : 1 ≤ k := (le_max_left 1 (L₀ + 1)).trans (le_max_left _ _)
  have hkL : L₀ + 1 ≤ k := (le_max_right 1 (L₀ + 1)).trans (le_max_left _ _)
  have hkH : H < (ε / 2) * (k : ℝ) := by
    have h1 : 2 * H / ε + 1 ≤ (k : ℝ) := by
      have hceil : 2 * H / ε ≤ (Nat.ceil (2 * H / ε) : ℝ) := Nat.le_ceil _
      have hk_ge : ((Nat.ceil (2 * H / ε) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_max_right (max 1 (L₀ + 1)) (Nat.ceil (2 * H / ε) + 1)
      push_cast at hk_ge
      linarith
    have h2 : 2 * H / ε < (k : ℝ) := by linarith
    have h3 := mul_lt_mul_of_pos_left h2 hε
    rw [mul_div_cancel₀ (2 * H) hε.ne'] at h3
    linarith
  refine ⟨k, hk1, ?_⟩
  set R : ℕ := 2 ^ k * U
  have hsplit : ∑ m ∈ Finset.Icc 1 R, ‖toCoeff η f m‖ ≤
      H + ∑ m ∈ Finset.Ioc M R, ‖toCoeff η f m‖ := by
    have hsub : Finset.Icc 1 R ⊆ Finset.Icc 1 M ∪ Finset.Ioc M R := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      by_cases hle : m ≤ M
      · left; exact ⟨hm.1, hle⟩
      · right; exact ⟨by omega, hm.2⟩
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M R) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    calc ∑ m ∈ Finset.Icc 1 R, ‖toCoeff η f m‖
        ≤ ∑ m ∈ Finset.Icc 1 M ∪ Finset.Ioc M R, ‖toCoeff η f m‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ = H + ∑ m ∈ Finset.Ioc M R, ‖toCoeff η f m‖ := Finset.sum_union hdisj
  have htail_bound : ∑ m ∈ Finset.Ioc M R, ‖toCoeff η f m‖ ≤ (ε / 2) * (k : ℝ) := by
    have hcs_sq : (∑ m ∈ Finset.Ioc M R, ‖toCoeff η f m‖) ^ 2 ≤
        (∑ m ∈ Finset.Ioc M R, (1 + Real.log (m : ℝ)) / (m : ℝ)) *
          (∑ m ∈ Finset.Ioc M R, (if h : 0 < m then ‖f ⟨m, h⟩‖ ^ 2 else 0)) := by
      have hpoint : ∑ m ∈ Finset.Ioc M R, ‖toCoeff η f m‖ ≤
          ∑ m ∈ Finset.Ioc M R,
            Real.sqrt ((1 + Real.log (m : ℝ)) / (m : ℝ)) *
              (if h : 0 < m then ‖f ⟨m, h⟩‖ else 0) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
        simp only [toCoeff, hm_pos, ↓reduceDIte]
        have hnorm_eq : ‖((Real.sqrt (dirWeight η m) : ℝ) : ℂ)⁻¹ * f ⟨m, hm_pos⟩‖ =
            (Real.sqrt (dirWeight η m))⁻¹ * ‖f ⟨m, hm_pos⟩‖ := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        rw [hnorm_eq]
        have hdw_ge : dirWeight (-1) m ≤ dirWeight η m := dirWeight_mono_eta hη hm_pos
        have hdw_eq : (dirWeight (-1) m)⁻¹ = (1 + Real.log (m : ℝ)) / (m : ℝ) := by
          unfold dirWeight
          rw [Real.rpow_neg_one]
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
          have hL_ne : 1 + Real.log (m : ℝ) ≠ 0 := by linarith [one_le_one_add_log hm_pos]
          field_simp [hm_ne, hL_ne]
        have hinv : (Real.sqrt (dirWeight η m))⁻¹ ≤ Real.sqrt ((1 + Real.log (m : ℝ)) / (m : ℝ)) := by
          rw [← hdw_eq, Real.sqrt_inv]
          exact inv_anti₀ (Real.sqrt_pos.mpr (dirWeight_pos (-1) hm_pos))
            (Real.sqrt_le_sqrt hdw_ge)
        exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      have h1 : (∑ m ∈ Finset.Ioc M R, ‖toCoeff η f m‖) ^ 2 ≤
          (∑ m ∈ Finset.Ioc M R,
            Real.sqrt ((1 + Real.log (m : ℝ)) / (m : ℝ)) *
              (if h : 0 < m then ‖f ⟨m, h⟩‖ else 0)) ^ 2 := by
        have hnn : 0 ≤ ∑ m ∈ Finset.Ioc M R, ‖toCoeff η f m‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        nlinarith
      refine h1.trans ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc M R)
        (fun m => Real.sqrt ((1 + Real.log (m : ℝ)) / (m : ℝ)))
        (fun m => if h : 0 < m then ‖f ⟨m, h⟩‖ else 0)
      refine hcs.trans_eq ?_
      congr 1
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hnn : 0 ≤ (1 + Real.log (m : ℝ)) / (m : ℝ) :=
          div_nonneg (by linarith [one_le_one_add_log hm_pos]) (Nat.cast_nonneg m)
        exact Real.sq_sqrt hnn
      · refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
    have hR_le : R ≤ 2 ^ (k + L₀) := by
      dsimp [R]
      rw [pow_add]
      exact Nat.mul_le_mul_left (2 ^ k) hU_le
    have hlog_sum : ∑ m ∈ Finset.Ioc M R, (1 + Real.log (m : ℝ)) / (m : ℝ) ≤
        Clog * ((k + L₀ + 1 : ℕ) : ℝ) ^ 2 := by
      have hsub : Finset.Ioc M R ⊆ Finset.Icc (1 : ℕ) (2 ^ (k + L₀)) := by
        intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [Finset.mem_Icc]
        exact ⟨by omega, hm.2.trans hR_le⟩
      have h1 : ∑ m ∈ Finset.Ioc M R, (1 + Real.log (m : ℝ)) / (m : ℝ) ≤
          ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ (k + L₀)), (1 + Real.log (m : ℝ)) / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => by
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          exact div_nonneg (by linarith [one_le_one_add_log hm1]) (Nat.cast_nonneg m)
      have hlog_cap : ∀ m ∈ Finset.Icc (1 : ℕ) (2 ^ (k + L₀)),
          1 + Real.log (m : ℝ) ≤ Clog * ((k + L₀ + 1 : ℕ) : ℝ) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm2 : m ≤ 2 ^ (k + L₀) := (Finset.mem_Icc.mp hm).2
        have hlm : Real.log (m : ℝ) ≤ ((k + L₀ : ℕ) : ℝ) * Real.log 2 := by
          calc Real.log (m : ℝ)
              ≤ Real.log ((2 ^ (k + L₀) : ℕ) : ℝ) :=
                Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hm2)
            _ = ((k + L₀ : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        dsimp [Clog]
        push_cast at hlm ⊢
        nlinarith
      calc ∑ m ∈ Finset.Ioc M R, (1 + Real.log (m : ℝ)) / (m : ℝ)
          ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ (k + L₀)), (1 + Real.log (m : ℝ)) / (m : ℝ) := h1
        _ ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ (k + L₀)),
              (Clog * ((k + L₀ + 1 : ℕ) : ℝ)) * ((m : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (hlog_cap m hm) (by positivity)
        _ = (Clog * ((k + L₀ + 1 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ (k + L₀)), ((m : ℝ)⁻¹) := by
            rw [← Finset.mul_sum]
        _ ≤ (Clog * ((k + L₀ + 1 : ℕ) : ℝ)) * ((k + L₀ + 1 : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa [Nat.cast_add, Nat.cast_one] using harmonic_sum_pow_two_le (k + L₀)
        _ = Clog * ((k + L₀ + 1 : ℕ) : ℝ) ^ 2 := by ring
    have hprod : (∑ m ∈ Finset.Ioc M R, ‖toCoeff η f m‖) ^ 2 ≤ ((ε / 2) * (k : ℝ)) ^ 2 := by
      have hkl : ((k + L₀ + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        exact_mod_cast (by omega : k + L₀ + 1 ≤ 2 * k)
      have h1 : (∑ m ∈ Finset.Ioc M R, (1 + Real.log (m : ℝ)) / (m : ℝ)) *
            (∑ m ∈ Finset.Ioc M R, (if h : 0 < m then ‖f ⟨m, h⟩‖ ^ 2 else 0)) ≤
          (Clog * ((k + L₀ + 1 : ℕ) : ℝ) ^ 2) * δ := by
        apply mul_le_mul hlog_sum (htail R)
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
      refine hcs_sq.trans (h1.trans ?_)
      have hC_ne : Clog ≠ 0 := hClog_pos.ne'
      have h2 : (Clog * ((k + L₀ + 1 : ℕ) : ℝ) ^ 2) * δ =
          ((ε / 4) * ((k + L₀ + 1 : ℕ) : ℝ)) ^ 2 := by
        dsimp [δ]
        field_simp [hC_ne]
      rw [h2]
      have h3 : (ε / 4) * ((k + L₀ + 1 : ℕ) : ℝ) ≤ (ε / 2) * (k : ℝ) := by nlinarith
      nlinarith [h3, show 0 ≤ (ε / 4) * ((k + L₀ + 1 : ℕ) : ℝ) by positivity]
    nlinarith [Finset.sum_nonneg (s := Finset.Ioc M R) (fun m _ => norm_nonneg (toCoeff η f m)),
      show 0 ≤ (ε / 2) * (k : ℝ) by positivity]
  linarith

/-! ## Section 5: Exact polynomial range, non-closedness, and critical-range trichotomy -/

/-- Any difference `z^m - z^n` of monomials in the same `shortcutStep` component lies in
`LinearMap.range (subCartierOp η).toLinearMap` via an explicit polynomial preimage. -/
lemma dirMonomial_sub_mem_range_of_sameComp (η : ℝ) {m n : ℕ+} (h : SameComp m.1 n.1) :
    dirMonomial η m - dirMonomial η n ∈
      LinearMap.range (subCartierOp η).toLinearMap := by
  have htelescope : ∀ (t : ℕ) (x : ℕ+),
      dirMonomial η x - dirMonomial η (shortcutStepPNat^[t] x) ∈
        LinearMap.range (subCartierOp η).toLinearMap := by
    intro t
    induction t with
    | zero =>
      intro x
      simp only [Function.iterate_zero, id_eq, sub_self]
      exact Submodule.zero_mem _
    | succ t ih =>
      intro x
      have h1 : dirMonomial η x - dirMonomial η (shortcutStepPNat x) ∈
          LinearMap.range (subCartierOp η).toLinearMap :=
        ⟨dirMonomial η x, by simp [subCartierOp, cartierOp_dirMonomial]⟩
      have h2 := ih (shortcutStepPNat x)
      rw [← Function.iterate_succ_apply] at h2
      have hsum := Submodule.add_mem _ h1 h2
      simpa [sub_add_sub_cancel] using hsum
  obtain ⟨i, j, hij⟩ := h
  have hEQ : shortcutStepPNat^[i] m = shortcutStepPNat^[j] n := by
    apply Subtype.ext
    change (shortcutStepPNat^[i] m).1 = (shortcutStepPNat^[j] n).1
    rw [shortcutStepPNat_iter_val, shortcutStepPNat_iter_val]
    exact hij
  have hm := htelescope i m
  have hn := htelescope j n
  rw [hEQ] at hm
  have hsub := Submodule.sub_mem _ hm hn
  simpa [sub_sub_sub_cancel_right] using hsub

/-- **Exact polynomial range of `I - Q` on `𝒟_η` for ALL `η ≥ -1` (unconditional!):**
A finitely supported polynomial `p : ℕ+ →₀ ℂ` lies in `ran_{𝒟_η}(I - Q)` if and only if
its coefficient sum vanishes on every positive `shortcutStep` component. -/
theorem poly_mem_range_iff {η : ℝ} (hη : -1 ≤ η) (p : ℕ+ →₀ ℂ) :
    dirEmbed η p ∈ LinearMap.range (subCartierOp η).toLinearMap ↔
      ∀ x : ℕ+, ∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m = 0 := by
  constructor
  · rintro ⟨f, hf⟩ x
    by_contra hne
    set Sx := ∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m
    have hSx_pos : 0 < ‖Sx‖ := norm_pos_iff.mpr hne
    set U : ℕ := max 1 (p.support.sup (fun m : ℕ+ => m.1))
    have hU : ∀ m ∈ p.support, m.1 ≤ U := fun m hm =>
      (Finset.le_sup (f := fun m : ℕ+ => m.1) hm).trans (le_max_right _ _)
    have hrec := coeff_recursion_of_sub_cartierOp hf
    obtain ⟨k, _, hk⟩ := dirichlet_partial_sum_small hη f (U := U) hSx_pos
    have hlb := poly_flux_lower_bound hrec x hU k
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
      have hmem := Finset.min'_mem _ hne
      exact sameComp_symm (Finset.mem_filter.mp hmem).2
    have hrep_eq : ∀ m ∈ p.support, ∀ c : ℕ+,
        rep m = c ↔ (c = rep c ∧ c ∈ p.support ∧ SameComp m.1 c.1) := by
      intro m hm c
      have hne_m : (p.support.filter (fun y => SameComp y.1 m.1)).Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨hm, sameComp_refl m.1⟩⟩
      have hclass : ∀ y₁ y₂ : ℕ+, SameComp y₁.1 y₂.1 →
          p.support.filter (fun y => SameComp y.1 y₁.1) =
            p.support.filter (fun y => SameComp y.1 y₂.1) := by
        intro y₁ y₂ h12
        ext y
        simp only [Finset.mem_filter]
        exact and_congr_right fun _ =>
          ⟨fun h => sameComp_trans h h12, fun h => sameComp_trans h (sameComp_symm h12)⟩
      constructor
      · intro hmc
        subst hmc
        have hmem_rep : rep m ∈ p.support.filter (fun y => SameComp y.1 m.1) := by
          simp only [rep, hne_m, ↓reduceDIte]
          exact Finset.min'_mem _ hne_m
        have hcomp_mr : SameComp m.1 (rep m).1 := sameComp_symm (Finset.mem_filter.mp hmem_rep).2
        have hfilt_eq := hclass (rep m) m (sameComp_symm hcomp_mr)
        refine ⟨?_, (Finset.mem_filter.mp hmem_rep).1, hcomp_mr⟩
        have hfilt_symm : p.support.filter (fun y => SameComp y.1 (rep m).1) =
            p.support.filter (fun y => SameComp y.1 m.1) := hfilt_eq
        have hne_r : (p.support.filter (fun y => SameComp y.1 (rep m).1)).Nonempty := by
          rw [hfilt_symm]; exact hne_m
        have h1 : rep m = (p.support.filter (fun y => SameComp y.1 m.1)).min' hne_m := dif_pos hne_m
        have h2 : rep (rep m) = (p.support.filter (fun y => SameComp y.1 (rep m).1)).min' hne_r := dif_pos hne_r
        rw [h2]
        refine h1.trans ?_
        congr 1
        exact hfilt_symm.symm
      · rintro ⟨hcr, hc_supp, hmc⟩
        have hfilt_eq := hclass m c hmc
        have hne_c : (p.support.filter (fun y => SameComp y.1 c.1)).Nonempty :=
          ⟨c, Finset.mem_filter.mpr ⟨hc_supp, sameComp_refl c.1⟩⟩
        rw [hcr]
        dsimp only [rep]
        simp only [hne_m, hne_c, ↓reduceDIte]
        congr 1
    have hsplit : dirEmbed η p =
        (∑ m ∈ p.support, p m • (dirMonomial η m - dirMonomial η (rep m))) +
        (∑ m ∈ p.support, p m • dirMonomial η (rep m)) := by
      unfold dirEmbed
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_sub, sub_add_cancel]
    have hsecond_zero : ∑ m ∈ p.support, p m • dirMonomial η (rep m) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := rep) (t := p.support.image rep)
        (fun m hm => Finset.mem_image_of_mem rep hm)]
      refine Finset.sum_eq_zero fun c hc => ?_
      rcases Finset.mem_image.mp hc with ⟨m₀, hm₀, rfl⟩
      have hfib : p.support.filter (fun m => rep m = rep m₀) =
          p.support.filter (fun m => SameComp m.1 (rep m₀).1) := by
        ext m
        simp only [Finset.mem_filter]
        refine and_congr_right fun hm => ?_
        have h1 := (hrep_eq m₀ hm₀ (rep m₀)).mp rfl
        rw [hrep_eq m hm (rep m₀)]
        exact ⟨fun h => h.2.2, fun h => ⟨h1.1, h1.2.1, h⟩⟩
      rw [hfib]
      have hpull : ∑ m ∈ p.support.filter (fun m => SameComp m.1 (rep m₀).1),
          p m • dirMonomial η (rep m) =
          (∑ m ∈ p.support.filter (fun m => SameComp m.1 (rep m₀).1), p m) •
            dirMonomial η (rep m₀) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := Finset.mem_filter.mp hm
        have hrep_m : rep m = rep m₀ := by
          have h1 := (hrep_eq m₀ hm₀ (rep m₀)).mp rfl
          exact (hrep_eq m hm'.1 (rep m₀)).mpr ⟨h1.1, h1.2.1, hm'.2⟩
        rw [hrep_m]
      rw [hpull, hzero (rep m₀), zero_smul]
    rw [hsplit, hsecond_zero, add_zero]
    refine Submodule.sum_mem _ fun m hm => ?_
    exact Submodule.smul_mem _ (p m)
      (dirMonomial_sub_mem_range_of_sameComp η (hrep_comp m hm))

/-- **No monomial lies in `ran_{𝒟_η}(I - Q)` for any `η ≥ -1` (unconditional).** -/
theorem dirMonomial_not_mem_range {η : ℝ} (hη : -1 ≤ η) (n : ℕ+) :
    dirMonomial η n ∉ LinearMap.range (subCartierOp η).toLinearMap := by
  have hembed : dirEmbed η (Finsupp.single n 1) = dirMonomial η n := by
    simp [dirEmbed]
  rw [← hembed, poly_mem_range_iff hη]
  intro h
  have h1 := h n
  have hfilt : (Finsupp.single n (1 : ℂ)).support.filter (fun m => SameComp m.1 n.1) = {n} := by
    ext m
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finsupp.single_apply, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, _⟩
      by_contra hne
      exact hm (if_neg (Ne.symm hne))
    · intro hmn
      subst hmn
      exact ⟨by simp, sameComp_refl m.1⟩
  rw [hfilt, Finset.sum_singleton, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

/-- **Unconditional Collatz equivalence across all `η ≥ -1`:**
`n` reaches `1` under `Collatz.step` if and only if `z^n - z ∈ ran_{𝒟_η}(I - Q)`. -/
theorem collatz_reachesOne_iff_mem_range_dirichlet {η : ℝ} (hη : -1 ≤ η) (n : ℕ+) :
    (∃ j : ℕ, Collatz.step^[j] n.1 = 1) ↔
      (dirMonomial η n - dirMonomial η 1) ∈
        LinearMap.range (subCartierOp η).toLinearMap := by
  have hcomp_iff : (∃ j : ℕ, Collatz.step^[j] n.1 = 1) ↔ SameComp n.1 1 := by
    constructor
    · rintro ⟨j, hj⟩
      exact sameComp_of_collatz_iter n.2 hj
    · intro h
      exact step_reachesOne_of_shortcut_reachesOne (sameComp_one_iff_reachesOne.mp h)
  rw [hcomp_iff]
  constructor
  · intro h
    exact dirMonomial_sub_mem_range_of_sameComp η (m := n) (n := 1) h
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
    have hembed : dirEmbed η p = dirMonomial η n - dirMonomial η 1 := by
      unfold dirEmbed
      rw [hsupp, Finset.sum_pair hne]
      simp [p, hne, hne.symm, sub_eq_add_neg]
    rw [← hembed, poly_mem_range_iff hη] at hmem
    have hfilt : p.support.filter (fun m => SameComp m.1 n.1) = {n} := by
      rw [hsupp]
      ext m
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hc⟩
        · rfl
        · exact (hsep (sameComp_symm hc)).elim
      · intro hmn
        subst hmn
        exact ⟨Or.inl rfl, sameComp_refl m.1⟩
    have hzero := hmem n
    rw [hfilt, Finset.sum_singleton] at hzero
    have hpn : p n = 1 := by simp [p, hne.symm]
    rw [hpn] at hzero
    exact one_ne_zero hzero

/-- **Headline Critical-Range Trichotomy (`-1 ≤ η ≤ 1`):**
Assuming `MazurPositiveDensityHyp`, for EVERY `-1 ≤ η ≤ 1`, the positive shortcut Cartier
operator `Q` on the logarithmic Dirichlet space `𝒟_η` satisfies simultaneously:
1. **Dense range:** `(ran(I - Q)).topologicalClosure = ⊤` (every monomial lies in the closure);
2. **Non-closed range:** `¬ IsClosed (ran(I - Q) : Set L2N)` (no monomial lies in the range);
3. **Exact polynomial range:** a polynomial `p` lies in `ran(I - Q)` iff its sum vanishes on
   every positive `shortcutStep` component;
4. **Collatz equivalence:** `n` reaches `1` iff `z^n - z ∈ ran(I - Q)`. -/
theorem dirichlet_cartier_critical_trichotomy (hmazur : MazurPositiveDensityHyp)
    {η : ℝ} (hlo : -1 ≤ η) (hhi : η ≤ 1) :
    (LinearMap.range (subCartierOp η).toLinearMap).topologicalClosure = ⊤ ∧
    ¬ IsClosed (LinearMap.range (subCartierOp η).toLinearMap : Set L2N) ∧
    (∀ n : ℕ+, dirMonomial η n ∉ LinearMap.range (subCartierOp η).toLinearMap) ∧
    (∀ p : ℕ+ →₀ ℂ,
      dirEmbed η p ∈ LinearMap.range (subCartierOp η).toLinearMap ↔
        ∀ x : ℕ+, ∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m = 0) ∧
    (∀ n : ℕ+,
      (∃ j : ℕ, Collatz.step^[j] n.1 = 1) ↔
        (dirMonomial η n - dirMonomial η 1) ∈
          LinearMap.range (subCartierOp η).toLinearMap) := by
  have hdense := range_sub_cartierOp_dense hmazur hhi
  have hnot_mono : ∀ n : ℕ+,
      dirMonomial η n ∉ LinearMap.range (subCartierOp η).toLinearMap :=
    fun n => dirMonomial_not_mem_range hlo n
  have hnot_closed :
      ¬ IsClosed (LinearMap.range (subCartierOp η).toLinearMap : Set L2N) := by
    intro hclosed
    have heq : (LinearMap.range (subCartierOp η).toLinearMap).topologicalClosure =
        LinearMap.range (subCartierOp η).toLinearMap := by
      apply SetLike.ext'
      exact hclosed.closure_eq
    rw [heq] at hdense
    have hmem : dirMonomial η 1 ∈ LinearMap.range (subCartierOp η).toLinearMap := by
      rw [hdense]; trivial
    exact hnot_mono 1 hmem
  exact ⟨hdense, hnot_closed, hnot_mono, fun p => poly_mem_range_iff hlo p,
    fun n => collatz_reachesOne_iff_mem_range_dirichlet hlo n⟩

end DirichletCartierRange
end Langlands
