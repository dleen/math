import Langlands.CartierFiveSlot
import Collatz.Rank
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Data.List.TFAE

/-!
# Characteristic-zero Cartier resolvent equivalence for the Collatz map

For a holomorphic function `f : ℂ → ℂ` on the open unit disk `𝔻 = ball 0 1`,
the characteristic-zero shortcut Cartier resolvent equation `(I - Q) f = z^n - z`
takes the branch-free five-slot functional form
`2 * f (w^2) - f w - f (-w) - w * (f (w^3) - f (-w^3)) = 2 * ((w^2)^n - w^2)`.

Pulling back the boundary singular set `E(f) ⊆ S¹` along `t ↦ exp(2πi t)` gives
a closed five-slot survivor `singularAngles f ⊆ 𝕋 = ℝ / ℤ` (and reflection-invariant
when `f` has real Taylor coefficients). Combining the analytic continuation and
global gluing theorems here with `Langlands.TwoScaleCovering` and
`Langlands.CartierFiveSlot`, we prove `collatz_cartier_tfae`: for every positive
integer `n`, Collatz termination (`∃ j, Collatz.step^[j] n = 1`) is **equivalent**
to each of six analytic singularity-localization conditions:

1. Empty boundary singular set (`singularAngles f = ∅`);
2. Countable boundary singular set (`(singularAngles f).Countable`);
3. Arbitrary complex solution with `singularAngles f \ closedArc a L` countable
   for some `L < 1/4` (`90°`);
4. Real-coefficient solution with `singularAngles f \ closedArc a L` countable
   for some `L < 1/2` (`180°`, set-level sharp);
5. Real-coefficient solution whose singular set outside a closed antipodal-free
   set avoiding the `24°` arc `[7/15, 8/15]` is countable;
6. Solution whose singular set is either antipodal-free (up to a countable
   remainder) or symmetric with Hausdorff dimension `< 1`.

No `sorry`, no new axioms, no `native_decide`.
-/

namespace Langlands.CartierResolvent

open Set Metric Topology Filter Complex MeasureTheory
open Collatz Langlands.TwoScaleCovering Langlands.CartierFiveSlot
open scoped ENNReal NNReal ComplexConjugate

/-! ## Circle parametrization `toCircle : 𝕋 → ℂ` -/

/-- The exponential map `t ↦ exp(2πi t)` from `𝕋 = ℝ / ℤ` onto the unit circle in `ℂ`. -/
noncomputable def toCircle : CircleT → ℂ :=
  Quotient.lift (fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)) fun a b hab => by
    have hmem : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.leftRel_apply.mp hab
    obtain ⟨k, hk⟩ := hmem
    simp only [zsmul_eq_mul, mul_one] at hk
    have hb : b = a + (k : ℝ) := by linarith
    rw [hb]
    have hexp : ((2 * Real.pi * (a + (k : ℝ)) : ℝ) * Complex.I) =
        ((2 * Real.pi * a : ℝ) * Complex.I) + (k : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem toCircle_mk (x : ℝ) :
    toCircle (x : CircleT) = Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) := rfl

theorem norm_toCircle (t : CircleT) : ‖toCircle t‖ = 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [toCircle_mk, Complex.norm_exp_ofReal_mul_I]

theorem toCircle_ne_zero (t : CircleT) : toCircle t ≠ 0 := by
  intro h
  have := norm_toCircle t
  rw [h, norm_zero] at this
  norm_num at this

theorem toCircle_zero : toCircle 0 = 1 := by
  change Complex.exp ((2 * Real.pi * (0 : ℝ) : ℝ) * Complex.I) = 1
  simp

theorem toCircle_add (t₁ t₂ : CircleT) : toCircle (t₁ + t₂) = toCircle t₁ * toCircle t₂ := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective t₁
  obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective t₂
  rw [← QuotientAddGroup.mk_add, toCircle_mk, toCircle_mk, toCircle_mk, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem toCircle_nsmul (k : ℕ) (t : CircleT) : toCircle (k • t) = (toCircle t) ^ k := by
  induction k with
  | zero => simp [toCircle_zero]
  | succ k ih => rw [succ_nsmul, toCircle_add, ih, pow_succ]

theorem toCircle_half : toCircle half = -1 := by
  unfold half
  rw [toCircle_mk]
  have : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) * Complex.I) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

theorem toCircle_neg (t : CircleT) : toCircle (-t) = conj (toCircle t) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [← QuotientAddGroup.mk_neg, toCircle_mk, toCircle_mk, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem continuous_toCircle : Continuous toCircle :=
  continuous_quot_lift _ (by fun_prop)

theorem toCircle_surj_sphere {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ∃ t : CircleT, toCircle t = ζ := by
  refine ⟨((Complex.arg ζ / (2 * Real.pi) : ℝ) : CircleT), ?_⟩
  rw [toCircle_mk]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : (2 * Real.pi * (Complex.arg ζ / (2 * Real.pi)) : ℝ) = Complex.arg ζ := by
    field_simp [hpi]
  rw [harg]
  have := Complex.norm_mul_exp_arg_mul_I ζ
  rwa [hζ, Complex.ofReal_one, one_mul] at this

theorem toCircle_slot (i : Fin 5) (w : CircleT) :
    toCircle (slot i w) = match i with
      | 0 => (toCircle w) ^ 2
      | 1 => toCircle w
      | 2 => -(toCircle w)
      | 3 => (toCircle w) ^ 3
      | 4 => -((toCircle w) ^ 3) := by
  fin_cases i
  · simp [slot, toCircle_nsmul]
  · simp [slot]
  · simp [slot, toCircle_add, toCircle_half]
  · simp [slot, toCircle_nsmul]
  · simp [slot, toCircle_add, toCircle_nsmul, toCircle_half]

/-! ## Cartier resolvent solutions and boundary singular set -/

/-- A function `f : ℂ → ℂ` is a **characteristic-zero Cartier solution** for `n`
if it is analytic on the open unit disk `𝔻 = ball 0 1` and satisfies the
branch-free five-slot resolvent identity `(I - Q) f = z^n - z` on `𝔻`. -/
def IsCartierSolution (f : ℂ → ℂ) (n : ℕ) : Prop :=
  AnalyticOnNhd ℂ f (Metric.ball 0 1) ∧
  ∀ w ∈ Metric.ball (0 : ℂ) 1,
    2 * f (w ^ 2) - f w - f (-w) - w * (f (w ^ 3) - f (-w ^ 3)) =
      2 * ((w ^ 2) ^ n - w ^ 2)

/-- `f` has real Taylor coefficients on `𝔻` (equivalently Schwarz reflection
`f (conj z) = conj (f z)` on `𝔻`). -/
def HasRealCoeffs (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) 1, f (conj z) = conj (f z)

/-- `f` admits a local holomorphic continuation across the boundary point `ζ`. -/
def HasHolomorphicExtensionAt (f : ℂ → ℂ) (ζ : ℂ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ ζ ∈ U ∧ ∃ g : ℂ → ℂ,
    AnalyticOnNhd ℂ g U ∧ EqOn f g (U ∩ Metric.ball 0 1)

/-- The boundary singular set of `f`, pulled back to angle coordinates `𝕋 = ℝ / ℤ`. -/
def singularAngles (f : ℂ → ℂ) : Set CircleT :=
  {t : CircleT | ¬ HasHolomorphicExtensionAt f (toCircle t)}

theorem isClosed_singularAngles (f : ℂ → ℂ) : IsClosed (singularAngles f) := by
  rw [← isOpen_compl_iff]
  have hopen : IsOpen {ζ : ℂ | HasHolomorphicExtensionAt f ζ} := by
    rw [isOpen_iff_forall_mem_open]
    intro ζ ⟨U, hUopen, hζU, g, hg, heq⟩
    refine ⟨U, fun z hz => ⟨U, hUopen, hz, g, hg, heq⟩, hUopen, hζU⟩
  have hcompl : (singularAngles f)ᶜ = toCircle ⁻¹' {ζ : ℂ | HasHolomorphicExtensionAt f ζ} := by
    ext t; simp [singularAngles]
  rw [hcompl]
  exact hopen.preimage continuous_toCircle

/-- Schwarz reflection for analytic functions: if `g` is analytic on open `U`,
then `z ↦ conj (g (conj z))` is analytic on `conj ⁻¹' U`. -/
theorem analyticOnNhd_conj_comp_conj {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (fun z => conj (g (conj z))) (conj ⁻¹' U) := by
  have hopen : IsOpen (conj ⁻¹' U) := hU.preimage Complex.continuous_conj
  rw [analyticOnNhd_iff_differentiableOn hopen]
  intro z hz
  have hdg : HasDerivAt g (deriv g (conj z)) (conj z) :=
    (hg (conj z) hz).differentiableAt.hasDerivAt
  have hd : HasDerivAt (fun w => conj (g (conj w))) (conj (deriv g (conj z))) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 := hasDerivAt_iff_tendsto_slope.mp hdg
    have hconj_tend : Tendsto (fun w => conj w) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun w hw => fun heq => hw ((starRingEnd ℂ).injective heq)⟩
    have hcomp := (Complex.continuous_conj.tendsto _).comp (h1.comp hconj_tend)
    refine hcomp.congr fun w => ?_
    simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, Complex.conj_conj]
  exact hd.differentiableAt.differentiableWithinAt

theorem reflectionInvariant_singularAngles_of_realCoeffs {f : ℂ → ℂ}
    (hreal : HasRealCoeffs f) : ReflectionInvariant (singularAngles f) := by
  have h1 : ∀ {t : CircleT}, HasHolomorphicExtensionAt f (toCircle t) →
      HasHolomorphicExtensionAt f (toCircle (-t)) := by
    intro t ⟨U, hUopen, htU, g, hg, heq⟩
    refine ⟨conj ⁻¹' U, hUopen.preimage Complex.continuous_conj,
      by rw [Set.mem_preimage, toCircle_neg, Complex.conj_conj]; exact htU,
      fun z => conj (g (conj z)), analyticOnNhd_conj_comp_conj hUopen hg, ?_⟩
    intro z ⟨hzU, hzD⟩
    have hczD : conj z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, Complex.norm_conj] using hzD
    have hgz : f (conj z) = g (conj z) := heq ⟨hzU, hczD⟩
    dsimp only
    rw [← hgz, hreal z hzD, Complex.conj_conj]
  intro t
  simp only [singularAngles, Set.mem_ofPred_eq]
  exact ⟨fun h hneg => h (by simpa using h1 hneg), fun h hpos => h (h1 hpos)⟩

/-! ## Local analytic inverses of `w ↦ ± w^d` and the five-slot theorem for `singularAngles f` -/

/-- Explicit local analytic inverse of `w ↦ σ * w ^ d` (`d ≥ 1`, `σ = ± 1`)
near a unit-circle point `w₀`, using `Complex.log` on `slitPlane`. -/
theorem exists_local_analytic_root {d : ℕ} (hd : 1 ≤ d) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧
      AnalyticOnNhd ℂ ψ (Metric.ball (σ * w₀ ^ d) δ) ∧
      ψ (σ * w₀ ^ d) = w₀ ∧
      (∀ z ∈ Metric.ball (σ * w₀ ^ d) δ, σ * (ψ z) ^ d = z) ∧
      (∀ z ∈ Metric.ball (σ * w₀ ^ d) δ, ψ z ∈ Metric.ball w₀ ε) ∧
      (∀ z ∈ Metric.ball (σ * w₀ ^ d) δ ∩ Metric.ball 0 1, ψ z ∈ Metric.ball 0 1) := by
  have hσ_norm : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hζ₀_norm : ‖σ * w₀ ^ d‖ = 1 := by rw [norm_mul, norm_pow, hσ_norm, hw₀, one_pow, mul_one]
  have hζ₀_ne : σ * w₀ ^ d ≠ 0 := fun h => by rw [h, norm_zero] at hζ₀_norm; norm_num at hζ₀_norm
  let ζ₀ := σ * w₀ ^ d
  let ψ (z : ℂ) : ℂ := w₀ * Complex.exp (Complex.log (z / ζ₀) / (d : ℂ))
  have hslit : ∀ z ∈ Metric.ball ζ₀ 1, z / ζ₀ ∈ Complex.slitPlane := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hdist : ‖z / ζ₀ - 1‖ < 1 := by
      have : z / ζ₀ - 1 = (z - ζ₀) / ζ₀ := by rw [sub_div, div_self hζ₀_ne]
      rw [this, norm_div, hζ₀_norm, div_one]
      exact hz
    have hre : 0 < (z / ζ₀).re := by
      have h1 : |(z / ζ₀ - 1).re| ≤ ‖z / ζ₀ - 1‖ := Complex.abs_re_le_norm _
      have h2 : (z / ζ₀ - 1).re = (z / ζ₀).re - 1 := by simp
      rw [h2, abs_le] at h1
      linarith
    exact Or.inl hre
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball ζ₀ 1) := by
    intro z hz
    have hd_div : DifferentiableAt ℂ (fun u : ℂ => u / ζ₀) z :=
      differentiableAt_id.div_const ζ₀
    have hd_log : DifferentiableAt ℂ (fun u : ℂ => Complex.log (u / ζ₀)) z := by
      change DifferentiableAt ℂ (Complex.log ∘ fun u : ℂ => u / ζ₀) z
      exact (Complex.differentiableAt_log (hslit z hz)).comp z hd_div
    have hd_exp : DifferentiableAt ℂ (fun u : ℂ => Complex.exp (Complex.log (u / ζ₀) / (d : ℂ))) z :=
      Complex.differentiable_exp.differentiableAt.comp z (hd_log.div_const (d : ℂ))
    exact (hd_exp.const_mul w₀).differentiableWithinAt
  have hψ_at_ζ₀ : ψ ζ₀ = w₀ := by
    simp [ψ]
  have hψ_cont : ContinuousAt ψ ζ₀ :=
    (hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).continuousAt
  obtain ⟨δ₀, hδ₀, hball_ε⟩ := Metric.continuousAt_iff.mp hψ_cont ε hε
  let δ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hsub1 : Metric.ball ζ₀ δ ⊆ Metric.ball ζ₀ 1 := Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨δ, ψ, hδ_pos, (hψ_diff.mono hsub1).analyticOnNhd Metric.isOpen_ball, hψ_at_ζ₀, ?_, ?_, ?_⟩
  · intro z hz
    have hz_ne : z / ζ₀ ≠ 0 := Complex.slitPlane_ne_zero (hslit z (hsub1 hz))
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [ψ, mul_pow, ← Complex.exp_nat_mul]
    have hmul : (d : ℂ) * (Complex.log (z / ζ₀) / (d : ℂ)) = Complex.log (z / ζ₀) := by
      field_simp [hd_ne]
    rw [hmul, Complex.exp_log hz_ne, ← mul_assoc]
    change ζ₀ * (z / ζ₀) = z
    exact mul_div_cancel₀ z hζ₀_ne
  · intro z hz
    rw [Metric.mem_ball] at hz ⊢
    rw [← hψ_at_ζ₀]
    exact hball_ε (lt_of_lt_of_le hz (min_le_left _ _))
  · intro z ⟨hzδ, hzD⟩
    rw [Metric.mem_ball, dist_zero_right] at hzD ⊢
    have heq : σ * (ψ z) ^ d = z := by
      have hz_ne : z / ζ₀ ≠ 0 := Complex.slitPlane_ne_zero (hslit z (hsub1 hzδ))
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [ψ, mul_pow, ← Complex.exp_nat_mul]
      have hmul : (d : ℂ) * (Complex.log (z / ζ₀) / (d : ℂ)) = Complex.log (z / ζ₀) := by
        field_simp [hd_ne]
      rw [hmul, Complex.exp_log hz_ne, ← mul_assoc]
      exact mul_div_cancel₀ z hζ₀_ne
    have hnorm_pow : ‖ψ z‖ ^ d = ‖z‖ := by
      calc ‖ψ z‖ ^ d = ‖σ‖ * ‖(ψ z) ^ d‖ := by rw [hσ_norm, one_mul, norm_pow]
        _ = ‖σ * (ψ z) ^ d‖ := (norm_mul _ _).symm
        _ = ‖z‖ := by rw [heq]
    by_contra hge
    push Not at hge
    have : 1 ≤ ‖ψ z‖ ^ d := one_le_pow₀ hge
    linarith

/-- **Key analytic bridge (Lemma D1):** For every Cartier solution `f` on `𝔻`,
`singularAngles f` is a five-slot survivor on `𝕋`. -/
theorem fiveSlotSurvivor_singularAngles {f : ℂ → ℂ} {n : ℕ} (hf : IsCartierSolution f n) :
    FiveSlotSurvivor (singularAngles f) := by
  intro w i hi
  by_contra hnone
  push Not at hnone
  -- Every `j ≠ i` has an open neighborhood `U j` of `toCircle (slot j w)` and analytic `g j` extending `f`.
  have hext : ∀ j : Fin 5, j ≠ i → HasHolomorphicExtensionAt f (toCircle (slot j w)) := by
    intro j hj
    have := hnone j hj
    simp only [singularAngles, Set.mem_ofPred_eq, not_not] at this
    exact this
  let w₀ : ℂ := toCircle w
  have hw₀_norm : ‖w₀‖ = 1 := norm_toCircle w
  have hw₀_ne : w₀ ≠ 0 := toCircle_ne_zero w
  -- The complex maps `φ j : ℂ → ℂ` realizing the 5 slots.
  let φ : Fin 5 → ℂ → ℂ
    | 0, z => z ^ 2
    | 1, z => z
    | 2, z => -z
    | 3, z => z ^ 3
    | 4, z => -(z ^ 3)
  have hφ_anal : ∀ j : Fin 5, AnalyticOnNhd ℂ (φ j) Set.univ := fun j => by
    fin_cases j <;> intro z _
    · exact analyticAt_id.pow 2
    · exact analyticAt_id
    · exact analyticAt_id.neg
    · exact analyticAt_id.pow 3
    · exact (analyticAt_id.pow 3).neg
  have hφ_w₀ : ∀ j : Fin 5, φ j w₀ = toCircle (slot j w) := fun j => by
    have := toCircle_slot j w
    fin_cases j <;> simpa [φ, w₀] using this.symm
  have hφ_disk : ∀ j : Fin 5, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ j z ∈ Metric.ball (0 : ℂ) 1 := by
    intro j z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    fin_cases j
    · simp only [φ, norm_pow]; nlinarith [norm_nonneg z]
    · exact hz
    · simpa [φ] using hz
    · simp only [φ, norm_pow]
      have h1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      have h2 : ‖z‖ ^ 3 = ‖z‖ ^ 2 * ‖z‖ := by ring
      rw [h2]; nlinarith [norm_nonneg z]
    · simp only [φ, norm_neg, norm_pow]
      have h1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      have h2 : ‖z‖ ^ 3 = ‖z‖ ^ 2 * ‖z‖ := by ring
      rw [h2]; nlinarith [norm_nonneg z]
  -- Pick a single open ball `ball w₀ ε` (`0 < ε < 1/2`) on which `g j ∘ φ j` is analytic for all `j ≠ i`.
  have hball_j : ∀ j : Fin 5, ∃ (r : ℝ) (h : ℂ → ℂ), 0 < r ∧
      (j ≠ i → AnalyticOnNhd ℂ h (Metric.ball w₀ r) ∧
        EqOn (fun z => f (φ j z)) h (Metric.ball w₀ r ∩ Metric.ball 0 1)) := by
    intro j
    by_cases hji : j = i
    · exact ⟨1, fun _ => 0, by norm_num, fun h => absurd hji h⟩
    · obtain ⟨U, hUopen, hmemU, g, hg, heq⟩ := hext j hji
      have hpre_open : IsOpen (φ j ⁻¹' U) :=
        hUopen.preimage (continuousOn_univ.mp (hφ_anal j).continuousOn)
      have hw₀_mem : w₀ ∈ φ j ⁻¹' U := by rw [Set.mem_preimage, hφ_w₀ j]; exact hmemU
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre_open w₀ hw₀_mem
      refine ⟨r, g ∘ φ j, hr, fun _ => ⟨?_, ?_⟩⟩
      · intro z hz
        exact (hg (φ j z) (hball hz)).comp (hφ_anal j z (Set.mem_univ z))
      · intro z ⟨hzr, hzD⟩
        exact heq ⟨hball hzr, hφ_disk j z hzD⟩
  choose r h hr_pos hh_spec using hball_j
  let ε : ℝ := min (1 / 2) ((Finset.univ : Finset (Fin 5)).inf' Finset.univ_nonempty r)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by
    rw [Finset.lt_inf'_iff]; intro j _; exact hr_pos j)
  have hε_le_r : ∀ j : Fin 5, ε ≤ r j := fun j =>
    le_trans (min_le_right _ _) (Finset.inf'_le r (Finset.mem_univ j))
  have hball_sub : ∀ j : Fin 5, Metric.ball w₀ ε ⊆ Metric.ball w₀ (r j) := fun j =>
    Metric.ball_subset_ball (hε_le_r j)
  have hh_anal : ∀ j : Fin 5, j ≠ i → AnalyticOnNhd ℂ (h j) (Metric.ball w₀ ε) := fun j hj =>
    (hh_spec j hj).1.mono (hball_sub j)
  have hh_eq : ∀ j : Fin 5, j ≠ i → EqOn (fun z => f (φ j z)) (h j) (Metric.ball w₀ ε ∩ Metric.ball 0 1) :=
    fun j hj => (hh_spec j hj).2.mono (Set.inter_subset_inter_left _ (hball_sub j))
  have hz_ne_zero : ∀ z ∈ Metric.ball w₀ ε, z ≠ 0 := fun z hz h0 => by
    rw [h0, Metric.mem_ball, dist_zero_left, hw₀_norm] at hz
    linarith [min_le_left (1 / 2 : ℝ) ((Finset.univ : Finset (Fin 5)).inf' Finset.univ_nonempty r)]
  -- Solve the five-slot identity on `ball w₀ ε` for an analytic `H` extending `f ∘ φ i`.
  have hH_exists : ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball w₀ ε) ∧
      EqOn (fun z => f (φ i z)) H (Metric.ball w₀ ε ∩ Metric.ball 0 1) := by
    let rhs (z : ℂ) : ℂ := 2 * ((z ^ 2) ^ n - z ^ 2)
    have hrhs_anal : AnalyticOnNhd ℂ rhs (Metric.ball w₀ ε) := fun z _ =>
      analyticAt_const.mul (((analyticAt_id.pow 2).pow n).sub (analyticAt_id.pow 2))
    fin_cases i
    · refine ⟨fun z => (h 1 z + h 2 z + z * (h 3 z - h 4 z) + rhs z) / 2, ?_, ?_⟩
      · intro z hz
        exact ((((hh_anal 1 (by decide) z hz).add (hh_anal 2 (by decide) z hz)).add
          (analyticAt_id.mul ((hh_anal 3 (by decide) z hz).sub (hh_anal 4 (by decide) z hz)))).add
          (hrhs_anal z hz)).div analyticAt_const (by norm_num)
      · intro z hz
        have h1 := hh_eq 1 (by decide) hz
        have h2 := hh_eq 2 (by decide) hz
        have h3 := hh_eq 3 (by decide) hz
        have h4 := hh_eq 4 (by decide) hz
        have hcar := hf.2 z hz.2
        simp only [φ] at h1 h2 h3 h4 ⊢
        rw [← h1, ← h2, ← h3, ← h4]
        simp only [rhs]
        linear_combination hcar / 2
    · refine ⟨fun z => 2 * h 0 z - h 2 z - z * (h 3 z - h 4 z) - rhs z, ?_, ?_⟩
      · intro z hz
        exact (((analyticAt_const.mul (hh_anal 0 (by decide) z hz)).sub (hh_anal 2 (by decide) z hz)).sub
          (analyticAt_id.mul ((hh_anal 3 (by decide) z hz).sub (hh_anal 4 (by decide) z hz)))).sub
          (hrhs_anal z hz)
      · intro z hz
        have h0 := hh_eq 0 (by decide) hz
        have h2 := hh_eq 2 (by decide) hz
        have h3 := hh_eq 3 (by decide) hz
        have h4 := hh_eq 4 (by decide) hz
        have hcar := hf.2 z hz.2
        simp only [φ] at h0 h2 h3 h4 ⊢
        rw [← h0, ← h2, ← h3, ← h4]
        simp only [rhs]
        linear_combination -hcar
    · refine ⟨fun z => 2 * h 0 z - h 1 z - z * (h 3 z - h 4 z) - rhs z, ?_, ?_⟩
      · intro z hz
        exact (((analyticAt_const.mul (hh_anal 0 (by decide) z hz)).sub (hh_anal 1 (by decide) z hz)).sub
          (analyticAt_id.mul ((hh_anal 3 (by decide) z hz).sub (hh_anal 4 (by decide) z hz)))).sub
          (hrhs_anal z hz)
      · intro z hz
        have h0 := hh_eq 0 (by decide) hz
        have h1 := hh_eq 1 (by decide) hz
        have h3 := hh_eq 3 (by decide) hz
        have h4 := hh_eq 4 (by decide) hz
        have hcar := hf.2 z hz.2
        simp only [φ] at h0 h1 h3 h4 ⊢
        rw [← h0, ← h1, ← h3, ← h4]
        simp only [rhs]
        linear_combination -hcar
    · refine ⟨fun z => h 4 z + (2 * h 0 z - h 1 z - h 2 z - rhs z) / z, ?_, ?_⟩
      · intro z hz
        exact (hh_anal 4 (by decide) z hz).add
          ((((analyticAt_const.mul (hh_anal 0 (by decide) z hz)).sub (hh_anal 1 (by decide) z hz)).sub
            (hh_anal 2 (by decide) z hz)).sub (hrhs_anal z hz) |>.div analyticAt_id (hz_ne_zero z hz))
      · intro z hz
        have h0 := hh_eq 0 (by decide) hz
        have h1 := hh_eq 1 (by decide) hz
        have h2 := hh_eq 2 (by decide) hz
        have h4 := hh_eq 4 (by decide) hz
        have hcar := hf.2 z hz.2
        have hzne := hz_ne_zero z hz.1
        simp only [φ] at h0 h1 h2 h4 ⊢
        rw [← h0, ← h1, ← h2, ← h4]
        simp only [rhs]
        field_simp [hzne]
        linear_combination -hcar
    · refine ⟨fun z => h 3 z - (2 * h 0 z - h 1 z - h 2 z - rhs z) / z, ?_, ?_⟩
      · intro z hz
        exact (hh_anal 3 (by decide) z hz).sub
          ((((analyticAt_const.mul (hh_anal 0 (by decide) z hz)).sub (hh_anal 1 (by decide) z hz)).sub
            (hh_anal 2 (by decide) z hz)).sub (hrhs_anal z hz) |>.div analyticAt_id (hz_ne_zero z hz))
      · intro z hz
        have h0 := hh_eq 0 (by decide) hz
        have h1 := hh_eq 1 (by decide) hz
        have h2 := hh_eq 2 (by decide) hz
        have h3 := hh_eq 3 (by decide) hz
        have hcar := hf.2 z hz.2
        have hzne := hz_ne_zero z hz.1
        simp only [φ] at h0 h1 h2 h3 ⊢
        rw [← h0, ← h1, ← h2, ← h3]
        simp only [rhs]
        field_simp [hzne]
        linear_combination hcar
  obtain ⟨H, hH_anal, hH_eq⟩ := hH_exists
  -- Compose `H` with the explicit local analytic inverse `ψ` of `φ i` to contradict `hi`.
  have hcont : HasHolomorphicExtensionAt f (toCircle (slot i w)) := by
    rw [← hφ_w₀ i]
    fin_cases i
    · obtain ⟨δ, ψ, hδ, hψ_anal, _, hψ_inv, hψ_ball, hψ_disk⟩ :=
        exists_local_analytic_root (d := 2) (by omega) (σ := 1) (Or.inl rfl) hw₀_norm hε_pos
      refine ⟨Metric.ball (1 * w₀ ^ 2) δ, Metric.isOpen_ball, by simp only [φ, one_mul]; exact Metric.mem_ball_self hδ,
        H ∘ ψ, fun z hz => (hH_anal (ψ z) (hψ_ball z hz)).comp (hψ_anal z hz), ?_⟩
      intro z ⟨hzδ, hzD⟩
      have h1 := hH_eq ⟨hψ_ball z hzδ, hψ_disk z ⟨hzδ, hzD⟩⟩
      have h2 := hψ_inv z hzδ
      simp only [φ, one_mul, Function.comp_apply] at h1 h2 ⊢
      rw [← h1, h2]
    · exact ⟨Metric.ball w₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε_pos, H, hH_anal, hH_eq⟩
    · refine ⟨Metric.ball (-w₀) ε, Metric.isOpen_ball, Metric.mem_ball_self hε_pos,
        fun z => H (-z), ?_, ?_⟩
      · intro z hz
        have hnz : -z ∈ Metric.ball w₀ ε := by
          rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
          have hneg : -z - w₀ = -(z - -w₀) := by ring
          rwa [hneg, norm_neg]
        exact (hH_anal (-z) hnz).comp analyticAt_id.neg
      · intro z ⟨hzε, hzD⟩
        have hnz : -z ∈ Metric.ball w₀ ε := by
          rw [Metric.mem_ball, dist_eq_norm] at hzε ⊢
          have hneg : -z - w₀ = -(z - -w₀) := by ring
          rwa [hneg, norm_neg]
        have hnzD : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hzD
        have h1 := hH_eq ⟨hnz, hnzD⟩
        simpa [φ] using h1
    · obtain ⟨δ, ψ, hδ, hψ_anal, _, hψ_inv, hψ_ball, hψ_disk⟩ :=
        exists_local_analytic_root (d := 3) (by omega) (σ := 1) (Or.inl rfl) hw₀_norm hε_pos
      refine ⟨Metric.ball (1 * w₀ ^ 3) δ, Metric.isOpen_ball, by simp only [φ, one_mul]; exact Metric.mem_ball_self hδ,
        H ∘ ψ, fun z hz => (hH_anal (ψ z) (hψ_ball z hz)).comp (hψ_anal z hz), ?_⟩
      intro z ⟨hzδ, hzD⟩
      have h1 := hH_eq ⟨hψ_ball z hzδ, hψ_disk z ⟨hzδ, hzD⟩⟩
      have h2 := hψ_inv z hzδ
      simp only [φ, one_mul, Function.comp_apply] at h1 h2 ⊢
      rw [← h1, h2]
    · obtain ⟨δ, ψ, hδ, hψ_anal, _, hψ_inv, hψ_ball, hψ_disk⟩ :=
        exists_local_analytic_root (d := 3) (by omega) (σ := -1) (Or.inr rfl) hw₀_norm hε_pos
      refine ⟨Metric.ball ((-1) * w₀ ^ 3) δ, Metric.isOpen_ball,
        by simp only [φ, neg_one_mul]; exact Metric.mem_ball_self hδ,
        H ∘ ψ, fun z hz => (hH_anal (ψ z) (hψ_ball z hz)).comp (hψ_anal z hz), ?_⟩
      intro z ⟨hzδ, hzD⟩
      have h1 := hH_eq ⟨hψ_ball z hzδ, hψ_disk z ⟨hzδ, hzD⟩⟩
      have h2 := hψ_inv z hzδ
      simp only [φ, neg_one_mul, Function.comp_apply] at h1 h2 ⊢
      rw [← h1, h2]
  exact hi hcont

/-! ## Global analytic gluing when `singularAngles f = ∅` and summable Taylor coefficients -/

/-- Radial contraction lemma: if `‖ζ‖ = 1` and `‖w‖ ≥ 1`, then `w / ‖w‖` is at least
as close to `ζ` as `w` is. -/
theorem norm_radial_proj_sub_le {w ζ : ℂ} (hζ : ‖ζ‖ = 1) (hw : 1 ≤ ‖w‖) :
    ‖w / (‖w‖ : ℂ) - ζ‖ ≤ ‖w - ζ‖ := by
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  -- Work with squared norms: `‖w/‖w‖ - ζ‖² * ‖w‖ = ‖w - ζ‖² - (‖w‖ - 1)²`.
  suffices hsq : ‖w / (‖w‖ : ℂ) - ζ‖ ^ 2 ≤ ‖w - ζ‖ ^ 2 by
    nlinarith [norm_nonneg (w / (‖w‖ : ℂ) - ζ), norm_nonneg (w - ζ)]
  have h1 : ‖w / (‖w‖ : ℂ) - ζ‖ ^ 2 = 2 - 2 * (w * conj ζ).re / ‖w‖ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    have hnorm1 : Complex.normSq (w / (‖w‖ : ℂ)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
        div_self hw_pos.ne', one_pow]
    have hnorm2 : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ, one_pow]
    have hre : ((w / (‖w‖ : ℂ)) * conj ζ).re = (w * conj ζ).re / ‖w‖ := by
      rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    rw [hnorm1, hnorm2, hre]; ring
  have h2 : ‖w - ζ‖ ^ 2 = ‖w‖ ^ 2 - 2 * (w * conj ζ).re + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hζ, one_pow]
    ring
  have hid : ‖w / (‖w‖ : ℂ) - ζ‖ ^ 2 * ‖w‖ = ‖w - ζ‖ ^ 2 - (‖w‖ - 1) ^ 2 := by
    rw [h1, h2]; field_simp [hw_pos.ne']; ring
  have hle : ‖w / (‖w‖ : ℂ) - ζ‖ ^ 2 * ‖w‖ ≤ ‖w - ζ‖ ^ 2 := by
    rw [hid]; nlinarith
  have hle2 : ‖w / (‖w‖ : ℂ) - ζ‖ ^ 2 * 1 ≤ ‖w / (‖w‖ : ℂ) - ζ‖ ^ 2 * ‖w‖ :=
    mul_le_mul_of_nonneg_left hw (sq_nonneg _)
  linarith

/-- Any two overlapping balls centered on the unit circle meet the open unit disk `𝔻`. -/
theorem exists_mem_ball_inter_ball_disk {ζ₁ ζ₂ : ℂ} {r₁ r₂ : ℝ}
    (hζ₁ : ‖ζ₁‖ = 1) (hζ₂ : ‖ζ₂‖ = 1)
    (hne : (Metric.ball ζ₁ r₁ ∩ Metric.ball ζ₂ r₂).Nonempty) :
    (Metric.ball ζ₁ r₁ ∩ Metric.ball ζ₂ r₂ ∩ Metric.ball 0 1).Nonempty := by
  obtain ⟨w, hw1, hw2⟩ := hne
  by_cases hwD : ‖w‖ < 1
  · exact ⟨w, ⟨hw1, hw2⟩, by simpa [Metric.mem_ball] using hwD⟩
  · push Not at hwD
    let u := w / (‖w‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      have hw_pos : 0 < ‖w‖ := by linarith
      simp [u, Complex.norm_real, div_self hw_pos.ne']
    have hu1 : u ∈ Metric.ball ζ₁ r₁ := by
      rw [Metric.mem_ball, dist_eq_norm] at hw1 ⊢
      exact (norm_radial_proj_sub_le hζ₁ hwD).trans_lt hw1
    have hu2 : u ∈ Metric.ball ζ₂ r₂ := by
      rw [Metric.mem_ball, dist_eq_norm] at hw2 ⊢
      exact (norm_radial_proj_sub_le hζ₂ hwD).trans_lt hw2
    have hopen : IsOpen (Metric.ball ζ₁ r₁ ∩ Metric.ball ζ₂ r₂) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u ⟨hu1, hu2⟩
    let ε : ℝ := min (δ / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    let p : ℂ := ((1 - ε : ℝ) : ℂ) * u
    refine ⟨p, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hp : p - u = ((-ε : ℝ) : ℂ) * u := by simp only [p]; push_cast; ring
      rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos,
        hu_norm, mul_one]
      have : ε ≤ δ / 2 := min_le_left _ _
      linarith
    · rw [Metric.mem_ball, dist_zero_right]
      have h1ε : 0 ≤ 1 - ε := by have : ε ≤ 1 / 2 := min_le_right _ _; linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1ε, hu_norm, mul_one]
      linarith

/-- If `singularAngles f = ∅`, then `f` extends to an analytic function `F` on `ball 0 R`
for some `R > 1`. -/
theorem exists_analytic_extension_ball_gt_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hempty : singularAngles f = ∅) :
    ∃ (R : ℝ) (F : ℂ → ℂ), 1 < R ∧ AnalyticOnNhd ℂ F (Metric.ball 0 R) ∧
      EqOn f F (Metric.ball 0 1) := by
  classical
  -- For every `ζ ∈ sphere 0 1`, pick an open ball `ball ζ (r ζ)` and analytic `g ζ` extending `f`.
  have hlocal : ∀ ζ : Metric.sphere (0 : ℂ) 1, ∃ (r : ℝ) (g : ℂ → ℂ),
      0 < r ∧ AnalyticOnNhd ℂ g (Metric.ball ζ.1 r) ∧
      EqOn f g (Metric.ball ζ.1 r ∩ Metric.ball 0 1) := by
    intro ⟨ζ, hζ⟩
    have hζ_norm : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere] using hζ
    obtain ⟨t, ht⟩ := toCircle_surj_sphere hζ_norm
    have hnot : t ∉ singularAngles f := by rw [hempty]; simp
    simp only [singularAngles, Set.mem_ofPred_eq, not_not, ht] at hnot
    obtain ⟨U, hUopen, hζU, g, hg, heq⟩ := hnot
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen ζ hζU
    exact ⟨r, g, hr, hg.mono hball, heq.mono (Set.inter_subset_inter_left _ hball)⟩
  choose r g hr_pos hg_anal hg_eq using hlocal
  -- Pairwise compatibility of any two local extensions `g ζ₁` and `g ζ₂`.
  have hcompat : ∀ (ζ₁ ζ₂ : Metric.sphere (0 : ℂ) 1),
      EqOn (g ζ₁) (g ζ₂) (Metric.ball ζ₁.1 (r ζ₁) ∩ Metric.ball ζ₂.1 (r ζ₂)) := by
    intro ζ₁ ζ₂
    by_cases hne : (Metric.ball ζ₁.1 (r ζ₁) ∩ Metric.ball ζ₂.1 (r ζ₂)).Nonempty
    · have hζ₁ : ‖ζ₁.1‖ = 1 := by have h := ζ₁.2; simp only [Metric.mem_sphere, dist_zero_right] at h; exact h
      have hζ₂ : ‖ζ₂.1‖ = 1 := by have h := ζ₂.2; simp only [Metric.mem_sphere, dist_zero_right] at h; exact h
      obtain ⟨p, ⟨hp1, hp2⟩, hpD⟩ := exists_mem_ball_inter_ball_disk hζ₁ hζ₂ hne
      have hconv : Convex ℝ (Metric.ball ζ₁.1 (r ζ₁) ∩ Metric.ball ζ₂.1 (r ζ₂)) :=
        (convex_ball ζ₁.1 (r ζ₁)).inter (convex_ball ζ₂.1 (r ζ₂))
      have hev : g ζ₁ =ᶠ[𝓝 p] g ζ₂ := by
        have hopen : IsOpen (Metric.ball ζ₁.1 (r ζ₁) ∩ Metric.ball ζ₂.1 (r ζ₂) ∩ Metric.ball 0 1) :=
          (Metric.isOpen_ball.inter Metric.isOpen_ball).inter Metric.isOpen_ball
        refine Filter.eventually_of_mem (hopen.mem_nhds ⟨⟨hp1, hp2⟩, hpD⟩) fun z hz => ?_
        rw [← hg_eq ζ₁ ⟨hz.1.1, hz.2⟩, ← hg_eq ζ₂ ⟨hz.1.2, hz.2⟩]
      exact (hg_anal ζ₁ |>.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
        (hg_anal ζ₂ |>.mono Set.inter_subset_right) hconv.isPreconnected ⟨hp1, hp2⟩ hev
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.eqOn_empty _ _
  -- Cover the compact unit sphere by finitely many balls.
  have hsphere_cov : Metric.sphere (0 : ℂ) 1 ⊆
      ⋃ ζ : Metric.sphere (0 : ℂ) 1, Metric.ball ζ.1 (r ζ) := fun ζ hζ =>
    Set.mem_iUnion.mpr ⟨⟨ζ, hζ⟩, Metric.mem_ball_self (hr_pos ⟨ζ, hζ⟩)⟩
  obtain ⟨S, hScov⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover
    (fun ζ : Metric.sphere (0 : ℂ) 1 => Metric.ball ζ.1 (r ζ))
    (fun _ => Metric.isOpen_ball) hsphere_cov
  let V : Set ℂ := Metric.ball 0 1 ∪ ⋃ ζ ∈ S, Metric.ball ζ.1 (r ζ)
  have hV_open : IsOpen V :=
    Metric.isOpen_ball.union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hclosed_sub : Metric.closedBall (0 : ℂ) 1 ⊆ V := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact Or.inl (by simpa [Metric.mem_ball] using hlt)
    · exact Or.inr (hScov (by simpa [Metric.mem_sphere] using heq))
  -- Find `R > 1` such that `ball 0 R ⊆ V` by compactness of `closedBall 0 1`.
  have hR_exists : ∃ R : ℝ, 1 < R ∧ Metric.ball (0 : ℂ) R ⊆ V := by
    by_cases hVc : Vᶜ.Nonempty
    · have hcont : Continuous (fun z : ℂ => ‖z‖) := continuous_norm
      -- Actually cover `closedBall 0 1` by finitely many balls `ball z (δ z)` inside `V`!
      have hdist_pos : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∃ δ > 0, Metric.ball z δ ⊆ V :=
        fun z hz => Metric.isOpen_iff.mp hV_open z (hclosed_sub hz)
      choose δ hδ_pos hδ_sub using hdist_pos
      have hcov_cl : Metric.closedBall (0 : ℂ) 1 ⊆
          ⋃ z : {z // z ∈ Metric.closedBall (0 : ℂ) 1}, Metric.ball z.1 (δ z.1 z.2 / 2) :=
        fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (by linarith [hδ_pos z hz])⟩
      obtain ⟨T, hTcov⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_finite_subcover
        (fun z : {z // z ∈ Metric.closedBall (0 : ℂ) 1} => Metric.ball z.1 (δ z.1 z.2 / 2))
        (fun _ => Metric.isOpen_ball) hcov_cl
      have hTne : T.Nonempty := by
        have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self (by norm_num)
        have := hTcov h0
        simp only [Set.mem_iUnion] at this
        obtain ⟨z, hzT, _⟩ := this
        exact ⟨z, hzT⟩
      let η := T.inf' hTne (fun z => δ z.1 z.2 / 2)
      have hη_pos : 0 < η := by
        rw [Finset.lt_inf'_iff]; intro z _; linarith [hδ_pos z.1 z.2]
      refine ⟨1 + η, by linarith, fun w hw => ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hw
      by_cases hw1 : ‖w‖ ≤ 1
      · exact hclosed_sub (by simpa [Metric.mem_closedBall] using hw1)
      · push Not at hw1
        let u := w / (‖w‖ : ℂ)
        have hu_cl : u ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), div_self (by linarith)]
        have hu_T := hTcov hu_cl
        simp only [Set.mem_iUnion] at hu_T
        obtain ⟨z, hzT, huz⟩ := hu_T
        have hwu : dist w u < η := by
          rw [dist_eq_norm]
          have hsub : w - u = (((‖w‖ - 1 : ℝ) : ℂ)) * u := by
            have hwne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
            simp only [u]; push_cast; field_simp [hwne]
          have hu_norm : ‖u‖ = 1 := by
            have hwpos : 0 < ‖w‖ := by linarith
            simp [u, Complex.norm_real, div_self hwpos.ne']
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
          linarith
        have hη_le : η ≤ δ z.1 z.2 / 2 := Finset.inf'_le (fun z => δ z.1 z.2 / 2) hzT
        have hwz : w ∈ Metric.ball z.1 (δ z.1 z.2) := by
          rw [Metric.mem_ball] at huz ⊢
          have htri := dist_triangle w u z.1
          linarith
        exact hδ_sub z.1 z.2 hwz
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hVc
      exact ⟨2, by norm_num, by rw [hVc]; exact Set.subset_univ _⟩
  obtain ⟨R, hR1, hRsub⟩ := hR_exists
  -- Glue `f` and `g ζ` (`ζ ∈ S`) into a global analytic function `F` on `V`.
  let F (z : ℂ) : ℂ :=
    if z ∈ Metric.ball (0 : ℂ) 1 then f z
    else if h : ∃ ζ ∈ S, z ∈ Metric.ball ζ.1 (r ζ) then g (Classical.choose h) z
    else 0
  have hF_eq_f : EqOn f F (Metric.ball 0 1) := fun z hz => by dsimp only [F]; rw [if_pos hz]
  have hF_eq_g : ∀ ζ ∈ S, EqOn (g ζ) F (Metric.ball ζ.1 (r ζ)) := by
    intro ζ hζS z hz
    simp only [F]
    split_ifs with hzD hex
    · exact (hg_eq ζ ⟨hz, hzD⟩).symm
    · exact hcompat ζ (Classical.choose hex) ⟨hz, (Classical.choose_spec hex).2⟩
    · exact absurd ⟨ζ, hζS, hz⟩ hex
  have hF_anal : AnalyticOnNhd ℂ F V := by
    intro z hz
    rcases hz with hzD | hzU
    · exact (hf z hzD).congr (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzD) hF_eq_f)
    · simp only [Set.mem_iUnion] at hzU
      obtain ⟨ζ, hζS, hzζ⟩ := hzU
      exact (hg_anal ζ z hzζ).congr
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzζ) (hF_eq_g ζ hζS))
  exact ⟨R, F, hR1, hF_anal.mono hRsub, hF_eq_f⟩

/-- Uniqueness of power-series coefficients: if `∑' m, c m * z ^ m = 0` on `ball 0 1`
with `Summable (fun m => ‖c m‖)`, then `c m = 0` for all `m`. -/
theorem coeff_eq_zero_of_hasSum_zero {c : ℕ → ℂ} (hsumm : Summable (fun m => ‖c m‖))
    (hzero : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m => c m * z ^ m) 0) :
    ∀ m : ℕ, c m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h k ih =>
    -- Shift index by `k`: for every `0 < ‖z‖ < 1`, `∑' j, c (k + j) * z ^ j = 0`.
    have hshift : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        HasSum (fun j : ℕ => c (k + j) * z ^ j) 0 := by
      intro z hz hzne
      have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hzne
      have hsum_k : HasSum (fun j : ℕ => c (k + j) * z ^ (k + j)) 0 := by
        have hfull := hzero z hz
        have h0 : ∑ m ∈ Finset.range k, c m * z ^ m = 0 :=
          Finset.sum_eq_zero fun m hm => by rw [ih m (Finset.mem_range.mp hm), zero_mul]
        have h1 : HasSum (fun j : ℕ => c (j + k) * z ^ (j + k)) (0 - ∑ m ∈ Finset.range k, c m * z ^ m) :=
          (hasSum_nat_add_iff' k).mpr hfull
        rw [h0, sub_zero] at h1
        exact h1.congr_fun fun j => by rw [add_comm]
      have hmul : HasSum (fun j : ℕ => (z ^ k)⁻¹ * (c (k + j) * z ^ (k + j))) ((z ^ k)⁻¹ * 0) :=
        hsum_k.mul_left (z ^ k)⁻¹
      rw [mul_zero] at hmul
      refine hmul.congr_fun fun j => ?_
      rw [pow_add]
      field_simp [hzk_ne]
    -- Compare at `z = (1 / (N + 2) : ℂ)` as `N → ∞`: tail norm is `≤ ‖z‖ * ∑' j, ‖c (k + j + 1)‖ → 0`!
    have htail_summ : Summable (fun j : ℕ => ‖c (k + (j + 1))‖) :=
      hsumm.comp_injective (fun a b (h : k + (a + 1) = k + (b + 1)) => by omega)
    let S : ℝ := ∑' j : ℕ, ‖c (k + (j + 1))‖
    have hbound : ∀ r : ℝ, 0 < r → r < 1 → ‖c k‖ ≤ r * S := by
      intro r hr0 hr1
      let z : ℂ := (r : ℂ)
      have hzD : z ∈ Metric.ball (0 : ℂ) 1 := by
        simp [z, Metric.mem_ball, Real.norm_of_nonneg hr0.le, hr1]
      have hzne : z ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      have hsum := hshift z hzD hzne
      have hsum_tail : HasSum (fun j : ℕ => c (k + (j + 1)) * z ^ (j + 1)) (-c k) := by
        have h1 := (hasSum_nat_add_iff' 1).mpr hsum
        simpa [Finset.sum_range_one] using h1
      have hnorm_le : ‖-c k‖ ≤ ∑' j : ℕ, ‖c (k + (j + 1)) * z ^ (j + 1)‖ := by
        have hs1 : Summable (fun j : ℕ => ‖c (k + (j + 1)) * z ^ (j + 1)‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (htail_summ.mul_left r)
          rw [norm_mul, norm_pow]
          have hz_norm : ‖z‖ = r := by simp [z, Real.norm_of_nonneg hr0.le]
          rw [hz_norm, pow_succ', mul_comm]
          have hrpow : r ^ j ≤ 1 := pow_le_one₀ hr0.le hr1.le
          nlinarith [norm_nonneg (c (k + (j + 1))), mul_nonneg hr0.le (norm_nonneg (c (k + (j + 1))))]
        rw [← hsum_tail.tsum_eq]
        exact norm_tsum_le_tsum_norm hs1
      rw [norm_neg] at hnorm_le
      refine hnorm_le.trans ?_
      have hle_term : ∀ j : ℕ, ‖c (k + (j + 1)) * z ^ (j + 1)‖ ≤ r * ‖c (k + (j + 1))‖ := fun j => by
        rw [norm_mul, norm_pow]
        have hz_norm : ‖z‖ = r := by simp [z, Real.norm_of_nonneg hr0.le]
        rw [hz_norm, pow_succ']
        have hrpow : r ^ j ≤ 1 := pow_le_one₀ hr0.le hr1.le
        nlinarith [norm_nonneg (c (k + (j + 1))), mul_nonneg hr0.le (norm_nonneg (c (k + (j + 1))))]
      have hs1 : Summable (fun j : ℕ => ‖c (k + (j + 1)) * z ^ (j + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term (htail_summ.mul_left r)
      have := Summable.tsum_le_tsum hle_term hs1 (htail_summ.mul_left r)
      rwa [tsum_mul_left] at this
    by_contra hne
    have hpos : 0 < ‖c k‖ := norm_pos_iff.mpr hne
    have hS_nonneg : 0 ≤ S := tsum_nonneg (fun _ => norm_nonneg _)
    let r : ℝ := min (1 / 2) (‖c k‖ / (2 * (S + 1)))
    have hr0 : 0 < r := lt_min (by norm_num) (div_pos hpos (by linarith))
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hle := hbound r hr0 hr1
    have hr_le : r ≤ ‖c k‖ / (2 * (S + 1)) := min_le_right _ _
    have : r * S ≤ ‖c k‖ / 2 := by
      calc r * S ≤ (‖c k‖ / (2 * (S + 1))) * S := mul_le_mul_of_nonneg_right hr_le hS_nonneg
        _ = (‖c k‖ / 2) * (S / (S + 1)) := by
          have hS1 : (S + 1 : ℝ) ≠ 0 := by linarith
          field_simp
        _ ≤ (‖c k‖ / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) (by linarith)
        _ = ‖c k‖ / 2 := mul_one _
    linarith

/-- If `f` is a Cartier solution for `n` with empty boundary singular set,
then `f` has absolutely summable Taylor coefficients obeying the exact
shortcut-preimage recurrence. -/
theorem exists_summable_cartier_coeffs {f : ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (hf : IsCartierSolution f n) (hempty : singularAngles f = ∅) :
    ∃ a : ℕ → ℂ, Summable (fun m => ‖a m‖) ∧
      ∀ r : ℕ, 0 < r →
        a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0) =
          (if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0) := by
  obtain ⟨R, F, hR1, hF_anal, hFeq⟩ := exists_analytic_extension_ball_gt_one hf.1 hempty
  let R' : ℝ≥0 := ⟨(1 + R) / 2, by linarith⟩
  have hR'_gt1 : (1 : ℝ) < (R' : ℝ) := by change (1 : ℝ) < (1 + R) / 2; linarith
  have hR'_ltR : (R' : ℝ) < R := by change (1 + R) / 2 < R; linarith
  have hR'_pos : (0 : ℝ≥0) < R' := by exact_mod_cast (by linarith : (0 : ℝ) < (R' : ℝ))
  have hF_diff : DifferentiableOn ℂ F (Metric.closedBall 0 (R' : ℝ)) := by
    have hsub : Metric.closedBall (0 : ℂ) (R' : ℝ) ⊆ Metric.ball 0 R :=
      Metric.closedBall_subset_ball hR'_ltR
    exact (hF_anal.mono hsub).differentiableOn
  have hp : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 R') 0 R' :=
    hF_diff.hasFPowerSeriesOnBall hR'_pos
  let p := cauchyPowerSeries F 0 R'
  let a (m : ℕ) : ℂ := p m (fun _ => 1)
  have hrad : (1 : ℝ≥0∞) < p.radius := by
    have hle : (R' : ℝ≥0∞) ≤ p.radius := hp.r_le
    have h1 : (1 : ℝ≥0∞) < (R' : ℝ≥0∞) := by
      exact_mod_cast (show (1 : ℝ≥0) < R' from by exact_mod_cast hR'_gt1)
    exact lt_of_lt_of_le h1 hle
  have hsumm_p : Summable (fun m : ℕ => ‖p m‖ * (1 : ℝ) ^ m) :=
    p.summable_norm_mul_pow (r := 1) (by simpa using hrad)
  have hsumm_a : Summable (fun m : ℕ => ‖a m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hsumm_p
    calc ‖a m‖ ≤ ‖p m‖ * ∏ _ : Fin m, ‖(1 : ℂ)‖ := (p m).le_opNorm _
      _ = ‖p m‖ * (1 : ℝ) ^ m := by simp
  have hhasSum_f : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ => a m * z ^ m) (f z) := by
    intro z hz
    have hzR' : z ∈ Metric.eball (0 : ℂ) R' := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hz
      have h1 : ENNReal.ofReal ‖z‖ < ENNReal.ofReal (R' : ℝ) :=
        ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (lt_trans hz hR'_gt1)
      simpa using h1
    have h1 := hp.hasSum (by simpa using hzR')
    rw [zero_add, ← hFeq hz] at h1
    refine h1.congr_fun fun m => ?_
    have hsmul : (fun _ : Fin m => z) = fun _ : Fin m => z • (1 : ℂ) := by ext; simp
    rw [hsmul, ContinuousMultilinearMap.map_smul_univ]
    simp only [a, p, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  refine ⟨a, hsumm_a, ?_⟩
  -- Define the combined coefficient sequence `c m` at `w ^ m` in `2 f(w²) - f(w) - f(-w) - w(f(w³)-f(-w³)) - 2(w^{2n}-w²)`.
  let d (r : ℕ) : ℂ :=
    if r = 0 then 0
    else a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0) -
      ((if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))
  let c (m : ℕ) : ℂ := if Even m then 2 * d (m / 2) else 0
  have hsumm_d : Summable (fun r : ℕ => ‖d r‖) := by
    have h1 : Summable (fun r : ℕ => ‖a (2 * r)‖) :=
      hsumm_a.comp_injective (fun x y h => by omega)
    have h2 : Summable (fun r : ℕ => ‖if r % 3 = 2 then a ((2 * r - 1) / 3) else 0‖) := by
      -- Map `r` with `r % 3 = 2` injectively to `(2*r - 1)/3`!
      have h2' : Summable (fun k : ℕ => ‖a (2 * k + 1)‖) :=
        hsumm_a.comp_injective (fun x y h => by omega)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
        (by
          have : Summable (fun r : ℕ => if r % 3 = 2 then ‖a ((2 * r - 1) / 3)‖ else 0) := by
            have hind : (fun r : ℕ => if r % 3 = 2 then ‖a ((2 * r - 1) / 3)‖ else 0) =
                Set.indicator {r : ℕ | r % 3 = 2} (fun r => ‖a ((2 * r - 1) / 3)‖) := by
              ext r; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
            rw [hind, ← summable_subtype_iff_indicator]
            have hinj : Function.Injective (fun x : {r : ℕ | r % 3 = 2} => (2 * x.1 - 1) / 3) := by
              rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
              simp only [Set.mem_ofPred_eq] at hr₁ hr₂
              dsimp only at heq
              apply Subtype.ext; dsimp only; omega
            exact hsumm_a.comp_injective hinj
          exact this)
      split_ifs <;> simp
    have h3 : Summable (fun r : ℕ => ‖(if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0)‖) :=
      summable_of_ne_finset_zero (s := {n, 1}) fun r hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [hr.1, hr.2]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
      (((hsumm_a.add h1).add h2).add h3)
    dsimp only [d]
    by_cases hr0 : r = 0
    · rw [if_pos hr0, norm_zero]; positivity
    · rw [if_neg hr0]
      have htri1 := norm_sub_le (a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0))
        ((if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))
      have htri2 := norm_sub_le (a r - a (2 * r)) (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0)
      have htri3 := norm_sub_le (a r) (a (2 * r))
      linarith
  have hsumm_c : Summable (fun m : ℕ => ‖c m‖) := by
    have h2d : Summable (fun m : ℕ => if Even m then 2 * ‖d (m / 2)‖ else 0) := by
      have hind : (fun m : ℕ => if Even m then 2 * ‖d (m / 2)‖ else 0) =
          Set.indicator {m : ℕ | Even m} (fun m => 2 * ‖d (m / 2)‖) := by
        ext m; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [hind, ← summable_subtype_iff_indicator]
      have hinj : Function.Injective (fun x : {m : ℕ | Even m} => x.1 / 2) := by
        rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
        rcases hm₁ with ⟨k₁, rfl⟩; rcases hm₂ with ⟨k₂, rfl⟩
        dsimp only at heq
        apply Subtype.ext; dsimp only; omega
      exact (hsumm_d.mul_left 2).comp_injective hinj
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) h2d
    simp only [c]
    split_ifs <;> simp
  -- Show `HasSum (fun m => c m * w ^ m) 0` for every `w ∈ ball 0 1`!
  have hc_zero : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ => c m * w ^ m) 0 := by
    intro w hw
    have hw_norm : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
    have hw2D : w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, norm_pow]; nlinarith [norm_nonneg w]
    have hnwD : -w ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hw
    have hw3D : w ^ 3 ∈ Metric.ball (0 : ℂ) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, norm_pow]
      have h1 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      have h2 : ‖w‖ ^ 3 = ‖w‖ ^ 2 * ‖w‖ := by ring
      rw [h2]; nlinarith [norm_nonneg w]
    have hnw3D : -(w ^ 3) ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hw3D
    -- Each of the 4 pieces as a `HasSum` over `r : ℕ` (with `w ^ (2 * r)`):
    have hS1 : HasSum (fun r : ℕ => (2 * a r) * w ^ (2 * r)) (2 * f (w ^ 2)) := by
      have h := (hhasSum_f (w ^ 2) hw2D).mul_left 2
      refine h.congr_fun fun r => by rw [← pow_mul]; ring
    have hS2 : HasSum (fun r : ℕ => (2 * a (2 * r)) * w ^ (2 * r)) (f w + f (-w)) := by
      have hadd := (hhasSum_f w hw).add (hhasSum_f (-w) hnwD)
      have hre : HasSum (fun m : ℕ => (if Even m then 2 * a m * w ^ m else 0)) (f w + f (-w)) := by
        refine hadd.congr_fun fun m => ?_
        by_cases hm : Even m
        · rw [if_pos hm, hm.neg_pow]; ring
        · have ho : Odd m := Nat.not_even_iff_odd.mp hm
          rw [if_neg hm, ho.neg_pow]; ring
      -- Reindex even `m = 2 * r` via `HasSum.comp_injective` / `Equiv` on `{m | Even m}`!
      have hinj2 : Function.Injective (fun r : ℕ => 2 * r) := fun x y h => by dsimp only at h; omega
      have hcomp : HasSum ((fun m => if Even m then 2 * a m * w ^ m else 0) ∘ (fun r : ℕ => 2 * r))
          (f w + f (-w)) :=
        (hinj2.hasSum_iff fun m hm => by
          have hnot : ¬ Even m := fun ⟨k, hk⟩ => hm ⟨k, by dsimp only; omega⟩
          simp [hnot]).mpr hre
      exact hcomp.congr_fun fun r => by simp
    have hS3 : HasSum (fun r : ℕ => (if r % 3 = 2 then 2 * a ((2 * r - 1) / 3) else 0) * w ^ (2 * r))
        (w * (f (w ^ 3) - f (-(w ^ 3)))) := by
      have hsub := ((hhasSum_f (w ^ 3) hw3D).sub (hhasSum_f (-(w ^ 3)) hnw3D)).mul_left w
      have hre : HasSum (fun m : ℕ => if Odd m then 2 * a m * w ^ (3 * m + 1) else 0)
          (w * (f (w ^ 3) - f (-(w ^ 3)))) := by
        refine hsub.congr_fun fun m => ?_
        by_cases hm : Odd m
        · rw [if_pos hm, hm.neg_pow, ← pow_mul, mul_comm 3 m, pow_succ]
          ring
        · have he : Even m := Nat.not_odd_iff_even.mp hm
          rw [if_neg hm, he.neg_pow]; ring
      -- Reindex odd `m = 2*k + 1` to `r = 3*k + 2` (so `3*m + 1 = 6*k + 4 = 2*r`)!
      have hcomp1 : HasSum (fun k : ℕ => 2 * a (2 * k + 1) * w ^ (2 * (3 * k + 2)))
          (w * (f (w ^ 3) - f (-(w ^ 3)))) := by
        have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun x y h => by dsimp only at h; omega
        have h' := (hinj.hasSum_iff (f := fun m => if Odd m then 2 * a m * w ^ (3 * m + 1) else 0)
          (fun m hm => by
            have hnot : ¬ Odd m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
            simp [hnot])).mpr hre
        refine h'.congr_fun fun k => ?_
        have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        simp only [Function.comp_apply, if_pos hodd]
        congr 2; ring
      have hinj2 : Function.Injective (fun k : ℕ => 3 * k + 2) := fun x y h => by dsimp only at h; omega
      have hcomp2 := (hinj2.hasSum_iff
        (f := fun r : ℕ => (if r % 3 = 2 then 2 * a ((2 * r - 1) / 3) else 0) * w ^ (2 * r))
        (fun r hr => by
          have hnot : r % 3 ≠ 2 := fun h2 => hr ⟨r / 3, by dsimp only; omega⟩
          simp [hnot])).mp (hcomp1.congr_fun fun k => by
            have hmod : (3 * k + 2) % 3 = 2 := by omega
            have hdiv : (2 * (3 * k + 2) - 1) / 3 = 2 * k + 1 := by omega
            simp [Function.comp_apply, hmod, hdiv])
      exact hcomp2
    have hS4 : HasSum (fun r : ℕ => (2 * ((if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))) * w ^ (2 * r))
        (2 * ((w ^ 2) ^ n - w ^ 2)) := by
      have hfin : HasSum (fun r : ℕ => (2 * ((if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))) * w ^ (2 * r))
          (∑ r ∈ ({n, 1} : Finset ℕ), (2 * ((if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))) * w ^ (2 * r)) :=
        hasSum_sum_of_ne_finset_zero fun r hr => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [hr.1, hr.2]
      have hsum_eq : (∑ r ∈ ({n, 1} : Finset ℕ),
          (2 * ((if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0))) * w ^ (2 * r)) =
          2 * ((w ^ 2) ^ n - w ^ 2) := by
        by_cases hn1 : n = 1
        · subst hn1; simp
        · rw [Finset.sum_pair hn1]
          simp [hn1, Ne.symm hn1, pow_mul]
          ring
      rwa [hsum_eq] at hfin
    -- Combine `hS1 - hS2 - hS3 - hS4 = 0`!
    have hScomb := (((hS1.sub hS2).sub hS3).sub hS4)
    have hval0 : 2 * f (w ^ 2) - (f w + f (-w)) - w * (f (w ^ 3) - f (-(w ^ 3))) -
        2 * ((w ^ 2) ^ n - w ^ 2) = 0 := by
      have := hf.2 w hw
      linear_combination this
    rw [hval0] at hScomb
    have hSd : HasSum (fun r : ℕ => (2 * d r) * w ^ (2 * r)) 0 := by
      refine hScomb.congr_fun fun r => ?_
      by_cases hr0 : r = 0
      · subst hr0; simp [d, hn.ne]
      · simp only [d, if_neg hr0]
        split_ifs <;> ring
    have hinj : Function.Injective (fun r : ℕ => 2 * r) := fun x y h => by dsimp only at h; omega
    exact (hinj.hasSum_iff (f := fun m => c m * w ^ m) (fun m hm => by
      have hnot : ¬ Even m := fun ⟨k, hk⟩ => hm ⟨k, by dsimp only; omega⟩
      simp [c, hnot])).mp (hSd.congr_fun fun r => by
        simp [c])
  have hc_all := coeff_eq_zero_of_hasSum_zero hsumm_c hc_zero
  intro r hr
  have h2r := hc_all (2 * r)
  simp only [c, if_pos (even_two_mul r), Nat.mul_div_cancel_left r (by omega : 0 < 2)] at h2r
  have hd0 : d r = 0 := (mul_eq_zero.mp h2r).resolve_left (by norm_num)
  simp only [d, if_neg hr.ne'] at hd0
  exact sub_eq_zero.mp hd0

/-! ## Connected-component telescoping and polynomial witness -/

/-- If `a` is absolutely summable and obeys the shortcut-preimage recurrence for `n > 0`,
then `n` reaches `1` under `shortcutStep`. -/
theorem shortcut_reachesOne_of_summable_cartier {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ}
    (hsumm : Summable (fun m => ‖a m‖))
    (hrec : ∀ r : ℕ, 0 < r →
      a r - a (2 * r) - (if r % 3 = 2 then a ((2 * r - 1) / 3) else 0) =
        (if r = n then (1 : ℂ) else 0) - (if r = 1 then (1 : ℂ) else 0)) :
    ∃ k : ℕ, shortcutStep^[k] n = 1 := by
  let C : Set ℕ := {m | 0 < m ∧ ∃ i j : ℕ, shortcutStep^[i] m = shortcutStep^[j] n}
  have hnC : n ∈ C := ⟨hn, 0, 0, rfl⟩
  have hC_step : ∀ m : ℕ, 0 < m → (m ∈ C ↔ shortcutStep m ∈ C) := by
    intro m hm
    constructor
    · rintro ⟨_, i, j, hij⟩
      refine ⟨shortcutStep_pos hm, ?_⟩
      cases i with
      | zero =>
        exact ⟨0, j + 1, by simp [Function.iterate_succ_apply', ← hij]⟩
      | succ i =>
        exact ⟨i, j, by simpa [Function.iterate_succ_apply] using hij⟩
    · rintro ⟨_, i, j, hij⟩
      exact ⟨hm, i + 1, j, by simpa [Function.iterate_succ_apply] using hij⟩
  have hsumm_a : Summable a := Summable.of_norm hsumm
  have hsumm_C : Summable (fun r : C => a r.1) := hsumm_a.subtype C
  have hsumm_2 : Summable (fun r : C => a (2 * r.1)) :=
    hsumm_a.comp_injective (fun x y h => Subtype.ext (by omega))
  have hsumm_odd : Summable (fun r : C => if r.1 % 3 = 2 then a ((2 * r.1 - 1) / 3) else 0) := by
    refine Summable.of_norm ?_
    have hsub : Summable (fun x : {r : C // r.1 % 3 = 2} => ‖a ((2 * x.1.1 - 1) / 3)‖) :=
      hsumm.comp_injective (by
        rintro ⟨⟨r₁, _⟩, h1⟩ ⟨⟨r₂, _⟩, h2⟩ heq
        dsimp only at h1 h2 heq
        apply Subtype.ext; apply Subtype.ext; dsimp only; omega)
    have hind : (fun r : C => ‖if r.1 % 3 = 2 then a ((2 * r.1 - 1) / 3) else 0‖) =
        Set.indicator {r : C | r.1 % 3 = 2} (fun r : C => ‖a ((2 * r.1 - 1) / 3)‖) := by
      ext r; simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp
    rw [hind, ← summable_subtype_iff_indicator]
    exact hsub
  -- Partition `C` into even and odd elements:
  -- `r ↦ 2 * r` maps `C` bijectively to `{m ∈ C | Even m}`,
  -- `r ↦ (2 * r - 1) / 3` maps `{r ∈ C | r % 3 = 2}` bijectively to `{m ∈ C | Odd m}`!
  have hsum_even : (∑' r : C, a (2 * r.1)) = ∑' m : C, if Even m.1 then a m.1 else 0 := by
    let f : C → C := fun r => ⟨2 * r.1, (hC_step (2 * r.1) (by have := r.2.1; omega)).mpr (by
      have hsc : shortcutStep (2 * r.1) = r.1 := by
        rw [shortcutStep_of_even (even_two_mul r.1)]; omega
      rw [hsc]; exact r.2)⟩
    have hf_inj : Function.Injective f := fun x y h => Subtype.ext (by
      have := congrArg Subtype.val h; dsimp only [f] at this; omega)
    have hcomp := hf_inj.tsum_eq (f := fun m : C => if Even m.1 then a m.1 else 0) (by
      rintro ⟨m, hm⟩ hsupp
      by_cases he : Even m
      · obtain ⟨k, rfl⟩ := he
        have hkpos : 0 < k := by have := hm.1; omega
        have hkC : k ∈ C := by
          have hsc : shortcutStep (k + k) = k := by
            rw [shortcutStep_of_even ⟨k, rfl⟩]; omega
          rw [← hsc]; exact (hC_step (k + k) (by omega)).mp hm
        exact ⟨⟨k, hkC⟩, Subtype.ext (by dsimp only [f]; omega)⟩
      · simp [Function.mem_support, he] at hsupp)
    rw [← hcomp]
    congr 1; ext r; simp [f]
  have hsum_odd : (∑' r : C, if r.1 % 3 = 2 then a ((2 * r.1 - 1) / 3) else 0) =
      ∑' m : C, if Odd m.1 then a m.1 else 0 := by
    let g : {r : C // r.1 % 3 = 2} → C := fun r =>
      ⟨(2 * r.1.1 - 1) / 3, (hC_step ((2 * r.1.1 - 1) / 3) (by have := r.2; omega)).mpr (by
        have hodd : Odd ((2 * r.1.1 - 1) / 3) := by
          have := r.2; refine ⟨(r.1.1 - 2) / 3, ?_⟩; omega
        have hsc : shortcutStep ((2 * r.1.1 - 1) / 3) = r.1.1 := by
          rw [shortcutStep_of_odd hodd]; have := r.2; omega
        rw [hsc]; exact r.1.2)⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨⟨r₁, _⟩, h1⟩ ⟨⟨r₂, _⟩, h2⟩ heq
      have hv := congrArg Subtype.val heq
      dsimp only [g] at h1 h2 hv
      apply Subtype.ext; apply Subtype.ext; dsimp only; omega
    have h1 := hg_inj.tsum_eq (f := fun m : C => if Odd m.1 then a m.1 else 0) (by
      rintro ⟨m, hm⟩ hsupp
      by_cases ho : Odd m
      · have hrC : shortcutStep m ∈ C := (hC_step m hm.1).mp hm
        have hr_mod : shortcutStep m % 3 = 2 := by
          rw [shortcutStep_of_odd ho]; obtain ⟨k, rfl⟩ := ho; omega
        have hinv : (2 * shortcutStep m - 1) / 3 = m := by
          rw [shortcutStep_of_odd ho]; obtain ⟨k, rfl⟩ := ho; omega
        exact ⟨⟨⟨shortcutStep m, hrC⟩, hr_mod⟩, Subtype.ext (by dsimp only [g]; exact hinv)⟩
      · simp [Function.mem_support, ho] at hsupp)
    have h2 : (∑' r : {r : C // r.1 % 3 = 2}, if Odd (g r).1 then a (g r).1 else 0) =
        ∑' r : C, if r.1 % 3 = 2 then a ((2 * r.1 - 1) / 3) else 0 := by
      have hinj : Function.Injective (Subtype.val : {r : C // r.1 % 3 = 2} → C) := Subtype.val_injective
      have h' := hinj.tsum_eq (f := fun r : C => if r.1 % 3 = 2 then a ((2 * r.1 - 1) / 3) else 0)
        (fun r hr => by
          by_cases h2 : r.1 % 3 = 2
          · exact ⟨⟨r, h2⟩, rfl⟩
          · simp [Function.mem_support, h2] at hr)
      rw [← h']
      congr 1; ext ⟨⟨r, hrC⟩, hr2⟩
      dsimp only at hr2
      have hodd : Odd ((2 * r - 1) / 3) := ⟨(r - 2) / 3, by omega⟩
      simp [g, hr2, hodd]
    rw [← h2, h1]
  have hsum_split : (∑' m : C, a m.1) =
      (∑' m : C, if Even m.1 then a m.1 else 0) + (∑' m : C, if Odd m.1 then a m.1 else 0) := by
    have hse : Summable (fun m : C => if Even m.1 then a m.1 else 0) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hsumm.subtype C))
      split_ifs <;> simp
    have hso : Summable (fun m : C => if Odd m.1 then a m.1 else 0) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hsumm.subtype C))
      split_ifs <;> simp
    rw [← hse.tsum_add hso]
    congr 1; ext m
    by_cases he : Even m.1
    · rw [if_pos he, if_neg (Nat.not_odd_iff_even.mpr he), add_zero]
    · rw [if_neg he, if_pos (Nat.not_even_iff_odd.mp he), zero_add]
  have htsum_zero : (∑' r : C, ((if r.1 = n then (1 : ℂ) else 0) - (if r.1 = 1 then (1 : ℂ) else 0))) = 0 := by
    have heq : (fun r : C => ((if r.1 = n then (1 : ℂ) else 0) - (if r.1 = 1 then (1 : ℂ) else 0))) =
        fun r : C => a r.1 - a (2 * r.1) - (if r.1 % 3 = 2 then a ((2 * r.1 - 1) / 3) else 0) := by
      ext r; exact (hrec r.1 r.2.1).symm
    rw [heq, (hsumm_C.sub hsumm_2).tsum_sub hsumm_odd, hsumm_C.tsum_sub hsumm_2,
      hsum_even, hsum_odd, hsum_split]
    ring
  -- Evaluate the finite RHS sum: if `1 ∉ C`, it equals `1 ≠ 0`, contradiction!
  have h1C : 1 ∈ C := by
    by_contra h1nC
    have hterm : (fun r : C => ((if r.1 = n then (1 : ℂ) else 0) - (if r.1 = 1 then (1 : ℂ) else 0))) =
        fun r : C => if r = ⟨n, hnC⟩ then (1 : ℂ) else 0 := by
      ext ⟨r, hr⟩
      have hr1 : r ≠ 1 := fun h => h1nC (h ▸ hr)
      simp [hr1, Subtype.ext_iff]
    rw [hterm, tsum_ite_eq] at htsum_zero
    exact one_ne_zero htsum_zero
  obtain ⟨_, i, j, hij⟩ := h1C
  -- Every iterate of `1` under `shortcutStep` is `1` or `2`.
  have h1_orb : ∀ m : ℕ, shortcutStep^[m] 1 = 1 ∨ shortcutStep^[m] 1 = 2 := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h]
      · right; decide
      · left; decide
  rcases h1_orb i with h1 | h2
  · exact ⟨j, hij.symm.trans h1⟩
  · refine ⟨j + 1, ?_⟩
    rw [Function.iterate_succ_apply', ← hij, h2]
    decide

/-- Ordinary Collatz termination implies shortcut termination (5-line induction). -/
theorem shortcut_terminates_of_step_terminates {n : ℕ} (h : ∃ j, Collatz.step^[j] n = 1) :
    ∃ k, shortcutStep^[k] n = 1 := by
  have hstep_cov : ∀ j : ℕ, ∃ k : ℕ,
      shortcutStep^[k] n = Collatz.step^[j] n ∨ shortcutStep^[k] n = Collatz.step^[j + 1] n := by
    intro j
    induction j with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ j ih =>
      obtain ⟨k, hk | hk⟩ := ih
      · by_cases he : Even (Collatz.step^[j] n)
        · refine ⟨k + 1, Or.inl ?_⟩
          rw [Function.iterate_succ_apply', hk, shortcutStep_eq_step_of_even he,
            Function.iterate_succ_apply']
        · have ho : Odd (Collatz.step^[j] n) := Nat.not_even_iff_odd.mp he
          refine ⟨k + 1, Or.inr ?_⟩
          rw [Function.iterate_succ_apply', hk, shortcutStep_eq_step_div_two_of_odd ho]
          have hstep_even : Even (Collatz.step (Collatz.step^[j] n)) := by
            obtain ⟨m, hm⟩ := ho
            rw [Collatz.step, if_neg he, hm]
            exact ⟨3 * m + 2, by omega⟩
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          conv_rhs => rw [Collatz.step]
          rw [if_pos hstep_even]
      · exact ⟨k, Or.inl hk⟩
  obtain ⟨j, hj⟩ := h
  obtain ⟨k, hk | hk⟩ := hstep_cov j
  · exact ⟨k, hk.trans hj⟩
  · rw [Function.iterate_succ_apply', hj] at hk
    have h4 : Collatz.step 1 = 4 := by decide
    rw [h4] at hk
    refine ⟨k + 2, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk]
    decide

/-- Converse: if `n` reaches `1` under `Collatz.step`, the explicit finite
orbit polynomial `f(z) = ∑_{i < k} z ^ (shortcutStep^[i] n)` is an entire
real-coefficient Cartier solution with empty boundary singular set. -/
theorem exists_entire_real_cartier_of_reachesOne {n : ℕ} (h : ∃ j, Collatz.step^[j] n = 1) :
    ∃ f : ℂ → ℂ, IsCartierSolution f n ∧ HasRealCoeffs f ∧ singularAngles f = ∅ := by
  obtain ⟨k, hk⟩ := shortcut_terminates_of_step_terminates h
  let f (z : ℂ) : ℂ := ∑ i ∈ Finset.range k, z ^ (shortcutStep^[i] n)
  have hf_entire : AnalyticOnNhd ℂ f Set.univ := by
    have hf_eq : f = ∑ i ∈ Finset.range k, fun z : ℂ => z ^ (shortcutStep^[i] n) := by
      ext z; simp [f]
    rw [hf_eq]
    exact fun z _ => Finset.analyticAt_sum _ fun i _ => analyticAt_id.pow _
  -- Verify the five-slot identity term-by-term for every monomial `z^m`!
  have hmono : ∀ (m : ℕ) (w : ℂ),
      2 * (w ^ 2) ^ m - w ^ m - (-w) ^ m - w * ((w ^ 3) ^ m - (-(w ^ 3)) ^ m) =
        2 * ((w ^ 2) ^ m - (w ^ 2) ^ (shortcutStep m)) := by
    intro m w
    by_cases hm : Even m
    · obtain ⟨q, rfl⟩ := hm
      have hsc : shortcutStep (q + q) = q := by
        rw [shortcutStep_of_even ⟨q, rfl⟩]; omega
      rw [hsc, Even.neg_pow ⟨q, rfl⟩, Even.neg_pow ⟨q, rfl⟩]
      have h1 : (w ^ 2) ^ q = w ^ (q + q) := by rw [← pow_mul]; congr 1; omega
      rw [h1]; ring
    · have ho : Odd m := Nat.not_even_iff_odd.mp hm
      obtain ⟨q, rfl⟩ := ho
      have hsc : shortcutStep (2 * q + 1) = 3 * q + 2 := by
        rw [shortcutStep_of_odd ⟨q, rfl⟩]; omega
      rw [hsc, Odd.neg_pow ⟨q, rfl⟩, Odd.neg_pow ⟨q, rfl⟩]
      have h1 : w * (w ^ 3) ^ (2 * q + 1) = (w ^ 2) ^ (3 * q + 2) := by
        rw [← pow_mul, ← pow_mul, ← pow_succ']; congr 1; omega
      linear_combination -2 * h1
  refine ⟨f, ⟨hf_entire.mono (Set.subset_univ _), fun w _ => ?_⟩, ?_, ?_⟩
  · -- Telescope `∑_{i < k} ((w^2)^(T^[i] n) - (w^2)^(T^[i+1] n)) = (w^2)^n - (w^2)^1`!
    have hsum : 2 * f (w ^ 2) - f w - f (-w) - w * (f (w ^ 3) - f (-(w ^ 3))) =
        ∑ i ∈ Finset.range k,
          (2 * (w ^ 2) ^ (shortcutStep^[i] n) - w ^ (shortcutStep^[i] n) - (-w) ^ (shortcutStep^[i] n) -
            w * ((w ^ 3) ^ (shortcutStep^[i] n) - (-(w ^ 3)) ^ (shortcutStep^[i] n))) := by
      simp only [f, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
    rw [hsum]
    have htel : ∑ i ∈ Finset.range k,
          (2 * ((w ^ 2) ^ (shortcutStep^[i] n) - (w ^ 2) ^ (shortcutStep^[i + 1] n))) =
        2 * ((w ^ 2) ^ n - w ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => (w ^ 2) ^ (shortcutStep^[i] n)) k]
      simp [hk]
    rw [← htel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmono (shortcutStep^[i] n) w, Function.iterate_succ_apply']
  · intro z _
    simp only [f, map_sum, map_pow]
  · ext t
    simp only [singularAngles, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, f, hf_entire, Set.eqOn_refl f _⟩

/-! ## Grand Unified Equivalence (`collatz_cartier_tfae`) -/

/-- **Main Theorem (Characteristic-Zero Cartier Resolvent & Sharp Semicircle Equivalence).**
For every positive integer `n > 0`, ordinary Collatz termination `∃ j, Collatz.step^[j] n = 1`
is unconditionally equivalent to each of the six boundary-singularity conditions below. -/
theorem collatz_cartier_tfae {n : ℕ} (hn : 0 < n) :
    List.TFAE
      [ ∃ j : ℕ, Collatz.step^[j] n = 1,
        ∃ f : ℂ → ℂ, IsCartierSolution f n ∧ singularAngles f = ∅,
        ∃ f : ℂ → ℂ, IsCartierSolution f n ∧ (singularAngles f).Countable,
        ∃ f : ℂ → ℂ, IsCartierSolution f n ∧
          ∃ a L : ℝ, L < 1 / 4 ∧ (singularAngles f \ closedArc a L).Countable,
        ∃ f : ℂ → ℂ, IsCartierSolution f n ∧ HasRealCoeffs f ∧
          ∃ a L : ℝ, L < 1 / 2 ∧ (singularAngles f \ closedArc a L).Countable,
        ∃ f : ℂ → ℂ, IsCartierSolution f n ∧ HasRealCoeffs f ∧
          ∃ A : Set CircleT, IsClosed A ∧ (singularAngles f \ A).Countable ∧
            AntipodalFree A ∧ ∀ x ∈ A, (1 : ℝ) / 30 < ‖x - half‖,
        ∃ f : ℂ → ℂ, IsCartierSolution f n ∧
          ((∃ A : Set CircleT, IsClosed A ∧ (singularAngles f \ A).Countable ∧
              AntipodalFree A ∧ dimH A < 1) ∨
           (Symmetric (singularAngles f) ∧ dimH (singularAngles f) < 1)) ] := by
  -- Helper: `(2) → (1)` via global gluing + component telescoping.
  have h21 : (∃ f, IsCartierSolution f n ∧ singularAngles f = ∅) →
      ∃ j, Collatz.step^[j] n = 1 := by
    rintro ⟨f, hf, hempty⟩
    obtain ⟨a, hsumm, hrec⟩ := exists_summable_cartier_coeffs hn hf hempty
    exact Collatz.step_terminates_of_shortcut_terminates
      (shortcut_reachesOne_of_summable_cartier hn hsumm hrec)
  -- Helper: `(1) → (2)` with real coefficients.
  have h1_real : (∃ j, Collatz.step^[j] n = 1) →
      ∃ f, IsCartierSolution f n ∧ HasRealCoeffs f ∧ singularAngles f = ∅ :=
    exists_entire_real_cartier_of_reachesOne
  -- Show every condition is equivalent to `(1)`.
  have e2 : (∃ f, IsCartierSolution f n ∧ singularAngles f = ∅) ↔
      ∃ j, Collatz.step^[j] n = 1 :=
    ⟨h21, fun h => let ⟨f, hf, _, he⟩ := h1_real h; ⟨f, hf, he⟩⟩
  have e3 : (∃ f, IsCartierSolution f n ∧ (singularAngles f).Countable) ↔
      ∃ j, Collatz.step^[j] n = 1 := by
    constructor
    · rintro ⟨f, hf, hcnt⟩
      exact h21 ⟨f, hf, not_countable_fiveSlotSurvivor (isClosed_singularAngles f)
        (fiveSlotSurvivor_singularAngles hf) hcnt⟩
    · intro h
      obtain ⟨f, hf, _, he⟩ := h1_real h
      exact ⟨f, hf, by rw [he]; exact Set.countable_empty⟩
  have e4 : (∃ f, IsCartierSolution f n ∧
        ∃ a L : ℝ, L < 1 / 4 ∧ (singularAngles f \ closedArc a L).Countable) ↔
      ∃ j, Collatz.step^[j] n = 1 := by
    constructor
    · rintro ⟨f, hf, a, L, hL, hcnt⟩
      refine h21 ⟨f, hf, ?_⟩
      by_contra hne
      obtain ⟨K₀, hsub, hK₀ne, hK₀cl, hperf, hK₀surv⟩ :=
        exists_minimal_perfect_fiveSlotSurvivor (isClosed_singularAngles f)
          (Set.nonempty_iff_ne_empty.mpr hne) (fiveSlotSurvivor_singularAngles hf)
      have hK₀_arc : K₀ ⊆ closedArc a L :=
        perfect_subset_of_diff_countable hK₀cl hperf (isClosed_closedArc a L)
          (hcnt.mono (Set.sdiff_subset_sdiff_left hsub))
      exact hK₀ne.ne_empty (not_subset_closedArc_quarter hK₀surv hL hK₀_arc)
    · intro h
      obtain ⟨f, hf, _, he⟩ := h1_real h
      exact ⟨f, hf, 0, 0, by norm_num, by rw [he]; simp⟩
  have e5 : (∃ f, IsCartierSolution f n ∧ HasRealCoeffs f ∧
        ∃ a L : ℝ, L < 1 / 2 ∧ (singularAngles f \ closedArc a L).Countable) ↔
      ∃ j, Collatz.step^[j] n = 1 := by
    constructor
    · rintro ⟨f, hf, hreal, a, L, hL, hcnt⟩
      refine h21 ⟨f, hf, ?_⟩
      by_contra hne
      obtain ⟨K₀, hsub, hK₀ne, hK₀cl, hperf, hK₀surv, hK₀refl⟩ :=
        exists_minimal_perfect_reflectionInvariant (isClosed_singularAngles f)
          (Set.nonempty_iff_ne_empty.mpr hne) (fiveSlotSurvivor_singularAngles hf)
          (reflectionInvariant_singularAngles_of_realCoeffs hreal)
      have hK₀_arc : K₀ ⊆ closedArc a L :=
        perfect_subset_of_diff_countable hK₀cl hperf (isClosed_closedArc a L)
          (hcnt.mono (Set.sdiff_subset_sdiff_left hsub))
      exact hK₀ne.ne_empty
        (not_subset_closedArc_half_of_reflectionInvariant hK₀cl hK₀surv hK₀refl hL hK₀_arc)
    · intro h
      obtain ⟨f, hf, hreal, he⟩ := h1_real h
      exact ⟨f, hf, hreal, 0, 0, by norm_num, by rw [he]; simp⟩
  have e6 : (∃ f, IsCartierSolution f n ∧ HasRealCoeffs f ∧
        ∃ A : Set CircleT, IsClosed A ∧ (singularAngles f \ A).Countable ∧
          AntipodalFree A ∧ ∀ x ∈ A, (1 : ℝ) / 30 < ‖x - half‖) ↔
      ∃ j, Collatz.step^[j] n = 1 := by
    constructor
    · rintro ⟨f, hf, hreal, A, hAcl, hcnt, hAaf, hAfar⟩
      refine h21 ⟨f, hf, ?_⟩
      by_contra hne
      obtain ⟨K₀, hsub, hK₀ne, hK₀cl, hperf, hK₀surv, hK₀refl⟩ :=
        exists_minimal_perfect_reflectionInvariant (isClosed_singularAngles f)
          (Set.nonempty_iff_ne_empty.mpr hne) (fiveSlotSurvivor_singularAngles hf)
          (reflectionInvariant_singularAngles_of_realCoeffs hreal)
      have hK₀_sub : K₀ ⊆ A :=
        perfect_subset_of_diff_countable hK₀cl hperf hAcl
          (hcnt.mono (Set.sdiff_subset_sdiff_left hsub))
      have hK₀af : AntipodalFree K₀ := fun x hx hxh => hAaf x (hK₀_sub hx) (hK₀_sub hxh)
      obtain ⟨_, x, hxK₀, hxle⟩ :=
        reflectionInvariant_antipodalFree_gap hK₀cl hK₀ne hK₀surv hK₀refl hK₀af
      linarith [hAfar x (hK₀_sub hxK₀)]
    · intro h
      obtain ⟨f, hf, hreal, he⟩ := h1_real h
      exact ⟨f, hf, hreal, ∅, isClosed_empty, by rw [he]; simp, by simp [AntipodalFree], by simp⟩
  have e7 : (∃ f, IsCartierSolution f n ∧
        ((∃ A : Set CircleT, IsClosed A ∧ (singularAngles f \ A).Countable ∧
            AntipodalFree A ∧ dimH A < 1) ∨
         (Symmetric (singularAngles f) ∧ dimH (singularAngles f) < 1))) ↔
      ∃ j, Collatz.step^[j] n = 1 := by
    constructor
    · rintro ⟨f, hf, ⟨A, hAcl, hcnt, hAaf, hAdim⟩ | ⟨hsym, hdim⟩⟩
      · refine h21 ⟨f, hf, ?_⟩
        by_contra hne
        obtain ⟨K₀, hsub, hK₀ne, hK₀cl, hperf, hK₀surv⟩ :=
          exists_minimal_perfect_fiveSlotSurvivor (isClosed_singularAngles f)
            (Set.nonempty_iff_ne_empty.mpr hne) (fiveSlotSurvivor_singularAngles hf)
        have hK₀_sub : K₀ ⊆ A :=
          perfect_subset_of_diff_countable hK₀cl hperf hAcl
            (hcnt.mono (Set.sdiff_subset_sdiff_left hsub))
        have hK₀af : AntipodalFree K₀ := fun x hx hxh => hAaf x (hK₀_sub hx) (hK₀_sub hxh)
        have hdimK₀ : dimH K₀ = 1 := dimH_eq_one_of_antipodalFree hK₀cl hK₀ne hK₀surv hK₀af
        have hle : dimH K₀ ≤ dimH A := dimH_mono hK₀_sub
        rw [hdimK₀] at hle
        exact hAdim.not_ge hle
      · refine h21 ⟨f, hf, ?_⟩
        by_contra hne
        have hdimE : dimH (singularAngles f) = 1 :=
          dimH_eq_one_of_symmetric (isClosed_singularAngles f)
            (Set.nonempty_iff_ne_empty.mpr hne) (fiveSlotSurvivor_singularAngles hf) hsym
        rw [hdimE] at hdim
        exact lt_irrefl 1 hdim
    · intro h
      obtain ⟨f, hf, _, he⟩ := h1_real h
      refine ⟨f, hf, Or.inl ⟨∅, isClosed_empty, by rw [he]; simp, by simp [AntipodalFree], ?_⟩⟩
      simp
  tfae_have 1 ↔ 2 := e2.symm
  tfae_have 1 ↔ 3 := e3.symm
  tfae_have 1 ↔ 4 := e4.symm
  tfae_have 1 ↔ 5 := e5.symm
  tfae_have 1 ↔ 6 := e6.symm
  tfae_have 1 ↔ 7 := e7.symm
  tfae_finish

end Langlands.CartierResolvent
