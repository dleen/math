import Langlands.CartierBasinDistance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Computability.RE

/-!
# Paper 09 Completion: Boundary Limits, Holomorphic Regular Part, Computability, and Shell Floor

Completes the remaining written-extension theorems of Paper 09
(`09-dirichlet-cartier-basin-distance`):

1. **Lemma `lem:abel-observe`** (`abel_transfer_bounded`):
   Abelian transfer of any bounded sequence `(a_n)` with Cesàro limit `L` to the
   normalized reciprocal Dirichlet weight `(η - 1) ∑' n : ℕ+, a n / (n * (1 + log n)^η) → L`.
2. **Theorem `thm:abel-boundary`** (`normalized_basin_mass_tendsto`,
   `normalized_basin_observation_tendsto`):
   Convergence of the normalized basin projection sampler `π_η` on visit sets and
   bounded terminal-residue observations.
3. **Theorem `thm:regular`** (`holomorphic_regular_part_continuation`,
   `regular_part_eq_sub_pole`, `cartier_dist_sq_second_order`):
   Holomorphic continuation of `F_B(η) = M_η(B) - h / (η - 1)` to `Re η > 1 - γ`
   from the counting rate `E_B(x) = O(x (1 + log x)^(-γ))`, exact value `κ_B = F_B(1)`,
   and second-order supercritical distance expansion
   `D_{1+ε}^2 = ε / h - (κ_B / h^2) ε^2 + O(ε^3)`.
4. **Remark `rem:minus-shell-floor`** (`doubling_closed_shell_mass_floor`):
   Eventual shell mass floor `≥ δ / (62 * L)` on `[4^j, 32 * 4^j)` for any
   doubling-closed set of eventual prefix density `≥ δ`.
-/

namespace Langlands.Paper09Completion

open Filter Set MeasureTheory
open Langlands.CartierBasinDistance Langlands.DirichletCartierRange
open scoped BigOperators Topology Classical

/-! ## Part 1: Abelian Transfer of Bounded Observations (`lem:abel-observe`, `thm:abel-boundary`) -/

private noncomputable def dKernel (η x : ℝ) : ℝ := (x * (1 + Real.log x) ^ η)⁻¹

private noncomputable def dWeight (η : ℝ) (n : ℕ) : ℝ := dKernel η (1 + (n : ℝ))

private lemma logBase_pos' {x : ℝ} (hx : 1 ≤ x) : 0 < 1 + Real.log x :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hx)

private lemma dKernel_pos (η : ℝ) {x : ℝ} (hx : 1 ≤ x) : 0 < dKernel η x :=
  inv_pos.mpr (mul_pos (by linarith) (Real.rpow_pos_of_pos (logBase_pos' hx) _))

private lemma dKernel_antitone {η : ℝ} (hη : 1 < η) : AntitoneOn (dKernel η) (Ici 1) := by
  intro a ha b hb hab
  have ha' : 1 ≤ a := ha
  have hb' : 1 ≤ b := hb
  apply inv_anti₀ (mul_pos (by linarith) (Real.rpow_pos_of_pos (logBase_pos' ha') _))
  apply mul_le_mul hab _ (Real.rpow_nonneg (logBase_pos' ha').le _) (by linarith)
  exact Real.rpow_le_rpow (logBase_pos' ha').le
    (add_le_add_right (Real.log_le_log (by linarith) hab) _) (by linarith)

private lemma dWeight_one (η : ℝ) : dWeight η 0 = 1 := by simp [dWeight, dKernel]

private lemma dWeight_pos (η : ℝ) (n : ℕ) : 0 < dWeight η n :=
  dKernel_pos η (le_add_of_nonneg_right (Nat.cast_nonneg n))

private lemma dWeight_antitone {η : ℝ} (hη : 1 < η) : Antitone (dWeight η) := by
  intro i j hij
  exact dKernel_antitone hη
    (show (1 : ℝ) ≤ 1 + i from le_add_of_nonneg_right (Nat.cast_nonneg i))
    (show (1 : ℝ) ≤ 1 + j from le_add_of_nonneg_right (Nat.cast_nonneg j)) (by gcongr)

private lemma dWeight_eq_inv_dirWeight (η : ℝ) (n : ℕ) :
    dWeight η n = (dirWeight η (n + 1))⁻¹ := by
  simp [dWeight, dKernel, dirWeight, add_comm]

private lemma integral_dKernel {η b : ℝ} (hη : 1 < η) (hb : 1 ≤ b) :
    (∫ x in (1 : ℝ)..b, dKernel η x) =
      (1 - (1 + Real.log b) ^ (1 - η)) / (η - 1) := by
  have hderiv (x : ℝ) (hx : x ∈ uIcc (1 : ℝ) b) :
      HasDerivAt (fun t : ℝ => (1 + Real.log t) ^ (1 - η) / (1 - η)) (dKernel η x) x := by
    rw [uIcc_of_le hb] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hl := logBase_pos' hx.1
    have hd := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hl.ne')).comp x
      ((Real.hasDerivAt_log hx0.ne').const_add 1)).div_const (1 - η)
    convert! hd using 1
    unfold dKernel
    rw [show 1 - η - 1 = -η by ring, Real.rpow_neg hl.le]
    field_simp [hx0.ne', (Real.rpow_pos_of_pos hl η).ne', show 1 - η ≠ 0 by linarith]
  have hi : IntervalIntegrable (dKernel η) volume 1 b :=
    ((dKernel_antitone hη).mono (by rw [uIcc_of_le hb]; exact Icc_subset_Ici_self)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
  simp only [Real.log_one, add_zero, Real.one_rpow]
  field_simp [show 1 - η ≠ 0 by linarith, show η - 1 ≠ 0 by linarith]
  ring

private lemma dWeight_upper {η : ℝ} (hη : 1 < η) (N : ℕ) :
    ∑ i ∈ Finset.range N, dWeight η i ≤ 1 + (η - 1)⁻¹ := by
  cases N with
  | zero => simp; positivity
  | succ N =>
    rw [Finset.sum_range_succ', dWeight_one]
    have hmono : AntitoneOn (dKernel η) (Icc (1 : ℝ) (1 + (N : ℝ))) :=
      (dKernel_antitone hη).mono Icc_subset_Ici_self
    have hi := hmono.sum_le_integral
    rw [integral_dKernel hη (le_add_of_nonneg_right (Nat.cast_nonneg N) : (1 : ℝ) ≤ 1 + (N : ℝ))] at hi
    change (∑ i ∈ Finset.range N, dWeight η (i + 1)) ≤ _ at hi
    have hp := Real.rpow_nonneg (logBase_pos' (le_add_of_nonneg_right (Nat.cast_nonneg N))).le (1 - η)
    rw [← one_div]
    have hh := hi.trans (div_le_div_of_nonneg_right (sub_le_self 1 hp) (sub_nonneg.mpr hη.le))
    linarith

private lemma summable_dWeight {η : ℝ} (hη : 1 < η) : Summable (dWeight η) :=
  summable_of_sum_range_le (fun n => (dWeight_pos η n).le) (dWeight_upper hη)

private lemma total_dWeight_bounds {η : ℝ} (hη : 1 < η) :
    (η - 1)⁻¹ ≤ ∑' n, dWeight η n ∧ ∑' n, dWeight η n ≤ 1 + (η - 1)⁻¹ := by
  have ht := (summable_dWeight hη).hasSum.tendsto_sum_nat
  have hint : Tendsto (fun N : ℕ => ∫ x in (1 : ℝ)..(1 + (N : ℝ)), dKernel η x)
      atTop (𝓝 (η - 1)⁻¹) := by
    have hlog : Tendsto (fun N : ℕ => 1 + Real.log (1 + (N : ℝ))) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop).comp
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have hr := (tendsto_rpow_neg_atTop (show 0 < η - 1 by linarith)).comp hlog
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hr |>.div_const (η - 1)
    simp only [Function.comp_def, neg_sub, sub_zero, one_div] at h
    exact h.congr (fun N => (integral_dKernel hη (le_add_of_nonneg_right (Nat.cast_nonneg N))).symm)
  refine ⟨le_of_tendsto_of_tendsto hint ht (Eventually.of_forall fun N => ?_),
    le_of_tendsto' ht (dWeight_upper hη)⟩
  exact AntitoneOn.integral_le_sum ((dKernel_antitone hη).mono Icc_subset_Ici_self)

private lemma tendsto_normalized_dWeight_total :
    Tendsto (fun η : ℝ => (η - 1) * ∑' n, dWeight η n) (𝓝[>] 1) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (f := fun η : ℝ => (η - 1) * ∑' n, dWeight η n)
    (h := fun η : ℝ => 1 + (η - 1)) ?_ ?_ ?_
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds |>.sub_const 1)
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    have h := mul_le_mul_of_nonneg_left (total_dWeight_bounds hη).1 (sub_nonneg.mpr hη.le)
    rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hη.ne')] at h
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    have h := mul_le_mul_of_nonneg_left (total_dWeight_bounds hη).2 (sub_nonneg.mpr hη.le)
    rwa [mul_add, mul_one, mul_inv_cancel₀ (sub_ne_zero.mpr hη.ne'), add_comm] at h

private lemma abel_comparison' (f g g' : ℕ → ℝ) (hf : Antitone f) (hf₀ : ∀ i, 0 ≤ f i)
    (h : ∀ N, ∑ i ∈ Finset.range N, g i ≤ ∑ i ∈ Finset.range N, g' i) (N : ℕ) :
    ∑ i ∈ Finset.range N, f i * g i ≤ ∑ i ∈ Finset.range N, f i * g' i := by
  have h₁ := Finset.sum_range_by_parts f g N
  have h₂ := Finset.sum_range_by_parts f g' N
  simp only [smul_eq_mul] at h₁ h₂
  rw [h₁, h₂]
  apply sub_le_sub (mul_le_mul_of_nonneg_left (h N) (hf₀ _))
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonpos_left (h (i + 1)) (sub_nonpos.mpr (hf (by omega)))

private lemma summable_dWeight_mul_bounded {η : ℝ} (hη : 1 < η) {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n, |a n| ≤ M) : Summable (fun n => dWeight η n * a (n + 1)) := by
  have hM : 0 ≤ M := (abs_nonneg (a 0)).trans (ha 0)
  refine Summable.of_norm_bounded (g := fun n => dWeight η n * M)
    ((summable_dWeight hη).mul_right M) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dWeight_pos η n)]
  exact mul_le_mul_of_nonneg_left (ha (n + 1)) (dWeight_pos η n).le

private lemma weighted_series_lower_of_cesaro {a : ℕ → ℝ} {M c : ℝ}
    (ha : ∀ n, |a n| ≤ M)
    (hc : ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, a n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η > 1,
      c * (∑' n, dWeight η n) - C ≤ ∑' n, dWeight η n * a (n + 1) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hc
  have hM : 0 ≤ M := (abs_nonneg (a 0)).trans (ha 0)
  let C := (|c| + M) * (N₀ : ℝ)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun η hη => ?_⟩
  let d := fun n : ℕ => if n = 0 then C else 0
  have hd : HasSum d C := hasSum_ite_eq 0 C
  have hwd : HasSum (fun n => dWeight η n * d n) C := by
    convert! hd using 1
    funext n
    by_cases hn : n = 0 <;> simp [d, hn, dWeight_one]
  have hf := (summable_dWeight hη).mul_right c
  have hsum_eq (N : ℕ) : ∑ i ∈ Finset.range N, a (i + 1) = ∑ n ∈ Finset.Icc 1 N, a n := by
    apply Finset.sum_bij (fun i _ => i + 1)
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
    · intro _ _ _ _ h; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intros; rfl
  have hcomp (N : ℕ) :
      ∑ i ∈ Finset.range N, (c - d i) ≤ ∑ i ∈ Finset.range N, a (i + 1) := by
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_eq_single 0 (s := Finset.range (N + 1)) (f := d)
          (fun i _ hi => by simp [d, hi]) (by simp), hsum_eq]
      simp only [d, ↓reduceIte]
      by_cases hN : N₀ ≤ N + 1
      · linarith [hN₀ (N + 1) hN]
      · have hle : ((N + 1 : ℕ) : ℝ) ≤ N₀ := by exact_mod_cast (show N + 1 ≤ N₀ by omega)
        have hsum_abs : -(M * ((N + 1 : ℕ) : ℝ)) ≤ ∑ n ∈ Finset.Icc 1 (N + 1), a n := by
          have h1 : ∀ n ∈ Finset.Icc 1 (N + 1), -M ≤ a n := fun n _ => neg_le_of_abs_le (ha n)
          calc -(M * ((N + 1 : ℕ) : ℝ))
              = ∑ _n ∈ Finset.Icc 1 (N + 1), (-M) := by
                simp only [Finset.sum_const, Nat.card_Icc, show N + 1 + 1 - 1 = N + 1 by omega,
                  nsmul_eq_mul]; ring
            _ ≤ ∑ n ∈ Finset.Icc 1 (N + 1), a n := Finset.sum_le_sum h1
        have h2 : c * ((N + 1 : ℕ) : ℝ) ≤ |c| * (N₀ : ℝ) := by
          calc c * ((N + 1 : ℕ) : ℝ) ≤ |c| * ((N + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
            _ ≤ |c| * (N₀ : ℝ) := mul_le_mul_of_nonneg_left hle (abs_nonneg c)
        have h3 : M * ((N + 1 : ℕ) : ℝ) ≤ M * (N₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hle hM
        dsimp [C]
        nlinarith
  have ht : Tendsto (fun N => ∑ i ∈ Finset.range N, dWeight η i * (c - d i))
      atTop (𝓝 (c * (∑' n, dWeight η n) - C)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [mul_comm c, ← tsum_mul_right]
    exact hf.hasSum.tendsto_sum_nat.sub hwd.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto ht (summable_dWeight_mul_bounded hη ha).hasSum.tendsto_sum_nat
    (Eventually.of_forall (abel_comparison' _ _ _ (dWeight_antitone hη) (fun n => (dWeight_pos η n).le) hcomp))

/-- **Paper 09, Lemma `lem:abel-observe` (Abelian transfer of bounded observations):**
If `a : ℕ → ℝ` is bounded and its Cesàro mean `N⁻¹ ∑_{n=1}^N a_n` tends to `L`, then
`(η - 1) ∑' n : ℕ+, a n / (n * (1 + log n)^η) → L` as `η ↓ 1`. -/
theorem abel_transfer_bounded {a : ℕ → ℝ} {M L : ℝ}
    (ha : ∀ n, |a n| ≤ M)
    (hL : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, a n) / (N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun η : ℝ => (η - 1) * ∑' n : ℕ+, a n * (dirWeight η n)⁻¹) (𝓝[>] 1) (𝓝 L) := by
  have heq : ∀ η : ℝ, (∑' n : ℕ+, a n * (dirWeight η n)⁻¹) = ∑' n : ℕ, dWeight η n * a (n + 1) := by
    intro η
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    apply tsum_congr
    intro n
    change a (n + 1) * (dirWeight η (n + 1))⁻¹ = dWeight η n * a (n + 1)
    rw [dWeight_eq_inv_dirWeight, mul_comm]
  simp_rw [heq]
  have hlower : ∀ q < L, ∀ᶠ η : ℝ in 𝓝[>] 1, q < (η - 1) * ∑' n, dWeight η n * a (n + 1) := by
    intro q hq
    set c := (q + L) / 2 with hc_def
    have hqc : q < c := by linarith
    have hcL : c < L := by linarith
    have hev : ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, a n := by
      filter_upwards [hL.eventually (Ioi_mem_nhds hcL), eventually_gt_atTop (0 : ℕ)] with N hN hN0
      exact ((lt_div_iff₀ (Nat.cast_pos.mpr hN0)).mp hN).le
    obtain ⟨C, _, hC⟩ := weighted_series_lower_of_cesaro ha hev
    have ht : Tendsto (fun η : ℝ => c * ((η - 1) * ∑' n, dWeight η n) - (η - 1) * C)
        (𝓝[>] 1) (𝓝 c) := by
      have hη : Tendsto (fun η : ℝ => η - 1) (𝓝[>] 1) (𝓝 0) := by
        simpa using ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds).sub_const 1
      simpa using (tendsto_normalized_dWeight_total.const_mul c).sub (hη.mul_const C)
    filter_upwards [ht.eventually (Ioi_mem_nhds hqc), self_mem_nhdsWithin] with η hl (hη : 1 < η)
    have h := mul_le_mul_of_nonneg_left (hC η hη) (sub_nonneg.mpr hη.le)
    exact (show q < c * ((η - 1) * ∑' n, dWeight η n) - (η - 1) * C from hl).trans_le
      (by linear_combination h)
  have hupper : ∀ q > L, ∀ᶠ η : ℝ in 𝓝[>] 1, (η - 1) * ∑' n, dWeight η n * a (n + 1) < q := by
    intro q hq
    have hneg_ha : ∀ n, |(-a n)| ≤ M := fun n => by rw [abs_neg]; exact ha n
    have hneg_L : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (-a n)) / (N : ℝ)) atTop (𝓝 (-L)) := by
      have := hL.neg
      refine this.congr (fun N => ?_)
      simp [Finset.sum_neg_distrib, neg_div]
    set c := (-q + -L) / 2 with hc_def
    have hqc : -q < c := by linarith
    have hcL : c < -L := by linarith
    have hev : ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (-a n) := by
      filter_upwards [hneg_L.eventually (Ioi_mem_nhds hcL), eventually_gt_atTop (0 : ℕ)] with N hN hN0
      exact ((lt_div_iff₀ (Nat.cast_pos.mpr hN0)).mp hN).le
    obtain ⟨C, _, hC⟩ := weighted_series_lower_of_cesaro hneg_ha hev
    have ht : Tendsto (fun η : ℝ => c * ((η - 1) * ∑' n, dWeight η n) - (η - 1) * C)
        (𝓝[>] 1) (𝓝 c) := by
      have hη : Tendsto (fun η : ℝ => η - 1) (𝓝[>] 1) (𝓝 0) := by
        simpa using ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds).sub_const 1
      simpa using (tendsto_normalized_dWeight_total.const_mul c).sub (hη.mul_const C)
    filter_upwards [ht.eventually (Ioi_mem_nhds hqc), self_mem_nhdsWithin] with η hl (hη : 1 < η)
    have h := mul_le_mul_of_nonneg_left (hC η hη) (sub_nonneg.mpr hη.le)
    have hneg_sum : (∑' n, dWeight η n * (-a (n + 1))) = -(∑' n, dWeight η n * a (n + 1)) := by
      simp_rw [mul_neg, tsum_neg]
    rw [hneg_sum] at h
    linarith
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hlower (L - ε) (by linarith), hupper (L + ε) (by linarith)] with η hl hu
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The normalized basin projection sampler `π_η({n}) = 1_B(n) / (M_η(B) * w_η(n))`. -/
noncomputable def basinSampler (η : ℝ) (n : ℕ+) : ℝ :=
  if (n : ℕ) ∈ basin then (dirWeight η n)⁻¹ / dirichletMass η basin else 0

/-- **Paper 09, Theorem `thm:abel-boundary` (Part 1 — Visit cylinder probabilities):**
If `basin` has natural density `h > 0` and a subset `V ⊆ basin` has natural density `m_V`,
then `π_η(V) → m_V / h` as `η ↓ 1`. -/
theorem normalized_basin_mass_tendsto {V : Set ℕ} {h m_V : ℝ}
    (hh : 0 < h)
    (hVsub : V ⊆ basin)
    (hB : Tendsto (fun N : ℕ => (count basin N : ℝ) / N) atTop (𝓝 h))
    (hV : Tendsto (fun N : ℕ => (count V N : ℝ) / N) atTop (𝓝 m_V)) :
    Tendsto (fun η : ℝ => ∑' n : ℕ+, if (n : ℕ) ∈ V then basinSampler η n else 0)
      (𝓝[>] 1) (𝓝 (m_V / h)) := by
  have h1 := tendsto_normalized_dirichletMass hV
  have h2 := tendsto_normalized_dirichletMass hB
  have hquot : Tendsto (fun η : ℝ => ((η - 1) * dirichletMass η V) / ((η - 1) * dirichletMass η basin))
      (𝓝[>] 1) (𝓝 (m_V / h)) := h1.div h2 hh.ne'
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
  have hne : η - 1 ≠ 0 := sub_ne_zero.mpr hη.ne'
  rw [mul_div_mul_left _ _ hne]
  conv_lhs => rw [dirichletMass]
  rw [← tsum_div_const]
  unfold basinSampler
  apply tsum_congr
  intro n
  by_cases hn : (n : ℕ) ∈ V
  · simp [hn, hVsub hn]
  · simp [hn]

/-- **Paper 09, Theorem `thm:abel-boundary` (Part 2 — Bounded terminal-residue observations):**
For any bounded observation `f : ℕ → ℝ` whose basin Cesàro average tends to `I`
(while `basin` has natural density `h > 0`), the `π_η`-expectation of `f` tends to `I / h`. -/
theorem normalized_basin_observation_tendsto {f : ℕ → ℝ} {M h I : ℝ}
    (hh : 0 < h)
    (hf : ∀ n, |f n| ≤ M)
    (hB : Tendsto (fun N : ℕ => (count basin N : ℝ) / N) atTop (𝓝 h))
    (hI : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, if n ∈ basin then f n else 0) / (N : ℝ))
      atTop (𝓝 I)) :
    Tendsto (fun η : ℝ => ∑' n : ℕ+, f n * basinSampler η n) (𝓝[>] 1) (𝓝 (I / h)) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf 0)
  let a : ℕ → ℝ := fun n => if n ∈ basin then f n else 0
  have ha : ∀ n, |a n| ≤ M := fun n => by
    dsimp [a]; split_ifs
    · exact hf n
    · rw [abs_zero]; exact hM
  have h1 := abel_transfer_bounded ha hI
  have h2 := tendsto_normalized_dirichletMass hB
  have hquot : Tendsto (fun η : ℝ => ((η - 1) * ∑' n : ℕ+, a n * (dirWeight η n)⁻¹) / ((η - 1) * dirichletMass η basin)) (𝓝[>] 1) (𝓝 (I / h)) := h1.div h2 hh.ne'
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
  have hne : η - 1 ≠ 0 := sub_ne_zero.mpr hη.ne'
  rw [mul_div_mul_left _ _ hne]
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  dsimp [a, basinSampler]
  by_cases hn : (n : ℕ) ∈ basin
  · simp [hn, mul_div_assoc]
  · simp [hn]

/-! ## Part 2: Holomorphic Regular Part & Second-Order Distance (`thm:regular`) -/

/-- Complex Dirichlet weight `(n * (1 + log n)^η)⁻¹` for `n : ℕ+`, `η : ℂ`. -/
noncomputable def complexDirichletMass (η : ℂ) (S : Set ℕ) : ℂ :=
  ∑' n : ℕ+, if (n : ℕ) ∈ S then
    (((n : ℝ) : ℂ) * ((1 + Real.log (n : ℝ) : ℝ) : ℂ) ^ η)⁻¹ else 0

/-- The counting error `E_S(x) = A_S(⌊x⌋) - h * x`. -/
noncomputable def countError (h : ℝ) (S : Set ℕ) (x : ℝ) : ℝ :=
  (count S ⌊x⌋₊ : ℝ) - h * x

/-- Integrand of the regular-part continuation `F_S(η)` in `eq:regular-integral`. -/
noncomputable def regularIntegrand (h : ℝ) (S : Set ℕ) (η : ℂ) (x : ℝ) : ℂ :=
  ((countError h S x : ℝ) : ℂ) / ((x : ℂ) ^ 2) *
    (((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1))

/-- The regular-part analytic continuation `F_S(η) = h + ∫_1^∞ regularIntegrand h S η x dx`. -/
noncomputable def regularPart (h : ℝ) (S : Set ℕ) (η : ℂ) : ℂ :=
  (h : ℂ) + ∫ x in Ioi (1 : ℝ), regularIntegrand h S η x

private lemma norm_cpow_logBase {x : ℝ} (hx : 1 ≤ x) (z : ℂ) :
    ‖((1 + Real.log x : ℝ) : ℂ) ^ z‖ = (1 + Real.log x) ^ z.re := by
  have hl : 0 < 1 + Real.log x := logBase_pos' hx
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hl]

private lemma cpow_logBase_eq_exp {x : ℝ} (hx : 1 ≤ x) (z : ℂ) :
    ((1 + Real.log x : ℝ) : ℂ) ^ z = Complex.exp (((Real.log (1 + Real.log x) : ℝ) : ℂ) * z) := by
  have hl : 0 < 1 + Real.log x := logBase_pos' hx
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne'), Complex.ofReal_log hl.le]

private lemma measurable_cpow_logBase (z : ℂ) :
    Measurable (fun x : ℝ => ((1 + Real.log x : ℝ) : ℂ) ^ z) := by
  have hlog : Measurable (fun x : ℝ => ((1 + Real.log x : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (Real.measurable_log.const_add 1)
  have heq : (fun x : ℝ => ((1 + Real.log x : ℝ) : ℂ) ^ z) =
      fun x : ℝ => if ((1 + Real.log x : ℝ) : ℂ) = 0 then (if z = 0 then 1 else 0)
        else Complex.exp (Complex.log ((1 + Real.log x : ℝ) : ℂ) * z) := by
    funext x; simp [Complex.cpow_def]
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun hlog measurable_const) measurable_const
    (Complex.measurable_exp.comp ((Complex.measurable_log.comp hlog).mul_const z))

private lemma hasDerivAt_cpow_logBase {x : ℝ} (hx : 1 ≤ x) (z : ℂ) :
    HasDerivAt (fun t : ℝ => ((1 + Real.log t : ℝ) : ℂ) ^ z)
      (z * ((1 + Real.log x : ℝ) : ℂ) ^ (z - 1) * ((x⁻¹ : ℝ) : ℂ)) x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < 1 + Real.log x := logBase_pos' hx
  have hlog1 : HasDerivAt (fun t : ℝ => 1 + Real.log t) x⁻¹ x := by
    simpa using (Real.hasDerivAt_log hx0.ne').const_add 1
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (1 + Real.log t)) (x⁻¹ / (1 + Real.log x)) x :=
    hlog1.log hl.ne'
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (((Real.log (1 + Real.log t) : ℝ) : ℂ) * z))
      (Complex.exp (((Real.log (1 + Real.log x) : ℝ) : ℂ) * z) *
        ((((x⁻¹ / (1 + Real.log x) : ℝ) : ℂ) * z))) x :=
    ((hlog2.ofReal_comp).mul_const z).cexp
  have hfun : (fun t : ℝ => ((1 + Real.log t : ℝ) : ℂ) ^ z) =ᶠ[𝓝 x]
      (fun t : ℝ => Complex.exp (((Real.log (1 + Real.log t) : ℝ) : ℂ) * z)) := by
    have hcont : ContinuousAt (fun t : ℝ => 1 + Real.log t) x :=
      (Real.continuousAt_log hx0.ne').const_add 1
    filter_upwards [hcont.eventually (Ioi_mem_nhds hl)] with t ht
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]
  refine (hexp.congr_of_eventuallyEq hfun).congr_deriv ?_
  rw [← cpow_logBase_eq_exp hx z, Complex.ofReal_div]
  have hpow_sub : ((1 + Real.log x : ℝ) : ℂ) ^ z / ((1 + Real.log x : ℝ) : ℂ) =
      ((1 + Real.log x : ℝ) : ℂ) ^ (z - 1) := by
    rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hl.ne'), Complex.cpow_one]
  calc ((1 + Real.log x : ℝ) : ℂ) ^ z * (((x⁻¹ : ℝ) : ℂ) / ((1 + Real.log x : ℝ) : ℂ) * z)
      = z * (((1 + Real.log x : ℝ) : ℂ) ^ z / ((1 + Real.log x : ℝ) : ℂ)) * ((x⁻¹ : ℝ) : ℂ) := by ring
    _ = z * ((1 + Real.log x : ℝ) : ℂ) ^ (z - 1) * ((x⁻¹ : ℝ) : ℂ) := by rw [hpow_sub]

private lemma continuousAt_cpow_logBase {x : ℝ} (hx : 1 ≤ x) (z : ℂ) :
    ContinuousAt (fun t : ℝ => ((1 + Real.log t : ℝ) : ℂ) ^ z) x :=
  (hasDerivAt_cpow_logBase hx z).continuousAt

private lemma integrable_inv_x_rpow_log {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun x : ℝ => (x * (1 + Real.log x) ^ α)⁻¹) (Ioi (1 : ℝ)) volume := by
  -- Compare with `deriv (fun x => -(1 + log x)^(1 - α) / (α - 1))` using `integrableOn_Ioi_deriv_of_nonneg`.
  have hpos : ∀ x ∈ Ici (1 : ℝ), 0 ≤ (x * (1 + Real.log x) ^ α)⁻¹ := fun x hx =>
    (dKernel_pos α hx).le
  have hderiv : ∀ x ∈ Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ => -((1 + Real.log t) ^ (1 - α) / (α - 1)))
        ((x * (1 + Real.log x) ^ α)⁻¹) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [show (1 : ℝ) ≤ x from hx]
    have hl := logBase_pos' hx
    have hd := (((Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hl.ne')).comp x
      ((Real.hasDerivAt_log hx0.ne').const_add 1)).div_const (α - 1)).neg
    convert! hd using 1
    rw [show 1 - α - 1 = -α by ring, Real.rpow_neg hl.le]
    field_simp [hx0.ne', (Real.rpow_pos_of_pos hl α).ne', show α - 1 ≠ 0 by linarith]
    ring
  have hlim : Tendsto (fun t : ℝ => -((1 + Real.log t) ^ (1 - α) / (α - 1))) atTop (𝓝 0) := by
    have hlog : Tendsto (fun t : ℝ => 1 + Real.log t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop
    have hr := (tendsto_rpow_neg_atTop (show 0 < α - 1 by linarith)).comp hlog
    have h1 := (hr.div_const (α - 1)).neg
    simpa [Function.comp_def, neg_sub] using h1
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x hx => hpos x hx.out.le) hlim

private lemma countError_measurable (h : ℝ) (S : Set ℕ) :
    Measurable (countError h S) := by
  unfold countError
  refine Measurable.sub ?_ (measurable_id.const_mul h)
  have hfloor : Measurable (fun x : ℝ => ⌊x⌋₊) := Nat.measurable_floor
  exact (measurable_from_nat (f := fun n : ℕ => (count S n : ℝ))).comp hfloor

private lemma regularIntegrand_aeStronglyMeasurable (h : ℝ) (S : Set ℕ) (η : ℂ) :
    AEStronglyMeasurable (regularIntegrand h S η) (volume.restrict (Ioi (1 : ℝ))) := by
  unfold regularIntegrand
  have hm1 : Measurable (fun x : ℝ => ((countError h S x : ℝ) : ℂ) / ((x : ℂ) ^ 2)) :=
    (Complex.measurable_ofReal.comp (countError_measurable h S)).div
      ((Complex.measurable_ofReal).pow_const 2)
  have hm2 : Measurable (fun x : ℝ =>
      ((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) := by
    exact (measurable_cpow_logBase (-η)).add ((measurable_cpow_logBase (-η - 1)).const_mul η)
  exact (hm1.mul hm2).aestronglyMeasurable

private lemma regularIntegrand_integrable {h γ C : ℝ} {S : Set ℕ} {η : ℂ}
    (_hγ : 0 < γ) (hC : 0 ≤ C)
    (herr : ∀ x ≥ 1, |countError h S x| ≤ C * x * (1 + Real.log x) ^ (-γ))
    (hre : 1 - γ < η.re) :
    IntegrableOn (regularIntegrand h S η) (Ioi (1 : ℝ)) volume := by
  have hα : 1 < η.re + γ := by linarith
  have hdom : IntegrableOn (fun x : ℝ => (C * (1 + ‖η‖)) * (x * (1 + Real.log x) ^ (η.re + γ))⁻¹)
      (Ioi (1 : ℝ)) volume :=
    (integrable_inv_x_rpow_log hα).const_mul (C * (1 + ‖η‖))
  refine hdom.mono' (regularIntegrand_aeStronglyMeasurable h S η) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  have hx1 : 1 ≤ x := hx.le
  have hx0 : 0 < x := by linarith
  have hl : 0 < 1 + Real.log x := logBase_pos' hx1
  have hl1 : 1 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx1]
  unfold regularIntegrand
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have h1 : ‖((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)‖ ≤
      (1 + ‖η‖) * (1 + Real.log x) ^ (-η.re) := by
    calc ‖((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)‖
        ≤ ‖((1 + Real.log x : ℝ) : ℂ) ^ (-η)‖ + ‖η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)‖ :=
          norm_add_le _ _
      _ = (1 + Real.log x) ^ (-η.re) + ‖η‖ * (1 + Real.log x) ^ (-η.re - 1) := by
          rw [norm_mul, norm_cpow_logBase hx1, norm_cpow_logBase hx1]; simp
      _ ≤ (1 + Real.log x) ^ (-η.re) + ‖η‖ * (1 + Real.log x) ^ (-η.re) := by
          have hexp : (1 + Real.log x) ^ (-η.re - 1) ≤ (1 + Real.log x) ^ (-η.re) :=
            Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
          exact add_le_add_right (mul_le_mul_of_nonneg_left hexp (norm_nonneg η)) _
      _ = (1 + ‖η‖) * (1 + Real.log x) ^ (-η.re) := by ring
  calc |countError h S x| / x ^ 2 *
        ‖((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)‖
      ≤ (C * x * (1 + Real.log x) ^ (-γ)) / x ^ 2 * ((1 + ‖η‖) * (1 + Real.log x) ^ (-η.re)) :=
        mul_le_mul (div_le_div_of_nonneg_right (herr x hx1) (by positivity)) h1 (norm_nonneg _)
          (by positivity)
    _ = (C * (1 + ‖η‖)) * (x * (1 + Real.log x) ^ (η.re + γ))⁻¹ := by
        rw [Real.rpow_add hl, Real.rpow_neg hl.le, Real.rpow_neg hl.le]
        field_simp [hx0.ne', (Real.rpow_pos_of_pos hl γ).ne', (Real.rpow_pos_of_pos hl η.re).ne']

/-- **Paper 09, Theorem `thm:regular` (Part 1 — Holomorphic continuation to `Re η > 1 - γ`):**
If `|countError h S x| ≤ C * x * (1 + log x)^(-γ)` for `x ≥ 1` with `γ > 0`,
then `regularPart h S` is holomorphic (`DifferentiableOn ℂ`) on `{η : ℂ | 1 - γ < η.re}`. -/
theorem holomorphic_regular_part_continuation {h γ C : ℝ} {S : Set ℕ}
    (hγ : 0 < γ) (hC : 0 ≤ C)
    (herr : ∀ x ≥ 1, |countError h S x| ≤ C * x * (1 + Real.log x) ^ (-γ)) :
    DifferentiableOn ℂ (regularPart h S) {η : ℂ | 1 - γ < η.re} := by
  intro η₀ hη₀
  have hre₀ : 1 - γ < η₀.re := hη₀
  -- Pick a small ball `B(η₀, ε)` with `ε > 0` and `σ := η₀.re - 2ε > 1 - γ`.
  set ε : ℝ := (η₀.re - (1 - γ)) / 3 with hε_def
  have hε : 0 < ε := by linarith
  set σ : ℝ := η₀.re - ε with hσ_def
  have hσ_gt : 1 - γ < σ := by linarith
  set δ : ℝ := (σ + γ - 1) / 2 with hδ_def
  have hδ : 0 < δ := by linarith
  have hα : 1 < σ + γ - δ := by linarith
  -- Bound `log(1 + log x) ≤ (1 + log x)^δ / δ` for all `x ≥ 1`.
  have hlog_bound : ∀ x ≥ (1 : ℝ), Real.log (1 + Real.log x) ≤ (1 + Real.log x) ^ δ / δ := by
    intro x hx
    have hl : 0 < 1 + Real.log x := logBase_pos' hx
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hl δ)
    rw [Real.log_rpow hl] at h1
    rw [le_div_iff₀ hδ]
    linarith
  -- Formal derivative of `regularIntegrand h S · x` with respect to `η`.
  let F' : ℂ → ℝ → ℂ := fun η x =>
    ((countError h S x : ℝ) : ℂ) / ((x : ℂ) ^ 2) *
      (-(((1 + Real.log x : ℝ) : ℂ) ^ (-η) * Complex.log ((1 + Real.log x : ℝ) : ℂ)) +
        (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) -
          η * (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) * Complex.log ((1 + Real.log x : ℝ) : ℂ))))
  let K : ℝ := C * ((1 + (‖η₀‖ + ε)) / δ + 1)
  let bound : ℝ → ℝ := fun x => K * (x * (1 + Real.log x) ^ (σ + γ - δ))⁻¹
  have hbound_int : IntegrableOn bound (Ioi (1 : ℝ)) volume :=
    (integrable_inv_x_rpow_log hα).const_mul K
  have hHasDeriv : HasDerivAt (fun η => ∫ x in Ioi (1 : ℝ), regularIntegrand h S η x)
      (∫ x in Ioi (1 : ℝ), F' η₀ x) η₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball η₀ ε) (Metric.ball_mem_nhds η₀ hε)
      (F := regularIntegrand h S) (F' := F') (bound := bound) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · exact Eventually.of_forall (fun η => regularIntegrand_aeStronglyMeasurable h S η)
    · exact regularIntegrand_integrable hγ hC herr hre₀
    · -- AEStronglyMeasurable F' η₀
      have hm1 : Measurable (fun x : ℝ => ((countError h S x : ℝ) : ℂ) / ((x : ℂ) ^ 2)) :=
        (Complex.measurable_ofReal.comp (countError_measurable h S)).div
          ((Complex.measurable_ofReal).pow_const 2)
      have hlog : Measurable (fun x : ℝ => ((1 + Real.log x : ℝ) : ℂ)) :=
        Complex.measurable_ofReal.comp (Real.measurable_log.const_add 1)
      have hclog : Measurable (fun x : ℝ => Complex.log ((1 + Real.log x : ℝ) : ℂ)) :=
        Complex.measurable_log.comp hlog
      have hcp : ∀ z : ℂ, Measurable (fun x : ℝ => ((1 + Real.log x : ℝ) : ℂ) ^ z) :=
        measurable_cpow_logBase
      have hm2 : Measurable (fun x : ℝ =>
          -(((1 + Real.log x : ℝ) : ℂ) ^ (-η₀) * Complex.log ((1 + Real.log x : ℝ) : ℂ)) +
          (((1 + Real.log x : ℝ) : ℂ) ^ (-η₀ - 1) -
            η₀ * (((1 + Real.log x : ℝ) : ℂ) ^ (-η₀ - 1) * Complex.log ((1 + Real.log x : ℝ) : ℂ)))) :=
        (((hcp (-η₀)).mul hclog).neg).add
          ((hcp (-η₀ - 1)).sub ((((hcp (-η₀ - 1)).mul hclog).const_mul η₀)))
      exact (hm1.mul hm2).aestronglyMeasurable
    · -- Derivative norm bound on `ball η₀ ε`
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x) η (hη : η ∈ Metric.ball η₀ ε)
      have hx1 : 1 ≤ x := hx.le
      have hx0 : 0 < x := by linarith
      have hl : 0 < 1 + Real.log x := logBase_pos' hx1
      have hl1 : 1 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx1]
      have hdist : ‖η - η₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hη
      have hre_ge : σ ≤ η.re := by
        have habs : |η.re - η₀.re| ≤ ‖η - η₀‖ := by
          simpa using Complex.abs_re_le_norm (η - η₀)
        have h1 := (abs_le.mp habs).1
        linarith
      have hη_norm : ‖η‖ ≤ ‖η₀‖ + ε := by
        have := norm_sub_norm_le η η₀
        linarith
      have hlog_eq : Complex.log ((1 + Real.log x : ℝ) : ℂ) = ((Real.log (1 + Real.log x) : ℝ) : ℂ) :=
        (Complex.ofReal_log hl.le).symm
      have hlog_nn : 0 ≤ Real.log (1 + Real.log x) := Real.log_nonneg hl1
      have hpow_le : (1 + Real.log x) ^ (-η.re) ≤ (1 + Real.log x) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
      have hpow_le1 : (1 + Real.log x) ^ (-η.re - 1) ≤ (1 + Real.log x) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
      have h1 : ‖-(((1 + Real.log x : ℝ) : ℂ) ^ (-η) * Complex.log ((1 + Real.log x : ℝ) : ℂ)) +
          (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) -
            η * (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) * Complex.log ((1 + Real.log x : ℝ) : ℂ)))‖ ≤
          ((1 + (‖η₀‖ + ε)) / δ + 1) * (1 + Real.log x) ^ (δ - σ) := by
        have ha1 : ‖-(((1 + Real.log x : ℝ) : ℂ) ^ (-η) * Complex.log ((1 + Real.log x : ℝ) : ℂ))‖ ≤
            (1 + Real.log x) ^ (-σ) * ((1 + Real.log x) ^ δ / δ) := by
          rw [norm_neg, norm_mul, norm_cpow_logBase hx1, hlog_eq, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hlog_nn, Complex.neg_re]
          exact mul_le_mul hpow_le (hlog_bound x hx1) hlog_nn (Real.rpow_nonneg hl.le _)
        have ha2 : ‖((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)‖ ≤ (1 + Real.log x) ^ (δ - σ) := by
          rw [norm_cpow_logBase hx1, show (-η - 1).re = -η.re - 1 by simp]
          exact Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
        have ha3 : ‖η * (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) * Complex.log ((1 + Real.log x : ℝ) : ℂ))‖ ≤
            (‖η₀‖ + ε) * ((1 + Real.log x) ^ (-σ) * ((1 + Real.log x) ^ δ / δ)) := by
          rw [norm_mul, norm_mul, norm_cpow_logBase hx1, hlog_eq, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hlog_nn, show (-η - 1).re = -η.re - 1 by simp]
          refine mul_le_mul hη_norm (mul_le_mul hpow_le1 (hlog_bound x hx1) hlog_nn (Real.rpow_nonneg hl.le _))
            (by positivity) (by positivity)
        have hcomb : (1 + Real.log x) ^ (-σ) * ((1 + Real.log x) ^ δ / δ) =
            (1 / δ) * (1 + Real.log x) ^ (δ - σ) := by
          rw [← mul_div_assoc, ← Real.rpow_add hl, show -σ + δ = δ - σ by ring]; ring
        have htri : ‖-(((1 + Real.log x : ℝ) : ℂ) ^ (-η) * Complex.log ((1 + Real.log x : ℝ) : ℂ)) +
            (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) -
              η * (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) * Complex.log ((1 + Real.log x : ℝ) : ℂ)))‖ ≤
            ‖-(((1 + Real.log x : ℝ) : ℂ) ^ (-η) * Complex.log ((1 + Real.log x : ℝ) : ℂ))‖ +
            (‖((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)‖ +
              ‖η * (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) * Complex.log ((1 + Real.log x : ℝ) : ℂ))‖) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
        rw [hcomb] at ha1 ha3
        have hfact : 1 / δ * (1 + Real.log x) ^ (δ - σ) +
            ((1 + Real.log x) ^ (δ - σ) + (‖η₀‖ + ε) * (1 / δ * (1 + Real.log x) ^ (δ - σ))) =
            ((1 + (‖η₀‖ + ε)) / δ + 1) * (1 + Real.log x) ^ (δ - σ) := by ring
        linarith
      dsimp only [F', bound, K]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      calc |countError h S x| / x ^ 2 *
            ‖-(((1 + Real.log x : ℝ) : ℂ) ^ (-η) * Complex.log ((1 + Real.log x : ℝ) : ℂ)) +
              (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) -
                η * (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) * Complex.log ((1 + Real.log x : ℝ) : ℂ)))‖
          ≤ (C * x * (1 + Real.log x) ^ (-γ)) / x ^ 2 *
              (((1 + (‖η₀‖ + ε)) / δ + 1) * (1 + Real.log x) ^ (δ - σ)) :=
            mul_le_mul (div_le_div_of_nonneg_right (herr x hx1) (by positivity)) h1
              (norm_nonneg _) (by positivity)
        _ = C * ((1 + (‖η₀‖ + ε)) / δ + 1) * (x * (1 + Real.log x) ^ (σ + γ - δ))⁻¹ := by
            have hadd : (1 + Real.log x) ^ (-γ) * (1 + Real.log x) ^ (δ - σ) =
                ((1 + Real.log x) ^ (σ + γ - δ))⁻¹ := by
              rw [← Real.rpow_add hl, ← Real.rpow_neg hl.le]
              congr 1; ring
            calc (C * x * (1 + Real.log x) ^ (-γ)) / x ^ 2 *
                  (((1 + (‖η₀‖ + ε)) / δ + 1) * (1 + Real.log x) ^ (δ - σ))
                = C * ((1 + (‖η₀‖ + ε)) / δ + 1) *
                    (x⁻¹ * ((1 + Real.log x) ^ (-γ) * (1 + Real.log x) ^ (δ - σ))) := by
                  field_simp [hx0.ne']
              _ = C * ((1 + (‖η₀‖ + ε)) / δ + 1) * (x * (1 + Real.log x) ^ (σ + γ - δ))⁻¹ := by
                  rw [hadd, mul_inv]
    · -- Pointwise derivative of `regularIntegrand h S · x`
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x) η _
      have hl : 0 < 1 + Real.log x := logBase_pos' hx.le
      have hne : ((1 + Real.log x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
      have hd1 : HasDerivAt (fun z : ℂ => ((1 + Real.log x : ℝ) : ℂ) ^ (-z))
          (-(((1 + Real.log x : ℝ) : ℂ) ^ (-η) * Complex.log ((1 + Real.log x : ℝ) : ℂ))) η := by
        have h := (Complex.hasStrictDerivAt_const_cpow (Or.inl hne)).hasDerivAt.comp η (hasDerivAt_neg η)
        refine h.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun z : ℂ => ((1 + Real.log x : ℝ) : ℂ) ^ (-z - 1))
          (-(((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) * Complex.log ((1 + Real.log x : ℝ) : ℂ))) η := by
        have h := (Complex.hasStrictDerivAt_const_cpow (Or.inl hne)).hasDerivAt.comp η
          ((hasDerivAt_neg η).sub_const 1)
        refine h.congr_deriv ?_; ring
      have hd3 : HasDerivAt (fun z : ℂ => z * ((1 + Real.log x : ℝ) : ℂ) ^ (-z - 1))
          (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) -
            η * (((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) * Complex.log ((1 + Real.log x : ℝ) : ℂ))) η := by
        have h := (hasDerivAt_id η).mul hd2
        refine h.congr_deriv ?_; simp only [id_eq]; ring
      exact (hd1.add hd3).const_mul (((countError h S x : ℝ) : ℂ) / ((x : ℂ) ^ 2))
  exact ((hHasDeriv.const_add (h : ℂ)).differentiableAt).differentiableWithinAt

private lemma hasDerivAt_inv_x_cpow_log {η : ℂ} {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (fun t : ℝ => -(((t : ℂ) * ((1 + Real.log t : ℝ) : ℂ) ^ η)⁻¹))
      ((((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) /
        ((x : ℂ) ^ 2)) x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < 1 + Real.log x := logBase_pos' hx
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hlC : ((1 + Real.log x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hpow : HasDerivAt (fun t : ℝ => ((1 + Real.log t : ℝ) : ℂ) ^ (-η))
      (-η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) * ((x⁻¹ : ℝ) : ℂ)) x :=
    hasDerivAt_cpow_logBase hx (-η)
  have hinv : HasDerivAt (fun t : ℝ => ((t : ℂ)⁻¹)) (-(x : ℂ)⁻¹ ^ 2) x := by
    have h : HasDerivAt (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) ((-(x ^ 2)⁻¹ : ℝ) : ℂ) x :=
      (hasDerivAt_inv hx0.ne').ofReal_comp
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => (Complex.ofReal_inv t).symm)).congr_deriv ?_
    push_cast; rw [inv_pow]
  have hprod : HasDerivAt (fun t : ℝ => -(((t : ℂ)⁻¹) * ((1 + Real.log t : ℝ) : ℂ) ^ (-η)))
      (-((-(x : ℂ)⁻¹ ^ 2) * ((1 + Real.log x : ℝ) : ℂ) ^ (-η) +
        (x : ℂ)⁻¹ * (-η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) * ((x⁻¹ : ℝ) : ℂ)))) x :=
    (hinv.mul hpow).neg
  have hfun : (fun t : ℝ => -(((t : ℂ) * ((1 + Real.log t : ℝ) : ℂ) ^ η)⁻¹)) =ᶠ[𝓝 x]
      (fun t : ℝ => -(((t : ℂ)⁻¹) * ((1 + Real.log t : ℝ) : ℂ) ^ (-η))) := by
    filter_upwards [Ioi_mem_nhds hx0] with t ht
    rw [mul_inv, Complex.cpow_neg]
  refine (hprod.congr_of_eventuallyEq hfun).congr_deriv ?_
  rw [Complex.ofReal_inv]
  field_simp [hxC]
  ring

/-- On each unit interval `[n, n + 1]` (`n ≥ 1`), `count S ⌊x⌋₊` is a.e. constant equal to `count S n`. -/
private lemma integral_regularIntegrand_unit (h : ℝ) (S : Set ℕ) (η : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), regularIntegrand h S η x =
      (count S n : ℂ) *
        ((((n : ℝ) : ℂ) * ((1 + Real.log (n : ℝ) : ℝ) : ℂ) ^ η)⁻¹ -
         ((((n + 1 : ℕ) : ℝ) : ℂ) * ((1 + Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ η)⁻¹) -
      (h : ℂ) *
        (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          (((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) / (x : ℂ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  let g : ℝ → ℂ := fun x =>
    (((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) / ((x : ℂ) ^ 2)
  have hg_cont : ContinuousOn g (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [uIcc_of_le hle]
    intro x hx
    have hx1 : 1 ≤ x := hn1.trans hx.1
    have hx0 : 0 < x := by linarith
    have hl : 0 < 1 + Real.log x := logBase_pos' hx1
    have hc1 : ContinuousAt (fun t : ℝ => ((1 + Real.log t : ℝ) : ℂ) ^ (-η)) x :=
      continuousAt_cpow_logBase hx1 (-η)
    have hc2 : ContinuousAt (fun t : ℝ => ((1 + Real.log t : ℝ) : ℂ) ^ (-η - 1)) x :=
      continuousAt_cpow_logBase hx1 (-η - 1)
    have hc3 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ 2) x :=
      (Complex.continuous_ofReal.continuousAt).pow 2
    exact ((hc1.add (hc2.const_mul η)).div hc3 (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx0.ne'))).continuousWithinAt
  have hg_int : IntervalIntegrable g volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    hg_cont.intervalIntegrable
  have hg_eval : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), g x =
      ((((n : ℝ) : ℂ) * ((1 + Real.log (n : ℝ) : ℝ) : ℂ) ^ η)⁻¹ -
       ((((n + 1 : ℕ) : ℝ) : ℂ) * ((1 + Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ η)⁻¹) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -(((t : ℂ) * ((1 + Real.log t : ℝ) : ℂ) ^ η)⁻¹))
      (f' := g)
      (fun x hx => by
        rw [uIcc_of_le hle] at hx
        exact hasDerivAt_inv_x_cpow_log (hn1.trans hx.1))
      hg_int
    rw [hftc]; ring
  have hxg_cont : ContinuousOn (fun x : ℝ => (x : ℂ) * g x) (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    (Complex.continuous_ofReal.continuousOn).mul hg_cont
  have hxg_int : IntervalIntegrable (fun x : ℝ => (x : ℂ) * g x) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    hxg_cont.intervalIntegrable
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ) →
      regularIntegrand h S η x = (count S n : ℂ) * g x - (h : ℂ) * ((x : ℂ) * g x) := by
    have hmeas : ({((n + 1 : ℕ) : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton _
    filter_upwards [hmeas] with x hxne hxmem
    rw [uIoc_of_le hle] at hxmem
    have hx_lt : x < ((n + 1 : ℕ) : ℝ) := lt_of_le_of_ne hxmem.2 hxne
    have hfl : ⌊x⌋₊ = n := Nat.floor_eq_iff (by linarith [hxmem.1]) |>.mpr ⟨hxmem.1.le, by simpa using hx_lt⟩
    unfold regularIntegrand countError g
    rw [hfl]
    push_cast
    ring
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_sub (hg_int.const_mul _) (hxg_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hg_eval]
  congr 2
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hle] at hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
  dsimp [g]
  field_simp [hx0]

private lemma integral_log_tail_unit {η : ℂ} (hre : 1 < η.re) {b : ℝ} (hb : 1 ≤ b) :
    ∫ x in (1 : ℝ)..b,
      (((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) / (x : ℂ) =
      (1 - ((1 + Real.log b : ℝ) : ℂ) ^ (1 - η)) / (η - 1) +
        (1 - ((1 + Real.log b : ℝ) : ℂ) ^ (-η)) := by
  have hne : η - 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hderiv : ∀ x ∈ uIcc (1 : ℝ) b,
      HasDerivAt (fun t : ℝ =>
        -((1 + Real.log t : ℝ) : ℂ) ^ (1 - η) / (η - 1) - ((1 + Real.log t : ℝ) : ℂ) ^ (-η))
        ((((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) / (x : ℂ)) x := by
    intro x hx
    rw [uIcc_of_le hb] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hl : 0 < 1 + Real.log x := logBase_pos' hx.1
    have hd1 : HasDerivAt (fun t : ℝ => -(((1 + Real.log t : ℝ) : ℂ) ^ (1 - η)) / (η - 1))
        (-((1 - η) * ((1 + Real.log x : ℝ) : ℂ) ^ (1 - η - 1) * ((x⁻¹ : ℝ) : ℂ)) / (η - 1)) x :=
      ((hasDerivAt_cpow_logBase hx.1 (1 - η)).neg).div_const (η - 1)
    have hd2 : HasDerivAt (fun t : ℝ => ((1 + Real.log t : ℝ) : ℂ) ^ (-η))
        ((-η) * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1) * ((x⁻¹ : ℝ) : ℂ)) x :=
      hasDerivAt_cpow_logBase hx.1 (-η)
    refine (hd1.sub hd2).congr_deriv ?_
    rw [show 1 - η - 1 = -η by ring, Complex.ofReal_inv]
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    field_simp [hne, hxC]
    ring
  have hcont : ContinuousOn (fun x : ℝ =>
      (((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) / (x : ℂ))
      (uIcc (1 : ℝ) b) := by
    rw [uIcc_of_le hb]
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hl : 0 < 1 + Real.log x := logBase_pos' hx.1
    exact ((continuousAt_cpow_logBase hx.1 (-η)).add
      ((continuousAt_cpow_logBase hx.1 (-η - 1)).const_mul η)).div
      Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr hx0.ne') |>.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [Real.log_one, add_zero, Complex.ofReal_one, Complex.one_cpow]
  field_simp [hne]
  ring

/-- **Paper 09, Theorem `thm:regular` (Part 2 — Identity `F_S(η) = M_η(S) - h / (η - 1)` for `Re η > 1`):** -/
theorem regular_part_eq_sub_pole {h γ C : ℝ} {S : Set ℕ} {η : ℂ}
    (hγ : 0 < γ) (hC : 0 ≤ C)
    (herr : ∀ x ≥ 1, |countError h S x| ≤ C * x * (1 + Real.log x) ^ (-γ))
    (hre : 1 < η.re) :
    regularPart h S η = complexDirichletMass η S - (h : ℂ) / (η - 1) := by
  have hint : IntegrableOn (regularIntegrand h S η) (Ioi (1 : ℝ)) volume :=
    regularIntegrand_integrable hγ hC herr (by linarith)
  have hlim_int : Tendsto (fun N : ℕ => ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), regularIntegrand h S η x)
      atTop (𝓝 (∫ x in Ioi (1 : ℝ), regularIntegrand h S η x)) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) (μ := volume) hint
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [Function.comp_def] using h1
  -- Compute finite integral `∫_1^{N+1}` by telescoping `integral_regularIntegrand_unit`.
  let wC : ℕ → ℂ := fun k => ((((k : ℝ) : ℂ) * ((1 + Real.log (k : ℝ) : ℝ) : ℂ) ^ η)⁻¹)
  have htele : ∀ N : ℕ,
      ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), regularIntegrand h S η x =
        (∑ k ∈ Finset.Icc 1 N, if k ∈ S then wC k else 0) -
        (count S N : ℂ) * wC (N + 1) -
        (h : ℂ) * ((1 - ((1 + Real.log ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (1 - η)) / (η - 1) +
          (1 - ((1 + Real.log ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-η))) := by
    intro N
    have hsplit : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), regularIntegrand h S η x =
        ∑ k ∈ Finset.range N, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), regularIntegrand h S η x := by
      induction N with
      | zero => simp
      | succ k ih =>
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
        have hk2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show k + 1 ≤ k + 2 by omega)
        have hint_k : IntervalIntegrable (regularIntegrand h S η) volume (1 : ℝ) ((k + 1 : ℕ) : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hk1).mpr (hint.mono_set (fun x hx => hx.1))
        have hint_step : IntervalIntegrable (regularIntegrand h S η) volume
            ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hk2).mpr
            (hint.mono_set (fun x hx => lt_of_le_of_lt hk1 hx.1))
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_k hint_step, ih,
          Finset.sum_range_succ]
    rw [hsplit]
    have hunit : ∀ k ∈ Finset.range N,
        ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), regularIntegrand h S η x =
          (count S (k + 1) : ℂ) * (wC (k + 1) - wC (k + 2)) -
          (h : ℂ) * (∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ),
            (((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) / (x : ℂ)) :=
      fun k _ => integral_regularIntegrand_unit h S η (k + 1) (by omega)
    rw [Finset.sum_congr rfl hunit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hlogsum : ∑ k ∈ Finset.range N,
        ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ),
          (((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) / (x : ℂ) =
        (1 - ((1 + Real.log ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (1 - η)) / (η - 1) +
          (1 - ((1 + Real.log ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-η)) := by
      have hcomb : ∀ M : ℕ, ∑ k ∈ Finset.range M,
          ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ),
            (((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) / (x : ℂ) =
          ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ),
            (((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) / (x : ℂ) := by
        intro M
        induction M with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have hcont : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
              IntervalIntegrable (fun x : ℝ =>
                (((1 + Real.log x : ℝ) : ℂ) ^ (-η) + η * ((1 + Real.log x : ℝ) : ℂ) ^ (-η - 1)) / (x : ℂ))
                volume a b := by
            intro a b ha hab
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le hab]
            intro x hx
            have hx0 : 0 < x := by linarith [hx.1]
            have hl : 0 < 1 + Real.log x := logBase_pos' (ha.trans hx.1)
            exact ((continuousAt_cpow_logBase (ha.trans hx.1) (-η)).add
              ((continuousAt_cpow_logBase (ha.trans hx.1) (-η - 1)).const_mul η)).div
              Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr hx0.ne') |>.continuousWithinAt
          exact intervalIntegral.integral_add_adjacent_intervals
            (hcont 1 ((k + 1 : ℕ) : ℝ) le_rfl (by exact_mod_cast (show 1 ≤ k + 1 by omega)))
            (hcont ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)
              (by exact_mod_cast (show 1 ≤ k + 1 by omega))
              (by exact_mod_cast (show k + 1 ≤ k + 2 by omega)))
      rw [hcomb N, integral_log_tail_unit hre (by exact_mod_cast (show 1 ≤ N + 1 by omega))]
    rw [hlogsum]
    congr 1
    -- Algebraic summation by parts for `count S (k + 1) * (wC (k + 1) - wC (k + 2))`.
    have habp : ∀ M : ℕ,
        ∑ k ∈ Finset.range M, (count S (k + 1) : ℂ) * (wC (k + 1) - wC (k + 2)) =
          (∑ k ∈ Finset.Icc 1 M, if k ∈ S then wC k else 0) - (count S M : ℂ) * wC (M + 1) := by
      intro M
      induction M with
      | zero => simp [count]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc, Finset.sum_insert hnotmem]
        have hcount : (count S (k + 1) : ℂ) = (count S k : ℂ) + (if k + 1 ∈ S then 1 else 0) := by
          unfold count
          rw [hIcc, Finset.filter_insert]
          by_cases hk : k + 1 ∈ S
          · simp [hk, Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1)]
          · simp [hk]
        rw [hcount]
        split_ifs <;> ring
    exact habp N
  -- Now take `N → ∞`:
  -- 1. `∑_{k=1}^N 1_S(k) wC k → complexDirichletMass η S`
  have hs_wC : Summable (fun n : ℕ+ => if (n : ℕ) ∈ S then wC n else 0) := by
    have hnorm : Summable (fun n : ℕ => dWeight η.re n) := summable_dWeight hre
    refine (Equiv.pnatEquivNat.symm.summable_iff).mp ?_
    refine Summable.of_norm_bounded (g := fun n => dWeight η.re n) hnorm (fun n => ?_)
    change ‖if n + 1 ∈ S then wC (n + 1) else 0‖ ≤ dWeight η.re n
    split_ifs
    · dsimp [wC, dWeight, dKernel]
      rw [norm_inv, norm_mul, Complex.norm_natCast,
        norm_cpow_logBase (by exact_mod_cast (show 1 ≤ n + 1 by omega))]
      push_cast; rw [add_comm (n : ℝ) 1]
    · rw [norm_zero]; exact (dWeight_pos η.re n).le
  have hlim_sum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, if k ∈ S then wC k else 0)
      atTop (𝓝 (complexDirichletMass η S)) := by
    have hsNat := (Equiv.pnatEquivNat.symm.summable_iff).mpr hs_wC
    have ht := hsNat.hasSum.tendsto_sum_nat
    have heq_tsum : (∑' n : ℕ, if n + 1 ∈ S then wC (n + 1) else 0) = complexDirichletMass η S := by
      unfold complexDirichletMass
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      rfl
    change Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, if i + 1 ∈ S then wC (i + 1) else 0)
      atTop (𝓝 (∑' n : ℕ, if n + 1 ∈ S then wC (n + 1) else 0)) at ht
    rw [heq_tsum] at ht
    refine ht.congr (fun N => ?_)
    apply Finset.sum_bij (fun i _ => i + 1)
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
    · intro _ _ _ _ h; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intros; rfl
  -- 2. `(count S N : ℂ) * wC (N + 1) → 0`
  have hlim_bdry : Tendsto (fun N : ℕ => (count S N : ℂ) * wC (N + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlog : Tendsto (fun N : ℕ => 1 + Real.log ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hr := (tendsto_rpow_neg_atTop (show 0 < η.re by linarith)).comp hlog
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hr
    rw [norm_mul, Complex.norm_natCast]
    have hleN : count S N ≤ N + 1 := by
      have h1 : count S N ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      simp only [Nat.card_Icc] at h1; omega
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hl1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
    dsimp [wC]
    rw [norm_inv, norm_mul, Complex.norm_natCast,
      norm_cpow_logBase hl1]
    change (count S N : ℝ) * (((N + 1 : ℕ) : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ η.re)⁻¹ ≤
      (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ (-η.re)
    rw [Real.rpow_neg (logBase_pos' hl1).le]
    have hdiv : (count S N : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hN1_pos).mpr (by exact_mod_cast hleN)
    calc (count S N : ℝ) * (((N + 1 : ℕ) : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ η.re)⁻¹
        = ((count S N : ℝ) / ((N + 1 : ℕ) : ℝ)) * ((1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ η.re)⁻¹ := by
          field_simp [hN1_pos.ne']
      _ ≤ 1 * ((1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ η.re)⁻¹ :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = ((1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ η.re)⁻¹ := one_mul _
  -- 3. Tail powers `(1 + log (N+1))^(1-η) → 0` and `(1 + log (N+1))^(-η) → 0`.
  have hpow1 : Tendsto (fun N : ℕ => ((1 + Real.log ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (1 - η))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlog : Tendsto (fun N : ℕ => 1 + Real.log ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hr := (tendsto_rpow_neg_atTop (show 0 < η.re - 1 by linarith)).comp hlog
    refine hr.congr (fun N => ?_)
    rw [norm_cpow_logBase (by exact_mod_cast (show 1 ≤ N + 1 by omega))]
    simp [sub_eq_neg_add, add_comm]
  have hpow2 : Tendsto (fun N : ℕ => ((1 + Real.log ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-η))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlog : Tendsto (fun N : ℕ => 1 + Real.log ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hr := (tendsto_rpow_neg_atTop (show 0 < η.re by linarith)).comp hlog
    refine hr.congr (fun N => ?_)
    rw [norm_cpow_logBase (by exact_mod_cast (show 1 ≤ N + 1 by omega))]
    simp
  have hlim_rhs : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.Icc 1 N, if k ∈ S then wC k else 0) -
      (count S N : ℂ) * wC (N + 1) -
      (h : ℂ) * ((1 - ((1 + Real.log ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (1 - η)) / (η - 1) +
        (1 - ((1 + Real.log ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-η))))
      atTop (𝓝 (complexDirichletMass η S - 0 - (h : ℂ) * ((1 - 0) / (η - 1) + (1 - 0)))) :=
    (hlim_sum.sub hlim_bdry).sub ((((tendsto_const_nhds.sub hpow1).div_const (η - 1)).add
      (tendsto_const_nhds.sub hpow2)).const_mul (h : ℂ))
  have heq_lim := tendsto_nhds_unique (hlim_int.congr htele) hlim_rhs
  unfold regularPart
  rw [heq_lim]
  ring

/-- For real `η > 1`, `complexDirichletMass (η : ℂ) S = (dirichletMass η S : ℂ)`. -/
private lemma complexDirichletMass_ofReal {η : ℝ} (S : Set ℕ) :
    complexDirichletMass (η : ℂ) S = (dirichletMass η S : ℂ) := by
  unfold complexDirichletMass dirichletMass
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  by_cases hn : (n : ℕ) ∈ S
  · simp only [hn, ↓reduceIte, dirWeight]
    have hl : 0 ≤ 1 + Real.log (n : ℝ) := (logBase_pos' (by exact_mod_cast n.2)).le
    rw [← Complex.ofReal_cpow hl]
    push_cast; rfl
  · simp [hn]

/-- **Paper 09, Theorem `thm:regular` (Part 3 — Second-order supercritical distance expansion):**
Given `|countError h basin x| ≤ C * x * (1 + log x)^(-γ)` with `h > 0, γ > 0`, letting
`κ_B = (regularPart h basin 1).re`, the squared Cartier basin distance satisfies
`cartierDistSq (1 + ε) = ε / h - (κ_B / h^2) * ε^2 + O(ε^3)` as `ε ↓ 0`. -/
theorem cartier_dist_sq_second_order {h γ C : ℝ}
    (hh : 0 < h) (hγ : 0 < γ) (hC : 0 ≤ C)
    (herr : ∀ x ≥ 1, |countError h basin x| ≤ C * x * (1 + Real.log x) ^ (-γ)) :
    let κB := (regularPart h basin 1).re
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun ε : ℝ => cartierDistSq (1 + ε) - (ε / h - (κB / h ^ 2) * ε ^ 2))
      (fun ε : ℝ => ε ^ 3) := by
  intro κB
  -- `regularPart h basin` is analytic/differentiable at `1`, so `F(1 + ε) = F(1) + O(ε)` on `𝓝 0`.
  have hdiff : DifferentiableOn ℂ (regularPart h basin) {η : ℂ | 1 - γ < η.re} :=
    holomorphic_regular_part_continuation hγ hC herr
  have hopen : IsOpen {η : ℂ | 1 - γ < η.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (1 : ℂ) ∈ {η : ℂ | 1 - γ < η.re} := by simp; linarith
  have hda : DifferentiableAt ℂ (regularPart h basin) 1 := hdiff.differentiableAt (hopen.mem_nhds hmem)
  -- Real restriction `f(ε) := (regularPart h basin (1 + ε)).re` is differentiable at `0`.
  have hre_shift : ∀ {G : ℂ → ℂ}, DifferentiableAt ℂ G 1 →
      DifferentiableAt ℝ (fun ε : ℝ => (G ((1 + ε : ℝ) : ℂ)).re) 0 := by
    intro G hG
    have hdR : HasDerivAt (fun t : ℝ => G (t : ℂ)) (deriv G 1) (1 + (0 : ℝ)) := by
      simpa using hG.hasDerivAt.comp_ofReal
    have hadd : HasDerivAt (fun ε : ℝ => 1 + ε) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hc := hdR.scomp (0 : ℝ) hadd
    exact Complex.reCLM.differentiableAt.comp (0 : ℝ) hc.differentiableAt
  let f : ℝ → ℝ := fun ε => (regularPart h basin ((1 + ε : ℝ) : ℂ)).re
  have hf_diff : DifferentiableAt ℝ f 0 := hre_shift hda
  have hf0 : f 0 = κB := by simp [f, κB]
  -- By differentiability of `f` at `0`, `f(ε) - κB = O(ε)` as `ε → 0`.
  have hf_bigO : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun ε => f ε - f 0) (fun ε => ε) := by
    simpa [sub_zero] using hf_diff.hasDerivAt.isBigO_sub
  rw [hf0] at hf_bigO
  obtain ⟨M, hM_ev⟩ := hf_bigO.bound
  -- For `ε > 0`, `dirichletMass (1 + ε) basin = h / ε + f ε`, so `cartierDistSq (1 + ε) = ε / (h + ε * f ε)`.
  have hmass_eq : ∀ ε : ℝ, 0 < ε → dirichletMass (1 + ε) basin = h / ε + f ε := by
    intro ε hε
    have h1 := regular_part_eq_sub_pole (η := ((1 + ε : ℝ) : ℂ)) hγ hC herr (by simp; linarith)
    rw [complexDirichletMass_ofReal] at h1
    have hre := congrArg Complex.re h1
    have hsub : ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) := by push_cast; ring
    rw [hsub, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re] at hre
    dsimp [f]
    linarith
  have hf_cont : ContinuousAt f 0 := hf_diff.continuousAt
  have hden_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), h / 2 ≤ h + ε * f ε ∧ |f ε| ≤ |κB| + 1 ∧
      ‖f ε - κB‖ ≤ M * ‖ε‖ := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), |f ε - κB| < 1 := by
      have := hf_cont.tendsto.eventually (Metric.ball_mem_nhds (f 0) zero_lt_one)
      filter_upwards [this] with ε hε
      simpa [hf0, Metric.mem_ball, Real.dist_eq] using hε
    have h2 : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), |ε| * (|κB| + 1) < h / 2 := by
      have ht : Tendsto (fun ε : ℝ => |ε| * (|κB| + 1)) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const (|κB| + 1)
      exact ht.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds hM_ev]
      with ε h1ε h2ε h3ε
    have hf_abs : |f ε| ≤ |κB| + 1 := by
      have := abs_sub_abs_le_abs_sub (f ε) κB
      linarith
    have hprod : |ε * f ε| ≤ h / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hf_abs (abs_nonneg ε)).trans h2ε.le
    exact ⟨by linarith [(abs_le.mp hprod).1], hf_abs, h3ε⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 / h) * (M / h + ((|κB| + 1) * |κB|) / h ^ 2), ?_⟩
  filter_upwards [hden_ev, self_mem_nhdsWithin] with ε ⟨hden, hf_abs, hdiff_f⟩ (hε : 0 < ε)
  rw [cartier_dist_sq_eq_inv_tsum (by linarith), hmass_eq ε hε]
  have hden_pos : 0 < h + ε * f ε := by linarith
  have hM_pos : 0 < h / ε + f ε := by
    rw [show h / ε + f ε = (h + ε * f ε) / ε by field_simp [hε.ne']]
    exact div_pos hden_pos hε
  have hident : (h / ε + f ε)⁻¹ - (ε / h - κB / h ^ 2 * ε ^ 2) =
      (ε ^ 2 / (h + ε * f ε)) * (-(f ε - κB) / h + (f ε * κB / h ^ 2) * ε) := by
    field_simp [hε.ne', hh.ne', hden_pos.ne']
    ring
  rw [hident, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (pow_pos hε 2), abs_of_pos hden_pos, abs_of_pos (pow_pos hε 3)]
  have hnum : |-(f ε - κB) / h + f ε * κB / h ^ 2 * ε| ≤
      (M / h + ((|κB| + 1) * |κB|) / h ^ 2) * ε := by
    have h1 : |-(f ε - κB) / h| ≤ (M / h) * ε := by
      rw [abs_div, abs_neg, abs_of_pos hh]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε] at hdiff_f
      calc |f ε - κB| / h ≤ (M * ε) / h := div_le_div_of_nonneg_right hdiff_f hh.le
        _ = (M / h) * ε := by ring
    have h2 : |f ε * κB / h ^ 2 * ε| ≤ ((|κB| + 1) * |κB| / h ^ 2) * ε := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (pow_pos hh 2), abs_of_pos hε]
      gcongr
    exact (abs_add_le _ _).trans (by linarith)
  have hinv_le : (h + ε * f ε)⁻¹ ≤ 2 / h := by
    rw [inv_eq_one_div, div_le_div_iff₀ hden_pos hh]
    linarith
  calc ε ^ 2 / (h + ε * f ε) * |-(f ε - κB) / h + f ε * κB / h ^ 2 * ε|
      = (h + ε * f ε)⁻¹ * (ε ^ 2 * |-(f ε - κB) / h + f ε * κB / h ^ 2 * ε|) := by ring
    _ ≤ (2 / h) * (ε ^ 2 * ((M / h + ((|κB| + 1) * |κB|) / h ^ 2) * ε)) :=
        mul_le_mul hinv_le (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity) (by positivity)
    _ = 2 / h * (M / h + (|κB| + 1) * |κB| / h ^ 2) * ε ^ 3 := by ring

/-! ## Part 3: Disjoint `3x - 1` Shell Sampler Floor (`rem:minus-shell-floor`) -/

/-- **Paper 09, Remark `rem:minus-shell-floor` (Doubling-closed shell mass floor):**
Let `S ⊆ ℕ` be closed under doubling (`∀ n ∈ S, 2 * n ∈ S`) and satisfy the eventual
prefix floor `count S N ≥ δ * N` for all `N ≥ N₀` (with `0 < δ ≤ 1`).
Choose `L ≥ 1` with `2^(-L) ≤ δ / 2`. Then for every `j` large enough that
`4^j ≥ N₀ * 2^L`, the shell `[4^j, 32 * 4^j)` contains at least
`(δ / (62 * L)) * (31 * 4^j)` elements of `S`, i.e. shell density `≥ δ / (62 * L)`. -/
theorem doubling_closed_shell_mass_floor {S : Set ℕ} {δ : ℝ} {N₀ L : ℕ}
    (hδ : 0 < δ)
    (hL : 1 ≤ L)
    (hL_bound : (1 : ℝ) / (2 : ℝ) ^ L ≤ δ / 2)
    (hdbl : ∀ n ∈ S, 2 * n ∈ S)
    (hpref : ∀ N ≥ N₀, δ * (N : ℝ) ≤ (count S N : ℝ)) :
    ∀ j : ℕ, N₀ * 2 ^ L ≤ 4 ^ j →
      (δ / (62 * (L : ℝ))) * (31 * (4 ^ j : ℝ)) ≤
        (((Finset.Ico (4 ^ j) (32 * 4 ^ j)).filter (· ∈ S)).card : ℝ) := by
  intro j hj
  have hS_pow : ∀ k n, n ∈ S → 2 ^ k * n ∈ S := by
    intro k
    induction k with
    | zero => intro n hn; simpa using hn
    | succ k ih =>
      intro n hn
      have h1 := hdbl (2 ^ k * n) (ih n hn)
      rwa [← mul_assoc, ← pow_succ'] at h1
  -- Set `X = 4^j`. The prefix `(0, X]` has `count S X ≥ δ * X`, while `(0, X / 2^L]` has at most `X / 2^L ≤ (δ/2) * X`.
  -- Hence the annulus `(X / 2^L, X]` contains at least `(δ / 2) * X` members of `S`.
  set X : ℕ := 4 ^ j
  have hX_ge_N0 : N₀ ≤ X := by
    have : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    nlinarith
  have h2L_pos : 0 < 2 ^ L := by positivity
  -- Partition `(X / 2^L, X]` into `L` dyadic bands `I_k = (X / 2^(k+1), X / 2^k]` for `0 ≤ k < L`.
  -- Wait: for each `n ∈ S` with `X / 2^(k+1) < n ≤ X / 2^k` (more cleanly, `2^k * n ∈ (X / 2, X]`, so `2^(k+1) * n ∈ (X, 2*X] ⊆ [X, 32*X)`!).
  -- Let `A = Finset.Ioc (X / 2 ^ L) X` filtered by `S`.
  let A : Finset ℕ := (Finset.Ioc (X / 2 ^ L) X).filter (· ∈ S)
  have hA_card : (δ / 2) * (X : ℝ) ≤ (A.card : ℝ) := by
    have hprefX := hpref X hX_ge_N0
    have hsplit : (Finset.Icc 1 X).filter (· ∈ S) ⊆
        (Finset.Icc 1 (X / 2 ^ L)) ∪ A := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc, A]
      by_cases hle : n ≤ X / 2 ^ L
      · exact Or.inl ⟨hn.1.1, hle⟩
      · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    have hcard_le : count S X ≤ (Finset.Icc 1 (X / 2 ^ L)).card + A.card := by
      unfold count
      exact (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have hhead : (Finset.Icc 1 (X / 2 ^ L)).card = X / 2 ^ L := by simp
    have hdiv_le : ((X / 2 ^ L : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ L := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ L)]
      exact_mod_cast Nat.div_mul_le_self X (2 ^ L)
    have hhead_le : ((X / 2 ^ L : ℕ) : ℝ) ≤ (δ / 2) * (X : ℝ) := by
      calc ((X / 2 ^ L : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ L := hdiv_le
        _ = (1 / (2 : ℝ) ^ L) * (X : ℝ) := by ring
        _ ≤ (δ / 2) * (X : ℝ) := mul_le_mul_of_nonneg_right hL_bound (Nat.cast_nonneg _)
    have hcast : (count S X : ℝ) ≤ ((X / 2 ^ L : ℕ) : ℝ) + (A.card : ℝ) := by
      rw [← hhead]; exact_mod_cast hcard_le
    linarith
  -- Every `n ∈ A` satisfies `X < 2^L * n` and `n ≤ X`, so there is `k ∈ Finset.range L` with
  -- `X < 2^(k+1) * n ≤ 2 * X` (hence `2^(k+1) * n ∈ [X, 32 * X) ∩ S`!).
  let B : Finset ℕ := (Finset.Ico X (32 * X)).filter (· ∈ S)
  -- For each `k ∈ range L`, define `A_k = {n ∈ A | X ≤ 2^(k+1) * n ∧ 2^(k+1) * n < 2 * X}`.
  -- Actually `X < 2^(k+1) * n ≤ 2 * X` maps injectively into `B` (since `X < m ≤ 2 * X → X ≤ m < 32 * X`)!
  have hX_pos : 0 < X := by positivity
  let band (k : ℕ) : Finset ℕ := A.filter (fun n => X < 2 ^ (k + 1) * n ∧ 2 ^ (k + 1) * n ≤ 2 * X)
  have hcover : A ⊆ (Finset.range L).biUnion band := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc, A] at hn
    have hgt : X < 2 ^ L * n := by
      have hdiv := Nat.lt_mul_div_succ X h2L_pos
      have : X / 2 ^ L + 1 ≤ n := by omega
      calc X < 2 ^ L * (X / 2 ^ L + 1) := hdiv
        _ ≤ 2 ^ L * n := Nat.mul_le_mul_left _ this
    -- Take the least `m ≥ 1` with `X < 2^m * n`.
    have hex : ∃ m, X < 2 ^ m * n := ⟨L, hgt⟩
    let m := Nat.find hex
    have hm_gt : X < 2 ^ m * n := Nat.find_spec hex
    have hm_leL : m ≤ L := Nat.find_min' hex hgt
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero, one_mul] at hm_gt
      omega
    have hm_prev : 2 ^ (m - 1) * n ≤ X := by
      have := Nat.find_min hex (show m - 1 < m by omega)
      omega
    have hm_upper : 2 ^ m * n ≤ 2 * X := by
      rw [show m = (m - 1) + 1 by omega, pow_succ', mul_assoc]
      omega
    rw [Finset.mem_biUnion]
    refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [band, Finset.mem_filter, Finset.mem_Ioc, A]
    refine ⟨⟨hn.1, hn.2⟩, ?_, ?_⟩
    · rwa [show m - 1 + 1 = m by omega]
    · rwa [show m - 1 + 1 = m by omega]
  have hband_le : ∀ k ∈ Finset.range L, (band k).card ≤ B.card := by
    intro k _
    refine Finset.card_le_card_of_injOn (fun n => 2 ^ (k + 1) * n) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, band, Finset.mem_filter, A] at hn
      simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hS_pow (k + 1) n hn.1.2⟩
    · intro n₁ _ n₂ _ hmul
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (k + 1)) hmul
  have hA_le_LB : A.card ≤ L * B.card := by
    calc A.card ≤ ((Finset.range L).biUnion band).card := Finset.card_le_card hcover
      _ ≤ ∑ k ∈ Finset.range L, (band k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.range L, B.card := Finset.sum_le_sum hband_le
      _ = L * B.card := by simp
  have hcast : (A.card : ℝ) ≤ (L : ℝ) * (B.card : ℝ) := by exact_mod_cast hA_le_LB
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hXcast : (X : ℝ) = (4 : ℝ) ^ j := by dsimp [X]; push_cast; rfl
  have hsimp : δ / (62 * (L : ℝ)) * (31 * (4 : ℝ) ^ j) = (δ / 2) * (X : ℝ) / (L : ℝ) := by
    rw [← hXcast]; field_simp [hLpos.ne']; ring
  rw [hsimp, div_le_iff₀ hLpos]
  change (δ / 2) * (X : ℝ) ≤ (B.card : ℝ) * (L : ℝ)
  linarith

end Langlands.Paper09Completion
