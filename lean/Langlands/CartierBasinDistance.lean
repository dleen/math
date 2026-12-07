import Langlands.DirichletCartierRange
import Collatz.PredecessorDensity
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Distance to the Cartier range above the critical exponent

The component functional is represented by the reciprocal square-root weight
on its basin. Only the basin of one contributes to the projection of the
monomial at one. A one-sided Abel estimate suffices to detect any disjoint
positive-density basin.
-/

namespace Langlands.CartierBasinDistance

open Filter Set Collatz Collatz.PredecessorDensity DirichletCartierRange CartierFluxCost
open scoped BigOperators Topology ComplexOrder Classical InnerProductSpace ENNReal

/-- The sum of the reciprocal Dirichlet weights of the positive members of `S`. -/
noncomputable def dirichletMass (η : ℝ) (S : Set ℕ) : ℝ :=
  ∑' n : ℕ+, if (n : ℕ) ∈ S then (dirWeight η n)⁻¹ else 0

/-- The indicator-series convention agrees with summation over the positive subtype. -/
theorem dirichletMass_eq_tsum_subtype (η : ℝ) (S : Set ℕ) :
    dirichletMass η S =
      ∑' n : {n : ℕ+ // (n : ℕ) ∈ S}, (dirWeight η n.1.1)⁻¹ := by
  let T : Set ℕ+ := {n | (n : ℕ) ∈ S}
  let f : ℕ+ → ℝ := fun n => (dirWeight η n.1)⁻¹
  change dirichletMass η S = ∑' n : T, f n
  rw [tsum_subtype T f, dirichletMass]
  apply tsum_congr
  intro n
  by_cases hn : (n : ℕ) ∈ S
  · simp [T, f, hn]
    rfl
  · simp [T, f, hn]

private noncomputable def kernel (η x : ℝ) : ℝ := (x * (1 + Real.log x) ^ η)⁻¹

private lemma logBase_pos {x : ℝ} (hx : 1 ≤ x) : 0 < 1 + Real.log x :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hx)

private lemma kernel_pos (η : ℝ) {x : ℝ} (hx : 1 ≤ x) : 0 < kernel η x :=
  inv_pos.mpr (mul_pos (by linarith) (Real.rpow_pos_of_pos (logBase_pos hx) _))

private lemma antitone_kernel {η : ℝ} (hη : 1 < η) : AntitoneOn (kernel η) (Ici 1) := by
  intro a ha b hb hab
  have ha' : 1 ≤ a := ha
  have hb' : 1 ≤ b := hb
  apply inv_anti₀ (mul_pos (by linarith) (Real.rpow_pos_of_pos (logBase_pos ha') _))
  apply mul_le_mul hab _ (Real.rpow_nonneg (logBase_pos ha').le _) (by linarith)
  exact Real.rpow_le_rpow (logBase_pos ha').le
    (add_le_add_right (Real.log_le_log (by linarith) hab) _) (by linarith)

private lemma integral_kernel {η b : ℝ} (hη : 1 < η) (hb : 1 ≤ b) :
    (∫ x in (1 : ℝ)..b, kernel η x) =
      (1 - (1 + Real.log b) ^ (1 - η)) / (η - 1) := by
  have hderiv (x : ℝ) (hx : x ∈ uIcc (1 : ℝ) b) :
      HasDerivAt (fun t : ℝ => (1 + Real.log t) ^ (1 - η) / (1 - η)) (kernel η x) x := by
    rw [uIcc_of_le hb] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hl := logBase_pos hx.1
    have hd := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hl.ne')).comp x
      ((Real.hasDerivAt_log hx0.ne').const_add 1)).div_const (1 - η)
    convert! hd using 1
    unfold kernel
    rw [show 1 - η - 1 = -η by ring, Real.rpow_neg hl.le]
    field_simp [hx0.ne', (Real.rpow_pos_of_pos hl η).ne', show 1 - η ≠ 0 by linarith]
  have hi : IntervalIntegrable (kernel η) MeasureTheory.volume 1 b :=
    ((antitone_kernel hη).mono (by rw [uIcc_of_le hb]; exact Icc_subset_Ici_self)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
  simp only [Real.log_one, add_zero, Real.one_rpow]
  field_simp [show 1 - η ≠ 0 by linarith, show η - 1 ≠ 0 by linarith]
  ring

private noncomputable def weight (η : ℝ) (n : ℕ) : ℝ := kernel η (1 + n)

private lemma weight_one (η : ℝ) : weight η 0 = 1 := by simp [weight, kernel]

private lemma weight_pos (η : ℝ) (n : ℕ) : 0 < weight η n :=
  kernel_pos η (le_add_of_nonneg_right (Nat.cast_nonneg n))

private lemma weight_antitone {η : ℝ} (hη : 1 < η) : Antitone (weight η) := by
  intro i j hij
  exact antitone_kernel hη
    (show (1 : ℝ) ≤ 1 + i from le_add_of_nonneg_right (Nat.cast_nonneg i))
    (show (1 : ℝ) ≤ 1 + j from le_add_of_nonneg_right (Nat.cast_nonneg j)) (by gcongr)

private lemma weight_upper {η : ℝ} (hη : 1 < η) (N : ℕ) :
    ∑ i ∈ Finset.range N, weight η i ≤ 1 + (η - 1)⁻¹ := by
  cases N with
  | zero => simp; positivity
  | succ N =>
    rw [Finset.sum_range_succ', weight_one]
    have hmono : AntitoneOn (kernel η) (Icc (1 : ℝ) (1 + (N : ℝ))) :=
      (antitone_kernel hη).mono Icc_subset_Ici_self
    have hi := hmono.sum_le_integral
    rw [integral_kernel hη (le_add_of_nonneg_right (Nat.cast_nonneg N) : (1 : ℝ) ≤ 1 + (N : ℝ))] at hi
    change (∑ i ∈ Finset.range N, weight η (i + 1)) ≤ _ at hi
    have hp := Real.rpow_nonneg (logBase_pos (le_add_of_nonneg_right (Nat.cast_nonneg N))).le (1 - η)
    rw [← one_div]
    have hh := hi.trans (div_le_div_of_nonneg_right
      (sub_le_self 1 hp) (sub_nonneg.mpr hη.le))
    linarith

private lemma summable_weight {η : ℝ} (hη : 1 < η) : Summable (weight η) :=
  summable_of_sum_range_le (fun n => (weight_pos η n).le) (weight_upper hη)

private lemma integral_tendsto {η : ℝ} (hη : 1 < η) :
    Tendsto (fun N : ℕ => ∫ x in (1 : ℝ)..(1 + (N : ℝ)), kernel η x)
      atTop (𝓝 (η - 1)⁻¹) := by
  have ht : Tendsto (fun N : ℕ => 1 + Real.log (1 + (N : ℝ))) atTop atTop :=
    (tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop).comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hr := (tendsto_rpow_neg_atTop (show 0 < η - 1 by linarith)).comp ht
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hr |>.div_const (η - 1)
  simp only [Function.comp_def, neg_sub, sub_zero, one_div] at h
  exact h.congr (fun N => (integral_kernel hη (le_add_of_nonneg_right (Nat.cast_nonneg N))).symm)

private lemma total_mass_bounds {η : ℝ} (hη : 1 < η) :
    (η - 1)⁻¹ ≤ ∑' n, weight η n ∧ ∑' n, weight η n ≤ 1 + (η - 1)⁻¹ := by
  have ht := (summable_weight hη).hasSum.tendsto_sum_nat
  refine ⟨le_of_tendsto_of_tendsto (integral_tendsto hη) ht
    (Eventually.of_forall fun N => ?_), le_of_tendsto' ht (weight_upper hη)⟩
  exact AntitoneOn.integral_le_sum ((antitone_kernel hη).mono Icc_subset_Ici_self)

private lemma tendsto_normalized_total :
    Tendsto (fun η : ℝ => (η - 1) * ∑' n, weight η n) (𝓝[>] 1) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (f := fun η : ℝ => (η - 1) * ∑' n, weight η n)
    (h := fun η : ℝ => 1 + (η - 1)) ?_ ?_ ?_
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds |>.sub_const 1)
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    have h := mul_le_mul_of_nonneg_left (total_mass_bounds hη).1 (sub_nonneg.mpr hη.le)
    rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hη.ne')] at h
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    have h := mul_le_mul_of_nonneg_left (total_mass_bounds hη).2 (sub_nonneg.mpr hη.le)
    rwa [mul_add, mul_one, mul_inv_cancel₀ (sub_ne_zero.mpr hη.ne'), add_comm] at h

private noncomputable def indicator (S : Set ℕ) (n : ℕ) : ℝ :=
  if n + 1 ∈ S then 1 else 0

private lemma mass_eq_tsum (η : ℝ) (S : Set ℕ) :
    dirichletMass η S = ∑' n, weight η n * indicator S n := by
  unfold dirichletMass
  rw [← Equiv.pnatEquivNat.symm.tsum_eq]
  apply tsum_congr
  intro n
  change (if n + 1 ∈ S then (dirWeight η (n + 1))⁻¹ else 0) = _
  by_cases hn : n + 1 ∈ S <;> simp [indicator, hn, weight, kernel, dirWeight, add_comm]

private lemma summable_mass {η : ℝ} (hη : 1 < η) (S : Set ℕ) :
    Summable (fun n : ℕ+ => if (n : ℕ) ∈ S then (dirWeight η n)⁻¹ else 0) := by
  apply (Equiv.pnatEquivNat.symm.summable_iff).mp
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_weight hη)
  · change 0 ≤ (if n + 1 ∈ S then (dirWeight η (n + 1))⁻¹ else 0)
    split_ifs
    · exact (inv_pos.mpr (dirWeight_pos η (by omega))).le
    · exact le_rfl
  · change (if n + 1 ∈ S then (dirWeight η (n + 1))⁻¹ else 0) ≤ weight η n
    split_ifs
    · simp [dirWeight, weight, kernel, add_comm]
    · exact (weight_pos η n).le

private lemma summable_weight_indicator {η : ℝ} (hη : 1 < η) (S : Set ℕ) :
    Summable (fun n => weight η n * indicator S n) :=
  Summable.of_nonneg_of_le
    (fun n => by unfold indicator; split_ifs <;> simp [(weight_pos η n).le])
    (fun n => by unfold indicator; split_ifs <;> simp [(weight_pos η n).le])
    (summable_weight hη)

/-- Positive members of `S` up to and including `N`. -/
noncomputable def count (S : Set ℕ) (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter (· ∈ S)).card

private lemma sum_indicator (S : Set ℕ) (N : ℕ) :
    ∑ i ∈ Finset.range N, indicator S i = count S N := by
  classical
  rw [count, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one]
  apply Finset.sum_bij (fun i _ => i + 1)
  · simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  · intro i j hi hj he
    omega
  · intro i hi
    have hh := Finset.mem_Icc.mp hi
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private lemma abel_comparison (f g g' : ℕ → ℝ) (hf : Antitone f) (hf₀ : ∀ i, 0 ≤ f i)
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

private lemma mass_lower_of_eventually_count {S : Set ℕ} {c : ℝ}
    (hc : ∀ᶠ N : ℕ in atTop, c * N ≤ count S N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η > 1, c * (∑' n, weight η n) - C ≤ dirichletMass η S := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hc
  let C := |c| * (N₀ : ℝ)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun η hη => ?_⟩
  let d := fun n : ℕ => if n = 0 then C else 0
  have hd : HasSum d C := hasSum_ite_eq 0 C
  have hwd : HasSum (fun n => weight η n * d n) C := by
    convert! hd using 1
    funext n
    by_cases hn : n = 0 <;> simp [d, hn, weight_one]
  have hf := (summable_weight hη).mul_right c
  have hcomp (N : ℕ) :
      ∑ i ∈ Finset.range N, (c - d i) ≤ ∑ i ∈ Finset.range N, indicator S i := by
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_eq_single 0 (s := Finset.range (N + 1)) (f := d)
          (fun i _ hi => if_neg hi) (by simp), sum_indicator]
      simp only [d, if_pos rfl]
      by_cases hN : N₀ ≤ N + 1
      · linarith [hN₀ _ hN]
      · have hle : ((N + 1 : ℕ) : ℝ) ≤ N₀ := by exact_mod_cast (show N + 1 ≤ N₀ by omega)
        have hh := mul_le_mul (le_abs_self c) hle (by positivity) (abs_nonneg c)
        rw [mul_comm]
        exact (sub_nonpos.mpr hh).trans (Nat.cast_nonneg _)
  have ht : Tendsto (fun N => ∑ i ∈ Finset.range N, weight η i * (c - d i))
      atTop (𝓝 (c * (∑' n, weight η n) - C)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [mul_comm c, ← tsum_mul_right]
    exact hf.hasSum.tendsto_sum_nat.sub hwd.tendsto_sum_nat
  rw [mass_eq_tsum]
  exact le_of_tendsto_of_tendsto ht (summable_weight_indicator hη S).hasSum.tendsto_sum_nat
    (Eventually.of_forall (abel_comparison _ _ _ (weight_antitone hη) (fun n => (weight_pos η n).le) hcomp))

private lemma eventually_lt_normalized_mass {S : Set ℕ} {c q : ℝ}
    (hc : ∀ᶠ N : ℕ in atTop, c * N ≤ count S N) (hq : q < c) :
    ∀ᶠ η : ℝ in 𝓝[>] 1, q < (η - 1) * dirichletMass η S := by
  obtain ⟨C, _, hC⟩ := mass_lower_of_eventually_count hc
  have ht : Tendsto (fun η : ℝ => c * ((η - 1) * ∑' n, weight η n) - (η - 1) * C)
      (𝓝[>] 1) (𝓝 c) := by
    have hη : Tendsto (fun η : ℝ => η - 1) (𝓝[>] 1) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds).sub_const 1
    simpa using (tendsto_normalized_total.const_mul c).sub (hη.mul_const C)
  filter_upwards [ht.eventually (Ioi_mem_nhds hq), self_mem_nhdsWithin] with η hl (hη : 1 < η)
  have h := mul_le_mul_of_nonneg_left (hC η hη) (sub_nonneg.mpr hη.le)
  exact (show q < c * ((η - 1) * ∑' n, weight η n) - (η - 1) * C from hl).trans_le
    (by linear_combination h)

private lemma indicator_add_compl (S : Set ℕ) (n : ℕ) :
    indicator S n + indicator Sᶜ n = 1 := by
  by_cases hn : n + 1 ∈ S <;> simp [indicator, hn]

private lemma count_add_compl (S : Set ℕ) (N : ℕ) :
    (count S N : ℝ) + count Sᶜ N = N := by
  rw [← sum_indicator, ← sum_indicator, ← Finset.sum_add_distrib]
  simp [indicator_add_compl]

private lemma mass_add_compl {η : ℝ} (hη : 1 < η) (S : Set ℕ) :
    dirichletMass η S + dirichletMass η Sᶜ = ∑' n, weight η n := by
  rw [mass_eq_tsum, mass_eq_tsum, ← (summable_weight_indicator hη S).tsum_add
    (summable_weight_indicator hη Sᶜ)]
  apply tsum_congr
  intro n
  rw [← mul_add, indicator_add_compl, mul_one]

private lemma mass_mono {η : ℝ} (hη : 1 < η) {S T : Set ℕ} (hST : S ⊆ T) :
    dirichletMass η S ≤ dirichletMass η T := by
  apply (summable_mass hη S).tsum_le_tsum _ (summable_mass hη T)
  intro n
  by_cases hn : (n : ℕ) ∈ S
  · rw [if_pos hn, if_pos (hST hn)]
  · rw [if_neg hn]
    split_ifs
    · exact (inv_pos.mpr (dirWeight_pos η n.2)).le
    · exact le_rfl

/-- Abel transfer of natural density to the normalized reciprocal Dirichlet mass. -/
theorem tendsto_normalized_dirichletMass {S : Set ℕ} {δ : ℝ}
    (hd : Tendsto (fun N : ℕ => (count S N : ℝ) / N) atTop (𝓝 δ)) :
    Tendsto (fun η => (η - 1) * dirichletMass η S) (𝓝[>] 1) (𝓝 δ) := by
  have lower (c : ℝ) (hc : c < δ) : ∀ᶠ N : ℕ in atTop, c * N ≤ count S N := by
    filter_upwards [hd.eventually (Ioi_mem_nhds hc), eventually_gt_atTop (0 : ℕ)] with N hN hN₀
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr hN₀)).mp hN).le
  have upper (c : ℝ) (hc : c < 1 - δ) : ∀ᶠ N : ℕ in atTop, c * N ≤ count Sᶜ N := by
    have ht : δ < 1 - c := by linarith
    filter_upwards [hd.eventually (Iio_mem_nhds ht), eventually_gt_atTop (0 : ℕ)] with N hN hN₀
    have hb := (div_lt_iff₀ (Nat.cast_pos.mpr hN₀)).mp hN
    linarith [count_add_compl S N]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₁ := eventually_lt_normalized_mass (lower (δ - ε / 2) (by linarith))
    (q := δ - ε) (by linarith)
  have h₂ := eventually_lt_normalized_mass (upper (1 - δ - ε / 4) (by linarith))
    (q := 1 - δ - ε / 2) (by linarith)
  filter_upwards [h₁, h₂, tendsto_normalized_total.eventually (Iio_mem_nhds
    (show (1 : ℝ) < 1 + ε / 2 by linarith)), self_mem_nhdsWithin] with η hl hu ht (hη : 1 < η)
  have hh := congrArg ((η - 1) * ·) (mass_add_compl hη S)
  rw [mul_add] at hh
  change (η - 1) * ∑' n, weight η n < 1 + ε / 2 at ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma eventually_reciprocal_lower {B C : Set ℕ} (hd : Disjoint B C)
    {c q : ℝ} (hc : c < 1) (hq₀ : 0 < q) (hq : q < (1 - c)⁻¹)
    (hB : ∃ n ∈ B, 0 < n)
    (hC : ∀ᶠ N : ℕ in atTop, c * N ≤ count C N) :
    ∀ᶠ η : ℝ in 𝓝[>] 1, q ≤ ((η - 1) * dirichletMass η B)⁻¹ := by
  have hgap : 1 - c < q⁻¹ := by
    have hq' : q < 1 / (1 - c) := by simpa only [one_div] using hq
    have hh := (lt_div_iff₀ (show 0 < 1 - c by linarith)).mp hq'
    rw [← one_div, lt_div_iff₀ hq₀]
    linarith only [hh]
  let ε := (q⁻¹ - (1 - c)) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have ht := tendsto_normalized_total.eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))
  have hl := eventually_lt_normalized_mass hC (q := c - ε) (by linarith)
  obtain ⟨n, hnB, hn⟩ := hB
  filter_upwards [ht, hl, self_mem_nhdsWithin] with η ht' hl' (hη : 1 < η)
  have hle : (η - 1) * dirichletMass η B ≤ (η - 1) * dirichletMass η Cᶜ :=
    mul_le_mul_of_nonneg_left
      (mass_mono hη (Set.disjoint_left.mp hd : B ⊆ Cᶜ)) (sub_nonneg.mpr hη.le)
  have hsum := congrArg ((η - 1) * ·) (mass_add_compl hη C)
  rw [mul_add] at hsum
  change (η - 1) * ∑' n, weight η n < 1 + ε at ht'
  have hbpos : 0 < dirichletMass η B := by
    have hh : 0 < (if ((⟨n, hn⟩ : ℕ+) : ℕ) ∈ B then (dirWeight η n)⁻¹ else 0) := by
      simpa [hnB] using inv_pos.mpr (dirWeight_pos η hn)
    exact hh.trans_le ((summable_mass hη B).le_tsum ⟨n, hn⟩ fun m _ => by
      split_ifs
      · exact (inv_pos.mpr (dirWeight_pos η m.2)).le
      · exact le_rfl)
  have hpos := mul_pos (sub_pos.mpr hη) hbpos
  have hbelow : (η - 1) * dirichletMass η B ≤ q⁻¹ := by dsimp [ε] at *; linarith
  simpa [inv_inv] using inv_anti₀ hpos hbelow

private lemma eventually_count_add_le {B C : Set ℕ} (hd : Disjoint B C) (N : ℕ) :
    (count B N : ℝ) + count C N ≤ N := by
  have hh : (count B N : ℝ) ≤ count Cᶜ N := by
    apply Nat.cast_le.mpr
    unfold count
    apply Finset.card_le_card
    intro n hn
    have hm := Finset.mem_filter.mp hn
    rw [@Finset.mem_filter _ (· ∈ Cᶜ) (fun a => Classical.propDecidable (a ∈ Cᶜ))]
    exact ⟨hm.1, Set.disjoint_left.mp hd hm.2⟩
  linarith [count_add_compl C N]

/-- A second disjoint basin of lower density at least `c₂` raises the
reciprocal-mass limit inferior above one. The liminf is taken in the extended reals. -/
theorem disjoint_basin_dist_limit_gt_one {B₁ B₂ : Set ℕ} (hdisj : Disjoint B₁ B₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : ∀ᶠ N : ℕ in atTop, c₁ * N ≤ count B₁ N)
    (h₂ : ∀ d < c₂, ∀ᶠ N : ℕ in atTop, d * N ≤ count B₂ N) :
    1 < (1 - c₂)⁻¹ ∧
      (↑((1 - c₂)⁻¹) : EReal) ≤ liminf
        (fun η : ℝ => (↑(((η - 1) * dirichletMass η B₁)⁻¹) : EReal)) (𝓝[>] 1) := by
  have hcc : c₁ + c₂ ≤ 1 := by
    by_contra! h
    obtain ⟨d, hd, hd₂⟩ := exists_between (show 1 - c₁ < c₂ by linarith)
    obtain ⟨N, hn₁, hn₂, hn⟩ := (h₁.and ((h₂ d hd₂).and (eventually_gt_atTop (0 : ℕ)))).exists
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hn
    have hh : c₁ + d ≤ 1 := by
      apply le_of_mul_le_mul_right _ hN
      nlinarith [eventually_count_add_le hdisj N]
    linarith
  have hc₂' : c₂ < 1 := by linarith
  obtain ⟨N, hn₁, hn⟩ := (h₁.and (eventually_gt_atTop (0 : ℕ))).exists
  have hb : ∃ n ∈ B₁, 0 < n := by
    have hpos : 0 < count B₁ N := by
      exact_mod_cast (mul_pos hc₁ (Nat.cast_pos.mpr hn)).trans_le hn₁
    obtain ⟨n, hnm⟩ := Finset.card_pos.mp hpos
    exact ⟨n, (Finset.mem_filter.mp hnm).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hnm).1).1⟩
  have hr : (1 : ℝ) < (1 - c₂)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (sub_pos.mpr hc₂')]
    linarith
  refine ⟨hr, ?_⟩
  rw [le_liminf_iff']
  intro a ha
  obtain ⟨q, haq, hq⟩ := EReal.exists_between_coe_real ha
  have hq' : q < (1 - c₂)⁻¹ := by exact_mod_cast hq
  let t := max q 1
  have ht : t < (1 - c₂)⁻¹ := max_lt hq' hr
  have ht₀ : 0 < t := zero_lt_one.trans_le (le_max_right _ _)
  have ht' : t < 1 / (1 - c₂) := by simpa only [one_div] using ht
  have hsmall : 1 - t⁻¹ < c₂ := by
    have hh := (lt_div_iff₀ (sub_pos.mpr hc₂')).mp ht'
    have h : 1 - c₂ < t⁻¹ := by
      rw [← one_div, lt_div_iff₀ ht₀]
      simpa [mul_comm] using hh
    linarith
  obtain ⟨d, hd, hd₂⟩ := exists_between hsmall
  have hd₁ : d < 1 := hd₂.trans hc₂'
  have htd : t < (1 - d)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (sub_pos.mpr hd₁)]
    have hh := mul_lt_mul_of_pos_left (show 1 - d < t⁻¹ by linarith) ht₀
    rwa [mul_inv_cancel₀ ht₀.ne'] at hh
  filter_upwards [eventually_reciprocal_lower hdisj hd₁ ht₀ htd hb (h₂ d hd₂)] with η he
  exact haq.le.trans (EReal.coe_le_coe_iff.mpr ((le_max_left q 1).trans he))

/-- The basin of one, with the ordinary Collatz clock. -/
def basin : Set ℕ := {n | ReachesOne n}

private lemma one_mem_basin : 1 ∈ basin := ⟨0, rfl⟩

private lemma mem_basin_iff_sameComp (n : ℕ+) : (n : ℕ) ∈ basin ↔ SameComp n.1 1 := by
  constructor
  · rintro ⟨j, hj⟩
    exact sameComp_of_collatz_iter n.2 hj
  · intro h
    exact step_reachesOne_of_shortcut_reachesOne (sameComp_one_iff_reachesOne.mp h)

private lemma shortcut_mem_basin (n : ℕ+) :
    ((shortcutStepPNat n : ℕ+) : ℕ) ∈ basin ↔ (n : ℕ) ∈ basin := by
  rw [mem_basin_iff_sameComp, mem_basin_iff_sameComp]
  have h : SameComp n.1 (shortcutStepPNat n).1 := ⟨1, 0, rfl⟩
  exact ⟨sameComp_trans h, sameComp_trans (sameComp_symm h)⟩

private noncomputable def scale (η : ℝ) (n : ℕ+) : ℝ := Real.sqrt (dirWeight η n.1)

private lemma scale_pos (η : ℝ) (n : ℕ+) : 0 < scale η n :=
  Real.sqrt_pos.mpr (dirWeight_pos η n.2)

private lemma scale_sq (η : ℝ) (n : ℕ+) : scale η n ^ 2 = dirWeight η n.1 :=
  Real.sq_sqrt (dirWeight_pos η n.2).le

private lemma scale_one (η : ℝ) : scale η 1 = 1 := by
  change Real.sqrt (dirWeight η 1) = 1
  simp [dirWeight]

private noncomputable def basinCoeff (η : ℝ) (n : ℕ+) : ℂ :=
  if (n : ℕ) ∈ basin then ((scale η n)⁻¹ : ℝ) else 0

private lemma norm_basinCoeff_sq (η : ℝ) (n : ℕ+) :
    ‖basinCoeff η n‖ ^ 2 = if (n : ℕ) ∈ basin then (dirWeight η n.1)⁻¹ else 0 := by
  by_cases hn : (n : ℕ) ∈ basin
  · simp [basinCoeff, hn, inv_pow, scale_sq]
  · simp [basinCoeff, hn]

/-- The basin functional represented in the unweighted `ℓ²` coordinates. -/
noncomputable def basinVector {η : ℝ} (hη : 1 < η) : L2N :=
  ⟨basinCoeff η, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_mass hη basin).congr fun n => by
      change (if (n : ℕ) ∈ basin then (dirWeight η n.1)⁻¹ else 0) = ‖basinCoeff η n‖ ^ 2
      rw [norm_basinCoeff_sq])⟩

private lemma basinVector_apply {η : ℝ} (hη : 1 < η) (n : ℕ+) :
    basinVector hη n = basinCoeff η n := rfl

private lemma norm_basinVector_sq {η : ℝ} (hη : 1 < η) :
    ‖basinVector hη‖ ^ 2 = dirichletMass η basin := by
  rw [norm_sq_eq_tsum_L2N, dirichletMass]
  apply tsum_congr
  intro n
  rw [basinVector_apply, norm_basinCoeff_sq]
  split_ifs <;> rfl

private lemma inner_monomial (η : ℝ) (n : ℕ+) (g : L2N) :
    ⟪dirMonomial η n, g⟫_ℂ = (scale η n : ℂ) * g n := by
  rw [dirMonomial, lp.inner_single_left]
  simp [scale, mul_comm]

private lemma inner_monomial_basin {η : ℝ} (hη : 1 < η) (n : ℕ+) :
    ⟪dirMonomial η n, basinVector hη⟫_ℂ = if (n : ℕ) ∈ basin then 1 else 0 := by
  rw [inner_monomial, basinVector_apply, basinCoeff]
  split_ifs
  · rw [Complex.ofReal_inv, mul_inv_cancel₀]
    exact_mod_cast (scale_pos η n).ne'
  · rw [mul_zero]

/-- The linear range of the Cartier difference operator. -/
noncomputable abbrev cartierRange (η : ℝ) : Submodule ℂ L2N :=
  LinearMap.range (subCartierOp η).toLinearMap

/-- The basin functional vanishes on the closed Cartier range. -/
theorem basinVector_mem_orthogonal {η : ℝ} (hη : 1 < η) :
    basinVector hη ∈ (cartierRange η).topologicalClosureᗮ := by
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  rintro _ ⟨u, rfl⟩
  let L : L2N →L[ℂ] ℂ := (innerSL ℂ (basinVector hη)).comp (subCartierOp η)
  have hm (n : ℕ+) : L (dirMonomial η n) = 0 := by
    change ⟪basinVector hη, subCartierOp η (dirMonomial η n)⟫_ℂ = 0
    rw [← inner_conj_symm]
    simp only [subCartierOp, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      cartierOp_dirMonomial, inner_sub_left, inner_monomial_basin hη, shortcut_mem_basin,
      sub_self, map_zero]
  have hs (n : ℕ+) : lp.single 2 n (u n) = (u n / (scale η n : ℂ)) • dirMonomial η n := by
    have hn : (scale η n : ℂ) ≠ 0 := by exact_mod_cast (scale_pos η n).ne'
    ext j
    simp only [dirMonomial_apply, lp.single_apply, Pi.single_apply, lp.coeFn_smul, Pi.smul_apply]
    by_cases hj : j = n
    · subst j
      simp only [↓reduceIte, smul_eq_mul]
      exact (div_mul_cancel₀ (u n) hn).symm
    · simp [hj]
  have hh := ((lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u).mapL L)
  have hL : L u = 0 := hh.unique (by simpa only [hs, map_smul, hm, smul_zero] using
    (hasSum_zero : HasSum (fun _ : ℕ+ => (0 : ℂ)) 0))
  rw [← inner_conj_symm]
  change starRingEnd ℂ (L u) = 0
  rw [hL, map_zero]

/-- The basin vector is fixed by the Hilbert adjoint of the Cartier operator. -/
theorem adjoint_cartierOp_basinVector {η : ℝ} (hη : 1 < η) :
    (cartierOp η).adjoint (basinVector hη) = basinVector hη := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h := (Submodule.mem_orthogonal _ _).mp (basinVector_mem_orthogonal hη)
    (subCartierOp η u) ((cartierRange η).le_topologicalClosure ⟨u, rfl⟩)
  simp only [subCartierOp, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, sub_eq_zero] at h
  exact h.symm

private lemma mass_basin_pos {η : ℝ} (hη : 1 < η) : 0 < dirichletMass η basin := by
  rw [← norm_basinVector_sq hη]
  apply pow_pos
  apply norm_pos_iff.mpr
  intro h
  have hh := inner_monomial_basin hη (1 : ℕ+)
  change ⟪dirMonomial η 1, basinVector hη⟫_ℂ = (if (1 : ℕ) ∈ basin then 1 else 0) at hh
  simp [h, one_mem_basin] at hh

private lemma inner_basin_of_orthogonal {η : ℝ} (hη : 1 < η) {g : L2N}
    (hg : g ∈ (cartierRange η)ᗮ) :
    ⟪basinVector hη, g⟫_ℂ = (dirichletMass η basin : ℂ) * g 1 := by
  have heq (n : ℕ+) (hn : (n : ℕ) ∈ basin) : (scale η n : ℂ) * g n = g 1 := by
    have h := (Submodule.mem_orthogonal _ _).mp hg _
      (dirMonomial_sub_mem_range_of_sameComp η (n := 1) ((mem_basin_iff_sameComp n).mp hn))
    simpa only [inner_sub_left, inner_monomial, scale_one, Complex.ofReal_one, one_mul,
      sub_eq_zero] using h
  rw [lp.inner_eq_tsum, dirichletMass, Complex.ofReal_tsum, ← tsum_mul_right]
  apply tsum_congr
  intro n
  by_cases hn : (n : ℕ) ∈ basin
  · have hp : (scale η n : ℂ) ≠ 0 := by exact_mod_cast (scale_pos η n).ne'
    simp only [basinVector_apply, basinCoeff, hn, ↓reduceIte, RCLike.inner_apply']
    change starRingEnd ℂ (((scale η n)⁻¹ : ℝ) : ℂ) * g n = _
    rw [Complex.conj_ofReal, Complex.ofReal_inv]
    have hw : (dirWeight η (n : ℕ) : ℂ) = (scale η n : ℂ) ^ 2 := by
      exact_mod_cast (scale_sq η n).symm
    rw [Complex.ofReal_inv, hw, ← heq n hn]
    field_simp
  · simp [basinVector_apply, basinCoeff, hn]

private noncomputable def residual {η : ℝ} (hη : 1 < η) : L2N :=
  (((dirichletMass η basin)⁻¹ : ℝ) : ℂ) • basinVector hη

private lemma residual_mem_orthogonal {η : ℝ} (hη : 1 < η) :
    residual hη ∈ (cartierRange η).topologicalClosureᗮ := by
  exact Submodule.smul_mem _ _ (basinVector_mem_orthogonal hη)

private lemma sub_residual_mem_closure {η : ℝ} (hη : 1 < η) :
    dirMonomial η 1 - residual hη ∈ (cartierRange η).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro g hg
  have hpos : (dirichletMass η basin : ℂ) ≠ 0 := by exact_mod_cast (mass_basin_pos hη).ne'
  rw [← inner_conj_symm, inner_sub_left, inner_monomial, scale_one, Complex.ofReal_one,
    one_mul, residual, inner_smul_left, inner_basin_of_orthogonal hη hg,
    Complex.conj_ofReal, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hpos,
    one_mul, sub_self, map_zero]

/-- The projection of the monomial at one subtracts the normalized basin vector. -/
theorem cartier_starProjection_dirMonomial_one {η : ℝ} (hη : 1 < η) :
    (cartierRange η).topologicalClosure.starProjection (dirMonomial η 1) =
      dirMonomial η 1 - (((dirichletMass η basin)⁻¹ : ℝ) : ℂ) • basinVector hη := by
  change (cartierRange η).topologicalClosure.starProjection (dirMonomial η 1) =
    dirMonomial η 1 - residual hη
  apply Submodule.eq_starProjection_of_mem_orthogonal (sub_residual_mem_closure hη)
  simpa only [sub_sub_cancel] using residual_mem_orthogonal hη

private lemma norm_residual_sq {η : ℝ} (hη : 1 < η) :
    ‖residual hη‖ ^ 2 = (dirichletMass η basin)⁻¹ := by
  rw [residual, norm_smul, mul_pow, norm_basinVector_sq hη, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (mass_basin_pos hη))]
  field_simp [(mass_basin_pos hη).ne']

/-- The squared distance to the Cartier range. Its closure has the same distance. -/
noncomputable def cartierDistSq (η : ℝ) : ℝ :=
  Metric.infDist (dirMonomial η 1) (cartierRange η : Set L2N) ^ 2

/-- The exact distance is the inverse mass of the basin of one. The orthogonal
residual is the basin vector divided by its squared norm. -/
theorem cartier_dist_sq_eq_inv_tsum {η : ℝ} (hη : 1 < η) :
    cartierDistSq η = (dirichletMass η basin)⁻¹ := by
  let e := dirMonomial η 1
  let K := (cartierRange η).topologicalClosure
  let p := e - residual hη
  have hp : p ∈ K := sub_residual_mem_closure hη
  have he : e - p = residual hη := by simp [p]
  have hdist : Metric.infDist e (K : Set L2N) = ‖residual hη‖ := by
    apply le_antisymm
    · simpa [dist_eq_norm, he] using Metric.infDist_le_dist_of_mem (x := e) hp
    · apply (Metric.le_infDist ⟨p, hp⟩).mpr
      intro z hz
      have hh := (Submodule.mem_orthogonal _ _).mp (residual_mem_orthogonal hη) _
        (K.sub_mem hp hz)
      have hnorm : ‖e - z‖ ^ 2 = ‖p - z‖ ^ 2 + ‖residual hη‖ ^ 2 := by
        rw [show e - z = (p - z) + residual hη by dsimp [p]; abel]
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hh
      rw [dist_eq_norm]
      nlinarith [sq_nonneg ‖p - z‖, norm_nonneg (residual hη), norm_nonneg (e - z)]
  rw [cartierDistSq, ← Metric.infDist_closure, ← show (K : Set L2N) =
    closure (cartierRange η : Set L2N) from rfl, hdist, norm_residual_sq hη]

private lemma cartierDistSq_le_trial (η : ℝ) (u : L2N) :
    cartierDistSq η ≤ ‖dirMonomial η 1 - subCartierOp η u‖ ^ 2 := by
  unfold cartierDistSq
  exact pow_le_pow_left₀ Metric.infDist_nonneg
    (by simpa [dist_eq_norm] using (Metric.infDist_le_dist_of_mem (x := dirMonomial η 1)
      (s := (cartierRange η : Set L2N)) ⟨u, rfl⟩)) _

/-- The exact formula also holds as an infimum over trial vectors in the operator domain. -/
theorem cartier_iInf_norm_sq_eq_inv_tsum {η : ℝ} (hη : 1 < η) :
    (⨅ u : L2N, ‖dirMonomial η 1 - subCartierOp η u‖ ^ 2) =
      (dirichletMass η basin)⁻¹ := by
  rw [← cartier_dist_sq_eq_inv_tsum hη]
  let f := fun u : L2N => ‖dirMonomial η 1 - subCartierOp η u‖ ^ 2
  have hf : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨u, rfl⟩; exact sq_nonneg _⟩
  have hnon : 0 ≤ ⨅ u, f u := le_ciInf fun _ => sq_nonneg _
  apply le_antisymm _ (le_ciInf (cartierDistSq_le_trial η))
  have hlow : Real.sqrt (⨅ u, f u) ≤ Metric.infDist (dirMonomial η 1) (cartierRange η : Set L2N) := by
    refine (Metric.le_infDist ⟨0, (cartierRange η).zero_mem⟩).mpr ?_
    rintro _ ⟨u, rfl⟩
    simpa [f, dist_eq_norm, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      Real.sqrt_le_sqrt (ciInf_le hf u)
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlow 2
  rwa [Real.sq_sqrt hnon] at hh

private lemma cartierDistSq_normalized {η : ℝ} (hη : 1 < η) :
    cartierDistSq η / (η - 1) = ((η - 1) * dirichletMass η basin)⁻¹ := by
  rw [cartier_dist_sq_eq_inv_tsum hη, mul_inv_rev, div_eq_mul_inv]

/-- Natural density `δ > 0` of the basin gives normalized squared distance `1 / δ`. -/
theorem tendsto_cartier_dist_sq_div_sub_one {δ : ℝ} (hδ : 0 < δ)
    (hd : Tendsto (fun N : ℕ => (count basin N : ℝ) / N) atTop (𝓝 δ)) :
    Tendsto (fun η => cartierDistSq η / (η - 1)) (𝓝[>] 1) (𝓝 (1 / δ)) := by
  rw [one_div]
  apply ((tendsto_normalized_dirichletMass hd).inv₀ hδ.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
  exact (cartierDistSq_normalized hη).symm

private lemma count_predecessors (a N : ℕ) :
    count {n | Reaches n a} N =
      ((Finset.range (N + 1)).filter (fun n => 0 < n ∧ Reaches n a)).card := by
  unfold count
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨by omega, by omega, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨⟨by omega, by omega⟩, h₃⟩⟩

/-- Under the positive-lower-density hypothesis, normalized trial residuals
with limit at most one force every positive ordinary orbit to reach one. -/
theorem collatz_of_cartier_trial_vectors (hma : MazurPositiveDensityHyp)
    (η : ℕ → ℝ) (u : ℕ → L2N) (hη₀ : ∀ k, 1 < η k)
    (hη : Tendsto η atTop (𝓝[>] 1)) {L : ℝ} (hL : L ≤ 1)
    (ht : Tendsto (fun k => ‖dirMonomial (η k) 1 - subCartierOp (η k) (u k)‖ ^ 2 /
      (η k - 1)) atTop (𝓝 L)) :
    ∀ n : ℕ, 0 < n → ReachesOne n := by
  intro n hn
  by_contra hnB
  obtain ⟨a, ha, ha₃, han⟩ := exists_threeFree_in_component hn
  have haB : a ∉ basin := by
    intro hh
    have h := (mem_basin_iff_sameComp ⟨a, ha⟩).mp hh
    exact hnB ((mem_basin_iff_sameComp ⟨n, hn⟩).mpr
      (sameComp_trans (sameComp_symm han) h))
  let C : Set ℕ := {m | Reaches m a}
  have hdisj : Disjoint basin C := by
    apply Set.disjoint_left.mpr
    intro m hm hma'
    obtain ⟨j, hj⟩ := hma'
    exact haB (reachesOne_tail_of_reachesOne_of_iterate_eq hj hm)
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := hma a ha ha₃
  let c := min c₀ (1 / 2)
  have hc : 0 < c := lt_min hc₀ (by norm_num)
  have hc' : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hC : ∀ᶠ N : ℕ in atTop, c * N ≤ count C N := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hh := hN₀ (N + 1) (by omega)
    change c₀ * ((N + 1 : ℕ) : ℝ) ≤ _ at hh
    rw [count_predecessors]
    exact (mul_le_mul (min_le_left _ _) (by exact_mod_cast Nat.le_succ N)
      (Nat.cast_nonneg _) hc₀.le).trans hh
  have hr : (1 : ℝ) < (1 - c)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (sub_pos.mpr hc')]
    linarith
  obtain ⟨q, hq, hq'⟩ := exists_between hr
  have hb := hη.eventually (eventually_reciprocal_lower hdisj hc'
    (zero_lt_one.trans hq) hq' ⟨1, one_mem_basin, by decide⟩ hC)
  have hlt := ht.eventually (Iio_mem_nhds (hL.trans_lt hq))
  obtain ⟨k, hk, hk'⟩ := (hb.and hlt).exists
  change q ≤ ((η k - 1) * dirichletMass (η k) basin)⁻¹ at hk
  rw [← cartierDistSq_normalized (hη₀ k)] at hk
  exact hk'.not_ge (hk.trans (div_le_div_of_nonneg_right
    (cartierDistSq_le_trial _ _) (sub_nonneg.mpr (hη₀ k).le)))

end Langlands.CartierBasinDistance
