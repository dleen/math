import DleenCollatz.TerminalResidueCantor.HarmonicCharge

/-!
# Harmonic shells from fixed-test prefix limits

The passage from a prefix mean to the `[X,32X)` harmonic shell is proved
by discrete partial summation. No density or mixing assertion is made for
a growing conductor. The marked reserve itself remains a separate input.
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology

namespace Collatz.TerminalResidueCantor

def prefixSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, f i

private theorem prefixSum_succ (f : ℕ → ℝ) (n : ℕ) :
    prefixSum f (n + 1) = prefixSum f n + f (n + 1) := by
  simp [prefixSum, sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

/-- Exact discrete partial summation, with both endpoint terms retained. -/
theorem harmonic_shell_partial_summation (f : ℕ → ℝ) {a b : ℕ}
    (_ha : 0 < a) (hab : a ≤ b) :
    (∑ n ∈ Ioc a b, f n / n) =
      prefixSum f b / b - prefixSum f a / a +
        ∑ n ∈ Ico a b, prefixSum f n * ((n : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab, sum_Ico_succ_top hab, ih, prefixSum_succ]
    push_cast
    ring

private theorem harmonic_shell_error_bound (f : ℕ → ℝ) {a : ℕ} (ha : 0 < a)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ n, a ≤ n → |prefixSum f n / n| ≤ ε) :
    |∑ n ∈ Ioc a (32 * a), f n / n| ≤ 33 * ε := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hterm (n : ℕ) (hn : n ∈ Ico a (32 * a)) :
      |prefixSum f n * ((n : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹)| ≤ ε / a := by
    have han : a ≤ n := (mem_Ico.mp hn).1
    have hnR : (0 : ℝ) < n := lt_of_lt_of_le haR (by exact_mod_cast han)
    have heq : prefixSum f n * ((n : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹) =
        (prefixSum f n / n) / (n + 1) := by field_simp; ring
    rw [heq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < n + 1)]
    exact (div_le_div_of_nonneg_right (hbound n han) (by positivity)).trans
      (div_le_div_of_nonneg_left hε haR (by exact_mod_cast (show a ≤ n + 1 by omega)))
  rw [harmonic_shell_partial_summation f ha (by omega : a ≤ 32 * a)]
  push_cast
  calc
    _ ≤ |prefixSum f (32 * a) / (32 * a) - prefixSum f a / a| +
        |∑ n ∈ Ico a (32 * a), prefixSum f n * ((n : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹)| :=
      abs_add_le _ _
    _ ≤ (ε + ε) + ∑ _n ∈ Ico a (32 * a), ε / a := by
      apply add_le_add
      · exact (abs_sub _ _).trans (add_le_add (by simpa using hbound (32 * a) (by omega))
          (hbound _ le_rfl))
      · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = 33 * ε := by
      simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [show 32 * a - a = 31 * a by omega]
      push_cast
      field_simp [ne_of_gt haR]
      ring

/-- A zero prefix mean gives a zero harmonic mean on each fixed 32-shell. -/
theorem harmonic_shell_zero_of_prefix_zero (f : ℕ → ℝ)
    (hmean : Tendsto (fun n => prefixSum f n / n) atTop (𝓝 0)) :
    Tendsto (fun X => ∑ n ∈ Ioc X (32 * X), f n / n) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmean (ε / 34) (by positivity)
  refine ⟨max N 1, fun X hX => ?_⟩
  have hb := harmonic_shell_error_bound f (a := X) (by omega)
    (show 0 ≤ ε / 34 by positivity) (fun n hn => by
      simpa only [Real.dist_eq, sub_zero] using (hN n (by omega)).le)
  simp only [Real.dist_eq, sub_zero]
  exact hb.trans_lt (by linarith)

private theorem harmonic_shell_eq (a b : ℕ) (hab : a ≤ b) :
    (∑ n ∈ Ioc a b, (1 : ℝ) / n) = (harmonic b : ℝ) - harmonic a := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  simp only [one_div]
  have hsplit : Icc 1 b = Icc 1 a ∪ Ioc a b := by ext n; simp; omega
  rw [hsplit, sum_union (by apply disjoint_left.mpr; intro n hn hm; simp at hn hm; omega)]
  ring

/-- The unweighted shell has the exact logarithmic, rather than linear, limit. -/
theorem harmonic_shell_one_limit :
    Tendsto (fun X : ℕ => ∑ n ∈ Ioc X (32 * X), (1 : ℝ) / n)
      atTop (𝓝 (Real.log 32)) := by
  have ht : Tendsto (fun n : ℕ => 32 * n) atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun n hn => by omega⟩
  have h := ((Real.tendsto_harmonic_sub_log.comp ht).sub
    Real.tendsto_harmonic_sub_log).add_const (Real.log 32)
  simp only [sub_self, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  simp only [Function.comp_apply]
  rw [harmonic_shell_eq _ _ (by omega), Nat.cast_mul,
    Real.log_mul (by norm_num) (by exact_mod_cast (show X ≠ 0 by omega))]
  simp only [Nat.cast_ofNat]
  ring

/-- The analytic shell-limit producer. It applies to a safe-set indicator
times any *fixed* bounded periodic test after its prefix mean is known. -/
theorem harmonic_shell_limit_of_prefix_mean (f : ℕ → ℝ) (c : ℝ)
    (hmean : Tendsto (fun n => prefixSum f n / n) atTop (𝓝 c)) :
    Tendsto (fun X => ∑ n ∈ Ioc X (32 * X), f n / n)
      atTop (𝓝 (c * Real.log 32)) := by
  have hp (n : ℕ) : prefixSum (fun i => f i - c) n = prefixSum f n - c * n := by
    simp [prefixSum, sum_sub_distrib, mul_comm]
  have hz : Tendsto (fun n => prefixSum (fun i => f i - c) n / n) atTop (𝓝 0) := by
    have hzero := hmean.sub_const c
    rw [sub_self] at hzero
    apply hzero.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hp]
    field_simp
  have h := (harmonic_shell_zero_of_prefix_zero _ hz).add
    (harmonic_shell_one_limit.const_mul c)
  simp only [zero_add] at h
  convert h using 1
  ext X
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  ring

/-- Bounded tests give the same limit for the paper's exact `[X,32X)`
endpoint convention. -/
theorem harmonic_shell_Ico_limit_of_prefix_mean (f : ℕ → ℝ) (c M : ℝ)
    (hbounded : ∀ n, |f n| ≤ M)
    (hmean : Tendsto (fun n => prefixSum f n / n) atTop (𝓝 c)) :
    Tendsto (fun X => ∑ n ∈ Ico X (32 * X), f n / n)
      atTop (𝓝 (c * Real.log 32)) := by
  have hterm : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => M / (n : ℝ)) _
      ((tendsto_const_nhds (x := M)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    intro n
    simpa only [Real.norm_eq_abs, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)] using
      div_le_div_of_nonneg_right (hbounded n) (Nat.cast_nonneg n)
  have ht : Tendsto (fun n : ℕ => 32 * n) atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun n hn => by omega⟩
  have h := (harmonic_shell_limit_of_prefix_mean f c hmean).add (hterm.sub (hterm.comp ht))
  simp only [sub_self, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hleft : Icc X (32 * X) = insert X (Ioc X (32 * X)) := by ext n; simp; omega
  have hright : Icc X (32 * X) = insert (32 * X) (Ico X (32 * X)) := by ext n; simp; omega
  have heq := congrArg (fun s : Finset ℕ => ∑ n ∈ s, f n / n) (hleft.symm.trans hright)
  simp only [sum_insert, left_notMem_Ioc, right_notMem_Ico, not_false_eq_true] at heq
  dsimp only [Function.comp_apply]
  linarith

/-- A constructor for the existing limit interface. The substantive
inputs are now prefix asymptotics and the finite marked reserve. -/
def markedShellInput_of_prefix_means (density seed : ℝ)
    (error : ℕ → ℝ) (test : ℕ → ℕ → ℝ) (bound : ℕ → ℝ)
    (herror : Tendsto error atTop (𝓝 0))
    (hbounded : ∀ m n, |test m n| ≤ bound m)
    (hprefix : ∀ m, Tendsto (fun n => prefixSum (test m) n / n)
      atTop (𝓝 ((8 / 9) * density)))
    (hreserve : ∀ m, ∀ᶠ X in atTop, (2 / 3 : ℝ) ≤
      seed * (∑ n ∈ Ico X (32 * X), test m n / n) + 44 * seed * error m) :
    MarkedShellInput density seed where
  error := error
  shell m X := ∑ n ∈ Ico X (32 * X), test m n / n
  error_zero := herror
  shell_limit m := harmonic_shell_Ico_limit_of_prefix_mean _ _ _ (hbounded m) (hprefix m)
  reserve := hreserve

end Collatz.TerminalResidueCantor
