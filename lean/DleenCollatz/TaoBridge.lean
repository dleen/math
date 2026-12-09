import TaoCollatz.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import DleenCollatz.WholeDescentBenford.Syracuse
import Collatz.Corridor

/-! Exact dictionaries for the ordinary, shortcut and odd-only maps, and unconditional
logarithmic-density consequences of Tao's theorem. Natural density is not inferred
from logarithmic density. -/

namespace Collatz.TaoBridge

open Function Filter Topology
open WholeDescentBenford

/-- The attained minimum in the repository's shortcut vocabulary. -/
noncomputable abbrev attainedMin := WholeDescentBenford.minimum

theorem col_eq_step : TaoCollatz.col = Collatz.step := by
  funext n
  simp only [TaoCollatz.col, Collatz.step, Nat.even_iff]
  split_ifs <;> omega

theorem col_eq_ordinary : TaoCollatz.col = WholeDescentBenford.ordinary := by
  funext n
  change TaoCollatz.col n = Terras.collatzStep n
  rw [col_eq_step]
  rfl

theorem col_iterate_eq (k n : ℕ) : TaoCollatz.col^[k] n = Collatz.step^[k] n := by
  rw [col_eq_step]

theorem shortcut_eq : WholeDescentBenford.shortcut = Collatz.shortcutStep := rfl

theorem oddPart_eq (n : ℕ) : TaoCollatz.oddPart n = WholeDescentBenford.oddPart n := by
  unfold TaoCollatz.oddPart WholeDescentBenford.oddPart
  nth_rw 1 [← Nat.divMaxPow_mul_pow_padicValNat 2 n]
  exact Nat.mul_div_cancel _ (by positivity)

theorem syr_eq_syracuse : TaoCollatz.syr = WholeDescentBenford.syracuse := by
  funext n
  rw [WholeDescentBenford.syracuse_eq_oddPart]
  exact oddPart_eq _

theorem syr_iterate_eq (k n : ℕ) :
    TaoCollatz.syr^[k] n = WholeDescentBenford.syracuse^[k] n := by
  rw [syr_eq_syracuse]

/-- The ordinary and shortcut attained minima agree, including at zero. -/
theorem colMin_eq_attainedMin (n : ℕ) : TaoCollatz.colMin n = attainedMin n := by
  by_cases hn : 0 < n
  · rw [TaoCollatz.colMin_eq_syrMin_oddPart hn]
    unfold TaoCollatz.syrMin
    simp only [syr_eq_syracuse, oddPart_eq]
    apply le_antisymm
    · exact Nat.sInf_le ⟨syracuseStop n, syracuse_stop_hits_minimum n⟩
    · apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := syracuse_iterate_reachable (oddPart_pos hn) (oddPart_odd hn) j
      change minimum n ≤ syracuse^[j] (oddPart n)
      rw [← hk, ← minimum_oddPart hn]
      exact minimum_le _ _
  · have hz : n = 0 := by omega
    subst n
    have hm : minimum 0 = 0 := Nat.eq_zero_of_le_zero (minimum_le 0 0)
    have hc : TaoCollatz.colMin 0 ≤ 0 := Nat.sInf_le ⟨0, rfl⟩
    change TaoCollatz.colMin 0 = minimum 0
    omega

/-- Every shortcut endpoint is an ordinary endpoint at an explicit finite clock. -/
def ordinaryClock (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => ordinaryClock n k + if Even (shortcutStep^[k] n) then 1 else 2

theorem col_ordinaryClock (n k : ℕ) :
    TaoCollatz.col^[ordinaryClock n k] n = shortcutStep^[k] n := by
  rw [col_eq_ordinary]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ordinaryClock, Nat.add_comm, iterate_add_apply, ih, iterate_succ_apply']
    split_ifs with he
    · exact (Terras.accelerated_eq_standard_of_even he).symm
    · change Terras.standard (Terras.standard _) = Terras.accelerated _
      rw [Terras.standard_eq_two_mul_accelerated_of_not_even he]
      have heven : Even (2 * Terras.accelerated (shortcutStep^[k] n)) := even_two_mul _
      rw [← Terras.accelerated_eq_standard_of_even heven,
        Terras.accelerated_eq_div_two_of_even heven]
      exact Nat.mul_div_cancel_left _ (by decide)

/-- Tao 1.3 in the native attained-minimum vocabulary. -/
theorem tao_collatz (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    TaoCollatz.AlmostAllPos fun n => (attainedMin n : ℝ) < f n := by
  simpa only [colMin_eq_attainedMin] using TaoCollatz.tao_collatz f hf

/-- Tao 3.1, with no landing-law or Collatz-conjecture hypothesis. -/
theorem tao_collatz_quantitative :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R x : ℕ, 2 ≤ R → 2 ≤ x →
      1 - C / (Real.log R) ^ c ≤
        TaoCollatz.logProb {n | attainedMin n ≤ R} (Finset.Icc 1 x) := by
  simpa only [colMin_eq_attainedMin] using TaoCollatz.tao_collatz_quantitative

theorem tao_collatz_quantitative_fully_explicit (R x : ℕ) (hR : 2 ≤ R) (hx : 2 ≤ x) :
    1 - TaoCollatz.CTao / (Real.log R) ^ TaoCollatz.cTao ≤
      TaoCollatz.logProb {n | attainedMin n ≤ R} (Finset.Icc 1 x) := by
  simpa only [colMin_eq_attainedMin] using
    TaoCollatz.tao_collatz_quantitative_fully_explicit R x hR hx

/-- The exact first-visit witness version of Tao 1.3. -/
theorem almostAll_shortcut_descent (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    TaoCollatz.AlmostAllPos fun n => ∃ k, (shortcutStep^[k] n : ℝ) < f n := by
  have heq : (fun n => ∃ k, (shortcutStep^[k] n : ℝ) < f n) =
      (fun n => (attainedMin n : ℝ) < f n) := by
    funext n
    apply propext
    constructor
    · rintro ⟨k, hk⟩
      exact lt_of_le_of_lt (Nat.cast_le.mpr (minimum_le n k)) hk
    · intro hn
      refine ⟨stop n, ?_⟩
      change (orbit n (stop n) : ℝ) < f n
      simpa only [orbit_stop] using hn
  rw [heq]
  exact tao_collatz f hf

open Finset in
private theorem logSum_partition (A : Set ℕ) (R : Finset ℕ) :
    TaoCollatz.logSum A R + TaoCollatz.logSum Aᶜ R = TaoCollatz.logSum Set.univ R := by
  classical
  simp only [TaoCollatz.logSum, Finset.sum_filter, Set.mem_compl_iff, Set.mem_univ,
    ite_true, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : n ∈ A <;> simp [h]

private theorem logSum_univ_pos {x : ℕ} (hx : 2 ≤ x) :
    0 < TaoCollatz.logSum Set.univ (Finset.Icc 1 x) := by
  classical
  unfold TaoCollatz.logSum
  simp only [Set.mem_univ, Finset.filter_true]
  have hh := Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / n)
    (fun n _ => by positivity) (show 1 ∈ Finset.Icc 1 x by simp; omega)
  norm_num only [Nat.cast_one, div_one] at hh
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hh

private theorem logProb_compl {x : ℕ} (hx : 2 ≤ x) (A : Set ℕ) :
    TaoCollatz.logProb Aᶜ (Finset.Icc 1 x) = 1 - TaoCollatz.logProb A (Finset.Icc 1 x) := by
  unfold TaoCollatz.logProb
  have hp := logSum_partition A (Finset.Icc 1 x)
  have hd := (logSum_univ_pos hx).ne'
  field_simp
  linarith

theorem logProb_nonneg (A : Set ℕ) (R : Finset ℕ) : 0 ≤ TaoCollatz.logProb A R := by
  classical
  unfold TaoCollatz.logProb TaoCollatz.logSum
  positivity

theorem logProb_le_one {x : ℕ} (hx : 2 ≤ x) (A : Set ℕ) :
    TaoCollatz.logProb A (Finset.Icc 1 x) ≤ 1 := by
  have h := logProb_nonneg Aᶜ (Finset.Icc 1 x)
  rw [logProb_compl hx] at h
  linarith

/-- An explicit logarithmic minimum-tail estimate, uniform in the sampling window. -/
theorem minimum_tail_bound (R x : ℕ) (hR : 2 ≤ R) (hx : 2 ≤ x) :
    TaoCollatz.logProb {n | R < attainedMin n} (Finset.Icc 1 x) ≤
      TaoCollatz.CTao / (Real.log R) ^ TaoCollatz.cTao := by
  have h := tao_collatz_quantitative_fully_explicit R x hR hx
  have hs : {n | R < attainedMin n} = {n | attainedMin n ≤ R}ᶜ := by ext n; simp
  rw [hs, logProb_compl hx]
  linarith

/-- Tightness of the attained-minimum law in logarithmic sampling. This is
uniform in `x`, so it is stronger than a lower-log-density assertion. No
existence of a fixed-threshold natural density is asserted here. -/
theorem logarithmic_minimum_tightness (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ r ≥ R, ∀ x ≥ 2,
      TaoCollatz.logProb {n | r < attainedMin n} (Finset.Icc 1 x) < ε := by
  obtain ⟨c, C, hc, _, hbound⟩ := tao_collatz_quantitative
  have ht : Tendsto (fun r : ℕ => C / (Real.log r) ^ c) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hc).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_div_atTop C
  have he := (tendsto_order.1 ht).2 ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.1 he
  refine ⟨max 2 R, le_max_left _ _, ?_⟩
  intro r hr x hx
  have hb := hbound r x (le_trans (le_max_left _ _) hr) hx
  have hs : {n | r < attainedMin n} = {n | attainedMin n ≤ r}ᶜ := by ext n; simp
  rw [hs, logProb_compl hx]
  exact lt_of_le_of_lt (by linarith :
    1 - TaoCollatz.logProb {n | attainedMin n ≤ r} (Finset.Icc 1 x) ≤ C / (Real.log r) ^ c)
    (hR r (le_trans (le_max_right _ _) hr))

/-- In particular, any growing cutoff captures asymptotically all logarithmic
mass, independently of how the (eventually nontrivial) sampling window grows. -/
theorem growing_cutoff_logProb (R x : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (hx : ∀ᶠ k in atTop, 2 ≤ x k) :
    Tendsto (fun k => TaoCollatz.logProb {n | attainedMin n ≤ R k} (Finset.Icc 1 (x k)))
      atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨r, _, hr⟩ := logarithmic_minimum_tightness ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((hR.eventually_ge_atTop r).and hx)
  refine ⟨K, fun k hk => ?_⟩
  have hxx := (hK k hk).2
  have htail := hr (R k) (hK k hk).1 (x k) hxx
  have hs : {n | R k < attainedMin n} = {n | attainedMin n ≤ R k}ᶜ := by ext n; simp
  rw [hs, logProb_compl hxx] at htail
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (logProb_le_one hxx _))]
  linarith

/-- Any existing fixed-threshold logarithmic density obeys the same explicit
lower bound. This statement does not presuppose density existence. -/
theorem cutoff_logDensity_lower {R : ℕ} {a : ℝ} (hR : 2 ≤ R)
    (ha : TaoCollatz.HasLogDensity {n | attainedMin n ≤ R} a) :
    1 - TaoCollatz.CTao / (Real.log R) ^ TaoCollatz.cTao ≤ a := by
  apply ge_of_tendsto ha
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact tao_collatz_quantitative_fully_explicit R x hR hx

/-- If the cutoff sets have logarithmic densities, those densities tend to one.
The stronger uniform-window tightness above is unconditional. -/
theorem cutoff_logDensities_tendsto_one (a : ℕ → ℝ)
    (ha : ∀ R, TaoCollatz.HasLogDensity {n | attainedMin n ≤ R} (a R)) :
    Tendsto a atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨R, _, hR⟩ := logarithmic_minimum_tightness (ε / 2) (by linarith)
  refine ⟨R, fun r hr => ?_⟩
  have hupper : a r ≤ 1 := by
    apply le_of_tendsto (ha r)
    filter_upwards [eventually_ge_atTop 2] with x hx
    exact logProb_le_one hx _
  have hlower : 1 - ε / 2 ≤ a r := by
    apply ge_of_tendsto (ha r)
    filter_upwards [eventually_ge_atTop 2] with x hx
    have h := hR r hr x hx
    have hs : {n | r < attainedMin n} = {n | attainedMin n ≤ r}ᶜ := by ext n; simp
    rw [hs, logProb_compl hx] at h
    linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper)]
  linarith

end Collatz.TaoBridge
