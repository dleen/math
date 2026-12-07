import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic

/-! # Exponential growth and simultaneous record minima

Compactness only enters after a single minimizing point satisfies all the
inequalities in a finite prefix. The prefix comparisons follow from choosing
a record for the exponentially rescaled minimum.
-/

namespace Langlands.SyracuseMeasureBook

open Filter Set Topology

/-- Multiplicative Fekete lemma for positive normalized minima. -/
theorem supermultiplicative_root_limit {h : ℕ → ℝ} (hp : ∀ n, 0 < h n)
    (hb : ∀ n, h n ≤ 1) (hm : ∀ m n, h m * h n ≤ h (m+n)) :
    ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ Tendsto (fun n : ℕ => h n ^ (1/(n : ℝ))) atTop (𝓝 L) := by
  let u := fun n => -Real.log (h n)
  have hu : Subadditive u := by
    intro m n
    have H := Real.log_le_log (mul_pos (hp m) (hp n)) (hm m n)
    rw [Real.log_mul (hp m).ne' (hp n).ne'] at H
    dsimp [u]; linarith
  have hn (n : ℕ) : 0 ≤ u n := neg_nonneg.mpr (Real.log_nonpos (hp n).le (hb n))
  have hbdd : BddBelow (range fun n : ℕ => u n / n) :=
    ⟨0, by rintro _ ⟨n,rfl⟩; exact div_nonneg (hn n) (by positivity)⟩
  have ht := hu.tendsto_lim hbdd
  refine ⟨Real.exp (-hu.lim), Real.exp_pos _, Real.exp_le_one_iff.mpr ?_, ?_⟩
  · exact neg_nonpos.mpr <| ge_of_tendsto ht (.of_forall fun n => div_nonneg (hn n) (by positivity))
  · convert Real.continuous_exp.continuousAt.tendsto.comp ht.neg using 1
    ext n
    simp [u, Real.rpow_def_of_pos (hp n), div_eq_mul_inv]

private lemma late_record {q : ℕ → ℝ} (hp : ∀ n, 0 < q n) (ht : Tendsto q atTop (𝓝 0))
    (N : ℕ) : ∃ k > N, ∀ i ≤ k, q k ≤ q i := by
  obtain ⟨j, _, hj⟩ := (Finset.range (N+1)).exists_min_image q (by simp)
  obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds (hp j))).exists
  obtain ⟨k, hk, hmin⟩ := (Finset.range (M+1)).exists_min_image q (by simp)
  have hl := hmin M (by simp)
  refine ⟨k, ?_, fun i hi => hmin i (Finset.mem_range.mpr (by simp at hk; omega))⟩
  by_contra! h
  exact (hj k (by simp; omega)).not_gt (hl.trans_lt hM)

/-- A split lower bound and a limiting exponential rate force one simultaneous
upper bound at all positive depths. No nesting of the original minimizers is assumed. -/
theorem exists_record_minimum_root {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {H : ℕ → X → ℝ} {h : ℕ → ℝ} {c L : ℝ} (hL : 0 < L)
    (hpos : ∀ n, 0 < h n) (hcont : ∀ j, Continuous (H j))
    (hmin : ∀ n, ∃ x, H n x = h n) (hfloor : ∀ j x, h j ≤ H j x)
    (hsplit : ∀ j n, 0 < j → 0 < n → ∀ x, c * H j x * h n ≤ H (j+n) x)
    (hrate : Tendsto (fun n : ℕ => h n ^ (1/(n : ℝ))) atTop (𝓝 L)) :
    ∃ x, ∀ j > 0, h j ≤ H j x ∧ c * H j x ≤ L^j := by
  let good (a : ℝ) (j : ℕ) := {x | 0 < j → c * H j x ≤ a^j}
  have closed (a : ℝ) (j : ℕ) : IsClosed (good a j) := by
    by_cases hj : 0 < j
    · simpa [good, hj] using isClosed_le (continuous_const.mul (hcont j)) (continuous_const (y := a^j))
    · simp [good, hj]
  have existsAt (a : ℝ) (ha : L < a) : ∃ x, ∀ j, x ∈ good a j := by
    obtain ⟨b, hb, hba⟩ := exists_between ha
    have hap := hL.trans ha
    have hbp := hL.trans hb
    have decay : Tendsto (fun n : ℕ => h n / a^n) atTop (𝓝 0) := by
      apply squeeze_zero' (.of_forall fun n => div_nonneg (hpos n).le (pow_nonneg hap.le n)) _
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hbp.le hap.le) ((div_lt_one hap).mpr hba))
      filter_upwards [hrate.eventually (gt_mem_nhds hb), eventually_gt_atTop 0] with n hn hn0
      have hh := pow_le_pow_left₀ (Real.rpow_nonneg (hpos n).le _) hn.le n
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos n).le, one_div_mul_cancel (by positivity),
        Real.rpow_one] at hh
      simpa [div_pow] using div_le_div_of_nonneg_right hh (pow_nonneg hap.le n)
    suffices (⋂ j, good a j).Nonempty by simpa [Set.Nonempty] using this
    apply CompactSpace.iInter_nonempty (closed a)
    intro s
    obtain ⟨k, hk, hrec⟩ := late_record (fun n => div_pos (hpos n) (pow_pos hap n)) decay (s.sup id)
    obtain ⟨x, hx⟩ := hmin k
    refine ⟨x, Set.mem_iInter₂.mpr fun j hj hj0 => ?_⟩
    have hjk : j < k := lt_of_le_of_lt (Finset.le_sup (f := id) hj) hk
    have h₁ := hsplit j (k-j) hj0 (by omega) x
    rw [Nat.add_sub_of_le hjk.le, hx] at h₁
    have h₂ := hrec (k-j) (Nat.sub_le _ _)
    rw [div_le_div_iff₀ (pow_pos hap _) (pow_pos hap _)] at h₂
    have hpow : a^k = a^(k-j)*a^j := by rw [← pow_add, Nat.sub_add_cancel hjk.le]
    rw [hpow] at h₂
    have h₃ : h k ≤ h (k-j) * a^j := by
      exact le_of_mul_le_mul_right (by convert h₂ using 1; ring) (pow_pos hap (k-j))
    exact le_of_mul_le_mul_right (by simpa [mul_comm] using h₁.trans h₃) (hpos (k-j))
  let a (i : ℕ) : ℝ := L + 1 / (i+1 : ℝ)
  let K (i : ℕ) := ⋂ j, good (a i) j
  have hK i : IsClosed (K i) := isClosed_iInter (closed _)
  have hnest i : K (i+1) ⊆ K i := by
    intro x hx
    refine mem_iInter.mpr fun j hj => ((mem_iInter.mp hx j) hj).trans ?_
    apply pow_le_pow_left₀ (by dsimp [a]; positivity)
    dsimp [a]
    gcongr; norm_num
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hnest
    (fun i => by obtain ⟨x,hx⟩ := existsAt (a i) (by dsimp [a]; exact lt_add_of_pos_right _ (by positivity))
                 exact ⟨x, mem_iInter.mpr hx⟩) (hK 0).isCompact hK
  refine ⟨x, fun j hj => ⟨hfloor j x, ?_⟩⟩
  have ht : Tendsto a atTop (𝓝 L) := by
    simpa [a] using tendsto_const_nhds (x := L) |>.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ge_of_tendsto (ht.pow j) (.of_forall fun i => mem_iInter.mp (mem_iInter.mp hx i) j hj)

end Langlands.SyracuseMeasureBook
