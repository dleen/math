import DleenCollatz.FlatCycles.Strip
import DleenCollatz.FlatCycles.RotationArc

/-!
# Paper 20: uniform rotation counts and strip entropy

The equidistribution argument uses bounded-remainder arcs whose widths are
fractional multiples of the irrational slope. Density supplies arbitrarily
close lower and upper widths. Thus no equidistribution theorem is assumed.
-/

namespace Collatz.FlatCycles.Entropy

open scoped BigOperators Topology
open Filter
open RotationArc Strip

noncomputable section

/-- Fractional multiples of an irrational meet every open subinterval of `(0,1)`. -/
theorem exists_arc_width {a l u : ℝ} (ha : Irrational a)
    (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1) :
    ∃ k : ℕ, l < Int.fract (-(k : ℝ)*a) ∧ Int.fract (-(k : ℝ)*a) < u := by
  have hdZ : DenseRange (fun k : ℤ => k • ((-a : ℝ) : AddCircle (1 : ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using ha.neg)
  have hdN : DenseRange (fun k : ℕ => k • ((-a : ℝ) : AddCircle (1 : ℝ))) :=
    denseRange_zsmul_iff_nsmul.mp hdZ
  have hopen : IsOpen (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo l u) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨k, y, hy, hky⟩ := hdN.exists_mem_open hopen
    ((Set.nonempty_Ioo.mpr hlu).image _)
  have he : ((Int.fract (-(k : ℝ)*a) : ℝ) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_fract]
    simpa only [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_neg, neg_mul] using hky.symm
  have hreal : Int.fract (-(k : ℝ)*a) = y :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (a := (0 : ℝ)) ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one (-(k : ℝ)*a)⟩
      ⟨hl.trans hy.1.le, by simpa using hy.2.trans_le hu⟩).mp he
  exact ⟨k, hreal.symm ▸ hy.1, hreal.symm ▸ hy.2⟩

theorem rotationSum_bounds (a x : ℝ) (k : ℕ) :
    0 ≤ rotationSum a k x ∧ rotationSum a k x ≤ k := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => Int.fract_nonneg _
  · calc
      _ ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => (Int.fract_lt_one _).le
      _ = _ := by simp

/-- Uniform bounded discrepancy on each of the special half-open arcs. -/
theorem arc_error_bound (a x : ℝ) (k m : ℕ) :
    |(leftArcVisitCount a (Int.fract (-(k : ℝ)*a)) x m : ℝ) -
      m*Int.fract (-(k : ℝ)*a)| ≤ k := by
  rw [leftArcVisitCount_sub_expected]
  have h1 := rotationSum_bounds a (x+(m : ℝ)*a) k
  have h2 := rotationSum_bounds a x k
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem visits_mono (a x : ℝ) (m : ℕ) {s t : ℝ} (hst : s ≤ t) :
    leftArcVisitCount a s x m ≤ leftArcVisitCount a t x m := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
    ((Finset.mem_filter.mp hi).2).trans_le hst⟩

/-- Uniform equidistribution, with an additive error independent of the initial phase. -/
theorem uniform_visit_error {a w : ℝ} (ha : Irrational a) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (x : ℝ),
      |(leftArcVisitCount a w x m : ℝ) - m*w| ≤ ε*m+C := by
  by_cases hw : w = 0
  · subst w
    refine ⟨0, le_rfl, fun m x => ?_⟩
    have he : leftArcVisitCount a 0 x m = 0 := by
      unfold leftArcVisitCount
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact (not_lt_of_ge (Int.fract_nonneg _)) (Finset.mem_filter.mp hj).2
    simp only [he, Nat.cast_zero, mul_zero, sub_self, abs_zero, add_zero]
    positivity
  by_cases hw' : w = 1
  · subst w
    refine ⟨0, le_rfl, fun m x => ?_⟩
    have he : leftArcVisitCount a 1 x m = m := by
      simp [leftArcVisitCount, Int.fract_lt_one]
    simp only [he, mul_one, sub_self, abs_zero, add_zero]
    positivity
  have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw)
  have hwlt : w < 1 := lt_of_le_of_ne hw1 hw'
  obtain ⟨k, hklo, hkhi⟩ := exists_arc_width ha (le_max_left 0 (w-ε))
    (max_lt (by exact hwpos) (by linarith) : max 0 (w-ε) < w) hw1
  obtain ⟨l, hllo, hlhi⟩ := exists_arc_width ha hw0
    (lt_min hwlt (by linarith) : w < min 1 (w+ε)) (min_le_left _ _)
  refine ⟨k+l, by positivity, fun m x => ?_⟩
  have hk := abs_le.mp (arc_error_bound a x k m)
  have hl := abs_le.mp (arc_error_bound a x l m)
  have hlow : (leftArcVisitCount a (Int.fract (-(k : ℝ)*a)) x m : ℝ) ≤
      leftArcVisitCount a w x m := by exact_mod_cast visits_mono a x m hkhi.le
  have hhigh : (leftArcVisitCount a w x m : ℝ) ≤
      leftArcVisitCount a (Int.fract (-(l : ℝ)*a)) x m := by exact_mod_cast visits_mono a x m hllo.le
  have hknear : w-ε < Int.fract (-(k : ℝ)*a) := (le_max_right 0 (w-ε)).trans_lt hklo
  have hlnear : Int.fract (-(l : ℝ)*a) < w+ε := hlhi.trans_le (min_le_right _ _)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- The unanchored phase count, with `m+1` columns. -/
theorem full_phase_count (a w : ℝ) {m : ℕ} (i : Fin (m+1)) :
    ((Finset.univ.filter fun j : Fin (m+1) => phase a i j < w).card) =
      leftArcVisitCount a w (-(i.val : ℝ)*a) (m+1) := by
  simp only [leftArcVisitCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have he : phase a i j = Int.fract (-(i.val : ℝ)*a + (j.val : ℝ)*a) := by
    unfold phase
    congr 1
    ring
  rw [he]

/-- Omitting the anchor changes a phase count by at most one. -/
theorem eligible_count_bounds (a B : ℝ) {m : ℕ} (i : Fin (m+1)) :
    (eligible a B i).card ≤ leftArcVisitCount a (B-1) (-(i.val : ℝ)*a) (m+1) ∧
    leftArcVisitCount a (B-1) (-(i.val : ℝ)*a) (m+1) ≤ (eligible a B i).card+1 := by
  rw [← full_phase_count]
  constructor
  · apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
  · apply le_trans (Finset.card_le_card (t := insert i (eligible a B i)) ?_) (Finset.card_insert_le _ _)
    intro j hj
    by_cases hji : j = i
    · exact Finset.mem_insert.mpr (Or.inl hji)
    · apply Finset.mem_insert.mpr
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, (Finset.mem_filter.mp hj).2⟩)

/-- The error term in the exact finite count is uniform over its minimizing column. -/
theorem uniform_eligible_error {a B : ℝ} (ha : Irrational a) (hB : 1 ≤ B) (hB2 : B ≤ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (i : Fin (m+1)),
      |((eligible a B i).card : ℝ) - m*(B-1)| ≤ ε*m+C := by
  obtain ⟨C, hC, hc⟩ := uniform_visit_error ha (by linarith : 0 ≤ B-1)
    (by linarith : B-1 ≤ 1) hε
  refine ⟨ε+C+1, by positivity, fun m i => ?_⟩
  have he := abs_le.mp (hc (m+1) (-(i.val : ℝ)*a))
  have hl : ((eligible a B i).card : ℝ) ≤
      leftArcVisitCount a (B-1) (-(i.val : ℝ)*a) (m+1) := by
    exact_mod_cast (eligible_count_bounds a B i).1
  have hh : (leftArcVisitCount a (B-1) (-(i.val : ℝ)*a) (m+1) : ℝ) ≤
      (eligible a B i).card+1 := by exact_mod_cast (eligible_count_bounds a B i).2
  push_cast at he
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Bounds on the logarithm of the exact finite sum. -/
theorem log_count_bounds {a B ε C : ℝ} {m : ℕ}
    (ha : Irrational a) (hB : 1 ≤ B) (hB2 : B ≤ 2)
    (hc : ∀ i : Fin (m+1), |((eligible a B i).card : ℝ) - m*(B-1)| ≤ ε*m+C) :
    (m*(B-1)-ε*m-C)*Real.log 2 ≤ Real.log (Nat.card (Word a B m) : ℝ) ∧
    Real.log (Nat.card (Word a B m) : ℝ) ≤
      Real.log (m+1 : ℝ) + (m*(B-1)+ε*m+C)*Real.log 2 := by
  let N := Nat.card (Word a B m)
  have hex : (N : ℝ) = ∑ i : Fin (m+1), (2 : ℝ)^(eligible a B i).card := by
    exact_mod_cast exact_count ha hB hB2
  have hterm : (2 : ℝ)^(eligible a B (0 : Fin (m+1))).card ≤ N := by
    rw [hex]
    exact Finset.single_le_sum (f := fun i : Fin (m+1) => (2 : ℝ)^(eligible a B i).card)
      (fun _ _ => by positivity) (Finset.mem_univ (0 : Fin (m+1)))
  have hN : (0 : ℝ) < N := (by positivity : (0 : ℝ) < (2 : ℝ)^(eligible a B (0 : Fin (m+1))).card).trans_le hterm
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have hh := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)^(eligible a B (0 : Fin (m+1))).card) hterm
    rw [Real.log_pow] at hh
    have he := (abs_le.mp (hc 0)).1
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith :
      (m : ℝ)*(B-1)-ε*m-C ≤ (eligible a B (0 : Fin (m+1))).card) hlog2.le) hh
  · have hu (i : Fin (m+1)) : (2 : ℝ)^(eligible a B i).card ≤
        Real.exp ((m*(B-1)+ε*m+C)*Real.log 2) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ)^(eligible a B i).card), Real.log_pow]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hc i)).2]) hlog2.le
    have hsum : (N : ℝ) ≤ (m+1 : ℝ)*Real.exp ((m*(B-1)+ε*m+C)*Real.log 2) := by
      rw [hex]
      exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hu i)).trans_eq (by simp)
    have hh := Real.log_le_log hN hsum
    rw [Real.log_mul (by positivity : (m+1 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hh
    exact hh

/-- The elementary logarithmic overhead of the `m+1` possible anchors vanishes. -/
theorem anchor_overhead :
    Tendsto (fun m : ℕ => Real.log (m+1 : ℝ)/(m : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => Real.log (m+1 : ℝ)/(m+1 : ℝ)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hshift : Tendsto (fun m : ℕ => (m : ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun m : ℕ => show (m : ℝ) ≤ (m : ℝ)+1 by linarith)
        tendsto_natCast_atTop_atTop
    exact hbase.comp hshift
  have h2 : Tendsto (fun m : ℕ => (m+1 : ℝ)/(m : ℝ)) atTop (𝓝 1) := by
    have hh : Tendsto (fun m : ℕ => (1 : ℝ)/(m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun m : ℕ => (1 : ℝ)+1/(m : ℝ)) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add hh
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    field_simp
  have ht := h1.mul h2
  simp only [zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  field_simp

/-- Paper 20, Theorem `thm:entropy`, with the exact finite language `Word`.
The assumptions `1<a` and `B≤a` ensure its letters are positive integers via
`Strip.positive_increments`; the counting and limit hold even without them. -/
theorem exact_strip_entropy {a B : ℝ} (ha : Irrational a) (_ha1 : 1 < a)
    (hB : 1 ≤ B) (_hBa : B ≤ a) (hB2 : B ≤ 2) :
    Tendsto (fun m : ℕ => Real.log (Nat.card (Word a B m) : ℝ)/(m : ℝ))
      atTop (𝓝 ((B-1)*Real.log 2)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let δ := ε/(4*Real.log 2)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hlog2)
  obtain ⟨C, hC, hc⟩ := uniform_eligible_error ha hB hB2 hδ
  have hsmall : Tendsto (fun m : ℕ => C*Real.log 2/(m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := (eventually_atTop.mp ((tendsto_order.mp hsmall).2 (ε/4) (by linarith)))
  obtain ⟨N₂, hN₂⟩ := (eventually_atTop.mp ((tendsto_order.mp anchor_overhead).2 (ε/4) (by linarith)))
  refine ⟨max 1 (max N₁ N₂), fun m hm => ?_⟩
  have hmpos : 0 < m := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
  have hs := hN₁ m (by omega)
  have ho := hN₂ m (by omega)
  have hb := log_count_bounds ha hB hB2 (hc m)
  have hδeq : δ*Real.log 2 = ε/4 := by dsimp [δ]; field_simp
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hh := (div_le_div_of_nonneg_right hb.1 hmR.le)
    have he : ((m : ℝ)*(B-1)-δ*m-C)*Real.log 2/m =
        (B-1)*Real.log 2-δ*Real.log 2-C*Real.log 2/m := by field_simp
    rw [he, hδeq] at hh
    linarith
  · have hh := (div_le_div_of_nonneg_right hb.2 hmR.le)
    have he : (Real.log (m+1 : ℝ)+((m : ℝ)*(B-1)+δ*m+C)*Real.log 2)/m =
        Real.log (m+1 : ℝ)/m+(B-1)*Real.log 2+δ*Real.log 2+C*Real.log 2/m := by field_simp; ring
    rw [he, hδeq] at hh
    linarith

end
end Collatz.FlatCycles.Entropy
