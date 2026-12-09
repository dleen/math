import Mathlib

/-!
# Forward cores and thin circle survivors

The survivor rule is stable under closure and under pruning to its legal children.
Two closed grid examples on the unit circle have measures seven eighteenths and three eighths.
-/

namespace DleenMath.MultiScale.ForwardCoreAndThin

open Set MeasureTheory
open scoped ENNReal

section ForwardCore

variable {X : Type*} {D E : X → X} {K : Set X}

/-- A set is a survivor when every lift lies in the set or can be repaired by E. -/
def IsSurvivor (D E : X → X) (K : Set X) : Prop := D ⁻¹' K ⊆ K ∪ E ⁻¹' K

/-- The complement of a survivor is closed under the two-premise forward rule. -/
theorem survivor_iff_image_compl :
    IsSurvivor D E K ↔ D '' (Kᶜ ∩ E ⁻¹' Kᶜ) ⊆ Kᶜ := by
  classical
  constructor
  · rintro h _ ⟨x, ⟨hx, he⟩, rfl⟩ hy
    exact (h hy).elim hx he
  · intro h x hx
    by_cases hm : x ∈ K
    · exact Or.inl hm
    · exact Or.inr (by
        by_contra he
        exact h ⟨x, ⟨hm, he⟩, rfl⟩ hx)

/-- Taking the closure preserves the survivor rule when D is open and E is continuous. -/
theorem survivor_closure [TopologicalSpace X] (hD : IsOpenMap D)
    (hE : Continuous E) (hK : IsSurvivor D E K) : IsSurvivor D E (closure K) :=
  hD.preimage_closure_subset_closure_preimage.trans <|
    closure_minimal (hK.trans (union_subset_union subset_closure (preimage_mono subset_closure)))
      (isClosed_closure.union (isClosed_closure.preimage hE))

/-- Retain the states in K that occur as legal children of states in K. -/
def forwardCore (D E : X → X) (K : Set X) : Set X := K ∩ D ⁻¹' (K ∪ E '' K)

theorem forwardCore_subset : forwardCore D E K ⊆ K := inter_subset_left

theorem forwardCore_survivor (hcomm : Function.Commute D E)
    (hK : IsSurvivor D E K) : IsSurvivor D E (forwardCore D E K) := by
  intro x hx
  have hy : D x ∈ K := hx.1
  rcases hK (show D x ∈ K from hy) with h | h
  · exact Or.inl ⟨h, Or.inl hy⟩
  · exact Or.inr ⟨h, Or.inr ⟨D x, hy, (hcomm x).symm⟩⟩

/-- A lift of any state in K yields a legal child in the forward core. -/
theorem forwardCore_nonempty (hD : Function.Surjective D) (hcomm : Function.Commute D E)
    (hK : IsSurvivor D E K) (hne : K.Nonempty) : (forwardCore D E K).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, hx⟩ := hD y
  have hxK : D x ∈ K := hx ▸ hy
  rcases hK (show D x ∈ K from hxK) with h | h
  · exact ⟨x, h, Or.inl hxK⟩
  · exact ⟨E x, h, Or.inr ⟨D x, hxK, (hcomm x).symm⟩⟩

/-- The fibre-surjectivity hypothesis identifies the forward core with the legal children. -/
theorem forwardCore_eq_children (hcomm : Function.Commute D E)
    (hfibre : ∀ {y z : X}, D z = E y → ∃ x, D x = y ∧ E x = z) :
    forwardCore D E K = K ∩ (D ⁻¹' K ∪ E '' (D ⁻¹' K)) := by
  ext z
  constructor
  · rintro ⟨hz, h | ⟨y, hy, he⟩⟩
    · exact ⟨hz, Or.inl h⟩
    · obtain ⟨x, hx, hex⟩ := hfibre (show D z = E y from he.symm)
      exact ⟨hz, Or.inr ⟨x, show D x ∈ K by rw [hx]; exact hy, hex⟩⟩
  · rintro ⟨hz, h | ⟨x, hx, rfl⟩⟩
    · exact ⟨hz, Or.inl h⟩
    · exact ⟨hz, Or.inr ⟨D x, hx, (hcomm x).symm⟩⟩

/-- Closedness follows when the auxiliary image of the survivor is closed. -/
theorem forwardCore_isClosed [TopologicalSpace X] (hD : Continuous D)
    (hK : IsClosed K) (hEK : IsClosed (E '' K)) : IsClosed (forwardCore D E K) :=
  hK.inter ((hK.union hEK).preimage hD)

theorem forwardCore_isClosed_of_compactSpace [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hD : Continuous D) (hE : Continuous E) (hK : IsClosed K) :
    IsClosed (forwardCore D E K) :=
  forwardCore_isClosed hD hK (hK.isCompact.image hE).isClosed

theorem forwardCore_isCompact [TopologicalSpace X] [T2Space X]
    (hD : Continuous D) (hE : Continuous E) (hK : IsCompact K) :
    IsCompact (forwardCore D E K) :=
  hK.inter_right ((hK.union (hK.image hE)).isClosed.preimage hD)

/-- Every iterate is a nonempty compact survivor and the sequence is decreasing. -/
theorem forwardCore_iterates [TopologicalSpace X] [T2Space X]
    (hDc : Continuous D) (hD : Function.Surjective D) (hE : Continuous E)
    (hcomm : Function.Commute D E) (hK : IsSurvivor D E K)
    (hne : K.Nonempty) (hc : IsCompact K) :
    Antitone (fun n : ℕ => (forwardCore D E)^[n] K) ∧
      ∀ n : ℕ, ((forwardCore D E)^[n] K).Nonempty ∧
        IsCompact ((forwardCore D E)^[n] K) ∧
        IsSurvivor D E ((forwardCore D E)^[n] K) := by
  constructor
  · apply antitone_nat_of_succ_le
    intro n
    rw [Function.iterate_succ_apply']
    exact forwardCore_subset
  · intro n
    induction n with
    | zero => exact ⟨hne, hc, hK⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨forwardCore_nonempty hD hcomm ih.2.2 ih.1,
        forwardCore_isCompact hDc hE ih.2.1, forwardCore_survivor hcomm ih.2.2⟩

/-- The decreasing intersection is a nonempty compact survivor. -/
theorem forwardCore_intersection [TopologicalSpace X] [T2Space X]
    (hDc : Continuous D) (hD : Function.Surjective D) (hE : Continuous E)
    (hcomm : Function.Commute D E) (hK : IsSurvivor D E K)
    (hne : K.Nonempty) (hc : IsCompact K) :
    let L := ⋂ n : ℕ, (forwardCore D E)^[n] K
    L.Nonempty ∧ IsCompact L ∧ IsSurvivor D E L := by
  classical
  dsimp only
  let T (n : ℕ) := (forwardCore D E)^[n] K
  obtain ⟨hmono, hT⟩ := forwardCore_iterates hDc hD hE hcomm hK hne hc
  have hclosed (n : ℕ) : IsClosed (T n) := (hT n).2.1.isClosed
  refine ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T (fun n => hmono (Nat.le_succ n))
    (fun n => (hT n).1) (hT 0).2.1 hclosed,
    (hT 0).2.1.of_isClosed_subset (isClosed_iInter hclosed) (iInter_subset T 0), ?_⟩
  intro x hx
  by_cases ha : x ∈ ⋂ n, T n
  · exact Or.inl ha
  · right
    obtain ⟨n, hn⟩ : ∃ n, x ∉ T n := by simpa only [mem_iInter, not_forall] using ha
    apply mem_iInter.mpr
    intro m
    have hx' : D x ∈ T (max m n) := mem_iInter.mp hx _
    have h := (hT (max m n)).2.2 (show D x ∈ T (max m n) from hx')
    exact hmono (le_max_left m n) (h.resolve_left (fun h' => hn (hmono (le_max_right m n) h')))

end ForwardCore

section Circle

private noncomputable def gridInterval (N i : ℕ) : Set ℝ :=
  Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)

private noncomputable def realGrid (N : ℕ) (cells : Finset ℕ) : Set ℝ :=
  ⋃ i ∈ cells, gridInterval N i

private noncomputable def circleGrid (N : ℕ) (cells : List ℕ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' realGrid N cells.toFinset

private theorem isClosed_circleGrid (N : ℕ) (cells : List ℕ) :
    IsClosed (circleGrid N cells) := by
  apply IsCompact.isClosed
  exact (cells.toFinset.isCompact_biUnion fun _ _ => isCompact_Icc).image (AddCircle.continuous_mk' (1 : ℝ))

private theorem mem_gridInterval_iff {N i : ℕ} {t : ℝ} (hN : 0 < (N : ℝ)) :
    t ∈ gridInterval N i ↔ (i : ℝ) ≤ (N : ℝ) * t ∧ (N : ℝ) * t ≤ (i : ℝ) + 1 := by
  simp only [gridInterval, mem_Icc, div_le_iff₀ hN, le_div_iff₀ hN, mul_comm t]

private theorem mem_circleGrid_of_gridInterval {N i : ℕ} {cells : List ℕ} {t : ℝ}
    (hi : i ∈ cells) (ht : t ∈ gridInterval N i) : (t : UnitAddCircle) ∈ circleGrid N cells :=
  ⟨t, mem_iUnion₂.mpr ⟨i, List.mem_toFinset.mpr hi, ht⟩, rfl⟩

private theorem circle_nsmul_mk (n : ℕ) (t : ℝ) :
    n • (t : UnitAddCircle) = ((n : ℝ) * t : ℝ) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

private theorem coe_eq_of_sub_int {t u : ℝ} (j : ℤ) (h : t - u = (j : ℝ)) :
    (t : UnitAddCircle) = (u : UnitAddCircle) := by
  exact QuotientAddGroup.eq.mpr ⟨-j, by simp [zsmul_eq_mul]; linarith⟩

/-- A lifted parent cell is split into three pieces. On each piece either the
direct image or the tripled image is contained in a full closed occupied cell. -/
private def checkGrid (N : ℕ) (cells : List ℕ) : Bool :=
  cells.all fun i =>
    (List.range 2).all fun j =>
      (List.range 3).all fun r =>
        let k := 3 * (i + N * j) + r
        cells.contains (k / 6) || cells.contains ((k / 2) % N)

private theorem circleGrid_survivor {N : ℕ} {cells : List ℕ} (hN : 0 < N)
    (hinterior : ∀ i ∈ cells, 0 < i ∧ i + 1 < N) (hcheck : checkGrid N cells = true) :
    IsSurvivor (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x) (circleGrid N cells) := by
  intro x hx
  change 2 • x ∈ circleGrid N cells at hx
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  rw [circle_nsmul_mk] at hx
  obtain ⟨u, hu, heq⟩ := hx
  obtain ⟨i, hi, hui⟩ := mem_iUnion₂.mp hu
  have hi' := List.mem_toFinset.mp hi
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hu0 : 0 ≤ u := (by positivity : 0 ≤ (i : ℝ) / N).trans hui.1
  have hu1 : u < 1 := hui.2.trans_lt ((div_lt_iff₀ hNR).mpr (by
    have h := (hinterior i hi').2
    simpa only [one_mul] using (show (i : ℝ) + 1 < N by exact_mod_cast h)))
  obtain ⟨j, hj⟩ := QuotientAddGroup.eq.mp heq
  have hj' : (j : ℝ) = 2 * t - u := by
    norm_num [zsmul_eq_mul] at hj
    linarith
  have hjlo : (-1 : ℤ) < j := by
    exact_mod_cast (show (-1 : ℝ) < j by linarith [ht.1])
  have hjhi : j < (2 : ℤ) := by
    exact_mod_cast (show (j : ℝ) < 2 by linarith [ht.2])
  obtain ⟨a, ha, hja⟩ : ∃ a : ℕ, a < 2 ∧ (a : ℤ) = j := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  have ht' : 2 * ((N : ℝ) * t) = (N : ℝ) * u + (N : ℝ) * a := by
    have ha' : (a : ℝ) = j := by exact_mod_cast hja
    rw [ha', hj']
    ring
  have hu' := (mem_gridInterval_iff hNR).mp hui
  let b : ℕ := 3 * (i + N * a)
  have hlo : (b : ℝ) ≤ 6 * ((N : ℝ) * t) := by
    dsimp [b]
    push_cast
    linarith [hu'.1]
  have hhi : 6 * ((N : ℝ) * t) ≤ (b : ℝ) + 3 := by
    dsimp [b]
    push_cast
    linarith [hu'.2]
  obtain ⟨r, hr, hklo, hkhi⟩ : ∃ r : ℕ, r < 3 ∧
      ((b + r : ℕ) : ℝ) ≤ 6 * ((N : ℝ) * t) ∧
      6 * ((N : ℝ) * t) ≤ ((b + r : ℕ) : ℝ) + 1 := by
    rcases le_or_gt (6 * ((N : ℝ) * t)) ((b : ℝ) + 1) with h | h
    · exact ⟨0, by decide, by simpa using hlo, by simpa using h⟩
    rcases le_or_gt (6 * ((N : ℝ) * t)) ((b : ℝ) + 2) with h' | h'
    · refine ⟨1, by decide, by exact_mod_cast h.le, ?_⟩
      push_cast
      linarith
    · refine ⟨2, by decide, ?_, ?_⟩ <;> push_cast <;> linarith
  let k := b + r
  change (k : ℝ) ≤ _ at hklo
  change _ ≤ (k : ℝ) + 1 at hkhi
  have h := List.all_eq_true.mp hcheck i hi'
  have h := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  have h := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  change (cells.contains (k / 6) || cells.contains ((k / 2) % N)) = true at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · apply Or.inl
    apply mem_circleGrid_of_gridInterval (List.contains_iff_mem.mp h)
    apply (mem_gridInterval_iff hNR).mpr
    have hleft : ((6 * (k / 6) : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show 6 * (k / 6) ≤ k by omega)
    have hright : (k : ℝ) + 1 ≤ 6 * (((k / 6 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (show k + 1 ≤ 6 * (k / 6 + 1) by omega)
    push_cast at hleft
    exact ⟨by linarith, by linarith⟩
  · right
    change 3 • (t : UnitAddCircle) ∈ circleGrid N cells
    let j := (k / 2) / N
    rw [circle_nsmul_mk, coe_eq_of_sub_int (j : ℤ)
      (u := 3 * t - (j : ℝ)) (by norm_num only [Nat.cast_ofNat, Int.cast_natCast]; ring)]
    apply mem_circleGrid_of_gridInterval (List.contains_iff_mem.mp h)
    apply (mem_gridInterval_iff hNR).mpr
    have hmod : (((k / 2) % N : ℕ) : ℝ) + (N : ℝ) * (((k / 2) / N : ℕ) : ℝ) =
        ((k / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.mod_add_div (k / 2) N
    have hleft : ((2 * (k / 2) : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show 2 * (k / 2) ≤ k by omega)
    have hright : (k : ℝ) + 1 ≤ 2 * (((k / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (show k + 1 ≤ 2 * (k / 2 + 1) by omega)
    push_cast at hleft
    dsimp only [j]
    exact ⟨by linarith, by linarith⟩

private theorem volume_circleGrid {N : ℕ} {cells : List ℕ} (hN : 0 < N)
    (hinterior : ∀ i ∈ cells, 0 < i ∧ i + 1 < N) :
    volume (circleGrid N cells) = (cells.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (1 / N) := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsub : realGrid N cells.toFinset ⊆ Ioc (0 : ℝ) (0 + 1) := by
    intro u hu
    obtain ⟨i, hi, hui⟩ := mem_iUnion₂.mp hu
    obtain ⟨hi0, hiN⟩ := hinterior i (List.mem_toFinset.mp hi)
    have hi0' : (0 : ℝ) < i := by exact_mod_cast hi0
    have hiN' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hiN.le
    exact ⟨(div_pos hi0' hNR).trans_le hui.1,
      hui.2.trans (by simpa using (div_le_iff₀ hNR).mpr (by simpa using hiN'))⟩
  rw [AddCircle.add_projection_respects_measure 1 0 (isClosed_circleGrid N cells).measurableSet]
  have hpre : QuotientAddGroup.mk ⁻¹' circleGrid N cells ∩ Ioc (0 : ℝ) (0 + 1) =
      realGrid N cells.toFinset := by
    ext u
    constructor
    · rintro ⟨⟨v, hv, he⟩, hu⟩
      have hvu := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hsub hv) hu).mp he
      exact hvu ▸ hv
    · intro hu
      exact ⟨⟨u, hu, rfl⟩, hsub hu⟩
  rw [hpre]
  let halfOpen (i : ℕ) := Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N)
  have hae : (⋃ i ∈ cells.toFinset, halfOpen i) =ᵐ[(volume : Measure ℝ)] realGrid N cells.toFinset := by
    unfold realGrid
    exact Filter.EventuallyEq.countable_iUnion (fun i =>
      Filter.EventuallyEq.countable_iUnion (fun _ : i ∈ cells.toFinset => Ico_ae_eq_Icc))
  rw [← measure_congr hae, measure_biUnion_finset (f := halfOpen) _ (fun _ _ => measurableSet_Ico)]
  · have hvol (i : ℕ) : volume (halfOpen i) = ENNReal.ofReal (1 / N) := by
      rw [Real.volume_Ico]
      congr 1
      ring
    simp only [hvol, Finset.sum_const, nsmul_eq_mul]
  · intro i _ j _ hij
    have hd {a b : ℕ} (hab : a < b) : Disjoint (halfOpen a) (halfOpen b) := by
      apply disjoint_left.mpr
      intro t ht ht'
      have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact (not_lt_of_ge ((div_le_div_of_nonneg_right hab' hNR.le).trans ht'.1)) ht.2
    rcases lt_or_gt_of_ne hij with h | h
    · exact hd h
    · exact (hd h).symm

private def cells144 : List ℕ :=
  [4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 26, 27, 37, 39, 40, 41,
    42, 43, 52, 53, 54, 55, 56, 57, 58, 59, 68, 69, 74, 75, 84, 85,
    86, 87, 88, 89, 90, 91, 100, 101, 102, 103, 104, 106, 116, 117, 122, 123,
    132, 133, 134, 135, 136, 137, 138, 139]

/-- The closed grid-144 circle witness. -/
noncomputable def B144 : Set UnitAddCircle := circleGrid 144 cells144

private theorem cells144_interior : ∀ i ∈ cells144, 0 < i ∧ i + 1 < 144 := by
  intro i hi
  have hc : cells144.all (fun i => decide (0 < i ∧ i + 1 < 144)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hc i hi)

theorem b144_twoScale_survivor : B144.Nonempty ∧ IsClosed B144 ∧
    (∀ x : UnitAddCircle, 2 • x ∈ B144 → x ∈ B144 ∨ 3 • x ∈ B144) := by
  refine ⟨⟨((4 : ℝ) / 144 : ℝ), mem_circleGrid_of_gridInterval
    (i := 4) (by decide) ⟨le_rfl, by norm_num⟩⟩, isClosed_circleGrid _ _, ?_⟩
  exact circleGrid_survivor (by decide) cells144_interior (by decide)

theorem volume_B144 : volume B144 = (7 / 18 : ℝ≥0∞) := by
  rw [B144, volume_circleGrid (by decide) cells144_interior,
    List.toFinset_card_of_nodup (show cells144.Nodup by decide),
    show cells144.length = 56 by rfl]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

private def cells288 : List ℕ :=
  [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    40, 41, 42, 43, 52, 53, 54, 55, 74, 75, 78, 79, 80, 81, 82, 83,
    84, 85, 86, 87, 104, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117,
    118, 119, 136, 137, 138, 139, 148, 149, 150, 151, 168, 169, 170, 171, 172, 173,
    174, 175, 176, 177, 178, 179, 181, 183, 200, 201, 202, 203, 204, 205, 206, 207,
    208, 209, 212, 213, 232, 233, 234, 235, 244, 245, 246, 247, 264, 265, 266, 267,
    268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279]

/-- The closed grid-288 circle witness. -/
noncomputable def B288 : Set UnitAddCircle := circleGrid 288 cells288

private theorem cells288_interior : ∀ i ∈ cells288, 0 < i ∧ i + 1 < 288 := by
  intro i hi
  have hc : cells288.all (fun i => decide (0 < i ∧ i + 1 < 288)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hc i hi)

theorem b288_twoScale_survivor : B288.Nonempty ∧ IsClosed B288 ∧
    (∀ x : UnitAddCircle, 2 • x ∈ B288 → x ∈ B288 ∨ 3 • x ∈ B288) := by
  refine ⟨⟨((8 : ℝ) / 288 : ℝ), mem_circleGrid_of_gridInterval
    (i := 8) (by decide) ⟨le_rfl, by norm_num⟩⟩, isClosed_circleGrid _ _, ?_⟩
  exact circleGrid_survivor (by decide) cells288_interior (by decide)

theorem volume_B288 : volume B288 = (3 / 8 : ℝ≥0∞) := by
  rw [B288, volume_circleGrid (by decide) cells288_interior,
    List.toFinset_card_of_nodup (show cells288.Nodup by decide),
    show cells288.length = 108 by rfl]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

theorem circle_witness_measure_order :
    (3 / 8 : ℝ≥0∞) < 7 / 18 ∧ (7 / 18 : ℝ≥0∞) < 5 / 12 := by
  constructor <;> apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp <;>
    norm_num [ENNReal.toReal_div]

end Circle

end DleenMath.MultiScale.ForwardCoreAndThin
