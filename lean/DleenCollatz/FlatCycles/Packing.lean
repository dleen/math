import DleenCollatz.FlatCycles.Cycle

/-! # Paper 20: the residue-six packing inequalities -/

namespace Collatz.FlatCycles.Packing

open scoped BigOperators

/-- One residue class modulo six contributes at most `L/6+1` states to a span `L`. -/
theorem one_class_bound (S : Finset ℕ) {lo hi r : ℕ}
    (hmem : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi ∧ x%6 = r) : S.card ≤ (hi-lo)/6+1 := by
  have hinj : Set.InjOn (fun x : ℕ => (x-lo)/6) S := by
    intro x hx y hy hxy
    change (x-lo)/6 = (y-lo)/6 at hxy
    obtain ⟨hxl, hxh, hxr⟩ := hmem x hx
    obtain ⟨hyl, hyh, hyr⟩ := hmem y hy
    have he : Nat.ModEq 6 x y := hxr.trans hyr.symm
    have hsub := Nat.ModEq.sub hxl hyl he (Nat.ModEq.refl lo)
    change (x-lo)%6 = (y-lo)%6 at hsub
    have h1 := Nat.mod_add_div (x-lo) 6
    have h2 := Nat.mod_add_div (y-lo) 6
    omega
  have hs : S.image (fun x => (x-lo)/6) ⊆ Finset.range ((hi-lo)/6+1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hh : x-lo ≤ hi-lo := Nat.sub_le_sub_right (hmem x hx).2.1 lo
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hh))
  calc
    S.card = (S.image (fun x => (x-lo)/6)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((hi-lo)/6+1)).card := Finset.card_le_card hs
    _ = _ := Finset.card_range _

/-- The finite counting step in Lemma `lem:packing`. -/
theorem residue_six_packing (S : Finset ℕ) {lo hi : ℕ}
    (hmem : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi)
    (hres : ∀ x ∈ S, x%6 = 1 ∨ x%6 = 5) : 3*(S.card-2) ≤ hi-lo := by
  let S₁ := S.filter fun x => x%6 = 1
  let S₅ := S.filter fun x => x%6 = 5
  have h1 : S₁.card ≤ (hi-lo)/6+1 := one_class_bound S₁ (fun x hx => by
    have hh := Finset.mem_filter.mp hx
    exact ⟨(hmem x hh.1).1, (hmem x hh.1).2, hh.2⟩)
  have h5 : S₅.card ≤ (hi-lo)/6+1 := one_class_bound S₅ (fun x hx => by
    have hh := Finset.mem_filter.mp hx
    exact ⟨(hmem x hh.1).1, (hmem x hh.1).2, hh.2⟩)
  have hcover : S ⊆ S₁ ∪ S₅ := by
    intro x hx
    rcases hres x hx with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx, h⟩))
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hdiv := Nat.div_mul_le_self (hi-lo) 6
  omega

end Collatz.FlatCycles.Packing

namespace Collatz.FlatCycles.OddCycle

open scoped BigOperators

variable {R : ℕ} [NeZero R]

/-- The actual odd states satisfy the integer packing bound. -/
theorem integer_packing (C : OddCycle R) {lo hi : ℕ}
    (hmem : ∀ i, lo ≤ C.state i ∧ C.state i ≤ hi) : 3*(R-2) ≤ hi-lo := by
  have hs := Packing.residue_six_packing (Finset.univ.image C.state)
    (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hmem i)
    (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact C.residue_six i)
  rw [Finset.card_image_of_injective _ C.distinct] at hs
  simpa using hs

/-- The minimum-state estimate obtained from the exact logarithmic product. -/
theorem log_defect_min_bound (C : OddCycle R) {lo : ℕ} (hlo : 0 < lo)
    (hmin : ∀ i, lo ≤ C.state i) :
    ((C.period : ℝ)*Real.log 2-R*Real.log 3)*lo < R/3 := by
  have hloR : (0 : ℝ) < lo := Nat.cast_pos.mpr hlo
  have hbound := C.defect_lt_reciprocal_sum
  have hsum : (∑ i, 1/(3*(C.state i : ℝ))) ≤ (R : ℝ)/(3*lo) := by
    calc
      _ ≤ ∑ _i : ZMod R, 1/(3*(lo : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        have hh : (lo : ℝ) ≤ C.state i := by exact_mod_cast hmin i
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = _ := by simp; ring
  have hh : (C.period : ℝ)*Real.log 2-R*Real.log 3 < (R : ℝ)/(3*lo) := hbound.trans_le hsum
  have hd := (lt_div_iff₀ (show (0 : ℝ) < 3*lo by positivity)).mp hh
  nlinarith

/-- The normalized defect `Δ=K-Rβ` of Section 3. -/
noncomputable def normalizedDefect (C : OddCycle R) : ℝ :=
  (C.period : ℝ)-R*(Real.log 3/Real.log 2)

theorem normalizedDefect_pos (C : OddCycle R) : 0 < C.normalizedDefect := by
  have hh := C.defect_pos
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  unfold normalizedDefect
  apply (sub_pos.mpr ?_)
  rw [show (R : ℝ)*(Real.log 3/Real.log 2) = ((R : ℝ)*Real.log 3)/Real.log 2 by ring]
  apply (div_lt_iff₀ hL).mpr
  nlinarith

/-- Lemma `lem:packing`, both displayed inequalities, for any containing amplitude interval. -/
theorem packing_bounds (C : OddCycle R) {lo hi : ℕ} {A : ℝ}
    (hR : 3 ≤ R) (hlo : 0 < lo) (hmem : ∀ i, lo ≤ C.state i ∧ C.state i ≤ hi)
    (hamp : (hi : ℝ) ≤ A*lo) :
    C.normalizedDefect < (A-1)*R/(9*((R : ℝ)-2)*Real.log 2) ∧
    (hi : ℝ)-lo < (A-1)*R/(3*C.normalizedDefect*Real.log 2) := by
  have hp := C.integer_packing hmem
  have hm := C.log_defect_min_bound hlo (fun i => (hmem i).1)
  have hRr : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hloR : (0 : ℝ) < lo := Nat.cast_pos.mpr hlo
  have hR2 : (0 : ℝ) < (R : ℝ)-2 := by linarith
  have hhi : lo ≤ hi := (hmem 0).1.trans (hmem 0).2
  have hpR : 3*((R : ℝ)-2) ≤ (hi : ℝ)-lo := by
    have hh : (3 : ℝ)*((R-2 : ℕ) : ℝ) ≤ ((hi-lo : ℕ) : ℝ) := by exact_mod_cast hp
    rw [Nat.cast_sub (by omega : 2 ≤ R), Nat.cast_sub hhi] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hD := C.normalizedDefect_pos
  have he : C.normalizedDefect*Real.log 2 = (C.period : ℝ)*Real.log 2-R*Real.log 3 := by
    unfold normalizedDefect
    field_simp
  rw [← he] at hm
  have hA : 0 < A-1 := by nlinarith
  have hspan : (hi : ℝ)-lo ≤ (A-1)*lo := by nlinarith
  constructor
  · apply (lt_div_iff₀ (show 0 < 9*((R : ℝ)-2)*Real.log 2 by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left (hpR.trans hspan) (mul_pos hD hL).le
    nlinarith
  · apply (lt_div_iff₀ (show 0 < 3*C.normalizedDefect*Real.log 2 by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left hspan (mul_pos hD hL).le
    have hstrict := mul_lt_mul_of_pos_left hm hA
    nlinarith

end Collatz.FlatCycles.OddCycle
