import DleenCollatz.GaoCountRigidity.ImageCredit

open scoped BigOperators

namespace Collatz.GaoCountRigidity

open Collatz.Terras

/-- First hit at shortcut time, with every preterminal occurrence of one excluded. -/
def ShortcutFirstHit (n τ : ℕ) : Prop :=
  0 < n ∧ accelerated^[τ] n = 1 ∧ ∀ j < τ, accelerated^[j] n ≠ 1

theorem ShortcutFirstHit.injective {n τ : ℕ} (hf : ShortcutFirstHit n τ) :
    Set.InjOn (fun j => accelerated^[j] n) (↑(Finset.range (τ + 1)) : Set ℕ) := by
  have hn : ∀ i j, i < j → j ≤ τ → accelerated^[i] n ≠ accelerated^[j] n := by
    intro i j hij hj heq
    have hh := congrArg (accelerated^[τ - j]) heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show τ - j + j = τ by omega, hf.2.1] at hh
    exact hf.2.2 _ (by omega) hh
  intro i hi j hj heq
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases lt_trichotomy i j with hh | hh | hh
  · exact False.elim (hn i j hh (by omega) heq)
  · exact hh
  · exact False.elim (hn j i hh (by omega) heq.symm)

theorem shortcut_not_dvd_three {n : ℕ} (hu : ¬3 ∣ n) : ¬3 ∣ accelerated n := by
  intro hd
  obtain ⟨t, ht⟩ := hd
  by_cases he : Even n
  · have hh := two_mul_accelerated_eq_of_even he
    apply hu
    exact ⟨2 * t, by omega⟩
  · have hh := two_mul_accelerated_eq_of_not_even he
    omega

theorem shortcut_iterate_not_dvd_three {n : ℕ} (hu : ¬3 ∣ n) (j : ℕ) :
    ¬3 ∣ accelerated^[j] n := by
  induction j with
  | zero => exact hu
  | succ j ih => rw [Function.iterate_succ_apply']; exact shortcut_not_dvd_three ih

noncomputable def pathStates (n τ : ℕ) : Finset ℕ :=
  (Finset.range τ).image (fun j => accelerated^[j] n)

noncomputable def oddStates (n τ : ℕ) : Finset ℕ := (pathStates n τ).filter (fun u => ¬Even u)

noncomputable def headStates (n τ : ℕ) : Finset ℕ := (oddStates n τ).filter (fun u => u < 18)

noncomputable def highOddStates (n τ : ℕ) : Finset ℕ := (oddStates n τ).filter (fun u => 18 ≤ u)

theorem pathStates_sum {n τ : ℕ} (hf : ShortcutFirstHit n τ) (f : ℕ → ℝ) :
    (∑ u ∈ pathStates n τ, f u) = shortcutSum f n τ := by
  rw [pathStates, Finset.sum_image]
  · exact (shortcutSum_eq_sum f n τ).symm
  · intro i hi j hj heq
    exact hf.injective (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)) heq

theorem oddStates_sum {n τ : ℕ} (hf : ShortcutFirstHit n τ) (f : ℕ → ℝ) :
    (∑ u ∈ oddStates n τ, f u) = shortcutSum (fun u => if Even u then 0 else f u) n τ := by
  rw [oddStates, Finset.sum_filter]
  have he : (fun u => if ¬Even u then f u else 0) = (fun u => if Even u then 0 else f u) := by
    ext u
    split_ifs <;> rfl
  rw [he]
  exact pathStates_sum hf _

theorem oddStates_ge_five {n τ u : ℕ} (hf : ShortcutFirstHit n τ) (hu : ¬3 ∣ n)
    (hm : u ∈ oddStates n τ) : 5 ≤ u := by
  obtain ⟨hpath, ho⟩ := Finset.mem_filter.mp hm
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hpath
  have hp := shortcut_iterate_pos hf.1 j
  have hunit := shortcut_iterate_not_dvd_three hu j
  have hnot := hf.2.2 j (Finset.mem_range.mp hj)
  rw [Nat.even_iff] at ho
  rw [Nat.dvd_iff_mod_eq_zero] at hunit
  omega

theorem head_mass_lt {n τ : ℕ} (hf : ShortcutFirstHit n τ) (hu : ¬3 ∣ n) :
    (∑ u ∈ headStates n τ, (u : ℝ)⁻¹) < (4 / 7 : ℝ) := by
  have hs : headStates n τ ⊆ ({5, 7, 11, 13, 17} : Finset ℕ) := by
    intro u hm
    obtain ⟨hodd, hlt⟩ := Finset.mem_filter.mp hm
    have hge := oddStates_ge_five hf hu hodd
    obtain ⟨hpath, ho⟩ := Finset.mem_filter.mp hodd
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hpath
    have hunit := shortcut_iterate_not_dvd_three hu j
    rw [heq] at hunit
    rw [Nat.even_iff] at ho
    rw [Nat.dvd_iff_mod_eq_zero] at hunit
    have hc : u = 5 ∨ u = 7 ∨ u = 11 ∨ u = 13 ∨ u = 17 := by omega
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hc
  have hh : (∑ u ∈ headStates n τ, (u : ℝ)⁻¹) ≤
      ∑ u ∈ ({5, 7, 11, 13, 17} : Finset ℕ), (u : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun u _ _ => by positivity)
  have hstatic : (∑ u ∈ ({5, 7, 11, 13, 17} : Finset ℕ), (u : ℝ)⁻¹) < (4 / 7 : ℝ) := by norm_num
  exact hh.trans_lt hstatic

private theorem odd_square_point (j : ℕ) :
    (1 : ℝ) / (2 * j + 5) ^ 2 ≤
      (1 : ℝ) / (2 * (2 * (j : ℝ) + 4)) - 1 / (2 * (2 * (j : ℝ) + 6)) := by
  calc
    _ ≤ 1 / ((2 * (j : ℝ) + 4) * (2 * j + 6)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    _ = _ := by field_simp; ring

private theorem odd_square_range (M : ℕ) :
    (∑ j ∈ Finset.range M, (1 : ℝ) / (2 * j + 5) ^ 2) ≤
      (1 : ℝ) / 8 - 1 / (2 * (2 * (M : ℝ) + 4)) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
      rw [Finset.sum_range_succ]
      have hp := odd_square_point M
      have he : (2 : ℝ) * (2 * ((M + 1 : ℕ) : ℝ) + 4) = 2 * (2 * (M : ℝ) + 6) := by push_cast; ring
      rw [he]
      linarith

theorem odd_square_sum_le (S : Finset ℕ) (hS : ∀ u ∈ S, 5 ≤ u ∧ ¬Even u) :
    (∑ u ∈ S, (1 : ℝ) / (u : ℝ) ^ 2) ≤ 7 / 50 := by
  let M := S.sup id + 1
  have he (u : ℕ) (hu : u ∈ S) : u = 2 * ((u - 5) / 2) + 5 := by
    obtain ⟨hge, ho⟩ := hS u hu
    rw [Nat.even_iff] at ho
    omega
  have hsum : (∑ u ∈ S, (1 : ℝ) / (u : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.range M, (1 : ℝ) / (2 * j + 5) ^ 2 := by
    apply Finset.sum_le_sum_of_injOn (fun u => (u - 5) / 2)
    · intro u hu v hv huv
      change (u - 5) / 2 = (v - 5) / 2 at huv
      have heU := he u hu
      have heV := he v hv
      omega
    · intro j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      have hmax : u ≤ S.sup id := Finset.le_sup (f := id) hu
      exact Finset.mem_range.mpr (by dsimp [M]; omega)
    · intro u hu
      have hc : (u : ℝ) = 2 * (((u - 5) / 2 : ℕ) : ℝ) + 5 := by exact_mod_cast he u hu
      rw [hc]
    · intro j hj hnot
      positivity
  have hr := odd_square_range M
  have hp : (0 : ℝ) ≤ 1 / (2 * (2 * (M : ℝ) + 4)) := by positivity
  linarith

private theorem preimage_one {v : ℕ} (hv : accelerated v = 1) : v = 2 := by
  by_cases he : Even v
  · have hh := two_mul_accelerated_eq_of_even he; omega
  · have hh := two_mul_accelerated_eq_of_not_even he; omega

private theorem preimage_two {v : ℕ} (hv : accelerated v = 2) : v = 1 ∨ v = 4 := by
  by_cases he : Even v
  · have hh := two_mul_accelerated_eq_of_even he; omega
  · have hh := two_mul_accelerated_eq_of_not_even he; omega

private theorem preimage_four {v : ℕ} (hv : accelerated v = 4) : v = 8 := by
  by_cases he : Even v
  · have hh := two_mul_accelerated_eq_of_even he; omega
  · have hh := two_mul_accelerated_eq_of_not_even he; omega

theorem terminal_even_states {n τ : ℕ} (hf : ShortcutFirstHit n τ) (hn : 5 ≤ n) :
    2 ∈ pathStates n τ ∧ 4 ∈ pathStates n τ ∧ 8 ∈ pathStates n τ := by
  have hm (j : ℕ) (hj : j < τ) : accelerated^[j] n ∈ pathStates n τ :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  rcases τ with _ | t
  · have hh := hf.2.1; simp only [Function.iterate_zero_apply] at hh; omega
  have h₂ : accelerated^[t] n = 2 := preimage_one (by simpa only [Function.iterate_succ_apply'] using hf.2.1)
  rcases t with _ | s
  · simp only [Function.iterate_zero_apply] at h₂; omega
  have h₄ : accelerated^[s] n = 4 := by
    rcases preimage_two (by simpa only [Function.iterate_succ_apply'] using h₂) with hh | hh
    · exact False.elim (hf.2.2 s (by omega) hh)
    · exact hh
  rcases s with _ | r
  · simp only [Function.iterate_zero_apply] at h₄; omega
  have h₈ : accelerated^[r] n = 8 := preimage_four (by simpa only [Function.iterate_succ_apply'] using h₄)
  exact ⟨h₂ ▸ hm (r + 1 + 1) (by omega), h₄ ▸ hm (r + 1) (by omega), h₈ ▸ hm r (by omega)⟩

noncomputable def headMass (n τ : ℕ) : ℝ := ∑ u ∈ headStates n τ, (u : ℝ)⁻¹

noncomputable def highMass (n τ : ℕ) : ℝ :=
  ∑ u ∈ pathStates n τ, if 18 ≤ u then (u : ℝ)⁻¹ else 0

noncomputable def lowEvenMass (n τ : ℕ) : ℝ :=
  ∑ u ∈ pathStates n τ, if u < 18 ∧ Even u then (u : ℝ)⁻¹ else 0

theorem headMass_eq (n τ : ℕ) : headMass n τ =
    ∑ u ∈ pathStates n τ, if u < 18 ∧ ¬Even u then (u : ℝ)⁻¹ else 0 := by
  have he : headStates n τ = (pathStates n τ).filter (fun u => u < 18 ∧ ¬Even u) := by
    ext u
    simp only [headStates, oddStates, Finset.mem_filter]
    tauto
  rw [headMass, he, Finset.sum_filter]

theorem reciprocal_partition {n τ : ℕ} (hf : ShortcutFirstHit n τ) :
    shortcutSum (fun u => (u : ℝ)⁻¹) n τ = highMass n τ + headMass n τ + lowEvenMass n τ := by
  rw [headMass_eq, highMass, lowEvenMass, ← pathStates_sum hf,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases h : 18 ≤ u <;> by_cases he : Even u <;> simp [h, he, show u < 18 ↔ ¬18 ≤ u by omega]

theorem lowEvenMass_lower {n τ : ℕ} (hf : ShortcutFirstHit n τ) (hn : 5 ≤ n) :
    (7 / 8 : ℝ) ≤ lowEvenMass n τ := by
  obtain ⟨h₂, h₄, h₈⟩ := terminal_even_states hf hn
  have hs : ({2, 4, 8} : Finset ℕ) ⊆ pathStates n τ := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hh : (∑ u ∈ ({2, 4, 8} : Finset ℕ), if u < 18 ∧ Even u then (u : ℝ)⁻¹ else 0) ≤
      lowEvenMass n τ :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun u _ _ => by split_ifs <;> positivity)
  norm_num at hh
  exact hh

theorem shortcutAffineMass_le {n τ : ℕ} (hf : ShortcutFirstHit n τ) (hu : ¬3 ∣ n) :
    shortcutAffineMass n τ ≤ (7 / 150 : ℝ) := by
  have he := oddStates_sum hf (fun u => ((u : ℝ) * (3 * u + 1))⁻¹)
  change _ = shortcutAffineMass n τ at he
  rw [← he]
  have hsq := odd_square_sum_le (oddStates n τ) (fun u hm =>
    ⟨oddStates_ge_five hf hu hm, (Finset.mem_filter.mp hm).2⟩)
  have hsum : (∑ u ∈ oddStates n τ, ((u : ℝ) * (3 * u + 1))⁻¹) ≤
      (∑ u ∈ oddStates n τ, (1 : ℝ) / (u : ℝ) ^ 2) / 3 := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro u hm
    have hge := oddStates_ge_five hf hu hm
    have hp : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    calc
      _ ≤ ((3 : ℝ) * (u : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
      _ = _ := by ring
  linarith

/-- Subtracting the static odd-unit head and mandatory terminal even mass from
the exact same-path identity gives the actual high-state budget. -/
theorem highMass_bound {n τ : ℕ} (hf : ShortcutFirstHit n τ) (hu : ¬3 ∣ n) (hn : 5 ≤ n) :
    highMass n τ ≤ (4 / 3 : ℝ) * shortcutOddMass n τ - headMass n τ + 281 / 1800 := by
  have hw := shortcut_reciprocal_identity hf.1 τ
  rw [hf.2.1] at hw
  norm_num at hw
  have hp := reciprocal_partition hf
  have he := lowEvenMass_lower hf hn
  have ha := shortcutAffineMass_le hf hu
  have hninv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  linarith

theorem highOddStates_properties {n τ u : ℕ} (hu : ¬3 ∣ n)
    (hm : u ∈ highOddStates n τ) : 18 ≤ u ∧ ¬Even u ∧ ¬3 ∣ u := by
  obtain ⟨hodd, hhigh⟩ := Finset.mem_filter.mp hm
  obtain ⟨hpath, ho⟩ := Finset.mem_filter.mp hodd
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hpath
  have hunit := shortcut_iterate_not_dvd_three hu j
  rw [heq] at hunit
  exact ⟨hhigh, ho, hunit⟩

theorem oddMass_partition {n τ : ℕ} (hf : ShortcutFirstHit n τ) :
    shortcutOddMass n τ = headMass n τ + ∑ u ∈ highOddStates n τ, (u : ℝ)⁻¹ := by
  have hh := Finset.sum_filter_add_sum_filter_not (oddStates n τ) (fun u => u < 18) (fun u => (u : ℝ)⁻¹)
  simp only [not_lt] at hh
  rw [oddStates_sum hf] at hh
  exact hh.symm

theorem highOdd_image_budget {n τ : ℕ} (hf : ShortcutFirstHit n τ) :
    (∑ u ∈ highOddStates n τ, sourceImageMass u) ≤ highMass n τ := by
  have hs : highOddStates n τ ⊆ pathStates n τ := by
    intro u hu
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
  calc
    _ ≤ ∑ u ∈ pathStates n τ, sourceImageMass u :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun u _ _ => sourceImageMass_nonneg u)
    _ = ∑ i ∈ Finset.range τ, sourceImageMass (accelerated^[i] n) := by
      rw [pathStates_sum hf, shortcutSum_eq_sum]
    _ ≤ ∑ t ∈ Finset.range τ, if 18 ≤ accelerated^[t] n then (accelerated^[t] n : ℝ)⁻¹ else 0 :=
      actual_image_budget_source hf.1 hf.2.1
    _ = _ := by rw [highMass, pathStates_sum hf, shortcutSum_eq_sum]

/-- Uniform reciprocal-mass estimate, obtained by closing the actual finite
path budget after enlarging only the residual source sums. -/
theorem shortcut_odd_mass_lt_five_of_ge_five {n τ : ℕ}
    (hf : ShortcutFirstHit n τ) (hu : ¬3 ∣ n) (hn : 5 ≤ n) : shortcutOddMass n τ < 5 := by
  have hhead : headMass n τ < (4 / 7 : ℝ) := head_mass_lt hf hu
  have hres := actual_residual_budget (highOddStates n τ)
    (fun u hm => highOddStates_properties hu hm)
  have hW := highMass_bound hf hu hn
  have hpart := oddMass_partition hf
  have himage := highOdd_image_budget hf
  have hpoint : (∑ u ∈ highOddStates n τ, (u : ℝ)⁻¹) ≤
      ∑ u ∈ highOddStates n τ, (sourceImageMass u / 4 + actualResidual u) :=
    Finset.sum_le_sum (fun u hm => source_mass_charge
      (highOddStates_properties hu hm).1 (highOddStates_properties hu hm).2.1)
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hpoint
  apply finite_reciprocal_budget hhead hres hW
  linarith

theorem ShortcutFirstHit.unique {n τ σ : ℕ} (hf : ShortcutFirstHit n τ) (hg : ShortcutFirstHit n σ) : τ = σ := by
  rcases lt_trichotomy τ σ with h | h | h
  · exact False.elim (hg.2.2 τ h hf.2.1)
  · exact h
  · exact False.elim (hf.2.2 σ h hg.2.1)

theorem ShortcutFirstHit.tail {n τ : ℕ} (hf : ShortcutFirstHit n (τ + 1)) :
    ShortcutFirstHit (accelerated n) τ := by
  refine ⟨shortcut_pos hf.1, ?_, ?_⟩
  · simpa only [Function.iterate_succ_apply] using hf.2.1
  · intro j hj hh
    exact hf.2.2 (j + 1) (by omega) (by simpa only [Function.iterate_succ_apply] using hh)

theorem ShortcutFirstHit.prepend {n τ : ℕ} (hf : ShortcutFirstHit (accelerated n) τ)
    (hn : 0 < n) (hne : n ≠ 1) : ShortcutFirstHit n (τ + 1) := by
  refine ⟨hn, ?_, ?_⟩
  · simpa only [Function.iterate_succ_apply] using hf.2.1
  · intro j hj hh
    cases j with
    | zero => exact hne hh
    | succ j => exact hf.2.2 j (by omega) (by simpa only [Function.iterate_succ_apply] using hh)

theorem shortcut_odd_mass_lt_five {n τ : ℕ} (hf : ShortcutFirstHit n τ) (hu : ¬3 ∣ n) :
    shortcutOddMass n τ < 5 := by
  by_cases hn : 5 ≤ n
  · exact shortcut_odd_mass_lt_five_of_ge_five hf hu hn
  · have hsmall : n ≤ 4 := by omega
    interval_cases n
    · exact False.elim (by have := hf.1; omega)
    · have hc : ShortcutFirstHit 1 0 := by simp [ShortcutFirstHit]
      rw [hf.unique hc]
      norm_num [shortcutOddMass, shortcutSum]
    · have hc : ShortcutFirstHit 2 1 := by
        refine ⟨by decide, by norm_num [accelerated], ?_⟩
        intro j hj
        have : j = 0 := by omega
        subst j
        norm_num
      rw [hf.unique hc]
      norm_num [shortcutOddMass, shortcutSum]
    · norm_num at hu
    · have hc : ShortcutFirstHit 4 2 := by
        refine ⟨by decide, by norm_num [accelerated, Function.iterate_succ_apply'], ?_⟩
        intro j hj
        interval_cases j <;> norm_num [accelerated, Function.iterate_succ_apply']
      rw [hf.unique hc]
      norm_num [shortcutOddMass, shortcutSum, accelerated]

noncomputable def shortcutUnitMass (n τ : ℕ) : ℝ :=
  shortcutSum (fun u => if ¬Even u ∧ ¬3 ∣ u then 1 / (u : ℝ) else 0) n τ

theorem shortcutUnitMass_eq_odd {n τ : ℕ} (hu : ¬3 ∣ n) :
    shortcutUnitMass n τ = shortcutOddMass n τ := by
  unfold shortcutUnitMass shortcutOddMass
  rw [shortcutSum_eq_sum, shortcutSum_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hunit := shortcut_iterate_not_dvd_three hu j
  by_cases he : Even (accelerated^[j] n) <;> simp [he, hunit, one_div]

theorem shortcut_unit_mass_lt_five {n τ : ℕ} (hf : ShortcutFirstHit n τ) :
    shortcutUnitMass n τ < 5 := by
  induction τ generalizing n with
  | zero => norm_num [shortcutUnitMass, shortcutSum]
  | succ τ ih =>
      by_cases hu : 3 ∣ n
      · have ht := ih hf.tail
        simpa [shortcutUnitMass, shortcutSum, hu] using ht
      · rw [shortcutUnitMass_eq_odd hu]
        exact shortcut_odd_mass_lt_five hf hu

end Collatz.GaoCountRigidity
