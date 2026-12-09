import DleenCollatz.WholeDescentBenford.Transfer

/-! # Paper 23: relative density on progressions and parity cylinders -/

namespace Collatz.WholeDescentBenford

open Finset Filter
open scoped Topology Classical

noncomputable def restrictedNaturalSource (A : Set ℕ) (X : ℕ) : Source := by
  classical
  exact uniformSource ((range X).filter (· ∈ A))

theorem restrictedNaturalSource_mass (A E : Set ℕ) {X : ℕ} (hX : X ≠ 0) :
    (restrictedNaturalSource A X).mass E =
      Terras.natCountingRatio (A ∩ E) X / Terras.natCountingRatio A X := by
  classical
  simp only [restrictedNaturalSource, uniformSource_mass, Terras.natCountingRatio,
    Terras.natCount, Nat.count_eq_card_filter_range]
  rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hX : (X : ℝ) ≠ 0)]
  simp only [filter_filter, Set.mem_inter_iff]

/-- A density-zero exceptional set remains negligible on any positive-density set. -/
theorem relative_density_transfer {f : ℕ → ℝ} {a d : ℝ} {A : Set ℕ}
    (hf : ConvergesInDensity f a) (hA : Terras.HasNatDensity A d) (hd : 0 < d) :
    Vanishes (restrictedNaturalSource A) (fun _ n => f n - a) := by
  intro ε hε
  have hzero := hf ε hε
  simp only [naturalSource_mass] at hzero
  have hdiv := hzero.div hA hd.ne'
  simp only [zero_div] at hdiv
  apply squeeze_zero' (Filter.Eventually.of_forall (fun X =>
    (restrictedNaturalSource A X).nonneg _)) _ hdiv
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  rw [restrictedNaturalSource_mass A _ hX.ne']
  apply div_le_div_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Terras.natCount_mono Set.inter_subset_right X)

/-- The progression version of Corollary `cor:relative`. -/
theorem progression_transfer {f : ℕ → ℝ} {a : ℝ}
    (hf : ConvergesInDensity f a) (q r : ℕ) (hq : 0 < q) :
    Vanishes (restrictedNaturalSource {n | n ≡ r [MOD q]}) (fun _ n => f n - a) :=
  relative_density_transfer hf (Terras.hasNatDensity_modEq hq r) (by positivity)

/-- Every prescribed initial parity cylinder is one residue class. -/
theorem parity_cylinder_eq_progression (j : ℕ) (u : Fin j → Bool) :
    ∃ r : ℕ, {n | Terras.parityPrefix j n = u} = {n | n ≡ r [MOD 2 ^ j]} := by
  obtain ⟨r, hr, _⟩ := Terras.unique_residue_for_word u
  refine ⟨r.val, ?_⟩
  ext n
  change Terras.parityPrefix j n = u ↔ n ≡ r.val [MOD 2 ^ j]
  rw [← hr n]
  constructor
  · intro h
    exact (ZMod.natCast_eq_natCast_iff n r.val (2 ^ j)).mp
      (h.trans (ZMod.natCast_zmod_val r).symm)
  · intro h
    exact ((ZMod.natCast_eq_natCast_iff n r.val (2 ^ j)).mpr h).trans
      (ZMod.natCast_zmod_val r)

/-- The initial parity-cylinder version of Corollary `cor:relative`. -/
theorem parity_cylinder_transfer {f : ℕ → ℝ} {a : ℝ}
    (hf : ConvergesInDensity f a) (j : ℕ) (u : Fin j → Bool) :
    Vanishes (restrictedNaturalSource {n | Terras.parityPrefix j n = u})
      (fun _ n => f n - a) := by
  obtain ⟨r, hr⟩ := parity_cylinder_eq_progression j u
  rw [hr]
  exact progression_transfer hf _ _ (by positivity)

/-- A nonempty intersection of two progressions is a progression modulo the lcm. -/
theorem progression_intersection {q m a b : ℕ}
    (hnonempty : ({n | n ≡ a [MOD q]} ∩ {n | n ≡ b [MOD m]} : Set ℕ).Nonempty) :
    ∃ r, ({n | n ≡ a [MOD q]} ∩ {n | n ≡ b [MOD m]} : Set ℕ) =
      {n | n ≡ r [MOD Nat.lcm q m]} := by
  obtain ⟨r, hra, hrb⟩ := hnonempty
  refine ⟨r, ?_⟩
  ext n
  change (n ≡ a [MOD q] ∧ n ≡ b [MOD m]) ↔ n ≡ r [MOD Nat.lcm q m]
  constructor
  · intro h
    exact Nat.mod_lcm (h.1.trans hra.symm) (h.2.trans hrb.symm)
  · intro h
    exact ⟨(h.of_dvd (Nat.dvd_lcm_left q m)).trans hra,
      (h.of_dvd (Nat.dvd_lcm_right q m)).trans hrb⟩

/-- The nonempty progression/cylinder intersection case of `cor:relative`. -/
theorem progression_cylinder_transfer {f : ℕ → ℝ} {a : ℝ}
    (hf : ConvergesInDensity f a) (q r j : ℕ) (hq : 0 < q) (u : Fin j → Bool)
    (hne : ({n | n ≡ r [MOD q]} ∩ {n | Terras.parityPrefix j n = u} : Set ℕ).Nonempty) :
    Vanishes (restrictedNaturalSource
      ({n | n ≡ r [MOD q]} ∩ {n | Terras.parityPrefix j n = u}))
      (fun _ n => f n - a) := by
  obtain ⟨s, hs⟩ := parity_cylinder_eq_progression j u
  rw [hs] at hne ⊢
  obtain ⟨t, ht⟩ := progression_intersection hne
  rw [ht]
  exact progression_transfer hf _ _ (Nat.lcm_pos hq (by positivity))

end Collatz.WholeDescentBenford
