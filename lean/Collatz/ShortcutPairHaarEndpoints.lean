import Collatz.ShortcutPairHaarLaw

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Collatz.ShortcutPair

noncomputable section
local instance : MeasurableSpace (PadicInt 2) := borel (PadicInt 2)
local instance : BorelSpace (PadicInt 2) := ⟨rfl⟩

/-- A proved finite binary survival limit gives literal normalized-Haar almost-sure absorption. -/
theorem haar_absorption_of_survival_limit (s : ℕ) (D : ℤ)
    (hs : Tendsto (fun n => Binary.survival advance (fun q => q = absorbed) n ⟨s,D⟩)
      atTop (𝓝 0)) :
    ∀ᵐ x ∂haar, ∃ n : ℕ, stateAt s D x n = absorbed := by
  rw [ae_iff]
  let B : Set (PadicInt 2) := {x | ¬ ∃ n : ℕ, stateAt s D x n = absorbed}
  change haar B = 0
  have hle : ∀ n : ℕ, (haar B).toReal ≤
      Binary.survival advance (fun q => q = absorbed) n ⟨s,D⟩ := by
    intro n
    rw [← haar_nonabsorbed]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro x hx hn
    exact hx ⟨n, hn⟩
  have hz : (haar B).toReal = 0 := le_antisymm
    (ge_of_tendsto hs (Eventually.of_forall hle)) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)

theorem haar_coalescence_of_survival_limit (s : ℕ) (D : ℤ)
    (hs : Tendsto (fun n => Binary.survival advance (fun q => q = absorbed) n ⟨s,D⟩)
      atTop (𝓝 0)) :
    ∀ᵐ x ∂haar, ∃ n : ℕ,
      padicShortcut^[n] x = padicShortcut^[n] ((3 : PadicInt 2)^s*x+D) := by
  filter_upwards [haar_absorption_of_survival_limit s D hs] with x hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, padic_absorption_coalescence s D x n hn⟩

/-- A real deadline is exactly its natural-number floor for the physical clock. -/
theorem nonabsorbed_through_real_eq_floor (s : ℕ) (D : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    {x : PadicInt 2 | ∀ n : ℕ, (n:ℝ) ≤ t → stateAt s D x n ≠ absorbed} =
      {x : PadicInt 2 | stateAt s D x ⌊t⌋₊ ≠ absorbed} := by
  ext x
  constructor
  · intro h
    exact h ⌊t⌋₊ (Nat.floor_le ht)
  · intro h n hn
    exact (nonabsorbed_at_iff_through s D x ⌊t⌋₊).mp h n ((Nat.le_floor_iff ht).mpr hn)

/-- Exact transfer of the uniform binary tail to the actual 2-adic pair and real deadlines. -/
theorem square_root_tail_of_survival_bound
    (hs : ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : ℤ) (n : ℕ), 1 ≤ n →
      Binary.survival advance (fun q => q = absorbed) n ⟨0,D⟩ ≤
        C * Real.sqrt ((1 + Real.log (1 + |(D:ℝ)|)) / (n:ℝ))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : ℤ) (t : ℝ), 1 ≤ t →
      (haar {x | ∀ n : ℕ, (n:ℝ) ≤ t → stateAt 0 D x n ≠ absorbed}).toReal ≤
        min 1 (C * Real.sqrt ((1 + Real.log (1 + |(D:ℝ)|)) / t)) := by
  obtain ⟨C, hC, hs⟩ := hs
  refine ⟨2*C, by linarith, ?_⟩
  intro D t ht
  rw [nonabsorbed_through_real_eq_floor 0 D (by linarith), haar_nonabsorbed]
  apply le_min (Binary.survival_nonneg_le_one advance (fun q => q = absorbed) ⌊t⌋₊ ⟨0,D⟩).2
  have hn : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff t).mpr ht
  have hn' : (1:ℝ) ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast hn
  have hfloor := Nat.lt_floor_add_one t
  have htf : t ≤ 2*(⌊t⌋₊:ℝ) := by linarith
  let h : ℝ := 1 + Real.log (1 + |(D:ℝ)|)
  have hpos : 0 ≤ h := by
    dsimp [h]
    have := Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg (D:ℝ)))
    linarith
  have hratio : h/(⌊t⌋₊:ℝ) ≤ 4*(h/t) := by
    apply (div_le_iff₀ (by linarith : (0:ℝ) < (⌊t⌋₊:ℝ))).mpr
    have hh : h*t ≤ h*(2*(⌊t⌋₊:ℝ)) := mul_le_mul_of_nonneg_left htf hpos
    calc
      h ≤ (4*h*(⌊t⌋₊:ℝ))/t :=
        (le_div_iff₀ (by linarith : 0<t)).mpr (by nlinarith)
      _ = 4*(h/t)*(⌊t⌋₊:ℝ) := by ring
  have hsqrt : Real.sqrt (h/(⌊t⌋₊:ℝ)) ≤ 2*Real.sqrt (h/t) := by
    have h1 := Real.sq_sqrt (div_nonneg hpos (by linarith : (0:ℝ) ≤ (⌊t⌋₊:ℝ)))
    have h2 := Real.sq_sqrt (div_nonneg hpos (by linarith : 0≤t))
    have h3 := Real.sqrt_nonneg (h/(⌊t⌋₊:ℝ))
    have h4 := Real.sqrt_nonneg (h/t)
    nlinarith
  exact (hs D ⌊t⌋₊ hn).trans (by
    change C*Real.sqrt (h/(⌊t⌋₊:ℝ)) ≤ (2*C)*Real.sqrt (h/t)
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (show 0≤C by linarith)])

end
end Collatz.ShortcutPair
