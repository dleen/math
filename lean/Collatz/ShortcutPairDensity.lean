import Collatz.ShortcutPairHaarLaw
import Collatz.Terras.Density.NaturalDensity

open Filter
open scoped Topology

namespace Collatz.ShortcutPair

noncomputable section

def absorbedResidues (n : ℕ) (p : State) : Finset (ZMod (2^n)) :=
  Finset.univ \ nonabsorbedResidues n p

theorem mem_absorbedResidues_iff (n : ℕ) (p : State) (x : ℤ) :
    (x : ZMod (2^n)) ∈ absorbedResidues n p ↔
      integerStateAt p.level p.offset x n = absorbed := by
  have heq : integerStateAt p.level p.offset (((x : ZMod (2^n)).val) : ℤ) n =
      integerStateAt p.level p.offset x n := by
    rw [integerStateAt_eq_run, integerStateAt_eq_run]
    congr 1
    apply (actualLabels_eq_iff_cast_eq n _ _ _).mpr
    simp
  simp only [absorbedResidues, Finset.mem_sdiff, Finset.mem_univ, nonabsorbedResidues,
    Finset.mem_filter, true_and, not_not, heq]

theorem absorbedResidues_ratio (n : ℕ) (p : State) :
    (absorbedResidues n p).card / (2 : ℝ)^n =
      1 - Binary.survival advance (fun q => q = absorbed) n p := by
  have hc : (absorbedResidues n p).card + (nonabsorbedResidues n p).card = 2^n := by
    rw [absorbedResidues, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp
  have hc' : ((absorbedResidues n p).card : ℝ) + (nonabsorbedResidues n p).card = (2:ℝ)^n := by
    exact_mod_cast hc
  rw [survival_eq_residue_ratio]
  have hpow : (2:ℝ)^n ≠ 0 := by positivity
  field_simp
  linarith

/-- The exact actual-integer density at a fixed symbolic horizon. -/
theorem density_absorbed_by (s : ℕ) (D : ℤ) (n : ℕ) :
    Collatz.Terras.HasNatDensity {x : ℕ | integerStateAt s D (x : ℤ) n = absorbed}
      (1 - Binary.survival advance (fun q => q = absorbed) n ⟨s,D⟩) := by
  have h := Collatz.Terras.hasNatDensity_residueSet (by positivity : 0 < 2^n)
    (absorbedResidues n ⟨s,D⟩)
  rw [show ((2^n : ℕ) : ℝ) = (2:ℝ)^n by norm_cast, absorbedResidues_ratio] at h
  convert h using 1
  ext x
  simpa [Collatz.Terras.residueSet] using (mem_absorbedResidues_iff n ⟨s,D⟩ (x:ℤ)).symm

/-- A diverging deadline absorbs every fixed symbolic horizon outside a finite initial interval. -/
theorem same_clock_density_of_survival_limit (d : ℤ) (g : ℕ → ℝ)
    (hg : Tendsto g atTop atTop)
    (hs : Tendsto (fun n => Binary.survival advance (fun q => q = absorbed) n ⟨0,d⟩)
      atTop (𝓝 0)) :
    Collatz.Terras.HasNatDensity
      {x : ℕ | 0 < x ∧ 0 < (x : ℤ) + d ∧ ∃ m : ℕ,
        (m : ℝ) ≤ g x ∧
          Collatz.step^[m] x = Collatz.step^[m] ((x : ℤ) + d).toNat} 1 := by
  have hB : ∀ k : ℕ, ∃ B : ℕ, ∀ x : ℕ, B ≤ x →
      0 < x ∧ 0 < (x:ℤ)+d ∧ (2*k : ℝ) ≤ g x := by
    intro k
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hg.eventually (eventually_ge_atTop (2*k : ℝ)))
    refine ⟨M + d.natAbs + 1, ?_⟩
    intro x hx
    have hd : -d ≤ (d.natAbs:ℤ) := by
      simpa only [Int.natAbs_neg] using (Int.le_natAbs : -d ≤ ((-d).natAbs:ℤ))
    refine ⟨by omega, by omega, hM x (by omega)⟩
  choose B hB using hB
  apply Collatz.Terras.HasNatDensity.of_superset_of_tendsto_one
    (A := fun k => {x : ℕ | integerStateAt 0 d (x:ℤ) k = absorbed ∧ B k ≤ x})
    (d := fun k => 1 - Binary.survival advance (fun q => q = absorbed) k ⟨0,d⟩)
  · intro k x hx
    obtain ⟨hpos, hshift, htime⟩ := hB k x hx.2
    refine ⟨hpos, hshift, ?_⟩
    obtain ⟨m, hm, heq⟩ := absorption_same_clock d (x:ℤ) k (by exact_mod_cast hpos) hshift hx.1
    refine ⟨m, ?_, ?_⟩
    · have hm' : (m:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hm
      exact hm'.trans htime
    · simpa using heq
  · intro k
    exact (density_absorbed_by 0 d k).inter_Ici (B k)
  · simpa using tendsto_const_nhds.sub hs

end
end Collatz.ShortcutPair
